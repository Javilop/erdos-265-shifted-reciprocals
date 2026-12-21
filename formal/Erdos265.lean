module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# A two-choice step for two shifted reciprocal sums

Here `u` is the remaining sum of reciprocals. The remaining difference between
the shifted and unshifted sums is `T`. We choose two different integers near
the reciprocal of a root of a quadratic. Both choices preserve the invariant.
-/

namespace Erdos265
noncomputable section

/-- Conditions on three successive scales. -/
structure Scales (A B C : ℝ) : Prop where
  pos : 0 < A
  small : A ≤ 1 / 4096
  nextPos : 0 < B
  next : B ≤ A / 1024
  lastPos : 0 < C
  last : C ≤ B / 1024
  cubic : 1048576 * A^3 ≤ B * C

/-- The state invariant is expressed using the unshifted quadratic. -/
structure Fits (A B u T : ℝ) : Prop where
  lo : A ≤ u
  hi : u ≤ 2 * A
  gapLo : 11 / 4 * u * B ≤ u^2 - T
  gapHi : u^2 - T ≤ 13 / 4 * u * B

/-- Remaining difference after a reciprocal x has been selected. -/
def cost (x : ℝ) : ℝ := x^2 / (1 - x)

variable {A B C u T t : ℝ}

/-- Select an exact target before rounding. -/
lemma root (s : Scales A B C) (h : Fits A B u T) :
    ∃ z : ℝ, 5 / 4 * B ≤ z ∧ z ≤ 7 / 4 * B ∧
      z^2 + (u - z)^2 - T - 3 * z * C = 0 := by
  let f (z : ℝ) := z^2 + (u - z)^2 - T - 3 * z * C
  have hb := s.nextPos
  have hbu : 1024 * B ≤ u := by linarith only [s.next, h.lo]
  have hcu : 1024 * C ≤ u := by linarith only [hbu, s.last, hb]
  have lo : 0 ≤ f (5 / 4 * B) := by
    dsimp [f]
    linarith only [h.gapLo, mul_le_mul_of_nonneg_right hcu hb.le,
      mul_pos hb s.lastPos, sq_nonneg B]
  have hi : f (7 / 4 * B) ≤ 0 := by
    dsimp [f]
    linarith only [h.gapHi, mul_le_mul_of_nonneg_right hbu hb.le,
      mul_pos hb s.lastPos, sq_nonneg B]
  have hcont : Continuous f := by
    unfold f
    fun_prop
  have hord : 5 / 4 * B ≤ 7 / 4 * B := by linarith only [hb]
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hord hcont.continuousOn ⟨hi, lo⟩
  exact ⟨z, hz.1, hz.2, he⟩

lemma rounding_bound (ht : 0 < t) (ht' : t ≤ 1 / 4) {a : ℕ} (ha : 2 ≤ a)
    (hu : (a : ℝ) ≤ 1 / t) (hl : 1 / t < (a : ℝ) + 2) :
    t ≤ 1 / (a : ℝ) ∧ 1 / (a : ℝ) - t ≤ 4 * t^2 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hlo := (div_lt_iff₀ ht).mp hl
  have hhi := (le_div_iff₀ ht).mp hu
  have hb : (1 / 2 : ℝ) ≤ a * t := by linarith only [hlo, ht']
  refine ⟨(le_div_iff₀ ha').mpr (by linarith only [hhi]), ?_⟩
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ ha').mpr
  linarith only [mul_le_mul_of_nonneg_right hb ht.le, hlo]

/-- The two neighboring choices use the same one-sided rounding estimate. -/
lemma round_twice (ht : 0 < t) (ht' : t ≤ 1 / 4) :
    ∃ a : Bool → ℕ, Function.Injective a ∧
      ∀ i, 2 ≤ a i ∧ t ≤ 1 / (a i : ℝ) ∧ 1 / (a i : ℝ) - t ≤ 4 * t^2 := by
  let m := ⌊1 / t⌋₊
  have h4 : 4 ≤ m := Nat.le_floor ((le_div_iff₀ ht).mpr (by norm_num; linarith))
  have hi : (m : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have lo : 1 / t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨fun i => if i then m else m - 1, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp <;> omega
  · intro i
    have hm : ((if i then m else m - 1 : ℕ) : ℝ) ≤ 1 / t ∧
        1 / t < ((if i then m else m - 1 : ℕ) : ℝ) + 2 := by
      have cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true, cast] <;>
        constructor <;> linarith
    have hh : 2 ≤ (if i then m else m - 1 : ℕ) := by split <;> omega
    exact ⟨hh, rounding_bound ht ht' hh hm.1 hm.2⟩

/-- The nonquadratic error is positive and at most twice the cube. -/
lemma cost_error {x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u ≤ 1 / 2) :
    0 ≤ cost x - x^2 ∧ cost x - x^2 ≤ 2 * u^3 := by
  have hd : 0 < 1 - x := by linarith only [hxu, hu]
  have ident : cost x - x^2 = x^3 / (1 - x) := by
    unfold cost
    field_simp
    ring
  rw [ident]
  have h : x^3 ≤ u^3 := pow_le_pow_left₀ hx hxu 3
  have hu' := hx.trans hxu
  refine ⟨by positivity, (div_le_iff₀ hd).mpr ?_⟩
  have hh : x ≤ 1 / 2 := hxu.trans hu
  linarith only [h, mul_le_mul_of_nonneg_right hh (pow_nonneg hu' 3)]

lemma Scales.room (s : Scales A B C) (h : Fits A B u T) :
    4 * u^2 ≤ B / 4 ∧ 22 * u^3 ≤ B * C / 4 := by
  have hu : 0 < u := lt_of_lt_of_le s.pos h.lo
  have hc : C ≤ A := by linarith only [s.next, s.last, s.pos]
  have hAB : 1048576 * A^2 ≤ B := by
    apply le_of_mul_le_mul_right _ s.pos
    linarith only [s.cubic, mul_le_mul_of_nonneg_left hc s.nextPos.le]
  constructor
  · linarith only [hAB, pow_le_pow_left₀ hu.le h.hi 2, sq_nonneg A]
  · linarith only [s.cubic, pow_le_pow_left₀ hu.le h.hi 3, pow_nonneg s.pos.le 3]

/-- At the rounded point `x` the residual differs from its target by a cubic error. -/
lemma after_round (s : Scales A B C) (h : Fits A B u T) {z x : ℝ}
    (hz : 5 / 4 * B ≤ z) (hz' : z ≤ 7 / 4 * B)
    (he : z^2 + (u - z)^2 - T - 3 * z * C = 0)
    (hx : u - z ≤ x) (hδ : x - (u - z) ≤ 4 * (u - z)^2) :
    A / 2 ≤ x ∧ x ≤ 2 * A ∧ Fits B C (u - x) (T - cost x) := by
  have hu : 0 < u := lt_of_lt_of_le s.pos h.lo
  have hb : 0 < B := s.nextPos
  have hc : 0 < C := s.lastPos
  have hbu : 1024 * B ≤ u := by linarith only [h.lo, s.next]
  have hp : 0 ≤ u - z := by linarith only [hbu, hb, hz']
  have hd : x - (u - z) ≤ 4 * u^2 := by
    have hr : u - z ≤ u := by linarith only [hz, hb]
    linarith only [hδ, pow_le_pow_left₀ hp hr 2]
  obtain ⟨h2,h3⟩ := s.room h
  have h1 : B ≤ u - x := by linarith only [hz, hd, h2]
  have h1' : u - x ≤ 2 * B := by linarith only [hz', hx, hb]
  have hxu : x ≤ u := by linarith only [h1, hb]
  have hhalf : u ≤ 1 / 2 := by linarith only [h.hi, s.small]
  obtain ⟨he1,he2⟩ := cost_error (hp.trans hx) hxu hhalf
  have hlin : 0 ≤ 2 * (x - z) + 3 * C := by linarith only [hx, hz', hbu, hb, hc]
  have hlin' : 2 * (x - z) + 3 * C ≤ 5 * u := by
    linarith only [hxu, hz, s.last, hbu, hb]
  have hnon := mul_nonneg (sub_nonneg.mpr hx) hlin
  have htop : (x - (u - z)) * (2 * (x - z) + 3 * C) ≤ 20 * u^3 := by
    have hl := mul_le_mul hd hlin' hlin (by positivity)
    linarith only [hl]
  have hcost : (u - x) * C ≥ B * C := mul_le_mul_of_nonneg_right h1 hc.le
  refine ⟨by linarith only [hx, h.lo, hz', s.next, s.pos], hxu.trans h.hi,
    h1, h1', ?_, ?_⟩
  · linarith only [he, he1, hnon, hcost, mul_pos hb hc]
  · linarith only [he, he2, htop, h3, hcost]

/-- The state admits two different next denominators. -/
theorem two_choices (s : Scales A B C) (h : Fits A B u T) :
    ∃ a : Bool → ℕ, Function.Injective a ∧ ∀ i,
      2 ≤ a i ∧ A / 2 ≤ 1 / (a i : ℝ) ∧ 1 / (a i : ℝ) ≤ 2 * A ∧
        Fits B C (u - 1 / (a i : ℝ)) (T - cost (1 / (a i : ℝ))) := by
  obtain ⟨z, hz, hz', he⟩ := root s h
  have ht : 0 < u - z := by linarith only [s.pos, s.next, h.lo, hz']
  have ht' : u - z ≤ 1 / 4 := by linarith only [s.nextPos, hz, h.hi, s.small]
  obtain ⟨a, hi, ha⟩ := round_twice ht ht'
  refine ⟨a, hi, fun i => ?_⟩
  obtain ⟨ha',hx,hδ⟩ := ha i
  exact ⟨ha', after_round s h hz hz' he hx hδ⟩

end
end Erdos265

/-! # The endpoint and its three-scale estimate -/

namespace Erdos265
noncomputable section

open Filter Topology

/-- Positive root of `ρ² + ρ = 3`. -/
def rho : ℝ := (Real.sqrt 13 - 1) / 2

lemma rho_eq : rho^2 + rho = 3 := by
  unfold rho
  linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]

lemma rho_lb : 13 / 10 ≤ rho := by
  have ha := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have hn := Real.sqrt_nonneg (13 : ℝ)
  have hs : (18 : ℝ) / 5 ≤ Real.sqrt 13 := by
    exact le_of_sq_le_sq (by linarith only [ha]) hn
  unfold rho
  linarith only [hs]

lemma rho_gt : 1 < rho := by linarith only [rho_lb]

lemma rho_pos : 0 < rho := lt_trans zero_lt_one rho_gt

def exponent (n : ℕ) : ℕ := 24 + ⌊100 * rho^n⌋₊

def scale (n : ℕ) : ℝ := 1 / 2 ^ exponent n

lemma exponent_min (n : ℕ) : 24 ≤ exponent n := Nat.le_add_right _ _

lemma exponent_est (n : ℕ) :
    100 * rho ^ n + 23 ≤ (exponent n : ℝ) ∧
      (exponent n : ℝ) ≤ 100 * rho ^ n + 24 := by
  have hp := rho_pos
  have h := Nat.floor_le (show (0 : ℝ) ≤ 100 * rho^n by positivity)
  have h' := Nat.lt_floor_add_one (100 * rho ^ n)
  unfold exponent
  push_cast
  constructor <;> linarith only [h, h']

lemma exponent_gap (n : ℕ) : exponent n + 10 ≤ exponent (n+1) := by
  have hn : (1 : ℝ) ≤ rho ^ n := one_le_pow₀ rho_gt.le
  have he := mul_le_mul_of_nonneg_left rho_lb (zero_le_one.trans hn)
  have hx := (exponent_est (n+1)).1
  rw [pow_succ] at hx
  have ans : (exponent n : ℝ) + 10 ≤ (exponent (n+1) : ℝ) := by
    linarith only [hn, he, hx, (exponent_est n).2]
  exact_mod_cast ans

lemma exponent_three (n : ℕ) :
    exponent (n+1) + exponent (n+2) + 20 ≤ exponent n * 3 := by
  have he := congrArg (fun x : ℝ => rho ^ n * x) rho_eq
  have h1 := (exponent_est (n+1)).2
  have h2 := (exponent_est (n+2)).2
  rw [pow_succ] at h1
  rw [pow_add] at h2
  have ans : (exponent (n+1) : ℝ) + exponent (n+2) + 20 ≤ (exponent n : ℝ) * 3 := by
    linarith only [he, h1, h2, (exponent_est n).1]
  exact_mod_cast ans

lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

lemma scale_le (n : ℕ) : scale n ≤ 1 / 4096 := by
  have hd : 12 ≤ exponent n := (show 12 ≤ 24 by decide).trans (exponent_min n)
  have he := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hd
  norm_num at he
  exact one_div_le_one_div_of_le (by norm_num) he

lemma scale_gap (n : ℕ) : scale (n+1) ≤ scale n / 1024 := by
  have he := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (exponent_gap n)
  rw [pow_add] at he
  norm_num at he
  unfold scale
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity) he

lemma scale_three (n : ℕ) :
    1048576 * scale n^3 ≤ scale (n+1) * scale (n+2) := by
  have he := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (exponent_three n)
  rw [pow_add, pow_add, pow_mul] at he
  norm_num at he
  unfold scale
  rw [div_pow, one_pow, div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

theorem scales (n : ℕ) : Scales (scale n) (scale (n+1)) (scale (n+2)) :=
  ⟨scale_pos n, scale_le n, scale_pos (n+1), scale_gap n, scale_pos (n+2),
    scale_gap (n+1), scale_three n⟩

lemma scale_zero : Tendsto scale atTop (𝓝 0) := by
  have h : StrictMono exponent := strictMono_nat_of_lt_succ fun n => by
    have := exponent_gap n
    omega
  have hp := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ) < 2 by norm_num)).comp h.tendsto_atTop
  unfold scale
  simp only [one_div]
  exact hp.inv_tendsto_atTop

end
end Erdos265

/-! # Binary sequences give distinct strictly increasing sequences of denominators -/

namespace Erdos265
noncomputable section

/-- State at the beginning of step n. -/
structure State (n : ℕ) where
  u : ℝ
  T : ℝ
  valid : Fits (scale n) (scale (n+1)) u T

def initial : State 0 where
  u := scale 0
  T := scale 0 ^ 2 - 3 * scale 0 * scale 1
  valid := by
    have hu := scale_pos 0
    have hv := scale_pos 1
    refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> linarith only [hu, mul_pos hu hv]

namespace State
variable {n : ℕ}

/-- A fixed pair of choices for each state. -/
def digits (s : State n) : Bool → ℕ :=
  Classical.choose (two_choices (scales n) s.valid)

lemma digits_inj (s : State n) : Function.Injective s.digits :=
  (Classical.choose_spec (two_choices (scales n) s.valid)).1

lemma digits_spec (s : State n) (i : Bool) :
    2 ≤ s.digits i ∧ scale n / 2 ≤ 1 / (s.digits i : ℝ) ∧
      1 / (s.digits i : ℝ) ≤ 2 * scale n ∧
        Fits (scale (n+1)) (scale (n+2)) (s.u - 1 / (s.digits i : ℝ))
          (s.T - cost (1 / (s.digits i : ℝ))) :=
  (Classical.choose_spec (two_choices (scales n) s.valid)).2 i

def advance (s : State n) (i : Bool) : State (n+1) where
  u := s.u - 1 / (s.digits i : ℝ)
  T := s.T - cost (1 / (s.digits i : ℝ))
  valid := (s.digits_spec i).2.2.2

lemma u_pos (s : State n) : 0 < s.u := lt_of_lt_of_le (scale_pos n) s.valid.lo

lemma T_bound (s : State n) : 0 ≤ s.T ∧ s.T ≤ s.u^2 := by
  have h : 1024 * scale (n+1) ≤ s.u := by
    linarith only [s.valid.lo, scale_gap n]
  have h1 := mul_le_mul_of_nonneg_right h s.u_pos.le
  have h2 := mul_pos s.u_pos (scale_pos (n+1))
  constructor <;> linarith only [h1, h2, s.valid.gapHi, s.valid.gapLo]
end State

/-- The state sequence determined by the choices `b`. -/
def walk (start : State 0) (b : ℕ → Bool) : (n : ℕ) → State n
  | 0 => start
  | n+1 => (walk start b n).advance (b n)

/-- The resulting sequence of integers. -/
def denominators (start : State 0) (b : ℕ → Bool) (n : ℕ) := (walk start b n).digits (b n)

theorem distinct_paths (start : State 0) : Function.Injective (denominators start) := by
  intro b c h
  have hs : ∀ n : ℕ, walk start b n = walk start c n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have he := congrFun h n
      simp only [denominators, ih] at he
      have hb := (walk start c n).digits_inj he
      rw [walk, walk, ih, hb]
  funext n
  have he := congrFun h n
  simp only [denominators, hs n] at he
  exact (walk start c n).digits_inj he

variable (start : State 0) (b : ℕ → Bool) (n : ℕ)

theorem two_le : 2 ≤ denominators start b n := ((walk start b n).digits_spec (b n)).1

lemma denominator_pos : 0 < (denominators start b n : ℝ) := by
  have : 0 < denominators start b n := lt_of_lt_of_le (by decide : 0 < 2) (two_le start b n)
  exact_mod_cast this

lemma reciprocal_bounds : scale n / 2 ≤ 1 / (denominators start b n : ℝ) ∧
    1 / (denominators start b n : ℝ) ≤ 2 * scale n := by
  have h := (walk start b n).digits_spec (b n)
  exact ⟨h.2.1,h.2.2.1⟩

theorem increasing : StrictMono (denominators start b) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have h : 1 / (denominators start b (i+1) : ℝ) < 1 / (denominators start b i : ℝ) := by
    linarith only [scale_pos i, scale_gap i,
      (reciprocal_bounds start b i).1, (reciprocal_bounds start b (i+1)).2]
  by_contra! h'
  have hu : (denominators start b (i+1) : ℝ) ≤ denominators start b i := by exact_mod_cast h'
  exact h.not_ge (one_div_le_one_div_of_le (denominator_pos start b (i+1)) hu)

end
end Erdos265

/-! # The two prescribed rational sums -/

namespace Erdos265
noncomputable section

open Filter Topology

/-- A nonnegative series with prescribed vanishing remainders. -/
lemma sum_from_remainders {s r : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i)
    (ht : Tendsto r atTop (𝓝 0)) (hr : ∀ i, r (i+1) = r i - s i) :
    HasSum s (r 0) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg hs (r 0)).2
  have he : (fun n => ∑ i ∈ Finset.range n, s i) = fun n => r 0 - r n := by
    funext n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hr]
      ring
  rw [he]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := r 0) (f := atTop)).sub ht

/-- The nonquadratic correction is exactly the change made by a unit shift. -/
lemma cost_identity {a : ℝ} (ha : 1 < a) :
    1 / a + cost (1 / a) = 1 / (a - 1) := by
  have hp := lt_trans zero_lt_one ha
  have hm := sub_pos.mpr ha
  have h1 : 0 < 1 - 1 / a := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by simpa using ha))
  unfold cost
  field_simp
  ring

def qscale (n : ℕ) : ℚ := 1 / 2 ^ exponent n

def firstTarget : ℚ := qscale 0

def secondTarget : ℚ := firstTarget + (qscale 0 ^ 2 - 3 * qscale 0 * qscale 1)

lemma qscale_real (n : ℕ) : (qscale n : ℝ) = scale n := by
  unfold qscale scale
  push_cast
  rfl

variable (start : State 0) (b : ℕ → Bool)

lemma u_zero : Tendsto (fun n => (walk start b n).u) atTop (𝓝 0) := by
  have h : Tendsto (fun n => 2 * scale n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ)) (f := atTop)).mul scale_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (walk start b n).u_pos.le) (fun n => (walk start b n).valid.hi)

lemma T_zero : Tendsto (fun n => (walk start b n).T) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (walk start b n).u ^ 2) atTop (𝓝 0) := by
    simpa using (u_zero start b).pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (walk start b n).T_bound.1) (fun n => (walk start b n).T_bound.2)

lemma gt_one (n : ℕ) : (1 : ℝ) < denominators start b n := by
  exact_mod_cast (show 1 < denominators start b n from two_le start b n)

theorem first_sum :
    HasSum (fun n => 1 / (denominators start b n : ℝ)) start.u := by
  refine sum_from_remainders (r := fun n => (walk start b n).u) ?_ (u_zero start b) ?_
  · intro n
    exact (one_div_pos.mpr (denominator_pos start b n)).le
  · intro n
    rfl

theorem second_sum :
    HasSum (fun n => 1 / ((denominators start b n : ℝ) - 1)) (start.u + start.T) := by
  have h : Tendsto (fun n => (walk start b n).u + (walk start b n).T) atTop (𝓝 0) := by
    simpa using (u_zero start b).add (T_zero start b)
  refine sum_from_remainders (r := fun n => (walk start b n).u + (walk start b n).T) ?_ h ?_
  · intro n
    exact (one_div_pos.mpr (sub_pos.mpr (gt_one start b n))).le
  · intro n
    rw [← cost_identity (gt_one start b n)]
    change (walk start b n).u - 1 / (denominators start b n : ℝ) +
      ((walk start b n).T - cost (1 / (denominators start b n : ℝ))) = _
    ring

end
end Erdos265

/-! # The exact asymptotic growth rate -/

namespace Erdos265
noncomputable section

open Filter Topology

variable (start : State 0) (b : ℕ → Bool)

/-- Explicit two-sided bounds on the logarithm, uniform in the binary path. -/
theorem log_bounds (n : ℕ) :
    100 * Real.log 2 * rho ^ n ≤ Real.log (denominators start b n) ∧
      Real.log (denominators start b n) ≤ 100 * Real.log 2 * rho ^ n + 25 * Real.log 2 := by
  obtain ⟨hl,hu⟩ := reciprocal_bounds start b n
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have sp := scale_pos n
  have dp := denominator_pos start b n
  have hl' := Real.log_le_log (show 0 < scale n / 2 by positivity) hl
  have hu' := Real.log_le_log (show 0 < 1 / (denominators start b n : ℝ) by positivity) hu
  have hscale : Real.log (scale n) = -((exponent n : ℝ) * Real.log 2) := by
    rw [scale, one_div, Real.log_inv, Real.log_pow]
  rw [Real.log_div sp.ne' (by norm_num), hscale, one_div, Real.log_inv] at hl'
  rw [Real.log_mul (by norm_num) sp.ne', hscale, one_div, Real.log_inv] at hu'
  obtain ⟨hl'', hu''⟩ := exponent_est n
  constructor
  · linarith only [hu', mul_le_mul_of_nonneg_right hl'' lp.le, lp]
  · linarith only [hl', mul_le_mul_of_nonneg_right hu'' lp.le]

theorem growth : Tendsto (fun n => Real.log (denominators start b n) / rho ^ n) atTop
    (𝓝 (100 * Real.log 2)) := by
  have h0 := (tendsto_pow_atTop_atTop_of_one_lt rho_gt).inv_tendsto_atTop
  have hup : Tendsto (fun n => 100 * Real.log 2 + 25 * Real.log 2 / rho ^ n)
      atTop (𝓝 (100 * Real.log 2)) := by
    have h := (tendsto_const_nhds (x := 100 * Real.log 2)).add
      ((tendsto_const_nhds (x := 25 * Real.log 2)).mul h0)
    simpa only [mul_zero, add_zero, Pi.inv_apply, div_eq_mul_inv] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ?_ ?_
  · intro n
    exact (le_div_iff₀ (pow_pos rho_pos n)).mpr (log_bounds start b n).1
  · intro n
    have hp := pow_pos rho_pos n
    change Real.log (denominators start b n) / rho ^ n ≤ 100 * Real.log 2 + 25 * Real.log 2 / rho ^ n
    apply (div_le_iff₀ hp).mpr
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    exact (log_bounds start b n).2

end
end Erdos265

/-!
# An attained growth rate for the two shifts in Erdős problem 265

Indices start at zero. The sequence of choices is an arbitrary infinite
binary sequence. All paths give the same two rational sums. The last theorem
uses the indexing convention of Formal Conjectures, including omission
of any denominator equal to one from the shifted series.

This proves an attained rate. It does not characterize all attainable
growth functions or prove a universal upper bound for rational targets.
-/

namespace Erdos265
noncomputable section

open Filter Topology

theorem first_sum_rat (b : ℕ → Bool) :
    HasSum (fun n => (1 : ℝ) / denominators initial b n) (firstTarget : ℝ) := by
  rw [firstTarget, qscale_real]
  exact first_sum initial b

theorem second_sum_rat (b : ℕ → Bool) :
    HasSum (fun n => (1 : ℝ) / ((denominators initial b n : ℝ) - 1)) (secondTarget : ℝ) := by
  unfold secondTarget firstTarget
  push_cast
  rw [qscale_real, qscale_real]
  exact second_sum initial b

/-- Injectively many sequences with the same two rational sums at the endpoint. -/
theorem endpoint :
    ∃ (q r : ℚ) (a : (ℕ → Bool) → ℕ → ℕ), Function.Injective a ∧
      ∀ b, StrictMono (a b) ∧ (∀ n, 2 ≤ a b n) ∧
        HasSum (fun n => (1 : ℝ) / a b n) (q : ℝ) ∧
        HasSum (fun n => (1 : ℝ) / ((a b n : ℝ) - 1)) (r : ℝ) ∧
        Tendsto (fun n => Real.log (a b n) / ((Real.sqrt 13 - 1) / 2) ^ n)
          atTop (𝓝 (100 * Real.log 2)) := by
  exact ⟨firstTarget, secondTarget, denominators initial, distinct_paths initial,
    fun b => ⟨increasing initial b, two_le initial b, first_sum_rat b, second_sum_rat b, growth initial b⟩⟩

/-- A concrete open region of attainable pairs of sums. -/
def region : Set (ℝ × ℝ) :=
  {z | scale 0 < z.1 ∧ z.1 < 2 * scale 0 ∧
    11 / 4 * z.1 * scale 1 < z.1^2 - (z.2 - z.1) ∧
    z.1^2 - (z.2 - z.1) < 13 / 4 * z.1 * scale 1}

theorem region_open : IsOpen region := by
  have ha : IsOpen {z : ℝ × ℝ | scale 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hb : IsOpen {z : ℝ × ℝ | z.1 < 2 * scale 0} := isOpen_lt continuous_fst continuous_const
  have hc : IsOpen {z : ℝ × ℝ |
      11 / 4 * z.1 * scale 1 < z.1^2 - (z.2 - z.1)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hd : IsOpen {z : ℝ × ℝ |
      z.1^2 - (z.2 - z.1) < 13 / 4 * z.1 * scale 1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact ha.inter (hb.inter (hc.inter hd))

theorem region_nonempty : region.Nonempty := by
  let u := 3 / 2 * scale 0
  have hu : 0 < u := by unfold u; linarith only [scale_pos 0]
  have hv := mul_pos hu (scale_pos 1)
  have hlo : scale 0 < u := by unfold u; linarith only [scale_pos 0]
  have hhi : u < 2 * scale 0 := by unfold u; linarith only [scale_pos 0]
  refine ⟨(u, u + (u^2 - 3 * u * scale 1)), hlo, hhi, ?_, ?_⟩ <;>
    dsimp only <;> linarith only [hv]

/-- Every point in the region is realized by a different path for each
infinite binary string, all at the same endpoint rate. -/
theorem region_attained (z : ℝ × ℝ) (hz : z ∈ region) :
    ∃ a : (ℕ → Bool) → ℕ → ℕ, Function.Injective a ∧
      ∀ b, StrictMono (a b) ∧ (∀ n, 2 ≤ a b n) ∧
        HasSum (fun n => (1 : ℝ) / a b n) z.1 ∧
        HasSum (fun n => (1 : ℝ) / ((a b n : ℝ) - 1)) z.2 ∧
        Tendsto (fun n => Real.log (a b n) / ((Real.sqrt 13 - 1) / 2) ^ n)
          atTop (𝓝 (100 * Real.log 2)) := by
  let start : State 0 :=
    ⟨z.1, z.2 - z.1, hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  have h : start.u + start.T = z.2 := by change z.1 + (z.2 - z.1) = z.2; ring
  refine ⟨denominators start, distinct_paths start, fun b =>
    ⟨increasing start b, two_le start b, first_sum start b, ?_, growth start b⟩⟩
  simpa only [h] using second_sum start b

/-- The achieved integer lower bound holds at every index. -/
theorem lower_rate (b : ℕ → Bool) (n : ℕ) :
    2 ^ ⌊100 * rho ^ n⌋₊ ≤ denominators initial b n := by
  have hp := denominator_pos initial b n
  have h := (reciprocal_bounds initial b n).2
  rw [scale, ← mul_div_assoc, mul_one, div_le_div_iff₀ hp (by positivity), one_mul] at h
  have e : ⌊100 * rho ^ n⌋₊ + 1 ≤ exponent n := by unfold exponent; omega
  have hh := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) e
  rw [pow_succ] at hh
  have h' : (2 : ℝ) ^ ⌊100 * rho ^ n⌋₊ ≤ denominators initial b n := by
    linarith only [hh, h]
  exact_mod_cast h'

/-- The right-hand side of the growth question from Formal Conjectures,
specialized to an explicit attained lower bound. The first four conjuncts
are the expanded predicate `Erdos265.IsRationalPairSequence`. -/
theorem attained :
    ∃ a : ℕ → ℕ, (StrictMono a ∧ 1 ≤ a 0 ∧
      (∃ q : ℚ, HasSum (fun n => (1 : ℝ) / a n) (q : ℝ)) ∧
      (∃ q : ℚ, HasSum (fun n : {n : ℕ // a n ≠ 1} =>
        (1 : ℝ) / ((a n : ℝ) - 1)) (q : ℝ))) ∧
      ∀ᶠ n in atTop, 2 ^ ⌊100 * ((Real.sqrt 13 - 1) / 2) ^ n⌋₊ ≤ a n := by
  let b := fun _ : ℕ => false
  let a := denominators initial b
  have h (n : ℕ) : a n ≠ 1 := (show 1 < a n from two_le initial b n).ne'
  let e : ℕ ≃ {n : ℕ // a n ≠ 1} :=
    ⟨fun n => ⟨n, h n⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  refine ⟨a, ⟨increasing initial b, (show 1 < a 0 from two_le initial b 0).le,
    ⟨firstTarget, first_sum_rat b⟩, ⟨secondTarget, ?_⟩⟩,
    Filter.Eventually.of_forall (lower_rate b)⟩
  refine (Equiv.hasSum_iff e).mp ?_
  exact second_sum_rat b

end
end Erdos265
