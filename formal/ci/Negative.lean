import Erdos265
open Erdos265 Filter Topology

/- Four deliberately invalid attempts to reuse a proved statement.
This file is outside the library and is expected to be rejected by Lean. -/

example (b : ℕ → Bool) :
    HasSum (fun n => (1 : ℝ) / denominators initial b n) ((firstTarget : ℝ) + 1) :=
  first_sum_rat b -- REJECT

example (b : ℕ → Bool) :
    HasSum (fun n => (1 : ℝ) / ((denominators initial b n : ℝ) - 2)) (secondTarget : ℝ) :=
  second_sum_rat b -- REJECT

example (b : ℕ → Bool) :
    Tendsto (fun n => Real.log (denominators initial b n) / rho ^ n) atTop
      (𝓝 (101 * Real.log 2)) :=
  growth initial b -- REJECT

example (b : ℕ → Bool) (n : ℕ) :
    2 ^ ⌊100 * ((3 : ℝ) / 2) ^ n⌋₊ ≤ denominators initial b n :=
  lower_rate b n -- REJECT
