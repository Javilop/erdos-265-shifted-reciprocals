# The two metric thresholds and the size of the exceptional sets

For [5yvyjj](https://erdosproblemaday.com/submission/5yvyjj), the Lean proof concerns Proposition 3. This guide checks the separate analytic steps in §§4–9 and derives a Hausdorff dimension bound for growth strictly beyond either threshold. All target-space estimates below allow exceptional rational vectors.

## Construction and volume

In [§4](paper.tex#L128-L154) the derivative of $x/(1+h_jx)$ has Taylor coefficients $(i+1)(-h_j)^i$. Subtracting the last row from the others leaves the constant column supported on that row. Thus its complementary minor is invertible. This gives $(q,w)=(d,1)$ for the full map and $(d-1,2)$ for the differences. Both thresholds solve

$$
\sum_{j=1}^q c_j\gamma^j=q+w,\qquad
c_j=1\ (j<q),\quad c_q=w.
$$

In [the rounding step](paper.tex#L157-L180), within the box $|t_i-x_i|\le x_q/4$ and for small initial scale, each $|t_i-t_j|$ is comparable with $\max(x_i,x_j)$. This controls all the ratios in Cramer's rule. The perturbation is $O(Lx_q^\gamma)=o(x_q)$ for fixed $L$. In the sweep of $t_1$ the exponent of $x_1$ in the lower bound is

$$
w\gamma^q+\sum_{j=1}^{q-1}\gamma^j-(w+q-2)=2 .
$$

Since $t_1/x_1\to1$, the sweep of $1/t_1$ has length at least a constant times $L^w$. For $q=1$ the new leading coordinate is $z$ itself. At a reset in [§9](paper.tex#L264-L281), the even block is finite and chosen after fixing the current open state. Its first-coordinate sum can reach the required interval while its difference-coordinate sum is arbitrarily small. The factor of two allowed in the leading coordinate preserves strict increase of the odd sequence. Once a recorded odd denominator exceeds all earlier evens, every subsequent denominator exceeds it. This fixes its sorted index. For fixed earlier blocks that index differs from the odd index by a constant, so any prescribed $\varepsilon_n\to0$ permits the next record. In the final sorted sequence, if $e$ even terms strictly precede $a_n$, then $a_n\le o_{n-e}$ even when $a_n$ itself is even. This gives decay by $O(\sigma_d^{-e})$.

The [volume estimate](paper.tex#L183-L204) uses the augmented map only on strictly interior variables. At an extremum on a fibre, $q+1$ distinct positive interior values would give an invertible augmented Jacobian and allow the last coordinate to increase while fixing the first $q$. After grouping repeated free values, the ordered values satisfy $y_i\le U_i$ because only $i-1$ slots can exceed $U_i$. At full dimension the determinant is bounded by

$$
C\prod_i y_i^{w-1}\prod_{i<j}|y_j-y_i|\le C\prod_i y_i^{w+q-i-1}.
$$

The integral of this over the box supplies the full product in §6. Interior points map to interior points by local invertibility. Thus the image boundary comes from at most $(q-1)$-dimensional faces even with overlapping charts. All those faces lie in bounded subsets of affine spaces with uniform mesh bounds. This gives the additive $O(\epsilon)$ term, also for $q=1$.

## The almost-everywhere step

Use [the notation of §7](paper.tex#L207-L233). For $w=1$ choose rational $\tau>0$ small enough that $\sum a_i^{-(1-\tau)}<\infty$ and bound each later reciprocal by $a_j^{-\tau}a_i^{-(1-\tau)}$. For $w\ge2$ sum over all integers beyond $a_j$. The resulting countably many classes and all finite prefixes may be handled separately. Within one class, for each $(n,p)$ the exceptional cover already includes **all** continuations with $P_n=p$ and $Z_n\ge t$. The summable estimate permits a common null set for all expansions, avoiding any union over individual sequences.

For [§8](paper.tex#L236-L261), every term of $Q_{n+\ell}$ uses an index at most $n+K$ and every term of $Q_n$ uses one at least $n$. This gives the claimed contraction in a long step. Since $P_n\gg n\log n$, first $E_n=O(P_n)$, then the bounded stepwise multiplication gives $\log P_n=O(n)$ and hence $E_n=O(n^2)$. The positive increments of the normalized values on visited indices are summable. Infinitely many long steps force the limit to vanish, and bounded gaps and monotonicity of the unnormalized sequence fill in the omitted indices. Otherwise all sufficiently large indices are visited. The final averaging relation for $p_n$ uses positive weights adding to one. Along a subsequence realizing the limsup, a fixed deficit in any successor would contradict that averaging relation. This identifies the limsup from $R$, and the same argument gives the liminf. For the projected map, a positive limit at $\sigma_d$ would force fast growth, excluded at almost every target by the smaller full-map threshold.

## Additional consequence for exceptional targets

Fix $\beta>\gamma$ and put

$$
\lambda_\beta = \sum_{j=1}^q c_j\beta^j-(q+w-1)>1 .
$$

In the curve lemma's class of expansions, the set of targets admitting an expansion with $\limsup(\log a_n)^{1/n}\ge\beta$ has Hausdorff dimension at most $q-1+1/\lambda_\beta$.

Indeed take $1<\lambda<\lambda_\beta$ and choose $1<\xi<\beta$ so $\sum c_j\xi^j=q+w-1+\lambda$. Choose $K$ so $1+K\lambda/\tau\le\xi^{K-q+1}$. If eventually $Z_n\le\lambda P_n$, form $Q_n$ with $\xi$ in place of $\gamma$. The telescoping identity becomes $Q_{n+1}-\xi Q_n=D_n-\lambda P_n$. Use a single step when this is nonpositive. Otherwise $b_{n+K}\le\lambda P_n/\tau$, so $P_{n+K}\le(1+K\lambda/\tau)P_n$, and the long step again never increases $Q_n/\xi^n$. Monotonicity and bounded gaps give $P_n=O(\xi^n)$, a contradiction. Here the index gaps are at most $K$ and $Q_n$ dominates a fixed positive multiple of $P_n$. Starting beyond any fixed initial segment changes the limsup base by no factor. The Hausdorff dimension bound persists under the resulting countable union of translates.

Thus infinitely often $Z_n>\lambda p$ with $P_n=p$. Put $t=\lfloor\lambda p\rfloor$. The volume estimate in §7 holds also for the $2^{-t}$-neighbourhood of the possible tails, by using $B+1$ in place of $B$ in the thickening. Disjoint balls of radius $2^{-t-1}$ centred on a maximal $2^{-t}$-separated subset therefore give a cover by $O((1+t)^q2^{(q-1)t})$ balls of radius $2^{-t}$. The prefix count can be sharpened here to $2^p\binom{p-1}{n-1}$ by counting compositions of $p$. Uniformly for $p\gg n\log n$, the binomial factor is $2^{o(p)}$, since $\log\binom pn\le n\log(ep/n)$. For any $s>q-1+1/\lambda$ the total $s$-cost converges by the negative exponent $p+(q-1-s)t+o(p)$ and at most $p$ choices of $n$ per $p$. Now let $\lambda$ increase to $\lambda_\beta$. The covering exponent varies continuously with $\lambda$, so the bound holds also at the limiting value.

For fast expansions use $q=d,w=1$. For arbitrary expansions use the difference coordinates with $q=d-1,w=2$ and add one dimension for the remaining coordinate. This follows by covering a bounded interval over each ball by $O(2^t)$ intervals at the same scale, then exhausting the line. In particular at $d=2,\beta=2$ the respective upper bounds are $5/4$ and $3/2$. These bounds leave the question for prescribed rational targets open.

---

Javi Lopez · 28 December 2026. Prepared with OpenAI Codex. These are written arguments supplementing the [article as originally submitted](https://github.com/Javilop/erdos-265-shifted-reciprocals/blob/d521ef3aa47feb6caa159c47cc8d721d0777cc89/paper.pdf). The additional consequences here are outside the Lean verification. No priority claim is made for them.
