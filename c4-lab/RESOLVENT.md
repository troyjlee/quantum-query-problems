# Optional route through the existing resolvent

This is a mathematical derivation for review, outside the Lean-checked starter. It changes the comparison map. It uses the local interpolation and commutator lemmas of Sections 4–5 and the resolvent and partial-star estimates of Section 6. Those inputs still require formal proofs. It gives the same endpoint estimates as the time evolution in Section 7 without a time integral. The draft in `manuscript/` retains the original argument.

## 1. Definitions and prerequisites

Use $p=n^{-2/3}/100$, $t=n^{-1/4}$, and $R=1/t$. Write

\[
 F_C=(I+tH_C)^{-1},\qquad h_C=F_C f,\qquad q_C=[Q_e,F_C]f.
\]

In Lee’s code this is `rectAvg n (qOf n) R C`. Use a new $R$, since `ROf` is tuned to Lee’s earlier proof. The new map takes block $C$ to $T_CF_C f$ with the quadratic $T_C$. For the L2 norm under the mixture use the same normalization as `Lower/QueryError.lean`. The identity `rectAvg_phase_comm` gives
\[
 (I+tH_C)q_C=t a_C,\qquad a_C=w_C(e)K_e h_C,\qquad K_e=[D_e,Q_e].
\]
Check the sign by multiplying $Q_e F_C-F_C Q_e$ on the left by $I+tH_C$.

Fix one admissible family as defined in Section 6. Normalize $\|f\|^2+n^{-10}\|f\|_\infty^2\le1$. Use the arrays $\mathcal D_r g$ and energies of Section 7, including all repetitions of a rectangle. Write $P_r(g)=\|\mathcal D_r g\|$ and
\[
 B_r(g)^2=P_r(g)^2+t\,\mathcal E_r(g).
\]
Thus $\sqrt{\mathcal E_r(g)}\le B_r(g)/\sqrt t$. Write $F$ for the block diagonal inverse on the relevant array. For any array $v$, the energy norm of $Fv$ is $\langle v,Fv\rangle^{1/2}\le\|v\|$. This follows by multiplying $(I+t\mathbf H)Fv=v$ against $Fv$.

Supremum contraction gives $\|h_C\|_\infty\le n^5$ and $\|q_C\|_\infty\le 2n^5$ for each block. The exponential degree tail in Section 5 absorbs every fixed polynomial factor in the error. One may use Lee’s cutoff instead, provided the interaction estimate and exponential tail use that same cutoff. The only size conditions here are $p\Delta^2=O(1)$ and superpolynomial decay of the exceptional mass. All negligible terms below can be taken as $O(\xi)$, $\xi=n^{-20}$, for sufficiently large $n$.

## 2. Shared-star estimates before moving differences

For a partial sum $L$ of $H_C=H$, set $F_L=(I+tL)^{-1}$. Section 6’s quadratic-form estimate gives
\[
 \|Lg\|^2\lesssim \|Hg\|^2+\langle g,Hg\rangle+\rho^2\|g\|_\infty^2 .
\]
Putting $g=F_C u$, use $t H F_C=I-F_C$ and $t\langle g,Hg\rangle\le\|u\|^2$ to obtain
\[
 \|(I+tL)F_Cu\|\lesssim \|u\|+\rho\|u\|_\infty .
\]
For $u=F_C v$, self-adjointness yields
$\|u\|^2=\langle F_Lv,(I+tL)F_Cu\rangle$.
Use Cauchy–Schwarz, supremum contraction, and absorb half the square to get
\[
 \|F_Cv\|^2\lesssim\|F_Lv\|^2+\rho^2\|v\|_\infty^2.
\]
This argument does not assume squaring preserves matrix order.

For fixed $i$, let $L$ sum the distinct first star $u$ and second star $v(i)$. Put $g=D_i f$. Sum the last display for $v=D_jg$ over the allowed second slots. By injectivity and the first resolvent sum in Section 6 the result is at most a constant times
\[
 \mathcal E_L(F_Lg)+n\rho^2\|f\|_\infty^2
 \le t^{-1}\langle g,F_{L_u}g\rangle+n\rho^2\|f\|_\infty^2.
\]
Sum in $i$ using `starAvg_block` or the second resolvent sum. This proves
$\|F\mathcal D_2 f\|\lesssim t^{-1}$ with $f$ repeated at every rectangle.
For one difference, use the energy norm identity and $F_C\preceq F_{L_u}$ on first slots, repeated at most $n$ times. For second slots, group by $i$ and use $F_C\preceq F_{L_{v(i)}}$ in each group. The second resolvent sum gives
\[
 \langle\mathcal D_1 f,F\mathcal D_1 f\rangle\lesssim n/t.
\]

## 3. Moving the differences

Let $\mathcal R_r(g)$ be the array of commutators $[H_C,D]g_C$ for the products $D$ of order $r$. Section 5 implies, for $g=h,q$,
\[
\begin{aligned}
 \|\mathcal R_1(g)\|&\lesssim P_1(g)+\sqrt{p/t}\,B_0(g)+\xi,\\
 \|\mathcal R_2(g)\|&\lesssim P_2(g)+\sqrt p\,P_1(g)+pP_0(g)
       +(p/\sqrt t)B_0(g)+\sqrt{p/t}\,B_1(g)+\xi .
\end{aligned}
\]
If $(I+tH_C)g_C=b_C$, multiplication by $D$ gives exactly
\[
 \mathcal D_r g= F\mathcal D_r b+t F\mathcal R_r(g).
\]
At order one take the energy norm. At order two take the ordinary norm. Whenever $O(t)P_r(g)$ occurs on the right, absorb it for sufficiently large $n$, since the implicit constant is uniform and $P_r\le B_r$.

For $h$ the order-zero energy norm is at most $n$. At order one Section 2 above gives
\[
 B_1(h)\lesssim \sqrt{n/t}+n\sqrt{pt}+\xi=O(n^{5/8}).
\]
At order two it gives
\[
 P_2(h)\lesssim t^{-1}+t\left(
   \sqrt p\,n^{5/8}+pn+(p/\sqrt t)n+\sqrt{p/t}\,n^{5/8}+\xi
 \right)=O(n^{1/4}).
\]

For $q$ assume that neither recorded slot equals $e$. By the three query commutator estimates of Section 5,
\[
 P_0(a)\lesssim n\sqrt p,\quad
 P_1(a)\lesssim\sqrt p\,P_1(h)+np,\quad
 P_2(a)\lesssim\sqrt p\,P_2(h)+pP_1(h)+np^{3/2}.
\]
The last expansion is exactly the order of factors of `source_two`. Use $b=t a$ in the preceding equation. It yields
\[
\begin{aligned}
 B_0(q)&\lesssim tn\sqrt p=O(n^{5/12}),\\
 B_1(q)&\lesssim t(\sqrt p\,n^{5/8}+np+\sqrt{p/t}\,n^{5/12}+\xi)
               =O(n^{1/12}),\\
 P_2(q)&\lesssim t\big(\sqrt p\,n^{1/4}+p n^{5/8}+np^{3/2}
  +\sqrt p\,n^{1/12}+p n^{5/12}
  +(p/\sqrt t)n^{5/12}+\sqrt{p/t}\,n^{1/12}+\xi\big)
               =O(n^{-1/4}).
\end{aligned}
\]
In the last parentheses the seven exponents are $-1/12,-1/24,0,-1/4,-1/4,-1/8,-1/8$. Squaring gives the three required bounds $O(n^{5/6}), O(n^{1/6}), O(n^{-1/2})$ on one family.

## 4. Interface to the existing formalization

Use the partition and pair orientations of Section 8. Before averaging, the through-rectangle contribution from the local discrepancy is $O(p^{-2}n^{1/2})$. The one-endpoint query contribution is
$O(n(n^{5/6}+p^{-1}n^{1/6}+p^{-2}n^{-1/2}))$. For the through-rectangle query error, a pair containing $e$ must use $D_eD_i$, whose norm on $q_C$ is bounded by the first difference at $i$. This gives $O(n^{3/2})$ for that part. All contributions are $O(n^{11/6})$. Divide by $\binom n2^2$ and rescale $f$ to get the $O(n^{-13/6})$ squared bound with the stated supremum correction.

This derivation is an alternative to formalizing the heat flow. It does not identify the two operators. It leaves the substantive obligations of proving the shared-star inequalities, the second-order commutator estimates, the weighted local comparisons and the family counting in Lean. The existing verification of the old exponent alone supplies none of the new endpoint claims.
