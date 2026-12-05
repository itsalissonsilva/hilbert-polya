# Log 72. Seeking one construction for the Weil pairing

**Finding.** The target is an additive construction whose polarized determinant gives the Weil cross term, with the diagonal energies coming from the same geometry. I did not find one. The search does narrow to a single shape, and every other mechanism of positivity fails at a point that can be measured.

1. *Rigidity.* If a construction matches every cross term between disjointly supported tests, it equals $Q+V$ for one real potential $V$. A $V$ bounded above uniformly in the window is harmless: positivity then gives $Q\ge-C\|\cdot\|^2$, which already implies RH, with no largest off-line offset needed (§1). $V\ge0$ can be tested without RH on theta translates. So the diagonal requirement is a sign condition on one function, and the content of the bridge is in the cross terms.
2. *Positivity without the rulings* fails the boundedness test. A positive construction that carries the gamma and prime crossings but not the rulings must have $V\ge-\lambda_1^\circ(a)$. This bound grows: it is $1.29$ at $a=\tfrac12\log2$ and $5.85$ at $a=\tfrac12\log13$, and grows at least like $e^a/a$ in general. Positivity term by term covers Gram matrices, Dirichlet forms, local heights, covolume determinants and determinantal processes. It does worse: the Dirichlet and covolume constructions overshoot by the weighted prime count $c_a=2P_a-V_a$, with $c_a/e^a\to4$. The identity $Q_a^\circ=E_a-c_a\|\cdot\|^2$ behind this is exact; it is verified to $1.6\times10^{-16}$.
3. *Log-concave determinants with positivity-preserving maps, and point processes,* fail the sign test. The Weil cross term between two disjoint positive bumps changes sign 25 times on $(0.07,3)$. It is negative below separation $h_*=0.2812$ and at every prime-power shift, and positive in between.
4. *What survives* is a Lorentzian determinant on the Connes–Consani classes, with the rulings inside it. This is Log 70's augmented pairing, for which rigidity forces $V=0$. Its sign is the window Hodge index, which is equivalent to window positivity. In operator terms, the compressed prime-shift operator must have exactly one eigenvalue above the archimedean threshold. This is a bound of Ramanujan type.
5. *The function-field calibration* shows all of this on two curves over $\mathbb F_5$, where the surface $C\times C$ supplies the sign. The term-by-term overshoot is exactly $(2\sqrt q/(\sqrt q-1))q^K$. The cross terms oscillate in sign. The pole-free part has one negative eigenvalue. There are exact null vectors of support $2g+1$.

With Alpöge's estimate accepted, window positivity holds, so the Lorentzian determinant has the right sign. The open question here is only an independent geometric reason for it.

## Motivation

The user set the test after Logs 67 and 69. The determinant route is unbridged rather than ruled out. A real advance would be an additive construction whose polarized determinant computes the Weil cross term, with the diagonals coming from the same geometry. Matching one off-diagonal number by choosing parameters is easy. [Log 69, Proposition 31](69_explicit_p2_pair_geometries_and_index_theorems.md) shows that the blowup surface does exactly that and is circular.

Log 70 builds the augmented Néron–Severi pairing and proves that its Hodge index is equivalent to window positivity. It also gives two pincers: local axioms with an honest Euler product, and the functional equation with duality, each fail to force the sign. Log 71 shows that Riemann's $\Phi$ represents the ample class, $4D_\Phi\equiv H+V$ modulo the radical, and that determinant growth alone cannot force effectivity. [Log 70](70_cohomological_intersection_theory_on_the_arithmetic_square.md) · [Log 71](71_determinant_growth_and_the_effectivity_obstruction.md)

This log approaches the same target from the other side. It sorts candidate constructions by *where their positivity comes from* and finds the exact point where each class stops.

## 1. The target: rigidity and a one-sided diagonal

Let $B$ be a Hermitian form on tests supported in a window. Suppose $B$ is bounded by the logarithmic norm $\int\log(2+|t|)|\widehat f|^2$, as $Q$ is.

**Proposition 1 (rigidity).** If $B(f,g)=Q(f,g)$ whenever $f$ and $g$ have disjoint supports, then
$$
B(f,f)=Q(f,f)+\int V(x)\,|f(x)|^2\,dx
$$
for a real potential $V$. If $B$ is translation-invariant, $V$ is constant.

*Proof.*
- The difference $R=B-Q$ vanishes on disjointly supported pairs, so its kernel lives on the diagonal. By the structure theorem for such distributions, $R(f,g)=\sum_{j,k\le m}\int c_{jk}f^{(j)}\overline{g^{(k)}}$.
- On $e^{iTx}h$, a term with $j+k\ge1$ grows like a power of $T$, which the logarithmic bound excludes.
- The Hermitian part of a first-order term integrates by parts to a potential. $\square$

So matching *one* cross term fixes nothing. Matching *all* of them fixes the diagonal up to $V$. In Arakelov language, $V$ is the archimedean metric. Choosing diagonals separately for each pair of tests, as in Log 69's Arena 1, amounts to a $V$ that depends on the test, which is not a potential at all.

**Proposition 2 (the diagonal is one-sided).**
1. *Undershoot is refuted without RH.* Since $W*\Phi=0$, the truncation $\Phi_a$ has $Q(\Phi_a)=W(\Phi_{\mathrm{ext}}*\widetilde\Phi_{\mathrm{ext}})$, which is doubly exponentially small. Log 68 measured $Q(\Phi_a)/\|\Phi_a\|^2$ as $1.7\times10^{-6}$, $1.2\times10^{-14}$ and $5.4\times10^{-29}$ at $a=\log2$, $1$ and $\tfrac12\log13$. Translation invariance gives $B(\tau_s\Phi_a)=Q(\Phi_a)+\int V|\Phi_a(\cdot-s)|^2$, and $\Phi>0$. So positivity of $B$ forces $V*|\Phi|^2\ge0$ at every position.
2. *A bounded excess is harmless.* If $V\le M$ uniformly in the window and $B\ge0$ on every window, RH follows. Neither translation invariance of $B$ nor a largest off-line offset is needed.

*Proof.* The argument came up in review of this log. It replaces the single-quartet computation of [Log 39](39_global_operator_audit.md), repair step 3, which needed the largest offset to be attained.
- **Setup.** $B\ge0$ gives $Q(f,f)\ge-M\|f\|_2^2$ for every compact test. Restrict to pole-free tests, those with $M_-(f)=M_+(f)=0$. They form a translation-invariant space, since $M_\mp(T_tf)=e^{\mp t/2}M_\mp(f)$. On it, $Q_M=Q+M\langle\cdot,\cdot\rangle$ is a positive, translation-invariant form.
- **Boundedness.** Fix a pole-free test $g$. Cauchy–Schwarz and translation invariance give $|Q_M(T_tg,g)|\le Q_M(g,g)$. Once $|t|$ exceeds the diameter of $\operatorname{supp}g$, the $L^2$ cross term vanishes. So the Weil correlation $F_g(t)=Q(T_tg,g)$ is bounded on $[0,\infty)$, and its Laplace transform is holomorphic on $\Re s>0$.
- **Explicit formula.** With $z_\rho=(\rho-\tfrac12)/i$,
  $$F_g(t)=\sum_\rho m_\rho\,\widehat g(z_\rho)\overline{\widehat g(\bar z_\rho)}\,e^{iz_\rho t},$$
  absolutely convergent. The pole terms vanish because $\widehat g(\pm i/2)=0$. For $\Re s>\tfrac12$ the Laplace transform is $\sum_\rho m_\rho\widehat g(z_\rho)\overline{\widehat g(\bar z_\rho)}/(s-(\rho-\tfrac12))$, which is meromorphic on $\mathbb C$.
- **Contradiction.** An off-line zero has a quartet member with $\Re(\rho-\tfrac12)>0$. Take $g=(d^2/dx^2-\tfrac14)h$ with $\widehat h(z_\rho)\widehat h(\bar z_\rho)\ne0$. Then $g$ is pole-free, and the residue at $\rho-\tfrac12$ is nonzero. This contradicts holomorphy on $\Re s>0$.

Each off-line zero is excluded on its own. $\square$

Bounded Weil correlations are thus equivalent to RH. The converse holds termwise. This is the correlation-function counterpart of Suzuki's criterion "RH iff $\Psi=O(1)$" (arXiv:2206.03682, Theorem 1.6), and it rests on the same Laplace-transform mechanism.

So "diagonals from the same geometry" means: a potential that is nonnegative at the scale of $\Phi$ and bounded above uniformly in the window. Positive translates of $\Phi$ test the first condition. [Log 68, §6](68_connes_spectral_route_on_the_window_weil_form.md) Only the uniform upper bound matters for RH. That makes §2's finding, that every positive construction without the rulings needs an excess growing with the window, the operative obstruction. The research question is whether a coupled construction keeps the excess bounded.

## 2. Attempt A: positivity term by term

Write $J(h)=e^{-h/2}/(1-e^{-2h})$, $w_n=\Lambda(n)n^{-1/2}$ and $P_a=\sum_{\log n<2a}w_n$. Let $V_a=\beta_r+\int_0^{2a}(1/h-2J)\,dh$, with $r=2a$ and $\beta_r=-\gamma_E-\log(2\pi r)$. On the window, with zero extension, the pole-free form splits exactly:
$$
Q_a^\circ(f)=E_a(f)-c_a\|f\|^2,\qquad
E_a(f)=\int_0^{2a}J(h)\,\|f-\tau_hf\|^2dh+\sum_{\log n<2a}w_n\,\|f-\tau_{\log n}f\|^2,
$$
$$
c_a=2P_a-V_a. \tag{A}
$$

$E_a$ is the Dirichlet form of the jump measure $\mu=J\,dh+\sum_nw_n(\delta_{\log n}+\delta_{-\log n})$. This is [Log 59, §2](59_suzuki_continuation_and_the_signed_surplus.md)'s $d\mu$, and it is positive. Its cross terms are exactly those of $Q^\circ$, so rigidity applies with $V=c_a$. The probe checks (A) against the Log 68 assembly on a cubic test at $a=0.85$: both sides equal $-1.654131017043121$, a difference of $1.6\times10^{-16}$.

**Proposition 3.** Suppose a positive, translation-invariant construction $B$ matches every cross term of $Q_a^\circ$ but carries no ruling terms.
1. $B=Q_a^\circ+V$ with $V\ge-\lambda_1^\circ(a)$, where $\lambda_1^\circ$ is the lowest eigenvalue of $Q_a^\circ$.
2. If the positivity is term by term, with one prime power per positive piece, then $V\ge P_a$.
3. If every piece is positive-definite on the whole line, then $V\ge2P_a$. The Dirichlet form (A) attains $V=c_a=2P_a-V_a$.

*Proof.*
1. Rigidity gives $B=Q_a^\circ+V$ with $V$ constant. Evaluating on the Perron–Frobenius ground state $e_1^\circ$ of Log 68, Proposition 3, gives $0\le B(e_1^\circ)=\lambda_1^\circ+V$.
2. A piece carrying the shift $\log n$ has the form $V_n-w_n(\tau_{\log n}+\tau_{\log n}^*)$, compressed to the window. For $\log n<2a$ the compressed operator $\tau_{\log n}+\tau_{\log n}^*$ has an eigenvalue $\ge1$: test it on $u+\tau_{\log n}u$ with $u$ supported in the overlap. So $V_n\ge w_n$.
3. For pieces positive-definite on the line, take $t=0$ in Bochner's theorem, where every $\cos(t\log n)=1$. $\square$

Log 68 measured $-\lambda_1^\circ(a)=1.29$, $1.99$, $2.84$, $3.57$, $4.31$ and $5.85$ at $a=\tfrac12\log2$, $0.5$, $\log2$, $0.85$, $1$ and $\tfrac12\log13$. To see that it is unbounded, test the fixed positive profile $f=a^{-1/2}\varphi(x/a)$, with $\varphi(s)=1-s^2$ normalized. Its prime-shift energy $2\sum_nw_nC_f(\log n)$ is $4.7$, $11.5$, $24.2$ and $48.3$ at $a=2$, $3$, $4$ and $5$, about $1.7\,e^a/a$, as the prime number theorem predicts. Its archimedean terms are $O(\log a)$. So every positive construction without the rulings has a $V$ that grows with the window. This is Log 66 §3's divergence, now as an exact eigenvalue bound.

Term-by-term positivity does worse. It covers four constructions.
- **Gram realizations and local heights.** Each prime enters through its own positive piece.
- **Determinantal processes.** Since $K-K^2\ge0$, the diagonal is at least the total cross mass.
- **Covolume determinants.** These are Arakelov $h^0$ under a change of metric, and Alpöge-type Gram determinants. If a family of sections has Gram matrix $G(\varphi)$ under the metric $e^{-\varphi}$, then $-\partial^2\log\det G$ equals the variance of $\varphi$ under the determinantal process of the Bergman kernel $B$:
$$
-\partial^2\log\det G=\tfrac12\iint|\varphi(x)-\varphi(y)|^2|B(x,y)|^2\,dx\,dy .
$$
  This is a Dirichlet form whose diagonal equals its cross mass, by the reproducing property. So even a covolume determinant that carries every gamma and prime crossing lands on $E_a=Q_a^\circ+c_a$.
- **The termwise Dirichlet construction itself.**

None of these can contain the rulings, whose kernel $2\cosh((x-y)/2)$ is an indefinite form of rank two.

| $a$ | $P_a$ | $2e^a$ | $V_a$ | $c_a$ | $c_a/e^a$ |
|---|---|---|---|---|---|
| $\tfrac12\log2$ | $0$ | $2.83$ | $-2.378$ | $2.378$ | $1.68$ |
| $0.5$ | $0.490$ | $3.30$ | $-2.875$ | $3.855$ | $2.34$ |
| $\log2$ | $1.124$ | $4.00$ | $-3.346$ | $5.595$ | $2.80$ |
| $1$ | $2.926$ | $5.44$ | $-3.895$ | $9.748$ | $3.59$ |
| $\tfrac12\log13$ | $4.260$ | $7.21$ | $-4.261$ | $12.78$ | $3.55$ |
| $2$ | $12.19$ | $14.8$ | $-4.831$ | $29.21$ | $3.95$ |
| $3$ | $37.60$ | $40.2$ | $-5.173$ | $80.36$ | $4.00$ |
| $5$ | $294.0$ | $296.8$ | $-5.345$ | $593.4$ | $4.00$ |

The Dirichlet overshoot grows like $4e^a$. So term-by-term positivity proves only $Q+c_a\ge0$, with a $V$ that grows with the window. That is exactly the kind of $V$ that could hide an off-line zero. In the language of Log 70 §2, the term-by-term diagonal is the regularized genus: $c_a$ is the weighted count of points in the window.

## 3. Attempt B: log-concave determinants and point processes

Suppose $\chi(f)=\log\det(A_0+A_f)$, with $f\mapsto A_f$ linear and positivity preserving ($f\ge0\Rightarrow A_f\ge0$). Then $\partial^2\chi=-\operatorname{Tr}(A_0^{-1}A_fA_0^{-1}A_g)$. This is a trace of a product of positive operators, so it has one fixed sign on every pair of positive tests. Determinantal and permanental processes have the same property: their covariances of positive linear statistics are $\le0$ and $\ge0$ respectively.

**Proposition 4.** No such construction reproduces $\pm Q$ on disjointly supported positive tests. The Weil cross term takes both signs there.

The probe uses a positive bump $f$ of half-width $0.03$ with $\|f\|_2=1$ (so $\int f=0.192$) and computes
$$
Q(f,\tau_df)=\int C_f(s)\bigl[2\cosh\tfrac{d+s}2-J(d+s)\bigr]ds-\sum_nw_n\,C_f(\log n-d).
$$
- The continuous kernel $2\cosh(h/2)-J(h)$ changes sign at $h_*=0.28120$.
- The full cross term is negative at $d=0.1$ ($-0.123$) and $0.2$ ($-0.027$), and positive at $0.3$ ($+0.004$), $0.5$ ($+0.031$) and $1.0$ ($+0.057$).
- It is negative at every prime-power shift: $-0.447$ at $\log2$, $-0.573$ at $\log3$, $-0.274$ at $\log4$, $-0.638$ at $\log5$ and $\log7$, $-0.141$ at $\log8$, $-0.256$ at $\log9$, $-0.601$ at $\log11$, $-0.579$ at $\log13$ and $-0.536$ at $\log17$.
- On a grid of step $0.005$ in $(0.07,3)$ it changes sign 25 times.

A *point process* whose linear-statistic variance equals $Q$ is impossible for a separate reason. Its pair correlation would carry the negative atoms $-w_n\delta_{\pm\log n}$, and a pair correlation must be a nonnegative measure.

The additive Sonin compressions of Logs 20–24 were positive compressions of exactly this kind. Proposition 4 and the negative pointwise symbol of [Logs 29–30](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md) explain why they failed.

So a determinant realization must send some effective classes to operators that are not positive. Frobenius acting on $H^1$ is the model: it is unitary up to scale, not positive.

## 4. Attempt C: a Lorentzian determinant with the rulings inside

What remains is Log 70's augmented pairing on $\mathcal N_a=\operatorname{Dom}(Q_a)\oplus\mathbb RH\oplus\mathbb RV$. In it the rulings form a hyperbolic plane, and the classes $D_f$ pair by $-Q^\circ$. It carries every cross term, the ruling ones included, and rigidity leaves $V=0$. Its polarized determinant is Lorentzian: on any plane containing an ample class, the $2\times2$ Gram determinant is $\le0$ exactly when the Hodge index holds. Log 70, Theorem 32 shows this is equivalent to $Q_a\ge0$. Log 71 shows that $4D_\Phi$ represents the ample class $H+V$ modulo the radical.

In terms of (A), with the compressed prime-shift operator
$$
\mathcal A_a=\sum_{\log n<2a}w_n\,(\tau_{\log n}+\tau_{\log n}^*)
$$
and the archimedean Dirichlet form $D_{\mathrm{arch}}$, one has $Q_a^\circ=D_{\mathrm{arch}}+V_a-\mathcal A_a$. So the window Hodge index (one negative eigenvalue of $Q_a^\circ$) holds exactly when $\mathcal A_a-D_{\mathrm{arch}}$ has a single eigenvalue above the threshold $V_a$.

At $a=\tfrac12\log13$ (Log 68, $D=190$):
- the top eigenvalue is $V_a-\lambda_1^\circ=-4.261+5.851=1.590$;
- the next is $V_a-\lambda_2^\circ$, which sits below the threshold by only $8\times10^{-52}$.

This has the shape of a Ramanujan bound: one trivial eigenvalue, with the rest below a fixed threshold. For finite graphs, RH for the Ihara zeta function is equivalent to the Ramanujan bound. Known bounds of this kind for Hecke operators (Deligne) are local in $p$, while this one couples all primes below $e^{2a}$ at once, which is the global coupling that Log 66 §3 and Log 70's first pincer point to. To prove $Q_a\ge0$, Log 59's two parity margins are needed as well (Log 68, Proposition 5).

## 5. Function-field calibration

For a curve over $\mathbb F_q$ of genus $g$, put a test on the degrees $|m|\le K$:
- the Weil form is $Q_{mn}=q^{-|k|/2}s_{|k|}$, with $k=m-n$, $s_0=2g$ and $s_k=\sum_j\alpha_j^k$;
- the rulings are $\Pi_{mn}=q^{k/2}+q^{-k/2}$;
- the pole-free part $Q^\circ=Q-\Pi$ has off-diagonal entries $-q^{-k/2}N_k$ and diagonal $2g-2$.

So point counts play the role of the jump measure $\mu$, degrees the role of the pole term, and $2g-2$ the role of $V_a$. The surface $C\times C$ is the one construction here, and its Hodge index is a theorem. The probe takes $E:y^2=x^3+x+1$ (genus 1) and $C:y^2=x^5+x^2+1$ (genus 2, distinct Frobenius angles) over $\mathbb F_5$. Their point counts $N_1,\dots,N_6$ are $9,27,108,675,3069,15552$ and $5,25,110,705,3225,15670$. For $K=4,8,12$:
- $Q\ge0$ with rank exactly $2g$, and $|\alpha_j|=\sqrt5$;
- $Q^\circ$ has off-diagonal entries $\le0$, a strictly positive Perron–Frobenius ground state, and **exactly one** negative eigenvalue ($-788.8$, $-4.883\times10^5$, $-3.052\times10^8$ for $E$);
- the identity $Q^\circ=E_K-V_K$ holds, with term-by-term overshoot $V_K=2\sum_{k\le2K}q^{-k/2}N_k+2-2g$. The ratio $V_K/q^K$ is $3.6156$, $3.61803$, $3.61803$, and $2\sqrt5/(\sqrt5-1)=3.618034$;
- the cross terms $q^{-k/2}s_k$ oscillate in sign (for $E$: $--+-++-+\dots$);
- the polynomial $\prod_j(z-e^{i\theta_j})$ gives an exact null vector supported on $2g+1$ degrees, with $Q$-value $10^{-15}$. This is the function-field theta probe, and it measures any $V$ exactly.

So the term-by-term overshoot and the oscillating effective cross terms are not artifacts of $\mathbb Q$. They are present where the construction is known to exist. There, the Lefschetz identity $N_k=q^k+1-s_k$ makes the ruling mass cancel the point-count mass up to the trace on $H^1$. That trace is bounded by $\dim H^1=2g$, and that bound is the Weil bound. Over $\mathbb Q$ the corresponding identity is the explicit formula, and the trace on $H^1$ is the zero sum. Its dimension is infinite, which is Log 70's infinite-genus trap stated as a count.

## 6. What the construction must be

Putting §§1–5 together:
1. The pairing is forced. Rigidity leaves only the Connes–Consani correspondence pairing, which already carries every cross term, rulings included.
2. The determinant cannot be a covolume, Gram or log-concave determinant of positive operators, and it cannot leave out the rulings. Without the rulings it must overshoot by at least $-\lambda_1^\circ(a)$, and by $c_a\sim4e^a$ for covolume and Dirichlet constructions (§2). Determinants of positive operators have the wrong cross sign (§3).
3. It must be Lorentzian, with the rulings as its hyperbolic part (§4). Its sign is a single statement: the compressed prime-shift operator has one eigenvalue above the archimedean threshold on every window.
4. In the function-field case this sign comes from Riemann–Roch on $C\times C$. The cancellation it encodes is Lefschetz plus a finite $\dim H^1$. Over $\mathbb Q$ the same cancellation must hold to within $\lambda_1(a)$, which Log 68 measured as $4.3\times10^{-20}$ at $a=0.85$, with $\dim H^1=\infty$. Log 70's first pincer shows the sensitivity directly: changing $\Lambda(2)$ by a relative $10^{-18}$ already breaks the index at that window.

## 7. Next steps

1. **The Ramanujan form of the window index.** Look for a mechanism that bounds the nontrivial spectrum of $\mathcal A_a-D_{\mathrm{arch}}$. Local Hecke bounds will not do (§4). It has to be a mechanism in which all primes below $e^{2a}$ act together.
2. **Test proposals against the four findings.** Any new geometry should be checked for:
   - effective cross terms that change sign (§3);
   - a positive part of counting type with overshoot exactly $c_a$ (§2);
   - rulings inside a Lorentzian determinant (§4);
   - a nonnegative, bounded $V$ on theta translates (§1).

   Proposition 1 makes these checks complete for the pairing.
3. **A finite-genus dictionary.** In the function-field calibration, rescaling degrees to $x=k\log q$ turns point counts into a jump measure, degrees into $2\cosh(x/2)$, and $2g-2$ into the diagonal. A family of curves over $\mathbb F_q$ whose rescaled forms converge on each window would be Log 70's finite-genus sequence. Integrality of $N_k$ is what such a family would add beyond Log 70's first pincer.

## Sources

- Probe and data: [`scripts/one_construction_probe.py`](../scripts/one_construction_probe.py) · [`data/one_construction_probe.json`](../data/one_construction_probe.json). The probe uses the Log 68 assembly in [`scripts/connes_window_bottom_probe.py`](../scripts/connes_window_bottom_probe.py).
- Ihara zeta functions and the Ramanujan bound: A. Terras, *Zeta Functions of Graphs*, Cambridge University Press, 2011.
- Weil's proof through the surface $C\times C$, and its intersection numbers: [Hallouin–Perret, §2.1](https://arxiv.org/pdf/1409.2357#page=6), as used in [Log 66](66_arakelov_intersections_and_the_weil_form.md).
