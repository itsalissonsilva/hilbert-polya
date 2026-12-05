# Log 73. The window index as a Ramanujan bound

**Finding.** On each window, the Hodge index of Logs 68, 70 and 72 is a one-sided bound of Ramanujan type for the compressed prime-shift operator. The operator has one "trivial" eigenvalue: its eigenvector is the positive Perron–Frobenius state, and it sits well above the archimedean threshold. Every other eigenvalue lies below the threshold. Five properties are established.

1. **Interlacing.** The bound is pinned between consecutive eigenvalues of the Weil form, because the rulings have rank two.
2. **Saturation** (proved unconditionally). Below the threshold the spectrum piles up against it, like Alon–Boppana for graphs. The pile-up comes from the window truncations of the global theta null vectors $p(i\,d/dx)\Phi$. The cluster is measured: the first three even eigenvectors span the truncations of $\Phi,\Phi'',\Phi''''$ up to principal angles with $1-\cos^2$ equal to $1.7\times10^{-18}$, $8.8\times10^{-10}$ and $4.4\times10^{-3}$ at $a=\tfrac12\log13$.
3. **Strictness.** With window positivity granted, which Alpöge's estimate supplies, the threshold is never attained. Over a function field it is attained with multiplicity exactly $2K+1-(2g+2)$, which is the difference between finite and infinite genus.
4. **Slack is enough.** A version with a bounded slack, uniform in the window, would still give RH. The proof uses odd translates of a detecting test and Landau's theorem, and needs no largest off-line offset.
5. **The bound is arithmetically rigid.**
   - Moving the single prime $11$ by $10^{-20}$ in $\log$ breaks positivity on $[-\tfrac12\log13,\tfrac12\log13]$. Moving it by $10^{-10}$ adds six eigenvalues above the threshold.
   - Cramér random primes violate even the version with slack, increasingly with the window. The second eigenvalue moves from about $-1$ at $a=\tfrac12\log13$ to between $-3.3$ and $-5.2$ at $a=3$.

   So the probabilistic mechanism that makes random graphs nearly Ramanujan cannot be the explanation here.

The Ramanujan form organizes the problem but does not by itself supply a proof mechanism. The known sources of Ramanujan bounds are geometry, interlacing families, randomness and the trace method. Over $\mathbb Q$ these are, respectively: the target itself; aimed at a different statement; ruled out; and equivalent to RH.

## Motivation

Log 72 left one shape for the missing construction: a Lorentzian determinant with the rulings inside. Its sign is a single spectral statement about the prime shifts. The user asked to pursue that statement. For finite graphs, RH for the Ihara zeta function is equivalent to the Ramanujan bound on the adjacency spectrum, and the theory of Ramanujan graphs offers several independent ways to prove such bounds. This log asks which of these structures the window operator shares, and which mechanisms could transfer. [Log 72, §4](72_seeking_one_construction_for_the_weil_pairing.md)

## 1. The Ramanujan form

Write $w_n=\Lambda(n)n^{-1/2}$. Let $\mathcal A_a=\sum_{\log n<2a}w_n(\tau_{\log n}+\tau_{\log n}^*)$, compressed to $L^2(-a,a)$, and let $D_{\mathrm{arch}}$ and $V_a$ be the archimedean Dirichlet form and threshold of Log 72 (A). Then
$$
Q_a^\circ=D_{\mathrm{arch}}+V_a-\mathcal A_a,\qquad\text{so}\qquad \mathcal A_a-D_{\mathrm{arch}}=V_a-Q_a^\circ .
$$
The window Hodge index (one negative eigenvalue of $Q_a^\circ$) says that $\mathcal A_a-D_{\mathrm{arch}}$ has **exactly one** eigenvalue above $V_a$.

- *The trivial eigenvector* is the Perron–Frobenius ground state $e_1^\circ>0$ of Log 68, Proposition 3.
- *The trivial gap.* Its eigenvalue exceeds the threshold by $-\lambda_1^\circ(a)$. Log 68 measured this as $2.84$, $3.57$, $4.31$ and $5.85$ at $a=\log2$, $0.85$, $1$ and $\tfrac12\log13$. Log 72 showed it grows at least like $e^a/a$.

| | $(q+1)$-regular graph | curve over $\mathbb F_q$ (degree window) | $\mathbb Q$ (window $a$) |
|---|---|---|---|
| operator | adjacency | $\sum_kq^{-k/2}N_k(\tau^k+\tau^{-k})$ | $\mathcal A_a-D_{\mathrm{arch}}$ |
| trivial eigenvector | constant | Perron–Frobenius state | Perron–Frobenius state $e_1^\circ$ |
| threshold | $2\sqrt q$ | $2g-2$ | $V_a$ |
| one-sided bound | $\lambda_2\le2\sqrt q$ | Weil bound (Hodge index on $C\times C$) | window Hodge index |
| saturation | Alon–Boppana, $\lambda_2\ge2\sqrt q-o(1)$ | threshold attained, multiplicity $2K+1-(2g+2)$ | strict, super-exponential (§3, §4) |
| zeta | Ihara: RH $\Leftrightarrow$ Ramanujan | Weil | window positivity (index plus margins) |
| random models | nearly Ramanujan (Friedman) | — | violated, increasingly (§6) |

To get $Q_a\ge0$ itself, the index must be combined with Log 59's two parity margins (Log 68, Proposition 5).

## 2. Interlacing pins the bound

The rulings $\Pi$ have rank two, with one positive and one negative eigenvalue. So $Q^\circ=Q-\Pi$ interlaces with $Q$:
$$
\lambda_{k-1}(Q_a)\le\lambda_k(Q_a^\circ)\le\lambda_{k+1}(Q_a).
$$
This has two consequences.
- Window positivity ($\lambda_1(Q_a)\ge0$) implies the Ramanujan form ($\lambda_2(Q_a^\circ)\ge0$).
- The Ramanujan margin $\lambda_2(Q_a^\circ)$ always sits between $\lambda_1(Q_a)$ and $\lambda_3(Q_a)$.

The full high-precision spectra confirm this:

| $a$ | $D$ | negative eigenvalues of $Q$, of $Q^\circ$ | $\lambda_1(Q)$ | $\lambda_2(Q^\circ)$ | $\lambda_3(Q)$ |
|---|---|---|---|---|---|
| $\log2$ | 60 | 0, 1 | $7.72\times10^{-13}$ | $1.01\times10^{-7}$ | $1.59\times10^{-7}$ |
| $0.85$ | 100 | 0, 1 | $4.28\times10^{-20}$ | $1.99\times10^{-14}$ | $3.11\times10^{-14}$ |
| $1$ | 110 | 0, 1 | $6.00\times10^{-30}$ | $1.44\times10^{-23}$ | $2.25\times10^{-23}$ |
| $\tfrac12\log13$ | 110 | 0, 1 | $1.90\times10^{-50}$ | $9.28\times10^{-44}$ | $1.45\times10^{-43}$ |

## 3. Saturation: the spectrum piles up against the threshold

**Theorem 1 (unconditional).** For every $m$ and $\varepsilon>0$ there is $a(m,\varepsilon)$ such that, for $a\ge a(m,\varepsilon)$:
- $Q_a$ has at least $m$ eigenvalues below $\varepsilon$;
- $\mathcal A_a-D_{\mathrm{arch}}$ has at least $m-1$ eigenvalues in $(V_a-\varepsilon,\infty)$.

*Proof.*
1. For a polynomial $p_j$, the function $g_j=p_j(i\,d/dx)\Phi$ has transform $p_j\Xi$. This vanishes at every ordinate, so the explicit formula gives $Q(f,g_j)=0$ for every test $f$, pole terms included. The rapid decay of $\Xi$ in strips justifies the formula here.
2. Take $m$ linearly independent $p_j$, and let $g_{j,a}$ be the truncations of the $g_j$ to $[-a,a]$. On their span, $Q(\sum c_jg_{j,a})=Q(\sum c_jg_{j,\mathrm{ext}})$ is doubly exponentially small in $a$. Meanwhile the Gram matrix of the truncations tends to that of the $g_j$, which is nonsingular.
3. Min–max gives $\lambda_m(Q_a)<\varepsilon$. Interlacing (§2) gives $\lambda_{m-1}(Q_a^\circ)<\varepsilon$. $\square$

This is the analogue of Alon–Boppana: the threshold cannot be lowered. The cluster is measured, and its counts are stable in $D$ wherever two sizes were run:

| $a$ | eigenvalues of $Q_a$ below $10^{-3}$ | below $10^{-10}$ | below $10^{-20}$ | below $10^{-30}$ |
|---|---|---|---|---|
| $\log2$ | 4 | 1 | 0 | 0 |
| $0.85$ ($D=70,100$) | 7 | 4 | 0 | 0 |
| $1$ ($D=80,110$) | 11 | 7 | 3 | 0 |
| $\tfrac12\log13$ ($D=110$) | 22 | 17 | 12 | 7 |

The cluster is a ladder. At $a=1$ the lowest eigenvalues are $6.0\times10^{-30}$, $1.5\times10^{-26}$, $2.3\times10^{-23}$, $2.3\times10^{-20}$, …, each roughly $10^3$ times the previous one.

The cluster also has the predicted structure. The probe compares the first $m=3$ even eigenvectors of $Q_a$ with $\operatorname{span}\{\Phi_a,\Phi''_a,\Phi''''_a\}$, computing the derivatives of $\Phi$ exactly term by term. The principal angles, given as $1-\cos^2$, are:

| $a$ | first | second | third |
|---|---|---|---|
| $0.85$ | $5.3\times10^{-13}$ | $1.6\times10^{-6}$ | $0.069$ |
| $1$ | $1.6\times10^{-14}$ | $2.1\times10^{-7}$ | $0.030$ |
| $\tfrac12\log13$ | $1.7\times10^{-18}$ | $8.8\times10^{-10}$ | $0.0044$ |

So the eigenvalues that saturate the bound come from the theta function and its derivatives. These are the same global null vectors behind Log 71's linear equivalence $4D_\Phi\equiv H+V$. [Log 71, §1](71_determinant_growth_and_the_effectivity_obstruction.md)

## 4. Strictness: infinite genus

**Proposition 2.** Assume window positivity on every window, as supplied by Alpöge's estimate.
1. $\lambda_1(Q_a)>0$ for every $a$.
2. Consequently $\lambda_2(Q_a^\circ)>0$: the threshold is never attained.

*Proof.* Under RH, $Q(f)=\sum_\rho|\widehat f(\gamma_\rho)|^2$. A window function with $Q(f)=0$ therefore has $\widehat f$ vanishing at every ordinate. But $\widehat f$ has exponential type, so by Jensen it has $O(R)$ zeros in $|z|<R$, while there are $\asymp R\log R$ ordinates below $R$. So $f=0$. Part 2 follows from interlacing. $\square$

The function field behaves differently. There, $Q^\circ$ vanishes on the orthogonal complement of the ranges of $Q$ (rank $2g$) and $\Pi$ (rank $2$). So the threshold $2g-2$ is attained, and the probe finds the multiplicity to be exactly $2K+1-(2g+2)$ in all six cases: $5,13,21$ for $y^2=x^3+x+1$ and $3,11,19$ for $y^2=x^5+x^2+1$ over $\mathbb F_5$ at $K=4,8,12$. Each case also has exactly one negative eigenvalue.

Finite genus gives exact null vectors of support $2g+1$ (Log 72, §5). Infinite genus replaces them with the super-exponential theta cluster of §3, which approaches the threshold without reaching it.

## 5. A bounded slack is enough

**Proposition 3.** Suppose there is $\delta\ge0$ with $\lambda_2(Q_a^\circ)\ge-\delta$ for all large $a$. Equivalently, $\mathcal A_a-D_{\mathrm{arch}}$ has at most one eigenvalue above $V_a+\delta$. Then RH holds.

*Proof.* This follows the Laplace-transform argument of [Log 72, Proposition 2](72_seeking_one_construction_for_the_weil_pairing.md). Two changes are needed. The hypothesis allows one negative direction, so the tests are made odd and are therefore orthogonal to the even ground state $e_1^\circ$. And they must be pushed to $-\infty$ rather than merely be unbounded, which is what Landau's theorem supplies.
1. **Detecting test.** Suppose $\rho=\tfrac12+\beta+i\gamma$ is a zero with $\beta>0$. Then $\gamma\ne0$, since $\xi$ has no real zeros in $(0,1)$. Take a real test $g=(d^2/dx^2-\tfrac14)h$ with $\widehat h(z_\rho)\ne0$, where $z_\rho=(\rho-\tfrac12)/i$. It is pole-free, and so are its translates and its reflection $Rg(x)=g(-x)$.
2. **Its correlation.** Let $G(u)=Q(T_ug,Rg)$. For real $g$, $\overline{\widehat{Rg}(\bar z)}=\widehat g(z)$, so the explicit formula gives
   $$G(u)=\sum_{\rho'}m_{\rho'}\,\widehat g(z_{\rho'})^2e^{iz_{\rho'}u},$$
   which is real. Its Laplace transform is $\sum m_{\rho'}\widehat g(z_{\rho'})^2/(s-(\rho'-\tfrac12))$ for $\Re s>\tfrac12$ and continues meromorphically to $\mathbb C$. It has a pole at $\rho-\tfrac12$, with residue $m_\rho\widehat g(z_\rho)^2\ne0$, and no real poles.
3. **Landau.** So the abscissa of convergence of $\int_0^\infty G(u)e^{-su}\,du$ is at least $\beta>0$. Suppose $G$ were bounded above, say by $K$ on $[u_0,\infty)$. Then $K-G$ would be eventually nonnegative, and Landau's theorem would put a singularity at the real point of the abscissa. The continuation has none there. So $G(u_n)\to+\infty$ along some $u_n\to\infty$.
4. **Odd tests.** Let $f_n=T_{u_n/2}g-T_{-u_n/2}Rg$. These are odd and pole-free. Once the two pieces are disjoint, $\|f_n\|^2=2\|g\|^2$. By translation and reflection invariance, $Q(f_n)=2Q(g,g)-2G(u_n)\to-\infty$. Being pole-free, they satisfy $Q^\circ(f_n)=Q(f_n)$.
5. **Two negative directions.** Take a window $a_n$ containing $\operatorname{supp}f_n$. There $f_n$ is odd and $e_1^\circ$ is even, so they are orthogonal for both $Q^\circ$ and $L^2$. Min–max on their span gives $\lambda_2(Q^\circ_{a_n})\le\max\bigl(\lambda_1^\circ(a_n),\,Q(f_n)/\|f_n\|^2\bigr)$. Both terms are below $-\delta$ for large $n$, because $-\lambda_1^\circ(a)$ is unbounded (Log 72, Proposition 3). This contradicts the hypothesis. $\square$

Proposition 3 and Log 72's bounded excess are related. A support-independent bound $Q\ge-C\|\cdot\|^2$ implies $\lambda_2(Q_a^\circ)\ge-C$: in the even sector $Q^\circ=Q-2|c\rangle\langle c|$ is a rank-one perturbation, and in the odd sector $Q^\circ\ge Q$. The converse is not evident, which is why the proof above does not route through Log 72.

The consequence is what makes the Ramanujan form useful: a mechanism need not hit the threshold exactly. Any bound that holds uniformly in the window with a fixed slack would be enough.

## 6. Rigidity: the actual primes, not their statistics

**Moving one prime.** The probe shifts the single shift $\log11$ by $\delta$ on the window $a=\tfrac12\log13$ ($D=110$, 100 digits):

| $\delta$ | negative eigenvalues of $Q$ | negative eigenvalues of $Q^\circ$ | lowest eigenvalues |
|---|---|---|---|
| $0$ to $10^{-30}$ | 0 | 1 | unchanged |
| $10^{-20}$ | **1** | 1 | $\lambda_1(Q)=-1.0\times10^{-45}$ |
| $10^{-10}$ | 6 | 7 | $\lambda_2(Q^\circ)=-1.4\times10^{-11}$ |
| $10^{-3}$ | 12 | 13 | $\lambda_2(Q^\circ)=-1.0\times10^{-2}$ |

A perturbation of size $\delta$ flips roughly half of the cluster eigenvalues that lie below its effect. This is saturation seen from the other side. Log 70's first pincer is the same phenomenon for the weight $\Lambda(2)$.

Weyl's inequality shows that the version with slack (Proposition 3) is stable under perturbations whose operator norm is at most $\delta$. So the fragility is a property of the exact threshold, not of the bound with slack.

**Random primes.** The Cramér model includes each $n\ge3$ with probability $1/\log n$, keeps $2$, and gives the prime powers of included $n$ weight $\log n$. Its window forms behave as follows.
- At $a=\tfrac12\log13$ (12 draws, $D=60$, 40 digits), every draw has 9 to 15 negative eigenvalues of $Q^\circ$, against 1 for the true primes run through the same code. The second eigenvalue lies between $-0.63$ and $-1.64$.
- The second eigenvalue then moves steadily down:

| $a$ | draws | second eigenvalue of $Q^\circ$ |
|---|---|---|
| $\tfrac12\log13$ | 12 | $-0.63$ to $-1.64$ |
| $2$ | 8 | $-1.79$ to $-2.98$ |
| $2.5$ | 6 | $-3.03$ to $-4.13$ |
| $3$ | 6 | $-3.28$ to $-5.22$ |

At $a\ge2$ the true-prime control cannot be resolved at the precision used, since $\lambda_1(a)$ is far smaller. For these windows only the robust second eigenvalue is reported.

So random prime sets violate the bound with slack, by an amount that grows with the window. For graphs, Friedman's theorem makes random regular graphs nearly Ramanujan. Here no probabilistic mechanism can be the reason: a proof must see the actual primes, at operator-norm resolution that grows with the window.

## 7. Which mechanisms could transfer

1. **Geometry** (Deligne; Lubotzky–Phillips–Sarnak graphs; $C\times C$ for curves). This is the target itself: a geometric source of the index. Over $\mathbb Q$ it is Log 70's open object.
2. **Interlacing families** (Marcus–Spielman–Srivastava). These prove that *some* member of a family is Ramanujan, through real-rooted expected characteristic polynomials. The natural family here would be the twists by Dirichlet characters. The conclusion would then be "some twist satisfies the bound", not the bound for $\zeta$ itself, so the method answers a different question.
3. **Randomness** (Friedman). Ruled out by §6.
4. **The trace method.** For graphs, the Ramanujan bound is equivalent to counting closed non-backtracking walks with square-root error. Over $\mathbb Q$ the corresponding statement is prime counting with square-root error, which is RH itself.

So the Ramanujan form explains the structure:
- the trivial eigenvalue comes from Perron–Frobenius;
- the saturating cluster comes from theta;
- strictness comes from infinite genus;
- the index tolerates a bounded slack;
- it depends on the exact primes.

What it lacks is a mechanism. The missing construction has to explain why the actual primes make the compressed shift operator Ramanujan, by an arithmetic reason that tolerates a bounded slack.

## 8. Next steps

1. **Certify the version with slack.** Proposition 3 needs only $\lambda_2(Q_a^\circ)\ge-\delta$. Shifted-positivity certificates of the Log 29 type for $Q_a^\circ+\delta$ on a codimension-one subspace may reach larger windows than exact positivity, because the slack absorbs the super-exponential cluster.
2. **Twisted families.** Compute the twisted window forms for characters of small modulus. Test whether their characteristic polynomials form an interlacing family, and what the average polynomial's top root is. This would show exactly how far the method of item 2 in §7 is from the untwisted statement.
3. **The ladder.** The cluster eigenvalues fall by roughly $10^3$ per step. Derive the step ratio from the theta tails, which the computation of $Q(\Phi^{(k)}_{a,\mathrm{ext}})$ predicts. Compare it with the derivative order.

## Sources

- Probe and data: [`scripts/ramanujan_window_probe.py`](../scripts/ramanujan_window_probe.py) · [`data/ramanujan_window_probe.json`](../data/ramanujan_window_probe.json). The probe uses the assemblies in [`scripts/connes_window_bottom_probe.py`](../scripts/connes_window_bottom_probe.py) and [`scripts/one_construction_probe.py`](../scripts/one_construction_probe.py).
- Ihara zeta functions, the Ramanujan bound and Alon–Boppana: A. Terras, *Zeta Functions of Graphs*, Cambridge University Press, 2011.
- Random regular graphs are nearly Ramanujan: J. Friedman, *A proof of Alon's second eigenvalue conjecture*, Memoirs AMS 195 (2008).
- Interlacing families: A. Marcus, D. Spielman, N. Srivastava, *Interlacing families I*, Annals of Math. 182 (2015).
- Prior logs: [Log 39](39_global_operator_audit.md) (quartet tests, the earlier route to Proposition 3, now superseded), [Log 68](68_connes_spectral_route_on_the_window_weil_form.md) (Perron–Frobenius and the parity margins), [Log 70](70_cohomological_intersection_theory_on_the_arithmetic_square.md) (augmented pairing, pincers), [Log 72](72_seeking_one_construction_for_the_weil_pairing.md) (the surviving shape).
