# Log 74. The window ground state as a Gaussian deformation of Ξ

**Finding.** Suzuki conjectures that the lowest eigenfunction $v_a$ of the window Weil form, suitably normalized, has Fourier transform converging to $\Xi(z)=\xi(\tfrac12+iz)$ as $a\to\infty$ (arXiv:2606.09096, (1.2)). On the windows $a=\log2$ to $\tfrac12\log13$ the probe finds a sharper structure:
$$
\frac{\widehat v_a(z)}{\widehat v_a(0)}=\exp\!\bigl(\kappa_1(a)z^2+\kappa_2(a)z^4+\cdots\bigr)\,\frac{\Xi(z)}{\Xi(0)}+\varepsilon_a(z),
\qquad
\kappa_1(a)\,e^{2a}=0.01979+0.0070\,e^{-2a}\ (\text{fit}).
$$

1. **The ground state is a combination of theta null vectors.** $v_a$ lies in the span of the window truncations of $\Phi,\Phi'',\dots,\Phi^{(12)}$ up to $1-\cos^2=6.6\times10^{-21}$ at $a=\tfrac12\log13$. Each further derivative gains about three orders. So $\widehat v_a=p_a\Xi$ up to a small error, with $p_a$ an even polynomial. At $a=\tfrac12\log13$ the relative error of $p_a\Xi$ is below $10^{-8}$ for $|z|\le12$, on the real line and on $\Im z=0.25,0.45$.
2. **The polynomial is the Taylor polynomial of a Gaussian.** Its coefficients satisfy $r_2\approx r_1^2/2$ and $r_3\approx r_1^3/6$. The second cumulant is $\kappa_2\approx1.4\,\kappa_1^3$. In the variable $w=\kappa_1z^2$, $p_a(z)/p_a(0)=e^{w}\,(1+O(\kappa_1w^2))$.
3. **Rate.** $\kappa_1(a)\approx0.0198\,e^{-2a}$. The error in (1.2) on a compact set is therefore about $\kappa_1(a)z^2\,\Xi(z)$. In Connes' variable $x=\lambda^2=e^{2a}$ it decays like $0.02/x$.
4. **Consequences.** The numerics support (1.2), with locally uniform convergence at rate $e^{-2a}$. Relative convergence is not uniform in $z$: at $a=\tfrac12\log13$ the ratio $\widehat v_a/\Xi$ is $6.9$ at $z=35$. The correction factor has no zeros. This explains Log 68's observation that the zeros of $\widehat v_a$ match the ordinates super-exponentially while the function itself converges slowly. It also means the hypothesis of Log 68's Hurwitz step holds numerically, with $P\equiv1$ in the limit.
5. **Where it starts.** For $a=\tfrac12\log2$ (no primes, no cluster) and $a=0.5$, the projection stalls at $10^{-7}$ to $10^{-8}$ and the coefficients are unstable. The structure appears once the near-null cluster of Log 73 has formed.
6. **Not explained.** Neither the Gaussian shape nor the constant is explained. The fitted constant gives $4\pi\kappa_1e^{2a}\to0.249$, close to $\tfrac14$. Simple edge-matching rules are ruled out: they give the scale $e^{-4a}$, not $e^{-2a}$.

None of the numerics is interval-certified. The constants are stable to $3\times10^{-4}$ relative between basis sizes.

## Motivation

Log 73 found that the bottom even eigenvectors of $Q_a$ span the window truncations of $\Phi,\Phi'',\Phi''''$ up to tiny principal angles. Log 68 found that $\widehat v_a$ matches the zeta ordinates super-exponentially, while its distance to $\Phi$ shrinks only slowly. Suzuki's 2026 papers treat this same ground state. His Theorem 1.4 in 2606.09096 gives simplicity and evenness for small $a$. His conjecture (1.2) predicts the limit. A review of which repository results to send Suzuki ranked Log 73's cluster first. This probe checks what the cluster says about his conjecture before that note is written. [Log 73, §3](73_the_window_index_as_a_ramanujan_bound.md) · [Log 68, §6](68_connes_spectral_route_on_the_window_weil_form.md) · [Suzuki, arXiv:2606.09096](https://arxiv.org/abs/2606.09096)

## 1. The ansatz

For each $j$, $g_j=\Phi^{(2j)}$ has transform $(-1)^jz^{2j}\Xi(z)$, with $\widehat f(z)=\int f(x)e^{izx}\,dx$. This vanishes at every ordinate, so $g_j$ is a global null vector of the Weil form (Log 73, Theorem 1, step 1). The ansatz is
$$
v_a\approx\sum_{j<m}c_j\,g_j\big|_{[-a,a]},\qquad
\widehat v_a(z)\approx p_a(z)\,\Xi(z),\quad
\frac{p_a(z)}{p_a(0)}=1+r_1z^2+r_2z^4+\cdots,\quad r_j=(-1)^j\frac{c_j}{c_0}.
$$

The probe uses the assembly of Log 68 with the pole term included, and the termwise exact derivatives of $\Phi$ from Log 73. Its steps:
- Take the lowest even eigenvector $v_a$.
- Project it onto the span of $g_0,\dots,g_{m-1}$, restricted to the window, for $m\le7$.
- Read off the $r_j$ from the projection.
- Evaluate $\widehat v_a$ by quadrature on the real line and on $\Im z=0.25,0.45$.
- Compare with $\Xi$, computed from $\xi$.

No zeta zeros are read from disk.

## 2. Projection onto the null family

$1-\cos^2$ of the angle between $v_a$ and the span of the first $m$ truncated derivatives. The largest basis size run at each window is shown.

| $a$ | $D$ | $m=1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ |
|---|---|---|---|---|---|---|---|---|
| $\tfrac12\log2$ | 50 | $2.8\times10^{-2}$ | $3.0\times10^{-4}$ | $1.2\times10^{-4}$ | $4.3\times10^{-7}$ | $4.0\times10^{-7}$ | $3.3\times10^{-7}$ | $2.4\times10^{-7}$ |
| $0.5$ | 50 | $1.8\times10^{-2}$ | $9.5\times10^{-5}$ | $6.8\times10^{-6}$ | $1.5\times10^{-7}$ | $1.3\times10^{-7}$ | $2.4\times10^{-8}$ | $2.1\times10^{-8}$ |
| $\log2$ | 60 | $7.0\times10^{-3}$ | $5.5\times10^{-5}$ | $3.8\times10^{-7}$ | $4.1\times10^{-9}$ | $1.3\times10^{-10}$ | $5.9\times10^{-12}$ | $7.7\times10^{-13}$ |
| $0.85$ | 100 | $3.3\times10^{-3}$ | $1.3\times10^{-5}$ | $7.4\times10^{-8}$ | $7.9\times10^{-10}$ | $2.9\times10^{-12}$ | $5.1\times10^{-14}$ | $1.8\times10^{-15}$ |
| $1$ | 160 | $1.7\times10^{-3}$ | $3.4\times10^{-6}$ | $9.4\times10^{-9}$ | $6.7\times10^{-11}$ | $2.4\times10^{-13}$ | $2.6\times10^{-15}$ | $2.1\times10^{-17}$ |
| $1.15$ | 170 | $8.9\times10^{-4}$ | $9.1\times10^{-7}$ | $1.3\times10^{-9}$ | $4.6\times10^{-12}$ | $9.3\times10^{-15}$ | $7.0\times10^{-17}$ | $3.8\times10^{-19}$ |
| $\tfrac12\log13$ | 270 | $5.1\times10^{-4}$ | $3.0\times10^{-7}$ | $2.3\times10^{-10}$ | $4.6\times10^{-13}$ | $5.1\times10^{-16}$ | $2.1\times10^{-18}$ | $6.6\times10^{-21}$ |

The $m=1$ column reproduces Log 68's distance to $\Phi_a$. That distance falls slowly because $v_a$ is not $\Phi_a$; it is a definite combination of $\Phi_a$ with its even derivatives. The truncations themselves are resolved by the basis to relative accuracy $10^{-25}$ or better in every run.

## 3. The polynomial is a Gaussian

The coefficients are read at $m=7$. Wherever two sizes were run, $r_1$ is stable in $m$ from $m=4$ on, to six digits or better.

| $a$ | $\lambda_1$ | $r_1=\kappa_1$ | $r_2$ | $r_1^2/2$ | $\kappa_2=r_2-r_1^2/2$ | $\kappa_2/\kappa_1^3$ | $\kappa_1e^{2a}$ |
|---|---|---|---|---|---|---|---|
| $\log2$ | $7.7\times10^{-13}$ | $0.0053888$ | $1.5152\times10^{-5}$ | $1.4520\times10^{-5}$ | $6.3\times10^{-7}$ | $4.0$ | $0.021553$ |
| $0.85$ | $4.3\times10^{-20}$ | $0.0038469$ | $7.4962\times10^{-6}$ | $7.3993\times10^{-6}$ | $9.67\times10^{-8}$ | $1.70$ | $0.021058$ |
| $1$ | $5.8\times10^{-30}$ | $0.0028058$ | $3.9687\times10^{-6}$ | $3.9363\times10^{-6}$ | $3.24\times10^{-8}$ | $1.46$ | $0.020733$ |
| $1.15$ | $2.1\times10^{-43}$ | $0.0020557$ | $2.1252\times10^{-6}$ | $2.1130\times10^{-6}$ | $1.24\times10^{-8}$ | $1.42$ | $0.020504$ |
| $\tfrac12\log13$ | $\approx2.6\times10^{-59}$ | $0.0015644$ | $1.2289\times10^{-6}$ | $1.2236\times10^{-6}$ | $5.34\times10^{-9}$ | $1.39$ | $0.020334$ |

At $a=\tfrac12\log13$, $\lambda_1$ converges more slowly in $D$ than the eigenvector does. It is $3.27$, $2.65$ and $2.57\times10^{-59}$ at $D=190,230,270$. Over the same steps $r_1$ moves by $10^{-3}$ and then $8\times10^{-5}$ relative.

The third coefficient follows the same pattern. At $a=1.15$, $r_3=1.473\times10^{-9}$, against $r_1^3/6=1.448\times10^{-9}$ and $r_1r_2-r_1^3/3=1.476\times10^{-9}$. So $\log(p_a/p_a(0))=\kappa_1z^2+\kappa_2z^4+O(z^6)$, with $\kappa_2/\kappa_1^2\to0$. In the variable $w=\kappa_1z^2$ the correction factor is $e^{w}(1+O(\kappa_1w^2))$.

The zeros of the truncated $p_a$ lie at $|z|$ between $12.5$ (at $a=\log2$) and $49$ (at $\tfrac12\log13$). They move outward with $a$, and they move with $m$. They are zeros of Taylor polynomials of $e^{w}$, not features of $v_a$.

## 4. The Fourier test of (1.2)

These are relative deviations of $\widehat v_a(z)/\widehat v_a(0)$ from three comparison functions. The window is $a=\tfrac12\log13$ with $D=270$, on the real line.

| $z$ | $\lvert\Xi(z)/\Xi(0)\rvert$ | from $\Xi$, i.e. (1.2) | $e^{\kappa_1z^2+\kappa_2z^4}-1$ | from $p_a\Xi$ |
|---|---|---|---|---|
| $2$ | $0.911$ | $6.28\times10^{-3}$ | $6.28\times10^{-3}$ | $9.6\times10^{-11}$ |
| $5$ | $0.554$ | $0.0399$ | $0.0399$ | $9.4\times10^{-10}$ |
| $10$ | $0.0764$ | $0.169$ | $0.169$ | $3.7\times10^{-9}$ |
| $12$ | $0.0178$ | $0.253$ | $0.253$ | $6.2\times10^{-9}$ |
| $18$ | $6.0\times10^{-4}$ | $0.661$ | $0.661$ | $2.4\times10^{-8}$ |
| $23$ | $1.1\times10^{-5}$ | $1.29$ | $1.29$ | $3.3\times10^{-6}$ |
| $28$ | $6.1\times10^{-7}$ | $2.42$ | $2.42$ | $1.0\times10^{-4}$ |
| $35$ | $3.7\times10^{-9}$ | $5.85$ | $5.85$ | $9.5\times10^{-3}$ |

The two-term Gaussian matches the measured deviation from $\Xi$ to within $10^{-4}$ relative, out to $z=35$, where $\Xi$ has fallen by nine orders. That is the rounding level of the stored deviations. The polynomial error grows at large $z$ because $p_a$ is a degree-12 truncation of $e^{w}$, and $w=1.9$ at $z=35$. On $\Im z=0.25$ and $0.45$ the deviations from $p_a\Xi$ agree with the real-line values to within a factor of two, all below $4.1\times10^{-8}$ for $|z|\le18$. The $D=230$ run gives the same deviations from $\Xi$ to three digits. At $a=1$ the same table holds with $\kappa_1=0.0028058$: the deviation from $\Xi$ is $0.324$ at $z=10$ and $31.7$ at $z=35$.

## 5. The rate

A least-squares fit of $\kappa_1e^{2a}=\alpha+\beta e^{-2a}$ over the five windows with a cluster gives
$$
\alpha=0.019792,\qquad\beta=0.0070,\qquad\text{residuals}\le1.4\times10^{-5}.
$$
The residuals are of the size of the change between basis sizes. So $\kappa_1(a)=0.0198\,e^{-2a}(1+0.35\,e^{-2a})$ on the range measured. The decay constant is $2$, not $4$: rates measured between successive windows are $-2.15$, $-2.10$, $-2.07$, $-2.06$.

The fitted value gives $4\pi\alpha=0.2487$. This is within $0.6\%$ of $\tfrac14$, which would mean $\kappa_1\sim1/(16\pi e^{2a})$. Five windows and a two-parameter fit cannot distinguish this from nearby constants. It is recorded, not claimed.

## 6. What this says about (1.2) and Log 68

- **(1.2) is supported, with a rate.** With $c_a=\Xi(0)/\widehat v_a(0)$, on a compact set
  $$
  c_a\widehat v_a(z)-\Xi(z)\approx\kappa_1(a)\,z^2\,\Xi(z),\qquad\kappa_1(a)\approx0.0198\,e^{-2a}.
  $$
  For comparison, Connes' Fact 6.4 bounds the prolate approximant $k_\lambda$, a different function, by $c\lambda^{-1/2-\alpha}$ on $\Im z=\alpha$. The eigenvector itself is measured here to converge like $\lambda^{-2}$.
- **Relative convergence is not uniform.** The factor $e^{\kappa_1z^2}$ is unbounded in $z$ for each fixed $a$, until the description breaks down. So (1.2) holds locally uniformly but not uniformly on $\mathbb R$ in relative terms.
- **Zeros.** $e^{\kappa_1z^2+\kappa_2z^4}$ has no zeros near the real axis, so the zeros of $\widehat v_a$ are displaced from the ordinates only through $\varepsilon_a$. This is why Log 68 saw zero errors of $2.3\times10^{-55}$ at $\gamma_1$, while the distance to $\Phi_a$ was still $0.022$.
- **Hurwitz.** Log 68, Proposition 2, needs $\widehat v_a/\widehat v_a(0)\to\Xi\cdot P$ with $P$ zero-free on the strip. The measured $P$ is the Gaussian factor, which tends to $1$. With Log 68's simplicity numerics ($\lambda_2/\lambda_1$ up to $3.9\times10^7$, even bottom), every hypothesis of the Hurwitz step is satisfied numerically on these windows.

## 7. Checks and negative results

- **Basis size.** At $a=0.85,1,1.15,\tfrac12\log13$, two or three sizes were run. $\kappa_1$ agrees to $5\times10^{-6}$, $7\times10^{-5}$ and $3\times10^{-4}$ relative at the first three. At the largest window it agrees to $10^{-3}$ between $D=190$ and $230$, and to $8\times10^{-5}$ between $230$ and $270$. Its smallest size, $D=190$, is just past the resolution rule $D\gtrsim4ae\,e^{2a}\approx181$ (pitfall 15 of the precision notes).
- **Small windows.** At $a=\tfrac12\log2$ ($\lambda_2=0.66$, no cluster) and $a=0.5$ ($\lambda_2=0.018$), the projection stalls and the $r_j$ change sign with $m$. The relative deviation from $p_a\Xi$ is $10^{-2}$ at best. The structure needs the cluster.
- **Edge matching fails.** Requiring $\sum c_jg_j$ to vanish at $x=a$ gives $r_1=\Phi(a)/\Phi''(a)$. Requiring value and slope to vanish gives another value. Both scale like $(2\pi e^{2a})^{-2}\propto e^{-4a}$. The measured $r_1$ exceeds them by factors that grow with the window: $3.1\to9.0$ for the value rule and $1.8\to4.7$ for value and slope, from $a=0.85$ to $\tfrac12\log13$. The ground state is not fixed by killing the truncation jump.
- **Ritz.** The lowest Rayleigh quotient on the same span converges to $v_a$'s coefficients only slowly in $m$. At $a=1$, the Ritz $r_1$ is $0.0021$ at $m=7$, against $0.0028$. The span reproduces $v_a$ well, but minimizing the energy on a small span does not find it.

## 8. A heuristic reading

$\widehat v_a\approx e^{\kappa z^2}\widehat\Phi$ says $v_a\approx e^{-\kappa\,d^2/dx^2}\Phi$: backward heat flow applied to Riemann's $\Phi$ for time $\kappa$. This is the Fourier dual of the de Bruijn–Newman deformation, which multiplies $\Phi$ by $e^{tu^2}$ in $x$.

It can only be asymptotic. $\Xi(z)e^{\kappa z^2}$ grows once $z>\pi/(8\kappa)$, which is about $250$ at $a=\tfrac12\log13$, so $e^{-\kappa\partial^2}\Phi$ is not in $L^2(\mathbb R)$.

Near the edge, $\Phi\approx Ce^{S(x)}$ with $S=\tfrac92x-\pi e^{2x}$ and $S''=-4\pi e^{2x}$. On a locally Gaussian profile of curvature $\lvert S''\rvert$, backward heat flow collapses the profile at time $1/(2\lvert S''\rvert)$. The fit gives $\kappa_1\lvert S''(a)\rvert\to4\pi\alpha\approx\tfrac14$: about half the collapse time at the window edge.

The flow also multiplies the tail by roughly $\exp(-\kappa S'^2)$. That lowers the truncation jump without adding interior energy, since every $e^{-\kappa\partial^2}\Phi$ is formally null. This is an observation about the fitted constant, not a derivation.

## 9. Next steps

1. **Derive $\kappa_1$.** Explain the asymptotics $\kappa_1(a)\sim\alpha e^{-2a}$, in particular whether $\alpha=1/(16\pi)$. The target statement is a quantitative (1.2): $c_a\widehat v_a(z)=e^{\kappa_1(a)z^2(1+o(1))}\Xi(z)+o(1)$ locally uniformly.
2. **Larger windows.** Run $a=\tfrac12\log17$ and $\tfrac12\log19$ at $D\approx300$ to $350$ to sharpen $\alpha$.
3. **Odd sector.** Check the lowest odd eigenvector against odd derivatives of $\Phi$.
4. **Suzuki.** Item 1 of the note to Suzuki should now lead with this structure: his (1.2), with the Gaussian factor and the measured rate.

## Sources

- Suzuki, *Weil's quadratic form via the screw function*, Theorem 1.4 and conjecture (1.2). [arXiv:2606.09096](https://arxiv.org/abs/2606.09096)
- Suzuki, *Spectral convergence associated with Weil's quadratic form*: under RH, convergence of extension eigenvalues; a different spectral object. [arXiv:2610.32704](https://arxiv.org/abs/2610.32704)
- Connes, 2026 letter, Fact 6.4 and open items (O1), (O2), as read in [Log 68, §1](68_connes_spectral_route_on_the_window_weil_form.md).
- [Log 73, §3](73_the_window_index_as_a_ramanujan_bound.md): the theta cluster and principal angles.
- Probe and data: [`scripts/ground_state_polynomial_probe.py`](../scripts/ground_state_polynomial_probe.py) · [`data/ground_state_polynomial_probe.json`](../data/ground_state_polynomial_probe.json)
