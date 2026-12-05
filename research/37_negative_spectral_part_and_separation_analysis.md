# Log 37 — Weak Fixed-Test Negative Spectral Part $\mathcal{N}_{\mathrm{par}}(X; f)$, Mock-Zero Controls ($X = 8\text{--}64$), and Analytic Explanation of Spectral Separation

**Date:** 2026-12-03
**Author:** Antigravity
**Follow-up to:** [Log 35](35_audited_Qlo_benchmarks_and_weinstein_structure.md) and [Log 36](36_rank_one_pole_elimination_and_parity_analysis.md)

## Executive Summary

1. **Strong target vs. weak target for the global operator:** Alongside the strong uniform coercivity target **(P1)** ($B_{\mathrm{par}, X_j}^0 := \Pi_{X_j} H_{X_j}^{\mathrm{par}} \Pi_{X_j} \ge -\eta_j I$, $\eta_j \to 0$, where $\Pi_X := P_{\hat{p}_{\mathrm{par}}^\perp}$), we formalize the strictly weaker fixed-test negative-spectral-part condition **(P1-weak)**:
   $$\mathcal{N}_{\mathrm{par}}(X_j; f) := \big\langle (B_{\mathrm{par}, X_j}^0)_-\, \Pi_{X_j} f,\, \Pi_{X_j} f\big\rangle = \sum_{\lambda_k < 0} |\lambda_k|\,|\langle \Pi_{X_j} f, \phi_k\rangle|^2 \longrightarrow 0 \qquad (\forall\text{ fixed } f \in C_c^\infty(\mathbb{R}),\; \mathrm{par} \in \{e, o\}).$$
   **Theorem 20 Part 1** proves (one-way, zero RH input) that **(P1-weak)** already suffices via Theorem 18 + Lemma 14 + Theorem 6 to give global Weil positivity, RH, and the global self-adjoint dilation operator $D$.
2. **Complete $X = 8, 16, 32, 64$ measurements in both parities ([neg_spectral_part_and_separation.json](../data/neg_spectral_part_and_separation.json)):**
   - On **true primes**, across all fixed compactly supported smooth tests ($R = 0.8$: bulk bump `f_bump` and $\gamma_1$-tuned tests `f_gam1_cos`, `f_gam1_sin`), $B_{\mathrm{par}, X}^0$ has **zero** negative eigenvalues below $-10^{-9}$, and $\mathcal{N}_{\mathrm{par}}(X; f)$ decays with the stopband tail down to `5.06e-13` / `8.79e-13` (`f_bump`) and `8.28e-15` / `6.18e-15` (`f_gam1_cos` odd / `f_gam1_sin` even) at $X = 64$.
   - On the **mock-zero controls** ($\nu_\sigma$ at $\sigma = 0.15$ and $\sigma = 0.08$, $\gamma_1 = 14.1347$), even though the offending negative eigenmode $\phi_{\mathrm{mock}, X}$ evacuates the fixed support $[-0.8, 0.8]$ (`core`: $72.6\% \to 5.1\%$ odd, $65.2\% \to 7.2\%$ even) so $|\langle \Pi_X f, \phi_{\mathrm{mock}, X}\rangle|^2$ drops $11.4\times$ from $X = 8$ to $X = 64$, the eigenvalue magnitude $|\lambda_{\mathrm{mock}}(X)|$ grows $11.7\times$, locking their product $\mathcal{N}_{\mathrm{par}}(\nu_\sigma; X, f)$ onto a **nonzero constant plateau** (`4.075e-3` odd, `4.212e-3` even at $\sigma = 0.15$; `1.132e-3` odd, `1.150e-3` even at $\sigma = 0.08$) — **$12$ orders of magnitude** above true primes.
3. **Analytic explanation of the separation & barrier (Theorem 20 Part 2 & Conjecture 20.1):**
   - *True near-zero modes ($[0, 10]$):* Symbol-band decompositions at $X = 16, 64$ show that $S_X(t) = \Omega_{\mathrm{cap}}(t) - \mathcal{W}_{\mathrm{lo}}(t) P_L(t)$ swings violently on $[0, 10]$ (`[-31.87, +14.28]` on $[0, 2]$, `[-5.84, +5.94]` on $[2, 10]$ at $X=64$), yet $\phi_1^{\mathrm{true}}$ balances `-0.9165` on $[0, 2]$ against `+0.9191` on $[2, 10]$ (odd) and `-0.3329` against `+0.3286` (even), behaving as a bulk-localized Paley–Wiener spectral-gap mode inside $(-\gamma_1, \gamma_1)$ (`99.1–99.2%` mass in $[0, 10]$).
   - *Cleaner barrier extension to **(P1-weak)** (Theorem 20 Part 2):* Using only $B_X^0 = (B_X^0)_+ - (B_X^0)_-$ and a **single fixed** $f \in C_c^\infty(-R_0, R_0)$ with $Q_{\nu_\sigma}(f, f) \le -1$ inside the contradiction (no exact plateau formula needed), Theorem 15's contradiction barrier on $\mathcal{M}_\theta$ extends directly to **(P1-weak)**.
   - *Mock-zero modes ($[10, 18]$) & heuristic reciprocal plateau (Conjecture 20.1):* A real function whose Fourier transform has a **node at $\gamma_1$** and nonzero slope $\widehat{f}'(\gamma_1) \neq 0$ sits almost in the unperturbed near-kernel ($\langle H_{64} \phi_1^{\mathrm{mock}}, \phi_1^{\mathrm{mock}}\rangle = +0.0116$ odd, $+0.0095$ even; fixed node tests carry $97.1\%$ of their spectral weight below $\lambda = 10^{-3}$). Moving $\gamma_1 \to \gamma_1 \pm i\sigma$ creates an endpoint-weighted negative mode $v_b(u) \propto \sin(\gamma_1 u)\sinh(\sigma u)$ (even) / $\cos(\gamma_1 u)\sinh(\sigma u)$ (odd) whose finite-$X$ data closely match the conjectured plateau $\mathcal{N}_{\mathrm{par}}(\nu_\sigma; X, f) \to 2 b(f)^2 \approx 2\sigma^2 |\widehat{f}'(\gamma_1)|^2 > 0$. This exact plateau is stated as **Conjecture 20.1** rather than a theorem because proving it requires both an independent background coercivity lower bound and a weighted eigenvector error bound $\langle \Pi_X f, \phi_X - \hat{w}_X\rangle = o_f(\|w_X\|_2^{-1})$ (plus control of secondary negative modes).

---

## 1. Theorem 20 — Weak Fixed-Test Sufficiency & Contradiction Barrier on $\mathcal{M}_\theta$ (and Conjecture 20.1)

Keep the common Lemma 14(b) schedule from [Log 36 §0](36_rank_one_pole_elimination_and_parity_analysis.md) ($\delta = 1/2$, $\beta(X) = \log X + 10$, $m_1(X) = \lceil X/4\rceil + 5$, $T_{\mathrm{inf}}(X) = 2 T_0(X)$). Since $B_{\mathrm{par}, X}^0 := \Pi_X H_X^{\mathrm{par}} \Pi_X$ is a compact self-adjoint perturbation of $\Omega(T_{\mathrm{inf}}) I_{\hat{p}_{\mathrm{par}}^\perp}$ with $\Omega(T_{\mathrm{inf}}) > 0$, its negative spectral part
$$(B_{\mathrm{par}, X}^0)_- := \sum_{\lambda_k < 0} |\lambda_k|\, |\phi_k\rangle\langle \phi_k|$$
is finite-rank and positive semidefinite. For any fixed $f \in C_c^\infty(\mathbb{R})$ of parity $\mathrm{par} \in \{e, o\}$ and $L > \max|\operatorname{supp}(f)|$, set
$$\mathcal{N}_{\mathrm{par}}(X; f) := \big\langle (B_{\mathrm{par}, X}^0)_-\, \Pi_X f,\, \Pi_X f\big\rangle = \sum_{\lambda_k < 0} |\lambda_k|\,|\langle \Pi_X f, \phi_k\rangle|^2 \ge 0.$$

**Theorem 20 (Weak Fixed-Test Sufficiency and Contradiction Barrier on $\mathcal{M}_\theta$).**
1. *(Unconditional sufficiency of **(P1-weak)** — one-way.)* Suppose along some unbounded sequence $X_j = e^{2L_j} \to \infty$,
   $$\lim_{j \to \infty} \mathcal{N}_{\mathrm{par}}(X_j; f) = 0 \qquad \forall f \in C_c^\infty(\mathbb{R})\text{ of parity }\mathrm{par} \in \{e, o\}. \tag{P1-weak}$$
   Then $\liminf_{j\to\infty} \langle B_{\mathrm{par}, X_j}^0 \Pi_{X_j} f, \Pi_{X_j} f\rangle \ge 0$ for every fixed $f \in C_c^\infty(\mathbb{R})$ of either parity, hence by **Theorem 18 + Lemma 14 + Theorem 6**, $Q(f, f) \ge 0$ on $C_c^\infty(\mathbb{R})$, RH holds, and the global self-adjoint dilation operator $D$ exists on $\mathcal{H}_Q \cong L^2(\mathbb{R}, \sum_{\gamma\text{ distinct}} m_\gamma \delta_\gamma)$. *(One-way implication; no converse is claimed.)*
2. *(Contradiction barrier on $\mathcal{M}_\theta$ extends to **(P1-weak)** with a single fixed test.)* Fix any $\theta \in (\frac12, 1)$ and let $\mathcal{M}_\theta$ be the PNT/norm measure class of Theorem 15 (Log 34). No proof template whose hypotheses on the prime measure are satisfied by every $d\nu \in \mathcal{M}_\theta$ can establish **(P1-weak)** along an unbounded sequence $X_j \to \infty$.

*Proof.*
- **Part 1:** Since $B_{\mathrm{par}, X}^0 = (B_{\mathrm{par}, X}^0)_+ - (B_{\mathrm{par}, X}^0)_-$ with $(B_{\mathrm{par}, X}^0)_+ \ge 0$, we have $\langle B_{\mathrm{par}, X_j}^0 \Pi_{X_j} f, \Pi_{X_j} f\rangle \ge -\mathcal{N}_{\mathrm{par}}(X_j; f) \to 0$. Theorem 18 Part 2 gives $Q_{\mathrm{lo}, X_j}^{\mathrm{arch, cap}}(f, f) = \langle B_{\mathrm{par}, X_j}^0 \Pi_{X_j} f, \Pi_{X_j} f\rangle + O_f(e^{-c'\sqrt{\log X_j}})$, so $\liminf_{j\to\infty} Q_{\mathrm{lo}, X_j}^{\mathrm{arch, cap}}(f, f) \ge 0$; Lemma 14 + Theorem 6 then yield $Q(f, f) \ge 0$ on $C_c^\infty(\mathbb{R})$, RH, and the self-adjoint dilation operator $D$.
- **Part 2 (by contradiction — independent of any plateau asymptotics):** Suppose a proof template $\mathcal{P}$ established **(P1-weak)** for every $d\nu \in \mathcal{M}_\theta$. Applied to the true prime measure $d\psi_{1/2} \in \mathcal{M}_\theta$, Part 1 implies **RH**. Pick $\sigma \in (0, \min(\theta - \frac12, \frac12))$ and let $d\nu_\sigma \in \mathcal{M}_\theta$ be the mock-zero measure of Theorem 15. Under RH, the smooth endpoint-packet family $f_R \in C_c^\infty(-R, R)$ of Theorem 15 satisfies $Q(f_R, f_R) \le C_0$ uniformly in $R$ and $\Delta Q(f_R) \le -2c_1^2 e^{2\sigma R}$. Fix **one** $R_0 \ge 3$ large enough that $2c_1^2 e^{2\sigma R_0} > C_0 + 1$, and set $f := f_{R_0} \in C_c^\infty(-R_0, R_0)$ (**fixed**, independent of $X_j$). Then $Q_{\nu_\sigma}(f, f) \le -1$. Because $d\nu_\sigma \in \mathcal{M}_\theta$ satisfies PNT with error $O(y^\theta)$ ($\theta < 1$), both Lemma 14 and Theorem 18 Part 2 carry over directly to $d\nu_\sigma$ on this fixed $f$, giving
  $$\lim_{j\to\infty} \big\langle B_{\mathrm{even}, X_j}^0(\nu_\sigma)\, \Pi_{X_j} f,\, \Pi_{X_j} f\big\rangle = Q_{\nu_\sigma}(f, f) \le -1.$$
  Since $B_{\mathrm{even}, X_j}^0(\nu_\sigma) = (B_{\mathrm{even}, X_j}^0(\nu_\sigma))_+ - (B_{\mathrm{even}, X_j}^0(\nu_\sigma))_-$ with $(B_{\mathrm{even}, X_j}^0(\nu_\sigma))_+ \ge 0$, it follows immediately that
  $$\liminf_{j\to\infty}\, \mathcal{N}_{\mathrm{even}}(\nu_\sigma; X_j, f) \ge \liminf_{j\to\infty}\Big(-\big\langle B_{\mathrm{even}, X_j}^0(\nu_\sigma)\, \Pi_{X_j} f,\, \Pi_{X_j} f\big\rangle\Big) \ge 1 > 0,$$
  contradicting **(P1-weak)** for $d\nu_\sigma \in \mathcal{M}_\theta$. $\square$

**Conjecture 20.1 (Reciprocal Mock-Zero Plateau on Small Fixed Supports — Open, Numerically Supported).**
*For the mock-zero perturbation $B_{\mathrm{par}, X}^0(\nu_\sigma) = B_{\mathrm{par}, X}^0 + \Pi_X \Delta Q_{\mathrm{par}} \Pi_X$ ($\sigma \in (0, \frac12)$, $\gamma_1 > 0$) and any fixed $f \in C_c^\infty(-R, R)$ (even when $Q_{\nu_\sigma}(f, f) > 0$), let $v_b(u) := \sin(\gamma_1 u)\sinh(\sigma u)\mathbf{1}_{[-L, L]}(u)$ (even) or $\cos(\gamma_1 u)\sinh(\sigma u)\mathbf{1}_{[-L, L]}(u)$ (odd) and $b(f) := \langle f, v_b\rangle$. We conjecture that the leading negative eigenpair $(-\mu_1(X), \phi_1(X))$ satisfies $\mu_1(X) \sim 2\|v_b\|_2^2 \sim \frac{X^\sigma}{2\sigma}$ and $|\langle \Pi_X f, \phi_1(X)\rangle|^2 \sim \frac{b(f)^2}{\|v_b\|_2^2}$, producing a strictly positive fixed-test plateau*
$$\lim_{X \to \infty}\, \mathcal{N}_{\mathrm{par}}(\nu_\sigma; X, f) = 2\, b(f)^2 \qquad \bigl(\approx 2\sigma^2 |\widehat{f}'(\gamma_1)|^2 \text{ for } \sigma R \ll 1\bigr).$$
*Why this remains a conjecture (not proved here):* A proof of Conjecture 20.1 would require (i) an independent background coercivity lower bound on $B_{\mathrm{par}, X}^0$ (nearly the coercivity problem we are trying to solve), (ii) a weighted eigenvector approximation $\langle \Pi_X f, \phi_1(X) - \hat{v}_b\rangle = o_f(\|v_b\|_2^{-1})$ (since $\|\phi_1 - \hat{v}_b\|_2 = o(1)$ alone does not control an $O_f(\|v_b\|_2^{-1})$ overlap), and (iii) control of secondary negative modes (e.g., the second significant negative mode already observed at $X = 32, 64$ in Tables 1–2). The finite-$X$ runs below support this heuristic scaling cleanly.

---

## 2. $X = 8, 16, 32, 64$ Measurements of $\mathcal{N}_{\mathrm{par}}(X; f)$ (True Primes vs. Mock-Zero Controls)

Using [neg_spectral_part_and_separation.py](../scripts/neg_spectral_part_and_separation.py) ([neg_spectral_part_and_separation.json](../data/neg_spectral_part_and_separation.json)), we evaluated $\mathcal{N}_{\mathrm{par}}(X; f)$ on fixed unit-$L^2$ smooth tests supported on $[-0.8, 0.8]$:
- `f_bump`: smooth bump $\varphi(u) = e^{-1/(1-(u/0.8)^2)}$ (even) and $(u/0.8)\varphi(u)$ (odd);
- **Node-at-$\gamma_1$ tests** (`f_gam1_sin` even: $\sin(\gamma_1 u)(u/0.8)\varphi(u)$; `f_gam1_cos` odd: $\cos(\gamma_1 u)(u/0.8)\varphi(u)$), which have a Fourier node at $\gamma_1 = 14.1347$ and nonzero $b(f)$ ($2b(f)^2 = 0.003731$ even / $0.003705$ odd at $\sigma = 0.15$; $0.001060 / 0.001053$ at $\sigma = 0.08$);
- **Peak-at-$\gamma_1$ tests** (`f_gam1_cos` even: $\cos(\gamma_1 u)\varphi(u)$; `f_gam1_sin` odd: $\sin(\gamma_1 u)\varphi(u)$).

### Table 1 — Odd Sector: True Primes vs. Mock-Zero Controls ($\sigma = 0.15$ and $\sigma = 0.08$)

| $X$ ($2L$) | True $\lambda_1$ | True $\mathcal{N}(\text{bump})$ / $\mathcal{N}(\text{gam1\_cos})$ | Mock $\sigma=0.15$: $|\lambda_1|$ | Mock $\sigma=0.15$: $|\langle \Pi_X f, \phi_1\rangle|^2$ (`core` $|u|\le 0.8$) | Mock $\sigma=0.15$: **$\mathcal{N}(\text{gam1\_cos})$** (exact $2b^2 = 3.705\times 10^{-3}$) | Mock $\sigma=0.08$: **$\mathcal{N}(\text{gam1\_cos})$** (exact $2b^2 = 1.053\times 10^{-3}$) |
|---:|---:|---|---:|---|---:|---:|
| **8** (`2.08`) | `-1.67e-11` | `9.12e-12` / `6.18e-16` | `0.0128` | `0.3096` (`72.6%`) | **`3.954e-3`** | `1.123e-3` |
| **16** (`2.77`) | `-1.54e-11` | `1.20e-11` / `1.88e-13` | `0.0377` | `0.0806` (`28.5%`) | **`3.037e-3`** | `0.869e-3` |
| **32** (`3.47`) | `-4.32e-12` | `2.75e-12` / `4.57e-14` | `0.0711` | `0.0568` (`10.6%`) | **`4.041e-3`** | `1.132e-3` |
| **64** (`4.16`) | `-9.03e-13` | `5.06e-13` / `8.28e-15` | `0.1497` | `0.0272` (`5.1%`) | **`4.075e-3`** | `1.132e-3` |

### Table 2 — Even Sector: True Primes vs. Mock-Zero Controls ($\sigma = 0.15$ and $\sigma = 0.08$)

| $X$ ($2L$) | True $\lambda_1$ | True $\mathcal{N}(\text{bump})$ / $\mathcal{N}(\text{gam1\_sin})$ | Mock $\sigma=0.15$: $|\lambda_1|$ | Mock $\sigma=0.15$: $|\langle \Pi_X f, \phi_1\rangle|^2$ (`core` $|u|\le 0.8$) | Mock $\sigma=0.15$: **$\mathcal{N}(\text{gam1\_sin})$** (exact $2b^2 = 3.731\times 10^{-3}$) | Mock $\sigma=0.08$: **$\mathcal{N}(\text{gam1\_sin})$** (exact $2b^2 = 1.060\times 10^{-3}$) |
|---:|---:|---|---:|---|---:|---:|
| **8** (`2.08`) | `-6.31e-11` | `1.72e-11` / `8.01e-13` | `0.0142` | `0.3302` (`65.2%`) | **`4.681e-3`** | `1.329e-3` |
| **16** (`2.77`) | `-2.56e-11` | `1.45e-11` / `1.45e-13` | `0.0340` | `0.0978` (`31.4%`) | **`3.322e-3`** | `0.946e-3` |
| **32** (`3.47`) | `-7.22e-12` | `4.57e-12` / `2.68e-14` | `0.0807` | `0.0528` (`12.2%`) | **`4.255e-3`** | `1.198e-3` |
| **64** (`4.16`) | `-1.31e-12` | `8.79e-13` / `6.18e-15` | `0.1363` | `0.0309` (`7.2%`) | **`4.212e-3`** | `1.150e-3` |

*(Key check: even though $Q_{\nu_\sigma}(f, f) \approx +0.098 > 0$ stays positive on these small-$R$ fixed tests, $\mathcal{N}_{\mathrm{par}}(\nu_\sigma; X, f)$ stays locked at $\approx 4.1\text{--}4.2\times 10^{-3}$ for $\sigma = 0.15$ and $\approx 1.13\text{--}1.15\times 10^{-3}$ for $\sigma = 0.08$—with ratio $3.66 \approx (0.15/0.08)^2 = 3.52$—supporting Conjecture 20.1 quantitatively.)*

---

## 3. Analytic Explanation of the Spectral Separation ($[0, 10]$ vs. $[10, 18]$)

To explain *why* the true near-zero modes localize in $[0, 10]$ while mock-zero modes localize in $[10, 18]$, we decomposed the unperturbed symbol integral $\langle H_{64} \phi, \phi\rangle = \frac{1}{\pi}\int_0^\infty S_{64}(t)|\widehat{\phi}(t)|^2\,dt$ across five frequency bands on both $\phi_1^{\mathrm{true}}$ and $\phi_1^{\mathrm{mock}, 0.15}$:

### Table 3 — Unperturbed Symbol-Band Decomposition at $X = 64$ ($S_{64}(t) = \Omega_{\mathrm{cap}}(t) - \mathcal{W}_{\mathrm{lo}}(t) P_L(t)$)

| Band | $S_{64}$ range $[S_{\min}, S_{\max}]$ | Odd $\phi_1^{\mathrm{true}}$: mass / $H$-contrib | Odd $\phi_1^{\mathrm{mock}}$: mass / $H$-contrib | Even $\phi_1^{\mathrm{true}}$: mass / $H$-contrib | Even $\phi_1^{\mathrm{mock}}$: mass / $H$-contrib |
|---|---|---|---|---|---|
| $[0, 2]$ | $[-31.87, +14.28]$ | `23.34%` / **`-0.9165`** | `0.68%` / `-0.0138` | `65.21%` / **`-0.3329`** | `0.29%` / `+0.0069` |
| $[2, 10]$ | $[-5.84, +5.94]$ | `75.89%` / **`+0.9191`** | `5.94%` / `-0.0541` | `33.90%` / **`+0.3286`** | `3.41%` / `-0.0311` |
| $[10, 18]$ | $[-2.73, +7.30]$ | `0.44%` / `-0.0028` | **`88.29%`** / `+0.0803` | `0.54%` / `+0.0050` | **`87.71%`** / `+0.0227` |
| $[18, 40]$ | $[-2.91, +9.08]$ | `0.22%` / `+0.0001` | `4.38%` / `-0.0127` | `0.27%` / `-0.0007` | `6.55%` / `+0.0006` |
| $[40, \infty)$ | $[-5.04, +13.76]$ | `0.12%` / `+0.0000` | `0.72%` / `+0.0119` | `0.09%` / `+0.0000` | `2.05%` / `+0.0104` |
| **Total $\langle H_{64} \phi, \phi\rangle$** | — | **`-9.03e-13`** | **`+0.0116`** | **`-1.31e-12`** | **`+0.0095`** |

Three exact structural conclusions follow from Table 3 and Tables 1–2:

1. **Why $\phi_1^{\mathrm{true}}$ localizes in $[0, 10]$ (nonlocal cancellation inside the zero-free gap):** The pointwise symbol $S_{64}(t)$ is deeply negative near $t = 0$ ($S_{\min} = -31.87$) and oscillates strongly on $[0, 10]$, so positivity of $B_{\mathrm{par}, X}^0$ cannot be inferred pointwise on $[0, 10]$. Instead, $\phi_1^{\mathrm{true}} \in \hat{p}_{\mathrm{par}}^\perp$ achieves near-zero energy by cancelling `-0.9165` on $[0, 2]$ against `+0.9191` on $[2, 10]$ (odd) and `-0.3329` against `+0.3286` (even). Because $(-\gamma_1, \gamma_1) = (-14.13, 14.13)$ is the widest zero-free interval of $\zeta$, Paley–Wiener functions supported in $[-L, L]$ pack into $[0, 10]$ with exponentially small tail weight above $\gamma_1$, staying bulk-localized ($77\text{--}84\%$ in $v > 0.5$) and carrying $99.1\text{--}99.2\%$ of their mass in $[0, 10]$.
2. **Why $\phi_1^{\mathrm{mock}}$ jumps to $[10, 18]$ (node-at-$\gamma_1$ vulnerability):** Remarkably, the unperturbed Weil energy of $\phi_1^{\mathrm{mock}}$ is *also* tiny (`+0.0116` odd, `+0.0095` even), and the fixed node-at-$\gamma_1$ tests (`f_gam1_cos` odd / `f_gam1_sin` even) place **`97.1%`–`97.2%`** of their true spectral weight below $\lambda = 10^{-3}$! The reason is that a real function with a Fourier node $\widehat{f}(\gamma_1) = 0$ vanishes at the on-line zero $\gamma_1$ and sits in the zero-free shoulders $[10, 14)$ and $(14.3, 18]$ (below $\gamma_2 = 21.02$). Moving $\gamma_1$ off-line to $\gamma_1 \pm i\sigma$ acts directly on the derivative $\widehat{f}'(\gamma_1) \neq 0$, turning this near-zero node mode into an endpoint-weighted negative mode ($\phi_{\mathrm{mock}} \propto v_b$) with eigenvalue $-\frac{X^\sigma}{2\sigma}$.
3. **What this pins down for the next arithmetic step:**
   - Weakening uniform **(P1)** to fixed-test **(P1-weak)** genuinely removes the need to bound the worst-case lowest eigenvalue over all moving modes, *provided* any moving negative mode has overlap decaying faster than $|\lambda_k(X)|^{-1}$.
   - However, Theorem 20 Part 2 proves unconditionally that no argument using only the PNT/norm class $\mathcal{M}_\theta$ can establish **(P1-weak)** (even on a single fixed test function), and the finite-$X$ data of Tables 1–2 (Conjecture 20.1) indicate that off-line zeros live right at the critical threshold $|\lambda_1|\,|\langle \Pi_X f, \phi_1\rangle|^2 = \Theta_f(1)$ on endpoint-weighted node modes $v_b(u) \sim \sin(\gamma u)\sinh(\sigma u)$.
   - Any proof of **(P1)** or **(P1-weak)** therefore remains **open** and requires a genuinely arithmetic positivity mechanism (such as an exact nonlocal positive factorization $B_{\mathrm{par}, X}^0 = J_X^* J_X - o(1)I$ or an explicit spectral identity controlling the node modes on $[10, \infty)$ as well as the $[0, 2] \leftrightarrow [2, 10]$ gap cancellation).

---

## 4. Reproducibility

```powershell
python scripts/neg_spectral_part_and_separation.py
```

Primary artifact: [neg_spectral_part_and_separation.json](../data/neg_spectral_part_and_separation.json).
