# Coarsened Symmetric-Difference Reconstruction on Prime Cyclic Groups

**Hexagonal Lattice Girth, Exact First Separation, and Split Weight Enumerator Collisions**

**TL;DR:** Exact first-separation identity and split weight-enumerator collisions for coarsened symmetric-difference reconstruction on prime cyclic groups, verified with zero-floating-point arithmetic and pure-kernel Lean 4.

This repository contains the manuscript, exact-arithmetic verification suite (Python & C, zero floating-point arithmetic), and pure-kernel Lean 4 (`v4.37.0-rc1`) formalization for our study of coarsened symmetric-difference reconstruction on prime cyclic groups $\mathbb{Z}/p\mathbb{Z}$ and split weight enumerators of systematic double-circulant binary linear codes.

## Main Results

Let $\Psi_k(A; T) := \sum_{D \subseteq \mathbb{Z}/n\mathbb{Z},\; |D|=k} T^{\left|\bigoplus_{d \in D}(A+d)\right|}$ denote the coarsened $k$-th order symmetric-difference spectrum of $A \subseteq \mathbb{Z}/n\mathbb{Z}$ (equivalently, the input-weight-$k$ slice of the split weight enumerator of the systematic double-circulant code $C(A) = \{(u, u H_A)\}$), and let $m^*(p)$ be the minimal order $M$ such that $(\Psi_1(A),\dots,\Psi_M(A))$ determines $A \subseteq \mathbb{Z}/p\mathbb{Z}$ up to $\mathrm{AGL}(1,\mathbb{Z}/p\mathbb{Z})$ (or $\infty$ if two inequivalent subsets share all $\Psi_k$).

Whereas the *ordered* $3$-deck reconstructs every subset of $\mathbb{Z}/p\mathbb{Z}$ for every prime $p$ (Keleti–Kolountzakis 2006; Pebody 2004), we prove:

1. **Theorem 1 (Hexagonal Lattice Girth & Exact First-Separation Identity)**: For any three-element set $A_a = \{0,1,a\} \subset \mathbb{Z}/p\mathbb{Z}$ and lattice $L_a = \{(x,y) \in \mathbb{Z}^2 : x + ay \equiv 0 \pmod p\}$ with hexagonal norm $\|(x,y)\|_{\mathrm{hex}} = \max(|x|,|y|,|x+y|)$ and first successive minimum $\lambda_1(a)$:
   - $\Psi_k(A_a; T) = \Psi_k^{\mathrm{gen}}(p; T)$ is independent of $a$ for all $1 \le k < \lambda_1(a)$.
   - At $k = \lambda_1(a) \ge 3$,
     $$\Psi_k(A_a; T) - \Psi_k^{\mathrm{gen}}(p; T) = p \cdot N_{\mathrm{cyc}}(L_a, k) \cdot T^k(1 - T^2)^k, \qquad N_{\mathrm{cyc}}(L_a, k) = \sum_{\{\pm v\} \subset L_a,\; \|v\|_{\mathrm{hex}}=k} \frac{1}{k}\binom{k}{m(v)} \ge 1.$$
   - Consequently, $\Psi_k(A_a) = \Psi_k^{\mathrm{gen}}(p) \iff k < \lambda_1(a)$.

2. **Theorem 2 (Universal $\Omega(\sqrt{p})$ Lower Bound & Minkowski Tightness)**: For every prime $p \ge 13$,
   $$m^*(p) \ge m^*_{w=3}(p) \ge \left\lfloor \frac{1 + \sqrt{1 + \frac{8}{3}(p-9)}}{2} \right\rfloor + 1 = \sqrt{\tfrac{2}{3}p} - O(1)$$
   (refined asymptotically via primitive lattice points to $(\frac{\pi}{3} - o(1))\sqrt{p}$, matching Minkowski's upper bound $\lambda_1(a) \le \frac{2}{\sqrt{3}}\sqrt{p}$ within $10.3\%$).

3. **Theorem 3 (Unified 2D Split-MacWilliams Nullity Theorem)**: For every odd $n = 2r+1$ and both even-weight and odd-weight $A \subseteq \mathbb{Z}/n\mathbb{Z}$, fixing $\Psi_0,\dots,\Psi_k$ in the double-circulant Split-MacWilliams system leaves exact $\mathbb{Q}$-nullity $\binom{r-k+1}{2}$ (and $\binom{r-k}{2}$ for maximal-rank even-weight $A$). Hence $m^*(p) \in \{1, \dots, (p-1)/2\} \cup \{\infty\}$ for every odd prime $p$.

4. **Theorem 4 (Exhaustive Census for $p \le 23$ & Full-SWE Collisions)**:
   - $m^*(3)=m^*(5)=1$, $m^*(7)=2$, $m^*(13)=4$, $m^*(19)=5$, and **$m^*(11)=m^*(17)=m^*(23)=\infty$**.
   - At $p=11$ ($A_1=\{0,1,2,4\}$ vs $A_2=\{0,1,3,4\}$, rank $10$) and $p=17$ ($A_1=\{0,2,3,4,5,9\}$ vs $A_2=\{0,2,3,4,6,9\}$, rank $16$), $C(A_1)$ and $C(A_2)$ are **not even $S_{2p}$-equivalent** yet share identical full split weight enumerators.
   - Lifting the $p=11$ pair gives an infinite dense composite family $m^*(11k)=\infty$ at density $4/11$.

## Repository Structure

| Path | Description |
| :--- | :--- |
| `paper/coarsened_reconstruction_prime_cyclic.tex` | Full LaTeX manuscript (Theorems 1–4, complete proofs, open problems) |
| `verify_all_route2_theorems.py` | Standalone 100% exact (`int` / `fractions.Fraction`) verifier for Theorems 1–4 |
| `verify_exact_delta_identity.c` | Exact C verifier for Theorem 1(b) across $p \in \{13,\dots,43\}$, $k \le 6$ (25/25 exact matches) |
| `test_k_genericity.c` | Exhaustive $w=3$ sufficiency & sharpness checker for $p \in \{13,\dots,43\}$ |
| `compute_mstar_primes.c` | Exhaustive $\mathrm{AGL}$-orbit census of $m^*(p)$ for primes $p \le 19$ |
| `scan_p23_mstar.c` | Exhaustive $8{,}384$-orbit census of $m^*(23)$ |
| `lean/` | Zero-dependency pure-kernel Lean 4 (`v4.37.0-rc1`) formalization (**26/26 verified**) |
| `AUDIT_LOG.md` | Complete verification & pure-kernel Lean 4 audit trail |

## Reproduction

### 1. Exact Python Verification (Zero Dependencies, Python 3.9+)
```bash
python3 verify_all_route2_theorems.py
```

### 2. Exact C Verification (Theorem 1 First-Separation Identity & $p \le 43$ Census)
```bash
clang -O3 verify_exact_delta_identity.c -o /tmp/verify_exact_delta_identity && /tmp/verify_exact_delta_identity
clang -O3 test_k_genericity.c -o /tmp/test_k_genericity && /tmp/test_k_genericity
```

### 3. Pure-Kernel Lean 4.37.0-rc1 Verification & Axiom Audit
```bash
cd lean && bash scripts/audit.sh
```
Expected output: `Build completed successfully (9 jobs).`, `PASS: Strict axiom allowlist verified across 26 declarations.`, `=== ALL AUDITS PASSED ===`.

## How to cite

See `CITATION.cff` in this repository for machine-readable citation metadata.

## License

MIT License. See `LICENSE` for details.
