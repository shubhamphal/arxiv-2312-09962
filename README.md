# arxiv-2312-09962

Lean 4 formalization establishing a matching $\Omega(\ell^{-(d-2)})$ lower bound for the variance of the $(d-1)$-dimensional nodal volume of random degree-$\ell$ hyperspherical harmonics on $\mathbb{S}^d$ in every dimension $d \ge 3$, resolving the sharpness conjecture of Domenico Marinucci, Maurizia Rossi, and Anna Paola Todino ([arXiv:2312.09962](https://arxiv.org/abs/2312.09962), after (1.2)) with the exact closed-form high-energy sample-trispectrum variance constant

$$c_*(d) = \frac{2^{d-2}\,\pi^{d-1}\,(d^2 - d - 4)^2\,\Gamma(d)\,\Gamma(d-2)\,\Gamma(d/2 - 1)}{3\,d\,(d+2)^2\,(3d-4)^2\,\Gamma((d-1)/2)^2\,\Gamma((3d-6)/2)} > 0.$$

In particular, $c_*(3) = \frac{32}{5625}\pi^2$ and $c_*(4) = \frac{1}{9}\pi^2$, and $\lim_{d \to 2^+} (d - 2)\,c_*(d) = \frac{1}{32}$ recovers Wigman's constant for $\mathbb{S}^2$.

## Repository layout

- `Arxiv231209962.lean` — self-contained proof in namespace `Arxiv231209962`, developing the $C^1$ Riemannian area formula, tubular nodal-volume approximation, kinematic Stiefel–Crofton identity, deterministic degree bound, spherical harmonic addition kernel and Gegenbauer ODE, almost-sure nodal regularity, three-variable fourth-Hermite Kac–Rice projection onto the sample trispectrum, uniform Sonin bounds and Mehler–Heine convergence for the Bessel spherical average $g_d$, and exact closed-form evaluation of the fourth-moment Bessel integrals $I_{g^4}(d)$, $I_{g^2 g'^2}(d)$, $I_{g'^4}(d)$, and $I_4(d)$.
- `Challenge.lean` — standalone problem definitions and theorem statements verified by [`comparator`](https://github.com/leanprover/comparator).
- `Solution.lean` — solution entry point importing `Arxiv231209962`.
- `comparator.json` — `comparator` configuration (`propext`, `Quot.sound`, `Classical.choice`, with `enable_nanoda: true`).
- `formalization.yaml` — project and claim metadata.
- `paper/arxiv_2312_09962.tex`, `paper/arxiv_2312_09962.pdf` — companion mathematical exposition.

## Main declarations

| Declaration | Description |
| :--- | :--- |
| `Arxiv231209962.trispectrumConstant` | Closed-form high-energy sample-trispectrum constant $c_*(d)$ |
| `Arxiv231209962.trispectrumConstant_pos` | Strict positivity $0 < c_*(d)$ for every $d \ge 3$ |
| `Arxiv231209962.trispectrumConstant_three` | Evaluation $c_*(3) = 32\pi^2 / 5625$ |
| `Arxiv231209962.trispectrumConstant_four` | Evaluation $c_*(4) = \pi^2 / 9$ |
| `Arxiv231209962.arxiv_2312_09962_explicit_constant` | For all $d \ge 3$ and $c < c_*(d)$, $\mathrm{Var}(\mathcal{L}_{\ell; d-1}) \ge c\,\ell^{-(d-2)}$ for all sufficiently large $\ell$ |
| `Arxiv231209962.arxiv_2312_09962` | Existence of $c > 0$ and $L > 0$ with $\mathrm{Var}(\mathrm{nodalVolume}\ Y) \ge c\,\ell^{-(d-2)}$ for all $\ell \ge L$ |

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Building and verification

Requires Lean `v4.35.0-rc2` (see `lean-toolchain`):

```bash
lake exe cache get
lake build
```

To verify `Solution` against `Challenge` with `comparator`:

```bash
lake env comparator comparator.json
```

## License

Licensed under Apache-2.0 (see `LICENSE`).
