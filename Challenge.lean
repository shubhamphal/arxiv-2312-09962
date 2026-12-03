module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace Arxiv231209962

open MeasureTheory Measure ProbabilityTheory Filter Set
open scoped BigOperators Topology ENNReal NNReal

/-- Ambient Euclidean space `R^{d + 1}` containing the unit `d`-sphere. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- Real polynomials in `d + 1` variables. -/
abbrev Poly (d : ℕ) := MvPolynomial (Fin (d + 1)) ℝ

/-- The unit `d`-sphere `S^d` in `R^{d + 1}`. -/
def sphere (d : ℕ) : Set (Ambient d) :=
  Metric.sphere 0 1

/-- Degree-`ℓ` homogeneous harmonic polynomials in `d + 1` variables. -/
def isHarmonicOfDegree {d : ℕ} (ℓ : ℕ) (p : Poly d) : Prop :=
  p.IsHomogeneous ℓ ∧ (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) = 0

/-- Evaluation of a polynomial in `d + 1` variables on `Ambient d`. -/
noncomputable def evalPoly {d : ℕ} (p : Poly d) (x : Ambient d) : ℝ :=
  MvPolynomial.eval (fun i => x i) p

/-- An orthonormal basis of the space of degree-`ℓ` homogeneous harmonic polynomials,
with respect to the `d`-dimensional Hausdorff measure on `S^d`. -/
def isHarmonicBasis {d n : ℕ} (ℓ : ℕ) (Y : Fin n → Poly d) : Prop :=
  (∀ i, isHarmonicOfDegree ℓ (Y i)) ∧
  (∀ i j, (∫ x in sphere d, evalPoly (Y i) x * evalPoly (Y j) x
      ∂(Measure.hausdorffMeasure (d : ℝ))) = if i = j then 1 else 0) ∧
  (∀ p : Poly d, isHarmonicOfDegree ℓ p →
    ∃ c : Fin n → ℝ, ∑ i, MvPolynomial.C (c i) * Y i = p)

/-- Nodal volume measured with `Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)`. -/
noncomputable def nodalVolume {d n : ℕ} (Y : Fin n → Poly d)
    (a : Fin n → ℝ) : ℝ :=
  (Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
    {x ∈ sphere d | (∑ i, a i * evalPoly (Y i) x) = 0}).toReal

/-- Euclidean-normalized `k`-dimensional Hausdorff measure, scaled by the canonical
Haar factor so that it coincides with Lebesgue measure on `k`-dimensional Euclidean
subspaces and with Riemannian `k`-volume on smooth `k`-dimensional submanifolds. -/
noncomputable def riemannianHausdorff (k : ℕ) {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : Measure X :=
  addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin k)))
    (Measure.hausdorffMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ)) •
      Measure.hausdorffMeasure (k : ℝ)

/-- Riemannian `(d - 1)`-dimensional nodal volume of `sum_i a_i Y_i` on `S^d`. -/
noncomputable def riemannianNodalVolume {d n : ℕ} (Y : Fin n → Poly d)
    (a : Fin n → ℝ) : ℝ :=
  (riemannianHausdorff (d - 1)
    {x ∈ sphere d | (∑ i, a i * evalPoly (Y i) x) = 0}).toReal

/-- Product measure of `n` independent standard real Gaussian variables. -/
noncomputable def gaussianCoefficients (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- Explicit positive high-energy asymptotic constant
`lim_{ℓ -> infty} ℓ^(d - 2) * Cov(L_{ℓ; d - 1}, T_{ℓ; d})^2 / Var(T_{ℓ; d})`
for the sample-trispectrum variance contribution to the Riemannian nodal volume
on `S^d` (`d >= 3`). Equals `32 * pi^2 / 5625` at `d = 3` and `pi^2 / 9` at `d = 4`. -/
noncomputable def trispectrumConstant (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (d - 2) * Real.pi ^ (d - 1) * ((d : ℝ) ^ 2 - (d : ℝ) - 4) ^ 2 *
    Real.Gamma (d : ℝ) * Real.Gamma ((d : ℝ) - 2) * Real.Gamma ((d : ℝ) / 2 - 1) /
    (3 * (d : ℝ) * ((d : ℝ) + 2) ^ 2 * (3 * (d : ℝ) - 4) ^ 2 *
      Real.Gamma (((d : ℝ) - 1) / 2) ^ 2 * Real.Gamma ((3 * (d : ℝ) - 6) / 2))

/-- The explicit sample-trispectrum variance contribution constant is strictly positive
in every dimension `d ≥ 3`. -/
theorem trispectrumConstant_pos (d : ℕ) (hd : 3 ≤ d) :
    0 < trispectrumConstant d := by
  sorry

/-- On the three-sphere `S^3`, the explicit sample-trispectrum nodal-area variance constant
equals `32 * π^2 / 5625`. -/
theorem trispectrumConstant_three :
    trispectrumConstant 3 = 32 * Real.pi ^ 2 / 5625 := by
  sorry

/-- On the four-sphere `S^4`, the explicit sample-trispectrum nodal-volume variance constant
equals `π^2 / 9`. -/
theorem trispectrumConstant_four :
    trispectrumConstant 4 = Real.pi ^ 2 / 9 := by
  sorry

/-- Sharp quantitative lower bound for the Riemannian nodal-volume variance of random degree-`ℓ`
hyperspherical harmonics on `S^d` in every dimension `d ≥ 3`, achieving the full sample-trispectrum
asymptotic constant `trispectrumConstant d`. -/
theorem arxiv_2312_09962_explicit_constant (d : ℕ) (hd : 3 ≤ d) (c : ℝ)
    (hc : c < trispectrumConstant d) :
    ∃ L : ℕ, 0 < L ∧ ∀ ℓ : ℕ, L ≤ ℓ → ∀ n : ℕ, 0 < n → ∀ Y : Fin n → Poly d,
      isHarmonicBasis ℓ Y →
        c / (ℓ : ℝ) ^ (d - 2) ≤ variance (riemannianNodalVolume Y) (gaussianCoefficients n) := by
  sorry

/-- **Marinucci-Rossi-Todino Nodal Volume Variance Lower Bound (`arXiv:2312.09962`)**:
for every dimension `d ≥ 3`, there exist `c > 0` and `L > 0` such that the nodal volume variance
of every degree-`ℓ` isotropic Gaussian hyperspherical harmonic on `S^d` with `ℓ ≥ L` satisfies
`c / ℓ^(d - 2) ≤ Var(nodalVolume Y)`. -/
theorem arxiv_2312_09962 :
    ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, 0 < L ∧
      ∀ ℓ : ℕ, L ≤ ℓ → ∀ n : ℕ, 0 < n → ∀ Y : Fin n → Poly d,
        isHarmonicBasis ℓ Y →
          c / (ℓ : ℝ) ^ (d - 2) ≤ variance (nodalVolume Y) (gaussianCoefficients n) := by
  sorry

end Arxiv231209962

end
