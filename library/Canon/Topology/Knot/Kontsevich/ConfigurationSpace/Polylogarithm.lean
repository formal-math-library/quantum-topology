import Canon.Topology.Knot.Kontsevich.ConfigurationSpace
import Canon.Topology.Knot.Kontsevich.Integral
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory

noncomputable section

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- The mapping degree of `D` with respect to the label `x`: its degree minus the number of its
legs labelled `x`, the degree shift of `ι_x D : B → A`.
See more: bar-natan-le-thurston-wheels, §4.4, unnumbered.
Catalogue: qt-def-mapping-degree. -/
def mappingDegree (D : JacobiDiagram X Y) (x : Y) : ℤ :=
  (D.degree : ℤ) - (D.legIndices x).card

open Classical in
/-- The part of mapping degree `m` with respect to `x` of a combination of diagrams.
See more: bar-natan-le-thurston-wheels, §4.4, p.21, prose (unnumbered).
Catalogue: qt-con-the-mapping-degree-0-part-h0-z-x-of-h-z-x. -/
def mappingDegreePart (R : Type*) [CommRing R] (x : Y) (m : ℤ) :
    (JacobiDiagram X Y →₀ R) →ₗ[R] (JacobiDiagram X Y →₀ R) :=
  Finsupp.linearCombination R fun D => if D.mappingDegree x = m then .single D 1 else 0

end JacobiDiagram

namespace InstantonFloer

/-- The curvature `F_A = dA + A ∧ A` of a `2 × 2`-matrix valued 1-form `A` on `ℂ × ℂ`:
`F_A(u, v) = ∂_u A(v) - ∂_v A(u) + [A(u), A(v)]` at `q`, derivatives taken entrywise.
See more: kronheimer-mrowka-unknot-detector, §2.4, unnumbered, equation (5).
Catalogue: qt-not-the-chern-weil-integral-a. -/
def curvature (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (q u v : ℂ × ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j => fderiv ℝ (fun p => A p v i j) q u - fderiv ℝ (fun p => A p u i j) q v) +
    (A q u * A q v - A q v * A q u)

/-- The Chern–Weil integral `κ(A) = (1/8π²) ∫_{U ∖ Σ} tr(F_A ∧ F_A)` over `U ⊆ ℂ × ℂ`, off
`Σ = ℂ × {0}`: `tr(F_A ∧ F_A)` is evaluated on the oriented frame `e = (1,0), (i,0), (0,1), (0,i)`
(the six `(2,2)`-shuffles with their signs) and integrated against Lebesgue measure.
See more: kronheimer-mrowka-unknot-detector, §2.4, unnumbered, equation (5).
Catalogue: qt-not-the-chern-weil-integral-a. -/
def chernWeilIntegral (U : Set (ℂ × ℂ)) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    ℂ :=
  let e : Fin 4 → ℂ × ℂ := ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]
  let F (q : ℂ × ℂ) (a b : Fin 4) := curvature A q (e a) (e b)
  ((8 * Real.pi ^ 2 : ℝ)⁻¹ : ℂ) * ∫ q in U ∩ {q | q.2 ≠ 0}, Matrix.trace
    (F q 0 1 * F q 2 3 - F q 0 2 * F q 1 3 + F q 0 3 * F q 1 2 + F q 1 2 * F q 0 3 -
      F q 1 3 * F q 0 2 + F q 2 3 * F q 0 1)

end InstantonFloer

namespace Complex

/-- Goncharov's multiple polylogarithm `Li_{a₁,…,aₙ}(z₁,…,zₙ) = ∑_{0<k₁<⋯<kₙ} z₁^{k₁}⋯zₙ^{kₙ} /
(k₁^{a₁}⋯kₙ^{aₙ})`, as a `tsum` (junk `0` off the domain of absolute convergence); `Li_∅ = 1`.
See more: cdm-vassiliev-book, footnote 1, p. 290.
Catalogue: qt-def-multiple-polylogarithm. -/
def multivariatePolylog {n : ℕ} (a : Fin n → ℕ) (z : Fin n → ℂ) : ℂ :=
  ∑' k : {k : Fin n → ℕ // StrictMono k ∧ ∀ i, 0 < k i}, ∏ i, z i ^ k.1 i / (k.1 i : ℂ) ^ a i

/-- The multiple polylogarithm `Li_{a₁,…,aₙ}(z) = ∑_{0<k₁<⋯<kₙ} z^{kₙ} / (k₁^{a₁}⋯kₙ^{aₙ})`,
convergent for `|z| < 1` (`z^{kₙ} = z^{max kᵢ}`; junk `0` off the domain of absolute convergence);
`Li_∅ = 1`.
See more: cdm-vassiliev-book, footnote 1, p. 290.
Catalogue: qt-def-multiple-polylogarithm. -/
def multiplePolylog {n : ℕ} (a : Fin n → ℕ) (z : ℂ) : ℂ :=
  ∑' k : {k : Fin n → ℕ // StrictMono k ∧ ∀ i, 0 < k i},
    z ^ Finset.univ.sup k.1 / ∏ i, (k.1 i : ℂ) ^ a i

end Complex
