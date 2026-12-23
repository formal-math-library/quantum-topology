/-
The change of the preferred frame of the abelian vacua with the Lagrangian subgroup.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.TopologicalTheories.ConformalBlocks.Periods
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Preferred frames of the abelian vacua

A Lagrangian subgroup `L` gives a frame of the determinant line of the holomorphic one-forms: the
wedge of the forms with unit periods on a basis of `L`.  The frames of two subgroups differ by the
determinant `det R` of the periods over a basis of the second of the forms normalised on the first,
in a symplectic basis the automorphy factor `det (C Z + D)`.  A fractional power of this line needs
a logarithm.  Where the imaginary part of the period matrix is multiplied by `t`, the determinant is
a real polynomial in `i t`, so for `t → ∞`, at the cusp, its argument tends to a multiple of
`π / 2`.  The logarithm is taken up to such multiples, with the imaginary part zero at the cusp, and
followed from there to `t = 1`.

## Main definitions

* `FarTopology.ConformalBlocks.centralCharge`: the central charge of `sl(N)` at level `K`.
* `FarTopology.ConformalBlocks.IsCuspLogarithm`: the logarithm followed from the cusp.
* `FarTopology.ConformalBlocks.IsPeriodRatio`: the matrix of periods comparing two subgroups.
* `FarTopology.ConformalBlocks.IsFrameExponent`: the logarithm comparing two frames.
* `FarTopology.ConformalBlocks.frameFactor`: the scalar of a morphism with integer `s`.
-/

noncomputable section

open AlgebraicTopology BordismB
open scoped Manifold

namespace FarTopology.ConformalBlocks

/-- The central charge `K (N² - 1) / (K + N)` of `sl(N)` at level `K`.

See more: standard textbooks
Convention: the formula is used for `N ≥ 2`; where `K + N = 0` it reads as zero. -/
def centralCharge (N K : ℕ) : ℂ :=
  (K : ℂ) * ((N : ℂ) ^ 2 - 1) / ((K : ℂ) + N)

/-- The scalar by which a morphism with integer `s` changes flat sections, `Λ` comparing the
image of the first Lagrangian subgroup with the second: `exp ((c / 2) Λ)` times the framing
anomaly `exp (-π i c s / 4)`. -/
def frameFactor (c : ℂ) (Λ : ℂ) (s : ℤ) : ℂ :=
  Complex.exp (c / 2 * Λ - (Real.pi : ℂ) * Complex.I * c * (s : ℂ) / 4)

/-- The number `Λ` is a logarithm of `det R`, up to multiples of `π i / 2`, in the branch followed
from the cusp: with the imaginary part of `R` multiplied by `t`, the logarithm is continuous for
`t ≥ 1`, its imaginary part tends to zero as `t → ∞`, and it is `Λ` at `t = 1`. -/
def IsCuspLogarithm {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (Λ : ℂ) : Prop :=
  ∃ f : ℝ → ℂ, ContinuousOn f (Set.Ici 1) ∧
    (∀ t ≥ 1, Complex.exp (4 * f t) =
      (Matrix.of fun i j => (⟨(R i j).re, t * (R i j).im⟩ : ℂ)).det ^ 4) ∧
    Filter.Tendsto (fun t => (f t).im) Filter.atTop (nhds 0) ∧ f 1 = Λ

variable (S : ClosedOrientedManifold 2) [ChartedSpace ℂ S.carrier]

/-- `R` compares the subgroups `L` and `L'` of first cohomology on a curve: for bases of the two
subgroups by classes with dual loops and for the holomorphic forms with unit periods on the first
basis, `R` is the matrix of the periods over the second. -/
def IsPeriodRatio (L L' : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (a b : Fin n → singularCohomologyB ℤ S.carrier ℤ 1) (γ δ : Fin n → ℝ → S.carrier)
    (ω : Fin n → CovectorField S.carrier),
    LinearIndependent ℤ a ∧ Submodule.span ℤ (Set.range a) = L ∧
    LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = L' ∧
    (∀ i, IsDualLoop S (a i) (γ i) ∧ IsDualLoop S (b i) (δ i)) ∧
    (∀ j, ω j ∈ holomorphicForms S.carrier) ∧
    ∀ i j, pathIntegral (ω j) (γ i) = (if i = j then 1 else 0) ∧
      R i j = pathIntegral (ω j) (δ i)

/-- **The comparison of the preferred frames of the abelian vacua** of two Lagrangian subgroups.
The forms normalised on a basis of a subgroup give its frame, their wedge, up to sign.  The frames
of `L` and `L'` differ by `det R`, where `R` holds the periods over a basis of `L'` of the forms
normalised on `L`; in a symplectic basis this is the automorphy factor `det (C Z + D)`.  `Λ` is the
logarithm of this factor, up to a multiple of `π i / 2`, by which its powers are taken.  Its branch
is followed from the cusp, where the imaginary part of the periods `Z` tends to infinity.

These frames are the preferred sections of the ghost theory, and the exponents are the only numbers
that compare them (`isFrameExponent_iff_isFrameLogarithm`).  Where `L` and `L'` meet in corank `k`,
the preferred frame of the ghost vacua (`FurtherNotions.Ghost.IsPreferredFrame`) for `L` is, up to a
sign, `i ^ k exp Λ` times that for `L'`, with `|Im Λ| ≤ k π / 2`, and three exponents compose with
Wall's index (`FrameTests.forall_isFrameExponent_iff_preferredFrame`).  Along a smooth path of
pointed curves the exponent is continuous (`FrameTests.continuous_isFrameExponent`), so the powers
are those over Teichmüller space.

Each pair of subgroups has exactly one exponent, whatever bases, loops and forms are taken
(`FrameTests.existsUnique_isFrameExponent`).  Where `R` is a point `Z` of Siegel's half space, as
for transverse subgroups in dual bases, `Λ` is the continuous logarithm of `det (Z / i)` which
vanishes at `Z = i` (`FrameTests.isFrameExponent_dual_bases`).  In general its imaginary part is
minus half that of the term `Tr Log (-T)`, `T = R⁻¹ R̄`, in Souriau's explicit Maslov index, over
the eigenvalues other than `1` (`isFrameExponent_iff_souriau`), so that exponents compose up to
Wall's index of three subgroups (`IsFrameExponent.add_sub`).

The scalar of a morphism of marked surfaces with integer `s` is then `frameFactor c Λ s`, `c` the
central charge: the power `c / 2` of the determinant with the anomaly of `s`.  The atlas is that of
a complex structure of the surface, and the subgroups are Lagrangian; the forms normalised on `L`
are then a basis of the holomorphic forms.

See more: standard notion (Andersen and Ueno, Abelian conformal field theory and determinant bundles, preferred sections)
See more: andersen-ueno-rt-from-cft p.3
See more: Souriau (1976), Construction explicite de l'indice de Maslov
Convention: `Λ` is the logarithm, up to a multiple of `π i / 2`, of the change `det R = det (C Z + D)` of the frames of normalised forms, a power of which is the ghost one, in the branch from the cusp `Z = X + i t Y`, `t → ∞`, where `Im Λ = 0`: the same for all bases, loops and forms. -/
def IsFrameExponent (L L' : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) (Λ : ℂ) : Prop :=
  (∃ C : ComplexStructure S, C.chartedSpace = ‹ChartedSpace ℂ S.carrier›) ∧
    S.IsCupLagrangian L ∧ S.IsCupLagrangian L' ∧
      ∃ (n : ℕ) (R : Matrix (Fin n) (Fin n) ℂ), IsPeriodRatio S L L' R ∧ IsCuspLogarithm R Λ

end FarTopology.ConformalBlocks

end
