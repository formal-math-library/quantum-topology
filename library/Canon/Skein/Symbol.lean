/-
The symbol of a skein for the weight filtration of the skein algebra of a surface.
-/
import Canon.Skein.WeightFiltration
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The symbol of a skein

Let `𝒞` be the set of the edges of an ideal triangulation of a surface `F` of finite type, and
let `𝓕_i` be the terms of the weight filtration of the skein algebra of `F`
(`Skein.weightFiltration`): the term `𝓕_i` consists of the zero skein and of the skeins of
weight at most `i`.  The quotients `G_i = 𝓕_i / 𝓕_{i-1}` are the pieces of the associated graded
algebra.  A skein `β ≠ 0` of weight `w` has a class in `G_w`, the sum of the classes of the
simple diagrams of weight `w` in its expansion, each with its coefficient.  This class, in the
degree `w` of the direct sum of the pieces, is the symbol of `β` (Abdiel and Frohman).

## Main definitions

* `Skein.weightGradedPiece o R A 𝒞 i`: the piece `G_i = 𝓕_i / 𝓕_{i-1}`, with the class map
  `Skein.weightGradedPiece.mk o R A 𝒞 i` from `𝓕_i` onto it.
* `Skein.symbol o R A 𝒞 β`: the symbol of the skein `β`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The piece `G_i = 𝓕_i / 𝓕_{i-1}` of the graded module associated with the weight filtration
of the skein algebra of `F` for `𝒞`: the quotient of the term `𝓕_i` by the submodule of its
elements which lie in the term `𝓕_{i-1}`. -/
def weightGradedPiece [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (𝒞 : Finset (Set F)) (i : ℤ) : Type _ :=
  weightFiltration o R A 𝒞 i ⧸
    (weightFiltration o R A 𝒞 (i - 1)).submoduleOf (weightFiltration o R A 𝒞 i)

instance [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (𝒞 : Finset (Set F)) (i : ℤ) : AddCommGroup (weightGradedPiece o R A 𝒞 i) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (𝒞 : Finset (Set F)) (i : ℤ) : Module R (weightGradedPiece o R A 𝒞 i) :=
  inferInstanceAs (Module R (_ ⧸ _))

/-- The class in the piece `G_i` of a skein of the term `𝓕_i`: the quotient map from `𝓕_i` onto
`G_i = 𝓕_i / 𝓕_{i-1}`. -/
def weightGradedPiece.mk [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R]
    (A : Rˣ)
    (𝒞 : Finset (Set F)) (i : ℤ) :
    weightFiltration o R A 𝒞 i →ₗ[R] weightGradedPiece o R A 𝒞 i :=
  Submodule.mkQ _

open Classical in
/-- The *symbol* `σ(β)` of a skein `β` of the oriented surface `F` over `R` at `A`, for a finite
set `𝒞` of subsets of `F`, in the source the edges of an ideal triangulation of `F`: an element
of the direct sum of the pieces `G_i = 𝓕_i / 𝓕_{i-1}` of the weight filtration
(`Skein.weightFiltration`).  Let `w` be the least integer `i` with `β ∈ 𝓕_i`, the weight of
`β`.  The symbol is the class of `β` in `G_w`, in the degree `w` of the direct sum.  The simple
diagrams of weight less than `w` lie in `𝓕_{w-1}`; so, in the expansion of `β` in the basis of
the classes of the simple diagrams, this class is the sum of the classes `[f_S]` of the simple
diagrams `S` of weight `w`, each with its coefficient.  The symbol of the zero skein is `0`:
every term contains it, the infimum of the set of all integers is `0` by convention, and the
class of the zero skein in `G_0` is zero.

See more: abdiel-frohman-frobenius p.13
See more: abdiel-frohman-frobenius p.12
See more: abdiel-frohman-frobenius p.13
Convention: a skein in no term of the filtration has the symbol `0`, a default outside the source's setting, where the simple diagrams span. Any commutative ring `R`, unit `A`, oriented manifold `F` and subsets in `𝒞` are allowed; the source has an integral domain and the edges of an ideal triangulation. -/
def symbol [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (𝒞 : Finset (Set F)) (β : SkeinModule (thickenedOrientation o) R A) :
    DirectSum ℤ (weightGradedPiece o R A 𝒞) :=
  if h : β ∈ weightFiltration o R A 𝒞 (sInf {i : ℤ | β ∈ weightFiltration o R A 𝒞 i}) then
    DirectSum.of (weightGradedPiece o R A 𝒞) (sInf {i : ℤ | β ∈ weightFiltration o R A 𝒞 i})
      (weightGradedPiece.mk o R A 𝒞 _ ⟨β, h⟩)
  else 0

end Skein
