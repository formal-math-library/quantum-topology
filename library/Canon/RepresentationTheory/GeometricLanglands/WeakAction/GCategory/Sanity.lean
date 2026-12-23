import Canon.Lemmas.ComplementaryLemmas.ConvolutionModule
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.GCategory
import Mathlib.RingTheory.HopfAlgebra.Convolution

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open AlgebraicGeometry.AffineGroupScheme
open scoped TensorProduct

universe u

namespace ComplementaryLemmas.GCategorySanity

open ConvolutionModule WithConv

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section General

variable (C : GCategory k A)

/-- A set with two elements is not a `G`-category. -/
theorem isEmpty_equivalence_discrete : IsEmpty (C ≌ Discrete Bool) := by
  refine ⟨fun e => Bool.false_ne_true (Discrete.eq_of_hom (X := ⟨false⟩) (Y := ⟨true⟩) ?_)⟩
  exact e.counitIso.inv.app _ ≫ e.functor.map 0 ≫ e.counitIso.hom.app _

/-- The zero sheaf on `G` sends every object to zero. -/
theorem isZero_actionObj {M : BialgebraRep k A} (hM : IsZero M) (X : C) : IsZero (M ⊙ₗ X) := by
  obtain ⟨_, _, _⟩ := C.isLeftModuleCategory.isBilinearCocontinuous_leftAction.2 X
  exact ((curriedAction (BialgebraRep k A) C).flip.obj X).map_isZero hM

/-- A point `g` of `G` acts on a `G`-category by its skyscraper sheaf. -/
def pointAct (g : WithConv (A →ₐ[k] k)) : C ⥤ C :=
  (curriedAction (BialgebraRep k A) C).obj (character g.ofConv)

/-- The unit of `G` acts as the identity. -/
def pointActOne : pointAct C 1 ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => λₗ X) fun f => (actionUnitIso_hom_naturality f).symm

/-- A product in `G` acts as the composite of the two factors. -/
def pointActMul (g h : WithConv (A →ₐ[k] k)) : pointAct C (g * h) ≅ pointAct C h ⋙ pointAct C g :=
  (curriedAction (BialgebraRep k A) C).mapIso (characterTensorIso g.ofConv h.ofConv).symm ≪≫
    NatIso.ofComponents (fun X => αₗ _ _ X) fun f => by
      change _ ⊴ₗ f ≫ (αₗ _ _ _).hom = (αₗ _ _ _).hom ≫ _ ⊴ₗ _ ⊴ₗ f
      simp

/-- The points of `G` act by autoequivalences. -/
theorem isEquivalence_pointAct (g : WithConv (A →ₐ[k] k)) : (pointAct C g).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (pointAct C g) (pointAct C g⁻¹)
    ((pointActOne C).symm ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ pointActMul C g⁻¹ g)
    ((pointActMul C g g⁻¹).symm ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫
      pointActOne C)).isEquivalence_functor

end General

section AffineScheme

variable {R : Type u} [Ring R] [Algebra k R] (d : R →ₐ[k] A ⊗[k] R) (hd : IsCoaction d)

/-- The quasi-coherent sheaves on an affine scheme `Spec R` with an action of `G`, given by the
coaction `d` on its functions, are a `G`-category. -/
def ofCoaction : GCategory k A where
  toPr := BialgebraRep.toPr R k
  action := leftAction d hd
  isLeftModuleCategory := by
    let _ := leftAction d hd
    obtain ⟨h₁, h₂⟩ := isCocontinuousBilinear_leftAction d hd
    exact ⟨fun M => ⟨(h₁ M).1, (h₁ M).2⟩, fun X => ⟨(h₂ X).1, (h₂ X).2⟩⟩

/-- A point `g` of `G` moves a sheaf on `Spec R` by the translation `r ↦ (g ⊗ 1) (d r)`. -/
def pointActOfCoaction (g : WithConv (A →ₐ[k] k)) (N : BialgebraRep k R) :
    (pointAct (ofCoaction d hd) g).obj N ≅
      (⟨N, N.ρ.comp (translate d g.ofConv)⟩ : BialgebraRep k R) :=
  actCharacterIso d g.ofConv N

end AffineScheme

section GradedRing

variable {R : Type u} [Ring R] [Algebra k R] (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜]

/-- All modules over a graded ring are a `𝔾ₘ`-category. -/
def gradedRing : GmCategory k := ofCoaction (grading 𝒜) (isCoaction_grading 𝒜)

/-- A point `t` of `𝔾ₘ` multiplies the action of elements of degree `i` by `tⁱ`. -/
theorem translate_grading (t : LaurentPolynomial k →ₐ[k] k) {i : ℤ} {r : R} (hr : r ∈ 𝒜 i) :
    translate (grading 𝒜) t r = t (LaurentPolynomial.T i) • r := by
  change TensorProduct.lid k R (Algebra.TensorProduct.map t (AlgHom.id k R) (grading 𝒜 r)) = _
  rw [grading_of_mem 𝒜 hr]
  rfl

end GradedRing

end ComplementaryLemmas.GCategorySanity

end
