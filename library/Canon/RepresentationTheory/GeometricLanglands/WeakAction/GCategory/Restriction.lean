import Canon.Lemmas.ComplementaryLemmas.ConvolutionModule
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.GCategory
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.StrongAction
import Mathlib.RingTheory.Bialgebra.Hom

universe u

noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace AlgebraicGeometry.AffineGroupScheme.GCategory

open MonoidalLeftAction TensorCat ComplementaryLemmas

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

variable (k A) in
/-- The sheaves on `G` as a `G`-category. They act on themselves by convolution, and a point
of `G` acts by left translation.
See more: ben-zvi-sakellaridis-venkatesh-relative, §6.3.5, unnumbered.
Catalogue: rt-def-categorical-representation-algebraic-group. -/
def regular : GCategory k A where
  toPr := BialgebraRep.toPr A k
  isLeftModuleCategory := ⟨Pr.IsTensorCategory.isBilinearCocontinuous_tensor⟩

/-- The sheaves on an affine scheme `Spec R` with an action of `G`, as a `G`-category. The
action of `G` is given by the coaction `d` on functions, and a point of `G` moves a sheaf by the
translation of `Spec R`. The ring `R` need not be commutative.
See more: ben-zvi-sakellaridis-venkatesh-relative, §6.3.5, unnumbered.
Catalogue: rt-def-categorical-representation-algebraic-group. -/
def ofCoaction {R : Type u} [Ring R] [Algebra k R] (d : R →ₐ[k] A ⊗[k] R)
    (hd : ConvolutionModule.IsCoaction d) : GCategory k A where
  toPr := BialgebraRep.toPr R k
  action := ConvolutionModule.leftAction d hd
  isLeftModuleCategory := by
    let _ := ConvolutionModule.leftAction d hd
    obtain ⟨h₁, h₂⟩ := ConvolutionModule.isCocontinuousBilinear_leftAction d hd
    exact ⟨fun M => ⟨(h₁ M).1, (h₁ M).2⟩, fun X => ⟨(h₂ X).1, (h₂ X).2⟩⟩

variable {B : Type u} [CommRing B] [HopfAlgebra k B] (φ : A →ₐc[k] B)

/-- A `G`-category as an `H`-category, for a homomorphism `H → G` given by the map `φ` of
functions. A sheaf on `H` acts through its direct image on `G`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §6.3.5, unnumbered.
Catalogue: rt-def-categorical-representation-algebraic-group. -/
def restrict (C : GCategory k A) : GCategory k B where
  toPr :=
    haveI : IsLocallyPresentable.{u} (RestrictAlong (BialgebraRep.restrict (φ : A →ₐ[k] B)) C) :=
      C.toPr.isLocallyPresentable
    ⟨RestrictAlong (BialgebraRep.restrict (φ : A →ₐ[k] B)) C⟩
  action := inferInstanceAs (MonoidalLeftAction (BialgebraRep k B)
    (RestrictAlong (BialgebraRep.restrict (φ : A →ₐ[k] B)) C))
  isLeftModuleCategory := by
    obtain ⟨h₁, h₂⟩ := C.isLeftModuleCategory.isBilinearCocontinuous_leftAction
    have := BialgebraRep.restrict_preservesColimits (φ : A →ₐ[k] B)
    refine ⟨fun M => h₁ _, fun X => ?_⟩
    obtain ⟨_, _, _⟩ := h₂ X
    let F := BialgebraRep.restrict (φ : A →ₐ[k] B) ⋙ (curriedAction (BialgebraRep k A) C).flip.obj X
    exact ⟨inferInstanceAs F.Additive, inferInstanceAs (F.Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{u, u} F)⟩

/-- Let `H → G` be a homomorphism and `F` a functor of `H`-categories from a `G`-category
`C` to `D`. An object `X` of `C` gives the functor `M ↦ F (M ⊙ X)` of `H`-categories, from the
sheaves on `G` to `D`. If `H → G` is a quotient with kernel `N`, such functors are the weak
`N`-invariants of `D`.
See more: raskin-w-algebras-whittaker, Definition A.30.1.
Catalogue: rt-def-renormalized-weak-action-affine-group-scheme. -/
def toInvariants {C : GCategory k A} {D : GCategory k B} (F : C.restrict φ ⟶ D) :
    C ⥤ ((regular k A).restrict φ ⟶ D) :=
  ObjectProperty.lift _ (StrongSystem.toInvariants (BialgebraRep.restrict (φ : A →ₐ[k] B)) F.obj)
    fun X => by
      obtain ⟨_, _, _⟩ := C.isLeftModuleCategory.isBilinearCocontinuous_leftAction.2 X
      let F' : C ⥤ D := F.obj.toFunctor
      obtain ⟨_, _, _⟩ : PrTensor.IsCocontinuousLinear k F' := F.property
      have h : PrTensor.IsCocontinuousLinear k
          ((curriedAction (BialgebraRep k A) C).flip.obj X ⋙ F') :=
        ⟨inferInstance, inferInstance, inferInstance⟩
      exact h

end AlgebraicGeometry.AffineGroupScheme.GCategory
