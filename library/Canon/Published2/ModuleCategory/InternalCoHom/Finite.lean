import Canon.Lemmas.TensorCat.Dual.ActionExact
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Published2.ModuleCategory.InternalCoHom.Functor

/-!
# Internal co-Homs in finite bimodule categories

* `Published2.InternalCoHom.ofFinite M X Y`: an internal co-Hom of two objects of a finite bimodule
  category.
-/

namespace Published2.InternalCoHom

open CategoryTheory MonoidalCategory MonoidalRightAction TensorCat

universe v u

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k}

private theorem isRightAdjoint (M : FinBimodCat k A B) (X : M.carrier) :
    (actionLeft B.carrier X).IsRightAdjoint := by
  obtain ⟨h₁, h₂, -⟩ := M.rightAction_bilinear.2 X
  have := B.preservesFiniteLimits_rightAction_flip_obj M.isFiniteAbelian.abelian
    M.rightAction_bilinear X
  obtain ⟨_, -⟩ := M.isFiniteAbelian.abelian
  exact IsFiniteAbelian.isRightAdjoint_of_preservesFiniteLimits (k := k)
    ((curriedAction B.carrier M.carrier).flip.obj X) M.isFiniteAbelian.finite_hom

/-- An internal co-Hom `⟨X, Y⟩` in `B` of two objects `X`, `Y` of a finite bimodule category `M`
between the finite tensor categories `A` and `B`. The functor `Z ↦ X ⊙ᵣ Z` from `B` to `M` is exact,
so that it has a left adjoint, and `⟨X, Y⟩` is the value at `Y` of a chosen left adjoint.

See more: standard notion (the dual of the existence of internal Homs in finite module categories: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, Section 7.9)
Convention: another choice of the left adjoint gives a canonically isomorphic internal co-Hom. The field `k` lies in the universe of the morphisms. -/
noncomputable def ofFinite (M : FinBimodCat k A B) (X Y : M.carrier) :
    InternalCoHom B.carrier X Y :=
  haveI := isRightAdjoint M X
  ofAdjunction (Adjunction.ofIsRightAdjoint (actionLeft B.carrier X)) Y

end Published2.InternalCoHom
