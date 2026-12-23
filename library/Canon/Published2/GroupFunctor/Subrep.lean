/-
The inclusion of a subrepresentation of a representation of a group functor.
-/
import Canon.Published2.GroupFunctor.Stable

/-!
# Subrepresentations

The inclusion of a stable submodule `N` in a representation `V` of a group functor is a morphism of
representations.

## Main definitions

* `Published2.GroupFunctor.Rep.subrepInclusion`: the inclusion of a subrepresentation.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V : Rep G}
  {N : Submodule k V}

theorem subrep_act (hN : V.IsStable N)
    (hi : ∀ R : CommAlgCat.{u} k, Function.Injective (N.subtype.baseChange R))
    (R : CommAlgCat.{u} k) (g : G.obj R) (x : R ⊗[k] N) :
    N.subtype.baseChange R ((subrep hN hi).act R g x) = V.act R g (N.subtype.baseChange R x) :=
  apply_stableEnd ..

/-- The **inclusion of a subrepresentation** in the representation.

See more: Jantzen, Representations of Algebraic Groups, I.2.9 -/
def subrepInclusion (hN : V.IsStable N)
    (hi : ∀ R : CommAlgCat.{u} k, Function.Injective (N.subtype.baseChange R)) : subrep hN hi ⟶ V :=
  ⟨N.subtype, fun R g => LinearMap.ext fun x => (subrep_act hN hi R g x).symm⟩

end Published2.GroupFunctor.Rep
