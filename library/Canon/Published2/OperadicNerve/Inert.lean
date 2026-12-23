import Canon.FactorizationHomology.SurfaceOperad
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor

/-!
# Inert morphisms

In the category of operators of a coloured operad, whose objects are the finite families of colours,
an inert morphism keeps some members of a family and discards the others. It lies over an inert map
of pointed finite sets.

## Main definitions

* `Published2.OperadicNerve.IsInert f`: the map `f` of pointed finite sets is inert.
* `Published2.OperadicNerve.inert X β`: the inert morphism that keeps the members `X (β j)` of `X`.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

namespace Published2.OperadicNerve

/-- The map `f` of pointed finite sets, from `{*, 1, …, m}` to `{*, 1, …, n}`, is **inert**: every
element of its target other than the base point is the image of exactly one element.

See more: lurie-ha p.174 -/
def IsInert {m n : FinPtd.{u}} (f : m ⟶ n) : Prop :=
  FinPtd.IsInert f

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

private theorem isHom_inert (X : Fam U hC) {n : ℕ} (β : Fin n ↪ Fin X.1)
    (F : ∀ i, Fam.Component X (⟨n, fun j => X.2 (β j)⟩ : Fam U hC) i)
    (hF : ∀ i j f, F i = Sum.inr ⟨j, f⟩ → ∃ h : β j = i, f = eqToHom (congrArg X.2 h.symm)) :
    Fam.IsHom F := by
  refine ⟨fun i j f h => ?_, fun i i' j f f' hi h h' => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hF i j f h
    intro x y hxy
    simpa using hxy
  · exact absurd ((hF i j f h).1.symm.trans (hF i' j f' h').1) hi

/-- The **inert morphism** that picks the members with the numbers `β 0`, …, `β (n - 1)` from a
finite family `X` of objects: it sends the member `X (β j)` of `X` to the member `j` of its target,
which is the same object, by the identity, and discards the other members of `X`.

See more: lurie-ha p.177
Convention: the inert map of pointed sets beneath is given by the injective map `β` in the other direction; `X` is a family of objects of a topological category whose morphisms are maps of underlying sets, and the operations are the families of injective morphisms with disjoint images. -/
def inert (X : Fam U hC) {n : ℕ} (β : Fin n ↪ Fin X.1) :
    X ⟶ (⟨n, fun j => X.2 (β j)⟩ : Fam U hC) :=
  ⟨fun i => if h : i ∈ Set.range β then
      Sum.inr ⟨β.invOfMemRange ⟨i, h⟩,
        eqToHom (congrArg X.2 (β.left_inv_of_invOfMemRange ⟨i, h⟩).symm)⟩
    else Sum.inl PUnit.unit,
    isHom_inert X β _ fun i j f h => by
      split_ifs at h with hi
      obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj h)
      exact ⟨β.left_inv_of_invOfMemRange ⟨i, hi⟩, (eq_of_heq h).symm⟩⟩

end Published2.OperadicNerve
