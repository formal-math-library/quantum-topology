/-
The quotient stack of the homomorphisms from a group to an affine group scheme.
-/
import Canon.CharacterStack.Basic

/-!
# The quotient stack of a representation variety

Let `G = Spec H` be an affine group scheme over a field `k` and let `Γ` be a group.  The group
scheme acts by conjugation on the space `Hom(Γ, G)` of homomorphisms, and the quotient stack
`[Hom(Γ, G) / G]` is the moduli stack of the representations of `Γ` in `G`.  For the fundamental
group of a path-connected space it is the character stack of the space.

## Main definitions

* `Published5.HomQuotientStack k H Γ`: the quotient stack, as a category over the category of
  commutative `k`-algebras.
-/

open CategoryTheory CharacterStack

universe u w

noncomputable section

namespace Published5

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (Γ : Type w) [Group Γ]

/-- The objects of the quotient stack `[Hom(Γ, G) / G]`: a commutative `k`-algebra and a point of
the quotient stack with values in it. -/
def HomQuotientStack.Obj : Type (max (u + 1) w) :=
  (R : CommAlgCat.{u} k) × HomQuotientPoint k H Γ R

variable {k H Γ} in
/-- The morphisms of the quotient stack: a map of the base algebras and over it a map of points. -/
def HomQuotientStack.Hom (x y : HomQuotientStack.Obj k H Γ) : Type u :=
  { p : (x.1 ⟶ y.1) × (x.2.torsor.carrier →ₐ[k] y.2.torsor.carrier) //
    HomQuotientPoint.IsHom p.1.hom x.2 y.2 p.2 }

instance HomQuotientStack.instCategory : Category (HomQuotientStack.Obj k H Γ) where
  Hom := HomQuotientStack.Hom
  id x := ⟨(𝟙 x.1, AlgHom.id k _), HomQuotientPoint.IsHom.id _⟩
  comp φ ψ := ⟨(φ.1.1 ≫ ψ.1.1, ψ.1.2.comp φ.1.2), φ.2.comp ψ.2⟩

/-- The **quotient stack of the representation variety** `[Hom(Γ, G) / G]`, for a group `Γ` and the
affine group scheme `G = Spec H` over the field `k`: the stack quotient of the space of
homomorphisms `Γ → G` by the conjugation action of `G`.  It is given by its category of points over
the category of commutative `k`-algebras.  A point with values in `R` is a `G`-torsor over `Spec R`
with a `G`-equivariant map from the torsor to the space of homomorphisms, and a morphism over an
algebra map `R → S` is a map of the torsors over it that is compatible with the maps to the space of
homomorphisms.

See more: bzbj-integrating-quantum-groups p.10; bzbj-integrating-quantum-groups p.49
Convention: Γ is any group, where the source has the fundamental group of a connected surface; a stack over k is its category of points in commutative k-algebras with the functor to these algebras; torsors are faithfully flat, G acting on the right. -/
def HomQuotientStack : BasedCategory.{u, max (u + 1) w} (CommAlgCat.{u} k) where
  obj := HomQuotientStack.Obj k H Γ
  p :=
    { obj := fun x => x.1
      map := fun {x y} (φ : HomQuotientStack.Hom x y) => φ.1.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

variable {k H Γ} in
/-- A point of the quotient stack with values in `R`, as an object of its category of points. -/
def HomQuotientStack.of {R : Type u} [CommRing R] [Algebra k R] (x : HomQuotientPoint k H Γ R) :
    (HomQuotientStack k H Γ).obj :=
  ⟨CommAlgCat.of k R, x⟩

end Published5
