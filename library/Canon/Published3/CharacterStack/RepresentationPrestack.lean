/-
The representations of a group in a group functor, with the arrows given by conjugation.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory

/-!
# The quotient of the representations of a group by conjugation

Let `k` be a commutative ring, let `G` be a group functor on the commutative `k`-algebras, for
instance the functor of points of an affine group scheme, and let `Γ` be a group.  The
representation functor of `Γ` in `G` sends an algebra `R` to the set of homomorphisms
`Γ → G(R)`, and the group `G(R)` acts on it by conjugation.  The quotient, taken algebra by
algebra, is a category over the category of commutative `k`-algebras.  Its objects are the
points of the representation functor, and its arrows are given by an algebra map and a
conjugation over its target.

For the fundamental group `Γ` of a path-connected space and an affine group scheme `G`, this
category is the full subcategory of the character stack on the points whose torsor is trivial.

## Main definitions

* `Published3.RepresentationPoint G Γ`: the points of the representation functor.
* `Published3.RepresentationPoint.Hom`: the arrows between them.
* `Published3.representationPrestack G Γ`: the category of the points with its projection to
  the commutative `k`-algebras.
-/

open CategoryTheory

universe u v w

namespace Published3

variable {k : Type u} [CommRing k]

/-- A **point of the representation functor** `R ↦ Hom(Γ, G(R))` of a group `Γ` in a group
functor `G` on the commutative `k`-algebras: an algebra `ring` and a representation of `Γ`
over it, that is, a group homomorphism `rep` from `Γ` to `G(ring)`.

Original citation: Lubotzky, Magid, Varieties of representations of finitely generated groups.
See more: standard notion (Sikora, Character varieties, arXiv:0902.2589, §5) -/
structure RepresentationPoint (G : CommAlgCat.{u} k ⥤ GrpCat.{v}) (Γ : Type w) [Group Γ] where
  /-- The algebra in which the point takes its values. -/
  ring : CommAlgCat.{u} k
  /-- The representation. -/
  rep : Γ →* G.obj ring

namespace RepresentationPoint

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{v}} {Γ : Type w} [Group Γ]

/-- An **arrow of the quotient** of the representation functor by conjugation, from a point `p`
with values in `R` to a point `q` with values in `S`: an algebra map `map : R → S` and an element
`elt` of `G(S)` that conjugates the representation `Γ → G(R) → G(S)`, the extension of `p` along
`map`, into the representation of `q`.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: standard notion (Stacks Project, Tag 044O)
Convention: an arrow goes the way of its algebra map, against the map of affine schemes. -/
@[ext]
structure Hom (p q : RepresentationPoint G Γ) where
  /-- The map between the algebras. -/
  map : p.ring ⟶ q.ring
  /-- The conjugating element. -/
  elt : G.obj q.ring
  /-- The element conjugates the extended representation into that of the target. -/
  conj : ∀ γ : Γ, elt * G.map map (p.rep γ) * elt⁻¹ = q.rep γ

/-- The points of the representation functor and the arrows of its quotient by conjugation
form a category: the composite of the arrows `(f, a)` and `(g, b)` is `(f ≫ g, b * g a)`. -/
instance instCategory : Category (RepresentationPoint G Γ) where
  Hom := Hom
  id p := ⟨𝟙 p.ring, 1, fun γ => by simp⟩
  comp φ ψ := ⟨φ.map ≫ ψ.map, ψ.elt * G.map ψ.map φ.elt, fun γ => by
    rw [← ψ.conj, ← φ.conj]
    simp [mul_assoc]⟩
  id_comp φ := Hom.ext (Category.id_comp _) (by simp)
  comp_id φ := Hom.ext (Category.comp_id _) (by simp)
  assoc φ ψ χ := Hom.ext (Category.assoc _ _ _) (by simp [mul_assoc])

end RepresentationPoint

/-- The **quotient prestack** `[Hom(Γ, G) / G]` of the representation functor of a group `Γ` in
a group functor `G` by conjugation, as a category over the commutative `k`-algebras: its objects
are the points of the representation functor, its arrows are the algebra maps with a conjugation
over the target, and the projection sends a point to the algebra in which it takes its values.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: standard notion (Stacks Project, Tag 044O)
Convention: the quotient is taken algebra by algebra and not made a stack. -/
def representationPrestack (G : CommAlgCat.{u} k ⥤ GrpCat.{v}) (Γ : Type w) [Group Γ] :
    BasedCategory.{max u v, max (u + 1) v w} (CommAlgCat.{u} k) where
  obj := RepresentationPoint G Γ
  p :=
    { obj := fun p => p.ring
      map := fun {p q} (φ : RepresentationPoint.Hom p q) => φ.map
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

end Published3
