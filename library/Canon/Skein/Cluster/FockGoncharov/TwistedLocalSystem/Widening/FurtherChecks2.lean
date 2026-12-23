import Canon.Skein.Cluster.FockGoncharov.TwistedLocalSystem
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.IsConnected

universe v u

namespace TwistedLocalSystem.Agreement

open CategoryTheory

/-- A category structure on `C` is the category underlying a groupoid structure exactly when
every morphism is an isomorphism: Mathlib's `CategoryTheory.Groupoid` is Fock–Goncharov's
groupoid. Mathlib's groupoid carries a chosen inverse as data; since inverses are unique,
this is no more than the property, and the statement says so by asking only that some groupoid
structure restricts to the given category. Both universes (objects `u`, morphisms `v`) are free.
Catalogue: ht-def-groupoid. -/
theorem exists_groupoid_iff (C : Type u) [inst : Category.{v} C] :
    (∃ G : Groupoid.{v} C, G.toCategory = inst) ↔ ∀ {X Y : C} (f : X ⟶ Y), IsIso f := by
  constructor
  · rintro ⟨G, rfl⟩ X Y f
    exact @IsIso.of_groupoid C G X Y f
  · intro h
    exact ⟨Groupoid.ofIsIso h, rfl⟩

/-- For a groupoid, Mathlib's `CategoryTheory.IsConnected` (non-empty, and every functor to a
discrete category constant) is Fock–Goncharov's connectedness: the groupoid is non-empty and any
two objects are joined by a morphism. Mathlib, like the passage, counts the empty
groupoid as not connected.
Catalogue: ht-def-groupoid. -/
theorem isConnected_iff_of_groupoid (C : Type u) [Groupoid.{v} C] :
    IsConnected C ↔ Nonempty C ∧ ∀ c d : C, Nonempty (c ⟶ d) := by
  constructor
  · intro h
    exact ⟨inferInstance, nonempty_hom_of_preconnected_groupoid⟩
  · rintro ⟨hne, h⟩
    exact zigzag_isConnected fun c d => Zigzag.of_hom (h c d).some

/-- The vertex group `Groupoid.vertexGroup c` at an object `c` of a groupoid (the fundamental
group of the passage, product `a * b = a ≫ b`) is the opposite of the automorphism group of `c`,
by the map that sends each loop `a : c ⟶ c` to the automorphism whose morphism is `a` itself.
Choice: Mathlib's `Aut c` multiplies in the order of composition of functions
(`f * g = g ≪≫ f`), the vertex group in the order of composition of arrows (first `a`, then
`b`), hence the opposite.
Catalogue: ht-def-groupoid. -/
theorem exists_vertexGroup_mulEquiv_aut_hom {C : Type u} [Groupoid.{v} C] (c : C) :
    ∃ e : (c ⟶ c) ≃* (Aut c)ᵐᵒᵖ, ∀ a : c ⟶ c, (MulOpposite.unop (e a)).hom = a :=
  ⟨{ toFun := fun a => MulOpposite.op (asIso a)
     invFun := fun i => (MulOpposite.unop i).hom
     left_inv := fun _ => rfl
     right_inv := fun _ => MulOpposite.unop_injective (Aut.ext rfl)
     map_mul' := fun _ _ => MulOpposite.unop_injective (Aut.ext rfl) }, fun _ => rfl⟩

/-- The vertex group `Groupoid.vertexGroup c` at an object `c` of a groupoid (the fundamental
group of the passage) is the automorphism group of the object `c`, taken opposite: Mathlib's
`Aut c` multiplies in the order of composition of functions, the vertex group in the order of
composition of arrows. The map is the identity on morphisms
(`exists_vertexGroup_mulEquiv_aut_hom`).
Catalogue: ht-def-groupoid. -/
theorem vertexGroup_mulEquiv_aut {C : Type u} [Groupoid.{v} C] (c : C) :
    Nonempty ((c ⟶ c) ≃* (Aut c)ᵐᵒᵖ) := by
  obtain ⟨e, -⟩ := exists_vertexGroup_mulEquiv_aut_hom c
  exact ⟨e⟩

/-- In a connected groupoid the fundamental group does not depend on the object: for any two
objects `c d`, some morphism `f : c ⟶ d` exists and `Groupoid.vertexGroupIsomOfMap f`, conjugation
by `f`, is an isomorphism of the vertex groups that sends `a` to `f⁻¹ ≫ a ≫ f`. Width: Mathlib's
isomorphism depends on the chosen `f`; the passage's group is defined only up to such choices
(two choices differ by an inner automorphism).
Catalogue: ht-def-groupoid. -/
theorem exists_vertexGroupIsomOfMap_of_isConnected {C : Type u} [Groupoid.{v} C]
    [IsConnected C] (c d : C) :
    ∃ f : c ⟶ d, ∀ a : c ⟶ c,
      Groupoid.vertexGroupIsomOfMap f a = Groupoid.inv f ≫ a ≫ f := by
  obtain ⟨f⟩ := nonempty_hom_of_preconnected_groupoid c d
  exact ⟨f, fun a => by simp [Groupoid.vertexGroupIsomOfMap]⟩

end TwistedLocalSystem.Agreement
