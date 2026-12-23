/-
Tests for adding a handle to the relator of a surface group.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Published2.SurfaceGroup.AddHandle

/-!
# Tests for adding a handle

The standard relator of genus `g + 1` comes from the one of genus `g` by adding a handle.  A value
of the new word is a commutator times a value of the old one, so that in commutative groups nothing
changes and the old word comes back when the new generators are made trivial.
-/

namespace Published2.SurfaceGroup.AddHandleSanity

open commutatorElement

/-- The relator of the closed surface of genus `g + 1` is that of genus `g` with a handle added, the
new handle being the first one. -/
theorem map_addHandle_relator (g : ℕ) :
    FreeGroup.map (Sum.elim ![Sum.inl 0, Sum.inr 0] (Sum.map Fin.succ Fin.succ))
      (addHandle (_root_.SurfaceGroup.relator g)) = _root_.SurfaceGroup.relator (g + 1) := by
  rw [addHandle, map_mul, map_commutatorElement, FreeGroup.map.of, FreeGroup.map.of,
    FreeGroup.map.comp, _root_.SurfaceGroup.relator, _root_.SurfaceGroup.relator, map_list_prod,
    List.map_ofFn, List.ofFn_succ, List.prod_cons]
  congr 3

/-- The value of the word in a group is the commutator of the values of the new generators times the
value of the old word. -/
theorem lift_addHandle {α G : Type*} [Group G] (a b : G) (f : α → G) (s : FreeGroup α) :
    FreeGroup.lift (Sum.elim ![a, b] f) (addHandle s) = ⁅a, b⁆ * FreeGroup.lift f s := by
  have h : (FreeGroup.lift (Sum.elim ![a, b] f)).comp (FreeGroup.map Sum.inr) = FreeGroup.lift f :=
    FreeGroup.ext_hom _ _ fun x => by simp
  rw [addHandle, map_mul, map_commutatorElement, ← h]
  simp

/-- In a commutative group a word and the word with a handle added have the same values. -/
theorem lift_addHandle_of_comm {α G : Type*} [CommGroup G] (a b : G) (f : α → G) (s : FreeGroup α) :
    FreeGroup.lift (Sum.elim ![a, b] f) (addHandle s) = FreeGroup.lift f s := by
  rw [lift_addHandle, commutatorElement_eq_one_iff_mul_comm.2 (mul_comm a b), one_mul]

end Published2.SurfaceGroup.AddHandleSanity
