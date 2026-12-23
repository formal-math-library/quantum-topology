import Canon.Lemmas.FusionMat.InvertibleLabels
import Canon.Published3.TambaraYamagami.SimpleObjects
import Canon.TambaraYamagami.Basic.Sanity

/-!
# Tests for the simple objects of the Tambara–Yamagami categories

* The objects `a` and `m` are simple and pairwise non-isomorphic, and every simple object is
  isomorphic to one of them.
* The objects `a` are invertible.  The object `m` is invertible only for the trivial group.
* The fusion rules are `a ⊗ b ≅ ab`, `a ⊗ m ≅ m ≅ m ⊗ a` and `m ⊗ m ≅ ⨁ a`, and the unit object is
  `1`.
* The associativity isomorphism of `a`, `m` and `b` is `χ(a, b)`, and the zigzag of `m` is `τ`.
-/

namespace Published3.TambaraYamagami

open CategoryTheory MonoidalCategory Limits
open _root_.TambaraYamagami (Datum TY)
open _root_.TambaraYamagami.TY (eq_of_iso_obj exists_iso_obj_of_simple tensor_some_some
  tensor_some_none tensor_none_some tensor_none_none_iso)

universe u v

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]
  (d : Datum k A)

theorem simple_invertibleObj (a : A) : Simple (invertibleObj d a) :=
  simple_simpleObj d (some a)

theorem simple_nonInvertibleObj : Simple (nonInvertibleObj d) :=
  simple_simpleObj d none

/-- Different elements of the group have non-isomorphic objects. -/
theorem nonempty_iso_invertibleObj_iff (a b : A) :
    Nonempty (invertibleObj d a ≅ invertibleObj d b) ↔ a = b :=
  ⟨fun h => Option.some_injective _ (eq_of_iso_obj d h), fun h => h ▸ ⟨Iso.refl _⟩⟩

/-- The object `m` is isomorphic to none of the objects `a`. -/
theorem isEmpty_iso (a : A) : IsEmpty (invertibleObj d a ≅ nonInvertibleObj d) :=
  ⟨fun e => Option.some_ne_none a (eq_of_iso_obj d ⟨e⟩)⟩

/-- Every simple object is isomorphic to one of the objects `a` or to `m`. -/
theorem exists_iso_of_simple (X : (TY d).1) [Simple X] :
    (∃ a, Nonempty (invertibleObj d a ≅ X)) ∨ Nonempty (nonInvertibleObj d ≅ X) := by
  obtain ⟨_ | a, h⟩ := exists_iso_obj_of_simple d X
  · exact Or.inr h
  · exact Or.inl ⟨a, h⟩

/-- In the standard realisation of the fusion rules on the labels `Option A`, the label `some a` has
the object `a` and the label `none` has the object `m`. -/
theorem realization_X (s : Option A) : (_root_.TambaraYamagami.realization d).X s =
    s.elim (nonInvertibleObj d) (invertibleObj d) := by
  cases s <;> rfl

theorem isInvertible_invertibleObj (a : A) : TensorCat.IsInvertible (invertibleObj d a) :=
  _root_.TambaraYamagami.isInvertible_X_some d a

/-- The object `m` is invertible only for the trivial group. -/
theorem isInvertible_nonInvertibleObj_iff :
    TensorCat.IsInvertible (nonInvertibleObj d) ↔ Fintype.card A = 1 := by
  refine ⟨fun h => ?_, _root_.TambaraYamagami.isInvertible_X_none d⟩
  by_contra hA
  exact _root_.TambaraYamagami.not_isInvertible_X_none d
    (lt_of_le_of_ne Fintype.card_pos (Ne.symm hA)) h

theorem invertibleObj_one : invertibleObj d 1 = 𝟙_ (TY d).1 :=
  rfl

theorem invertibleObj_tensor (a b : A) :
    Nonempty (invertibleObj d a ⊗ invertibleObj d b ≅ invertibleObj d (a * b)) :=
  tensor_some_some d a b

theorem invertibleObj_tensor_nonInvertibleObj (a : A) :
    Nonempty (invertibleObj d a ⊗ nonInvertibleObj d ≅ nonInvertibleObj d) ∧
      Nonempty (nonInvertibleObj d ⊗ invertibleObj d a ≅ nonInvertibleObj d) :=
  ⟨tensor_some_none d a, tensor_none_some d a⟩

theorem nonInvertibleObj_tensor :
    Nonempty (nonInvertibleObj d ⊗ nonInvertibleObj d ≅ ⨁ fun a : A => invertibleObj d a) :=
  tensor_none_none_iso d

/-- The associativity isomorphism of `a`, `m` and `b` is `χ(a, b)`, for all isomorphisms `a ⊗ m ≅ m`
and `m ⊗ b ≅ m`. -/
theorem associator_eq (a b : A) (l : invertibleObj d a ⊗ nonInvertibleObj d ≅ nonInvertibleObj d)
    (r : nonInvertibleObj d ⊗ invertibleObj d b ≅ nonInvertibleObj d) :
    r.inv ≫ l.inv ▷ invertibleObj d b ≫ (α_ _ _ _).hom ≫ invertibleObj d a ◁ r.hom ≫ l.hom =
      (d.χ a b : k) • 𝟙 (nonInvertibleObj d) :=
  _root_.TambaraYamagami.sandwichEnd_eq d a b l r

/-- The zigzag of `m` is `τ`, for every inclusion of the unit object in `m ⊗ m` and every projection
back that compose to the identity. -/
theorem zigzag_eq (i : 𝟙_ (TY d).1 ⟶ nonInvertibleObj d ⊗ nonInvertibleObj d)
    (p : nonInvertibleObj d ⊗ nonInvertibleObj d ⟶ 𝟙_ (TY d).1) (h : i ≫ p = 𝟙 _) :
    (λ_ _).inv ≫ i ▷ nonInvertibleObj d ≫ (α_ _ _ _).hom ≫ nonInvertibleObj d ◁ p ≫ (ρ_ _).hom =
      d.τ • 𝟙 (nonInvertibleObj d) :=
  _root_.TambaraYamagami.zigzagEnd_eq d h

end Published3.TambaraYamagami
