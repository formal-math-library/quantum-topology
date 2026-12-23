/-
Tests for `Canon.Published2.HomotopyFibreProduct.Associativity`.
-/
import Canon.Published2.HomotopyFibreProduct.Associativity
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc

/-!
# Tests for the associativity of homotopy fibre products

* The isomorphism keeps the three points and the two paths, and it is the only map that does.
* For constant paths it is the associativity isomorphism of strict fibre products.
-/

namespace Published2.AssociativitySanity

universe u

open CategoryTheory HigherCat HomotopyFibreProduct Limits

variable {A B C D E : SSet.{u}} (f : A ⟶ B) (g : C ⟶ B) (h : C ⟶ D) (k : E ⟶ D)

/-- The associativity isomorphism keeps the points of `A`, of `C` and of `E`. -/
theorem assoc_hom_points :
    (assoc f g h k).hom ≫ hoPullback.fst f _ = hoPullback.fst _ k ≫ hoPullback.fst f g ∧
      (assoc f g h k).hom ≫ hoPullback.snd f _ ≫ hoPullback.fst h k =
        hoPullback.fst _ k ≫ hoPullback.snd f g ∧
      (assoc f g h k).hom ≫ hoPullback.snd f _ ≫ hoPullback.snd h k = hoPullback.snd _ k := by
  simp [assoc]

/-- The associativity isomorphism keeps the path in `B` and the path in `D`. -/
theorem assoc_hom_paths :
    (assoc f g h k).hom ≫ hoPullback.path f _ = hoPullback.fst _ k ≫ hoPullback.path f g ∧
      (assoc f g h k).hom ≫ hoPullback.snd f _ ≫ hoPullback.path h k = hoPullback.path _ k := by
  simp [assoc]

/-- The associativity isomorphism is the only map that keeps the three points and the two paths. -/
theorem eq_assoc_hom
    (φ : hoPullback (hoPullback.snd f g ≫ h) k ⟶ hoPullback f (hoPullback.fst h k ≫ g))
    (hA : φ ≫ hoPullback.fst f _ = hoPullback.fst _ k ≫ hoPullback.fst f g)
    (hC : φ ≫ hoPullback.snd f _ ≫ hoPullback.fst h k = hoPullback.fst _ k ≫ hoPullback.snd f g)
    (hE : φ ≫ hoPullback.snd f _ ≫ hoPullback.snd h k = hoPullback.snd _ k)
    (hB : φ ≫ hoPullback.path f _ = hoPullback.fst _ k ≫ hoPullback.path f g)
    (hD : φ ≫ hoPullback.snd f _ ≫ hoPullback.path h k = hoPullback.path _ k) :
    φ = (assoc f g h k).hom := by
  obtain ⟨hA', hC', hE'⟩ := assoc_hom_points f g h k
  obtain ⟨hB', hD'⟩ := assoc_hom_paths f g h k
  refine hoPullback.hom_ext (hA.trans hA'.symm) (hoPullback.hom_ext ?_ ?_ ?_) (hB.trans hB'.symm)
  · simpa using hC.trans hC'.symm
  · simpa using hE.trans hE'.symm
  · simpa using hD.trans hD'.symm

/-- The strict fibre products lie in the homotopy fibre products, as the points with constant paths.
On them the isomorphism is the associativity isomorphism of fibre products. -/
theorem lift_assoc_hom :
    hoPullback.lift (f := hoPullback.snd f g ≫ h) (g := k)
        (a := pullback.fst (pullback.snd f g ≫ h) k ≫ hoPullback.lift pullback.condition)
        (b := pullback.snd (pullback.snd f g ≫ h) k) (by simpa using pullback.condition) ≫
          (assoc f g h k).hom =
      (pullbackAssoc f g h k).hom ≫ hoPullback.lift (f := f) (g := hoPullback.fst h k ≫ g)
        (a := pullback.fst f (pullback.fst h k ≫ g))
        (b := pullback.snd f (pullback.fst h k ≫ g) ≫ hoPullback.lift pullback.condition)
        (by simpa using pullback.condition) := by
  refine hoPullback.hom_ext ?_ (hoPullback.hom_ext ?_ ?_ ?_) ?_ <;> simp [assoc]

end Published2.AssociativitySanity
