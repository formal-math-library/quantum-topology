/-
Tests for the Segal isomorphism of a simplicial commutative monoid.
-/
import Canon.HigherCat.SpecialGamma
import Canon.Published2.SimplicialMonoid.Segal

/-!
# Tests for the Segal isomorphism of a simplicial commutative monoid

* Its values on tuples, and its naturality.
* The Γ-space of a simplicial commutative monoid is special, in the sense of
  `HigherCat.IsSpecialGamma`.
-/

namespace Published2.SimplicialMonoid.SegalSanity

universe u

open CategoryTheory HigherCat Limits MonoidalCategory CartesianMonoidalCategory
open Published2.GammaMonoid

variable {A B : SimplicialObject AddCommMonCat.{u}}

/-- Value. The factor `β` of the product reads the entry `β` of a tuple. -/
theorem segalIso_hom_apply {m : ℕ} (β : Fin m) (k : SimplexCategoryᵒᵖ) (a : Fin m → A.obj k) :
    ((segalIso A m).hom ≫ Pi.π _ β).app k a = fun _ => a β := by
  rw [segalIso, Pi.lift_π]
  exact funext (map_segalMorphism_apply _ β a)

/-- Property. It is natural in the simplicial commutative monoid. -/
theorem segalIso_hom_naturality (φ : A ⟶ B) (m : ℕ) :
    (gammaSpace.map φ).app m ≫ (segalIso B m).hom =
      (segalIso A m).hom ≫ Limits.Pi.map fun _ => (gammaSpace.map φ).app (1 : ℕ) := by
  refine Pi.hom_ext _ _ fun β => ?_
  simp only [segalIso, Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc]
  exact ((gammaSpace.map φ).naturality _).symm

/-- The map that keeps the first `k` elements restricts a tuple to its first `k` entries. -/
theorem map_collapseLeft_apply (M : AddCommMonCat.{u}) (k l : ℕ) (a : Fin (k + l) → M) (i : Fin k) :
    (gammaSet.obj M).map (SegalGamma.collapseLeft k l) a i = a (i.castAdd l) := by
  have h (j : Fin (k + l)) :
      (SegalGamma.collapseLeft k l).hom.toFun j.succ = i.succ ↔ j = i.castAdd l := by
    change (if h : j.val + 1 ≤ k then (⟨j.val + 1, Nat.lt_succ_of_le h⟩ : Fin (k + 1)) else 0) =
      i.succ ↔ _
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castAdd, Fin.val_zero] <;> omega
  change (∑ j with (SegalGamma.collapseLeft k l).hom.toFun j.succ = i.succ, a j) = _
  simp [h, Finset.filter_eq']

/-- The map that keeps the last `l` elements restricts a tuple to its last `l` entries. -/
theorem map_collapseRight_apply (M : AddCommMonCat.{u}) (k l : ℕ) (a : Fin (k + l) → M)
    (i : Fin l) :
    (gammaSet.obj M).map (SegalGamma.collapseRight k l) a i = a (i.natAdd k) := by
  have h (j : Fin (k + l)) :
      (SegalGamma.collapseRight k l).hom.toFun j.succ = i.succ ↔ j = i.natAdd k := by
    change (if k < j.val + 1 then (⟨j.val + 1 - k, by omega⟩ : Fin (l + 1)) else 0) = i.succ ↔ _
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_natAdd, Fin.val_zero] <;> omega
  change (∑ j with (SegalGamma.collapseRight k l).hom.toFun j.succ = i.succ, a j) = _
  simp [h, Finset.filter_eq']

/-- Link. The Γ-space of a simplicial commutative monoid is special. -/
theorem isSpecialGamma_gammaSpace (A : SimplicialObject AddCommMonCat.{u}) :
    IsSpecialGamma (gammaSpace.obj A) := by
  refine ⟨fun k l => ?_, ?_⟩
  · suffices IsIso (lift ((gammaSpace.obj A).map (SegalGamma.collapseLeft k l))
        ((gammaSpace.obj A).map (SegalGamma.collapseRight k l))) from isWeakEquivalence_of_isIso _
    refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
      (Function.bijective_iff_has_inverse.2 ⟨fun p => Fin.append p.1 p.2, fun a => ?_, fun p => ?_⟩)
    · refine (congrArg₂ Fin.append (funext (map_collapseLeft_apply _ k l a))
        (funext (map_collapseRight_apply _ k l a))).trans (Fin.append_castAdd_natAdd (f := a))
    · exact Prod.ext
        (funext fun i => (map_collapseLeft_apply _ k l _ i).trans (Fin.append_left _ _ i))
        (funext fun i => (map_collapseRight_apply _ k l _ i).trans (Fin.append_right _ _ i))
  · suffices IsIso (toUnit ((gammaSpace.obj A).obj (0 : ℕ))) from isWeakEquivalence_of_isIso _
    exact (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
      ⟨fun a b _ => funext fun i => i.elim0, fun _ => ⟨fun i => i.elim0, rfl⟩⟩

end Published2.SimplicialMonoid.SegalSanity
