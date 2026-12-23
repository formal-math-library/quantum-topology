import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringExtend

/-!
# Strings of length one

A string of length one is determined up to isomorphism by its edge, and its morphisms are the
icons at the edge that are invertible on degenerate boxes.

## Main results

* `BraidedDualizability.BrTensModel.GridString.exists_hom_edge`: icons at the edge are morphisms.
* `BraidedDualizability.BrTensModel.GridString.nonempty_iso_of_edge`: strings of length one with
  isomorphic edges are isomorphic.
-/

noncomputable section

open CategoryTheory
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q] {R : Type}
  [Preorder R]

namespace GridString

/-- The component of an isomorphism of strings at an edge. -/
def appIso {V : R → GridData k m P Q} {x y : GridString V} (e : x ≅ y) {β γ : R} (h : β ≤ γ) :
    x.map h ≅ y.map h where
  hom := e.hom.app h
  inv := e.inv.app h
  hom_inv_id := congrArg (fun η : Icon x x ↦ η.app h) e.hom_inv_id
  inv_hom_id := congrArg (fun η : Icon y y ↦ η.app h) e.inv_hom_id

variable {W : Fin 2 → GridData k m P Q} {x y : GridString W}

/-- Morphisms of strings of length `1` are known at the edge. -/
theorem hom_ext_edge {η θ : x ⟶ y}
    (e : η.app (Fin.zero_le (1 : Fin 2)) = θ.app (Fin.zero_le (1 : Fin 2))) : η = θ := by
  refine hom_ext_combine (n := 0) (fun {i j} h ↦ ?_) e
  obtain rfl := Subsingleton.elim (α := Fin 1) i j
  exact (app_refl η _).trans (app_refl θ _).symm

/-- Every icon at the edge is that of a morphism of strings of length `1`. -/
theorem exists_hom_edge (v : x.map (Fin.zero_le (1 : Fin 2)) ⟶ y.map (Fin.zero_le (1 : Fin 2)))
    (hv : GridHom.IsIsoDiag v) :
    ∃ η : x ⟶ y, η.app (Fin.zero_le (1 : Fin 2)) = v := by
  have a : ∀ {i j : Fin 1} (h : i ≤ j),
      ∃ a : x.map (Fin.castSucc_le_castSucc_iff.2 h) ⟶ y.map (Fin.castSucc_le_castSucc_iff.2 h),
        i = j → HEq a ((x.idIso i.castSucc).inv ≫ (y.idIso i.castSucc).hom) := by
    intro i j h
    obtain rfl := Subsingleton.elim i j
    exact ⟨(x.idIso i.castSucc).inv ≫ (y.idIso i.castSucc).hom, fun _ ↦ HEq.rfl⟩
  choose a ha using @a
  have ha₁ (i : Fin 1) : a (le_refl i) = (x.idIso i.castSucc).inv ≫ (y.idIso i.castSucc).hom :=
    eq_of_heq (ha _ rfl)
  exact ⟨combine (n := 0) (fun h ↦ a h) v (fun {i j} h ↦ by
        obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
        rw [ha₁]
        exact GridHom.isIsoDiag_of_isIso _) hv (fun i ↦ by rw [ha₁, Iso.hom_inv_id_assoc])
      fun {i j l} h h' ↦ by
        obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
        obtain rfl : i = l := Subsingleton.elim (α := Fin 1) i l
        rw [ha₁]
        exact comm_refl_right _ _,
    combine_app_back (fun h ↦ a h) v⟩

/-- Two strings of length `1` with isomorphic edges are isomorphic. -/
theorem nonempty_iso_of_edge
    (e : x.map (Fin.zero_le (1 : Fin 2)) ≅ y.map (Fin.zero_le (1 : Fin 2))) : Nonempty (x ≅ y) := by
  obtain ⟨η, hη⟩ := exists_hom_edge e.hom (GridHom.isIsoDiag_of_isIso _)
  obtain ⟨θ, hθ⟩ := exists_hom_edge e.inv (GridHom.isIsoDiag_of_isIso _)
  refine ⟨⟨η, θ, hom_ext_edge ?_, hom_ext_edge ?_⟩⟩
  · change η.app _ ≫ θ.app _ = 𝟙 _
    rw [hη, hθ, e.hom_inv_id]
  · change θ.app _ ≫ η.app _ = 𝟙 _
    rw [hη, hθ, e.inv_hom_id]

end GridString

end BraidedDualizability.BrTensModel
