import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne

/-!
# The two end faces of a simplex

For `m ≥ 2` the union in the standard `m`-simplex of the faces opposite its first and its last
vertex is inner anodyne.  The face opposite the first vertex is the part above the vertex `1`,
and the face opposite the last vertex contains the part below it.

## Main results

* `TangleGeneral.Local.innerAnodyne_ends`
-/

open CategoryTheory Simplicial SSet.stdSimplex

namespace TangleGeneral.Local

/-- For `m ≥ 2` the faces opposite the first and the last vertex of the standard `m`-simplex
together form an inner anodyne subcomplex. -/
theorem innerAnodyne_ends {m : ℕ} (hm : 2 ≤ m) :
    SSet.innerAnodyneExtensions
      (face {0}ᶜ ⊔ face {Fin.last m}ᶜ : (Δ[m] : SSet.{0}).Subcomplex).ι := by
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  obtain ⟨h, hh⟩ := Canon.SimplicialSpace.innerAnodyne_facets.{0} (n := m + 2) (p := 1) _ _
    Finset.univ {Fin.last (m + 2)} le_rfl (Finset.mem_univ _)
    (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩))
    rfl
  have key : face (Finset.univ.filter (· ≤ (1 : Fin (m + 3)))) ⊔
      face (Finset.univ.filter ((1 : Fin (m + 3)) ≤ ·)) ⊔
        ({Fin.last (m + 2)} : Finset (Fin (m + 3))).sup (fun j ↦ face (Finset.univ.erase j)) =
      (face {0}ᶜ ⊔ face {Fin.last (m + 2)}ᶜ : (Δ[m + 2] : SSet.{0}).Subcomplex) := by
    have h₀ : Finset.univ.filter ((1 : Fin (m + 3)) ≤ ·) = {0}ᶜ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_one, Fin.val_zero]
      omega
    have h₁ : face (Finset.univ.filter (· ≤ (1 : Fin (m + 3)))) ≤
        (face {Fin.last (m + 2)}ᶜ : (Δ[m + 2] : SSet.{0}).Subcomplex) :=
      (face_le_face_iff _ _).2 fun x hx ↦ by
        have hx' : (x : ℕ) ≤ 1 := (Finset.mem_filter.1 hx).2
        simp only [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff, Fin.val_last]
        omega
    rw [Finset.sup_singleton, ← Finset.compl_singleton, h₀, sup_comm (face _) (face {0}ᶜ),
      sup_assoc, sup_eq_right.2 h₁]
  have : IsIso (face Finset.univ : (Δ[m + 2] : SSet.{0}).Subcomplex).ι := by
    rw [show (face Finset.univ : (Δ[m + 2] : SSet.{0}).Subcomplex) = ⊤ from face_univ _]
    infer_instance
  have hι := MorphismProperty.comp_mem _ _ _ hh (SSet.innerAnodyneExtensions.of_isIso
    (face Finset.univ : (Δ[m + 2] : SSet.{0}).Subcomplex).ι)
  rw [SSet.Subcomplex.homOfLE_ι] at hι
  exact key ▸ hι

end TangleGeneral.Local
