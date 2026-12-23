import Canon.Skein.CharacterVariety.Representation

set_option autoImplicit false

open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein.RepresentationWidening.FurtherChecksB

theorem image_filter_printed {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    (Finset.univ.filter fun i : Fin n => i.val + 1 ∈ S).image (fun i : Fin n => i.val + 1) =
      S := by
  ext k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (hS hk)
    refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
    · show k - 1 + 1 ∈ S
      rwa [Nat.sub_add_cancel h1]
    · show k - 1 + 1 = k
      omega

theorem filter_printed_image {n : ℕ} (I : Finset (Fin n)) :
    Finset.univ.filter (fun i : Fin n => i.val + 1 ∈ I.image fun i : Fin n => i.val + 1) =
      I := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, e⟩
    have hji : j = i := Fin.ext (by omega)
    subst hji
    exact hj
  · intro hi
    exact ⟨i, hi, rfl⟩

end Skein.RepresentationWidening.FurtherChecksB
