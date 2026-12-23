/-
Every closed connected oriented 3-manifold is the result of the surgery of a monodromy.
-/
import Canon.Lemmas.Braid.Mirror
import Canon.Lemmas.Braid.StrandReverse
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PureSurgery
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Readings

/-!
# Surgery presentations by monodromies

Every closed connected oriented 3-manifold is the result of surgery on a framed pure braid.  Every
framed pure braid has an expression whose word, read backwards, is a word of the braid.

## Main results

* `PlanarBook.exists_isSurgery`.
-/

open Braid
open Canon.BraidGroup (ofWord toPerm)

namespace FurtherProofs.PlanarBook

/-- Words of one braid are words of one braid when they are read backwards. -/
theorem mk_reverse_eq {n : ℕ} {v w : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk w)) :
    BraidGroup.mk n (FreeGroup.mk v.reverse) = BraidGroup.mk n (FreeGroup.mk w.reverse) := by
  have key (w : List (Fin (n - 1) × Bool)) : BraidGroup.mk n (FreeGroup.mk w.reverse) =
      (BraidGroup.mirror n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹ := by
    rw [BraidGroup.mirror_mk_mk, ← map_inv, FreeGroup.inv_mk, invRev_map_not]
  rw [key, key, h]

/-- **Every closed connected oriented 3-manifold is the result of the surgery of a monodromy.** -/
theorem exists_isSurgery (X : BordismB.ClosedOrientedManifold 3) [ConnectedSpace X.carrier] :
    ∃ (n : ℕ) (b : Monodromy n), b.IsSurgery X.carrier X.orientation := by
  obtain ⟨n, γ, ψ, hγ, h⟩ := PureSurgery.exists_pure_presented X
  obtain ⟨w, rfl⟩ := Canon.BraidGroup.ofWord_surjective γ
  have hw : strandPerm w = 1 := by
    rw [strandPerm_eq_toPerm_inv, ← toPerm_groupEquiv, groupEquiv_mk, hγ, inv_one]
  obtain ⟨b, hb, rfl⟩ := Monodromy.exists_word_framing (w := w.reverse)
    (by rw [strandPerm_reverse, hw, inv_one]) ψ
  have hb' := mk_reverse_eq hb
  rw [List.reverse_reverse] at hb'
  rw [← groupEquiv_mk, ← hb', groupEquiv_mk] at h
  exact ⟨n, b, PureSurgery.exists_isSurgery_of_mem_presented
    (by rw [strandPerm_reverse, b.strandPerm_word, inv_one]) h⟩

end FurtherProofs.PlanarBook
