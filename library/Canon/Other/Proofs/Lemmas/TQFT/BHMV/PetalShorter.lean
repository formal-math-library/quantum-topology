import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalParallel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalSpanBound
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalTurn
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSlideVector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector
import Canon.Other.Proofs.TQFT.BHMV.StateSpace

/-!
# Turns in bundles drop to shorter petals

A row of pairs of diagrams which are not all straight strands ends with a cup inside one bundle,
and the cup slides over the hole. So a morphism followed by such a row has its vector among those
of rows with fewer strands.

## Main results

* `Canon.BHMVPlanar.mkQ_petalVector_comp_petalMatching_mem_shorterRows`
-/

noncomputable section

open Function CategoryTheory
open Canon.PlanarMatching (petalSize petalPlace petalMatching)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ} {K : Type*} [Field K] {A : Kˣ} {δ : K}

/-- **Turns go to shorter rows.** A morphism followed by a row of pairs of diagrams which are not
all straight strands has its vector in the span of shorter rows. -/
theorem mkQ_petalVector_comp_petalMatching_mem_shorterRows
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (a : Fin g → ℕ)
    (x : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
    (X : ∀ l, PlanarMatching (a l) (a l) × PlanarMatching (a l) (a l))
    (hX : ∃ l, (X l).1 ≠ PlanarMatching.id (a l) ∨ (X l).2 ≠ PlanarMatching.id (a l)) :
    (Submodule.mkQ _ (petalVector A δ a (x ≫ TL.diagram δ (petalMatching X))) :
        bhmvStateSpace K A [g]) ∈
      TL.shorterRows (fun b => (Submodule.mkQ _).comp (petalVector A δ b) :
        ∀ b : Fin g → ℕ, (TLCat.of δ 0 ⟶ TLCat.of δ (petalSize b)) →ₗ[K]
          bhmvStateSpace K A [g]) a := by
  classical
  obtain ⟨j, s, k, n, hn, i, E, hk, hi, hE⟩ := TL.exists_petalMatching_eq_comp_cupAt (δ := δ) hX
  obtain ⟨c, hc⟩ : ∃ c, a j = c + 2 := ⟨a j - 2, by omega⟩
  have hupd := StrandShift.rowOffset_update_of_lt a j c j.isLt
  have hle := StrandShift.rowOffset_add_two_mul_le a j
  rw [← StrandShift.petalSize_eq_rowOffset, ← StrandShift.petalSize_eq_rowOffset] at hupd
  rw [← StrandShift.petalSize_eq_rowOffset] at hle
  obtain ⟨m, hm⟩ : ∃ m, petalSize (update a j c) = m := ⟨_, rfl⟩
  obtain rfl : n = m + 2 := by omega
  have hcast : ∀ {N M : ℕ} (e : N = M) (f : TLCat.of δ 0 ⟶ TLCat.of δ N),
      f ≫ eqToHom (TL.of_congr e) = TL.castHom rfl e f := by
    rintro N M rfl f
    rw [eqToHom_refl, Category.comp_id, TL.castHom_rfl]
  have hi' : (i : ℕ) = StrandShift.rowOffset a j + (if s then c + 2 else 0) + k := by
    rw [hi, StrandShift.val_petalPlace_eq]; split_ifs <;> omega
  have hq : StrandShift.rowOffset a j + (if s then 0 else c) + (c - k) < m + 1 := by
    split_ifs <;> omega
  rw [hE, ← Category.assoc, ← Category.assoc, hcast hn.symm,
    petalVector_slide hδA hc (by omega) hn hm hi' (q := ⟨_, hq⟩) rfl]
  refine Submodule.mem_iSup_of_mem (update a j c) (Submodule.mem_iSup_of_mem ?_ ⟨_, rfl⟩)
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · rcases eq_or_ne l j with rfl | hl
    · simp only [update_self]; omega
    · rw [update_of_ne hl]
  · simp only [update_self]; omega

end Canon.BHMVPlanar

end
