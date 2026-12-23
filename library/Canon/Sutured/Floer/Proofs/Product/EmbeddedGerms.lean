/-
Germs pulled back along embeddings of neighbourhoods of the side.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.CoverTransfer
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Germs under embeddings

Along an embedding of a neighbourhood of the side of one manifold in another that carries the two
functions of a side to those of another, germs that are onto in the second are onto in the first.

## Main results

* `FarFloer.FibredDetection.IsGermOnto.of_embedding`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h s : N → ℝ} {h' s' : M → ℝ}

/-- Germs that are onto stay so when pulled back along an embedding of a neighbourhood of the
side. -/
theorem IsGermOnto.of_embedding {U : Set N} (hU : IsOpen U) [Nonempty N] {f : N → M}
    (hi : InjOn f U) (hd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hsub : {x | 0 ≤ h x} ⊆ U) (himage : {y | 0 ≤ h' y} = f '' {x | 0 ≤ h x})
    (heq : ∀ x, 0 ≤ h x → h' (f x) = h x ∧ s' (f x) = s x) (H : IsGermOnto h' s') :
    IsGermOnto h s := by
  obtain ⟨Φ, hΦs, -, hΦf⟩ := Manifold.exists_partialDiffeomorph_of_injOn hd hi hU
  have hback : ∀ y, 0 < h' y → ∃ x, 0 < h x ∧ f x = y ∧ Φ.symm y = x := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := himage.le (show y ∈ {y | 0 ≤ h' y} from hy.le)
    refine ⟨x, hy.trans_eq (heq x hx).1, rfl, ?_⟩
    rw [← hΦf]
    exact Φ.left_inv (hΦs.symm ▸ hsub hx)
  have key : ∀ (t : N → ℝ) (t' : M → ℝ) η, (∀ x, 0 ≤ h x → t' (f x) = t x) →
      IsGroupoidOnto (sideGerm h' t' η) {y | 0 < h' y} →
        IsGroupoidOnto (sideGerm h t η) {x | 0 < h x} := fun t t' η ht hon => by
    refine hon.of_inverse (f := Φ.symm) (g := f) (Φ.symm.contMDiffOn.continuousOn.mono ?_) ?_
      (fun x (hx : 0 < h x) => (hd x (hsub hx.le)).contMDiffAt.continuousAt.continuousWithinAt)
      (fun x (hx : 0 < h x) => hx.trans_eq (heq x hx.le).1.symm) (fun x (hx : 0 < h x) => ?_)
      (sideGerm_subset h t η) ?_ fun x hx => ?_
    · intro y hy
      obtain ⟨x, hx, rfl, -⟩ := hback y hy
      exact hΦf ▸ Φ.map_source (hΦs.symm ▸ hsub hx.le)
    · intro y hy
      obtain ⟨x, hx, -, hxy⟩ := hback y hy
      exact mem_of_eq_of_mem hxy hx
    · obtain ⟨z, hz, hzx, hzs⟩ := hback (f x) (hx.trans_eq (heq x hx.le).1.symm)
      rw [hzs]
      exact hi (hsub hz.le) (hsub hx.le) hzx
    · intro y hy
      obtain ⟨x, hx, rfl, hxy⟩ := hback y hy.1
      refine mem_of_eq_of_mem hxy ⟨hx, ?_, ?_⟩
      · exact (heq x hx.le).1.symm.trans_lt hy.2.1
      · exact (ht x hx.le).symm.trans_lt hy.2.2
    · exact ⟨hx.1.trans_eq (heq x hx.1.le).1.symm, (heq x hx.1.le).1.trans_lt hx.2.1,
        (ht x hx.1.le).trans_lt hx.2.2⟩
  filter_upwards [H] with η hη
  exact ⟨key s s' η (fun x hx => (heq x hx).2) hη.1,
    key (-s) (-s') η (fun x hx => congrArg Neg.neg (heq x hx).2) hη.2⟩

end FarFloer.FibredDetection

end
