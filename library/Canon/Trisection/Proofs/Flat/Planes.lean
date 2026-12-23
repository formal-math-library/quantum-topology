/-
Planes in a regular level in space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet

/-!
# Planes in a regular level

A smooth map of the plane into a regular level in space with a differentiable left inverse on
space is an injective local diffeomorphism, and every compact set in its image lies in the image
of a closed disc.

## Main results

* `HandleCalculus.Flat.exists_plane`: the plane of such a map.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus.Flat

open Canon
open Canon.RegularFunction (incl)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth plane with a left inverse in a regular level is an injective local diffeomorphism,
with every compact set of its image in that of a closed disc. -/
theorem exists_plane {f : RegularFunction} {c : E2 → E3} (hc : ContDiff ℝ ∞ c)
    (h0 : ∀ z, f.toFun (c z) = 0) (L : E3 → E2) (hd : ∀ z, DifferentiableAt ℝ L (c z))
    (hL : ∀ z, L (c z) = z) :
    ∃ π : E2 → f.ZeroSet, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π ∧ Injective π ∧
      (∀ z, incl (π z) = c z) ∧
      ∀ K : Set f.ZeroSet, IsCompact K → K ⊆ range π → ∃ r, K ⊆ π '' closedBall 0 r := by
  let π : E2 → f.ZeroSet := fun z => ⟨c z, h0 z⟩
  have hπ : ContMDiff (𝓡 2) (𝓡 2) ∞ π := RegularFunction.contMDiff_of_incl hc.contMDiff
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π := by
    refine isLocalDiffeomorph_of_bijective_mfderiv hπ fun z => ?_
    have hinj : Injective (fderiv ℝ c z) := by
      have h := ((hd z).hasFDerivAt.comp z (hc.differentiable (by simp) z).hasFDerivAt)
      rw [show L ∘ c = id from funext hL] at h
      have he := (hasFDerivAt_id z).unique h
      intro a b hab
      have ha := DFunLike.congr_fun he a
      have hb := DFunLike.congr_fun he b
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hab] at ha hb
      exact ha.trans hb.symm
    have h := mfderiv_comp z (RegularFunction.contMDiff_incl.mdifferentiableAt (x := π z)
      (by simp)) (hπ.mdifferentiableAt (by simp))
    rw [show incl ∘ π = c from rfl, mfderiv_eq_fderiv] at h
    have hi : Injective (mfderiv (𝓡 2) (𝓡 2) π z) := fun a b hab => hinj
      (show fderiv ℝ c z a = fderiv ℝ c z b by
        rw [h]
        exact congrArg (mfderiv (𝓡 2) (𝓡 3) (incl (f := f)) (π z)) hab)
    let D : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) π z
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hi⟩
  refine ⟨π, hloc, fun a b h => by rw [← hL a, ← hL b]; exact congrArg (fun p => L (incl p)) h,
    fun _ => rfl, fun K hK hsub => ?_⟩
  have hopen : ∀ r : ℝ, IsOpen (π '' ball 0 r) := fun r =>
    hloc.isLocalHomeomorph.isOpenMap _ isOpen_ball
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun m : ℕ => π '' ball 0 m)
    (fun m => hopen m) fun x hx => by
      obtain ⟨z, rfl⟩ := hsub hx
      obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
      exact mem_iUnion.2 ⟨m, z, mem_ball_zero_iff.2 hm, rfl⟩
  refine ⟨(t.sup id : ℕ), fun x hx => ?_⟩
  obtain ⟨m, hm, z, hz, rfl⟩ := mem_iUnion₂.1 (ht hx)
  exact mem_image_of_mem π (mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hz).le.trans
    (Nat.cast_le.2 (Finset.le_sup (f := id) hm))))

end HandleCalculus.Flat

end
