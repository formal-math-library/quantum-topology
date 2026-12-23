/-
Maps that take a chart of a loop to a positive tube are regular at the loop.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.ClosedOriented

/-!
# Maps regular at a loop

A map of oriented three-manifolds that is, in a positive chart of a solid torus, a positive tube
in space followed by a positive map of space is a local diffeomorphism there that keeps the
orientation and carries the direction of the disc to that of the tube.

## Main results

* `HandleCalculus.ChainMail.regularAt_of_tube`
-/

open Set Metric Function Topology Module
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold differential IsPositiveFrame)
open Canon.Link (frameDet)

noncomputable section

namespace HandleCalculus.ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The three directions of a solid torus. -/
private abbrev axes : Fin 3 → ℝ × ℂ := ![(1, 0), (0, 1), (0, Complex.I)]

/-- A map of space that sends the standard frame to a positive one sends every frame of positive
determinant to a positive one. -/
theorem isPositiveFrame_map {o : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {A : E →ₗ[ℝ] E}
    (hA : Bijective A)
    (h : IsPositiveFrame o fun i => A (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i)
      1))
    {v : Fin 3 → E} (hv : 0 < frameDet (v 0) (v 1) (v 2)) :
    IsPositiveFrame o fun i => A (v (Fin.cast finrank_euclideanSpace_fin i)) := by
  have hdet : ∀ w : Fin 3 → E, IsPositiveFrame (Canon.euclideanOrientation 3)
      (fun i => w (Fin.cast finrank_euclideanSpace_fin i)) ↔
        0 < frameDet (w 0) (w 1) (w 2) := fun w => by
    rw [Canon.isPositiveFrame_euclidean_det, ← Matrix.det_transpose, frameDet]
    refine iff_of_eq (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => 0 < M.det) ?_)
    ext i j
    fin_cases i <;> rfl
  have hstd : IsPositiveFrame (Canon.euclideanOrientation 3)
      fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :=
    (hdet fun k => EuclideanSpace.single k 1).2 (by
      simp [frameDet, Matrix.det_fin_three])
  obtain ⟨_, hiff⟩ := Canon.preservesOrientation_of_isPositiveFrame hA hstd rfl h
  exact (hiff _).1 ((hdet v).2 hv)

variable {Y N : ClosedOrientedManifold 3} {f : Y.carrier → N.carrier} {c : ℝ × ℂ → Y.carrier}
  {Φ : E → N.carrier} {τ : ℝ × ℂ → E} {p : ℝ × ℂ}

/-- **Regularity at a loop.** -/
theorem regularAt_of_tube (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ c p)
    (hcpos : IsPositiveFrame (Y.orientation.orient (c p)) fun i =>
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) c p (axes (Fin.cast finrank_euclideanSpace_fin i)))
    (hΦ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ (τ p))
    (hΦpos : IsPositiveFrame (N.orientation.orient (Φ (τ p))) fun i =>
      differential (𝓡 3) (𝓡 3) Φ (τ p)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1))
    (hτ : ContDiff ℝ ∞ τ) (hτb : Bijective (fderiv ℝ τ p))
    (hdet : 0 < frameDet (fderiv ℝ τ p (1, 0)) (fderiv ℝ τ p (0, 1))
      (fderiv ℝ τ p (0, Complex.I)))
    (heq : f ∘ c =ᶠ[𝓝 p] Φ ∘ τ) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (c p) ∧
      (Manifold.Orientation.ofOther Y.orientation).PreservesAt
        (Manifold.Orientation.ofOther N.orientation) f (c p) ∧
      differential (𝓡 3) (𝓡 3) f (c p) (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) c p (0, 1)) =
        differential (𝓡 3) (𝓡 3) Φ (τ p) (fderiv ℝ τ p (0, 1)) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hτd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ τ p :=
    Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hτ.contMDiff.contMDiffOn
      (mem_univ p) (by rw [mfderiv_eq_fderiv]; exact hτb)
  have hm : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (f ∘ c) p :=
    (hτd.comp (hg := hΦ)).congr_of_eventuallyEq heq
  have hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (c p) := hc.of_comp_right hm
  have hchain : ∀ v, differential (𝓡 3) (𝓡 3) f (c p) (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) c p v) =
      differential (𝓡 3) (𝓡 3) Φ (τ p) (fderiv ℝ τ p v) := fun v => by
    have h1 := mfderiv_comp p (hf.mdifferentiableAt hn) (hc.mdifferentiableAt hn)
    have h2 := mfderiv_comp p (hΦ.mdifferentiableAt hn) (hτd.mdifferentiableAt hn)
    rw [heq.mfderiv_eq] at h1
    have h3 := DFunLike.congr_fun (h2.symm.trans h1) v
    rw [mfderiv_eq_fderiv] at h3
    exact h3.symm
  refine ⟨hf, (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ?_, hchain _⟩
  refine Canon.preservesOrientation_of_isPositiveFrame (Canon.bijective_differential hf hn) hcpos
    rfl ?_
  have hpos := isPositiveFrame_map (A := (differential (𝓡 3) (𝓡 3) Φ (τ p)).toLinearMap)
    (Canon.bijective_differential hΦ hn) hΦpos (v := fun k => fderiv ℝ τ p (axes k)) hdet
  show IsPositiveFrame (N.orientation.orient (f (c p))) _
  rw [show f (c p) = Φ (τ p) from heq.self_of_nhds]
  exact (congrArg (IsPositiveFrame _) (funext fun i => hchain _)).mpr hpos

end HandleCalculus.ChainMail

end
