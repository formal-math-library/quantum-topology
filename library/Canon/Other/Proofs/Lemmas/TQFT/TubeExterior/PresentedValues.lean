import Canon.Other.Proofs.Manifold.RealFirstCohomology
import Canon.Other.Proofs.Lemmas.Manifold.Loop.CycleClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Linking

/-!
# Classes of the complement of a framed link on meridians and longitudes

A real class of degree one on the complement of a link is determined by its values on the
meridians of positive tubes, and on the longitudes it takes the values that the linking matrix
prescribes.

## Main results

* `Canon.SpatialFramedLink.value_longitude_eq_sum`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A real class of the complement of a link takes on a longitude of positive tubes the combination
of its values on the meridians that the linking matrix gives. -/
theorem value_longitude_eq_sum (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (hpos : ∀ j, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (τ j) 0)
    (u : RealFirstCohomology ↥(F.toLink.sphereImage)ᶜ)
    {y : Fin F.numComponents → ↥(F.toLink.sphereImage)ᶜ} (lm : ∀ j, Path (y j) (y j))
    (hlm : ∀ j (t : unitInterval), (lm j t).1 = toSphereThree (τ j (0, unitPoint t)))
    (i : Fin F.numComponents) {z : ↥(F.toLink.sphereImage)ᶜ} (ll : Path z z)
    (hll : ∀ t : unitInterval, (ll t).1 = toSphereThree (τ i ((t : ℝ), 1))) :
    u (loopCycleClass ll) = ∑ j, (F.linkingMatrix i j : ℝ) * u (loopCycleClass (lm j)) := by
  classical
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  let a := fun j => u (loopCycleClass (lm j))
  let Q : FundamentalGroup ↥(F.toLink.sphereImage)ᶜ z →* Multiplicative ℝ :=
    MonoidHom.mk' (fun γ => Multiplicative.ofAdd
      (u (hurewiczHom z (abelianizedClass γ)) -
        ∑ j, ((F.toLink.angleHom z γ).toAdd j : ℝ) * a j)) fun γ δ => by
      rw [← ofAdd_add, map_mul]
      congr 1
      rw [show abelianizedClass (γ * δ) = abelianizedClass γ + abelianizedClass δ from rfl,
        map_add, map_add, sub_add_sub_comm, ← Finset.sum_add_distrib]
      simp [add_mul]
  have hQ : ∀ (x : ↥(F.toLink.sphereImage)ᶜ) (c : Path z x) (l : Path x x),
      Q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) =
        Multiplicative.ofAdd (u (loopCycleClass l) - ∑ j, ((F.toLink.angleHom x
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd j : ℝ) * a j) := by
    intro x c l
    show Multiplicative.ofAdd _ = _
    rw [angleHom_trans_conj, show hurewiczHom z (abelianizedClass (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm)))) =
        loopCycleClass ((c.trans l).trans c.symm) from rfl]
    have := loopCycleClass_conj c.symm l
    rw [Path.symm_symm] at this
    rw [this]
  obtain ⟨μ, hμ, hgen⟩ := hτ.1.exists_meridianLoops.{0} z
  have hone : Q = 1 := hgen _ Q fun k => by
    obtain ⟨x, c, l, hl, hk⟩ := hμ k
    rw [hk]
    clear hk
    obtain rfl : x = y k := Subtype.ext (by
      have h1 := hl 0
      have h2 := hlm k 0
      rw [l.source] at h1
      rw [(lm k).source] at h2
      exact h1.trans h2.symm)
    obtain rfl : l = lm k := Path.ext (funext fun t => Subtype.ext ((hl t).trans (hlm k t).symm))
    rw [hQ, ← ofAdd_zero]
    refine congrArg _ (sub_eq_zero.2 ?_)
    simp only [F.toLink.angleHom_loop (hτ.1.areDisjointLoops_tubeMeridian k) _ (hlm k),
      hτ.1.linkingNumber_tubeMeridian_of_positive (hpos k)]
    simp [a]
  have h := hQ z (Path.refl z) ll
  rw [hone, MonoidHom.one_apply, ← ofAdd_zero] at h
  have h' := sub_eq_zero.1 (Multiplicative.ofAdd.injective h).symm
  rw [h']
  simp only [F.toLink.angleHom_loop (hτ.1.areDisjointLoops_longitude i) _ hll,
    linkingNumber_longitude hτ]
  rfl

end Canon.SpatialFramedLink

end
