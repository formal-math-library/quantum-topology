/-
Two spheres with ends and holes, glued along an end each.
-/
import Canon.Lemmas.Bordism.StereographicMotion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.PairSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Collapse
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Coordinates
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.SumSurface

/-!
# Two strips side by side

Holes in two strips side by side are holes of one strip.  The sphere with two ends and these holes
is glued from the spheres of the two strips along the right end of the first and the left end of
the second: the first sphere stays and the second is multiplied by `exp (2πR)`.

## Main definitions

* `StatementNotions.HoledTorus.stretch`: multiplication by `exp (2πR)` on the sphere.
* `StatementNotions.HoledTorus.appendKeep`: the circles among those of the parts.

## Main results

* `StatementNotions.HoledTorus.exists_gluing_annulus`
-/

open Set Function Metric AlgebraicTopology
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open FurtherNotions (surfaceSum)

noncomputable section

namespace StatementNotions.HoledTorus

variable {R R' S : ℝ} {ι ι' : Type}

/-- Multiplication by `exp (2πR)` on the sphere. -/
def stretch (R : ℝ) : StereoSphere.S2 ≃ₜ StereoSphere.S2 :=
  StereoSphere.sphereMap (Homeomorph.mulLeft₀ (Real.exp (2 * Real.pi * R) : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)))

theorem stretch_model (R : ℝ) (z : ℂ) : stretch R (StereoSphere.model (z : OnePoint ℂ)) =
    StereoSphere.model ((Real.exp (2 * Real.pi * R) * z : ℂ) : OnePoint ℂ) :=
  StereoSphere.sphereMap_model _ z

/-- In the strip it is a translation. -/
theorem stretch_expPoint (R : ℝ) (ζ : ℂ) :
    stretch R (StereoSphere.model (expPoint ζ : OnePoint ℂ)) =
      StereoSphere.model (expPoint (ζ + R) : OnePoint ℂ) := by
  rw [stretch_model, expPoint, expPoint, mul_add, Complex.exp_add, mul_comm]
  push_cast
  rfl

theorem preserves_stretch (R : ℝ) :
    (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation (stretch R) :=
  homeomorphPreserves_of_model (z := 0) <| ((StereoSphere.preservesOrientationAt_model _).comp_right
    (g := fun z : ℂ => Real.exp (2 * Real.pi * R) * z)
    ((BordismPresentation.GenusZero.isOrientationPreservingAt_affine
      (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) 0 0).congr
        (Filter.Eventually.of_forall fun _ => add_zero _))).congr
          (Filter.Eventually.of_forall fun z => (stretch_model R z).symm)

/-- The circles of the glued sphere among those of the two parts. -/
def appendKeep : Bool ⊕ (ι ⊕ ι') → (Bool ⊕ ι) ⊕ (Bool ⊕ ι')
  | .inl false => .inl (.inl false)
  | .inl true => .inr (.inl true)
  | .inr (.inl i) => .inl (.inr i)
  | .inr (.inr i) => .inr (.inr i)

theorem injective_appendKeep : Injective (appendKeep (ι := ι) (ι' := ι')) := by
  rintro ((_ | _) | (_ | _)) ((_ | _) | (_ | _)) h <;> simp_all [appendKeep]

theorem range_appendKeep : range (appendKeep (ι := ι) (ι' := ι')) =
    {.inr (.inl false), .inl (.inl true)}ᶜ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨(_ | _) | (_ | _), rfl⟩ <;> simp [appendKeep]
  · rintro (((_ | _) | i) | ((_ | _) | i)) h
    · exact ⟨.inl false, rfl⟩
    · simp at h
    · exact ⟨.inr (.inl i), rfl⟩
    · simp at h
    · exact ⟨.inl true, rfl⟩
    · exact ⟨.inr (.inr i), rfl⟩

variable (H : Holes R ι) (H' : Holes R' ι') (h : R + R' = S)

/-- The discs of the glued sphere are those of the parts. -/
theorem elim_stretch_disc [Finite ι] [Finite ι'] (k : Bool ⊕ (ι ⊕ ι')) (z : ℂ) :
    Sum.elim id (stretch R) ((surfaceSum (annulus H) (annulus H')).disc (appendKeep k) z) =
      annulusDisc (H.append H' h) k z := by
  rcases k with (_ | _) | (i | i)
  · rfl
  · change stretch R (StereoSphere.invert _) = StereoSphere.invert _
    have hR : (Real.exp (2 * Real.pi * R) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
    have e : (-Real.exp (-(2 * Real.pi * R')) * z : ℂ) =
        Real.exp (2 * Real.pi * R) * (-Real.exp (-(2 * Real.pi * S)) * z) := by
      rw [← h, show -(2 * Real.pi * R') = 2 * Real.pi * R + -(2 * Real.pi * (R + R')) by ring,
        Real.exp_add]
      push_cast
      ring
    rw [e]
    rcases eq_or_ne (-Real.exp (-(2 * Real.pi * S)) * z : ℂ) 0 with h0 | h0
    · rw [h0, mul_zero, StereoSphere.invert_model_zero]
      exact StereoSphere.sphereMap_infty _
    · rw [StereoSphere.invert_model (mul_ne_zero hR h0), StereoSphere.invert_model h0,
        stretch_model, mul_inv, mul_inv_cancel_left₀ hR]
  · rfl
  · exact stretch_expPoint R (H'.disc i z)

variable [Finite ι] [Finite ι']

/-- The two parts fill the glued sphere. -/
theorem image_body_elim_stretch :
    Sum.elim id (stretch R) '' (surfaceSum (annulus H) (annulus H')).body =
      (annulus (H.append H' h)).body := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x | x, hx, rfl⟩ <;> refine (mem_body_annulus_iff _).2 ?_
    · obtain ⟨ζ, rfl, ⟨h0, h1⟩, hζ⟩ := (mem_body_annulus_iff H).1 (inl_mem_body_surfaceSum.1 hx)
      refine ⟨ζ, rfl, ⟨h0, by linarith [H'.pos]⟩, ?_⟩
      rintro (i | i) z hz n e
      · exact hζ i z hz n e
      · have hi := (H'.mem_strip i z (ball_subset_closedBall hz)).1
        have he : ζ.re = (H'.disc i z).re + R := by simpa [Holes.append] using congrArg Complex.re e
        linarith
    · obtain ⟨ζ, rfl, ⟨h0, h1⟩, hζ⟩ := (mem_body_annulus_iff H').1 (inr_mem_body_surfaceSum.1 hx)
      refine ⟨ζ + R, stretch_expPoint R ζ, ?_, ?_⟩
      · rw [Complex.add_re, Complex.ofReal_re]
        constructor <;> linarith [H.pos]
      rintro (i | i) z hz n e
      · have hi := (H.mem_strip i z (ball_subset_closedBall hz)).2
        have he : ζ.re + R = (H.disc i z).re := by simpa [Holes.append] using congrArg Complex.re e
        linarith
      · exact hζ i z hz n (by
          simp only [Holes.append, Sum.elim_inr] at e
          linear_combination e)
  · obtain ⟨ζ, rfl, ⟨h0, h1⟩, hζ⟩ := (mem_body_annulus_iff _).1 hx
    rcases le_total ζ.re R with hR | hR
    · exact ⟨.inl _, inl_mem_body_surfaceSum.2 ((mem_body_annulus_iff H).2
        ⟨ζ, rfl, ⟨h0, hR⟩, fun i => hζ (.inl i)⟩), rfl⟩
    · refine ⟨.inr (StereoSphere.model (expPoint (ζ - R) : OnePoint ℂ)),
        inr_mem_body_surfaceSum.2 ((mem_body_annulus_iff H').2 ⟨ζ - R, rfl, ?_, fun i z hz n e =>
          hζ (.inr i) z hz n ?_⟩), ?_⟩
      · rw [Complex.sub_re, Complex.ofReal_re]
        constructor <;> linarith
      · simp only [Holes.append, Sum.elim_inr]
        linear_combination e
      · exact (stretch_expPoint R _).trans (by rw [sub_add_cancel])

omit [Finite ι] [Finite ι'] in
/-- The circles which are glued correspond. -/
theorem annulusDisc_right_neg_conj {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    annulusDisc H (.inl true) (-starRingEnd ℂ u) = stretch R (annulusDisc H' (.inl false) u) := by
  rw [mem_sphere_zero_iff_norm] at hu
  obtain ⟨ζ, rfl⟩ := exists_expPoint_eq (norm_pos_iff.1 (hu ▸ one_pos))
  rw [norm_expPoint, Real.exp_eq_one_iff, mul_eq_zero_iff_left Real.two_pi_pos.ne'] at hu
  exact (annulusDisc_right H hu).trans (stretch_expPoint R ζ).symm

/-- A point of the first part is one of the second only on the glued circle. -/
theorem exists_eq_disc_of_eq_stretch {x y : StereoSphere.S2} (hx : x ∈ (annulus H).body)
    (hy : y ∈ (annulus H').body) (e : x = stretch R y) :
    ∃ u ∈ sphere (0 : ℂ) 1, y = annulusDisc H' (.inl false) u ∧
      x = annulusDisc H (.inl true) (-starRingEnd ℂ u) := by
  obtain ⟨ζ, rfl, ⟨-, hζ⟩, -⟩ := (mem_body_annulus_iff H).1 hx
  obtain ⟨ξ, rfl, ⟨hξ, -⟩, -⟩ := (mem_body_annulus_iff H').1 hy
  obtain ⟨n, hn⟩ := expPoint_eq_iff.1
    (OnePoint.coe_injective (StereoSphere.model.injective (e.trans (stretch_expPoint R ξ))))
  have hr : ζ.re = ξ.re + R := by simpa using congrArg Complex.re hn
  have h0 : ξ.re = 0 := by linarith
  exact ⟨expPoint ξ, by rw [mem_sphere_zero_iff_norm, norm_expPoint, h0, mul_zero, Real.exp_zero],
    rfl, (e.trans (stretch_expPoint R ξ)).trans (annulusDisc_right H h0).symm⟩

/-- **Two spheres with ends and holes, glued along an end each**, are the sphere with two ends and
the holes of both. -/
theorem exists_gluing_annulus {Y : ParametrizedSurface} (U : Union (annulus H) (annulus H') Y) :
    ∃ G : Gluing Y (U.indexEquiv.symm (.inr (.inl false))) (U.indexEquiv.symm (.inl (.inl true)))
        (annulus (H.append H' h)),
      (∀ y, G.toFun y = Sum.elim id (stretch R) (U.homeo y)) ∧
        ∀ k, G.keep k = U.indexEquiv.symm (appendKeep k) := by
  let f : Y.surface.carrier → StereoSphere.S2 := fun y => Sum.elim id (stretch R) (U.homeo y)
  have hdisc : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, U.homeo (Y.disc (U.indexEquiv.symm k) z) =
      (surfaceSum (annulus H) (annulus H')).disc k z := by
    rintro (k | k) z hz
    exacts [U.disc_inl k z hz, U.disc_inr k z hz]
  have hU : IsDiscHomeo (S := Y) (T := surfaceSum (annulus H) (annulus H')) U.indexEquiv U.homeo :=
    ⟨U.preserves, fun i z hz =>
      (congrArg (fun j => U.homeo (Y.disc j z)) (U.indexEquiv.symm_apply_apply i)).symm.trans
        (hdisc _ z hz)⟩
  have hfc : Continuous f :=
    (continuous_id.sumElim (stretch R).continuous).comp U.homeo.continuous
  have himg : f '' Y.body = (annulus (H.append H' h)).body := by
    rw [← image_body_elim_stretch H H' h]
    exact (image_comp _ U.homeo _).trans (congrArg _ (image_body_of_isDiscHomeo hU))
  have hseam : ∀ {x y}, Y.Seam (U.indexEquiv.symm (.inr (.inl false)))
      (U.indexEquiv.symm (.inl (.inl true))) x y → f x = f y := by
    rintro _ _ ⟨u, hu, rfl, rfl⟩
    have hu' : -starRingEnd ℂ u ∈ closedBall (0 : ℂ) 1 := by
      simpa using sphere_subset_closedBall hu
    exact (congrArg (Sum.elim id (stretch R)) (hdisc _ u (sphere_subset_closedBall hu))).trans
      ((annulusDisc_right_neg_conj H H' hu).symm.trans
        (congrArg (Sum.elim id (stretch R)) (hdisc (.inl (.inl true)) _ hu')).symm)
  have hval : ∀ {x s}, U.homeo x = s → f x = Sum.elim id (stretch R) s := fun h => congrArg _ h
  -- a point of the first part over one of the second
  have hmix : ∀ x ∈ Y.body, ∀ y ∈ Y.body, ∀ p q, U.homeo x = .inl p → U.homeo y = .inr q →
      f x = f y → Y.Seam (U.indexEquiv.symm (.inr (.inl false)))
        (U.indexEquiv.symm (.inl (.inl true))) y x := fun x hx y hy p q hp hq e => by
    have hx' := (congrArg (· ∈ (surfaceSum (annulus H) (annulus H')).body) hp).mp
      ((image_body_of_isDiscHomeo hU).le (mem_image_of_mem _ hx))
    have hy' := (congrArg (· ∈ (surfaceSum (annulus H) (annulus H')).body) hq).mp
      ((image_body_of_isDiscHomeo hU).le (mem_image_of_mem _ hy))
    obtain ⟨u, hu, h1, h2⟩ := exists_eq_disc_of_eq_stretch H H' (inl_mem_body_surfaceSum.1 hx')
      (inr_mem_body_surfaceSum.1 hy') ((hval hp).symm.trans (e.trans (hval hq)))
    exact ⟨u, hu, U.homeo.injective (hq.trans ((congrArg Sum.inr h1).trans
      (hdisc (.inr (.inl false)) u (sphere_subset_closedBall hu)).symm)),
      U.homeo.injective (hp.trans ((congrArg Sum.inl h2).trans
        (hdisc (.inl (.inl true)) _ (by simpa using sphere_subset_closedBall hu)).symm))⟩
  have heq : ∀ x ∈ Y.body, ∀ y ∈ Y.body, f x = f y ↔ x = y ∨
      Y.Seam (U.indexEquiv.symm (.inr (.inl false))) (U.indexEquiv.symm (.inl (.inl true))) x y ∨
        Y.Seam (U.indexEquiv.symm (.inr (.inl false))) (U.indexEquiv.symm (.inl (.inl true)))
          y x := by
    intro x hx y hy
    refine ⟨fun e => ?_, ?_⟩
    · rcases hp : U.homeo x with p | p <;> rcases hq : U.homeo y with q | q
      · exact Or.inl (U.homeo.injective (hp.trans ((congrArg Sum.inl
          ((hval hp).symm.trans (e.trans (hval hq)))).trans hq.symm)))
      · exact Or.inr (Or.inr (hmix x hx y hy p q hp hq e))
      · exact Or.inr (Or.inl (hmix y hy x hx q p hq hp e.symm))
      · exact Or.inl (U.homeo.injective (hp.trans ((congrArg Sum.inr ((stretch R).injective
          ((hval hp).symm.trans (e.trans (hval hq))))).trans hq.symm)))
    · rintro (rfl | h | h)
      exacts [rfl, hseam h, (hseam h).symm]
  have hkeep : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1,
      f (Y.disc (U.indexEquiv.symm (appendKeep k)) z) = annulusDisc (H.append H' h) k z :=
    fun k z hz => (congrArg (Sum.elim id (stretch R)) (hdisc _ z hz)).trans
      (elim_stretch_disc H H' h k z)
  obtain ⟨c, hc, hcd⟩ := exists_collapse (T := annulus (H.append H' h))
    (fun k => U.indexEquiv.symm (appendKeep k)) hfc.continuousOn himg heq
    fun k w hw => hkeep k w (sphere_subset_closedBall hw)
  have : Subsingleton (singularCohomologyB ℝ (annulus (H.append H' h)).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  exact ⟨{
    ne := fun e => Sum.inr_ne_inl (U.indexEquiv.symm.injective e)
    keep := fun k => U.indexEquiv.symm (appendKeep k)
    injective_keep := U.indexEquiv.symm.injective.comp injective_appendKeep
    range_keep := by
      refine (range_comp U.indexEquiv.symm appendKeep).trans ?_
      rw [range_appendKeep, image_compl_eq U.indexEquiv.symm.bijective, image_pair]
    toFun := f
    continuousOn_toFun := hfc.continuousOn
    image_body := himg
    toFun_eq_iff := heq
    toFun_disc := fun k w hw => hkeep k w (sphere_subset_closedBall hw)
    preserves := fun φ z _ hφc hφ => by
      have hc' : ContinuousAt (U.homeo ∘ φ) z := U.homeo.continuous.continuousAt.comp hφc
      have hφ' := hφ.comp_homeomorph hφc U.preserves
      rcases hz : U.homeo (φ z) with x | x
      · obtain ⟨ψ, hψ, hψc, hψo⟩ := preservesOrientationAt_of_inl hc' hφ' hz
        exact hψo.congr (hψ.mono fun v hv => (congrArg (Sum.elim id (stretch R)) hv).symm)
      · obtain ⟨ψ, hψ, hψc, hψo⟩ := preservesOrientationAt_of_inr hc' hφ' hz
        exact (hψo.comp_homeomorph hψc (preserves_stretch R)).congr
          (hψ.mono fun v hv => (congrArg (Sum.elim id (stretch R)) hv).symm)
    collapse := c
    collapse_toFun := hc
    collapse_disc := hcd
    lagrangian_eq := Submodule.ext fun x => by
      rw [Subsingleton.elim x 0]
      simp }, fun _ => rfl, fun _ => rfl⟩

end StatementNotions.HoledTorus

end
