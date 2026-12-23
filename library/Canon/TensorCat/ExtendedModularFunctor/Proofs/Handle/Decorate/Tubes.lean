/-
Oriented tubes along the verticals and along the arc of a handle space.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Orientation
import Canon.Lemmas.CGP.CylinderChartOrientation
import Canon.Lemmas.FusionFieldTheory.Closed.SeamOrientation
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Regular

/-!
# Tubes in handle spaces

A tube of space is placed in the coordinates about a vertical or about the arc by an affine map
which takes the first direction to `-i`.  Placed so, the coordinates preserve orientation: they do
so near the incoming end, where they are the collar over an oriented disc, and they are regular on
a connected set.

## Main definitions

* `BordismPresentation.ModularFunctor.tubePlace l c m a`: the affine placing of a tube.

## Main results

* `BordismPresentation.ModularFunctor.SmoothModel.preservesAt_disc`: discs of models are oriented.
* `BordismPresentation.ModularFunctor.preservesAt_tube`: placed tubes are oriented.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface RibbonGraphB Metric Set Filter Function Manifold Module
open CGP (planeEuclid)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S : ParametrizedSurface}

/-- The discs of a model preserve orientation where they are regular. -/
theorem SmoothModel.preservesAt_disc (X : SmoothModel S) (i : S.index) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / 2)) :
    PlanarDomain.planeOrientation.PreservesAt X.surface.orientation (X.disc i) z := by
  have hz₁ : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
  exact Twist.preservesAt_of_preservesOrientationAt (X.smooth i z hz)
    ((S.preserves_disc i z hz₁).comp_homeomorph ((S.continuousOn_disc i).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz₁) ball_subset_closedBall)) X.preserves)

/-- The plane turned so that the first direction goes to `-i`. -/
def turnPlane : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (-Complex.I)

/-- Turning the plane preserves orientation. -/
theorem preservesAt_turnPlane (v : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt PlanarDomain.planeOrientation turnPlane v := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 2)
    finrank_euclideanSpace_fin Complex.finrank_real_complex
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis Complex.basisOneI
    (Basis.orientation_reindex _ _).symm (Basis.orientation_reindex _ _).symm ?_
  rw [mfderiv_eq_fderiv, turnPlane.fderiv]
  have key : 0 < Complex.basisOneI.det
      fun i => turnPlane ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, turnPlane]
  exact key

/-- The affine placing of a tube of space: the point `c` of the square goes to the axis, the
first direction to `-i`, and the height `t` to `m * t + a`. -/
def tubePlace (l : ℝ) (c : ℝ × ℝ) (m a : ℝ) (p : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  ((l : ℝ) * (-Complex.I) * ((p.1 - c.1 : ℝ) + (p.2.1 - c.2 : ℝ) * Complex.I), m * p.2.2 + a)

/-- The place in the column of the arc is a placing of a tube. -/
theorem arcPlace_eq_tubePlace (r : ℝ) :
    arcPlace r = tubePlace (r / 4) (1 / 2, 1 / 2) (1 / 2) (3 / 4) :=
  funext fun p => Prod.ext rfl (by simp only [arcPlace, tubePlace]; ring)

/-- The placing as the turn of the scaled square. -/
theorem tubePlace_eq (l : ℝ) (c : ℝ × ℝ) (m a : ℝ) (p : ℝ × ℝ × ℝ) :
    tubePlace l c m a p =
      (turnPlane (planeEuclid (l • ((p.1, p.2.1) - c))), m * p.2.2 + a) := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [tubePlace, turnPlane]

/-- A placing of a tube is a diffeomorphism of space onto the coordinates. -/
def tubeDiffeo {l : ℝ} (c : ℝ × ℝ) {m : ℝ} (a : ℝ) (hl : l ≠ 0) (hm : m ≠ 0) :
    (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) where
  toFun := tubePlace l c m a
  invFun w := (c.1 - w.1.im / l, c.2 + w.1.re / l, (w.2 - a) / m)
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [tubePlace] <;> field_simp <;> ring
  right_inv w := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [tubePlace]; field_simp
    · simp [tubePlace]; field_simp
    · simp [tubePlace]; field_simp; ring
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub
      contDiff_const)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.fst.sub
        contDiff_const)).mul contDiff_const))).prodMk
      ((contDiff_const.mul contDiff_snd.snd).add contDiff_const)
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact (contDiff_const.sub ((Complex.imCLM.contDiff.comp contDiff_fst).div_const _)).prodMk
      ((contDiff_const.add ((Complex.reCLM.contDiff.comp contDiff_fst).div_const _)).prodMk
        ((contDiff_snd.sub contDiff_const).div_const _))

variable {T : ParametrizedSurface} {X : SmoothModel S} {Y : SmoothModel T}
  {B : BordismB X.surface Y.surface}

/-- A placed collar over a disc is oriented. -/
theorem preservesAt_collarTube (i : S.index) {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (c : ℝ × ℝ)
    (a : ℝ) {p : ℝ × ℝ × ℝ} (hp : (tubePlace l c m a p).1 ∈ ball (0 : ℂ) (1 / 2))
    (hp' : 0 < (tubePlace l c m a p).2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt B.orientation
      (fun x => B.inCollar (halfLineMk (tubePlace l c m a x).2,
        X.disc i (tubePlace l c m a x).1)) p := by
  set G₀ : ℝ × ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun x => (x.2.2, planeEuclid (l • ((x.1, x.2.1) - c)))
  set f : ℝ → EuclideanHalfSpace 1 := fun s => halfLineMk (m * s + a)
  set g : EuclideanSpace ℝ (Fin 2) → X.surface.carrier := fun v => X.disc i (turnPlane v)
  have hp0 : 0 < m * (G₀ p).1 + a := hp'
  have hz : turnPlane (G₀ p).2 ∈ ball (0 : ℂ) (1 / 2) := by
    rw [tubePlace_eq] at hp
    exact hp
  have haff : HasDerivAt (fun s : ℝ => m * s + a) m (G₀ p).1 := by
    simpa using ((hasDerivAt_id (G₀ p).1).const_mul m).add_const a
  have hhd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfLineMk (m * (G₀ p).1 + a) :=
    (hasMFDerivAt_halfLineMk hp0).mdifferentiableAt
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) f (G₀ p).1 :=
    MDifferentiableAt.comp (f := fun s : ℝ => m * s + a) _ hhd
      haff.differentiableAt.mdifferentiableAt
  have hfo : lineOrientation.PreservesAt halfLine f (G₀ p).1 :=
    Manifold.Orientation.PreservesAt.comp (f := fun s => m * s + a)
      (FusionFieldTheory.preservesAt_halfLineMk hp0)
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos haff hm _)
      hhd haff.differentiableAt.mdifferentiableAt
  have hdd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (X.disc i) (turnPlane (G₀ p).2) :=
    (X.smooth i _ hz).mdifferentiableAt (n := ∞) (by simp)
  have htd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) turnPlane (G₀ p).2 :=
    turnPlane.differentiableAt.mdifferentiableAt
  have hgd : MDifferentiableAt (𝓡 2) (𝓡 2) g (G₀ p).2 := hdd.comp _ htd
  have hgo : (Manifold.Orientation.euclidean 2).PreservesAt X.surface.orientation g (G₀ p).2 :=
    (X.preservesAt_disc i hz).comp (preservesAt_turnPlane _) hdd htd
  have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) G₀ p :=
    (CGP.hasMFDerivAt_spaceToLinePlane l c p).mdifferentiableAt
  have hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) B.inCollar
      (Prod.map f g (G₀ p)) := B.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiableAt (by simp)
  have h := (B.preserves_inCollar (Prod.map f g (G₀ p))).comp
    (f := Prod.map f g ∘ G₀)
    ((hfo.prodMap hgo hfd hgd).comp (CGP.preservesAt_spaceToLinePlane hl c p)
      (hfd.prodMap hgd) hG) hc ((hfd.prodMap hgd).comp p hG)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [tubePlace_eq]
  rfl

/-- **Placed tubes are oriented**: a map of the coordinates which is regular on a straight tube
and is the collar over a disc near the bottom preserves orientation on the whole tube. -/
theorem preservesAt_tube {ψ : ℂ × ℝ → B.carrier} {i : S.index} {r top δ : ℝ} (hr : 0 < r)
    (htop : 0 < top) (hδ : 0 < δ)
    (hψ : ∀ w ∈ ball (0 : ℂ) r ×ˢ Ioo 0 top,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ ψ w)
    (hcollar : ∀ z ∈ ball (0 : ℂ) r, ∀ u ∈ Ioo 0 δ,
      ψ (z, u) = B.inCollar (halfLineMk u, X.disc i z))
    {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (c : ℝ × ℝ) (a : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : tubePlace l c m a p ∈ ball (0 : ℂ) r ×ˢ Ioo 0 top) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt B.orientation
      (ψ ∘ tubePlace l c m a) p := by
  set Φ := tubeDiffeo c a hl.ne' hm.ne'
  set o := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
  set f := ψ ∘ tubePlace l c m a
  set O := tubePlace l c m a ⁻¹' (ball (0 : ℂ) r ×ˢ Ioo 0 top)
  have hO : IsPreconnected O := by
    have h : IsPreconnected (ball (0 : ℂ) r ×ˢ Ioo 0 top) :=
      ((convex_ball (0 : ℂ) r).isPreconnected).prod isPreconnected_Ioo
    exact Φ.toHomeomorph.isPreconnected_preimage.2 h
  have hloc : ∀ x ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f x := fun x hx =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B.carrier (Φ.isLocalDiffeomorph x) (hψ _ hx)
  have hnhds : ∀ (o' : Manifold.Orientation (𝓡∂ (2 + 1)) B.carrier), ∀ x ∈ O,
      o.PreservesAt o' f x → x ∈ interior {y | o.PreservesAt o' f y} := fun o' x hx h =>
    mem_interior_iff_mem_nhds.2 (h.eventually ((hloc x hx).contMDiffAt.of_le (by simp)))
  set u₀ := min δ top / 2
  have hu₀ : 0 < u₀ ∧ u₀ < δ ∧ u₀ < top := by
    have := lt_min hδ htop
    refine ⟨half_pos this, ?_, ?_⟩
    · exact (half_lt_self this).trans_le (min_le_left δ top)
    · exact (half_lt_self this).trans_le (min_le_right δ top)
  have h₀ : tubePlace l c m a (Φ.symm (0, u₀)) = ((0 : ℂ), u₀) := Φ.apply_symm_apply _
  have hstart : o.PreservesAt B.orientation f (Φ.symm (0, u₀)) := by
    refine (preservesAt_collarTube (B := B) i hl hm c a ?_ ?_).congr_of_eventuallyEq ?_
    · rw [h₀]
      exact mem_ball_self (by norm_num)
    · rw [h₀]
      exact hu₀.1
    · filter_upwards [((isOpen_ball.prod isOpen_Ioo).preimage Φ.continuous).mem_nhds
        (show tubePlace l c m a (Φ.symm (0, u₀)) ∈ ball (0 : ℂ) r ×ˢ Ioo 0 δ by
          rw [h₀]; exact ⟨mem_ball_self hr, hu₀.1, hu₀.2.1⟩)] with x hx
      exact (hcollar _ hx.1 _ hx.2).symm
  have hmem : Φ.symm (0, u₀) ∈ O := by
    rw [mem_preimage, h₀]
    exact ⟨mem_ball_self hr, hu₀.1, hu₀.2.2⟩
  have hsub := hO.subset_left_of_subset_union
    (isOpen_interior (s := {y | o.PreservesAt B.orientation f y}))
    (isOpen_interior (s := {y | o.PreservesAt (-B.orientation) f y}))
    (Set.disjoint_left.2 fun x h h' =>
      (interior_subset (s := {y | o.PreservesAt B.orientation f y}) h).not_neg
        (interior_subset (s := {y | o.PreservesAt (-B.orientation) f y}) h'))
    (fun x hx => (Manifold.Orientation.preservesAt_or_neg o B.orientation
      ((hloc x hx).mfderivToContinuousLinearEquiv (by simp)).bijective).imp
        (hnhds _ x hx) (hnhds _ x hx))
    ⟨_, hmem, hnhds _ _ hmem hstart⟩
  exact interior_subset (s := {y | o.PreservesAt B.orientation f y}) (hsub hp)

end BordismPresentation.ModularFunctor

end
