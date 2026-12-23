import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Basic
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pushing a point inside a connected open set

In a connected open set of a surface without boundary any point is carried to any other by a
smooth family of diffeomorphisms of the surface which starts at the identity and never moves a
point outside the set.
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.Skein

open BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

variable (I) in
/-- Some smooth family of diffeomorphisms which starts at the identity and fixes the complement
of `O` carries `x` to `y`. -/
def IsPushedWithin (O : Set F) (x y : F) : Prop :=
  ∃ Φ : ℝ → (F ≃ₘ⟮I, I⟯ F), ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × F => Φ z.1 z.2) ∧
    (∀ z, Φ 0 z = z) ∧ (∀ t, ∀ z ∉ O, Φ t z = z) ∧ Φ 1 x = y

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ F] [T2Space F] in
/-- Pushes compose. -/
lemma IsPushedWithin.trans {O : Set F} {x y z : F} (h : IsPushedWithin I O x y)
    (h' : IsPushedWithin I O y z) : IsPushedWithin I O x z := by
  obtain ⟨Φ, hΦ, h0, hfix, h1⟩ := h
  obtain ⟨Ψ, hΨ, k0, kfix, k1⟩ := h'
  exact ⟨fun t => (Φ t).trans (Ψ t), hΨ.comp (contMDiff_fst.prodMk hΦ),
    fun w => by simp [h0, k0], fun t w hw => by simp [hfix t w hw, kfix t w hw],
    by simp [h1, k1]⟩

/-- Near each point of an open set any two points are pushed to each other within the set. -/
lemma exists_nhd_isPushedWithin (hE : finrank ℝ E = 2) {O : Set F}
    (hO : IsOpen O) {x : F} (hx : x ∈ O) :
    ∃ W ∈ 𝓝 x, W ⊆ O ∧ ∀ y ∈ W, ∀ z ∈ W, IsPushedWithin I O y z := by
  -- a copy of the plane around `x` inside `O`
  obtain ⟨e, hes, hemb, hbij, hrange, h0⟩ : ∃ e : Plane → F, ContMDiff (𝓡 2) I ∞ e ∧
      IsOpenEmbedding e ∧ (∀ q, Bijective (mfderiv (𝓡 2) I e q)) ∧ range e ⊆ O ∧ e 0 = x := by
    set c := extChartAt I x with hc
    have htar : IsOpen c.target := isOpen_extChartAt_target x
    let L : Plane ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
    have hopen : IsOpen ((fun q : Plane => L q + c x) ⁻¹' (c.target ∩ c.symm ⁻¹' O)) :=
      (continuousOn_extChartAt_symm x |>.isOpen_inter_preimage htar hO).preimage (by fun_prop)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen 0 ⟨by simp [hc],
      by simp [hc, hx]⟩
    set u := OpenPartialHomeomorph.univBall (0 : Plane) r
    have hu : ∀ q, u q ∈ Metric.ball (0 : Plane) r := fun q => by
      rw [← OpenPartialHomeomorph.univBall_target (0 : Plane) hr]
      exact OpenPartialHomeomorph.map_source _ (by simp)
    have hmem : ∀ q, L (u q) + c x ∈ c.target ∧ c.symm (L (u q) + c x) ∈ O := fun q => hball (hu q)
    have hus : ContDiff ℝ ∞ (u : Plane → Plane) :=
      OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))
    have hsm : ContMDiff (𝓡 2) I ∞ fun q => c.symm (L (u q) + c x) := fun q =>
      ((contMDiffOn_extChartAt_symm x).contMDiffAt (htar.mem_nhds (hmem q).1)).comp q
        ((L.contDiff.comp hus).add contDiff_const).contMDiff.contMDiffAt
    refine ⟨fun q => c.symm (L (u q) + c x), hsm, ?_, fun q => ?_,
      range_subset_iff.2 fun q => (hmem q).2, by simp [u, hc]⟩
    · refine .of_continuous_injective_isOpenMap hsm.continuous (fun p q h => ?_) fun U hU => ?_
      · have h1 := c.symm.injOn (by simpa using (hmem p).1) (by simpa using (hmem q).1) h
        exact u.injOn (by simp [u]) (by simp [u]) (L.injective (add_right_cancel h1))
      · have h1 : IsOpen ((fun q => L q + c x) '' (u '' U)) :=
          (L.toHomeomorph.trans (Homeomorph.addRight (c x))).isOpenMap _
            (u.isOpen_image_of_subset_source hU (by simp [u]))
        rw [show (fun q => c.symm (L (u q) + c x)) '' U =
          c.symm '' ((fun q => L q + c x) '' (u '' U)) by simp only [image_image]]
        have hsub : (fun q => L q + c x) '' (u '' U) ⊆ c.target := by
          rintro - ⟨-, ⟨q, -, rfl⟩, rfl⟩; exact (hmem q).1
        rw [show c.symm '' ((fun q => L q + c x) '' (u '' U)) =
          c.source ∩ c ⁻¹' ((fun q => L q + c x) '' (u '' U)) from
          c.symm_image_eq_source_inter_preimage hsub]
        exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) h1
    · -- a left inverse smooth near the point
      set y := c.symm (L (u q) + c x)
      have hys : y ∈ c.source := c.map_target (hmem q).1
      let g : F → Plane := fun w => u.symm (L.symm (c w - c x))
      have hu' : ContDiffAt ℝ ∞ u.symm (u q) :=
        ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))) _ (hu q)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (hu q))
      have hy : L.symm (c y - c x) = u q := by simp [y, c.right_inv (hmem q).1]
      have hg : MDifferentiableAt I (𝓡 2) g y := by
        refine (ContMDiffAt.comp y (g := u.symm)
            (by rw [hy]; exact hu'.contMDiffAt) ?_).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        exact (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp y
          (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I]))
      have hinj : Injective (mfderiv (𝓡 2) I (fun q => c.symm (L (u q) + c x)) q) := by
        have hcomp := mfderiv_comp q hg (hsm.mdifferentiableAt (by simp))
        rw [show g ∘ (fun q => c.symm (L (u q) + c x)) = id from funext fun p => by
          simp [g, c.right_inv (hmem p).1, u], mfderiv_id] at hcomp
        exact fun a b hab => by
          have := congrArg (mfderiv I (𝓡 2) g y) hab
          simpa [← ContinuousLinearMap.comp_apply, ← hcomp] using
            (congrArg (fun T => T a) hcomp).trans (this.trans (congrArg (fun T => T b) hcomp).symm)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv (𝓡 2) I (fun q => c.symm (L (u q) + c x)) q).toLinearMap)
        (show finrank ℝ Plane = finrank ℝ E by simp [hE])).1 hinj⟩
  let g : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((g.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (g.hasCompactSupport.fderiv ℝ)
  let δ : ℝ := min 1 (1 / (4 * (|C| + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨e '' Metric.ball 0 δ, (hemb.isOpenMap _ Metric.isOpen_ball).mem_nhds
    ⟨0, Metric.mem_ball_self hδ, h0⟩, (image_subset_range _ _).trans hrange, ?_⟩
  rintro - ⟨a, ha, rfl⟩ - ⟨b, hb, rfl⟩
  rw [mem_ball_zero_iff] at ha hb
  let X : Plane → Plane := fun q => g q • (b - a)
  have hX : ContDiff ℝ ∞ X := g.contDiff.smul contDiff_const
  have hsmall : ∀ q, ‖fderiv ℝ X q‖₊ ≤ 1 / 2 := fun q => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const (g.contDiffAt (n := ⊤)
      |>.differentiableAt (by simp)), ContinuousLinearMap.norm_smulRight_apply]
    calc ‖fderiv ℝ g q‖ * ‖b - a‖ ≤ (|C| + 1) * (2 * (1 / (4 * (|C| + 1)))) := by
          refine mul_le_mul ((hC q).trans (by linarith [le_abs_self C])) ?_ (norm_nonneg _)
            (by positivity)
          linarith [norm_sub_le b a, min_le_right (1 : ℝ) (1 / (4 * (|C| + 1)))]
      _ = ((1 / 2 : NNReal) : ℝ) := by push_cast; field_simp; ring
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hfix⟩ := exists_isotopy_of_small hX hsmall
  have hX0 : ∀ q, q ∉ Metric.closedBall (0 : Plane) 2 → X q = 0 := fun q hq => by
    simp [X, g.zero_of_le_dist (x := q) (le_of_lt (not_le.1 (show ¬dist q 0 ≤ g.rOut from hq)))]
  have hTC : ∀ t q, q ∉ Metric.closedBall (0 : Plane) 2 → T t q = q := fun t q hq =>
    hfix t q (hX0 q hq)
  have hUC : ∀ t q, q ∉ Metric.closedBall (0 : Plane) 2 → U t q = q := fun t q hq => by
    conv_lhs => rw [← hTC t q hq, hUT]
  have hcpt := isCompact_closedBall (0 : Plane) 2
  have hext : ∀ {S R : ℝ → Plane → Plane} (t : ℝ) (w : F), (∀ q, S t (R t q) = q) →
      extendById e (S t) (extendById e (R t) w) = w := fun {S R} t w h => by
    by_cases hw : w ∈ range e
    · obtain ⟨q, rfl⟩ := hw
      rw [extendById_apply hemb.injective, extendById_apply hemb.injective, h]
    · simp only [extendById, extend_apply' _ _ _ hw, id]
  have hTs := contMDiff_extendById hes hemb hbij (g := T) hT hcpt hTC
  have hUs := contMDiff_extendById hes hemb hbij (g := U) hU hcpt hUC
  let Φ : ℝ → (F ≃ₘ⟮I, I⟯ F) := fun t =>
    { toFun := extendById e (T t)
      invFun := extendById e (U t)
      left_inv := fun w => hext (S := U) t w (hUT t)
      right_inv := fun w => hext (S := T) t w (hTU t)
      contMDiff_toFun := hTs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hUs.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨Φ, hTs, fun w => ?_, fun t w hw => ?_, ?_⟩
  · show extendById e (T 0) w = w
    by_cases h : w ∈ range e
    · obtain ⟨q, rfl⟩ := h
      rw [extendById_apply hemb.injective, hT0]
    · simp only [extendById, extend_apply' _ _ _ h, id]
  · exact extend_apply' _ _ _ fun h => hw (hrange h)
  · show extendById e (T 1) (e a) = e b
    rw [extendById_apply hemb.injective, hT1]
    simp [X, g.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (ha.le.trans (min_le_left _ _)))]

/-- In a connected open set every point is pushed to every other within the set. -/
theorem isPushedWithin_of_isPreconnected (hE : finrank ℝ E = 2)
    {O : Set F} (hO : IsOpen O) (hc : IsPreconnected O) {x y : F} (hx : x ∈ O) (hy : y ∈ O) :
    IsPushedWithin I O x y := by
  refine hc.induction₂' (fun a b => IsPushedWithin I O a b) (fun a ha => ?_)
    (fun a b c _ _ _ hab hbc => hab.trans hbc) hx hy
  obtain ⟨W, hW, -, hpush⟩ := exists_nhd_isPushedWithin (I := I) hE hO ha
  exact eventually_nhdsWithin_of_eventually_nhds <| mem_of_superset hW fun b hb =>
    ⟨hpush a (mem_of_mem_nhds hW) b hb, hpush b hb a (mem_of_mem_nhds hW)⟩

end Canon.Skein
