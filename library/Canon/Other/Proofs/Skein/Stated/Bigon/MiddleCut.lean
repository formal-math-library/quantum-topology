import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Map
import Canon.Other.Proofs.Manifold.Surface.Cutting
import Canon.Other.Proofs.Skein.Stated.Bigon

/-!
# Cutting the bigon along its middle arc

The vertical diameter joins the two marked points of the bigon. The left and the right half of the
disc are again bigons: the chord at each height is halved, keeping the height.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.Skein.Bigon

open SmoothDisc

lemma mem_marked_iff {z : SmoothDisc} : z ∈ bigon.marked ↔ z.val 1 ^ 2 = 1 := by
  classical
  show z ∈ ({clamp (Canon.planePoint 0 1), clamp (Canon.planePoint 0 (-1))} : Finset SmoothDisc) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton, ← val_injective.eq_iff,
    val_clamp_planePoint (a := 0) (b := 1) (by norm_num),
    val_clamp_planePoint (a := 0) (b := -1) (by norm_num)]
  constructor
  · rintro (h | h) <;> simp [h]
  · intro h
    have h0 : z.val 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [z.sq_add_sq_le, sq_nonneg (z.val 0)])
    exact (sq_eq_one_iff.1 h).imp (fun h1 => plane_ext h0 h1) fun h1 => plane_ext h0 h1

lemma sq_lt_one_of_notMem {z : SmoothDisc} (h : z ∉ bigon.marked) : z.val 1 ^ 2 < 1 :=
  lt_of_le_of_ne (by nlinarith [z.sq_add_sq_le, sq_nonneg (z.val 0)]) fun e => h (mem_marked_iff.2 e)

/-- The side of a half of the bigon: `-1` for the left, `1` for the right. -/
def halfSide : Fin 2 → ℝ := ![-1, 1]

lemma halfSide_sq (k : Fin 2) : halfSide k ^ 2 = 1 := by fin_cases k <;> simp [halfSide]

/-- The plane map onto a half of the bigon, keeping the height. -/
def halfPlane (k : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint ((v 0 + halfSide k * √(1 - v 1 ^ 2)) / 2) (v 1)

lemma width_mem (z : SmoothDisc) :
    -√(1 - z.val 1 ^ 2) ≤ z.val 0 ∧ z.val 0 ≤ √(1 - z.val 1 ^ 2) := by
  refine abs_le.1 (Real.le_sqrt_of_sq_le ?_)
  rw [sq_abs]
  linarith [z.sq_add_sq_le]

lemma norm_halfPlane_le (k : Fin 2) (z : SmoothDisc) : ‖halfPlane k z.val‖ ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := width_mem z
  have h0 : 0 ≤ 1 - z.val 1 ^ 2 := by nlinarith [z.sq_add_sq_le, sq_nonneg (z.val 0)]
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
  simp only [halfPlane, planePoint_zero, planePoint_one]
  fin_cases k <;> simp [halfSide] <;> nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (1 - z.val 1 ^ 2)]

/-- The map of the disc onto a half of it. -/
def halfDisc (k : Fin 2) (z : SmoothDisc) : SmoothDisc := clamp (halfPlane k z.val)

lemma val_halfDisc (k : Fin 2) (z : SmoothDisc) :
    SmoothDisc.val (halfDisc k z) = halfPlane k z.val :=
  val_clamp (norm_halfPlane_le k z)

lemma halfDisc_mem_marked_iff (k : Fin 2) (z : SmoothDisc) :
    halfDisc k z ∈ bigon.marked ↔ z ∈ bigon.marked := by
  rw [mem_marked_iff, mem_marked_iff, val_halfDisc]
  simp [halfPlane]

lemma continuous_halfDisc (k : Fin 2) : Continuous (halfDisc k) := by
  have h₀ : Continuous fun z : SmoothDisc => z.val 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_val
  have h₁ : Continuous fun z : SmoothDisc => z.val 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_val
  exact continuous_clamp.comp (continuous_planePoint
    ((h₀.add (continuous_const.mul (continuous_const.sub (h₁.pow 2)).sqrt)).div_const 2) h₁)

lemma halfDisc_injective (k : Fin 2) : Function.Injective (halfDisc k) := fun z w h => by
  have h' := congrArg SmoothDisc.val h
  rw [val_halfDisc, val_halfDisc] at h'
  have h₁ : SmoothDisc.val z 1 = SmoothDisc.val w 1 := by
    simpa [halfPlane] using congrArg (fun v => v 1) h'
  have h₀ := congrArg (fun v => v 0) h'
  simp only [halfPlane, planePoint_zero, h₁] at h₀
  exact val_injective (plane_ext (by linarith) h₁)

/-- The two halves cover the disc: the left one the points with first coordinate at most zero. -/
lemma exists_halfDisc_eq (w : SmoothDisc) (k : Fin 2) (hk : 0 ≤ halfSide k * w.val 0) :
    ∃ z, halfDisc k z = w := by
  obtain ⟨h₁, h₂⟩ := width_mem w
  have h0 : 0 ≤ 1 - w.val 1 ^ 2 := by nlinarith [w.sq_add_sq_le, sq_nonneg (w.val 0)]
  set u := Canon.planePoint (2 * w.val 0 - halfSide k * √(1 - w.val 1 ^ 2)) (w.val 1)
  have hu : ‖u‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
    simp only [u, planePoint_zero, planePoint_one]
    fin_cases k <;> simp [halfSide] at hk ⊢ <;>
      nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (1 - w.val 1 ^ 2)]
  refine ⟨clamp u, val_injective ?_⟩
  rw [val_halfDisc, val_clamp hu]
  exact plane_ext (by simp [halfPlane, u]) (by simp [halfPlane, u])

lemma contDiffAt_halfPlane {n : ℕ∞ω} (k : Fin 2) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v 1 ^ 2 < 1) : ContDiffAt ℝ n (halfPlane k) v := by
  have h₀ : ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) => v 0) v :=
    (contDiff_piLp_apply 2 (i := 0)).contDiffAt
  have h₁ : ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) => v 1) v :=
    (contDiff_piLp_apply 2 (i := 1)).contDiffAt
  exact contDiffAt_planePoint ((h₀.add (contDiffAt_const.mul
    ((contDiffAt_const.sub (h₁.pow 2)).sqrt (by linarith)))).div_const 2) h₁

lemma det_fderiv_halfPlane (k : Fin 2) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 ^ 2 < 1) :
    0 < LinearMap.det (fderiv ℝ (halfPlane k) v :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hd : DifferentiableAt ℝ (halfPlane k) v :=
    (contDiffAt_halfPlane (n := 1) k hv).differentiableAt one_ne_zero
  have h₁ : ∀ w, fderiv ℝ (halfPlane k) v w 1 = w 1 := fun w => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp v
      hd.hasFDerivAt).unique (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    simpa using DFunLike.congr_fun h w
  have h₀ : fderiv ℝ (halfPlane k) v (Canon.planePoint 1 0) 0 = 1 / 2 := by
    have hline : HasDerivAt (fun t : ℝ => v + t • Canon.planePoint 1 0) (Canon.planePoint 1 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Canon.planePoint 1 0)).const_add v
    have hv' : HasFDerivAt (halfPlane k) (fderiv ℝ (halfPlane k) v)
        (v + (0 : ℝ) • Canon.planePoint 1 0) := by
      simpa using hd.hasFDerivAt
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hv'.comp_hasDerivAt (0 : ℝ) hline)
    refine h.unique ?_
    have e := ((hasDerivAt_id' (0 : ℝ)).const_add (v 0 + halfSide k * √(1 - v 1 ^ 2))).div_const 2
    refine e.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [halfPlane]
    ring
  rw [det_plane]
  simp only [ContinuousLinearMap.coe_coe, h₀, h₁]
  simp

/-- The middle ideal arc of the bigon: the vertical diameter. -/
def middleArc : IdealArc bigon where
  toFun t := clamp (Canon.planePoint 0 (2 * t - 1))
  continuousOn := (continuous_clamp.comp
    (continuous_planePoint continuous_const (by fun_prop))).continuousOn
  zero_mem := mem_marked_iff.2 (by rw [val_clamp_planePoint (by norm_num)]; simp)
  one_mem := mem_marked_iff.2 (by rw [val_clamp_planePoint (by norm_num)]; norm_num)
  injOn s hs t ht h := by
    have e := congrArg (fun z : SmoothDisc => z.val 1) h
    simp only [val_clamp_planePoint (a := 0) (b := 2 * s - 1) (by nlinarith [hs.1, hs.2]),
      val_clamp_planePoint (a := 0) (b := 2 * t - 1) (by nlinarith [ht.1, ht.2]),
      planePoint_one] at e
    linarith
  notMem_marked t ht h := by
    have e := mem_marked_iff.1 h
    rw [val_clamp_planePoint (by nlinarith [ht.1, ht.2]), planePoint_one] at e
    nlinarith [ht.1, ht.2]
  contMDiffOn t ht := by
    refine (SmoothDisc.contMDiffAt_of_plane ?_).contMDiffWithinAt
    refine (contDiffAt_planePoint (f := fun _ : ℝ => (0 : ℝ)) (g := fun t : ℝ => 2 * t - 1)
      contDiffAt_const (by fun_prop)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact val_clamp_planePoint (by nlinarith [hu.1, hu.2])
  immersion t ht := by
    have he : SmoothDisc.val ∘ (fun t : ℝ => clamp (Canon.planePoint 0 (2 * t - 1))) =ᶠ[𝓝 t]
        fun t => (2 * t - 1) • Canon.planePoint 0 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      show SmoothDisc.val (clamp _) = _
      rw [val_clamp_planePoint (by nlinarith [hu.1, hu.2])]
      exact plane_ext (by simp) (by simp)
    have hd : HasDerivAt (fun t : ℝ => (2 * t - 1) • Canon.planePoint 0 1)
        ((2 : ℝ) • Canon.planePoint 0 1) t := by
      simpa using (((hasDerivAt_id' t).const_mul 2).sub_const 1).smul_const (Canon.planePoint 0 1)
    have hd' := hd.congr_of_eventuallyEq he
    intro h
    erw [SmoothDisc.mfderiv_of_plane hd'.differentiableAt, hd'.hasFDerivAt.fderiv] at h
    have h0 : chartJac (clamp (Canon.planePoint 0 (2 * t - 1)))
        ((2 : ℝ) • Canon.planePoint 0 1) = (0 : EuclideanSpace ℝ (Fin 2)) := by
      have e : chartJac (clamp (Canon.planePoint 0 (2 * t - 1)))
          ((1 : ℝ) • (2 : ℝ) • Canon.planePoint 0 1) = (0 : EuclideanSpace ℝ (Fin 2)) := h
      rwa [one_smul] at e
    have := cross_chartJac (clamp (Canon.planePoint 0 (2 * t - 1)))
      ((2 : ℝ) • Canon.planePoint 0 1) (Canon.planePoint 1 0)
    rw [h0] at this
    simp [SmoothDisc.cross] at this
  interior_or_boundary := .inl fun t ht => by
    show clamp (Canon.planePoint 0 (2 * t - 1)) ∈ (𝓡∂ 2).interior SmoothDisc
    refine SmoothDisc.mem_interior_iff.2 ?_
    rw [← sq_lt_one_iff₀ (norm_nonneg _), val_clamp_planePoint (by nlinarith [ht.1, ht.2]),
      norm_sq_plane, planePoint_zero, planePoint_one]
    nlinarith [ht.1, ht.2]

lemma mem_inner_middleArc {z : SmoothDisc} :
    z ∈ middleArc.inner ↔ z.val 0 = 0 ∧ z.val 1 ^ 2 < 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    show (clamp _).val 0 = 0 ∧ (clamp _).val 1 ^ 2 < 1
    rw [val_clamp_planePoint (by nlinarith [ht.1, ht.2])]
    exact ⟨rfl, by simp only [planePoint_one]; nlinarith [ht.1, ht.2]⟩
  · rintro ⟨h₀, h₁⟩
    obtain ⟨ha, hb⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h₁)
    refine ⟨(z.val 1 + 1) / 2, ⟨by linarith, by linarith⟩, val_injective ?_⟩
    show (clamp _).val = z.val
    rw [val_clamp_planePoint (by ring_nf; nlinarith)]
    exact plane_ext (by simp [h₀]) (by simp; ring)

/-- The projection of a bigon onto a half of the bigon. -/
def halfProj (k : Fin 2) (z : bigon.punctured) : bigon.punctured :=
  MarkedSurface.puncturedMap (S := bigon) (T := bigon) (f := halfDisc k)
    (halfDisc_mem_marked_iff k) z

/-- The bigon as two bigons glued along its middle arc: piece `0` goes onto the left half, piece
`1` onto the right half, each chord onto half of the chord at its height.


-/
def middleCut : SurfaceGluing bigon where
  numPieces := 2
  piece _ := bigon
  numCuts := 1
  cutArc _ := middleArc
  cutArc_isInterior _ := middleArc.interior_or_boundary.elim
    (fun h => image_subset_iff.2 h) fun h => by
      have h0 := h (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
      have := SmoothDisc.mem_boundary_iff.1 h0
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        show middleArc.toFun (1 / 2) = clamp (Canon.planePoint 0 (2 * (1 / 2) - 1)) from rfl,
        val_clamp_planePoint (by norm_num), norm_sq_plane] at this
      norm_num at this
  cutArc_disjoint c d h := absurd (Subsingleton.elim c d) h
  proj := halfProj
  proj_contMDiff k := MarkedSurface.contMDiff_puncturedMap (S := bigon) (T := bigon)
      (f := halfDisc k) (halfDisc_mem_marked_iff k) fun z hz =>
    (SmoothDisc.contMDiffAt_of_map (f := halfDisc k) (φ := halfPlane k)
      (Eventually.of_forall (val_halfDisc k))
      (contDiffAt_halfPlane k (sq_lt_one_of_notMem hz))).1
  proj_orientation k := MarkedSurface.isOrientationPreserving_puncturedMap (S := bigon) (T := bigon)
    (f := halfDisc k)
    (halfDisc_mem_marked_iff k)
    (fun z hz => (SmoothDisc.contMDiffAt_of_map (f := halfDisc k) (φ := halfPlane k)
      (Eventually.of_forall (val_halfDisc k))
      (contDiffAt_halfPlane k (sq_lt_one_of_notMem hz))).1)
    fun z hz => (SmoothDisc.preservesOrientation_of_map (f := halfDisc k) (φ := halfPlane k)
      (Eventually.of_forall (val_halfDisc k))
      (contDiffAt_halfPlane k (sq_lt_one_of_notMem hz))).2
      (det_fderiv_halfPlane k (sq_lt_one_of_notMem hz))
  isQuotientMap := by
    have hclosed : IsClosedMap
        fun z : (Σ _ : Fin 2, bigon.punctured) => halfProj z.1 z.2 :=
      fun C hC => by
        rw [show (fun z : (Σ _ : Fin 2, bigon.punctured) => halfProj z.1 z.2) '' C =
            ⋃ k, halfProj k '' ((fun z => ⟨k, z⟩) ⁻¹' C) by
          ext y; simp [Sigma.exists]]
        exact isClosed_iUnion_of_finite fun k =>
          MarkedSurface.isClosedMap_puncturedMap (S := bigon) (T := bigon) (f := halfDisc k)
            (halfDisc_mem_marked_iff k)
            (continuous_halfDisc k) _ (hC.preimage continuous_sigmaMk)
    refine hclosed.isQuotientMap (continuous_sigma fun k =>
      (continuous_halfDisc k).comp continuous_subtype_val |>.subtype_mk _) fun y => ?_
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, 0 ≤ halfSide k * (SmoothDisc.val y.1) 0 := by
      rcases le_total 0 ((SmoothDisc.val y.1) 0) with h | h
      · exact ⟨1, by simpa [halfSide] using h⟩
      · exact ⟨0, by simpa [halfSide] using h⟩
    obtain ⟨z, hz⟩ := exists_halfDisc_eq y.1 k hk
    exact ⟨⟨k, z, fun h => y.2 (hz ▸ (halfDisc_mem_marked_iff k z).2 h)⟩, Subtype.ext hz⟩
  injective_off_cut := by
    rintro ⟨k, z⟩ ⟨l, w⟩ h hc
    have e : @Eq SmoothDisc (halfDisc k z.1) (halfDisc l w.1) := congrArg Subtype.val h
    rcases eq_or_ne k l with rfl | hkl
    · exact congrArg _ (Subtype.ext (halfDisc_injective k e))
    exfalso
    have e' : halfPlane k (SmoothDisc.val z.1) = halfPlane l (SmoothDisc.val w.1) :=
      (val_halfDisc k z.1).symm.trans ((congrArg SmoothDisc.val e).trans (val_halfDisc l w.1))
    have h₀ := congrArg (fun v => v 0) e'
    have h₁ := congrArg (fun v => v 1) e'
    simp only [halfPlane, planePoint_zero, planePoint_one] at h₀ h₁
    refine hc 0 (mem_inner_middleArc.2 ⟨?_, sq_lt_one_of_notMem (halfProj k z).2⟩)
    show SmoothDisc.val (halfDisc k z.1) 0 = 0
    rw [show SmoothDisc.val (halfDisc k z.1) = halfPlane k (SmoothDisc.val z.1) from
      val_halfDisc k z.1]
    simp only [halfPlane, planePoint_zero]
    obtain ⟨hz₁, hz₂⟩ := width_mem z.1
    obtain ⟨hw₁, hw₂⟩ := width_mem w.1
    rw [← h₁] at h₀ hw₁ hw₂
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | (simp [halfSide] at h₀ ⊢; linarith)
  fibre_cut := by
    rintro y ⟨c, hy⟩
    obtain ⟨hy₀, hy₁⟩ := mem_inner_middleArc.1 hy
    have hpre : ∀ k : Fin 2, ∃ z : bigon.punctured, halfProj k z = y := fun k => by
      obtain ⟨z, hz⟩ := exists_halfDisc_eq y.1 k (by rw [hy₀, mul_zero])
      exact ⟨⟨z, fun h => y.2 (hz ▸ (halfDisc_mem_marked_iff k z).2 h)⟩, Subtype.ext hz⟩
    choose p hp using hpre
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Set.ncard_eq_two]
      refine ⟨⟨0, p 0⟩, ⟨1, p 1⟩, fun h => by simpa using congrArg Sigma.fst h, Set.ext ?_⟩
      rintro ⟨k, z⟩
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · intro h
        have hz : z = p k := Subtype.ext (halfDisc_injective k
          (congrArg Subtype.val (h.trans (hp k).symm)))
        subst hz
        fin_cases k <;> simp
      · rintro (h | h) <;> cases h
        exacts [hp 0, hp 1]
    · obtain ⟨k, z⟩ := x
      have e : halfPlane k (SmoothDisc.val z.1) = SmoothDisc.val y.1 :=
        (val_halfDisc k z.1).symm.trans (congrArg SmoothDisc.val (congrArg Subtype.val hx))
      have h₀ : (halfPlane k (SmoothDisc.val z.1)) 0 = 0 := by rw [e]; exact hy₀
      simp only [halfPlane, planePoint_zero] at h₀
      refine SmoothDisc.mem_boundary_iff.2
        ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_)
      have h0 : 0 ≤ 1 - SmoothDisc.val z.1 1 ^ 2 := by linarith [sq_lt_one_of_notMem z.2]
      rw [norm_sq_plane, show SmoothDisc.val z.1 0 =
        -(halfSide k * √(1 - SmoothDisc.val z.1 1 ^ 2)) by linarith, neg_sq, mul_pow,
        halfSide_sq, one_mul, Real.sq_sqrt h0]
      ring

end Canon.Skein.Bigon

end
