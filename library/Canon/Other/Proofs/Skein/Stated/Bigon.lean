import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc
import Canon.Other.Proofs.Manifold.Surface.Marked
import Canon.Other.Proofs.Skein.Stated.Algebra
import Canon.Other.Proofs.QuantumGroup.CoordinateSL2

/-!
# The stated skein algebra of the bigon

The bigon is the closed disc with two marked points, at the top and at the bottom. Its boundary
edges are the left and the right half circle. A sequence of signs on either edge gives a stated
tangle of horizontal arcs, and two families of these are the bases of Costantino and Le.
-/

noncomputable section

open Set Bundle Module
open scoped Manifold ContDiff Topology TensorProduct

namespace Canon

namespace Skein

open SmoothDisc

open Classical in
/-- The bigon: the closed disc with the two marked points `(0,1)` and `(0,-1)`, oriented as a
subset of the plane.


-/
def bigon : MarkedSurface where
  carrier := SmoothDisc
  orientation := SmoothDisc.orientation
  marked := {clamp (Canon.planePoint 0 1), clamp (Canon.planePoint 0 (-1))}

namespace Bigon

lemma val_clamp_planePoint {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    (clamp (Canon.planePoint a b)).val = Canon.planePoint a b :=
  val_clamp ((sq_le_one_iff₀ (norm_nonneg _)).1 (by rw [norm_sq_plane]; simpa using h))

lemma mem_punctured {z : SmoothDisc} (h : (z.val 1) ^ 2 < 1) : z ∈ bigon.punctured := by
  classical
  show z ∉
    (({clamp (Canon.planePoint 0 1), clamp (Canon.planePoint 0 (-1))} : Finset SmoothDisc) :
      Set SmoothDisc)
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff]
  rintro (rfl | rfl) <;> simp [val_clamp_planePoint] at h

lemma sq_point_lt {a b : ℝ} (hb : b ^ 2 < 1) : ((clamp (Canon.planePoint a b)).val 1) ^ 2 < 1 := by
  show ((max 1 ‖Canon.planePoint a b‖)⁻¹ * b) ^ 2 < 1
  have h1 : 0 ≤ (max 1 ‖Canon.planePoint a b‖)⁻¹ := inv_nonneg.2 (le_max_of_le_left zero_le_one)
  have h2 : (max 1 ‖Canon.planePoint a b‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  rw [mul_pow]
  nlinarith [mul_le_of_le_one_left (sq_nonneg b) (pow_le_one₀ (n := 2) h1 h2)]

/-- Half the width of the disc at height `y`. -/
def halfWidth (y : ℝ) : ℝ := √(1 - y ^ 2)

/-- The chord at height `y` in coordinates, from the left edge at time `0` to the right edge at
time `1`. -/
def chordCoord (y t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint ((2 * t - 1) * halfWidth y) y

/-- The chord at height `y` as a path in the disc. -/
def chordPoint (y t : ℝ) : SmoothDisc :=
  clamp (Canon.planePoint ((2 * t - 1) * halfWidth y) y)

/-- The chord at height `y` as a path in the bigon. -/
def chord (y : ℝ) (hy : y ^ 2 < 1) (t : ℝ) : bigon.punctured :=
  ⟨chordPoint y t, mem_punctured (sq_point_lt hy)⟩

variable {y : ℝ} (hy : y ^ 2 < 1)

lemma halfWidth_pos (hy : y ^ 2 < 1) : 0 < halfWidth y := Real.sqrt_pos.2 (by linarith)

lemma sq_halfWidth (hy : y ^ 2 < 1) : halfWidth y ^ 2 = 1 - y ^ 2 :=
  Real.sq_sqrt (by linarith)

include hy in
lemma val_chordPoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (chordPoint y t).val = chordCoord y t := by
  refine val_clamp_planePoint ?_
  rw [mul_pow, sq_halfWidth hy]
  have : (2 * t - 1) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  nlinarith

lemma isInteriorPoint_chord {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (𝓡∂ 2).IsInteriorPoint (chord y hy t) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have h' : ‖(chordPoint y t).val‖ = 1 :=
    (SmoothDisc.mem_boundary_iff (z := chordPoint y t)).1
      ((ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (x := chord y hy t)).1 h)
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_plane,
    val_chordPoint hy (Ioo_subset_Icc_self ht)] at h'
  simp only [chordCoord, planePoint_zero, planePoint_one, mul_pow, sq_halfWidth hy] at h'
  have : (2 * t - 1) ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  nlinarith [mul_pos (sub_pos.2 this) (sub_pos.2 hy)]

lemma endTime_mem (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

lemma sq_sign_endTime (b : Bool) : (2 * endTime b - 1) ^ 2 = 1 := by
  cases b <;> norm_num [endTime]

lemma isBoundaryPoint_chord (b : Bool) : (𝓡∂ 2).IsBoundaryPoint (chord y hy (endTime b)) := by
  refine (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
    (x := chord y hy (endTime b))).2
    ((SmoothDisc.mem_boundary_iff (z := (chordPoint y (endTime b)))).2 ?_)
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_plane,
    val_chordPoint hy (endTime_mem b)]
  simp [chordCoord, mul_pow, sq_sign_endTime, sq_halfWidth hy]

lemma hasDerivAt_chordCoord (t : ℝ) :
    HasDerivAt (chordCoord y) (Canon.planePoint (2 * halfWidth y) 0) t := by
  have h : HasDerivAt (fun t : ℝ => (2 * t - 1) * halfWidth y) (2 * halfWidth y) t := by
    simpa using ((((hasDerivAt_id t).const_mul 2).sub_const 1).mul_const (halfWidth y))
  have : chordCoord y = fun t => ((2 * t - 1) * halfWidth y) • Canon.planePoint 1 0 +
      Canon.planePoint 0 y := by
    funext t; refine plane_ext ?_ ?_ <;> simp [chordCoord]
  rw [this]
  have e : Canon.planePoint (2 * halfWidth y) 0 = (2 * halfWidth y) • Canon.planePoint 1 0 :=
    plane_ext (by simp) (by simp)
  rw [e]
  exact (h.smul_const (Canon.planePoint 1 0)).add_const (Canon.planePoint 0 y)

lemma continuous_chordPoint : Continuous (chordPoint y) :=
  continuous_clamp.comp (continuous_planePoint (by fun_prop) continuous_const)

lemma continuous_chord : Continuous (chord y hy) := (continuous_chordPoint (y := y)).subtype_mk _

lemma extChartAt_comp_chord {t : ℝ} :
    extChartAt (𝓡∂ 2) (chord y hy t) ∘ chord y hy =ᶠ[𝓝[Icc 0 1] t]
      chartFun (chartIndex (chordPoint y t)) ∘ chordCoord y := by
  filter_upwards [nhdsWithin_le_nhds ((continuous_val.comp
      (continuous_chordPoint (y := y))).continuousAt.preimage_mem_nhds
      ((isOpen_chartDomain _).mem_nhds (mem_chartDomain_chartIndex (chordPoint y t)))),
    self_mem_nhdsWithin] with u hu hu'
  exact (coe_extChartAt hu).trans (congrArg _ (val_chordPoint hy hu'))

lemma contMDiffOn_chordFamily {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ s, f s ^ 2 < 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => chord (f p.1) (h p.1) p.2)
      (univ ×ˢ Icc 0 1) := by
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  have hp : Continuous fun p : ℝ × ℝ => chordPoint (f p.1) p.2 :=
    continuous_clamp.comp (continuous_planePoint
      (((continuous_const.mul continuous_snd).sub continuous_const).mul
        (Real.continuous_sqrt.comp
          (continuous_const.sub ((hf.continuous.comp continuous_fst).pow 2))))
      (hf.continuous.comp continuous_fst))
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => chordCoord (f p.1) p.2) (s, t) :=
    contDiffAt_planePoint (((contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const).mul
      ((contDiffAt_const.sub ((hf.contDiffAt.comp _ contDiffAt_fst).pow 2)).sqrt
        (show 1 - f s ^ 2 ≠ 0 by linarith [h s])))
      (hf.contDiffAt.comp _ contDiffAt_fst)
  have hJ : ContDiffAt ℝ ∞ (chartFun (chartIndex (chordPoint (f s) t))) (chordCoord (f s) t) := by
    rw [← val_chordPoint (h s) ht]
    exact contDiffAt_chartFun (mem_chartDomain_chartIndex _)
  have he : extChartAt (𝓡∂ 2) (chord (f s) (h s) t) ∘ (fun p : ℝ × ℝ => chord (f p.1) (h p.1) p.2)
      =ᶠ[𝓝[univ ×ˢ Icc 0 1] (s, t)]
        chartFun (chartIndex (chordPoint (f s) t)) ∘ fun p : ℝ × ℝ => chordCoord (f p.1) p.2 := by
    filter_upwards [nhdsWithin_le_nhds ((continuous_val.comp hp).continuousAt.preimage_mem_nhds
        ((isOpen_chartDomain _).mem_nhds (mem_chartDomain_chartIndex (chordPoint (f s) t)))),
      self_mem_nhdsWithin] with p hp hp'
    exact (coe_extChartAt hp).trans (congrArg _ (val_chordPoint (h p.1) hp'.2))
  refine contMDiffWithinAt_iff_target.2 ⟨(hp.subtype_mk _).continuousWithinAt, ?_⟩
  exact ((hJ.comp (s, t) hc).contMDiffAt |>.contMDiffWithinAt).congr_of_eventuallyEq he
    (he.self_of_nhdsWithin ⟨hs, ht⟩)

/-- The velocity of a chord in the preferred chart. -/
def chordVelocity (y t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  chartJac (chordPoint y t) (Canon.planePoint (2 * halfWidth y) 0)

lemma hasMFDerivWithinAt_chord {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (chord y hy) (Icc 0 1) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (chordVelocity y t)) := by
  refine ⟨(continuous_chord hy).continuousWithinAt, ?_⟩
  have hd := mem_chartDomain_chartIndex (chordPoint y t)
  have hJ : HasFDerivAt (chartFun (chartIndex (chordPoint y t))) (chartJac (chordPoint y t))
      (chordCoord y t) := by
    rw [← val_chordPoint hy ht]
    exact (hasUnitJacobian_chartFun hd).1.hasFDerivAt
  have h := (hJ.comp_hasDerivAt t (hasDerivAt_chordCoord t)).hasDerivWithinAt (s := Icc 0 1)
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, preimage_id, inter_univ,
    Function.comp_id, id_eq]
  exact (h.hasFDerivWithinAt).congr_of_eventuallyEq (extChartAt_comp_chord hy)
    ((extChartAt_comp_chord hy).self_of_nhdsWithin ht)

lemma chartFun_zero_of_right {v : EuclideanSpace ℝ (Fin 2)} :
    chartFun (some 0) v 0 = √(1 - v 1 ^ 2) - v 0 := by
  simp [chartFun, boundaryFold, planeTurn_apply, turnCos, turnSin]

include hy in
lemma chordVelocity_ne (b : Bool) : chordVelocity y (endTime b) 0 ≠ 0 := by
  have hr := halfWidth_pos hy
  set z := (chordPoint y (endTime b))
  have hv : SmoothDisc.val z = chordCoord y (endTime b) := val_chordPoint hy (endTime_mem b)
  have hd : DifferentiableAt ℝ (chartFun (chartIndex z)) (chordCoord y (endTime b)) := by
    rw [← hv]; exact (hasUnitJacobian_chartFun (mem_chartDomain_chartIndex z)).1
  have hc := hd.hasFDerivAt.comp_hasDerivAt (endTime b) (hasDerivAt_chordCoord (endTime b))
  have hJ : chordVelocity y (endTime b) =
      fderiv ℝ (chartFun (chartIndex z)) (chordCoord y (endTime b))
        (Canon.planePoint (2 * halfWidth y) 0) := by
    rw [← hv]; rfl
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (endTime b) hc
  have hn : ¬ ‖SmoothDisc.val z‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_plane, hv]
    simp [chordCoord, mul_pow, sq_sign_endTime, sq_halfWidth hy]
  rw [hJ]
  intro h
  cases b
  · have hi : chartIndex z = some 2 := by
      have h0' : SmoothDisc.val z 0 = -halfWidth y := by
        rw [hv]; simp [chordCoord, endTime]
      unfold chartIndex
      split_ifs with h₁ h₂ h₃ <;> first | rfl | exact absurd h₁ hn | linarith
    have e : ∀ u, chartFun (chartIndex z) (chordCoord y u) 0 =
        √(1 - y ^ 2) + (2 * u - 1) * halfWidth y := fun u => by
      simp [hi, chartFun, boundaryFold, planeTurn_apply, turnCos, turnSin, chordCoord]
    have h1 : HasDerivAt (fun u : ℝ => √(1 - y ^ 2) + (2 * u - 1) * halfWidth y)
        (2 * halfWidth y) (endTime false) := by
      simpa using ((((hasDerivAt_id _).const_mul 2).sub_const 1).mul_const (halfWidth y)).const_add
        (√(1 - y ^ 2))
    have := h0.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall e))
    rw [show (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) _ = (0 : ℝ) from h] at this
    linarith
  · have hi : chartIndex z = some 0 := by
      have h0' : SmoothDisc.val z 0 = halfWidth y := by
        rw [hv]; norm_num [chordCoord, endTime]
      unfold chartIndex
      split_ifs with h₁ h₂ h₃ <;> first | rfl | exact absurd h₁ hn | linarith
    have e : ∀ u, chartFun (chartIndex z) (chordCoord y u) 0 =
        √(1 - y ^ 2) - (2 * u - 1) * halfWidth y := fun u => by
      rw [hi, chartFun_zero_of_right]; simp [chordCoord]
    have h1 : HasDerivAt (fun u : ℝ => √(1 - y ^ 2) - (2 * u - 1) * halfWidth y)
        (-(2 * halfWidth y)) (endTime true) := by
      simpa using ((((hasDerivAt_id _).const_mul 2).sub_const 1).mul_const (halfWidth y)).const_sub
        (√(1 - y ^ 2))
    have := h0.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall e))
    rw [show (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) _ = (0 : ℝ) from h] at this
    linarith

include hy in
lemma chordVelocity_ne_zero (t : ℝ) : chordVelocity y t ≠ 0 := by
  intro h
  have := cross_chartJac (chordPoint y t) (Canon.planePoint (2 * halfWidth y) 0)
    (Canon.planePoint 0 1)
  rw [show chartJac (chordPoint y t) (Canon.planePoint (2 * halfWidth y) 0) = 0 from h] at this
  simp [cross] at this
  linarith [halfWidth_pos hy]

/-- A horizontal arc at height `y` of the disc with vertical framing, climbing linearly in
`F × ℝ` from height `a` over the left edge to height `b` over the right edge. -/
def framedChord (a b t : ℝ) : FramedPoint bigon.punctured :=
  ⟨(chord y hy t, a + t * (b - a)), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩

lemma contMDiffOn_framedChordFamily {f a b : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ s, f s ^ 2 < 1)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun p : ℝ × ℝ => framedChord (h p.1) (a p.1) (b p.1) p.2) (univ ×ˢ Icc 0 1) := by
  have h₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2).tangent ∞
      (fun p : ℝ × ℝ => zeroSection (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡∂ 2) : bigon.punctured → Type _) (chord (f p.1) (h p.1) p.2))
      (univ ×ˢ Icc 0 1) :=
    (contMDiff_zeroSection ℝ _).comp_contMDiffOn (contMDiffOn_chordFamily hf h)
  have h₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent ∞ (fun p : ℝ × ℝ =>
      (⟨a p.1 + p.2 * (b p.1 - a p.1), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro p
    rw [contMDiffAt_totalSpace]
    refine ⟨((ha.comp contDiff_fst).add (contDiff_snd.mul
      ((hb.comp contDiff_fst).sub (ha.comp contDiff_fst)))).contMDiff p, ?_⟩
    simpa [TangentBundle.trivializationAt_apply] using contMDiffAt_const
  exact (contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (h₁.prodMk h₂.contMDiffOn))

lemma contMDiffOn_framedChord (a b : ℝ) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (framedChord hy a b) (Icc 0 1) := by
  have h := contMDiffOn_framedChordFamily (f := fun _ => y) contDiff_const (fun _ => hy)
    (a := fun _ => a) contDiff_const (b := fun _ => b) contDiff_const
  have hg : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => ((0 : ℝ), t)) (Icc 0 1) :=
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
  exact (h.comp hg fun t ht => ⟨mem_univ _, ht⟩).congr fun t _ => rfl

lemma arcVelocity_framedChord {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (fun u => (framedChord hy a b u).proj) t = (chordVelocity y t, b - a) := by
  have hlin : HasDerivAt (fun u : ℝ => a + u * (b - a)) (b - a) t := by
    simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
  have h := (hasMFDerivWithinAt_chord hy ht).prodMk
    (hlin.hasDerivWithinAt (s := Icc 0 1)).hasFDerivWithinAt.hasMFDerivWithinAt
  have hu := (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt (E := ℝ)
  have e : mfderivWithin 𝓘(ℝ) thickeningModel (fun u => (framedChord hy a b u).proj) (Icc 0 1) t =
      _ := h.mfderivWithin hu
  show mfderivWithin 𝓘(ℝ) thickeningModel (fun u => (framedChord hy a b u).proj) (Icc 0 1) t _ = _
  rw [e]
  exact Prod.ext (one_smul ℝ _) (one_smul ℝ _)

/-- The vertical position of the `i`-th of `n` horizontal arcs, counted from the bottom. -/
def arcPos (n : ℕ) (i : Fin n) : ℝ := (2 * (i : ℝ) + 2) / (n + 1) - 1

lemma sq_arcPos_lt (n : ℕ) (i : Fin n) : arcPos n i ^ 2 < 1 := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : 0 < (2 * (i : ℝ) + 2) / (n + 1) := by positivity
  have h2 : (2 * (i : ℝ) + 2) / (n + 1) < 2 := (div_lt_iff₀ hn).2 (by linarith)
  rw [arcPos]; nlinarith

lemma arcPos_injective (n : ℕ) : Function.Injective (arcPos n) := fun i j h => by
  have hn : (0 : ℝ) < n + 1 := by positivity
  simp only [arcPos, sub_left_inj, div_left_inj' hn.ne', add_left_inj, mul_eq_mul_left_iff] at h
  exact Fin.ext (by simpa using h)

/-- The height at the end of an arc which is `k`-th in the order of its edge, for `n` arcs: the
ends on the left get odd and those on the right even numerators. -/
def endHeight (n : ℕ) (k : Fin n) (b : Bool) : ℝ :=
  (2 * (k : ℕ) + 1 + (cond b 1 0 : ℕ) : ℕ) / (2 * n + 1 : ℕ)

lemma endHeight_mem (n : ℕ) (k : Fin n) (b : Bool) : endHeight n k b ∈ Ioo (0 : ℝ) 1 := by
  have h : 2 * (k : ℕ) + 1 + (cond b 1 0 : ℕ) < 2 * n + 1 := by cases b <;> simp <;> omega
  refine ⟨div_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)),
    (div_lt_one (Nat.cast_pos.2 (by omega))).2 (Nat.cast_lt.2 h)⟩

lemma endHeight_injective (n : ℕ) :
    Function.Injective fun p : Fin n × Bool => endHeight n p.1 p.2 := by
  rintro ⟨k, b⟩ ⟨l, c⟩ h
  simp only [endHeight, div_left_inj'
    (Nat.cast_ne_zero.2 (by omega : 2 * n + 1 ≠ 0) : ((2 * n + 1 : ℕ) : ℝ) ≠ 0),
    Nat.cast_inj] at h
  cases b <;> cases c <;> simp [Fin.ext_iff] at h ⊢ <;> omega

/-- The `i`-th horizontal arc, which is `σ i`-th in height on the left and `i`-th on the right. -/
def arcBand (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ → FramedPoint bigon.punctured :=
  framedChord (sq_arcPos_lt n i) (endHeight n (σ i) false) (endHeight n i true)

lemma isTangleBand_framedChord {n : ℕ} {y a b : Fin n → ℝ} (hy : ∀ i, y i ^ 2 < 1)
    (hyi : Function.Injective y) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (hb : ∀ i, b i ∈ Ioo (0 : ℝ) 1)
    (hab : Function.Injective fun p : Fin n × Bool => cond p.2 (b p.1) (a p.1)) :
    IsTangleBand (fun i : Fin 0 => i.elim0) (fun i => framedChord (hy i) (a i) (b i)) where
  loops := (FramedLink.emptyLink thickeningModel (bigon.punctured × ℝ)).isFramedLinkBand
  smooth i := contMDiffOn_framedChord _ _ _
  injective i j s hs t ht h := by
    have hp : (chordPoint (y i) s).val = (chordPoint (y j) t).val :=
      congrArg (fun p : bigon.punctured × ℝ => SmoothDisc.val p.1.1) h
    rw [val_chordPoint (hy i) hs, val_chordPoint (hy j) ht] at hp
    simp only [chordCoord] at hp
    obtain rfl : i = j := hyi (by simpa using congrArg (fun v => v 1) hp)
    refine ⟨rfl, ?_⟩
    have := congrArg (fun v => v 0) hp
    simp only [planePoint_zero, mul_eq_mul_right_iff] at this
    rcases this with h' | h'
    · linarith
    · exact absurd h' (halfWidth_pos (hy i)).ne'
  disjoint i := i.elim0
  loop_height i := i.elim0
  arc_height i t ht := by
    have ha := ha i
    have hb := hb i
    show a i + t * (b i - a i) ∈ _
    constructor <;> rcases ht with ⟨h0, h1⟩ <;>
      nlinarith [mul_nonneg h0 hb.1.le, mul_nonneg (sub_nonneg.2 h1) ha.1.le,
        mul_nonneg h0 (sub_nonneg.2 hb.2.le), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha.2.le),
        ha.1, ha.2, hb.1, hb.2]
  loop_interior i := i.elim0
  arc_interior i t ht := isInteriorPoint_chord (hy i) ht
  end_boundary i b := isBoundaryPoint_chord (hy i) b
  transverse i c := by
    rw [arcVelocity_framedChord _ (endTime_mem c)]
    exact chordVelocity_ne (hy i) c
  independent i t ht := by
    rw [arcVelocity_framedChord _ ht]
    refine LinearIndependent.pair_iff.2 fun s u h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    replace h1 : s • chordVelocity (y i) t + u • (0 : EuclideanSpace ℝ (Fin 2)) = 0 := h1
    replace h2 : s • (b i - a i) + u • (1 : ℝ) = 0 := h2
    rw [smul_zero, add_zero, smul_eq_zero] at h1
    have hs : s = 0 := h1.resolve_right (chordVelocity_ne_zero (hy i) t)
    exact ⟨hs, by simpa [hs] using h2⟩
  vertical i b := ⟨1, one_pos, rfl⟩
  heights_ne := by
    rintro ⟨i, c⟩ ⟨j, d⟩ hne - h
    have e : ∀ k e', (framedChord (hy k) (a k) (b k) (endTime e')).height =
        cond e' (b k) (a k) := fun k e' => by
      cases e' <;> simp [FramedPoint.height, framedChord, endTime]
    exact hne (hab (((e i c).symm.trans h).trans (e j d)))

lemma isTangleBand_arcBand (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsTangleBand (fun i : Fin 0 => i.elim0) (arcBand n σ) :=
  isTangleBand_framedChord (sq_arcPos_lt n) (arcPos_injective n)
    (fun i => endHeight_mem n (σ i) false) (fun i => endHeight_mem n i true) fun p q h => by
      obtain ⟨i, c⟩ := p
      obtain ⟨j, d⟩ := q
      have e := endHeight_injective n (a₁ := (cond c i (σ i), c)) (a₂ := (cond d j (σ j), d))
        (by cases c <;> cases d <;> simpa using h)
      simp only [Prod.mk.injEq] at e
      obtain ⟨e, rfl⟩ := e
      cases c <;> simp_all

/-- The horizontal arcs with signs `η` on the left edge and `μ` on the right edge, listed from
the bottom, where the `i`-th arc is `σ i`-th in height on the left and `i`-th on the right. -/
def horizontalArcs {n : ℕ} (σ : Equiv.Perm (Fin n)) (η μ : Fin n → ℤˣ) :
    StatedTangle bigon.punctured where
  numLoops := 0
  numArcs := n
  loop i := i.elim0
  arc := arcBand n σ
  isTangleBand := isTangleBand_arcBand n σ
  state p := cond p.2 (μ p.1) (η p.1)

/-- Horizontal arcs whose heights increase upwards on both edges. -/
def parallelTangle {n : ℕ} (η μ : Fin n → ℤˣ) : StatedTangle bigon.punctured :=
  horizontalArcs (Equiv.refl _) η μ

/-- Horizontal arcs whose heights increase along the positive orientation of the boundary:
downwards on the left edge, upwards on the right. -/
def orientedTangle {n : ℕ} (η μ : Fin n → ℤˣ) : StatedTangle bigon.punctured :=
  horizontalArcs Fin.revPerm η μ

end Bigon

variable {R : Type*} [CommRing R]

/-- The stated skein algebra of the bigon at a square root `u` of `q`.

-/
abbrev BigonSkeinAlgebra (u : Rˣ) : Type _ := StatedSkeinAlgebra bigon.puncturedOrientation u

namespace BigonSkeinAlgebra

variable (u : Rˣ)

/-- The element of the bigon algebra given by a stated tangle. -/
def tangleClass (α : StatedTangle bigon.punctured) : BigonSkeinAlgebra u :=
  StatedSkeinAlgebra.mk _ u α

/-- The element `α_{ημ}` of the bigon algebra: parallel horizontal arcs with signs `η` on the left
and `μ` on the right, the heights increasing upwards on both edges.


-/
def parallelArcs {n : ℕ} (η μ : Fin n → ℤˣ) : BigonSkeinAlgebra u :=
  tangleClass u (Bigon.parallelTangle η μ)

/-- The element `β_{ημ}` of the bigon algebra: parallel horizontal arcs with signs `η` on the left
and `μ` on the right, the heights increasing along the positive orientation of the boundary, so
upwards on the right edge and downwards on the left edge. On either edge the signs are listed in
increasing height, so `η` from the top of the bigon and `μ` from the bottom. -/
def orientedArcs {n : ℕ} (η μ : Fin n → ℤˣ) : BigonSkeinAlgebra u :=
  tangleClass u (Bigon.orientedTangle (η ∘ Fin.rev) μ)

/-- The generator `α_{νμ}`: one arc with sign `ν` on the left and `μ` on the right.

-/
def arc (ν μ : ℤˣ) : BigonSkeinAlgebra u := parallelArcs u (fun _ : Fin 1 => ν) fun _ => μ

/-- The geometric basis `B(B, o+)` of the bigon algebra, as a set: the elements `β_{ημ}` whose
signs increase with height on both edges.


-/
def orientedBasis : Set (BigonSkeinAlgebra u) :=
  {x | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Monotone η ∧ Monotone μ ∧ x = orientedArcs u η μ}

/-- The basis `B_can` of Costantino and Le, as a set: the elements `α_{ημ}` with `η` decreasing
and `μ` increasing.


-/
def canonicalBasis : Set (BigonSkeinAlgebra u) :=
  {x | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ x = parallelArcs u η μ}

variable {u}

/-- The matrix `(a b; c d)` of generators of `O_q(SL(2))` with rows and columns indexed by signs,
`+` first: its entry in row `ν` and column `μ` is the value that the identification with the bigon
algebra takes on `α_{νμ}`.

-/
def standardEntry (q : Rˣ) (ν μ : ℤˣ) : CoordinateSL2 q :=
  if ν = 1 then if μ = 1 then CoordinateSL2.gen .a else CoordinateSL2.gen .b
  else if μ = 1 then CoordinateSL2.gen .c else CoordinateSL2.gen .d

end BigonSkeinAlgebra

end Skein

end Canon

end
