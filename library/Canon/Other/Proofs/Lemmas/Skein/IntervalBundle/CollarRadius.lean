import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChangeBasic
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscResolution
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# A circle around a compact part of a window

The radii of the circles of a window at which a link is tangent to the cylinder or crosses itself
form a closed null set. So a compact part of a window lies inside a circle, which may be taken as
the unit circle of a scaled window, near which the link runs monotonely and has no crossing.
-/

noncomputable section

open Set Filter Function Bundle Topology Module MeasureTheory
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A window scaled so that the circle of radius `c` becomes the unit circle. -/
theorem exists_scaled (W : FibreWindow I o p) {c : ℝ} (hc : 0 < c) :
    ∃ V : FibreWindow I o p, range V.base = range W.base ∧
      (∀ (z : ℝ × ℝ) a, (W.base z ∈ V.closedDisc a ↔ z.1 ^ 2 + z.2 ^ 2 ≤ (c * a) ^ 2) ∧
        (W.base z ∈ V.openDisc a ↔ z.1 ^ 2 + z.2 ^ 2 < (c * a) ^ 2)) ∧
      ∀ (L : FramedLink J M) i t, p (L.curve i t) ∈ range W.base →
        axisDistSq (W.coord L i t) = c ^ 2 * axisDistSq (V.coord L i t) := by
  have hd : ∀ z, fderiv ℝ (fun z : ℝ × ℝ => c • z) z = c • ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    fun z => ((hasFDerivAt_id z).const_smul c).fderiv
  obtain ⟨V, hb, hs⟩ := W.exists_reparam (P := fun z : ℝ × ℝ => c • z) (h := fun _ => 0) (κ := 1)
    (contDiff_id.const_smul c) (smul_right_injective _ hc.ne') (fun z => by
      rw [hd]; exact smul_right_injective (ℝ × ℝ) hc.ne')
    (by simp [hd, hc]) contDiff_const one_pos
  have hrange : range V.base = range W.base := by
    rw [hb]
    exact Function.Surjective.range_comp (fun z => ⟨c⁻¹ • z, smul_inv_smul₀ hc.ne' z⟩) _
  have hsq : ∀ x : ℝ × ℝ, (c • x).1 ^ 2 + (c • x).2 ^ 2 = c ^ 2 * (x.1 ^ 2 + x.2 ^ 2) := fun x => by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have himg : ∀ (S : Set (ℝ × ℝ)) z, W.base z ∈ V.base '' S ↔ c⁻¹ • z ∈ S := fun S z => by
    rw [hb, image_comp, W.isSurfaceWindow.2.1.mem_set_image]
    exact ⟨fun ⟨x, hx, e⟩ => by rw [← e]; simpa [smul_smul, hc.ne'] using hx,
      fun h => ⟨_, h, smul_inv_smul₀ hc.ne' z⟩⟩
  refine ⟨V, hrange, fun z a => ?_, fun L i t h => ?_⟩
  · have e := hsq (c⁻¹ • z)
    rw [smul_inv_smul₀ hc.ne'] at e
    rw [closedDisc, openDisc, himg, himg, mem_ofPred_eq, mem_ofPred_eq, e, mul_pow]
    exact ⟨(mul_le_mul_iff_right₀ (by positivity)).symm,
      (mul_lt_mul_iff_right₀ (by positivity)).symm⟩
  · have e : W.coord L i t = verticalShear (fun z => c • z) (fun _ => 0) 1 (V.coord L i t) :=
      W.isPositiveEmbedding.1.injective <| by
        rw [W.space_coord L h, ← Function.comp_apply (f := W.space), ← hs,
          V.space_coord L (hrange.symm.subset h)]
    rw [e]
    simp only [axisDistSq, verticalShear, planeProj, Prod.smul_mk, smul_eq_mul, Matrix.cons_val,
      PiLp.toLp_apply]
    ring

variable [T2Space F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The squared radii up to a bound at which a link is tangent to a cylinder or crosses itself
form a closed null set. -/
theorem exists_singular_radii (W : FibreWindow I o p) (hp : Continuous p) {L : FramedLink J M}
    (hfin : (L.shadowCrossings p).Finite) (b : ℝ) :
    ∃ B : Set ℝ, IsClosed B ∧ volume B = 0 ∧
      (∀ i t, L.curve i t ∈ W.tube b →
        deriv (fun u => axisDistSq (W.coord L i u)) t = 0 → axisDistSq (W.coord L i t) ∈ B) ∧
      ∀ z : ℝ × ℝ, W.base z ∈ L.shadowCrossings p → z.1 ^ 2 + z.2 ^ 2 ∈ B := by
  set g : Fin L.numComponents → ℝ → ℝ := fun i u => axisDistSq (W.coord L i u)
  have hmem : ∀ i t, L.curve i t ∈ W.tube b → p (L.curve i t) ∈ range W.base := fun i t h =>
    W.proj_mem_range_of_mem_tube h
  have hg : ∀ i t, p (L.curve i t) ∈ range W.base → ContDiffAt ℝ ∞ (g i) t := fun i t h =>
    contDiff_axisDistSq.contDiffAt.comp t (W.contDiffAt_coord L h)
  set C : Fin L.numComponents → Set ℝ := fun i =>
    {t | t ∈ Icc (0 : ℝ) 1 ∧ L.curve i t ∈ W.tube b ∧ deriv (g i) t = 0}
  have hcI : ∀ i, IsCompact (Icc (0 : ℝ) 1 ∩ L.curve i ⁻¹' W.tube b) := fun i =>
    isCompact_Icc.inter_right ((W.isClosed_tube hp b).preimage (L.continuous_curve i))
  have hC : ∀ i, IsCompact (C i) := fun i => by
    refine (hcI i).of_isClosed_subset ?_ fun t ht => ⟨ht.1, ht.2.1⟩
    have hco : ContinuousOn (deriv (g i)) (Icc (0 : ℝ) 1 ∩ L.curve i ⁻¹' W.tube b) := fun t ht =>
      ((hg i t (hmem i t ht.2)).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
    have he : C i = (Icc (0 : ℝ) 1 ∩ L.curve i ⁻¹' W.tube b) ∩ deriv (g i) ⁻¹' {0} := by
      ext t; simp [C, and_assoc]
    rw [he]
    exact hco.preimage_isClosed_of_isClosed (hcI i).isClosed isClosed_singleton
  set P : Set ℝ := (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) '' (W.base ⁻¹' L.shadowCrossings p)
  have hP : P.Finite := (hfin.preimage W.isSurfaceWindow.2.1.injOn).image _
  refine ⟨(⋃ i, g i '' C i) ∪ P, (isClosed_iUnion_of_finite fun i => ?_).union hP.isClosed,
    measure_union_null (measure_iUnion_null fun i => ?_) (hP.measure_zero _),
    fun i t ht h0 => .inl ?_, fun z hz => .inr ⟨z, hz, rfl⟩⟩
  · exact ((hC i).image_of_continuousOn fun t ht =>
      (hg i t (hmem i t ht.2.1)).continuousAt.continuousWithinAt).isClosed
  · refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume) (f' := fun _ => 0)
      (fun t ht => ?_) fun t _ => LinearMap.det_zero.trans (by simp)
    have h := ((hg i t (hmem i t ht.2.1)).differentiableAt (by simp)).hasDerivAt
    rw [ht.2.2] at h
    exact h.hasFDerivAt.hasFDerivWithinAt.congr_fderiv (by ext; simp)
  · have hcur : L.curve i (Int.fract t) = L.curve i t := by
      rw [← Int.self_sub_floor]
      simpa using (L.periodic_curve i).sub_int_mul_eq (x := t) ⌊t⌋
    have hgp : (fun u => g i (u - ⌊t⌋)) = g i := funext fun u => by
      simp only [g, coord]
      rw [show L.curve i (u - ⌊t⌋) = L.curve i u by
        simpa using (L.periodic_curve i).sub_int_mul_eq (x := u) ⌊t⌋]
    refine mem_iUnion.2 ⟨i, Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      hcur ▸ ht, ?_⟩, congrFun hgp t⟩
    rw [Int.fract, ← deriv_comp_sub_const, hgp]
    exact h0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A link is monotone in an annulus whose squared radii avoid its singular ones. -/
lemma isCollared_of_notMem (W : FibreWindow I o p) {V : FibreWindow I o p}
    {L : FramedLink J M} {S : Set ℝ} {b c r : ℝ} (hV : range V.base = range W.base)
    (hdisc : ∀ (z : ℝ × ℝ) a, W.base z ∈ V.closedDisc a ↔ z.1 ^ 2 + z.2 ^ 2 ≤ (c * a) ^ 2)
    (hdist : ∀ i t, p (L.curve i t) ∈ range W.base →
      axisDistSq (W.coord L i t) = c ^ 2 * axisDistSq (V.coord L i t))
    (hS : ∀ i t, L.curve i t ∈ W.tube b →
      deriv (fun u => axisDistSq (W.coord L i u)) t = 0 → axisDistSq (W.coord L i t) ∈ S)
    (hcb : c ^ 2 ≤ b ^ 2) (hfree : ∀ a ∈ Icc ((c * r) ^ 2) (c ^ 2), a ∉ S) :
    V.IsCollared r L := by
  intro i t ht htr h0
  have hr : p (L.curve i t) ∈ range W.base := hV.subset (V.proj_mem_range_of_mem_tube ht)
  have hq : p (L.curve i t) = W.base (planeProj (W.coord L i t)) := by
    conv_lhs => rw [← W.space_coord L hr]
    exact W.proj_space _
  rw [V.tube_eq_preimage, mem_preimage, hq, hdisc] at ht htr
  rw [mul_one] at ht
  have hb : L.curve i t ∈ W.tube b := by
    rw [W.tube_eq_preimage, mem_preimage, hq]
    exact ⟨_, ht.trans hcb, rfl⟩
  refine hfree _ ⟨(not_le.1 htr).le, ht⟩ (hS i t hb ?_)
  have hev : (fun u => axisDistSq (W.coord L i u)) =ᶠ[𝓝 t]
      fun u => c ^ 2 * axisDistSq (V.coord L i u) := by
    filter_upwards [(L.continuous_curve i).continuousAt.eventually_mem
      (W.isPositiveEmbedding.1.isOpen_range.mem_nhds (W.range_space.symm.subset hr))] with u hu
    exact hdist i u (W.range_space.subset hu)
  rw [hev.deriv_eq, deriv_const_mul_field, h0, mul_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A compact part of a window lies in the smaller disc of a scaled window in whose annulus a
given link runs monotonely and has no crossing. -/
theorem exists_collared_window (W : FibreWindow I o p) (hp : Continuous p) {K : Set F}
    (hK : IsCompact K) (hKW : K ⊆ range W.base) (hopen : IsOpenEmbedding W.base)
    {L : FramedLink J M} (hfin : (L.shadowCrossings p).Finite) :
    ∃ (V : FibreWindow I o p) (r : ℝ), range V.base = range W.base ∧ 0 < r ∧ r ^ 2 < 1 ∧
      K ⊆ V.openDisc r ∧ V.IsCollared r L ∧
      ∀ x ∈ L.shadowCrossings p, x ∈ V.closedDisc 1 → x ∈ V.openDisc r := by
  -- a disc around the compact part
  have hK' : IsCompact (W.base ⁻¹' K) :=
    hopen.isInducing.isCompact_preimage' hK hKW
  obtain ⟨Q, hQ⟩ := hK'.exists_bound_of_continuousOn (f := fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2)
    (by fun_prop)
  set b := Real.sqrt (|Q| + 2)
  have hb : b ^ 2 = |Q| + 2 := Real.sq_sqrt (by positivity)
  obtain ⟨B, hB, hB0, hBd, hBx⟩ := W.exists_singular_radii hp hfin b
  -- an interval of good radii
  obtain ⟨u, hu, huB⟩ : ∃ u ∈ Ioo (|Q| + 1) (|Q| + 2), u ∉ B := by
    by_contra h
    push Not at h
    have h0 := measure_mono_null (fun x hx => h x hx) hB0
    rw [Real.volume_Ioo] at h0
    norm_num at h0
  obtain ⟨v, huv, hv⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (nhdsWithin_le_nhds
    ((hB.isOpen_compl.inter isOpen_Ioo).mem_nhds (x := u) ⟨huB, hu⟩))
  have huv' : u < v := huv
  have hu0 : 0 < u := by linarith [hu.1, abs_nonneg Q]
  have hv0 : 0 < v := hu0.trans huv'
  have hvQ : v ∈ Ioo (|Q| + 1) (|Q| + 2) := (hv ⟨huv'.le, le_rfl⟩).2
  obtain ⟨V, hV, hdisc, hdist⟩ := W.exists_scaled (Real.sqrt_pos.2 hv0)
  set r := Real.sqrt (u / v)
  have hr2 : r ^ 2 = u / v := Real.sq_sqrt (by positivity)
  have hv2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0.le
  have hvr : (Real.sqrt v * r) ^ 2 = u := by
    rw [mul_pow, hv2, hr2]; field_simp
  refine ⟨V, r, hV, Real.sqrt_pos.2 (by positivity), by rw [hr2, div_lt_one hv0]; exact huv',
    fun x hx => ?_, ?_, fun x hx h1 => ?_⟩
  · obtain ⟨z, rfl⟩ := hKW hx
    rw [(hdisc z r).2, hvr]
    have := hQ z hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    linarith [le_abs_self Q, hu.1]
  · exact isCollared_of_notMem W hV (fun z a => (hdisc z a).1) (hdist L) hBd
      (by rw [hv2, hb]; exact hvQ.2.le) fun a ha h => (hv (by rw [hvr, hv2] at ha; exact ha)).1 h
  · obtain ⟨z, rfl⟩ := hV.subset (closedDisc_subset_range V 1 h1)
    rw [(hdisc z 1).1, mul_one, hv2] at h1
    rw [(hdisc z r).2, hvr]
    exact not_le.1 fun hle => (hv ⟨hle, h1⟩).1 (hBx z hx)

end FibreWindow

end Canon

end
