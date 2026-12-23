import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SqueezeMaps
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.NormalForm
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegionClass
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Rescale

/-!
# Graphs in normal form with framing vectors of unit length

A graph in normal form runs straight along the middle parts of the slabs with some positive or
negative multiple of the transverse coordinate vector as framing. Scaling the framing vectors by
factors read off from the framing itself makes the multiples `1` or `-1` over a window of each
slab. Only the points and framings matter, so one choice serves every colouring of a shape, and
the scaling keeps the class in every open piece that contains the graph.

## Main definitions

* `Canon.Skein.GraphModel.IsUnitFramed`
* `Canon.Skein.GraphModel.unitFactor`: the factor of a framed point.

## Main statements

* `Canon.Skein.GraphModel.IsNormalForm.isUnitFramed_rescale`
* `Canon.RibbonSkeinModule.classIn_eq_classIn_rescale`
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

namespace EmbeddedRibbonGraph

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A positive smooth function of the framed points of a graph gives factors for its framings. -/
lemma isScaling_comp_band (T : EmbeddedRibbonGraph κ Coupon I M) {g : TangentBundle I M → ℝ}
    (hg : ∀ a, ∀ t ∈ T.domain a, ContMDiffAt I.tangent 𝓘(ℝ) ∞ g (T.band a t))
    (hpos : ∀ a, ∀ t ∈ T.domain a, 0 < g (T.band a t)) :
    T.IsScaling fun a t => g (T.band a t) := by
  refine ⟨fun a t ht => contMDiffWithinAt_iff_contDiffWithinAt.1 ?_,
    fun i t => congrArg g (T.isFramedLinkBand.periodic i t), hpos⟩
  refine (hg a t ht).comp_contMDiffWithinAt t ?_
  rcases a with i | i
  exacts [(T.isFramedLinkBand.smooth i t).contMDiffWithinAt, T.smooth_edge i t ht]

end EmbeddedRibbonGraph

namespace Skein.GraphModel

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

variable (Γ : GraphModel o)

/-- A graph in normal form is unit framed when over the windows `|p 0| ≤ 3/2 + 1/30` of the slabs
each framing vector is the transverse coordinate vector or its opposite, on the side given by
the direction of the strand along the slab. -/
structure IsUnitFramed (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) (n : Γ.Edge → ℕ) (ρ : ℝ) :
    Prop where
  isNormalForm : Γ.IsNormalForm T n ρ
  exists_band : ∀ e a, ∀ s ∈ T.domain a, ∀ q ∈ closedSlab, |q 0| ≤ 3 / 2 + 1 / 30 →
    T.curve a s = Γ.tube e q → ∃ v ε : ℝ, |ε| = 1 ∧ 0 < v * ε ∧
      T.velocity a s = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q (v • EuclideanSpace.single 0 1) ∧
      (T.band a s).2 = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q (ε • EuclideanSpace.single 1 1)

/-- The cut-off to the window of a slab: one for `|p 0| ≤ 23/15` and `|p 1|, |p 2| ≤ 1/2`, zero
unless `|p 0| < 8/5` and `|p 1|, |p 2| < 3/4`. -/
def windowCutoff (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  evenCutoff (23 / 15) (8 / 5) (p 0) * evenCutoff (1 / 2) (3 / 4) (p 1) *
    evenCutoff (1 / 2) (3 / 4) (p 2)

/-- The cut-off takes values from zero to one. -/
lemma windowCutoff_mem (p : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ windowCutoff p ∧ windowCutoff p ≤ 1 := by
  obtain ⟨h0, h0'⟩ := evenCutoff_mem (23 / 15) (8 / 5) (p 0)
  obtain ⟨h1, h1'⟩ := evenCutoff_mem (1 / 2) (3 / 4) (p 1)
  obtain ⟨h2, h2'⟩ := evenCutoff_mem (1 / 2) (3 / 4) (p 2)
  exact ⟨mul_nonneg (mul_nonneg h0 h1) h2, mul_le_one₀ (mul_le_one₀ h0' h1 h1') h2 h2'⟩

/-- Where the cut-off does not vanish. -/
lemma windowCutoff_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (h : windowCutoff p ≠ 0) :
    |p 0| ≤ 8 / 5 ∧ |p 1| ≤ 3 / 4 ∧ |p 2| ≤ 3 / 4 := by
  simp only [windowCutoff, mul_ne_zero_iff] at h
  exact ⟨le_of_not_ge fun hle => h.1.1 (evenCutoff_of_le_abs (by norm_num) (by norm_num) hle),
    le_of_not_ge fun hle => h.1.2 (evenCutoff_of_le_abs (by norm_num) (by norm_num) hle),
    le_of_not_ge fun hle => h.2 (evenCutoff_of_le_abs (by norm_num) (by norm_num) hle)⟩

/-- The excess of the squared transverse component of a framed point over one, cut off to the
window of the slab of `e`. -/
def frameExcess (e : Γ.Edge) : TangentBundle (𝓡 3) M → ℝ :=
  (TotalSpace.proj ⁻¹' range (Γ.tube e)).indicator fun b =>
    windowCutoff (invFun (Γ.tube e) b.proj) *
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
        (tangentMap (𝓡 3) (𝓡 3) (invFun (Γ.tube e)) b).2 ^ 2 - 1)

/-- The factor that brings the framing vector of a point over the windows to unit length: the
inverse square root of one plus the excesses. -/
def unitFactor (b : TangentBundle (𝓡 3) M) : ℝ :=
  (Real.sqrt (1 + ∑ e, Γ.frameExcess e b))⁻¹

variable {Γ}

/-- The excess at a framed point given in the coordinates of the slab. -/
lemma frameExcess_tube (e : Γ.Edge) {b : TangentBundle (𝓡 3) M} {q w : EuclideanSpace ℝ (Fin 3)}
    (hb : b.proj = Γ.tube e q) (hw : b.2 = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q w) :
    Γ.frameExcess e b = windowCutoff q * (w 1 ^ 2 - 1) := by
  have hφ := Γ.isPositiveEmbedding_tube e
  obtain ⟨x, u⟩ := b
  obtain rfl : x = Γ.tube e q := hb
  obtain rfl : u = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q w := hw
  have hinv := leftInverse_invFun hφ.1.injective
  have hd := mfderiv_comp q ((contMDiffAt_invFun hφ.2.1 hφ.1
    (hφ.bijective_mfderiv q)).mdifferentiableAt (by simp)) (hφ.2.1.mdifferentiable (by simp) q)
  rw [hinv.comp_eq_id, mfderiv_id] at hd
  rw [frameExcess, indicator_of_mem (by exact mem_range_self q)]
  show windowCutoff (invFun (Γ.tube e) (Γ.tube e q)) *
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
      (mfderiv (𝓡 3) (𝓡 3) (invFun (Γ.tube e)) (Γ.tube e q)
        (mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q w)) ^ 2 - 1) = _
  rw [hinv q]
  congr 3
  exact (DFunLike.congr_fun hd w).symm ▸ rfl

/-- The excess vanishes away from the compact window of its slab. -/
lemma frameExcess_eq_zero (e : Γ.Edge) {b : TangentBundle (𝓡 3) M}
    (hb : b.proj ∉ Γ.tube e '' {p | |p 0| ≤ 8 / 5 ∧ |p 1| ≤ 3 / 4 ∧ |p 2| ≤ 3 / 4}) :
    Γ.frameExcess e b = 0 := by
  by_contra h
  obtain ⟨hm, h0⟩ := indicator_apply_ne_zero.1 h
  exact hb ⟨_, windowCutoff_ne_zero (left_ne_zero_of_mul h0), invFun_eq hm⟩

/-- The cut-off excess in the coordinates of the slab is smooth. -/
lemma contMDiff_windowExcess :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ) ∞ fun z : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
      windowCutoff z.proj * (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) z.2 ^ 2 - 1) := by
  have h0 : ContMDiff (𝓡 3).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun z : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => z.proj :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 3) : EuclideanSpace ℝ (Fin 3) → Type _)
  have h1 := contMDiff_snd_tangentBundle_modelSpace (𝕜 := ℝ) (n := ∞)
    (EuclideanSpace ℝ (Fin 3)) (𝓡 3)
  have hcoord : ∀ k : Fin 3, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff
  have hw : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ windowCutoff :=
    ((((contDiff_evenCutoff _ _).comp (hcoord 0).contDiff).mul
      ((contDiff_evenCutoff _ _).comp (hcoord 1).contDiff)).mul
      ((contDiff_evenCutoff _ _).comp (hcoord 2).contDiff)).contMDiff
  exact (hw.comp h0).mul
    ((((hcoord 1).comp h1).pow 2).sub contMDiff_const)

/-- The excess is smooth. -/
lemma contMDiff_frameExcess [T2Space M] (e : Γ.Edge) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ) ∞ (Γ.frameExcess e) := by
  have hφ := Γ.isPositiveEmbedding_tube e
  have hR : IsOpen (range (Γ.tube e)) := hφ.1.isOpen_range
  have hinv : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFun (Γ.tube e)) (range (Γ.tube e)) := by
    rintro _ ⟨q, rfl⟩
    exact (contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv q)).contMDiffWithinAt
  have hc :=
    FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
  have hP : IsOpen (TotalSpace.proj ⁻¹' range (Γ.tube e) : Set (TangentBundle (𝓡 3) M)) :=
    hR.preimage hc
  have ht : ContMDiffOn (𝓡 3).tangent (𝓡 3).tangent ∞
      (tangentMap (𝓡 3) (𝓡 3) (invFun (Γ.tube e))) (TotalSpace.proj ⁻¹' range (Γ.tube e)) :=
    (hinv.contMDiffOn_tangentMapWithin le_rfl hR.uniqueMDiffOn).congr fun p hp =>
      (tangentMapWithin_eq_tangentMap (hR.uniqueMDiffWithinAt hp)
        (((hinv p.proj hp).contMDiffAt (hR.mem_nhds hp)).mdifferentiableAt (by simp))).symm
  intro b
  by_cases hb : b.proj ∈ range (Γ.tube e)
  · refine ((contMDiff_windowExcess.comp_contMDiffOn ht).contMDiffAt
      (hP.mem_nhds hb)).congr_of_eventuallyEq ?_
    exact eventually_of_mem (hP.mem_nhds hb) fun z hz => indicator_of_mem hz _
  · have hK : IsCompact closedSlab := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
        (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 3)).subset fun p hp => ?_)
      · simp only [closedSlab, Set.ofPred_and]
        exact (isClosed_le (by fun_prop) continuous_const).inter
          ((isClosed_le (by fun_prop) continuous_const).inter
            (isClosed_le (by fun_prop) continuous_const))
      · obtain ⟨h0, h1, h2⟩ := hp
        have h : ‖p‖ ^ 2 ≤ 3 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs]
          nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
        simpa using abs_le_of_sq_le_sq h (by norm_num)
    refine contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
      (((hK.image hφ.1.continuous).isClosed.isOpen_compl.preimage hc).mem_nhds
        fun h => hb (image_subset_range _ _ h))
      fun z hz => frameExcess_eq_zero e fun ⟨p, hp, hpz⟩ => hz
        ⟨p, ⟨hp.1.trans (by norm_num), hp.2.1.trans (by norm_num),
          hp.2.2.trans (by norm_num)⟩, hpz⟩)

/-- Over the slab of `e` the sum of the excesses is that of `e`. -/
lemma sum_frameExcess_eq (e : Γ.Edge) {b : TangentBundle (𝓡 3) M}
    (hb : b.proj ∈ Γ.tube e '' closedSlab) :
    ∑ e', Γ.frameExcess e' b = Γ.frameExcess e b := by
  refine Finset.sum_eq_single e (fun e' _ hne => frameExcess_eq_zero e' ?_) (by simp)
  rintro ⟨p, ⟨h0, h1, h2⟩, hp⟩
  exact (Γ.disjoint_tube e' e hne).notMem_of_mem_left
    ⟨p, ⟨h0.trans (by norm_num), h1.trans (by norm_num), h2.trans (by norm_num)⟩, hp⟩ hb

variable {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M} {n : Γ.Edge → ℕ} {ρ : ℝ}

/-- The framings of a graph in normal form have positive excess over minus one. -/
lemma IsNormalForm.one_add_sum_frameExcess_pos (h : Γ.IsNormalForm T n ρ) (a : T.Strand) {s : ℝ}
    (hs : s ∈ T.domain a) : 0 < 1 + ∑ e, Γ.frameExcess e (T.band a s) := by
  by_cases h' : ∀ e, Γ.frameExcess e (T.band a s) = 0
  · simp [h']
  push Not at h'
  obtain ⟨e, he⟩ := h'
  obtain ⟨q, hq, hqs⟩ : (T.band a s).proj ∈
      Γ.tube e '' {p | |p 0| ≤ 8 / 5 ∧ |p 1| ≤ 3 / 4 ∧ |p 2| ≤ 3 / 4} :=
    not_not.1 fun hn => he (frameExcess_eq_zero e hn)
  have hq' : q ∈ closedSlab :=
    ⟨hq.1.trans (by norm_num), hq.2.1.trans (by norm_num), hq.2.2.trans (by norm_num)⟩
  obtain ⟨-, -, v, b, hvb, -, hb⟩ := (h.isStraightOver e).exists_place a s hs q hq'
    (abs_le.1 (hq.1.trans (by norm_num))) hqs.symm
  rw [sum_frameExcess_eq e ⟨q, hq', hqs⟩,
    frameExcess_tube e (w := b • EuclideanSpace.single 1 1) hqs.symm hb]
  obtain ⟨hc0, hc1⟩ := windowCutoff_mem q
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero (right_ne_zero_of_mul hvb.ne')
  have he1 : (b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = b := by simp
  rw [he1]
  rcases hc0.eq_or_lt with h0 | h0
  · simp [← h0]
  · nlinarith [mul_pos h0 hb2]

/-- The unit factors are factors for the framings of a graph in normal form. -/
lemma IsNormalForm.isScaling_unitFactor [T2Space M] (h : Γ.IsNormalForm T n ρ) :
    T.IsScaling fun a s => Γ.unitFactor (T.band a s) := by
  refine T.isScaling_comp_band (fun a s hs => ?_) fun a s hs =>
    inv_pos.2 (Real.sqrt_pos.2 (h.one_add_sum_frameExcess_pos a hs))
  have hsum : ContMDiff (𝓡 3).tangent 𝓘(ℝ) ∞ fun b => 1 + ∑ e, Γ.frameExcess e b :=
    contMDiff_const.add (contMDiff_finsetSum fun e _ => contMDiff_frameExcess e)
  have hpos := h.one_add_sum_frameExcess_pos a hs
  exact ContMDiffAt.comp (f := fun b => 1 + ∑ e, Γ.frameExcess e b)
    (g := fun y : ℝ => (Real.sqrt y)⁻¹) (T.band a s)
    ((Real.contDiffAt_sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').contMDiffAt (hsum _)

/-- Scaling the framings keeps a graph in normal form. -/
lemma IsNormalForm.rescale (h : Γ.IsNormalForm T n ρ) {f : T.Strand → ℝ → ℝ}
    (hf : T.IsScaling f) : Γ.IsNormalForm (T.rescale hf) n ρ := by
  refine ⟨(T.image_rescale hf).trans_subset h.image_subset, h.coupon_mem,
    fun e => ⟨(h.isStraightOver e).coupon_notMem, fun a s hs q hq hq0 he => ?_,
      fun j r hr => ?_⟩⟩
  · obtain ⟨h2, h1, v, b, hvb, hv, hb⟩ :=
      (h.isStraightOver e).exists_place a s hs q hq hq0 ((T.curve_rescale hf a s).symm.trans he)
    refine ⟨h2, h1, v, f a s * b, ?_, (T.velocity_rescale hf a s).trans hv, ?_⟩
    · rw [mul_left_comm]
      exact mul_pos (hf.pos a s hs) hvb
    · refine (congrArg (fun z : TangentBundle (𝓡 3) M => (z.2 : EuclideanSpace ℝ (Fin 3)))
        (T.band_rescale hf a s)).trans ?_
      refine ((congrArg (f a s • ·) hb).trans (map_smul _ _ _).symm).trans
        (congrArg _ (smul_smul _ _ _))
  · obtain ⟨a, s, hs, has⟩ := (h.isStraightOver e).exists_param j r hr
    exact ⟨a, s, hs, (T.curve_rescale hf a s).trans has⟩

/-- **Unit framing.** The unit factors bring a graph in normal form to a unit framed one. -/
theorem IsNormalForm.isUnitFramed_rescale [T2Space M] (h : Γ.IsNormalForm T n ρ) (hρ : |ρ| ≤ 1) :
    Γ.IsUnitFramed (T.rescale h.isScaling_unitFactor) n ρ := by
  refine ⟨h.rescale _, fun e a s hs q hq hq0 he => ?_⟩
  replace he := (T.curve_rescale _ a s).symm.trans he
  obtain ⟨h2, ⟨j, h1⟩, v, b, hvb, hv, hb⟩ := (h.isStraightOver e).exists_place a s hs q hq
    (abs_le.1 (hq0.trans (by norm_num))) he
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hvb.ne'
  have hcut : windowCutoff q = 1 := by
    have h1' : |q 1| ≤ 1 / 2 := by
      rw [h1, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hρ).trans (abs_lanePlace_lt _ j).le
    rw [windowCutoff, evenCutoff_of_abs_le (by norm_num) (by norm_num) (hq0.trans_eq (by norm_num)),
      evenCutoff_of_abs_le (by norm_num) (by norm_num) h1',
      evenCutoff_of_abs_le (by norm_num) (by norm_num) (by simp [h2])]
    norm_num
  have hf : Γ.unitFactor (T.band a s) = |b|⁻¹ := by
    rw [unitFactor, sum_frameExcess_eq e ⟨q, hq, he.symm⟩,
      frameExcess_tube e (w := b • EuclideanSpace.single 1 1) he hb, hcut]
    simp [Real.sqrt_sq_eq_abs]
  refine ⟨v, |b|⁻¹ * b, ?_, ?_, (T.velocity_rescale _ a s).trans hv, ?_⟩
  · rw [abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.2 hb0)]
  · rw [mul_left_comm]
    exact mul_pos (by positivity) hvb
  · refine (congrArg (fun z : TangentBundle (𝓡 3) M => (z.2 : EuclideanSpace ℝ (Fin 3)))
      (T.band_rescale _ a s)).trans ?_
    show Γ.unitFactor (T.band a s) • (T.band a s).2 = _
    rw [hf]
    exact ((congrArg (|b|⁻¹ • ·) hb).trans (map_smul _ _ _).symm).trans
      (congrArg _ (smul_smul _ _ _))

/-- New colours keep a graph unit framed. -/
lemma IsUnitFramed.recolour (h : Γ.IsUnitFramed T n ρ) {κ' : Type*}
    {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type*} (f : κ → κ')
    (g : ∀ c, Coupon' ((T.label c).bottom.map (Prod.map f id))
      ((T.label c).top.map (Prod.map f id))) :
    Γ.IsUnitFramed (T.recolour f g) n ρ :=
  ⟨⟨h.isNormalForm.image_subset, h.isNormalForm.coupon_mem, fun e =>
    ⟨(h.isNormalForm.isStraightOver e).coupon_notMem,
      (h.isNormalForm.isStraightOver e).exists_place,
      (h.isNormalForm.isStraightOver e).exists_param⟩⟩, h.exists_band⟩

end Skein.GraphModel

namespace RibbonSkeinModule

open CategoryTheory TensorProduct Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]
  {U : TopologicalSpace.Opens M}

/-- Scaling the framings of a graph in an open piece keeps its class in the piece. -/
theorem classIn_eq_classIn_rescale (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M)
    (hT : T.1.image ⊆ U) {f : T.1.Strand → ℝ → ℝ} (hf : T.1.IsScaling f) :
    classIn o R K U T hT =
      classIn o R K U (T.rescale hf) ((T.1.image_rescale hf).trans_subset hT) := by
  set x := (T.exists_map_val U hT).choose
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := (T.exists_map_val U hT).choose_spec
  set g : x.1.Strand → ℝ → ℝ := fun a => f (Sum.map eL.symm eE.symm a)
  have hg : x.1.IsScaling g := by
    refine ⟨fun a => ?_, fun i => hf.periodic _, fun a t ht => ?_⟩ <;> rcases a with i | i
    exacts [hf.smooth (.inl (eL.symm i)), hf.smooth (.inr (eE.symm i)),
      hf.pos (.inl (eL.symm i)) t ht, hf.pos (.inr (eE.symm i)) t ht]
  have hv : ∀ (r : ℝ) (b : TangentBundle I U), tangentMap I I Subtype.val (scaleVec r b) =
      scaleVec r (tangentMap I I Subtype.val b) := fun r b =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (map_smul (mfderiv I I Subtype.val b.proj) r b.2))
  refine (classOver_eq_of_isIsotopic (x.isIsotopic_rescale hg)).trans
    (classOver_eq_classIn _ _ ?_)
  refine ⟨eL, eE, eC, hl, he, hc, fun i t => ?_, fun i t ht => ?_, hC⟩
  · show tangentMap I I Subtype.val (scaleVec (f (.inl (eL.symm (eL i))) t) (x.1.loop (eL i) t)) =
      scaleVec (f (.inl i) t) (T.1.loop i t)
    exact (hv _ _).trans (congrArg₂ (fun j w => scaleVec (f (.inl j) t) w)
      (eL.symm_apply_apply i) (hL i t))
  · show tangentMap I I Subtype.val (scaleVec (f (.inr (eE.symm (eE i))) t) (x.1.edge (eE i) t)) =
      scaleVec (f (.inr i) t) (T.1.edge i t)
    exact (hv _ _).trans (congrArg₂ (fun j w => scaleVec (f (.inr j) t) w)
      (eE.symm_apply_apply i) (hE i t ht))

end RibbonSkeinModule

end Canon

end
