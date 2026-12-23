/-
The field of the chain mail.
-/
import Canon.Lemmas.Manifold.SphereBall
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Trisection.Proofs.ChainMail.Flow
import Canon.Trisection.Proofs.ChainMail.StarModel
import Canon.Trisection.Proofs.ChainMail.TriangleChart
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The field of the chain mail

Near the barycentres the field is linear, on the boxes of the triangles as well, and elsewhere a
partition of unity joins radial vectors to it, rising being convex.  So the boxes are boxes of its
flow.

## Main results

* `HandleCalculus.ChainMail.exists_field_of_zones`: a field linear on given zones;
* `HandleCalculus.ChainMail.isFlowBox_triangleBox`: boxes on which it is linear;
* `HandleCalculus.ChainMail.exists_field`: the field.
-/

open Set Filter Function Topology Metric AbstractSimplicialComplex
open Canon (differential IsFlowOf IsLinearZero isLocalDiffeomorphAt_of_bijective_mfderiv)
open Canon.FlowHandle (boxFlow boxDomain IsFlowBox boxFlow_apply isOpen_boxDomain)
open Manifold (isLocalDiffeomorphAt_chart_symm)
open Canon.CraneYetter (ranked height)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- A triangulation has finitely many barycentres. -/
theorem finite_centres (T : TriangulationB M) :
    {y | coord T y = carrierCentre (coord T y)}.Finite := by
  refine Set.Finite.of_finite_image (f := fun y => carrier (coord T y)) (toFinite _) ?_
  intro y hy z hz e
  refine injective_coord T ?_
  rw [mem_ofPred_eq] at hy hz
  rw [hy, hz]
  have e' : (Finset.univ.filter fun i => 0 < coord T y i) =
      Finset.univ.filter fun i => 0 < coord T z i := e
  funext i
  have hiff : 0 < coord T y i ↔ 0 < coord T z i := by simpa using Finset.ext_iff.1 e' i
  simp only [carrierCentre, e', hiff]

variable [IsManifold (𝓡 4) ∞ M] {T : TriangulationB M}
  {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The linear field in the chart is smooth. -/
theorem contDiff_centreField (y₀ : M) (π : E4 →L[ℝ] E4) : ContDiff ℝ ∞ (centreField y₀ π) := by
  unfold centreField
  fun_prop

/-- Away from the barycentres the radial vectors give locally fields that rise. -/
theorem exists_radialField (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W) {ε l c : ℝ}
    (hε : 0 ≤ ε) (hl : 0 < l) (hc : 0 < c) (hc1 : 3 * c < 1) {x : M}
    (hx : coord T x ≠ carrierCentre (coord T x)) :
    ∃ U ∈ 𝓝 x, ∃ V : M → E4,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) U ∧
      ∀ y ∈ U, ∀ j, IsTop T j → coord T y ∈ closedFace j →
        IsRising ε l c (coord T y) (W j y (V y)) := by
  classical
  obtain ⟨hι, hk, -⟩ := card_carrier_le hT x
  set a := coord T x
  have hsum : ∑ i, (a - carrierCentre a) i = 0 := by
    have hcs : ∑ i, carrierCentre a i = 1 := by
      simp only [carrierCentre]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (by exact_mod_cast hk.ne')]
    simp [Finset.sum_sub_distrib, hcs, (coord_mem_stdSimplex T x).2, a]
  obtain ⟨v, hv⟩ := hW.carrier x (a - carrierCentre a)
    (fun i hi => by simp [a, carrierCentre, hi]) hsum
  obtain ⟨V, hV, hVd⟩ := Canon.exists_chartField
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) x) (v := fun _ => v) contDiff_const
  set S : Set M := (chartAt E4 x).source
  have hev : ∀ᶠ y in 𝓝 x, ∀ j, IsTop T j → coord T y ∈ closedFace j →
      IsRising ε l c (coord T y) (W j y (V y)) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : IsTop T j ∧ a ∈ closedFace j
    swap
    · by_cases hjt : IsTop T j
      · exact (((continuous_coord T).tendsto x).eventually
          ((isClosed_closedFace j).isOpen_compl.mem_nhds fun h => hj ⟨hjt, h⟩)).mono
            fun y hy _ h => absurd h hy
      · exact Eventually.of_forall fun y h => absurd h hjt
    obtain ⟨A, hAc, hA, -⟩ := hW.chart x j hj.1 hj.2
    have hAx : A x v = a - carrierCentre a := by
      have h := hA.self_of_nhdsWithin hj.2 v
      rw [mfderiv_extChartAt_self] at h
      exact h.symm.trans (hv j hj.1 hj.2)
    have hlim : Tendsto (fun y => (coord T y, A y v)) (𝓝[{y | coord T y ∈ closedFace j}] x)
        (𝓝 (a, a - carrierCentre a)) := by
      rw [← hAx]
      exact (((continuous_coord T).tendsto x).mono_left nhdsWithin_le_nhds).prodMk_nhds
        (((ContinuousLinearMap.apply ℝ (Fin T.numVertices → ℝ) v).continuous.tendsto _).comp hAc)
    have hr := hlim.eventually
      (isRising_radial hι hε hl hc hc1 (coord_mem_stdSimplex T x) hx).eventually
    filter_upwards [eventually_nhdsWithin_iff.1 hA, eventually_nhdsWithin_iff.1 hr,
      (chartAt E4 x).open_source.eventually_mem (mem_chart_source E4 x)] with y hyA hyr hys _ hyj
    rw [hyA hyj (V y), show mfderiv (𝓡 4) 𝓘(ℝ, E4) (extChartAt (𝓡 4) x) y (V y) = v from
      (hVd y hys).1]
    exact hyr hyj
  refine ⟨S ∩ {y | ∀ j, IsTop T j → coord T y ∈ closedFace j →
      IsRising ε l c (coord T y) (W j y (V y))},
    inter_mem ((chartAt E4 x).open_source.mem_nhds (mem_chart_source E4 x)) hev, V,
    hV.mono inter_subset_left, fun y hy => hy.2⟩

variable [T2Space M] [CompactSpace M]

/-- **A field linear on zones.** Where about the barycentres the linear fields rise, a field is
linear on smaller closed zones and rises everywhere else. -/
theorem exists_field_of_zones (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W) {ε l c : ℝ}
    (hε : 0 ≤ ε) (hl : 0 < l) (hc : 0 < c) (hc1 : 3 * c < 1) (π : M → E4 →L[ℝ] E4)
    (O K : M → Set M)
    (hπ : ∀ z, coord T z = carrierCentre (coord T z) → IsCarrierProjection W z (π z))
    (hO : ∀ z, coord T z = carrierCentre (coord T z) → IsOpen (O z) ∧
      O z ⊆ (chartAt E4 z).source ∧ IsClosed (K z) ∧ z ∈ interior (K z) ∧ K z ⊆ O z)
    (hdisj : ∀ z z', coord T z = carrierCentre (coord T z) →
      coord T z' = carrierCentre (coord T z') → z ≠ z' → Disjoint (O z) (O z'))
    (hrise : ∀ z, coord T z = carrierCentre (coord T z) → ∀ y ∈ O z, y ≠ z → ∀ j, IsTop T j →
      coord T y ∈ closedFace j → ∀ V,
        differential (𝓡 4) (𝓡 4) (chartAt E4 z) y V = centreField z (π z) (chartAt E4 z y) →
          IsRising ε l c (coord T y) (W j y V)) :
    ∃ V : M → E4,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) ∧
      (∀ y, V y = 0 → coord T y = carrierCentre (coord T y)) ∧
      (∀ y, coord T y = carrierCentre (coord T y) →
        IsLinearZero V y (5 - (carrier (coord T y)).card)) ∧
      (∀ y, coord T y ≠ carrierCentre (coord T y) → ∀ j, IsTop T j → coord T y ∈ closedFace j →
        IsRising ε l c (coord T y) (W j y (V y))) ∧
      ∀ z, coord T z = carrierCentre (coord T z) → ∀ y ∈ K z,
        differential (𝓡 4) (𝓡 4) (chartAt E4 z) y (V y) =
          centreField z (π z) (chartAt E4 z y) := by
  classical
  set S := {y | coord T y = carrierCentre (coord T y)}
  let t : (y : M) → Set (TangentSpace (𝓡 4) y) := fun y =>
    {v | (∀ z ∈ S, y ∈ K z → differential (𝓡 4) (𝓡 4) (chartAt E4 z) y v =
        centreField z (π z) (chartAt E4 z y)) ∧
      ((∀ z ∈ S, y ∉ K z) → ∀ j, IsTop T j → coord T y ∈ closedFace j →
        IsRising ε l c (coord T y) (W j y v))}
  have hlin : ∀ {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (L : E4 →L[ℝ] F)
      (a b : ℝ) (u v : E4), L (a • u + b • v) = a • L u + b • L v := fun L a b u v => by simp
  have ht : ∀ y, Convex ℝ (t y) := fun y u hu v hv a b ha hb hab =>
    ⟨fun z hz hy => by
      refine (hlin (differential (𝓡 4) (𝓡 4) (chartAt E4 z) y) a b u v).trans ?_
      rw [hu.1 z hz hy, hv.1 z hz hy]
      exact Convex.combo_self hab _,
    fun h j hj hyj => by
      refine (congrArg (IsRising ε l c (coord T y)) (hlin (W j y) a b u v)).mpr ?_
      exact convex_setOf_isRising (hu.2 h j hj hyj) (hv.2 h j hj hyj) ha hb hab⟩
  have huniq : ∀ z ∈ S, ∀ z' ∈ S, ∀ y, y ∈ O z → y ∈ K z' → z' = z := fun z hz z' hz' y h h' =>
    by_contra fun hne => (hdisj z' z hz' hz hne).le_bot ⟨(hO z' hz').2.2.2.2 h', h⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 4) (n := ⊤)
    (TangentSpace (𝓡 4) : M → Type _) t ht fun x => by
    by_cases h₀ : ∃ z ∈ S, x ∈ K z
    · obtain ⟨z, hz, hxz⟩ := h₀
      obtain ⟨hOo, hOs, -, hzi, hKO⟩ := hO z hz
      obtain ⟨V, hV, hVd⟩ := Canon.exists_chartField
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) z) (contDiff_centreField z (π z))
      refine ⟨O z, hOo.mem_nhds (hKO hxz), V, hV.mono hOs, fun y hy => ⟨fun z' hz' hy' => ?_,
        fun hno j hj hyj => hrise z hz y hy
          (fun e => hno z hz (by rw [e]; exact interior_subset hzi)) j hj hyj
          (V y) (hVd y (hOs hy)).1⟩⟩
      rw [huniq z hz z' hz' y hy hy']
      exact (hVd y (hOs hy)).1
    · push Not at h₀
      obtain ⟨U, hU, V, hV, hVr⟩ := exists_radialField hT hW hε hl hc hc1
        (x := x) fun hxc => h₀ x hxc (interior_subset (hO x hxc).2.2.2.1)
      have hK : ∀ᶠ y in 𝓝 x, ∀ z ∈ S, y ∉ K z :=
        (finite_centres T).eventually_all.2 fun z hz =>
          (hO z hz).2.2.1.isOpen_compl.mem_nhds (h₀ z hz)
      exact ⟨_, inter_mem hU hK, V, hV.mono inter_subset_left,
        fun y hy => ⟨fun z hz hyz => absurd hyz (hy.2 z hz), fun _ => hVr y hy.1⟩⟩
  have hris : ∀ y, coord T y ≠ carrierCentre (coord T y) → ∀ j, IsTop T j →
      coord T y ∈ closedFace j → IsRising ε l c (coord T y) (W j y (s y)) := by
    intro y hy j hj hyj
    by_cases h₀ : ∃ z ∈ S, y ∈ K z
    · obtain ⟨z, hz, hyz⟩ := h₀
      exact hrise z hz y ((hO z hz).2.2.2.2 hyz) (fun e => hy (e ▸ hz)) j hj hyj _
        ((hs y).1 z hz hyz)
    · push Not at h₀
      exact (hs y).2 h₀ j hj hyj
  refine ⟨fun y => s y, s.contMDiff, fun y hy => by_contra fun hne => ?_, fun z hz => ?_, hris,
    fun z hz y hy => (hs y).1 z hz hy⟩
  · obtain ⟨j, hj, hyj⟩ := exists_isTop_coord hT y
    have : Nonempty (Fin T.numVertices) := Fintype.card_pos_iff.1
      (Nat.lt_of_lt_of_le (by norm_num) (card_carrier_le hT y).1)
    obtain ⟨v, hv⟩ := (ranked_zero_spec (coord T y)).2
    have h := (hris y hne j hj hyj).1 v hv
    have hw0 : W j y (s y) = 0 :=
      (congrArg (W j y) (show (s y : E4) = 0 from hy)).trans (map_zero _)
    simp only [hw0, Pi.zero_apply] at h
    simp at h
  · exact (hπ z hz).isLinearZero hT hW
      (eventually_of_mem (mem_interior_iff_mem_nhds.1 (hO z hz).2.2.2.1)
        fun y hy => (hs y).1 z hz hy)

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] in
/-- The box maps to the chart by its linear map. -/
theorem chartAt_triangleBox {q : M} {ψ : (ℂ × ℂ) ≃L[ℝ] E4} {a b : ℝ} {z : ℂ × ℂ}
    (h : chartAt E4 q q + ψ (a • z.1, b • z.2) ∈ (chartAt E4 q).target) :
    triangleBox q ψ a b z = (chartAt E4 q).symm (chartAt E4 q q + ψ (a • z.1, b • z.2)) ∧
      triangleBox q ψ a b z ∈ (chartAt E4 q).source ∧
      chartAt E4 q (triangleBox q ψ a b z) = chartAt E4 q q + ψ (a • z.1, b • z.2) :=
  ⟨rfl, (chartAt E4 q).map_target h, (chartAt E4 q).right_inv h⟩

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] in
/-- The middle of a box is its centre. -/
theorem triangleBox_zero (q : M) (ψ : (ℂ × ℂ) ≃L[ℝ] E4) (a b : ℝ) :
    triangleBox q ψ a b 0 = q := by
  simp [triangleBox, Prod.mk_zero_zero]

omit [CompactSpace M] in
/-- **Boxes.** A box on which the field is the linear one is a box of the flow. -/
theorem isFlowBox_triangleBox {X : M → E4}
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 4) M))
    {φ : ℝ → M → M} (hφ : IsFlowOf φ X) {q : M} {ψ : (ℂ × ℂ) ≃L[ℝ] E4} {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0)
    (htgt : ∀ z ∈ (boxDomain : Set (ℂ × ℂ)),
      chartAt E4 q q + ψ (a • z.1, b • z.2) ∈ (chartAt E4 q).target)
    (hlin : ∀ z ∈ (boxDomain : Set (ℂ × ℂ)),
      differential (𝓡 4) (𝓡 4) (chartAt E4 q) (triangleBox q ψ a b z)
          (X (triangleBox q ψ a b z)) =
        centreField q (boxProjection ψ) (chartAt E4 q (triangleBox q ψ a b z))) :
    IsFlowBox φ (triangleBox q ψ a b) := by
  set e := chartAt E4 q
  set L : (ℂ × ℂ) ≃L[ℝ] E4 :=
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 b hb))).trans ψ
  set u : ℂ × ℂ → E4 := fun z => e q + L z
  have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) q
  have hu : ∀ z ∈ (boxDomain : Set (ℂ × ℂ)), IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ u z := by
    intro z _
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      ((contDiff_const.add L.contDiff).contMDiff.contMDiffOn) (mem_univ z) ?_
    rw [mfderiv_eq_fderiv, show fderiv ℝ u z = (L : ℂ × ℂ →L[ℝ] E4) from
      (L.hasFDerivAt.const_add (e q)).fderiv]
    exact L.bijective
  refine ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun z hz t ht => ?_⟩
  · exact (hu z hz).comp (K := 𝓡 4) (P := M) (g := e.symm)
      (hg := isLocalDiffeomorphAt_chart_symm hat (htgt z hz))
  · have h1 := congrArg e h
    rw [(chartAt_triangleBox (htgt z hz)).2.2, (chartAt_triangleBox (htgt z' hz')).2.2] at h1
    exact L.injective (add_left_cancel h1)
  · -- the segment of the orbit
    set I : Set ℝ := {τ | boxFlow τ z ∈ (boxDomain : Set (ℂ × ℂ))}
    have hIo : IsOpen I := by
      refine isOpen_boxDomain.preimage ?_
      simp only [boxFlow_apply]
      fun_prop
    have h0 : (0 : ℝ) ∈ I := by
      show boxFlow 0 z ∈ boxDomain
      simpa using hz
    have hIc : Icc (min 0 t) (max 0 t) ⊆ I := by
      intro τ hτ
      have hb1 : ∀ τ', boxFlow τ' z ∈ (boxDomain : Set (ℂ × ℂ)) ↔
          Real.exp (-τ') * ‖z.1‖ < 2 ∧ Real.exp τ' * ‖z.2‖ < 2 := fun τ' => by
        simp [boxDomain, norm_smul, abs_of_pos (Real.exp_pos _), -Complex.real_smul]
      show boxFlow τ z ∈ boxDomain
      rw [hb1]
      have h1 := (hb1 0).1 (by simpa using hz)
      have h2 := (hb1 t).1 ht
      constructor
      · rcases min_choice 0 t with e | e <;> rw [e] at hτ
        · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hτ.1))
            (norm_nonneg _)).trans_lt h1.1
        · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hτ.1))
            (norm_nonneg _)).trans_lt h2.1
      · rcases max_choice 0 t with e | e <;> rw [e] at hτ
        · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hτ.2)
            (norm_nonneg _)).trans_lt h1.2
        · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hτ.2)
            (norm_nonneg _)).trans_lt h2.2
    obtain ⟨δ, hδ, hδI⟩ : ∃ δ > 0, Ioo (min 0 t - δ) (max 0 t + δ) ⊆ I := by
      obtain ⟨δ, hδ, h⟩ := isCompact_Icc.exists_thickening_subset_open hIo hIc
      refine ⟨δ, hδ, fun τ hτ => h ?_⟩
      rw [mem_thickening_iff]
      refine ⟨max (min 0 t) (min τ (max 0 t)), ⟨le_max_left _ _,
        max_le min_le_max (min_le_right _ _)⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      rcases le_total τ (max 0 t) with h1 | h1 <;> rcases le_total (min 0 t) τ with h2 | h2 <;>
        constructor <;>
          simp only [h1, h2, min_eq_left, min_eq_right, max_eq_right, max_eq_left, min_le_max] <;>
          linarith [hτ.1, hτ.2]
    have hcurve : IsMIntegralCurveOn (I := 𝓡 4) (fun τ => triangleBox q ψ a b (boxFlow τ z))
        (fun y => X y) (Ioo (min 0 t - δ) (max 0 t + δ)) := by
      intro τ hτ
      set w := boxFlow τ z
      have hw : w ∈ (boxDomain : Set (ℂ × ℂ)) := hδI hτ
      obtain ⟨-, hs, he⟩ := chartAt_triangleBox (htgt w hw)
      have hud : HasDerivAt (fun τ => u (boxFlow τ z))
          (centreField q (boxProjection ψ) (e (triangleBox q ψ a b w))) τ := by
        have h1 : HasDerivAt (fun τ => boxFlow τ z) ((-w.1, w.2) : ℂ × ℂ) τ := by
          have h2 := ((hasDerivAt_neg τ).exp.smul_const z.1).prodMk
            ((Real.hasDerivAt_exp τ).smul_const z.2)
          simpa [w, boxFlow_apply, -Complex.real_smul] using h2
        have h3 := (L.hasFDerivAt.comp_hasDerivAt τ h1).const_add (e q)
        refine h3.congr_deriv ?_
        rw [he, centreField, show extChartAt (𝓡 4) q q = e q from rfl, add_sub_cancel_left]
        simp only [boxProjection, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply, L, ContinuousLinearEquiv.trans_apply]
        rw [← ψ.map_smul, ← ψ.map_sub]
        refine congrArg ψ (Prod.ext ?_ ?_)
        · simp [Units.smul_def, -Complex.real_smul]
        · simp [Units.smul_def, two_smul, -Complex.real_smul]
      refine ((((isLocalDiffeomorphAt_chart_symm hat (htgt w hw)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp τ hud.hasFDerivAt.hasMFDerivAt).congr_mfderiv
          ?_).hasMFDerivWithinAt
      refine ContinuousLinearMap.ext fun (k : ℝ) => ?_
      show mfderiv (𝓡 4) (𝓡 4) e.symm (u w)
        (k • centreField q (boxProjection ψ) (e (triangleBox q ψ a b w))) = k • X _
      refine (ContinuousLinearMap.map_smul _ k _).trans (congrArg (k • ·) ?_)
      rw [← hlin w hw]
      have hmd : e.MDifferentiable (𝓡 4) (𝓡 4) :=
        ⟨(contMDiffOn_of_mem_maximalAtlas hat).mdifferentiableOn (by simp),
          (contMDiffOn_symm_of_mem_maximalAtlas hat).mdifferentiableOn (by simp)⟩
      have h3 := DFunLike.congr_fun (hmd.symm_comp_deriv hs) (X (triangleBox q ψ a b w))
      rw [he] at h3
      exact h3
    have h0' : (0 : ℝ) ∈ Ioo (min 0 t - δ) (max 0 t + δ) :=
      ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0'
      (hX.of_le (by simp)) ((hφ.isIntegralCurve (triangleBox q ψ a b z)).isMIntegralCurveOn _)
      hcurve (by simp [hφ.map_zero])
    exact heq ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩

omit [IsManifold (𝓡 4) ∞ M] [CompactSpace M] in
/-- An orbit into the centre of a box runs at the end on its first plane, so it passes each
distance below two on one of its rays. -/
theorem exists_box_ray [IsManifold (𝓡 4) ∞ M] {X : M → E4}
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 4) M))
    {φ : ℝ → M → M} (hφ : IsFlowOf φ X) {box : ℂ × ℂ → M} (hbox : IsFlowBox φ box) {x : M}
    (hx : x ≠ box 0) (hx0 : X (box 0) = 0)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 (box 0))) :
    ∃ θ : Circle, ∀ r ∈ Ioo (0 : ℝ) 2, ∃ t, φ t x = box (r • (θ : ℂ), 0) := by
  set B : Set (ℂ × ℂ) := {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1}
  have hBs : B ⊆ boxDomain := fun z hz => ⟨hz.1.trans one_lt_two, hz.2.trans one_lt_two⟩
  have hnhds : box '' B ∈ 𝓝 (box 0) := by
    have h0 : (0 : ℂ × ℂ) ∈ boxDomain := hBs (by simp [B])
    obtain ⟨Φ, hΦ, heq⟩ := hbox.isLocalDiffeomorphAt 0 h0
    have hm : Filter.map box (𝓝 (0 : ℂ × ℂ)) = 𝓝 (box 0) := by
      rw [Filter.map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ) heq), heq hΦ]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ
    rw [← hm]
    exact image_mem_map ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const) |>.mem_nhds (by simp))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hlim.eventually hnhds)
  obtain ⟨z, hz, hzx⟩ := ht₀ t₀ le_rfl
  have hw : z.2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖z.2‖ := norm_pos_iff.2 hne
    set τ := Real.log (3 / 2 / ‖z.2‖)
    have hτ : 0 ≤ τ := Real.log_nonneg (by rw [le_div_iff₀ hpos]; linarith [hz.2])
    have hwn : ‖Real.exp τ • z.2‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.exp_log (by positivity),
        div_mul_cancel₀ _ hpos.ne']
    have hdom : boxFlow τ z ∈ (boxDomain : Set (ℂ × ℂ)) := by
      refine ⟨?_, by simpa [hwn, -Complex.real_smul] using (by norm_num : (3 : ℝ) / 2 < 2)⟩
      simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) (hBs hz).1
      exact Real.exp_le_one_iff.2 (by linarith)
    obtain ⟨z', hz', hzx'⟩ := ht₀ (τ + t₀) (by linarith)
    rw [hφ.map_add, ← hzx, hbox.flow_eq z (hBs hz) τ hdom] at hzx'
    have e := congrArg (fun p : ℂ × ℂ => ‖p.2‖) (hbox.injOn (hBs hz') hdom hzx')
    simp only [boxFlow_apply] at e
    linarith [hz'.2, hwn]
  have hn : z.1 ≠ 0 := by
    intro h
    refine hx ?_
    have hzx0 : φ t₀ x = box 0 := by rw [← hzx, show z = 0 from Prod.ext h hw]
    rw [← hφ.neg_apply t₀ x, hzx0, hφ.eq_self_of_field_eq_zero hX hx0]
  have hn' : 0 < ‖z.1‖ := norm_pos_iff.2 hn
  refine ⟨Circle.exp z.1.arg, fun r hr => ⟨Real.log (‖z.1‖ / r) + t₀, ?_⟩⟩
  have he : boxFlow (Real.log (‖z.1‖ / r)) z = (r • (Circle.exp z.1.arg : ℂ), 0) := by
    refine Prod.ext ?_ (by simp [hw])
    simp only [boxFlow_apply, Real.exp_neg, Real.exp_log (div_pos hn' hr.1), inv_div,
      Circle.coe_exp, Complex.real_smul]
    push_cast
    rw [div_mul_eq_mul_div, div_eq_iff (by exact_mod_cast hn'.ne')]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z.1]
    ring
  have hdom : boxFlow (Real.log (‖z.1‖ / r)) z ∈ (boxDomain : Set (ℂ × ℂ)) := by
    rw [he]
    exact ⟨by simpa [abs_of_pos hr.1, -Complex.real_smul, norm_smul] using hr.2, by simp⟩
  rw [hφ.map_add, ← hzx, hbox.flow_eq z (hBs hz) _ hdom, he]

/-- **The field of the chain mail.**  For a small multiple of the greatest coordinate, large `K`
and small `s` there is a rising field for the bounds `K * s` and `1 / 3 - s` with the boxes of the
triangles as boxes, if their middles pass below. -/
theorem exists_field (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W) {ι : Type} [Fintype ι]
    (p : ι → Fin 3 → Fin T.numVertices) (q : ι → M) (ψ : ι → (ℂ × ℂ) ≃L[ℝ] E4)
    (hχ : ∀ i, IsTriangleChart T W (p i) (q i) (ψ i)) (hq : Injective q)
    (hall : ∀ y, coord T y = carrierCentre (coord T y) → (carrier (coord T y)).card = 3 →
      ∃ i, q i = y) (α β : ι → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    ∃ ε > (0 : ℝ), ∀ᶠ K in atTop, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∀ i, ∀ θ : Circle, ∃ r ∈ Ioo (0 : ℝ) 2, defect (K * s) (1 / 3 - s)
        (coord T (triangleBox (q i) (ψ i) (α i * s) (β i * K * s) (r • (θ : ℂ), 0))) < 0) →
      ∃ V, IsRisingField T W ε (K * s) (1 / 3 - s) V ∧ ∀ φ, IsFlowOf φ V →
        (∀ i, IsFlowBox φ (triangleBox (q i) (ψ i) (α i * s) (β i * K * s))) ∧
        Pairwise fun i k => Disjoint
          (triangleBox (q i) (ψ i) (α i * s) (β i * K * s) '' boxDomain)
          (triangleBox (q k) (ψ k) (α k * s) (β k * K * s) '' boxDomain) := by
  classical
  set Z := {y | coord T y = carrierCentre (coord T y)}
  have hZf : Z.Finite := finite_centres T
  have hqZ : ∀ i, q i ∈ Z := fun i => (hχ i).carrier_eq.2
  -- projections and the multiple
  have hex : ∀ z, ∃ π, IsCarrierProjection W z π ∧ ∀ i, q i = z → π = boxProjection (ψ i) := by
    intro z
    by_cases hz : ∃ i, q i = z
    · obtain ⟨i, rfl⟩ := hz
      exact ⟨_, (hχ i).isCarrierProjection hW, fun k hk => by rw [hq hk]⟩
    · obtain ⟨π, hπ⟩ := exists_isCarrierProjection hW z
      exact ⟨π, hπ, fun i hi => absurd ⟨i, hi⟩ hz⟩
  choose π hπ hπq using hex
  obtain ⟨ε, hε, hclimb⟩ : ∃ ε > (0 : ℝ), ∀ z ∈ Z, ∀ᶠ y in 𝓝[≠] z, ∀ j, IsTop T j →
      coord T y ∈ closedFace j → ∀ V,
        differential (𝓡 4) (𝓡 4) (chartAt E4 z) y V = centreField z (π z) (chartAt E4 z y) →
        ∀ v, coord T y v = ranked 0 (coord T y) →
          0 < 2 * ∑ i, coord T y i * W j y V i + ε * W j y V v := by
    choose ε₀ hε₀ hcl using fun z : Z => exists_climb_rising hW (hπ z) z.2
    have := hZf.to_subtype
    obtain ⟨ε, hεm, hεp⟩ : ∃ ε, (∀ z : Z, ε ≤ ε₀ z) ∧ 0 < ε := by
      have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z : Z, ε ≤ ε₀ z :=
        eventually_all.2 fun z => mem_of_superset (Ioc_mem_nhdsGT (hε₀ z)) fun e he => he.2
      exact (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, hεp, fun z hz => hcl ⟨z, hz⟩ ε ⟨hεp, hεm ⟨z, hz⟩⟩⟩
  refine ⟨ε, hε, ?_⟩
  obtain ⟨U, hU, hUd⟩ := hZf.t2_separation
  choose C hC0 hC using fun i => exists_triangle_rates hW ((hχ i).isCarrierProjection hW)
    (hχ i).carrier_eq.2 (hχ i).carrier_eq.1
  have hKall : ∀ᶠ K in atTop, ∀ i, 0 < K ∧
      C i * (‖(ψ i : ℂ × ℂ →L[ℝ] E4)‖ * (4 * α i)) + 1 ≤ K :=
    eventually_all.2 fun i => (eventually_gt_atTop 0).and (eventually_ge_atTop _)
  filter_upwards [hKall, eventually_gt_atTop (0 : ℝ)] with K hK hK0
  -- the facts near the centres of the triangles
  set D : ι → ℝ := fun i => ‖(ψ i : ℂ × ℂ →L[ℝ] E4)‖ * (4 * (α i + β i * K))
  have hD : ∀ i, 0 ≤ D i := fun i => by have := hα i; have := hβ i; positivity
  let G : ι → E4 → Prop := fun i u => u ∈ (chartAt E4 (q i)).target ∧
      (chartAt E4 (q i)).symm u ∈ U (q i) ∧
      ((chartAt E4 (q i)).symm u ≠ q i → ∀ j, IsTop T j →
        coord T ((chartAt E4 (q i)).symm u) ∈ closedFace j → ∀ V,
          differential (𝓡 4) (𝓡 4) (chartAt E4 (q i)) ((chartAt E4 (q i)).symm u) V =
            centreField (q i) (π (q i)) (chartAt E4 (q i) ((chartAt E4 (q i)).symm u)) →
          (∀ v, coord T ((chartAt E4 (q i)).symm u) v =
              ranked 0 (coord T ((chartAt E4 (q i)).symm u)) →
            0 < 2 * ∑ m, coord T ((chartAt E4 (q i)).symm u) m *
              W j ((chartAt E4 (q i)).symm u) V m +
              ε * W j ((chartAt E4 (q i)).symm u) V v) ∧
          ∀ p', IsRanking (coord T ((chartAt E4 (q i)).symm u)) p' →
            height (coord T ((chartAt E4 (q i)).symm u)) -
                C i * ‖(u - chartAt E4 (q i) (q i)) - π (q i) (u - chartAt E4 (q i) (q i))‖ -
                1 / (2 * (D i + 1)) * ‖u - chartAt E4 (q i) (q i)‖ ≤
              rankHeight p' (W j ((chartAt E4 (q i)).symm u) V) ∧
            1 / 3 - topMean (coord T ((chartAt E4 (q i)).symm u)) -
                1 / (2 * (D i + 1)) * ‖u - chartAt E4 (q i) (q i)‖ ≤
              rankMean p' (W j ((chartAt E4 (q i)).symm u) V))
  have hgood : ∀ i, ∀ᶠ u in 𝓝 (chartAt E4 (q i) (q i)), G i u := by
    intro i
    set e := chartAt E4 (q i)
    have hsy : Tendsto e.symm (𝓝 (e (q i))) (𝓝 (q i)) := by
      have h := (e.continuousAt_symm (e.map_source (mem_chart_source E4 (q i)))).tendsto
      rwa [e.left_inv (mem_chart_source E4 (q i))] at h
    filter_upwards [e.open_target.eventually_mem (e.map_source (mem_chart_source E4 (q i))),
      hsy.eventually ((hU (q i)).2.eventually_mem (hU (q i)).1),
      hsy.eventually (eventually_nhdsWithin_iff.1 (hclimb (q i) (hqZ i))),
      hsy.eventually (hC i (1 / (2 * (D i + 1))) (by have := hD i; positivity))]
      with u hu huU hcl hrate
    refine ⟨hu, huU, fun hne j hj hyj V hV => ⟨hcl hne j hj hyj V hV, fun p' hp' => ?_⟩⟩
    have h := hrate j hj hyj V (by rwa [hπq _ i rfl] at hV) p' hp'
    rw [e.right_inv hu] at h
    rwa [hπq _ i rfl]
  have hs0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < 1 / 3 ∧ K * s < 1 ∧
      ∀ i, ∀ z : ℂ × ℂ, ‖z.1‖ ≤ 4 → ‖z.2‖ ≤ 4 →
        ‖ψ i ((α i * s) • z.1, (β i * K * s) • z.2)‖ ≤ D i * s ∧
        G i (chartAt E4 (q i) (q i) + ψ i ((α i * s) • z.1, (β i * K * s) • z.2)) := by
    refine (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and
      ((eventually_nhdsWithin_of_eventually_nhds ((continuous_const.mul continuous_id).tendsto'
        (0 : ℝ) 0 (mul_zero K) |>.eventually (eventually_lt_nhds one_pos))).and
      (eventually_all.2 fun i => ?_)))
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 (hgood i)
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), D i * s < ρ :=
      eventually_nhdsWithin_of_eventually_nhds ((continuous_const.mul continuous_id).tendsto'
        (0 : ℝ) 0 (mul_zero (D i)) |>.eventually (eventually_lt_nhds hρ))
    filter_upwards [hev, self_mem_nhdsWithin] with s hs (hs0 : 0 < s) z hz1 hz2
    have hn : ‖ψ i ((α i * s) • z.1, (β i * K * s) • z.2)‖ ≤ D i * s := by
      refine ((ψ i : ℂ × ℂ →L[ℝ] E4).le_opNorm _).trans ?_
      simp only [D, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := hα i
      have := hβ i
      rw [Prod.norm_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      refine max_le ?_ ?_ <;>
        nlinarith [mul_pos (mul_pos (hβ i) hK0) hs0, mul_pos (hα i) hs0]
    exact ⟨hn, hρs (show dist (chartAt E4 (q i) (q i) + ψ i ((α i * s) • z.1, (β i * K * s) • z.2))
      (chartAt E4 (q i) (q i)) < ρ by rw [dist_eq_norm, add_sub_cancel_left]; linarith)⟩
  filter_upwards [hs0] with s ⟨hs, hs3, hKs, hsz⟩ hlow
  set l := K * s with hldef
  set c := 1 / 3 - s with hcdef
  have hl : 0 < l := mul_pos hK0 hs
  have hc : 0 < c := by linarith [hcdef]
  have hc1 : 3 * c < 1 := by linarith [hcdef]
  set box : ι → ℂ × ℂ → M := fun i => triangleBox (q i) (ψ i) (α i * s) (β i * K * s)
  have hbox : ∀ i (z : ℂ × ℂ), ‖z.1‖ ≤ 4 → ‖z.2‖ ≤ 4 →
      chartAt E4 (q i) (q i) + ψ i ((α i * s) • z.1, (β i * K * s) • z.2) ∈
        (chartAt E4 (q i)).target := fun i z h1 h2 => (hsz i z h1 h2).2.1
  -- the zones
  have hzone : ∀ z, ∃ O K' : Set M, z ∈ Z → IsOpen O ∧ O ⊆ (chartAt E4 z).source ∧
      IsClosed K' ∧ z ∈ interior K' ∧ K' ⊆ O ∧ O ⊆ U z ∧
      (∀ y ∈ O, y ≠ z → ∀ j, IsTop T j → coord T y ∈ closedFace j → ∀ V,
        differential (𝓡 4) (𝓡 4) (chartAt E4 z) y V = centreField z (π z) (chartAt E4 z y) →
          IsRising ε l c (coord T y) (W j y V)) ∧
      ∀ i, q i = z → box i '' {z' | ‖z'.1‖ ≤ 3 ∧ ‖z'.2‖ ≤ 3} ⊆ K' := by
    intro z
    by_cases hz : ∃ i, q i = z
    · obtain ⟨i, rfl⟩ := hz
      set e := chartAt E4 (q i)
      set P : M → ℂ × ℂ := fun y => (((α i * s)⁻¹) • ((ψ i).symm (e y - e (q i))).1,
        ((β i * K * s)⁻¹) • ((ψ i).symm (e y - e (q i))).2)
      have hαs : α i * s ≠ 0 := (mul_pos (hα i) hs).ne'
      have hβs : β i * K * s ≠ 0 := (mul_pos (mul_pos (hβ i) hK0) hs).ne'
      have hPe : ∀ y, e y = e (q i) + ψ i ((α i * s) • (P y).1, (β i * K * s) • (P y).2) :=
        fun y => by simp only [P, smul_inv_smul₀ hαs, smul_inv_smul₀ hβs, Prod.mk.eta,
          ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
      have hPc : ContinuousOn P e.source := by
        have hsub : ContinuousOn (fun y => (ψ i).symm (e y - e (q i))) e.source :=
          (ψ i).symm.continuous.comp_continuousOn (e.continuousOn.sub continuousOn_const)
        exact ((((continuous_const_smul (α i * s)⁻¹).comp continuous_fst).comp_continuousOn
          hsub).prodMk
            (((continuous_const_smul (β i * K * s)⁻¹).comp continuous_snd).comp_continuousOn hsub))
      have hPbox : ∀ z' : ℂ × ℂ, ‖z'.1‖ ≤ 4 → ‖z'.2‖ ≤ 4 →
          box i z' ∈ e.source ∧ P (box i z') = z' := fun z' h1 h2 => by
        obtain ⟨-, h3, h4⟩ := chartAt_triangleBox (hbox i z' h1 h2)
        refine ⟨h3, ?_⟩
        have h5 : e (box i z') = e (q i) + ψ i ((α i * s) • z'.1, (β i * K * s) • z'.2) := h4
        simp only [P, h5, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply,
          inv_smul_smul₀ hαs, inv_smul_smul₀ hβs]
      set B : ℝ → Set (ℂ × ℂ) := fun r => {z' | ‖z'.1‖ < r ∧ ‖z'.2‖ < r}
      have hBo : ∀ r, IsOpen (e.source ∩ P ⁻¹' B r) := fun r =>
        hPc.isOpen_inter_preimage e.open_source
          ((isOpen_lt continuous_fst.norm continuous_const).inter
            (isOpen_lt continuous_snd.norm continuous_const))
      refine ⟨e.source ∩ P ⁻¹' B 4, box i '' {z' | ‖z'.1‖ ≤ 3 ∧ ‖z'.2‖ ≤ 3}, fun _ => ?_⟩
      have hy' : ∀ y ∈ e.source ∩ P ⁻¹' B 4, e.symm (e (q i) +
          ψ i ((α i * s) • (P y).1, (β i * K * s) • (P y).2)) = y := fun y hy => by
        rw [← hPe, e.left_inv hy.1]
      refine ⟨hBo 4, inter_subset_left, ?_, ?_, ?_, fun y hy => ?_,
        fun y hy hne j hj hyj V hV => ?_, fun k hk => by rw [hq hk]⟩
      · refine (IsCompact.image_of_continuousOn ?_ ?_).isClosed
        · have hset : {z' : ℂ × ℂ | ‖z'.1‖ ≤ 3 ∧ ‖z'.2‖ ≤ 3} =
              closedBall 0 3 ×ˢ closedBall 0 3 := by ext; simp
          rw [hset]
          exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
        · refine (e.continuousOn_symm.comp (f := fun z' : ℂ × ℂ => e (q i) +
            ψ i ((α i * s) • z'.1, (β i * K * s) • z'.2)) (by fun_prop) ?_).congr fun z' _ => rfl
          exact fun z' hz' => hbox i z' (by linarith [hz'.1]) (by linarith [hz'.2])
      · refine mem_interior.2 ⟨e.source ∩ P ⁻¹' B 3, fun y hy => ?_, hBo 3,
          mem_chart_source E4 (q i), by simp [P, B]⟩
        refine ⟨P y, ⟨hy.2.1.le, hy.2.2.le⟩, ?_⟩
        exact (chartAt_triangleBox
          (hbox i (P y) (by linarith [hy.2.1]) (by linarith [hy.2.2]))).1.trans
          (hy' y ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩)
      · rintro _ ⟨z', hz', rfl⟩
        obtain ⟨h1, h2⟩ := hPbox z' (by linarith [hz'.1]) (by linarith [hz'.2])
        exact ⟨h1, by rw [mem_preimage, h2]; exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩⟩
      · rw [← hy' y hy]
        exact (hsz i _ hy.2.1.le hy.2.2.le).2.2.1
      · obtain ⟨hn, -, -, hr⟩ := hsz i _ hy.2.1.le hy.2.2.le
        rw [hy' y hy] at hr
        obtain ⟨hG, hM⟩ := hr hne j hj hyj V hV
        refine ⟨hG, fun _ p' hp' => ?_⟩
        obtain ⟨h1, h2⟩ := hM p' hp'
        rw [add_sub_cancel_left, hπq _ i rfl] at h1
        rw [add_sub_cancel_left] at h2
        set x := ψ i ((α i * s) • (P y).1, (β i * K * s) • (P y).2)
        have hnn : ‖x - boxProjection (ψ i) x‖ ≤
            ‖(ψ i : ℂ × ℂ →L[ℝ] E4)‖ * (4 * α i) * s := by
          have e' : x - boxProjection (ψ i) x = ψ i ((α i * s) • (P y).1, 0) := by
            simp [x, boxProjection, ← map_sub]
          rw [e', mul_assoc]
          refine ((ψ i : ℂ × ℂ →L[ℝ] E4).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs,
            abs_of_pos (mul_pos (hα i) hs)]
          refine max_le ?_ (by have := hα i; positivity)
          nlinarith [hy.2.1, mul_pos (hα i) hs]
        have hη : 1 / (2 * (D i + 1)) * ‖x‖ ≤ s / 2 := by
          refine (mul_le_mul_of_nonneg_left hn (by have := hD i; positivity)).trans ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ (by have := hD i; positivity)]
          nlinarith [hD i]
        constructor
        · intro hh
          rw [hh] at h1
          have h3 := mul_le_mul_of_nonneg_left hnn (hC0 i).le
          have h4 := mul_le_mul_of_nonneg_right (hK i).2 hs.le
          linarith
        · intro hh
          rw [hh] at h2
          linarith [hcdef]
    · by_cases hzZ : z ∈ Z
      swap
      · exact ⟨∅, ∅, fun h => absurd h hzZ⟩
      obtain ⟨hι, hk0, -⟩ := card_carrier_le hT z
      obtain ⟨hneg, hpos⟩ := defect_carrierCentre hι hzZ hl hKs hc hc1 hk0
      have hne0 : defect l c (coord T z) ≠ 0 := by
        rcases le_or_gt 4 (carrier (coord T z)).card with h | h
        exacts [(hneg h).ne, (hpos (by omega)).ne']
      obtain ⟨O, hO, hOo, hzO⟩ := _root_.eventually_nhds_iff.1
        ((((continuous_defect l c).comp (continuous_coord T)).continuousAt.eventually_ne hne0).and
          (((hU z).2.eventually_mem (hU z).1).and
            (((chartAt E4 z).open_source.eventually_mem (mem_chart_source E4 z)).and
              (eventually_nhdsWithin_iff.1 (hclimb z hzZ)))))
      obtain ⟨K', hK', hK'c, hK'O⟩ := exists_mem_nhds_isClosed_subset (hOo.mem_nhds hzO)
      exact ⟨O, K', fun _ => ⟨hOo, fun y hy => (hO y hy).2.2.1, hK'c,
        mem_interior_iff_mem_nhds.2 hK', hK'O, fun y hy => (hO y hy).2.1,
        fun y hy hne j hj hyj V hV => ⟨(hO y hy).2.2.2 hne j hj hyj V hV,
          fun h0 => absurd h0 (hO y hy).1⟩, fun i hi => absurd ⟨i, hi⟩ hz⟩⟩
  choose O K' hOK using hzone
  obtain ⟨V, hVs, hVc, hVl, hVr, hVK⟩ := exists_field_of_zones hT hW hε.le hl hc hc1 π O K'
    (fun z _ => hπ z)
    (fun z hz => ⟨(hOK z hz).1, (hOK z hz).2.1, (hOK z hz).2.2.1, (hOK z hz).2.2.2.1,
      (hOK z hz).2.2.2.2.1⟩)
    (fun z z' hz hz' hne => (hUd hz hz' hne).mono (hOK z hz).2.2.2.2.2.1 (hOK z' hz').2.2.2.2.2.1)
    fun z hz => (hOK z hz).2.2.2.2.2.2.1
  have hsub : ∀ i, ∀ z ∈ (boxDomain : Set (ℂ × ℂ)), box i z ∈ K' (q i) := fun i z hz =>
    (hOK (q i) (hqZ i)).2.2.2.2.2.2.2 i rfl
      ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
  have hboxes : ∀ φ, IsFlowOf φ V → ∀ i, IsFlowBox φ (box i) := fun φ hφ i =>
    isFlowBox_triangleBox hVs hφ (mul_pos (hα i) hs).ne'
      (mul_pos (mul_pos (hβ i) hK0) hs).ne'
      (fun z hz => hbox i z (by linarith [hz.1]) (by linarith [hz.2]))
      fun z hz => by rw [← hπq _ i rfl]; exact hVK (q i) (hqZ i) _ (hsub i z hz)
  refine ⟨V, ⟨hVs, hVc, hVl, hVr, fun φ hφ x z hxz hz h3 hlim => ?_⟩,
    fun φ hφ => ⟨hboxes φ hφ, fun i k hik => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := hall z hz h3
    have hb0 : box i 0 = q i := triangleBox_zero _ _ _ _
    have hV0 : V (q i) = 0 := by
      obtain ⟨e, he⟩ := (hVl (q i) hz).exists_chart
      exact (he.eq_zero_iff he.mem_source).2 rfl
    obtain ⟨θ, hθ⟩ := exists_box_ray hVs hφ (hboxes φ hφ i) (hb0.symm ▸ hxz) (hb0.symm ▸ hV0)
      (hb0.symm ▸ hlim)
    obtain ⟨r, hr, hneg⟩ := hlow i θ
    obtain ⟨t, ht⟩ := hθ r hr
    exact ⟨t, ht ▸ hneg⟩
  · refine (hUd (hqZ i) (hqZ k) (hq.ne hik)).mono ?_ ?_ <;>
    · rintro _ ⟨z, hz, rfl⟩
      exact (hOK _ (hqZ _)).2.2.2.2.2.1 ((hOK _ (hqZ _)).2.2.2.2.1 (hsub _ z hz))

end HandleCalculus.ChainMail

end
