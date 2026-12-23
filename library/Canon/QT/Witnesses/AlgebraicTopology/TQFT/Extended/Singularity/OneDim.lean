import Canon.AlgebraicTopology.TQFT.Extended.Singularity.OneDim
import Canon.AlgebraicTopology.TQFT.Extended.Singularity.OneDim.Sanity
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Mul

open CategoryTheory Set Topology Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.Singularity.OneDim

open Manifold.OneDimSanity Manifold.OneDimSingularityDatum

/-- The datum `X₀ = pt`, `ζ₀ = ℝ`, `X₁ = E = {true, false}`, `p = id`, the slot of `true`
labelled `+1` and that of `false` labelled `-1`. -/
def propDatum : OneDimSingularityDatum where
  X₀ := Unit
  ζ := Bundle.Trivial Unit (EuclideanSpace ℝ (Fin 1))
  X₁ := Bool
  E := Bool
  p := id
  isCoveringMap := IsCoveringMap.of_discreteTopology _
  finite_fiber _ := inferInstance
  label b := if b then vPlus else ⟨(), -vPlus.2⟩
  norm_label b := by
    cases b
    · exact (norm_neg _).trans norm_vPlus
    · exact norm_vPlus
  continuous_label := continuous_of_discreteTopology

instance instUniqueInteractionFiber (b : Bool) : Unique (propDatum.InteractionFiber b) where
  default := ⟨b, rfl⟩
  uniq e := Subtype.ext e.2

/-- The particle `p⁺`, the path component of `+1`. -/
def pPlus : propDatum.Particle := propDatum.particleOf ⟨vPlus, norm_vPlus⟩

theorem interactionParticle_eq (b : Bool) (e : propDatum.InteractionFiber b) :
    propDatum.interactionParticle b e = if b then pPlus else propDatum.antiparticle pPlus := by
  rw [Unique.eq_default e]
  cases b <;> rfl

/-- The vertices `G₀ = {0, 1}` of `[0,1]`. -/
def vertices : Finset unitInterval := {0, 1}

/-- The smooth part `G ∖ G₀`. -/
abbrev Edge : Type := ↥((vertices : Set unitInterval)ᶜ)

/-- `ℝ¹ ≅ ℝ`, `x ↦ x₀`. -/
def L : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The chart `(0,1) → ℝ¹`. -/
def ψ (m : Edge) : EuclideanSpace ℝ (Fin 1) := L.symm m.1.1

theorem mem_edge_iff (x : unitInterval) : x ∈ (vertices : Set unitInterval)ᶜ ↔
    (x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨x, h0, h1⟩ := x
  simp only [vertices, Finset.coe_insert, Finset.coe_singleton, mem_compl_iff, mem_insert_iff,
    mem_singleton_iff, not_or, mem_Ioo]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨lt_of_le_of_ne h0 fun h => a (Subtype.ext h.symm), lt_of_le_of_ne h1 fun h => b
      (Subtype.ext h)⟩
  · rintro ⟨a, b⟩
    exact ⟨fun h => a.ne' (congrArg Subtype.val h), fun h => b.ne (congrArg Subtype.val h)⟩

theorem isOpenEmbedding_ψ : IsOpenEmbedding ψ := by
  have h1 : IsOpenEmbedding fun m : Edge => (m.1.1 : ℝ) := by
    refine ⟨⟨IsInducing.subtypeVal.comp IsInducing.subtypeVal,
      fun a b h => Subtype.ext (Subtype.ext h)⟩, ?_⟩
    convert (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)) using 1
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      exact (mem_edge_iff _).1 m.2
    · intro hy
      exact ⟨⟨⟨y, Ioo_subset_Icc_self hy⟩, (mem_edge_iff _).2 hy⟩, rfl⟩
  exact L.symm.toHomeomorph.isOpenEmbedding.comp h1

instance : Nonempty Edge :=
  ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩, (mem_edge_iff _).2 ⟨by norm_num, by norm_num⟩⟩⟩

instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Edge := isOpenEmbedding_ψ.singletonChartedSpace

instance : IsManifold (𝓡 1) ∞ Edge := isOpenEmbedding_ψ.isManifold_singleton

theorem source_chartAt (x : Edge) : (chartAt (EuclideanSpace ℝ (Fin 1)) x).source = univ :=
  IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

theorem coe_chartAt (x : Edge) : ⇑(chartAt (EuclideanSpace ℝ (Fin 1)) x) = ψ :=
  IsOpenEmbedding.singletonChartedSpace_chartAt_eq _

/-- In the single chart, a tangent vector of `(0,1)` is its own coordinate. -/
theorem trivializationAt_snd (x : Edge) (v : TangentBundle (𝓡 1) Edge) :
    (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) x v).2 = v.2 :=
  tangentCoordChange_self (I := 𝓡 1) (x := x) (z := v.1) (v := v.2) (by
    rw [extChartAt_source, source_chartAt]; trivial)

theorem continuous_tangent_snd :
    Continuous fun v : TangentBundle (𝓡 1) Edge => (v.2 : EuclideanSpace ℝ (Fin 1)) := by
  let x : Edge := Classical.arbitrary _
  let e := trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) x
  have hs : e.source = univ := by
    simp only [e, TangentBundle.trivializationAt_source, source_chartAt, preimage_univ]
  have h : ContinuousOn (fun v => (e v).2) univ :=
    hs ▸ continuous_snd.comp_continuousOn e.continuousOn
  exact (continuousOn_univ.1 h).congr fun v => trivializationAt_snd x v

/-- The cone coordinate towards the vertex `1` (`b = true`), `t ↦ (1 + t)/2`, or towards the
vertex `0` (`b = false`), `t ↦ (1 - t)/2`. -/
def aff : Bool → ℝ → ℝ
  | true, t => (1 + t) / 2
  | false, t => (1 - t) / 2

/-- The inverse of `aff b`. -/
def affInv : Bool → ℝ → ℝ
  | true, x => 2 * x - 1
  | false, x => 1 - 2 * x

/-- The velocity of `aff b`. -/
def slope : Bool → ℝ
  | true => 1 / 2
  | false => -(1 / 2)

theorem aff_affInv (b : Bool) (x : ℝ) : aff b (affInv b x) = x := by
  cases b <;> simp only [aff, affInv] <;> ring

theorem affInv_aff (b : Bool) (t : ℝ) : affInv b (aff b t) = t := by
  cases b <;> simp only [aff, affInv] <;> ring

theorem contDiff_aff (b : Bool) : ContDiff ℝ ∞ (aff b) := by
  cases b
  · exact (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (1 - t) / 2)
  · exact (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (1 + t) / 2)

theorem continuous_aff (b : Bool) : Continuous (aff b) :=
  (contDiff_aff b).continuous

theorem continuous_affInv (b : Bool) : Continuous (affInv b) := by
  cases b
  · exact (by fun_prop : Continuous fun x : ℝ => 1 - 2 * x)
  · exact (by fun_prop : Continuous fun x : ℝ => 2 * x - 1)

theorem hasDerivAt_aff (b : Bool) (t : ℝ) : HasDerivAt (aff b) (slope b) t := by
  cases b
  · change HasDerivAt (fun t : ℝ => (1 - t) / 2) (-(1 / 2)) t
    exact (((hasDerivAt_id' t).const_sub 1).div_const 2).congr_deriv (by norm_num)
  · change HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) t
    exact (((hasDerivAt_id' t).const_add 1).div_const 2).congr_deriv (by norm_num)

theorem aff_mem_Icc (b : Bool) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : aff b t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  cases b <;> simp only [aff, mem_Icc] <;> constructor <;> linarith

theorem aff_mem_Ioo (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : aff b t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  cases b <;> simp only [aff, mem_Ioo] <;> constructor <;> linarith

/-- The vertex `1` (`b = true`) or `0` (`b = false`). -/
def vtx : Bool → unitInterval
  | true => 1
  | false => 0

theorem aff_one (b : Bool) : aff b 1 = vtx b := by
  cases b <;> simp [aff, vtx]

/-- The interaction at a vertex: `true` at `1`, `false` at `0`. -/
def vertexLabel (g : vertices) : Bool := decide ((g : unitInterval) = 1)

theorem vtx_vertexLabel (g : vertices) : vtx (vertexLabel g) = g := by
  obtain ⟨g, hg⟩ := g
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · simp [vtx, vertexLabel]
  · simp [vtx, vertexLabel]

/-- The cone chart `f_g : (0,1] × E_x → [0,1]`. -/
def cone (g : vertices) (w : ↥(Ioc (0 : ℝ) 1) × propDatum.InteractionFiber (vertexLabel g)) :
    unitInterval :=
  ⟨aff (vertexLabel g) w.1.1, aff_mem_Icc _ w.1.2⟩

open scoped Classical in
/-- The edge `s ↦ f_g(s, e)`, extended by the midpoint off `(0,1)`. -/
def edge (g : vertices) (_ : propDatum.InteractionFiber (vertexLabel g)) (s : ℝ) : Edge :=
  if hs : s ∈ Ioo (0 : ℝ) 1 then
    ⟨⟨aff (vertexLabel g) s, Ioo_subset_Icc_self (aff_mem_Ioo _ hs)⟩,
      (mem_edge_iff _).2 (aff_mem_Ioo _ hs)⟩
  else Classical.arbitrary _

theorem ψ_edge (g : vertices) (e) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ψ (edge g e s) = L.symm (aff (vertexLabel g) s) := by
  simp only [edge, dif_pos hs, ψ]

theorem contMDiffOn_edge (g : vertices) (e) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (edge g e) (Ioo 0 1) := by
  have hψ := contMDiffOn_isOpenEmbedding_symm (I := 𝓡 1) (n := ∞) isOpenEmbedding_ψ
  have hA : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => L.symm (aff (vertexLabel g) s)) (Ioo 0 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact (L.symm.contDiff.comp (contDiff_aff _)).contDiffOn
  refine (hψ.comp hA fun s hs => ?_).congr fun s hs => ?_
  · exact ⟨edge g e s, ψ_edge g e hs⟩
  · simp only [Function.comp_apply, ← ψ_edge g e hs]
    exact (isOpenEmbedding_ψ.toOpenPartialHomeomorph_left_inv _).symm

theorem mfderiv_edge (g : vertices) (e) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s (1 : ℝ) = L.symm (slope (vertexLabel g)) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s :=
    ((contMDiffOn_edge g e).contMDiffAt (Ioo_mem_nhds hs.1 hs.2)).mdifferentiableAt (by simp)
  rw [hd.mfderiv]
  have heq : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 1) s (edge g e) =ᶠ[𝓝 s]
      fun s => L.symm (aff (vertexLabel g) s) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      Function.comp_apply, chartAt_self_eq]
    exact ψ_edge g e ht
  have hf : HasFDerivAt (fun s => L.symm (aff (vertexLabel g) s))
      ((L.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (slope (vertexLabel g)))) s :=
    (L.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasFDerivAt.comp s
      (hasDerivAt_aff _ s).hasFDerivAt
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_self_apply]
  change (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 1) s (edge g e)) s) (1 : ℝ) = _
  rw [heq.fderiv_eq, hf.fderiv]
  simp

theorem mfderiv_edge_ne_zero (g : vertices) (e) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s (1 : ℝ) ≠ 0 := by
  rw [mfderiv_edge g e hs]
  exact L.symm.map_ne_zero_iff.2 (by cases vertexLabel g <;> norm_num [slope])

/-- `aff b` as a self-homeomorphism of `ℝ`. -/
def affHomeo (b : Bool) : ℝ ≃ₜ ℝ where
  toFun := aff b
  invFun := affInv b
  left_inv := affInv_aff b
  right_inv := aff_affInv b
  continuous_toFun := continuous_aff b
  continuous_invFun := continuous_affInv b

theorem affInv_le_one (b : Bool) (x : unitInterval) : affInv b x ≤ 1 := by
  obtain ⟨x, h0, h1⟩ := x
  cases b
  · change 1 - 2 * x ≤ 1; linarith
  · change 2 * x - 1 ≤ 1; linarith

theorem affInv_vtx (b : Bool) : affInv b (vtx b) = 1 := by
  cases b <;> norm_num [affInv, vtx]

theorem continuous_cone (g : vertices) : Continuous (cone g) :=
  ((continuous_aff _).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem range_sumElim_cone (g : vertices) :
    range (Sum.elim (cone g) fun _ : Unit => (g : unitInterval)) =
      {x : unitInterval | 0 < affInv (vertexLabel g) (x : ℝ)} := by
  ext x
  constructor
  · rintro ⟨w | w, rfl⟩
    · change 0 < affInv _ (aff _ _)
      rw [affInv_aff]
      exact w.1.2.1
    · change 0 < affInv _ ((g : unitInterval) : ℝ)
      rw [← vtx_vertexLabel g, affInv_vtx]
      exact one_pos
  · intro hx
    refine ⟨Sum.inl (⟨affInv (vertexLabel g) x, hx, affInv_le_one _ x⟩, default), ?_⟩
    exact Subtype.ext (aff_affInv _ _)

open scoped Classical in
/-- The particle of an oriented edge: `p⁺` when it points towards `1`, `p⁻` towards `0`. -/
def edgeLabel (v : {v : TangentBundle (𝓡 1) Edge // v.2 ≠ 0}) : propDatum.Particle :=
  if 0 < L v.1.2 then pPlus else propDatum.antiparticle pPlus

theorem continuous_L_snd :
    Continuous fun v : {v : TangentBundle (𝓡 1) Edge // v.2 ≠ 0} => L v.1.2 :=
  L.continuous.comp (continuous_tangent_snd.comp continuous_subtype_val)

theorem L_snd_ne_zero (v : {v : TangentBundle (𝓡 1) Edge // v.2 ≠ 0}) : L v.1.2 ≠ 0 :=
  L.map_ne_zero_iff.2 v.2

theorem isLocallyConstant_edgeLabel : IsLocallyConstant edgeLabel := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
  rcases (L_snd_ne_zero v).lt_or_gt with h | h
  · filter_upwards [continuous_L_snd.continuousAt.eventually (gt_mem_nhds h)] with w hw
    simp only [edgeLabel, if_neg (not_lt.2 hw.le), if_neg (not_lt.2 h.le)]
  · filter_upwards [continuous_L_snd.continuousAt.eventually (lt_mem_nhds h)] with w hw
    simp only [edgeLabel, if_pos hw, if_pos h]

theorem edgeLabel_neg (v : {v : TangentBundle (𝓡 1) Edge // v.2 ≠ 0}) :
    edgeLabel ⟨⟨v.1.proj, -v.1.2⟩, neg_ne_zero.2 v.2⟩ =
      propDatum.antiparticle (edgeLabel v) := by
  have hneg : L (-v.1.2 : EuclideanSpace ℝ (Fin 1)) = -L v.1.2 := map_neg L _
  simp only [edgeLabel, hneg, Left.neg_pos_iff]
  rcases (L_snd_ne_zero v).lt_or_gt with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), antiparticle_antiparticle]
  · rw [if_neg (not_lt.2 h.le), if_pos h]

theorem edgeLabel_edge (g : vertices) (e) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    edgeLabel ⟨⟨edge g e s, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s (1 : ℝ)⟩,
      mfderiv_edge_ne_zero g e hs⟩ = propDatum.interactionParticle (vertexLabel g) e := by
  have h : L (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s (1 : ℝ)) = slope (vertexLabel g) := by
    rw [mfderiv_edge g e hs, ContinuousLinearEquiv.apply_symm_apply]
  rw [interactionParticle_eq]
  simp only [edgeLabel]
  rw [h]
  cases vertexLabel g <;> norm_num [slope]

/-- The propagator: `G = [0,1]`, `G₀ = {0, 1}`, the edge `(0,1)` carrying the particle `p⁺`
towards the vertex `1` (interaction `true`, slot `+1`) and the antiparticle `p⁻` towards the
vertex `0` (interaction `false`, slot `-1`); the cone charts are `t ↦ (1 ± t)/2`.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose
(a Feynman diagram with two univalent vertices joined by one edge). -/
def propagator : propDatum.FeynmanDiagram where
  G := unitInterval
  G₀ := vertices
  label := edgeLabel
  isLocallyConstant_label := isLocallyConstant_edgeLabel
  label_neg := edgeLabel_neg
  vertexLabel := vertexLabel
  cone := cone
  cone_one g e := Subtype.ext ((aff_one _).trans (congrArg Subtype.val (vtx_vertexLabel g)))
  cone_notMem g t e ht h :=
    (mem_edge_iff _).2 (aff_mem_Ioo _ ⟨t.2.1, ht⟩) (Finset.mem_coe.2 h)
  isOpenEmbedding_cone g := by
    let F : ↥(Ioo (0 : ℝ) 1) × propDatum.InteractionFiber (vertexLabel g) → unitInterval :=
      fun w => cone g (⟨w.1.1, Ioo_subset_Ioc_self w.1.2⟩, w.2)
    have hF : Continuous F :=
      (continuous_cone g).comp ((continuous_subtype_val.comp continuous_fst).subtype_mk _
        |>.prodMk continuous_snd)
    have hemb : IsEmbedding F := by
      refine IsEmbedding.of_comp hF continuous_subtype_val ?_
      have h : IsEmbedding fun w : ↥(Ioo (0 : ℝ) 1) × propDatum.InteractionFiber (vertexLabel g) =>
          aff (vertexLabel g) w.1.1 :=
        (affHomeo (vertexLabel g)).isEmbedding.comp (IsEmbedding.subtypeVal.comp
          (Homeomorph.prodUnique _ _).isEmbedding)
      exact h
    refine ⟨hemb, ?_⟩
    convert (isOpen_Ioo.preimage ((continuous_affInv (vertexLabel g)).comp
      continuous_subtype_val) : IsOpen {x : unitInterval | affInv (vertexLabel g) x ∈ Ioo 0 1})
      using 1
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      show affInv (vertexLabel g) (aff (vertexLabel g) w.1.1) ∈ Ioo 0 1
      rw [affInv_aff]
      exact w.1.2
    · intro hx
      exact ⟨(⟨_, hx⟩, default), Subtype.ext (aff_affInv _ _)⟩
  isOpen_range g := by
    rw [range_sumElim_cone]
    exact isOpen_lt continuous_const ((continuous_affInv _).comp continuous_subtype_val)
  isQuotientMap g := by
    have hmem : ∀ x : range (Sum.elim (cone g) fun _ : Unit => (g : unitInterval)),
        affInv (vertexLabel g) x.1 ∈ Ioc (0 : ℝ) 1 := fun x => by
      have := (range_sumElim_cone g).subset x.2
      exact ⟨this, affInv_le_one _ _⟩
    refine IsQuotientMap.of_inverse (f := fun x => Sum.inl (⟨_, hmem x⟩, default)) ?_ ?_ ?_
    · exact continuous_inl.comp ((((continuous_affInv _).comp (continuous_subtype_val.comp
        continuous_subtype_val)).subtype_mk _).prodMk continuous_const)
    · exact (((continuous_cone g).sumElim continuous_const)).rangeFactorization
    · intro x
      exact Subtype.ext (Subtype.ext (aff_affInv _ _))
  edge := edge
  edge_eq g e s hs := by simp only [edge, dif_pos hs]; rfl
  contMDiffOn_edge := contMDiffOn_edge
  mfderiv_edge_ne_zero g e s hs := mfderiv_edge_ne_zero g e hs
  label_edge := edgeLabel_edge

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.Singularity.OneDim
