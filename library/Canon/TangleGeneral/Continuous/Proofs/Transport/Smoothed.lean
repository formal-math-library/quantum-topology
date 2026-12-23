import Canon.TangleGeneral.Continuous.Proofs.Transport.Coordinates

/-!
# Tuples from smoothings in coordinates

A smoothing of a tuple in coordinates around it gives a deformation of the tuple inside `ℝ^N`,
with a continuous map back to the tuple by the retraction and projections onto its tangent spaces.
It is roomy, smooth at the time one and does not move where the smoothing does not.

## Main definitions

* `TangleGeneral.Continuous.ChartNhds.smoothed`: the deformation.
* `TangleGeneral.Continuous.ChartNhds.smoothedBack`, `smoothedProj`: the map back and the
  projections.

## Main results

* `TangleGeneral.Continuous.ChartNhds.smoothedProj_spec`: the projections.
* `TangleGeneral.Continuous.ChartNhds.isRoomyFamily_smoothed`: it is roomy.
* `TangleGeneral.Continuous.ChartNhds.exists_smoothed_one_eq_toFamily`: the end.
* `TangleGeneral.Continuous.ChartNhds.smoothed_of_fixed`: where nothing moves.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped ContDiff Topology unitInterval

noncomputable section

namespace TangleGeneral.Continuous.ChartNhds

variable {n d m l N : ℕ} {k : Fin d → ℕ} {G : ParamFamily n d m k (ExtSimplex l)}
  (D : ChartNhds N G) {H : Set (Fin l → ℝ)}
  {Z : Set (((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin l → ℝ) × I))}
  {P : ((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin l → ℝ) × I) →
    (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)}
  (hZ : IsFamilySmoothing n (chartIncl N ⁻¹' G.total)
    {x | (x.1.2, (ExtSimplex.chart l).symm x.2) ∈ G.grid.box} H D.cond Z P)

include hZ in
/-- The points of a smoothing lie in the open sets. -/
theorem exists_nhd_of_mem {z : ((Fin N → ℝ) × (Fin d → ℝ)) × ((Fin l → ℝ) × I)} (hz : z ∈ Z) :
    ∃ β, (z.1, z.2.1) ∈ D.nhd β :=
  mem_iUnion.1 (D.mem_nhd_of_cond _ (hZ.mem z hz).2)

include hZ in
/-- The parts cut out by the open sets are families of bordisms. -/
theorem isParamFamilyIn_smoothed (β : Fin m) :
    IsParamFamilyIn n N (G.grid.pull ⟨Prod.fst, continuous_fst⟩) (smoothedPart N Z (D.nhd β)) :=
  isParamFamilyIn_smoothedPart hZ rfl D.isOpen_nhd D.disjoint_nhd
    (fun _ hz ↦ D.exists_nhd_of_mem hZ hz) (C := D.bound)
    (fun z hz ↦ (D.norm_lt_of_cond _ (hZ.mem z hz).2).le)
    (fun z hz i j hb ↦ D.surjective_of_cond _ (hZ.mem z hz).2 i j
      ⟨(sub_le_self _ (D.margin_pos _).le).trans hb.1,
        hb.2.trans (le_add_of_nonneg_right (D.margin_pos _).le)⟩) β

/-- **The deformation of the tuple.** -/
def smoothed : ParamFamily n d m k (ExtSimplex l × I) :=
  ⟨G.grid.pull ⟨Prod.fst, continuous_fst⟩, fun β ↦ smoothedPart N Z (D.nhd β),
    fun β ↦ ⟨N, D.isParamFamilyIn_smoothed hZ β⟩, fun _ _ hne ↦
      disjoint_left.2 fun _ hp hp' ↦ disjoint_left.1 (D.disjoint_nhd hne) hp.2.2 hp'.2.2⟩

/-- Its points have their coordinates in the smoothing. -/
theorem chartCoord_mem (p : (D.smoothed hZ).total) : chartCoord N p.1 ∈ Z :=
  (mem_iUnion.1 p.2).elim fun _ hβ ↦ hβ.2.1

/-- Forgetting the time they lie in the domain of the retraction. -/
theorem smoothed_mem_dom (p : (D.smoothed hZ).total) :
    ((chartCoord N p.1).1, (chartCoord N p.1).2.1) ∈ D.dom :=
  D.mem_dom_of_cond _ (hZ.mem _ (D.chartCoord_mem hZ p)).2

/-- **The map back to the tuple.** -/
def smoothedBack : C((D.smoothed hZ).total, G.total) :=
  ⟨fun p ↦ ⟨chartIncl N (D.back ((chartCoord N p.1).1, (chartCoord N p.1).2.1),
      (chartCoord N p.1).2.1), D.back_mem _ (D.smoothed_mem_dom hZ p)⟩,
    ((continuous_paramIncl N).comp ((D.continuousOn_back.comp_continuous
      (((continuous_fst.prodMk continuous_snd.fst).comp continuous_chartCoord).comp
        continuous_subtype_val) (D.smoothed_mem_dom hZ)).prodMk
      ((ExtSimplex.chart l).symm.continuous.comp
        ((continuous_snd.fst.comp (continuous_chartCoord (N := N))).comp
          continuous_subtype_val)))).subtype_mk _⟩

/-- **The projections onto the tangent spaces.** -/
def smoothedProj (p : (D.smoothed hZ).total) :
    Canon.Bordism.Ambient d →L[ℝ] Canon.Bordism.Ambient d :=
  (inclLinear d N).comp ((P (chartCoord N p.1)).comp (projLinear d N))

/-- The map back keeps the parameter. -/
theorem smoothedBack_snd (p : (D.smoothed hZ).total) : (D.smoothedBack hZ p).1.2 = p.1.2.1 := by
  simp [smoothedBack, chartIncl, paramIncl_eq, chartCoord]

/-- The projections are continuous. -/
theorem continuous_smoothedProj :
    Continuous fun q : (D.smoothed hZ).total × Canon.Bordism.Ambient d ↦
      D.smoothedProj hZ q.1 q.2 :=
  (inclLinear d N).continuous.comp (Continuous.clm_apply
    (hZ.continuousOn_proj.comp_continuous
      (continuous_chartCoord.comp (continuous_subtype_val.comp continuous_fst))
      fun q ↦ D.chartCoord_mem hZ q.1)
    ((projLinear d N).continuous.comp continuous_snd))

/-- The tangent spaces of the deformation. -/
theorem paramTangent_smoothed (p : (D.smoothed hZ).total) :
    paramTangent (D.smoothed hZ).total p.1 =
      (LinearMap.range (P (chartCoord N p.1)).toLinearMap).map (inclLinear d N).toLinearMap := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  rw [(D.smoothed hZ).paramTangent_total hβ]
  exact paramTangent_smoothedPart hZ (D.isOpen_nhd β) hβ

/-- **The projections are onto the tangent spaces, injective on those at the images.** -/
theorem smoothedProj_spec (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    (p : (D.smoothed hZ).total) :
    (IsIdempotentElem (D.smoothedProj hZ p) ∧ LinearMap.range (D.smoothedProj hZ p).toLinearMap =
        paramTangent (D.smoothed hZ).total p.1) ∧
      InjOn (D.smoothedProj hZ p) (paramTangent G.total (D.smoothedBack hZ p).1) ∧
        (paramTangent G.total (D.smoothedBack hZ p).1).map (D.smoothedProj hZ p).toLinearMap =
          paramTangent (D.smoothed hZ).total p.1 := by
  have hp := D.chartCoord_mem hZ p
  refine ⟨⟨isIdempotentElem_inclLinear_proj (hZ.isIdempotentElem _ hp),
    (range_inclLinear_proj _).trans (D.paramTangent_smoothed hZ p).symm⟩, ?_⟩
  rw [paramTangent_smoothed]
  refine D.injOn_and_map hN (x := ((chartCoord N p.1).1, (chartCoord N p.1).2.1))
    (hZ.mem _ hp).2 ?_
  rw [hZ.range_eq _ hp]
  exact hZ.isFibrewiseSubmanifold.finrank_span_tangentConeAt hp

/-- The members of the deformation are those of the coordinates of the smoothing. -/
theorem member_smoothed (q : ExtSimplex l × I) : (D.smoothed hZ).member q =
    D.member (ExtSimplex.chart l q.1) {e | (e, (ExtSimplex.chart l q.1, q.2)) ∈ Z} :=
  FamilyMember.ext (funext fun i ↦ funext fun j ↦
      congrArg (G.grid.lo i j) (Homeomorph.symm_apply_apply (ExtSimplex.chart l) q.1).symm)
    (funext fun i ↦ funext fun j ↦
      congrArg (G.grid.hi i j) (Homeomorph.symm_apply_apply (ExtSimplex.chart l) q.1).symm)
    rfl

/-- So are their values. -/
theorem memberValues_smoothed {X : Type} (w : G.total → X) (q : ExtSimplex l × I) :
    memberValues (D.smoothed hZ) (fun p ↦ w (D.smoothedBack hZ p)) q =
      D.values w (ExtSimplex.chart l q.1) {e | (e, (ExtSimplex.chart l q.1, q.2)) ∈ Z} :=
  D.memberValues_eq (D.member_smoothed hZ q) fun e he ↦ ⟨D.smoothed_mem_dom hZ ⟨(e, q), he⟩, rfl⟩

/-- A condition on points and values met by the smoothing is met by the deformation. -/
theorem good_smoothed {X : Type}
    {Good : Set (Canon.Bordism.Ambient d) → Canon.Bordism.Ambient d → X → Prop} {w : G.total → X}
    {GoodC : Set ((Fin N → ℝ) × (Fin d → ℝ)) →
      ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) → Prop}
    (hGoodC : ∀ M q, GoodC M q → ∃ h : q ∈ D.dom,
      Good (inclLinear d N '' M) (inclLinear d N q.1) (D.value w ⟨q, h⟩))
    (hgood : ∀ z ∈ Z, GoodC {e | (e, z.2) ∈ Z} (z.1, z.2.1)) (p : (D.smoothed hZ).total) :
    Good ((D.smoothed hZ).member p.1.2).union p.1.1 (w (D.smoothedBack hZ p)) := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨hD, hG⟩ := hGoodC _ _ (hgood _ (D.chartCoord_mem hZ p))
  rw [D.member_smoothed hZ, ← D.inclLinear_image_eq (v := ExtSimplex.chart l p.1.2.1)
    (M := {e | (e, (ExtSimplex.chart l p.1.2.1, p.1.2.2)) ∈ Z})
    fun a ha ↦ D.exists_nhd_of_mem hZ ha, ← inclLinear_projLinear_of_eq_zero hβ.1]
  exact hG

/-- The members are cut with the margins. -/
theorem cuts_smoothed (s : ExtSimplex l) (t : I) :
    ((D.smoothed hZ).member (s, t)).Cuts (D.margin (ExtSimplex.chart l s)) := by
  intro β e he i j hj
  have hb : e.2 i ∈ Icc
      (G.grid.lo i j ((ExtSimplex.chart l).symm (ExtSimplex.chart l s)) -
        D.margin (ExtSimplex.chart l s))
      (G.grid.hi i j ((ExtSimplex.chart l).symm (ExtSimplex.chart l s)) +
        D.margin (ExtSimplex.chart l s)) := by
    rw [Homeomorph.symm_apply_apply]
    exact hj
  change SurjectsOntoTimesFrom (paramTangent (smoothedPart N Z (D.nhd β)) (e, (s, t))) i
  rw [paramTangent_smoothedPart hZ (D.isOpen_nhd β) he]
  exact surjectsOntoTimesFrom_map_range_iff.2
    (D.surjective_of_cond _ (hZ.mem _ he.2.1).2 i j hb)

/-- **It is roomy.** -/
theorem isRoomyFamily_smoothed (hr : IsRoomyFamily G.member) :
    IsRoomyFamily (D.smoothed hZ).member := by
  refine ⟨fun q i ↦ hr.1 q.1 i,
    fun q₀ ↦ ⟨D.margin (ExtSimplex.chart l q₀.1) / 2, half_pos (D.margin_pos _), ?_⟩⟩
  have hev : ∀ᶠ q in 𝓝 q₀,
      D.margin (ExtSimplex.chart l q₀.1) / 2 < D.margin (ExtSimplex.chart l q.1) :=
    (D.margin.continuous.comp
      ((ExtSimplex.chart l).continuous.comp continuous_fst)).continuousAt.eventually_const_lt
      (half_lt_self (D.margin_pos _))
  filter_upwards [hev] with q hs
  exact (D.cuts_smoothed hZ q.1 q.2).mono hs.le

/-- **At the time one it is smooth.** -/
theorem exists_smoothed_one_eq_toFamily
    (hG : ∀ i j, ExtSimplex.IsSmooth (G.grid.lo i j) ∧ ExtSimplex.IsSmooth (G.grid.hi i j)) :
    ∃ p : StablePBordTuple n d m k l,
      p.toFamily.member = fun s ↦ (D.smoothed hZ).member (s, 1) := by
  obtain ⟨p, hp⟩ : ((D.smoothed hZ).pull (⟨fun s ↦ (s, 1), by fun_prop⟩ :
      C(ExtSimplex l, ExtSimplex l × I))).IsSmooth := by
    refine ParamFamily.isSmooth_of_isSmoothFamilyOn (N := N) _ (fun i j ↦ (hG i j).1)
      (fun i j ↦ (hG i j).2) (fun β p hp ↦ hp.1) ?_
    convert hZ.isSmoothFamilyOn_one using 1
    ext x
    simp only [mem_ofPred_eq, ParamFamily.total, mem_iUnion]
    change (∃ β, paramIncl N (x.1, ((ExtSimplex.chart l).symm x.2, (1 : I))) ∈
      smoothedPart N Z (D.nhd β)) ↔ _
    simp only [paramIncl_mem_smoothedPart_iff, Homeomorph.apply_symm_apply]
    refine ⟨fun ⟨β, h⟩ ↦ h.1, fun h ↦ ?_⟩
    obtain ⟨β, hβ⟩ := D.exists_nhd_of_mem hZ h
    exact ⟨β, h, hβ⟩
  exact ⟨p, funext fun s ↦ congrArg (fun G' ↦ ParamFamily.member G' s) hp⟩

/-- **Where the smoothing does not move, the deformation does not.** -/
theorem smoothed_of_fixed (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β)) {s : ExtSimplex l}
    {t : I} (hst : t = 0 ∨ ExtSimplex.chart l s ∈ H) :
    (D.smoothed hZ).member (s, t) = G.member s ∧ ∀ p : (D.smoothed hZ).total, p.1.2 = (s, t) →
      (D.smoothedBack hZ p).1 = (p.1.1, s) ∧
        EqOn (D.smoothedProj hZ p) id (paramTangent G.total (D.smoothedBack hZ p).1) := by
  have hkey : ∀ e', ((e', (ExtSimplex.chart l s, t)) ∈ Z ↔
        (e', ExtSimplex.chart l s) ∈ chartIncl N ⁻¹' G.total) ∧
      ((e', ExtSimplex.chart l s) ∈ chartIncl N ⁻¹' G.total →
        P (e', (ExtSimplex.chart l s, t)) = P (e', (ExtSimplex.chart l s, 0))) := by
    intro e'
    rcases hst with rfl | hH
    · exact ⟨hZ.mem_zero_iff _ _, fun _ ↦ rfl⟩
    · exact ⟨hZ.mem_iff_of_mem _ hH _ _, hZ.proj_eq_of_mem _ hH _ _⟩
  refine ⟨FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦
    mem_smoothedPart_iff_of_fixed hN D.disjoint_nhd (fun γ x hx ↦ D.mem_nhd γ hx)
      (fun e' ↦ (hkey e').1) β e), ?_⟩
  rintro ⟨⟨e, q⟩, hp⟩ rfl
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  have hS : (projLinear d N e, ExtSimplex.chart l s) ∈ chartIncl N ⁻¹' G.total :=
    (hkey _).1.1 hβ.2.1
  have hr0 : D.back (projLinear d N e, ExtSimplex.chart l s) = projLinear d N e := D.back_eq _ hS
  have hz0 : (projLinear d N e, (ExtSimplex.chart l s, (0 : I))) ∈ Z :=
    (hZ.mem_zero_iff _ _).2 hS
  have hback : (D.smoothedBack hZ ⟨(e, (s, t)), hp⟩).1 = (e, s) := by
    change paramIncl N (D.back (projLinear d N e, ExtSimplex.chart l s),
      (ExtSimplex.chart l).symm (ExtSimplex.chart l s)) = _
    rw [hr0, Homeomorph.symm_apply_apply]
    exact paramIncl_projLinear (p := (e, s)) hβ.1
  refine ⟨hback, ?_⟩
  have htan : paramTangent G.total (D.smoothedBack hZ ⟨(e, (s, t)), hp⟩).1 =
      (Submodule.span ℝ (tangentConeAt ℝ
        {e' | (e', ExtSimplex.chart l s) ∈ chartIncl N ⁻¹' G.total} (projLinear d N e))).map
          (inclLinear d N).toLinearMap := by
    rw [← (chartTotal_facts hN).2.2.2 (projLinear d N e, ExtSimplex.chart l s) hS, hback]
    show _ = paramTangent G.total (paramIncl N _)
    rw [Homeomorph.symm_apply_apply, paramIncl_projLinear (p := (e, s)) hβ.1]
  rw [htan, show D.smoothedProj hZ ⟨(e, (s, t)), hp⟩ = (inclLinear d N).comp
      ((P (projLinear d N e, (ExtSimplex.chart l s, (0 : I)))).comp (projLinear d N)) from
    congrArg (fun Q : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ) ↦
      (inclLinear d N).comp (Q.comp (projLinear d N))) ((hkey _).2 hS)]
  refine eqOn_inclLinear_proj (hZ.isIdempotentElem _ hz0) ?_
  rw [hZ.range_eq _ hz0]
  simp only [hZ.mem_zero_iff]

end TangleGeneral.Continuous.ChartNhds
