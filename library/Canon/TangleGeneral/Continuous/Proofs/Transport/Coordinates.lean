import Canon.Bridge.Proofs.HigherBord.Comparison.FramedMember
import Canon.CobordismLow.Structured.Proofs.Continuous.Transport
import Canon.TangleGeneral.Continuous.Proofs.Smoothing.ChartPart

/-!
# Coordinates around a tuple

A roomy tuple with points in `ℝ^N` has, in `ℝ^N` and the chart of the simplex, disjoint open sets
around its parts, a retraction onto it and an open condition on points and linear maps that is met
by the projections onto its tangent spaces.  A family in these coordinates gives members with
values taken at the retracts, and an open condition on members and their values is open in
coordinates.

## Main definitions

* `TangleGeneral.Continuous.memberValues`: values of a function on a family, member by member.
* `TangleGeneral.Continuous.ChartNhds`: the open sets, the retraction and the condition.
* `TangleGeneral.Continuous.ChartNhds.member`, `values`: members and values given by coordinates.

## Main results

* `TangleGeneral.Continuous.exists_chartNhds`: a roomy tuple has such coordinates.
* `TangleGeneral.Continuous.ChartNhds.isOpen_memberCondition`: an open condition on members and
  values is open in coordinates.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Continuous

variable {n d m l N : ℕ} {k : Fin d → ℕ}

open Classical in
/-- The values of a continuous function on the points of a family, member by member. -/
def memberValues {P X : Type} [TopologicalSpace P] (W : ParamFamily n d m k P)
    (u : W.total → X) (p : P) (e : Canon.Bordism.Ambient d) : Option X :=
  if h : (e, p) ∈ W.total then some (u ⟨(e, p), h⟩) else none

/-- A point of `ℝ^N` and the chart of the simplex, over the simplex. -/
abbrev chartIncl (N : ℕ) (x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) :
    Canon.Bordism.Ambient d × ExtSimplex l :=
  paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)

/-- A point whose heights from `N` on vanish is included from `ℝ^N`. -/
theorem inclLinear_projLinear_of_eq_zero {e : Canon.Bordism.Ambient d}
    (he : ∀ j, N ≤ j → e.1 j = 0) : inclLinear d N (projLinear d N e) = e := by
  have h := paramIncl_projLinear (p := (e, (0 : ℝ))) he
  rw [paramIncl_eq] at h
  exact congrArg Prod.fst h

/-- A projection in `ℝ^N` gives one in the ambient space. -/
theorem isIdempotentElem_inclLinear_proj
    {P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)} (hP : IsIdempotentElem P) :
    IsIdempotentElem ((inclLinear d N).comp (P.comp (projLinear d N))) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change inclLinear d N (P (projLinear d N (inclLinear d N (P (projLinear d N v))))) =
    inclLinear d N (P (projLinear d N v))
  rw [projLinear_inclLinear]
  exact congrArg _ (DFunLike.congr_fun hP.eq _)

/-- The range of a map in `ℝ^N`, taken in the ambient space. -/
theorem range_inclLinear_proj (P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)) :
    LinearMap.range ((inclLinear d N).comp (P.comp (projLinear d N))).toLinearMap =
      (LinearMap.range P.toLinearMap).map (inclLinear d N).toLinearMap := by
  rw [show ((inclLinear d N).comp (P.comp (projLinear d N))).toLinearMap =
      (inclLinear d N).toLinearMap.comp (P.toLinearMap.comp (projLinear d N).toLinearMap) from rfl,
    LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 fun u ↦ ⟨_, projLinear_inclLinear u⟩)]

variable (G : ParamFamily n d m k (ExtSimplex l)) (N)

/-- **Coordinates around a tuple**: disjoint open sets around its parts, a bound on the heights,
margins of the intervals, a retraction and an open condition on points and linear maps, which
keeps to these sets, bounds and margins and is met by the projections onto the tangent spaces of
the tuple, maps with it being injective on the tangent spaces at the retracts. -/
structure ChartNhds where
  /-- The open sets around the parts. -/
  nhd : Fin m → Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))
  isOpen_nhd : ∀ β, IsOpen (nhd β)
  disjoint_nhd : Pairwise (Function.onFun Disjoint nhd)
  mem_nhd : ∀ β, chartIncl N ⁻¹' G.part β ⊆ nhd β
  /-- A bound on the heights. -/
  bound : ℝ
  /-- The margins of the intervals. -/
  margin : C(Fin l → ℝ, ℝ)
  margin_pos : ∀ v, 0 < margin v
  /-- The domain of the retraction. -/
  dom : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))
  isOpen_dom : IsOpen dom
  subset_dom : chartIncl N ⁻¹' G.total ⊆ dom
  /-- The retraction. -/
  back : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) → (Fin N → ℝ) × (Fin d → ℝ)
  continuousOn_back : ContinuousOn back dom
  back_mem : ∀ x ∈ dom, chartIncl N (back x, x.2) ∈ G.total
  back_eq : ∀ x ∈ chartIncl N ⁻¹' G.total, back x = x.1
  /-- The condition on points and linear maps. -/
  cond : Set ((((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) ×
    ((Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)))
  isOpen_cond : IsOpen cond
  mem_cond : ∀ x ∈ chartIncl N ⁻¹' G.total,
    ∀ P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ), IsIdempotentElem P →
      LinearMap.range P.toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ chartIncl N ⁻¹' G.total} x.1) →
        (x, P) ∈ cond
  mem_nhd_of_cond : ∀ z ∈ cond, z.1 ∈ ⋃ β, nhd β
  norm_lt_of_cond : ∀ z ∈ cond, ‖z.1.1.1‖ < bound
  surjective_of_cond : ∀ z ∈ cond, ∀ i j, z.1.1.2 i ∈
    Icc (G.grid.lo i j ((ExtSimplex.chart l).symm z.1.2) - margin z.1.2)
      (G.grid.hi i j ((ExtSimplex.chart l).symm z.1.2) + margin z.1.2) →
    Function.Surjective ((lastTimes N i).comp z.2)
  mem_dom_of_cond : ∀ z ∈ cond, z.1 ∈ dom
  injOn_of_cond : ∀ z ∈ cond, InjOn z.2 (Submodule.span ℝ
    (tangentConeAt ℝ {e | (e, z.1.2) ∈ chartIncl N ⁻¹' G.total} (back z.1)))

variable {G N}

/-- **A roomy tuple with points in `ℝ^N` has coordinates around it.** -/
theorem exists_chartNhds (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    (hr : IsRoomyFamily G.member) : Nonempty (ChartNhds N G) := by
  let ch := ExtSimplex.chart l
  have htoP : Continuous (chartIncl (d := d) (l := l) N) := (continuous_paramIncl N).comp
    (continuous_fst.prodMk (ch.symm.continuous.comp continuous_snd))
  obtain ⟨hS, hSB, hcl, htanS⟩ := chartTotal_facts hN
  obtain ⟨U, hU, hSU, hUd⟩ := exists_disjoint_open_nhds (fun β ↦ chartIncl N ⁻¹' G.part β)
    fun β γ hne ↦ disjoint_left.2 fun x hx hx' ↦ disjoint_left.1 (G.disjoint hne)
      ((hN β).isClosed _ (map_mem_closure htoP hx fun _ h ↦ h) ((hN γ).mem_box _ hx')) hx'
  obtain ⟨C, hC⟩ := exists_forall_height_le G hN
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun v : Fin l → ℝ ↦ {δ : ℝ | 0 < δ ∧ (G.member (ch.symm v)).Cuts δ})
    (fun v ↦ OrdConnected.convex ⟨fun a ha b hb c hc ↦ ⟨ha.1.trans_le hc.1, hb.2.mono hc.2⟩⟩)
    fun v ↦ (hr.2 (ch.symm v)).imp fun c hc ↦
      (ch.symm.continuous.continuousAt.eventually hc.2).mono fun y hy ↦ ⟨hc.1, hy⟩
  obtain ⟨V, r, T₀, hT₀, hrc, hrS, hrid, hST₀, hT₀inj⟩ :=
    exists_isOpen_injOn_tangent hS (isOpen_setOfPred_mem_box G.grid) hSB hcl
  let lo : ∀ i, Fin (k i + 1) → C(Fin l → ℝ, ℝ) := fun i j ↦
    (G.grid.lo i j).comp ⟨ch.symm, ch.symm.continuous⟩ - δ
  let hi : ∀ i, Fin (k i + 1) → C(Fin l → ℝ, ℝ) := fun i j ↦
    (G.grid.hi i j).comp ⟨ch.symm, ch.symm.continuous⟩ + δ
  let T : Set ((((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) ×
      ((Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ))) :=
    {z | z.1 ∈ ⋃ β, U β} ∩ {z | ‖z.1.1.1‖ < C + 1} ∩
      {z | ∀ i j, z.1.1.2 i ∈ Icc (lo i j z.1.2) (hi i j z.1.2) →
        Function.Surjective ((lastTimes N i).comp z.2)} ∩ T₀
  have hT : IsOpen T := (((isOpen_iUnion hU).preimage continuous_fst).inter
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp
      (continuous_fst.comp continuous_fst))) continuous_const) |>.inter
    (isOpen_setOfPred_surjective_lastTimes lo hi)).inter hT₀
  have hST : ∀ x ∈ chartIncl N ⁻¹' G.total,
      ∀ P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ), IsIdempotentElem P →
        LinearMap.range P.toLinearMap =
          Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ chartIncl N ⁻¹' G.total} x.1) →
          (x, P) ∈ T := by
    intro x hx P hP hrange
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (show chartIncl N x ∈ G.total from hx)
    refine ⟨⟨⟨mem_iUnion.2 ⟨β, hSU β hβ⟩,
      (hC (x.1, ch.symm x.2) hx).trans_lt (lt_add_one C)⟩, fun i j hb ↦
        surjectsOntoTimesFrom_map_range_iff.1 ?_⟩, hST₀ x hx P hP hrange⟩
    have hcut : SurjectsOntoTimesFrom (paramTangent (G.part β) (chartIncl N x)) i :=
      (hδ x.2).2 β (chartIncl N x).1 hβ i j hb
    rwa [← G.paramTangent_total hβ, htanS x hx, ← hrange] at hcut
  have hdomV : ∀ x ∈ Prod.fst '' T, x ∈ V := fun x ⟨z, hz, hx⟩ ↦ hx ▸ (hT₀inj z hz.2).1
  have hsub : chartIncl N ⁻¹' G.total ⊆ Prod.fst '' T := fun x hx ↦ by
    set R := Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ chartIncl N ⁻¹' G.total} x.1)
    obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective R.subtype R.ker_subtype
    have hπ : ∀ y : R, π₀ y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
    refine ⟨(x, R.subtypeL.comp π₀.toContinuousLinearMap),
      hST x hx _ (ContinuousLinearMap.ext fun y ↦ congrArg R.subtype (hπ (π₀ y))) ?_, rfl⟩
    exact le_antisymm (by rintro _ ⟨y, rfl⟩; exact (π₀ y).2)
      fun y hy ↦ ⟨y, congrArg Subtype.val (hπ ⟨y, hy⟩)⟩
  exact ⟨{
    nhd := U, isOpen_nhd := hU, disjoint_nhd := hUd, mem_nhd := hSU, bound := C + 1
    margin := δ, margin_pos := fun v ↦ (hδ v).1
    dom := Prod.fst '' T, isOpen_dom := isOpenMap_fst _ hT, subset_dom := hsub
    back := r, continuousOn_back := hrc.mono hdomV, back_mem := fun x hx ↦ hrS x (hdomV x hx)
    back_eq := hrid
    cond := T, isOpen_cond := hT, mem_cond := hST
    mem_nhd_of_cond := fun _ hz ↦ hz.1.1.1, norm_lt_of_cond := fun _ hz ↦ hz.1.1.2
    surjective_of_cond := fun _ hz ↦ hz.1.2, mem_dom_of_cond := fun z hz ↦ ⟨z, hz, rfl⟩
    injOn_of_cond := fun z hz ↦ (hT₀inj z hz.2).2 }⟩

namespace ChartNhds

variable (D : ChartNhds N G) {X : Type}

/-- The value of a function on the tuple at the retract of a point. -/
def value (w : G.total → X) (q : D.dom) : X :=
  w ⟨chartIncl N (D.back q.1, q.1.2), D.back_mem _ q.2⟩

/-- The values at the retracts are continuous. -/
theorem continuous_value [TopologicalSpace X] {w : G.total → X} (hw : Continuous w) :
    Continuous (D.value w) :=
  hw.comp <| (((continuous_paramIncl N).comp
    ((D.continuousOn_back.comp_continuous continuous_subtype_val fun q ↦ q.2).prodMk
      ((ExtSimplex.chart l).symm.continuous.comp
        (continuous_snd.comp continuous_subtype_val))))).subtype_mk _

/-- The member given by a set of coordinates over a point of the chart. -/
def member (v : Fin l → ℝ) (M : Set ((Fin N → ℝ) × (Fin d → ℝ))) : FamilyMember d m k where
  lo i j := G.grid.lo i j ((ExtSimplex.chart l).symm v)
  hi i j := G.grid.hi i j ((ExtSimplex.chart l).symm v)
  part β := {e | (∀ j, N ≤ j → e.1 j = 0) ∧ projLinear d N e ∈ M ∧
    (projLinear d N e, v) ∈ D.nhd β}

open Classical in
/-- Its values at the retracts of its points. -/
def values (w : G.total → X) (v : Fin l → ℝ) (M : Set ((Fin N → ℝ) × (Fin d → ℝ)))
    (e : Canon.Bordism.Ambient d) : Option X :=
  if h : e ∈ (D.member v M).union ∧ (projLinear d N e, v) ∈ D.dom then some (D.value w ⟨_, h.2⟩)
  else none

/-- The points of a member are the points of its coordinates, when these lie in the open sets. -/
theorem inclLinear_image_eq {v : Fin l → ℝ} {M : Set ((Fin N → ℝ) × (Fin d → ℝ))}
    (hM : ∀ a ∈ M, ∃ β, (a, v) ∈ D.nhd β) : inclLinear d N '' M = (D.member v M).union := by
  ext e
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨β, hβ⟩ := hM a ha
    refine mem_iUnion.2 ⟨β, fun j hj ↦ ?_, ?_⟩
    · simp [inclLinear, not_lt.2 hj]
    · rw [projLinear_inclLinear]
      exact ⟨ha, hβ⟩
  · intro he
    obtain ⟨β, h0, he', -⟩ := mem_iUnion.1 he
    exact ⟨_, he', inclLinear_projLinear_of_eq_zero h0⟩

/-- The values of a family whose member is that of coordinates, at the retracts, are the values of
the coordinates. -/
theorem memberValues_eq {P : Type} [TopologicalSpace P] {W : ParamFamily n d m k P}
    {u : W.total → X} {w : G.total → X} {p : P} {v : Fin l → ℝ}
    {M : Set ((Fin N → ℝ) × (Fin d → ℝ))} (hmember : W.member p = D.member v M)
    (hu : ∀ e (he : (e, p) ∈ W.total), ∃ h : (projLinear d N e, v) ∈ D.dom,
      u ⟨(e, p), he⟩ = D.value w ⟨_, h⟩) :
    memberValues W u p = D.values w v M := funext fun e ↦ by
  by_cases he : (e, p) ∈ W.total
  · obtain ⟨hd, hue⟩ := hu e he
    have he' : e ∈ (D.member v M).union ∧ (projLinear d N e, v) ∈ D.dom :=
      ⟨hmember ▸ ParamFamily.mem_union_member.2 he, hd⟩
    simp only [memberValues, values, dif_pos he, dif_pos he', hue]
  · simp only [memberValues, values, dif_neg he]
    rw [dif_neg fun h ↦ he (ParamFamily.mem_union_member.1 (hmember.symm ▸ h.1))]

/-- The coordinates of the tuple give back its members. -/
theorem member_chartTotal (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β)) (v : Fin l → ℝ) :
    D.member v {e | (e, v) ∈ chartIncl N ⁻¹' G.total} =
      G.member ((ExtSimplex.chart l).symm v) := by
  have hto : ∀ {e : Canon.Bordism.Ambient d}, (∀ j, N ≤ j → e.1 j = 0) →
      chartIncl N (projLinear d N e, v) = (e, (ExtSimplex.chart l).symm v) := fun he ↦
    paramIncl_projLinear (p := (_, (ExtSimplex.chart l).symm v)) he
  refine FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ ?_)
  constructor
  · rintro ⟨he, heS, heU⟩
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 (show chartIncl N (projLinear d N e, v) ∈ G.total from heS)
    obtain rfl : γ = β := by_contra fun hne ↦
      disjoint_left.1 (D.disjoint_nhd hne) (D.mem_nhd γ hγ) heU
    exact (show (e, (ExtSimplex.chart l).symm v) ∈ G.part γ from hto he ▸ hγ)
  · intro he
    have h0 : ∀ j, N ≤ j → e.1 j = 0 := (hN β).eq_zero _ he
    have h1 : chartIncl N (projLinear d N e, v) ∈ G.part β := (hto h0).symm ▸ he
    exact ⟨h0, mem_iUnion.2 ⟨β, h1⟩, D.mem_nhd β h1⟩

/-- They give back its values. -/
theorem values_chartTotal (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β)) (w : G.total → X)
    (v : Fin l → ℝ) : D.values w v {e | (e, v) ∈ chartIncl N ⁻¹' G.total} =
      memberValues G w ((ExtSimplex.chart l).symm v) := by
  refine (D.memberValues_eq (D.member_chartTotal hN v).symm fun e he ↦ ?_).symm
  obtain ⟨β, hβ⟩ := mem_iUnion.1 he
  have hpe : chartIncl N (projLinear d N e, v) = (e, (ExtSimplex.chart l).symm v) :=
    paramIncl_projLinear (p := (e, (ExtSimplex.chart l).symm v)) ((hN β).eq_zero _ hβ)
  have hmem : (projLinear d N e, v) ∈ chartIncl N ⁻¹' G.total :=
    show chartIncl N (projLinear d N e, v) ∈ G.total from hpe.symm ▸ he
  refine ⟨D.subset_dom hmem, congrArg w (Subtype.ext ?_)⟩
  change _ = chartIncl N (D.back (projLinear d N e, v), v)
  rw [D.back_eq _ hmem, hpe]

/-- A condition on points and values met by the tuple is met by its coordinates. -/
theorem good_value (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    {Good : Set (Canon.Bordism.Ambient d) → Canon.Bordism.Ambient d → X → Prop} {w : G.total → X}
    (hgood : ∀ p : G.total, Good (G.member p.1.2).union p.1.1 (w p))
    (q : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) (hq : q ∈ chartIncl N ⁻¹' G.total) :
    Good (inclLinear d N '' {e | (e, q.2) ∈ chartIncl N ⁻¹' G.total}) (inclLinear d N q.1)
      (D.value w ⟨q, D.subset_dom hq⟩) := by
  have hM : ∀ a ∈ {e | (e, q.2) ∈ chartIncl N ⁻¹' G.total}, ∃ β, (a, q.2) ∈ D.nhd β :=
    fun a ha ↦ (mem_iUnion.1 (show chartIncl N (a, q.2) ∈ G.total from ha)).imp fun β h ↦
      D.mem_nhd β h
  have he : chartIncl N q = (inclLinear d N q.1, (ExtSimplex.chart l).symm q.2) := paramIncl_eq _
  have hval : D.value w ⟨q, D.subset_dom hq⟩ = w ⟨chartIncl N q, hq⟩ :=
    congrArg w (Subtype.ext (congrArg (fun a ↦ chartIncl N (a, q.2)) (D.back_eq q hq)))
  rw [D.inclLinear_image_eq hM, D.member_chartTotal hN, hval,
    show inclLinear d N q.1 = (chartIncl N q).1 from (congrArg Prod.fst he).symm]
  have h := hgood ⟨chartIncl N q, hq⟩
  rwa [show (chartIncl N q).2 = (ExtSimplex.chart l).symm q.2 from congrArg Prod.snd he] at h

/-- A map which meets the condition carries the tangent space of the tuple at a retract onto its
range, after including into the ambient space. -/
theorem injOn_and_map (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    {x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)}
    {P : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)} (hx : (x, P) ∈ D.cond)
    (hP : Module.finrank ℝ (LinearMap.range P.toLinearMap) = n) :
    InjOn ((inclLinear d N).comp (P.comp (projLinear d N)))
        (paramTangent G.total (chartIncl N (D.back x, x.2)) : Set (Canon.Bordism.Ambient d)) ∧
      (paramTangent G.total (chartIncl N (D.back x, x.2))).map
          ((inclLinear d N).comp (P.comp (projLinear d N))).toLinearMap =
        (LinearMap.range P.toLinearMap).map (inclLinear d N).toLinearMap := by
  obtain ⟨hS, -, -, htanS⟩ := chartTotal_facts hN
  have hmem := D.back_mem _ (D.mem_dom_of_cond _ hx)
  have ht : paramTangent G.total (chartIncl N (D.back x, x.2)) = (Submodule.span ℝ (tangentConeAt ℝ
      {e | (e, x.2) ∈ chartIncl N ⁻¹' G.total} (D.back x))).map (inclLinear d N).toLinearMap :=
    htanS (D.back x, x.2) hmem
  rw [ht]
  exact injOn_and_map_inclLinear (D.injOn_of_cond (x, P) hx) rfl
    ((hS.finrank_span_tangentConeAt (p := (D.back x, x.2)) hmem).trans hP.symm)

/-- **An open condition on members and their values is open in coordinates.** -/
theorem isOpen_memberCondition (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    (Good : Set (Canon.Bordism.Ambient d) → Canon.Bordism.Ambient d → X → Prop) (w : G.total → X)
    (MC : ExtSimplex l → FamilyMember d m k → (Canon.Bordism.Ambient d → Option X) → Prop)
    (hMC : ∀ (P : Type) [TopologicalSpace P] [TopologicalSpace.MetrizableSpace P]
      [WeaklyLocallyCompactSpace P] [LocallyPathConnectedSpace P]
      (φ : C(P, ExtSimplex l)) (W : ParamFamily n d m k P), W.grid = G.grid.pull φ →
      (∀ β, IsParamFamilyIn n N W.grid (W.part β)) → ∀ (ρ : C(W.total, G.total))
        (L : W.total → Canon.Bordism.Ambient d →L[ℝ] Canon.Bordism.Ambient d),
      Continuous (fun q : W.total × Canon.Bordism.Ambient d ↦ L q.1 q.2) →
      (∀ p : W.total, IsIdempotentElem (L p) ∧
        LinearMap.range (L p).toLinearMap = paramTangent W.total p.1) →
      (∀ p : W.total, InjOn (L p) (paramTangent G.total (ρ p).1) ∧
        (paramTangent G.total (ρ p).1).map (L p).toLinearMap = paramTangent W.total p.1) →
      (∀ p : W.total, (ρ p).1.2 = φ p.1.2) →
      (∀ p : W.total, Good (W.member p.1.2).union p.1.1 (w (ρ p))) →
        IsOpen {p | MC (φ p) (W.member p) (memberValues W (fun p ↦ w (ρ p)) p)})
    (GoodC : Set ((Fin N → ℝ) × (Fin d → ℝ)) →
      ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) → Prop)
    (hGoodC : ∀ M q, GoodC M q → ∃ h : q ∈ D.dom,
      Good (inclLinear d N '' M) (inclLinear d N q.1) (D.value w ⟨q, h⟩))
    (P : Type) [TopologicalSpace P] [TopologicalSpace.MetrizableSpace P]
    [WeaklyLocallyCompactSpace P] [LocallyPathConnectedSpace P]
    (φ : P → Fin l → ℝ) (hφ : Continuous φ)
    (S : Set (((Fin N → ℝ) × (Fin d → ℝ)) × P)) (hS : IsFibrewiseSubmanifold n S)
    (A : ((Fin N → ℝ) × (Fin d → ℝ)) × P →
      (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)) (hA : ContinuousOn A S)
    (hT : ∀ z ∈ S, (z.1.2, (ExtSimplex.chart l).symm (φ z.2)) ∈ G.grid.box ∧
      IsIdempotentElem (A z) ∧ LinearMap.range (A z).toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2) ∈ S} z.1) ∧
      ((z.1, φ z.2), A z) ∈ D.cond)
    (hcl : ∀ z ∈ closure S, (z.1.2, (ExtSimplex.chart l).symm (φ z.2)) ∈ G.grid.box → z ∈ S)
    (hgood : ∀ z ∈ S, GoodC {e | (e, z.2) ∈ S} (z.1, φ z.2)) :
    IsOpen {p | MC ((ExtSimplex.chart l).symm (φ p)) (D.member (φ p) {e | (e, p) ∈ S})
      (D.values w (φ p) {e | (e, p) ∈ S})} := by
  let ψ : C(P, ExtSimplex l) :=
    ⟨(ExtSimplex.chart l).symm ∘ φ, (ExtSimplex.chart l).symm.continuous.comp hφ⟩
  have hch : ∀ p, ExtSimplex.chart l (ψ p) = φ p := fun p ↦ Homeomorph.apply_symm_apply _ _
  have hUS : ∀ z ∈ S, ∃ β, (z.1, φ z.2) ∈ D.nhd β := fun z hz ↦
    mem_iUnion.1 (D.mem_nhd_of_cond _ (hT z hz).2.2.2)
  have hWN : ∀ β, IsParamFamilyIn n N (G.grid.pull ψ) (chartPart N ψ S (D.nhd β)) :=
    isParamFamilyIn_chartPart G.grid ψ hS (fun z hz ↦ (hT z hz).1) hcl D.isOpen_nhd D.disjoint_nhd
      (fun z hz ↦ (hUS z hz).imp fun β h ↦ (hch z.2).symm ▸ h)
      (C := D.bound) (fun z hz ↦ (D.norm_lt_of_cond _ (hT z hz).2.2.2).le)
      (fun z hz i j hb ↦ ⟨A z, (hT z hz).2.2.1, D.surjective_of_cond _ (hT z hz).2.2.2 i j
        ⟨(sub_le_self _ (D.margin_pos _).le).trans hb.1,
          hb.2.trans (le_add_of_nonneg_right (D.margin_pos _).le)⟩⟩)
  let W : ParamFamily n d m k P :=
    ⟨G.grid.pull ψ, fun β ↦ chartPart N ψ S (D.nhd β), fun β ↦ ⟨N, hWN β⟩,
      fun β γ hne ↦ disjoint_left.2 fun p hp hp' ↦
        disjoint_left.1 (D.disjoint_nhd hne) hp.2.2 hp'.2.2⟩
  let co : Canon.Bordism.Ambient d × P → ((Fin N → ℝ) × (Fin d → ℝ)) × P :=
    fun p ↦ (projLinear d N p.1, p.2)
  let pt : W.total → ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) :=
    fun p ↦ ((co p.1).1, φ p.1.2)
  have hpt : Continuous pt := ((projLinear d N).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (hφ.comp (continuous_snd.comp continuous_subtype_val))
  have hcoS : ∀ p : W.total, co p.1 ∈ S := fun p ↦
    (mem_iUnion.1 p.2).elim fun β hβ ↦ hβ.2.1
  have hdom : ∀ p : W.total, pt p ∈ D.dom := fun p ↦
    D.mem_dom_of_cond _ (hT _ (hcoS p)).2.2.2
  let ρ : C(W.total, G.total) := ⟨fun p ↦ ⟨chartIncl N (D.back (pt p), (pt p).2),
      D.back_mem _ (hdom p)⟩,
    (((continuous_paramIncl N).comp ((D.continuousOn_back.comp_continuous hpt hdom).prodMk
      ((ExtSimplex.chart l).symm.continuous.comp hpt.snd)))).subtype_mk _⟩
  let L : W.total → Canon.Bordism.Ambient d →L[ℝ] Canon.Bordism.Ambient d := fun p ↦
    (inclLinear d N).comp ((A (co p.1)).comp (projLinear d N))
  have hmember : ∀ p, W.member p = D.member (φ p) {e | (e, p) ∈ S} := fun p ↦
    FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ by
      change _ ∧ _ ∧ (projLinear d N e, ExtSimplex.chart l (ψ p)) ∈ D.nhd β ↔ _
      rw [hch]
      rfl)
  have hWtan : ∀ p : W.total, paramTangent W.total p.1 =
      (LinearMap.range (A (co p.1)).toLinearMap).map (inclLinear d N).toLinearMap := fun p ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    rw [W.paramTangent_total hβ, (hT _ hβ.2.1).2.2.1]
    exact paramTangent_chartPart ψ (D.isOpen_nhd β) hβ
  have hL : Continuous fun q : W.total × Canon.Bordism.Ambient d ↦ L q.1 q.2 :=
    (inclLinear d N).continuous.comp (Continuous.clm_apply (hA.comp_continuous
      ((((projLinear d N).continuous.comp continuous_fst).prodMk continuous_snd).comp
        (continuous_subtype_val.comp continuous_fst)) fun q ↦ hcoS q.1)
      ((projLinear d N).continuous.comp continuous_snd))
  have hW := hMC P ψ W rfl hWN ρ L hL
    (fun p ↦ ⟨isIdempotentElem_inclLinear_proj (hT _ (hcoS p)).2.1,
      (range_inclLinear_proj _).trans (hWtan p).symm⟩)
    (fun p ↦ by
      rw [hWtan]
      refine D.injOn_and_map hN (x := pt p) (hT _ (hcoS p)).2.2.2 ?_
      rw [(hT _ (hcoS p)).2.2.1]
      exact hS.finrank_span_tangentConeAt (hcoS p))
    (fun p ↦ congrArg Prod.snd (paramIncl_eq (P := ExtSimplex l) _)) fun p ↦ by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
      obtain ⟨hd, hg⟩ := hGoodC _ _ (hgood _ (hcoS p))
      rw [hmember, ← D.inclLinear_image_eq (v := φ p.1.2) (M := {e | (e, p.1.2) ∈ S})
        fun a ha ↦ hUS (a, p.1.2) ha, ← inclLinear_projLinear_of_eq_zero hβ.1]
      exact hg
  simp only [hmember, fun p ↦ D.memberValues_eq (u := fun q ↦ w (ρ q)) (hmember p)
    (fun e he ↦ ⟨hdom ⟨(e, p), he⟩, rfl⟩)] at hW
  exact hW

end ChartNhds

end TangleGeneral.Continuous
