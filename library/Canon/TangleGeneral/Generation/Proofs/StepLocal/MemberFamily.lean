import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Canon.TangleGeneral.Excision.Proofs.Margins.Regularity
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Member

/-!
# Horizontal points in families of members

In a family of members the horizontal points lie off all intervals, they form a closed part of
the family, and over a compact set of parameters a compact one.  A member of positive dimension
has no isolated point, so a strict extremum of the height has one sign.  In a model with stable
extrema a member has finitely many horizontal points.

## Main results

* `TangleGeneral.Generation.IsHorizontalIn.notMem_interval`, `IsHorizontalIn.mem_Ioo`.
* `TangleGeneral.Generation.isCompact_horizontalIn`, `eventually_horizontal_mem`.
* `TangleGeneral.Generation.exists_ne_mem_part`, `isExtremumIn_iff_eq`.
* `TangleGeneral.Excision.CutModel.HasStableExtrema.finite_horizontal`.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Generation

variable {n k : ℕ} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
  {v : P → FamilyMember (k + 1) 1 K}

/-- A horizontal point of a family lies off all intervals. -/
theorem IsHorizontalIn.notMem_interval (hv : IsMemberFamily n v) {s : P}
    {e : Canon.Bordism.Ambient (k + 1)} (h : IsHorizontalIn (v s) e) (i : Fin (k + 1))
    (j : Fin (K i + 1)) : e.2 i ∉ Icc ((v s).lo i j) ((v s).hi i j) := fun hi ↦ by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  refine h.2 fun w ↦ ?_
  obtain ⟨e', he', hw⟩ := hN.submersive (e, s) h.1 i j hi w
  exact ⟨e', he', fun m hm ↦ hw m ((Fin.le_last i).trans hm)⟩

/-- A horizontal point of a family lies strictly between the outer intervals. -/
theorem IsHorizontalIn.mem_Ioo (hv : IsMemberFamily n v) {s : P}
    {e : Canon.Bordism.Ambient (k + 1)} (h : IsHorizontalIn (v s) e) (i : Fin (k + 1)) :
    e.2 i ∈ Ioo ((v s).hi i 0) ((v s).lo i (Fin.last _)) := by
  have h₀ := h.notMem_interval hv i 0
  have h₁ := h.notMem_interval hv i (Fin.last _)
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  have hb := hN.mem_box (e, s) h.1 i
  exact ⟨not_le.1 fun h' ↦ h₀ ⟨hb.1.le, h'⟩, not_le.1 fun h' ↦ h₁ ⟨h', hb.2.le⟩⟩

/-- Near a point of a family which is not horizontal no point is horizontal. -/
theorem eventually_not_isHorizontalIn (hv : IsMemberFamily n v) {s : P}
    {e : Canon.Bordism.Ambient (k + 1)} (he : e ∈ (v s).part 0) (h : ¬ IsHorizontalIn (v s) e) :
    ∀ᶠ p in 𝓝 (e, s), ¬ IsHorizontalIn (v p.2) p.1 :=
  (Excision.eventually_surjectsOntoTimesFrom_part hv (p := (e, s)) he
    (not_not.1 fun h' ↦ h ⟨he, h'⟩)).mono fun _ hp hh ↦ hh.2 (hp hh.1)

/-- **Over a compact set of parameters the horizontal points form a compact set.** -/
theorem isCompact_horizontalIn [T2Space P] (hv : IsMemberFamily n v) {S : Set P}
    (hS : IsCompact S) :
    IsCompact {p : Canon.Bordism.Ambient (k + 1) × P | p.2 ∈ S ∧ IsHorizontalIn (v p.2) p.1} := by
  have hv' := hv
  obtain ⟨F, hF⟩ := hv
  have hmem : ∀ {e} {s : P}, e ∈ (v s).part 0 ↔ (e, s) ∈ F.part 0 := fun {e s} ↦ by
    rw [← congrFun hF s]
    rfl
  obtain ⟨N, hN⟩ := F.isFamily 0
  obtain ⟨a, ha⟩ : ∃ a : Fin (k + 1) → ℝ, ∀ s ∈ S, ∀ i, a i ≤ F.grid.hi i 0 s := by
    choose a ha using fun i ↦ hS.bddBelow_image (F.grid.hi i 0).continuous.continuousOn
    exact ⟨a, fun s hs i ↦ ha i ⟨s, hs, rfl⟩⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (k + 1) → ℝ, ∀ s ∈ S, ∀ i, F.grid.lo i (Fin.last _) s ≤ b i := by
    choose b hb using fun i ↦
      hS.bddAbove_image (F.grid.lo i (Fin.last _)).continuous.continuousOn
    exact ⟨b, fun s hs i ↦ hb i ⟨s, hs, rfl⟩⟩
  let C : Set ((Fin (k + 1) → ℝ) × P) := (univ.pi fun i ↦ Icc (a i) (b i)) ×ˢ S ∩
    ⋂ i, {q | F.grid.hi i 0 q.2 ≤ q.1 i ∧ q.1 i ≤ F.grid.lo i (Fin.last _) q.2}
  have hC : IsCompact C :=
    ((isCompact_univ_pi fun i ↦ isCompact_Icc).prod hS).inter_right (isClosed_iInter fun i ↦
      (isClosed_le ((F.grid.hi i 0).continuous.comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply i).comp continuous_fst)
        ((F.grid.lo i _).continuous.comp continuous_snd)))
  have hbox : C ⊆ F.grid.box := fun q hq i ↦
    ⟨(F.grid.lo_lt_hi i 0 q.2).trans_le (mem_iInter.1 hq.2 i).1,
      (mem_iInter.1 hq.2 i).2.trans_lt (F.grid.lo_lt_hi i _ q.2)⟩
  refine (hN.proper hC hbox).of_isClosed_subset (isClosed_of_closure_subset fun p hp ↦ ?_) ?_
  · have hsub : {p : Canon.Bordism.Ambient (k + 1) × P | p.2 ∈ S ∧ IsHorizontalIn (v p.2) p.1} ⊆
        F.part 0 ∩ paramTime ⁻¹' C := by
      rintro ⟨e, s⟩ ⟨hs, he⟩
      have hI : ∀ i, e.2 i ∈ Ioo (F.grid.hi i 0 s) (F.grid.lo i (Fin.last _) s) := fun i ↦ by
        have := he.mem_Ioo hv' i
        rwa [← congrFun hF s] at this
      exact ⟨hmem.1 he.1, ⟨⟨fun i _ ↦ ⟨(ha s hs i).trans (hI i).1.le,
        (hI i).2.le.trans (hb s hs i)⟩, hs⟩,
        mem_iInter.2 fun i ↦ ⟨(hI i).1.le, (hI i).2.le⟩⟩⟩
    have hpK := (hN.proper hC hbox).isClosed.closure_subset (closure_mono hsub hp)
    refine ⟨hpK.2.1.2, hmem.2 hpK.1, fun hsur ↦ ?_⟩
    obtain ⟨q, hq, hqh⟩ := (mem_closure_iff_nhds.1 hp _
      (eventually_not_isHorizontalIn hv' (hmem.2 hpK.1) fun h ↦ h.2 hsur))
    exact hq hqh.2
  · rintro ⟨e, s⟩ ⟨hs, he⟩
    have hI : ∀ i, e.2 i ∈ Ioo (F.grid.hi i 0 s) (F.grid.lo i (Fin.last _) s) := fun i ↦ by
      have := he.mem_Ioo hv' i
      rwa [← congrFun hF s] at this
    exact ⟨hmem.1 he.1, ⟨⟨fun i _ ↦ ⟨(ha s hs i).trans (hI i).1.le,
      (hI i).2.le.trans (hb s hs i)⟩, hs⟩, mem_iInter.2 fun i ↦ ⟨(hI i).1.le, (hI i).2.le⟩⟩⟩

/-- Near a parameter the horizontal points stay in an open set which contains those of the
parameter. -/
theorem eventually_horizontal_mem [T2Space P] [WeaklyLocallyCompactSpace P]
    (hv : IsMemberFamily n v) {s : P} {O : Set (Canon.Bordism.Ambient (k + 1) × P)}
    (hO : IsOpen O) (h : ∀ e, IsHorizontalIn (v s) e → (e, s) ∈ O) :
    ∀ᶠ q in 𝓝 s, ∀ e, IsHorizontalIn (v q) e → (e, q) ∈ O := by
  obtain ⟨S, hS, hSn⟩ := exists_compact_mem_nhds s
  have hK := ((isCompact_horizontalIn hv hS).diff hO).image continuous_snd
  have hs : s ∉ Prod.snd ''
      ({p : Canon.Bordism.Ambient (k + 1) × P | p.2 ∈ S ∧ IsHorizontalIn (v p.2) p.1} \ O) := by
    rintro ⟨⟨e, _⟩, ⟨⟨-, he⟩, hO'⟩, rfl⟩
    exact hO' (h e he)
  filter_upwards [hSn, hK.isClosed.isOpen_compl.mem_nhds hs] with q hqS hq e he
  exact by_contra fun hO' ↦ hq ⟨(e, q), ⟨⟨hqS, he⟩, hO'⟩, rfl⟩

/-- A member of a family has no isolated point. -/
theorem exists_ne_mem_part [NeZero n] (hv : IsMemberFamily n v) {s : P}
    {e : Canon.Bordism.Ambient (k + 1)} (he : e ∈ (v s).part 0)
    {U : Set (Canon.Bordism.Ambient (k + 1))} (hU : U ∈ 𝓝 e) :
    ∃ y ∈ U, y ∈ (v s).part 0 ∧ y ≠ e := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  obtain ⟨x, hx⟩ := exists_paramIncl (p := (e, s)) (hN.eq_zero (e, s) he)
  have ht : paramTangent (F.part 0) (e, s) ≠ ⊥ := fun hbot ↦ by
    rw [← hx, paramTangent_paramIncl hN.eq_zero] at hbot
    have h0 := Submodule.map_injective_of_injective
      (f := (inclLinear (k + 1) N).toLinearMap)
      (Function.LeftInverse.injective projLinear_inclLinear)
      (hbot.trans (Submodule.map_bot _).symm)
    have hxM : paramIncl N x ∈ F.part 0 := hx ▸ he
    have := hN.isFibrewiseSubmanifold.finrank_span_tangentConeAt hxM
    rw [h0, finrank_bot] at this
    exact NeZero.ne n this.symm
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ tangentConeAt ℝ {y | (y, s) ∈ F.part 0} e, w ≠ 0 := by
    by_contra! hall
    exact ht (Submodule.span_eq_bot.2 hall)
  obtain ⟨y, hy, hne⟩ :=
    accPt_iff_nhds.1 (AccPt.of_mem_tangentConeAt_ne_zero hw hw0) U hU
  exact ⟨y, hy.1, hy.2, hne⟩

/-- A strict extremum of sign `ε'` is an extremum of sign `ε` exactly for `ε = ε'`. -/
theorem isExtremumIn_iff_eq [NeZero n] (hv : IsMemberFamily n v) {s : P} {ε ε' : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) {c : Canon.Bordism.Ambient (k + 1)}
    (hc : IsHorizontalIn (v s) c) {U : Set (Canon.Bordism.Ambient (k + 1))} (hU : U ∈ 𝓝 c)
    (hstrict : ∀ y ∈ U, y ∈ (v s).part 0 → y ≠ c → ε' * timeHeight c < ε' * timeHeight y) :
    IsExtremumIn ε (v s) c ↔ ε = ε' := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ ⟨hc, ?_⟩⟩
  · obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h.2
    obtain ⟨y, ⟨hyU, hyV⟩, hy, hyc⟩ := exists_ne_mem_part hv hc.1 (inter_mem hU hV)
    have h₁ := hstrict y hyU hy hyc
    have h₂ : ε * timeHeight c ≤ ε * timeHeight y := hVsub ⟨hyV, hy⟩
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;>
      first | exact absurd rfl hne | linarith
  · exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨U, hU, fun y hy ↦
      (eq_or_ne y c).elim (fun e ↦ (congrArg (fun y ↦ ε' * timeHeight y) e).ge)
        fun hyc ↦ (hstrict y hy.1 hy.2 hyc).le⟩

end TangleGeneral.Generation

namespace TangleGeneral.Excision.CutModel.HasStableExtrema

open TangleGeneral.Generation

variable {n k : ℕ} {M : CutModel n (k + 1)} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
  {v : P → M.Member K}

/-- A horizontal point of a member is its only one nearby, and a strict extremum of the height. -/
theorem exists_nhds (hM : M.HasStableExtrema) (hv : M.IsFamily v) {s : P}
    {e : Canon.Bordism.Ambient (k + 1)} (he : IsHorizontalIn (M.base (v s)) e) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ U ∈ 𝓝 e, ∀ y ∈ U, y ∈ (M.base (v s)).part 0 → y ≠ e →
      ¬ IsHorizontalIn (M.base (v s)) y ∧ ε * timeHeight e < ε * timeHeight y := by
  obtain ⟨ε, hε, U, hU, hev, -⟩ := hM hv s e he
  obtain ⟨c, -, -, hc⟩ := hev.self_of_nhds
  obtain rfl : e = c := by_contra fun h ↦ (hc e (mem_of_mem_nhds hU) he.1 h).1 he
  exact ⟨ε, hε, U, hU, hc⟩

/-- A member has finitely many horizontal points. -/
theorem finite_horizontal [T2Space P] (hM : M.HasStableExtrema) (hv : M.IsFamily v) (s : P) :
    {e | IsHorizontalIn (M.base (v s)) e}.Finite := by
  have hc := (isCompact_horizontalIn (M.isMemberFamily hv) (isCompact_singleton (x := s))).image
    continuous_fst
  have hE : Prod.fst '' {p : Canon.Bordism.Ambient (k + 1) × P |
      p.2 ∈ ({s} : Set P) ∧ IsHorizontalIn (M.base (v p.2)) p.1} =
      {e | IsHorizontalIn (M.base (v s)) e} := by
    ext e
    exact ⟨by rintro ⟨⟨e, q⟩, ⟨rfl, h⟩, rfl⟩; exact h, fun h ↦ ⟨(e, s), ⟨rfl, h⟩, rfl⟩⟩
  rw [hE] at hc
  refine hc.finite (isDiscrete_iff_nhdsNE.2 fun e he ↦ ?_)
  obtain ⟨ε, -, U, hU, hUe⟩ := hM.exists_nhds hv he
  refine (Filter.disjoint_iff.2 ⟨U ∩ {e}ᶜ, inter_mem (mem_nhdsWithin_of_mem_nhds hU)
    self_mem_nhdsWithin, _, mem_principal_self _, ?_⟩).eq_bot
  exact disjoint_left.2 fun y hy hyh ↦ (hUe y hy.1 hyh.1 hy.2).1 hyh

end TangleGeneral.Excision.CutModel.HasStableExtrema
