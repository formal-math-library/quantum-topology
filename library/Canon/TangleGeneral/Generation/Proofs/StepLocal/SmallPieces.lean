import Canon.TangleGeneral.Excision.Proofs.Existence
import Canon.TangleGeneral.Excision.Proofs.Top
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberFamily
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Small pieces of members with stable extrema

In a model of members of curves with stable extrema a member has isolated points at each height:
at a point which is not horizontal the height moves along the curve, and at a horizontal one it
has a strict extremum.  So over a compact box the member is thin.  When moreover the members are
determined by their times, small boxes see one extremum of each sign, and every member is
trimmable into the last stage over the members with one extremum.

## Main results

* `TangleGeneral.Generation.eventually_eq_of_tangent`: a linear form which moves along a fibrewise
  curve takes each value once nearby.
* `TangleGeneral.Generation.eventually_timeHeight_ne`: the same for the height in families.
* `TangleGeneral.Excision.CutModel.isThinWindow_half_of_isolated`: isolation makes thin.
* `TangleGeneral.Excision.CutModel.HasStableExtrema.isThinWindow_half`,
  `exists_containsPieces_oneExtremumSub`, `isTrimmable_oneExtremumSub_of_isThinWindow` (any
  dimension), `isTrimmable_oneExtremumSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open scoped Topology

noncomputable section

universe u

namespace TangleGeneral.Generation

section Tangent

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {S : Set (E × P)}

/-- Near a point of a fibrewise curve whose tangent a linear form does not kill, the form takes
the value at the point only there. -/
theorem eventually_eq_of_tangent (hS : IsFibrewiseSubmanifold 1 S) {p : E × P} (hp : p ∈ S)
    (A : E →L[ℝ] ℝ)
    (hA : ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1), A v ≠ 0) :
    ∀ᶠ e in 𝓝 p.1, (e, p.2) ∈ S → A e = A p.1 → e = p.1 := by
  obtain ⟨Φ, L, hΦ, hL, hsnd, hs, hs', hmem⟩ := hS p hp
  set ψ := fun y ↦ (Φ.symm (y, p.2)).1
  set B := fibreDeriv (fun q : E × P ↦ (Φ.symm q).1) (Φ p)
  let y₀ : L := ⟨(Φ p).1, (hmem p hΦ).1 hp⟩
  have hΦp : Φ p = ((Φ p).1, p.2) := Prod.ext rfl (hsnd p hΦ)
  have htgt : ((Φ p).1, p.2) ∈ Φ.target := hΦp ▸ Φ.map_source hΦ
  have hB : HasFDerivAt ψ B (Φ p).1 := by
    rw [show B = fibreDeriv (fun q : E × P ↦ (Φ.symm q).1) ((Φ p).1, p.2) from
      congrArg (fibreDeriv fun q : E × P ↦ (Φ.symm q).1) hΦp]
    exact hs'.hasFDerivAt htgt
  let D : L →L[ℝ] ℝ := A.comp (B.comp L.subtypeL)
  have hD : HasFDerivAt (fun y : L ↦ A (ψ y)) D y₀ :=
    A.hasFDerivAt.comp y₀ (HasFDerivAt.comp (g := ψ) y₀ hB L.subtypeL.hasFDerivAt)
  obtain ⟨v, hv, hAv⟩ := hA
  rw [(span_tangentConeAt_eq_map hp hΦ hsnd hs hs' hmem).1] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have hker : LinearMap.ker (D : L →ₗ[ℝ] ℝ) = ⊥ := LinearMap.ker_eq_bot'.2 fun z hz ↦ by
    have hw0 : (⟨w, hw⟩ : L) ≠ 0 := fun h ↦ hAv (by
      rw [show w = 0 from congrArg Subtype.val h, map_zero, map_zero])
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hL hw0 z
    change D (c • ⟨w, hw⟩) = 0 at hz
    rw [map_smul, smul_eq_mul] at hz
    rcases mul_eq_zero.1 hz with rfl | h
    · exact zero_smul ℝ _
    · exact absurd h hAv
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith (D : L →ₗ[ℝ] ℝ) hker
  have hne := eventually_nhdsWithin_iff.1 (hD.eventually_ne (c := A p.1) ⟨C, hC⟩)
  obtain ⟨O, hO, hOo, hy₀⟩ := _root_.mem_nhds_iff.1 hne
  obtain ⟨O', hO'o, rfl⟩ := isOpen_induced_iff.1 hOo
  have hφ : ContinuousAt (fun e ↦ (Φ (e, p.2)).1) p.1 :=
    continuousAt_fst.comp (ContinuousAt.comp (f := fun e ↦ (e, p.2)) (Φ.continuousAt hΦ)
      (continuous_id.prodMk continuous_const).continuousAt)
  filter_upwards [hφ.eventually (hO'o.mem_nhds hy₀),
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (Φ.open_source.eventually_mem hΦ)] with e he hsrc heS heA
  have hψφ : ψ (Φ (e, p.2)).1 = e := by
    change (Φ.symm ((Φ (e, p.2)).1, p.2)).1 = e
    rw [show ((Φ (e, p.2)).1, p.2) = Φ (e, p.2) from Prod.ext rfl (hsnd _ hsrc).symm,
      Φ.left_inv (show (e, p.2) ∈ Φ.source from hsrc)]
  by_contra hep
  refine hO (show (⟨(Φ (e, p.2)).1, (hmem _ hsrc).1 heS⟩ : L) ∈ Subtype.val ⁻¹' O' from he) ?_ ?_
  · intro h
    refine hep ?_
    rw [← hψφ, show (Φ (e, p.2)).1 = (Φ p).1 from congrArg Subtype.val h]
    change (Φ.symm ((Φ p).1, p.2)).1 = p.1
    rw [← hΦp, Φ.left_inv hΦ]
  · change A (ψ (Φ (e, p.2)).1) = A p.1
    rw [hψφ, heA]

end Tangent

variable {k : ℕ} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
  {v : P → FamilyMember (k + 1) 1 K}

/-- Near a point of a member which is not horizontal the height takes its value only there. -/
theorem eventually_timeHeight_ne (hv : IsMemberFamily 1 v) {s : P}
    {e : Canon.Bordism.Ambient (k + 1)} (he : e ∈ (v s).part 0) (h : ¬ IsHorizontalIn (v s) e) :
    ∀ᶠ y in 𝓝 e, y ∈ (v s).part 0 → timeHeight y = timeHeight e → y = e := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  let A : ((Fin N → ℝ) × (Fin (k + 1) → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (Fin.last k)).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (k + 1) → ℝ))
  have hmem : ∀ y, y ∈ (F.member s).part 0 →
      paramIncl N (projLinear (k + 1) N y, s) = (y, s) := fun y hy ↦
    paramIncl_projLinear (p := (y, s)) (hN.eq_zero (y, s) hy)
  have hS : ((projLinear (k + 1) N e, s) : ((Fin N → ℝ) × (Fin (k + 1) → ℝ)) × P) ∈
      paramIncl N ⁻¹' F.part 0 := by
    rw [mem_preimage, hmem e he]
    exact he
  obtain ⟨w, hw, hw1⟩ := not_not.1 (fun h' ↦ h ⟨he, h'⟩) fun _ ↦ (1 : ℝ)
  change w ∈ paramTangent (F.part 0) (e, s) at hw
  rw [← hmem e he, paramTangent_paramIncl hN.eq_zero] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  have hev := eventually_eq_of_tangent hN.isFibrewiseSubmanifold hS A
    ⟨u, hu, fun h0 ↦ one_ne_zero ((hw1 (Fin.last k) le_rfl).symm.trans h0)⟩
  filter_upwards [(projLinear (k + 1) N).continuous.continuousAt.eventually hev] with y hy hyM hye
  have hyS : paramIncl N (projLinear (k + 1) N y, s) ∈ F.part 0 := by
    rw [hmem y hyM]
    exact hyM
  have := (hmem y hyM).symm.trans
    ((congrArg (fun a ↦ paramIncl N (a, s)) (hy hyS hye)).trans (hmem e he))
  exact congrArg Prod.fst this

/-- A part of a compact set near each point of which it is at most that point is finite. -/
theorem finite_of_isolated {X : Type*} [TopologicalSpace X] {W T : Set X} (hW : IsCompact W)
    (hT : T ⊆ W) (h : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, y ∈ T → y = x) : T.Finite := by
  obtain ⟨t, -, ht⟩ := hW.elim_nhds_subcover (fun x ↦ {y | y ∈ T → y = x}) h
  refine t.finite_toSet.subset fun y hy ↦ ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (hT hy))
  exact (hyx hy) ▸ hx

end TangleGeneral.Generation

namespace TangleGeneral.Excision.CutModel

open TangleGeneral.Generation

variable {k : ℕ} {M : CutModel 1 (k + 1)} {K : Fin (k + 1) → ℕ}

/-- **A member is thin** over its box trimmed by one half when near each of its points no other
point is horizontal or has the same height. -/
theorem isThinWindow_half_of_isolated (v : (M.level K) _⦋0⦌)
    (hiso : ∀ e ∈ (M.base (v.1 (stdSimplex.vertex 0))).part 0, ∀ᶠ y in 𝓝 e,
      y ∈ (M.base (v.1 (stdSimplex.vertex 0))).part 0 →
        (IsHorizontalIn (M.base (v.1 (stdSimplex.vertex 0))) y → y = e) ∧
          (timeHeight y = timeHeight e → y = e)) :
    IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) := by
  intro i y
  refine interior_eq_empty_iff_dense_compl.2
    (Set.Countable.dense_compl ℝ (Set.Finite.countable (Set.Finite.image _ ?_)))
  rcases eq_or_ne i (Fin.last k) with rfl | hi
  · refine finite_of_isolated
      (W := pointsOver (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v))
      (isCompact_pointsOver_half v) (fun e he ↦ he.1) fun e he ↦ ?_
    filter_upwards [hiso e he.1] with z hz hzT
    exact (hz hzT.1.1).1 ⟨hzT.1.1, hzT.2.2⟩
  · refine finite_of_isolated
      (W := pointsOver (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) ∩
        {e | timeHeight e = y (Fin.last k)})
      ((isCompact_pointsOver_half v).inter_right (isClosed_eq
        ((continuous_apply (Fin.last k)).comp continuous_snd) continuous_const))
      (fun e he ↦ ⟨he.1, he.2.1 _ ((Fin.le_last i).lt_of_ne hi)⟩) fun e he ↦ ?_
    filter_upwards [hiso e he.1.1] with z hz hzT
    exact (hz hzT.1.1).2 ((hzT.2.1 _ ((Fin.le_last i).lt_of_ne hi)).trans he.2.symm)

end TangleGeneral.Excision.CutModel

namespace TangleGeneral.Excision.CutModel.HasStableExtrema

open TangleGeneral.Generation

section Curves

variable {k : ℕ} {M : CutModel 1 (k + 1)} (hM : M.HasStableExtrema)

include hM in
/-- The points of a member at each height are isolated. -/
theorem eventually_timeHeight_ne {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
    {v : P → M.Member K} (hv : M.IsFamily v) {s : P} {e : Canon.Bordism.Ambient (k + 1)}
    (he : e ∈ (M.base (v s)).part 0) :
    ∀ᶠ y in 𝓝 e, y ∈ (M.base (v s)).part 0 → timeHeight y = timeHeight e → y = e := by
  by_cases hh : IsHorizontalIn (M.base (v s)) e
  · obtain ⟨ε, -, U, hU, hUe⟩ := hM.exists_nhds hv hh
    filter_upwards [hU] with y hy hyM heq
    by_contra hne
    exact (hUe y hy hyM hne).2.ne (by rw [heq])
  · exact Generation.eventually_timeHeight_ne (M.isMemberFamily hv) he hh

include hM in
/-- The horizontal points of a member are isolated. -/
theorem eventually_horizontal_eq {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
    {v : P → M.Member K} (hv : M.IsFamily v) {s : P} {e : Canon.Bordism.Ambient (k + 1)}
    (he : e ∈ (M.base (v s)).part 0) :
    ∀ᶠ y in 𝓝 e, IsHorizontalIn (M.base (v s)) y → y = e := by
  by_cases hh : IsHorizontalIn (M.base (v s)) e
  · obtain ⟨ε, -, U, hU, hUe⟩ := hM.exists_nhds hv hh
    filter_upwards [hU] with y hy hyh
    by_contra hne
    exact (hUe y hy hyh.1 hne).1 hyh
  · have hpair : Continuous fun y : Canon.Bordism.Ambient (k + 1) ↦ (y, s) :=
      continuous_id.prodMk continuous_const
    exact (hpair.continuousAt.eventually
      (eventually_not_isHorizontalIn (M.isMemberFamily hv) he hh)).mono fun y hy hyh ↦ absurd hyh hy

variable {K : Fin (k + 1) → ℕ}

include hM in
/-- **A member with stable extrema is thin** over its box trimmed by one half. -/
theorem isThinWindow_half (v : (M.level K) _⦋0⦌) :
    IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) :=
  isThinWindow_half_of_isolated v fun _ he ↦
    ((hM.eventually_horizontal_eq v.2 he).and (hM.eventually_timeHeight_ne v.2 he)).mono
      fun _ hy hyM ↦ ⟨hy.1, hy.2 hyM⟩

end Curves

variable {k n : ℕ} {M : CutModel n (k + 1)} (hM : M.HasStableExtrema)
  {K : Fin (k + 1) → ℕ} (hinj : ∀ {K : Fin (k + 1) → ℕ}
    {P : Type} [TopologicalSpace P] {v : P → M.Member K},
  M.IsFamily v → ∀ s, InjOn Prod.snd ((M.base (v s)).part 0))

include hM hinj in
/-- Small boxes of a member see one extremum of each sign. -/
theorem exists_containsPieces_oneExtremumSub (ε : ℝ) (v : (M.level K) _⦋0⦌) :
    ∃ δ > 0, ∀ lo hi : Fin (k + 1) → ℝ, (∀ j, hi j - lo j ≤ δ) → halfLo v ≤ lo →
      hi ≤ halfHi v → ContainsPieces (M.oneExtremumSub ε) 0 (L := op ⦋0⦌) v lo hi := by
  set s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  set μ := M.base (v.1 s₀)
  set W := pointsOver (L := op ⦋0⦌) v s₀ (halfLo v) (halfHi v) with hWdef
  have hnear : ∀ z ∈ {z | z ∈ W ∧ IsExtremumIn ε μ z}, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e ∈ W,
      dist e.2 z.2 ≤ δ → (IsHorizontalIn μ e → e = z) ∧ ε * timeHeight z ≤ ε * timeHeight e := by
    rintro z ⟨hzW, hz⟩
    obtain ⟨ε', -, U, hU, hUz⟩ := hM.exists_nhds v.2 hz.1
    obtain ⟨U', hU', hU'z⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hz.2
    obtain ⟨O, hO, hOo, hzO⟩ := _root_.mem_nhds_iff.1 (inter_mem hU hU')
    have hC : IsCompact (Prod.snd '' (W \ O)) :=
      ((isCompact_pointsOver_half v).diff hOo).image continuous_snd
    have hzC : z.2 ∉ Prod.snd '' (W \ O) := fun ⟨e, ⟨heW, heO⟩, he⟩ ↦
      heO (hinj v.2 s₀ heW.1 hzW.1 he ▸ hzO)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hC.isClosed.isOpen_compl.mem_nhds hzC)
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with δ hδ e heW hed
    have heO : e ∈ O := by_contra fun h ↦
      hball (show dist e.2 z.2 < r from hed.trans_lt hδ) ⟨e, ⟨heW, h⟩, rfl⟩
    refine ⟨fun hh ↦ by_contra fun hne ↦ (hUz e (hO heO).1 heW.1 hne).1 hh, ?_⟩
    exact hU'z ⟨(hO heO).2, heW.1⟩
  have hfin : {z | z ∈ W ∧ IsExtremumIn ε μ z}.Finite :=
    (hM.finite_horizontal v.2 s₀).subset fun z hz ↦ hz.2.1
  obtain ⟨δ, hδ, hpos⟩ := ((hfin.eventually_all.2 hnear).and self_mem_nhdsWithin).exists
  refine ⟨δ, hpos, fun lo hi hlh hlo hhi d L' w c hw hbox s z hz e he ↦ ?_⟩
  have hsub : Subsingleton (Canon.TopologicalSimplex (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  have hws : M.base (w.1 s) =
      regridMember (M.base (w.1 s)).lo (M.base (w.1 s)).hi μ := by
    have h := congrArg M.base (hw.eq_regrid s)
    rw [M.base_regrid, show c s = s₀ from Subsingleton.elim _ _] at h
    exact h
  have hin : ∀ y ∈ timesInside (M.base (w.1 s)).lo (M.base (w.1 s)).hi, y.2 ∈ Icc lo hi :=
    fun y hy ↦ ⟨fun j ↦ (hbox j (Nat.zero_le _) s).1.trans (hy j).1.le,
      fun j ↦ (hy j).2.le.trans (hbox j (Nat.zero_le _) s).2⟩
  rw [hws] at hz he
  obtain ⟨hzI, hzμ⟩ := isExtremumIn_regrid_iff.1 hz
  have hW : ∀ y ∈ μ.part 0, y.2 ∈ Icc lo hi → y ∈ W := fun y hy hyI ↦
    ⟨hy, hlo.trans hyI.1, hyI.2.trans hhi⟩
  have hzbox := hin z hzI
  have hebox := hin e he.2
  obtain ⟨h1, h2⟩ := hδ z ⟨hW z hzμ.1.1 hzbox, hzμ⟩ e (hW e he.1 hebox)
    ((dist_pi_le_iff hpos.le).2 fun j ↦ by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hlh j, hzbox.1 j, hzbox.2 j, hebox.1 j, hebox.2 j])
  refine ⟨fun hh ↦ h1 ?_, h2⟩
  rw [hws] at hh
  exact (isHorizontalIn_regrid_iff.1 hh).2

include hM hinj in
/-- **A thin member is trimmable into the last stage** over the members with one extremum, in any
dimension. -/
theorem isTrimmable_oneExtremumSub_of_isThinWindow (ε : ℝ)
    {d : (Fin (k + 1) → SimplexCategory)ᵒᵖ} (y : (M.diagram.obj d) _⦋0⦌)
    (hthin : IsThinWindow (L := op ⦋0⦌) y (stdSimplex.vertex 0) (halfLo y) (halfHi y)) :
    M.trimming.IsTrimmable (lastStage (M.oneExtremumSub ε)) y := by
  obtain ⟨δ, hδ, hsmall⟩ := hM.exists_containsPieces_oneExtremumSub hinj ε y
  refine isTrimmable_stageTower y hthin hδ fun lo hi hlh hlo hhi d' L' w c hw hbox ↦ ?_
  exact le_smallBase (M.isHereditary_oneExtremumSub ε (i := 0)) w
    (hsmall lo hi hlh hlo hhi w c hw hbox)

/-- **Every member is trimmable into the last stage** over the members with one extremum, in a
model of curves. -/
theorem isTrimmable_oneExtremumSub {k : ℕ} {M : CutModel 1 (k + 1)} (hM : M.HasStableExtrema)
    (hinj : ∀ {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P] {v : P → M.Member K},
      M.IsFamily v → ∀ s, InjOn Prod.snd ((M.base (v s)).part 0))
    (ε : ℝ) {d : (Fin (k + 1) → SimplexCategory)ᵒᵖ} (y : (M.diagram.obj d) _⦋0⦌) :
    M.trimming.IsTrimmable (lastStage (M.oneExtremumSub ε)) y :=
  hM.isTrimmable_oneExtremumSub_of_isThinWindow hinj ε y (hM.isThinWindow_half y)

end TangleGeneral.Excision.CutModel.HasStableExtrema
