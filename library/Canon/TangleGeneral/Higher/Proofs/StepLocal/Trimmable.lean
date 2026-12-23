import Canon.TangleGeneral.Excision.Proofs.SmallPieces
import Canon.TangleGeneral.Higher.Proofs.StepLocal.AtMostOne

/-!
# Thin members have small pieces with at most one new point

In a cut model let the new points of members be sparse along families and let the times determine
the points of each member.  Then over small boxes the pieces of a member have at most one new
point, so a member thin over its half window has a trimming in the last stage of the tower over
the families with at most one new point.  If, thin members being trimmable, the families move,
fixed over the boundary, to trimmable members, as by thinning, these families include locally in
all.

## Main results

* `TangleGeneral.Excision.CutModel.exists_containsPieces_atMostOneSub`.
* `TangleGeneral.Excision.CutModel.isTrimmable_atMostOneSub`.
* `TangleGeneral.Excision.CutModel.isLocal_atMostOneSub_ι`: the locality of one new point.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism
open TangleGeneral.Local (IsLocal)
open scoped Topology unitInterval

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N}
  {S : ∀ {K : Fin N → ℕ}, M.Member K → Canon.Bordism.Ambient N → Prop}
  (hS : M.IsRegridInvariant S) (hsp : M.IsSparse S)
  (hinj : ∀ {K : Fin N → ℕ} {P : Type} [TopologicalSpace P] {v : P → M.Member K},
    M.IsFamily v → ∀ s, InjOn Prod.snd ((M.base (v s)).part 0))

include hsp hinj in
/-- **Small pieces have at most one new point.** -/
theorem exists_containsPieces_atMostOneSub {d : (Fin N → SimplexCategory)ᵒᵖ}
    (v : (M.diagram.obj d) _⦋0⦌) :
    ∃ δ > 0, ∀ lo hi : Fin N → ℝ, (∀ j, hi j - lo j ≤ δ) → halfLo v ≤ lo → hi ≤ halfHi v →
      ContainsPieces (M.atMostOneSub S hS) 0 (L := op ⦋0⦌) v lo hi := by
  have hsub : Subsingleton (Canon.TopologicalSimplex (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  let s₀ : Canon.TopologicalSimplex (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len := stdSimplex.vertex 0
  set W := pointsOver (L := op ⦋0⦌) v s₀ (halfLo v) (halfHi v) with hWdef
  refine exists_containsPieces_of_nhds fun t ht ↦ ?_
  -- a neighbourhood in which at most one point of the member is new
  obtain ⟨O, hO, htO, hone⟩ : ∃ O : Set (Canon.Bordism.Ambient N), IsOpen O ∧
      (∀ e ∈ W, e.2 = t → e ∈ O) ∧
      ∀ y ∈ O ∩ W, ∀ y' ∈ O ∩ W, S (v.1 s₀) y → S (v.1 s₀) y' → y = y' := by
    by_cases hex : ∃ e ∈ W, e.2 = t
    · obtain ⟨e, he, het⟩ := hex
      have huniq : ∀ y ∈ W, y.2 = t → y = e := fun y hy hyt ↦
        hinj v.2 s₀ hy.1 he.1 (hyt.trans het.symm)
      by_cases hs : S (v.1 s₀) e
      · obtain ⟨U, hU, hev⟩ := (hsp (l := 0) v s₀ e he.1).2 hs
        exact ⟨interior U, isOpen_interior,
          fun y hy hyt ↦ huniq y hy hyt ▸ mem_interior_iff_mem_nhds.2 hU, fun y hy y' hy' h h' ↦
            hev.self_of_nhds y (interior_subset hy.1) y' (interior_subset hy'.1) hy.2.1 hy'.2.1
              h h'⟩
      · have hev := (continuous_id.prodMk (continuous_const (y := s₀))).continuousAt.eventually
          ((hsp (l := 0) v s₀ e he.1).1 hs)
        obtain ⟨O, hO, hOo, heO⟩ := eventually_nhds_iff.1 hev
        exact ⟨O, hOo, fun y hy hyt ↦ huniq y hy hyt ▸ heO,
          fun y hy _ _ h _ ↦ absurd h (hO y hy.1 hy.2.1)⟩
    · exact ⟨∅, isOpen_empty, fun e he het ↦ absurd ⟨e, he, het⟩ hex, fun _ hy ↦ absurd hy.1 id⟩
  have hC : IsClosed (Prod.snd '' (W \ O)) :=
    (((isCompact_pointsOver_half v).diff hO).image continuous_snd).isClosed
  refine ⟨(Prod.snd '' (W \ O))ᶜ,
    hC.isOpen_compl.mem_nhds fun ⟨e, he, het⟩ ↦ he.2 (htO e he.1 het), ?_⟩
  intro lo hi hsubset hlo hhi d' L' w c hw hbox s y hy y' hy' hys hys'
  have hin : ∀ {z}, z ∈ (M.base (w.1 s)).part 0 → S (w.1 s) z →
      z ∈ O ∩ W ∧ S (v.1 s₀) z := fun {z} hz hzs ↦ by
    rw [hw.part_eq s, Subsingleton.elim (c s) s₀] at hz
    rw [hw.eq_regrid s, Subsingleton.elim (c s) s₀] at hzs
    replace hzs : S (v.1 s₀) z := (hS _ _ _ z hz.2).1 hzs
    have hb : z.2 ∈ Icc lo hi :=
      ⟨fun j ↦ (hbox j (Nat.zero_le _) s).1.trans (hz.2 j).1.le,
        fun j ↦ (hz.2 j).2.le.trans (hbox j (Nat.zero_le _) s).2⟩
    have hzW : z ∈ W := ⟨hz.1, hlo.trans hb.1, hb.2.trans hhi⟩
    exact ⟨⟨by_contra fun h ↦ hsubset hb ⟨z, ⟨hzW, h⟩, rfl⟩, hzW⟩, hzs⟩
  exact hone y (hin hy hys).1 y' (hin hy' hys').1 (hin hy hys).2 (hin hy' hys').2

include hsp hinj in
/-- A member thin over its half window has a trimming in the last stage over at most one new
point. -/
theorem isTrimmable_atMostOneSub {d : (Fin N → SimplexCategory)ᵒᵖ} (v : (M.diagram.obj d) _⦋0⦌)
    (hthin : IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v)) :
    M.trimming.IsTrimmable (lastStage (M.atMostOneSub S hS)) v := by
  obtain ⟨δ, hδ, h⟩ := exists_containsPieces_atMostOneSub hS hsp hinj v
  exact isTrimmable_stageTower v hthin hδ fun lo hi hd hlo hhi d' L' w c hw hbox ↦
    le_smallBase (i := 0) (isHereditary_atMostOneSub hS) w (h lo hi hd hlo hhi w c hw hbox)

include hsp hinj in
/-- **Locality of one new point.** When, thin members being trimmable, each family whose boundary
is robust moves, fixed over the boundary, to trimmable members, as by thinning, the families with
at most one new point include locally in all families. -/
theorem isLocal_atMostOneSub_ι (hKan : ∀ K, SSet.KanComplex (M.diagram.obj K))
    (hmove : (∀ {d : (Fin N → SimplexCategory)ᵒᵖ} (v : (M.diagram.obj d) _⦋0⦌),
        IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) →
          M.trimming.IsTrimmable (lastStage (M.atMostOneSub S hS)) v) →
      ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (M.diagram.obj K) _⦋l⦌),
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
        (M.trimming.robustUnion (lastStage (M.atMostOneSub S hS))).Mem
          ((M.diagram.obj K).map α.op x)) →
      ∃ Φ : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l) →
          (M.diagram.obj K) _⦋a⦌,
        (∀ {a b : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
          (w : C(Canon.TopologicalSimplex b, I × Canon.TopologicalSimplex l)),
          (M.trimming.pullbacks K).pull u (Φ w) = Φ (w.comp u)) ∧
        (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l)),
          Φ ((ContinuousMap.const _ (0 : I)).prodMk u) = (M.trimming.pullbacks K).pull u x) ∧
        (∀ s : Canon.TopologicalSimplex l, M.trimming.IsTrimmable (lastStage (M.atMostOneSub S hS))
          (Φ (ContinuousMap.const (Canon.TopologicalSimplex 0) ((1 : I), s)))) ∧
        ∀ (t : I) (s : Canon.TopologicalSimplex l), (∃ i, s.1 i = 0) →
          Φ (ContinuousMap.const (Canon.TopologicalSimplex 0) (t, s)) =
            (M.trimming.pullbacks K).pull
              (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x) :
    IsLocal (M.atMostOneSub S hS).ι :=
  isLocal_ι_of_motions (isHereditary_atMostOneSub hS)
    (hasMargin_stageTower_atMostOneSub hS hsp) hKan
    (hmove fun v hv ↦ isTrimmable_atMostOneSub hS hsp hinj v hv)

end TangleGeneral.Excision.CutModel
