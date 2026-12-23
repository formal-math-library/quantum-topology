import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FramingReparam
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalTimes
import Canon.TangleGeneral.Free.Proofs.Adjoints.MemberIntervals
import Canon.TangleGeneral.Free.Proofs.Adjoints.SamePoints
import Canon.TangleGeneral.Free.Proofs.Adjoints.WideMember

/-!
# Members joined to normal members

A member that has the same points at related times has the same tangent spaces at times related
more closely, as small translations keep them related.  So when the times move inside such classes
the label at the moved time is admissible at the original point, and the member is joined to the
one labelled from the moved times.  Squeezes, one direction after the other, then give labels
that are the same at related times, so that every cell is joined to a normal member.

## Main results

* `TangleGeneral.Free.exists_label_comp`: labels read at moved times.
* `TangleGeneral.Free.HasSamePoints.span_tangentConeAt_eq`: the tangent spaces.
* `TangleGeneral.Free.exists_hasSameLabels`: the labels become the same at related times.
* `TangleGeneral.Free.exists_isNormalMember`: every member is joined to a normal one.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism
open TangleGeneral.Continuous HigherBord
open TangleGeneral.Labels (PathSpace labelModel)
open scoped unitInterval Topology ContDiff
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {μ : TangMember π K}

open Classical in
/-- **Labels read at moved times.** When a homotopy of the times from the identity keeps the points
and the tangent spaces of a member, the member is in the component of the one with its points
labelled from the final times. -/
theorem exists_label_comp (hμ : IsMember μ)
    (g : C(I × (Fin (k + n) → ℝ), Fin (k + n) → ℝ)) (hg : ∀ t, g (0, t) = t)
    (hmem : ∀ u, ∀ e ∈ μ.base.union, (e.1, g (u, e.2)) ∈ μ.base.union)
    (htan : ∀ u, ∀ e ∈ μ.base.union,
      Submodule.span ℝ (tangentConeAt ℝ μ.base.union (e.1, g (u, e.2))) =
        Submodule.span ℝ (tangentConeAt ℝ μ.base.union e)) :
    ∃ (τ : TangMember π K) (hτ : IsMember τ),
      SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧ τ.base = μ.base ∧
      ∀ e, τ.label e =
        if e ∈ μ.base.union then μ.label (e.1, g (1, e.2)) else none := by
  let v : I → TangMember π K := fun u ↦
    ⟨μ.base, fun e ↦ if e ∈ μ.base.union then μ.label (e.1, g (u, e.2)) else none⟩
  obtain ⟨w, hw, hwv⟩ := hμ.exists_label
  have hv : IsTangFamily v := by
    refine ⟨hμ.isMemberFamily.comp (ContinuousMap.const I default),
      fun _ ↦ hμ.fst_eq_zero default, fun _ e he ↦ if_neg he,
      ⟨fun p ↦ w ⟨((p.1.1.1, g (p.1.2, p.1.1.2)), default), hmem p.1.2 p.1.1 p.2⟩,
        hw.comp ?_, fun p ↦ ⟨?_, ?_⟩⟩⟩
    · exact (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (g.continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))))).prodMk
        continuous_const).subtype_mk _
    · exact (if_pos p.2).trans
        (hwv ⟨((p.1.1.1, g (p.1.2, p.1.1.2)), default), hmem p.1.2 p.1.1 p.2⟩).1
    · exact htan p.1.2 p.1.1 p.2 ▸
        (hwv ⟨((p.1.1.1, g (p.1.2, p.1.1.2)), default), hmem p.1.2 p.1.1 p.2⟩).2
  have h₀ : v 0 = μ := by
    refine TangMember.ext rfl (funext fun e ↦ ?_)
    by_cases he : e ∈ μ.base.union
    · simp [v, he, hg]
    · simp [v, he, hμ.label_eq_none default e he]
  have hτ : IsMember (v 1) := hv.comp (ContinuousMap.const _ 1)
  refine ⟨v 1, hτ, (π₀_mk_vertex_eq hv (h₀.symm ▸ hμ) hτ).symm.trans ?_, rfl, fun e ↦ rfl⟩
  congr 1
  exact Subtype.ext (funext fun _ ↦ h₀)

/-- A member which has the same points at related times has the same tangent spaces at times
related more closely. -/
theorem HasSamePoints.span_tangentConeAt_eq {r p : ℝ} {L : ℕ}
    (h : HasSamePoints (StepRel p L L) μ) (hrp : r < p) (x : ℕ → ℝ) {t u : Fin (k + n) → ℝ}
    (hR : StepRel r L L t u) :
    Submodule.span ℝ (tangentConeAt ℝ μ.base.union (x, t)) =
      Submodule.span ℝ (tangentConeAt ℝ μ.base.union (x, u)) := by
  have hev : ∀ᶠ w : Ambient (k + n) in 𝓝 0, StepRel p L L (t + w.2) (u + w.2) :=
    (continuous_snd.continuousAt (x := (0 : Ambient (k + n)))).eventually (hR.eventually_add hrp)
  exact congrArg (Submodule.span ℝ) (subset_antisymm
    (tangentConeAt_subset_of_eventually (hev.mono fun w hw ↦ h (x + w.1) _ _ hw))
    (tangentConeAt_subset_of_eventually (hev.mono fun w hw ↦ h (x + w.1) _ _ hw.symm)))

/-- The times of the points of a wide member lie in the open unit cube. -/
theorem IsWideMember.mem_Ioo {q : ℝ} (hq : IsWideMember q μ) (hμ : IsMember μ)
    {e : Ambient (k + n)} (he : e ∈ μ.base.union) (i : Fin (k + n)) : e.2 i ∈ Ioo (0 : ℝ) 1 :=
  hq.mem_timesInside_iff.1 (Labels.union_subset_timesInside hμ.isMemberFamily
    (default : Canon.TopologicalSimplex 0) he) i

/-- Being wide only depends on the intervals. -/
theorem IsWideMember.congr {q : ℝ} {τ : TangMember π K} (hq : IsWideMember q μ)
    (h : τ.base = μ.base) : IsWideMember q τ :=
  ⟨h ▸ hq.lo_zero, h ▸ hq.hi_last, h ▸ hq.le_hi_zero, h ▸ hq.lo_last_le⟩

/-- Moving each point inside its class by a squeeze improves the invariance of the labels by a
step. -/
theorem exists_hasSameLabels_squeezeTime {p q r : ℝ} (hrp : r < p) {L : ℕ} {m : Fin (k + n)}
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hμ : IsMember μ)
    (hq : IsWideMember q μ) (hP : HasSamePoints (StepRel p L L) μ)
    (hself : ∀ t u, (∀ i, t i ∈ Ioo (0 : ℝ) 1) → u ∈ Icc (0 : ℝ) 1 →
      StepRel r L L t (squeezeTime m a b u t))
    {R R' : (Fin (k + n) → ℝ) → (Fin (k + n) → ℝ) → Prop}
    (hR' : ∀ t u, R' t u → StepRel p L L t u)
    (hRR : ∀ t u, R' t u → R (squeezeTime m a b 1 t) (squeezeTime m a b 1 u))
    (hl : HasSameLabels R μ) :
    ∃ (τ : TangMember π K) (hτ : IsMember τ),
      SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧ τ.base = μ.base ∧
      HasSameLabels R' τ := by
  let g : C(I × (Fin (k + n) → ℝ), Fin (k + n) → ℝ) :=
    ⟨fun x ↦ squeezeTime m a b x.1 x.2, (contDiff_squeezeTime (m := m) ha hb).continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))⟩
  have hg : ∀ (u : I), ∀ e ∈ μ.base.union, StepRel r L L e.2 (g (u, e.2)) :=
    fun u e he ↦ hself _ _ (hq.mem_Ioo hμ he) u.2
  obtain ⟨τ, hτ, hcomp, hbase, hlab⟩ := exists_label_comp hμ g (fun t ↦ squeezeTime_zero)
    (fun u e he ↦ hP e.1 _ _ ((hg u e he).mono hrp.le) he)
    fun u e he ↦ (hP.span_tangentConeAt_eq hrp e.1 (hg u e he)).symm
  refine ⟨τ, hτ, hcomp, hbase, fun x t u htu ↦ ?_⟩
  rw [hlab, hlab]
  have hiff : (x, t) ∈ μ.base.union ↔ (x, u) ∈ μ.base.union :=
    ⟨hP x t u (hR' t u htu), hP x u t (hR' t u htu).symm⟩
  by_cases he : (x, t) ∈ μ.base.union
  · rw [if_pos he, if_pos (hiff.1 he)]
    exact hl x _ _ (hRR t u htu)
  · rw [if_neg he, if_neg fun h ↦ he (hiff.2 h)]

/-- **The labels become the same at related times**: a wide member with the same points at related
times is joined to one with the same points and labels that are the same at related times. -/
theorem exists_hasSameLabels {p q r : ℝ} (hr : 1 / 3 < r) (hrp : r < p) (hp : p ≤ 1 / 2) (L : ℕ)
    (hμ : IsMember μ) (hq : IsWideMember q μ) (hP : HasSamePoints (StepRel p L L) μ) :
    ∃ (τ : TangMember π K) (hτ : IsMember τ),
      SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧ τ.base = μ.base ∧
      HasSameLabels (StepRel (1 / 3) L L) τ := by
  have hstep : ∀ m : ℕ, m ≤ k + n → m ≤ L →
      ∃ (τ : TangMember π K) (hτ : IsMember τ),
        SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧ τ.base = μ.base ∧
        HasSameLabels (StepRel (1 / 3) m (k + n)) τ := by
    intro m hmn hmL
    induction m with
    | zero => exact ⟨μ, hμ, rfl, rfl, fun x t u h ↦ by rw [h.eq_of_zero le_rfl]⟩
    | succ m ih =>
      obtain ⟨τ, hτ, hcomp, hbase, hl⟩ := ih (Nat.le_of_succ_le hmn) (Nat.le_of_succ_le hmL)
      obtain ⟨τ', hτ', hcomp', hbase', hl'⟩ := exists_hasSameLabels_squeezeTime hrp (L := L)
        (m := ⟨m, hmn⟩) (contDiff_bandWeight (1 / 3) r)
        ((contDiff_bandWeight (1 / 3) r).comp (contDiff_const.sub contDiff_id)) hτ
        (hq.congr hbase)
        (show HasSamePoints (StepRel p L L) τ by rwa [HasSamePoints, hbase])
        (fun t u ht hu ↦ stepRel_squeezeTime_self hr (by linarith) (by linarith) hmL hu ht)
        (R' := StepRel (1 / 3) (m + 1) (k + n))
        (fun t u h ↦ ⟨h.1, fun j ↦
          ((h.mono (show 1 / 3 ≤ p by linarith)).2 j).imp id
          fun hj ↦ Or.inr ((hj.resolve_left (by omega)).imp
            fun i hi ↦ ⟨hi.1, hi.2.1.trans_le hmL, hi.2.2⟩)⟩)
        (fun t u h ↦ h.squeezeTime_band (m := ⟨m, hmn⟩) le_rfl hr (by linarith)) hl
      exact ⟨τ', hτ', hcomp'.trans hcomp, hbase'.trans hbase, hl'⟩
  rcases lt_or_ge L (k + n) with hLn | hnL
  · obtain ⟨τ, hτ, hcomp, hbase, hl⟩ := hstep L hLn.le le_rfl
    obtain ⟨τ', hτ', hcomp', hbase', hl'⟩ := exists_hasSameLabels_squeezeTime hrp (L := L)
      (m := ⟨L, hLn⟩) (a := 1) (b := 0) contDiff_const contDiff_const hτ
      (hq.congr hbase)
      (show HasSamePoints (StepRel p L L) τ by rwa [HasSamePoints, hbase])
      (fun t u ht hu ↦ stepRel_collapse_self (L := ⟨L, hLn⟩) hu ht)
      (R' := StepRel (1 / 3) L L) (fun t u h ↦ h.mono (by linarith))
      (fun t u h ↦ StepRel.squeezeTime_collapse (L := ⟨L, hLn⟩) h) hl
    exact ⟨τ', hτ', hcomp'.trans hcomp, hbase'.trans hbase, hl'⟩
  · obtain ⟨τ, hτ, hcomp, hbase, hl⟩ := hstep (k + n) le_rfl hnL
    exact ⟨τ, hτ, hcomp, hbase, fun x t u h ↦ hl x t u (h.of_le hnL)⟩

/-- **Every member is joined to a normal one**: with at most two intervals in each direction and
one in those from `L` on, a member is in the component of a normal member at level `L`. -/
theorem exists_isNormalMember {L : ℕ} (hK : ∀ i, K i ≤ 1)
    (hL : ∀ i : Fin (k + n), L ≤ (i : ℕ) → K i = 0) (hμ : IsMember μ) :
    ∃ (τ : TangMember π K) (h : IsNormalMember L τ),
      SSet.π₀.mk (vertex τ h.isMember) = SSet.π₀.mk (vertex μ hμ) := by
  obtain ⟨σ₁, h₁, e₁, q, hq, hq₂, hw⟩ := exists_isWideMember hK hμ
  obtain ⟨p, hp, hpq⟩ := exists_between hq
  obtain ⟨r, hr, hrp⟩ := exists_between hp
  obtain ⟨σ₂, h₂, e₂, hw₂, hP⟩ := exists_hasSamePoints (p := p) (by linarith) hpq hq₂ L hL h₁ hw
  obtain ⟨σ₃, h₃, e₃, hb₃, hl⟩ :=
    exists_hasSameLabels hr hrp (hpq.le.trans hq₂) L h₂ hw₂ hP
  obtain ⟨σ₄, h₄, e₄, hpart, hlab, hlo, hhi⟩ := exists_band hq hK h₃
    (hw₂.congr hb₃)
  have hu : σ₄.base.union = σ₂.base.union := by
    rw [show σ₄.base.union = σ₃.base.union by simp only [FamilyMember.union, hpart], hb₃]
  refine ⟨σ₄, ⟨h₄, hlo, hhi, fun x t u h ht ↦ ?_, fun x t u h ↦ ?_⟩,
    ((e₄.trans e₃).trans e₂).trans e₁⟩
  · rw [hu] at ht ⊢
    exact hP x t u (h.stepRel.mono hp.le) ht
  · rw [hlab]
    exact hl x t u h.stepRel

end TangleGeneral.Free
