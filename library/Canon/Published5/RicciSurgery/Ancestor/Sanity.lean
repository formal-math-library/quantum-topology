/-
Tests of the ancestors of a point.
-/
import Canon.Lemmas.Published5.CappedRestrict
import Canon.Lemmas.Published5.FlatCurvature
import Canon.Lemmas.Published5.ReplaceMetric
import Canon.Published5.RicciSurgery.Ancestor
import Canon.Published5.RicciSurgery.SurgeryFlow.Sanity

/-!
# Tests for `Published5.RicciSurgery.SurgeryFlow.IsAncestor`
-/

namespace Published5.RicciSurgery.SurgeryFlow.IsAncestor

universe u

variable {F : SurgeryFlow.{u}} {p q r : F.Point}

/-- Ancestors come earlier. -/
theorem fst_le (h : F.IsAncestor p q) : p.1 ≤ q.1 := by
  induction h with
  | refl => exact le_rfl
  | next _ ih => exact ih.trans (Fin.castSucc_lt_succ).le

/-- The ancestors of an ancestor are ancestors. -/
theorem trans (h : F.IsAncestor p q) (h' : F.IsAncestor q r) : F.IsAncestor p r := by
  induction h' with
  | refl => exact h
  | next _ ih => exact .next ih

/-- A point has no ancestor but itself in its own manifold. -/
theorem eq_of_fst_eq (h : F.IsAncestor p q) (hpq : p.1 = q.1) : p = q := by
  cases h with
  | refl => rfl
  | next h => exact absurd (hpq ▸ h.fst_le) Fin.castSucc_lt_succ.not_ge

/-- The ancestors of a point just after a surgery are the point itself and the ancestors of the
point that was carried over to it. -/
theorem succ_iff {i : Fin F.card} {y : F.carrier i.succ} : F.IsAncestor p ⟨i.succ, y⟩ ↔
    p = ⟨i.succ, y⟩ ∨ ∃ x : F.kept i, F.next i x = y ∧ F.IsAncestor p ⟨i.castSucc, x⟩ := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q : F.Point, q = ⟨i.succ, y⟩ := ⟨_, rfl⟩
    rw [← hq] at h
    cases h with
    | refl => exact .inl hq
    | @next i' x h =>
      obtain ⟨h1, h2⟩ := Sigma.mk.inj hq
      obtain rfl := Fin.succ_injective _ h1
      exact .inr ⟨x, eq_of_heq h2, h⟩
  · rintro (rfl | ⟨x, rfl, h⟩)
    · exact .refl _
    · exact .next h

/-- A point has at most one ancestor in each of the manifolds. -/
theorem left_unique (hp : F.IsAncestor p r) (hq : F.IsAncestor q r) (hpq : p.1 = q.1) : p = q := by
  induction hp with
  | refl => exact (hq.eq_of_fst_eq hpq.symm).symm
  | @next i x h ih =>
    obtain rfl | ⟨x', hx, hq⟩ := succ_iff.1 hq
    · exact absurd (hpq ▸ h.fst_le) Fin.castSucc_lt_succ.not_ge
    · exact ih (F.injective_next i hx ▸ hq)

/-- A point is an ancestor of at most one point in each of the manifolds. -/
theorem right_unique (hq : F.IsAncestor p q) (hr : F.IsAncestor p r) (hqr : q.1 = r.1) : q = r := by
  induction hq generalizing r with
  | refl => exact hr.eq_of_fst_eq hqr
  | @next i x h ih =>
    obtain ⟨j, y⟩ := r
    obtain rfl : i.succ = j := hqr
    obtain rfl | ⟨x', rfl, hr'⟩ := succ_iff.1 hr
    · exact absurd h.fst_le Fin.castSucc_lt_succ.not_ge
    · rw [Subtype.val_injective (eq_of_heq (Sigma.mk.inj (ih hr' rfl)).2)]

/-- Only points that are kept are ancestors of later points. -/
theorem mem_kept {i : Fin F.card} {x : F.carrier i.castSucc} (h : F.IsAncestor ⟨i.castSucc, x⟩ q)
    (hq : i.castSucc < q.1) : x ∈ F.kept i := by
  induction h with
  | refl => exact absurd hq (lt_irrefl _)
  | @next j y h ih =>
    rcases h.fst_le.lt_or_eq with hlt | heq
    · exact ih hlt
    · obtain rfl := Fin.castSucc_injective _ heq
      exact eq_of_heq (Sigma.mk.inj (h.eq_of_fst_eq rfl)).2 ▸ y.2

open Metric Riemannian Set in
/-- Example: a ball in the flat three-torus is thrown away and a new one is glued in. A point
outside the ball survives this surgery, a point of the old ball does not, and a point of the new
ball has no ancestor but itself. -/
theorem exists_isAncestor : ∃ F : SurgeryFlow.{0}, F.card = 1 ∧
    (∃ p q, F.IsAncestor p q ∧ p.1 < q.1) ∧
    (∃ p : F.Point, p.1 = 0 ∧ ∀ q, F.IsAncestor p q → q = p) ∧
    ∃ q : F.Point, q.1 ≠ 0 ∧ ∀ p, F.IsAncestor p q → p = q := by
  have hg {a b : ℝ} (h : a < b) : IsRicciFlowOn
      (homotheticFlow (Manifold.FlatTorus.metric 3) 0) (Icc a b) :=
    isRicciFlowOn_homotheticFlow (hasConstantCurvature_flatTorus 3) ordConnected_Icc
      ⟨a, left_mem_Icc.2 h.le, b, right_mem_Icc.2 h.le, h.ne⟩ fun t _ => by norm_num
  obtain ⟨f, hf, hf0, hfR⟩ := exists_chart_closedBall_subset (E := EuclideanSpace ℝ (Fin 3))
    (0 : Manifold.FlatTorus 3) 2
  obtain ⟨K, e, c, hK, -, -, hc⟩ :=
    exists_isCapped_restrict (Fin 1) one_lt_two hf (ball_subset_closedBall.trans hfR)
  have h0 : (0 : Manifold.FlatTorus 3) ∉ K := hK.ge ⟨0, mem_closedBall_self zero_le_one, hf0⟩
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (c := 3 / 2) (by norm_num)
  have hve : v ∈ e.target := by
    rw [hc.neck_target 0, mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hv]
    norm_num
  have hy : e.symm v ∈ K := (hc.neck_inter 0 _ (e.map_target hve)).2 <| by
    rw [e.right_inv hve, hv]
    norm_num
  let F : SurgeryFlow.{0} := .cons (hg zero_lt_one) (.ofFlow (hg one_lt_two)) rfl
    (φ := (Subtype.val : K → Manifold.FlatTorus 3)) ⟨1, 2, _, _, hc⟩ fun _ _ _ => rfl
  refine ⟨F, rfl, ⟨⟨0, e.symm v⟩, ⟨1, e.symm v⟩,
    .next (F := F) (i := (0 : Fin 1)) (x := ⟨e.symm v, hy⟩) (.refl _),
    (zero_lt_one : (0 : Fin 2) < 1)⟩,
    ⟨⟨0, (0 : Manifold.FlatTorus 3)⟩, rfl, fun q hq => ?_⟩,
    ⟨1, (0 : Manifold.FlatTorus 3)⟩, one_ne_zero (α := Fin 2), fun p hp => ?_⟩
  · rcases hq.fst_le.eq_or_lt with h | h
    · exact (hq.eq_of_fst_eq h).symm
    · exact absurd (mem_kept (F := F) (i := (0 : Fin 1)) hq h) h0
  · obtain h | ⟨x, hx, -⟩ := (succ_iff (F := F) (i := (0 : Fin 1))).1 hp
    · exact h
    · have hx : x.1 = (0 : Manifold.FlatTorus 3) := hx
      exact absurd (hx ▸ x.2) h0

end Published5.RicciSurgery.SurgeryFlow.IsAncestor
