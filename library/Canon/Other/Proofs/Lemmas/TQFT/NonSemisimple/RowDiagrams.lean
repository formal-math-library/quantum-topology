import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeAlgebra
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowRelabel

/-!
# Diagrams that cut a row at the ends of a grading sphere

If a colour of a row has two degrees, the identity of the line of its ends is zero. Otherwise one
choice of degrees balances every diagram of two coupons that goes from the row to the ends of a
grading sphere and back.

## Main results

* `Canon.SphereRow.id_endsObject_eq_zero`
* `Canon.SphereRow.exists_degree_couponDiagram`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

open UnrolledWeightModule Skein

variable {r : ℕ} [r.AtLeastTwo]

namespace SphereRow

/-- A line of ends with an end of colour zero is zero. -/
private lemma id_endsObject_of_mem {a : TangleEnd (UnrolledWeightModule r)}
    (ha : 𝟙 a.1 = 0) : ∀ {s : List (TangleEnd (UnrolledWeightModule r))}, a ∈ s →
      𝟙 (endsObject id s) = 0
  | [], h => absurd h List.not_mem_nil
  | b :: s, h => by
    show 𝟙 (endObject id b ⊗ endsObject id s) = 0
    rcases List.mem_cons.1 h with rfl | h
    · have hb : 𝟙 (endObject id a) = 0 := by
        obtain ⟨c, _ | _⟩ := a
        · show 𝟙 (cᘁ : UnrolledWeightModule r) = 0
          rw [← rightAdjointMate_id, ha]
          simp [rightAdjointMate]
        · exact ha
      rw [← id_whiskerRight, hb, MonoidalPreadditive.zero_whiskerRight]
    · rw [← MonoidalCategory.whiskerLeft_id, id_endsObject_of_mem ha h,
        MonoidalPreadditive.whiskerLeft_zero]

/-- If a colour of a row has a degree besides that of the row, the identity of the line of the
ends is zero. -/
theorem id_endsObject_eq_zero {R : SphereRow r}
    (h : ¬ ∀ j g, weightDegree g (R.ends.get j).1 → g = R.degree j) :
    (SlicedTangle.id R.ends : SlicedTangle (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) _ _).eval id (fun _ _ f => f) = 0 := by
  push Not at h
  obtain ⟨j, g, hg, hne⟩ := h
  exact (SlicedTangle.eval_id id _ _).trans (id_endsObject_of_mem
    (id_eq_zero_of_weightDegree hg (R.weightDegree_degree j) hne) (List.get_mem _ _))

variable (r) in
/-- A degree of a colour, if it has one. -/
private def someDegree (A : UnrolledWeightModule r) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  Classical.epsilon fun g => weightDegree g A

private lemma someDegree_get {R : SphereRow r}
    (h : ∀ j g, weightDegree g (R.ends.get j).1 → g = R.degree j) (j : Fin R.ends.length) :
    someDegree r (R.ends.get j).1 = R.degree j :=
  h j _ (Classical.epsilon_spec (p := fun g => weightDegree g (R.ends.get j).1)
    ⟨_, R.weightDegree_degree j⟩)

private lemma weightDegree_someDegree {R : SphereRow r} {e : TangleEnd (UnrolledWeightModule r)}
    (he : e ∈ R.ends) : weightDegree (someDegree r e.1) e.1 := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 he
  exact Classical.epsilon_spec (p := fun g => weightDegree g (R.ends.get j).1)
    ⟨_, R.weightDegree_degree j⟩

private lemma sum_someDegree {R : SphereRow r}
    (h : ∀ j g, weightDegree g (R.ends.get j).1 → g = R.degree j) :
    (R.ends.map fun e => if e.2 then someDegree r e.1 else -someDegree r e.1).sum = 0 := by
  conv_lhs => rw [← List.ofFn_get R.ends]
  rw [List.map_ofFn, List.sum_ofFn]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) R.sum_signedDegree
  simp only [Function.comp_apply, someDegree_get h]

/-- For a row whose colours have one degree each there are degrees of colours, those of the row
among them, with which every diagram of a coupon to the ends of a grading sphere and a coupon
back is balanced. -/
theorem exists_degree_couponDiagram {R : SphereRow r}
    (h : ∀ j g, weightDegree g (R.ends.get j).1 → g = R.degree j) :
    ∃ deg : UnrolledWeightModule r → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ e ∈ R.ends ++ R.ends, ∀ g, weightDegree g e.1 → g = deg e.1) ∧
      ∀ (k : ℤ) (p : endsObject id R.ends ⟶ endsObject id (gradingEnds r k))
        (q : endsObject id (gradingEnds r k) ⟶ endsObject id R.ends),
        (∀ c ∈ ((couponDiagram p).comp (couponDiagram q)).slices,
          ∀ e ∈ c.gen.src ++ c.gen.tgt, weightDegree (deg e.1) e.1) ∧
        (∀ c ∈ ((couponDiagram p).comp (couponDiagram q)).slices,
          (c.gen.src.map fun e => if e.2 then deg e.1 else -deg e.1).sum =
            (c.gen.tgt.map fun e => if e.2 then deg e.1 else -deg e.1).sum) ∧
        ((couponDiagram p).comp (couponDiagram q)).eval id (fun _ _ f => f) = p ≫ q := by
  refine ⟨someDegree r, fun e he g hg => ?_, fun k p q => ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ((List.mem_append.1 he).elim id id)
    rw [h j g hg, someDegree_get h j]
  · obtain ⟨R', hR', -, hdeg, -⟩ := exists_gradingRow k
      (b := fun i : Fin (gradingEnds r k).length => ((i : ℕ) : ℝ))
      fun a b hab => Nat.cast_lt.2 hab
    have hw : ∀ e ∈ gradingEnds r k, weightDegree (someDegree r e.1) e.1 := fun e he =>
      weightDegree_someDegree (hR'.symm ▸ he)
    have hs := sum_someDegree h
    have hs' := sum_someDegree hdeg
    rw [hR'] at hs'
    refine ⟨fun c hc e he => ?_, fun c hc => ?_, ?_⟩
    · simp only [couponDiagram, SlicedTangle.slices_comp, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
      exacts [weightDegree_someDegree he, hw e he, hw e he, weightDegree_someDegree he]
    · simp only [couponDiagram, SlicedTangle.slices_comp, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      exacts [hs.trans hs'.symm, hs'.trans hs.symm]
    · rw [SlicedTangle.eval_comp, eval_couponDiagram, eval_couponDiagram]

end SphereRow

end Canon

end
