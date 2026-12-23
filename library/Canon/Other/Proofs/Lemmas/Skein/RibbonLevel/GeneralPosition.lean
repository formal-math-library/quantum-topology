import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Approximation
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnPass
import Mathlib.Algebra.Polynomial.Roots

/-!
# General position at the heights of events

The events of a layout move horizontally by the powers of a small number. All but finitely many
numbers leave no two segments, and no segment and event, with one `x` at the height of an event.

## Main results

* `Canon.Skein.RibbonLevel.Layout.exists_isNear_apart`: near layouts in general position.
* `Canon.Skein.RibbonLevel.Layout.IsRead.isApart_height`: their charts are apart at the events.
-/

noncomputable section

open Set Polynomial

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable (L : Layout S)

/-- The exponent of the shift of an event. -/
private def exponent (a : S.EventNode) : ℕ := Fintype.equivFin S.EventNode a + 1

private theorem exponent_injective : Function.Injective (exponent (S := S)) := fun _ _ h =>
  (Fintype.equivFin S.EventNode).injective (Fin.ext (Nat.succ_injective h))

/-- The horizontal shift of a node, as a polynomial in the small number. -/
private def shiftPoly : S.Node → ℝ[X]
  | .inl v => X ^ exponent (.inl v)
  | .inr (.inl c) => X ^ exponent (.inr c)
  | .inr (.inr _) => 0

/-- The layout with its events shifted along the first coordinate. -/
private def shifted (c : ℝ) : Layout S :=
  { L with
    vertex := fun v =>
      ((L.vertex v).1 + EuclideanSpace.single 0 (c ^ exponent (.inl v)), (L.vertex v).2)
    coupon := fun b => L.coupon b + EuclideanSpace.single 0 (c ^ exponent (.inr b)) }

private theorem pos_shifted (c : ℝ) (n : S.Node) :
    (L.shifted c).pos n = L.pos n + EuclideanSpace.single 0 ((shiftPoly n).eval c) := by
  rcases n with v | b | i
  · simp [shifted, pos, shiftPoly]
  · simp [shifted, pos, shiftPoly]
  · rcases i with i | i <;> simp [shifted, pos, shiftPoly]

private theorem pos_shifted_one (c : ℝ) (n : S.Node) : (L.shifted c).pos n 1 = L.pos n 1 := by
  simp [pos_shifted]

private theorem height_shifted (c : ℝ) : (L.shifted c).height = L.height := by
  funext a
  rcases a with v | b <;> simp [shifted, height]

private theorem coeff_shiftPoly_event (n : S.Node) (a : S.EventNode) [Decidable
    (n = Shape.eventNode a)] :
    (shiftPoly n).coeff (exponent a) = if n = Shape.eventNode a then 1 else 0 := by
  rcases n with v | b | i
  · rcases a with w | w <;>
      simp [shiftPoly, Shape.eventNode, coeff_X_pow, exponent_injective.eq_iff, eq_comm]
  · rcases a with w | w <;>
      simp [shiftPoly, Shape.eventNode, coeff_X_pow, exponent_injective.eq_iff, eq_comm]
  · rcases a with w | w <;> simp [shiftPoly, Shape.eventNode]

private theorem coeff_shiftPoly_zero (n : S.Node) : (shiftPoly n).coeff 0 = 0 := by
  rcases n with v | b | i <;> simp [shiftPoly, coeff_X_pow, exponent]

/-- The share of an end of a segment at a parameter. -/
private def share (t : ℝ) (b : Bool) : ℝ := if b then t else 1 - t

/-- The first coordinate at a parameter of a segment, as a polynomial in the small number. -/
private def pointPoly (k : Fin S.numSegments) (t : ℝ) : ℝ[X] :=
  C (L.point k t 0) + C (share t false) * shiftPoly (S.node k false) +
    C (share t true) * shiftPoly (S.node k true)

private theorem eval_pointPoly (k : Fin S.numSegments) (t c : ℝ) :
    (L.pointPoly k t).eval c = (L.shifted c).point k t 0 := by
  simp [pointPoly, share, point, dir, pos_shifted]
  ring

variable {L}

/-- Two segments inside whose ends a height lies have one `x` there for finitely many shifts. -/
private theorem pointPoly_ne (hL : L.IsAdmissible) (hR : L.IsRegular)
    (hb : Function.Injective fun i => (L.bottom i).1.1)
    (ht : Function.Injective fun j => (L.top j).1.1)
    (hev : ∀ k, ∃ b a, S.node k b = Shape.eventNode a) {h : ℝ} {k k' : L.Crossing h}
    (hne : k ≠ k') :
    L.pointPoly k.1 (L.paramAt k.1 h) - L.pointPoly k'.1 (L.paramAt k'.1 h) ≠ 0 := by
  classical
  intro h0
  have inner : ∀ k : L.Crossing h, L.paramAt k.1 h ∈ Ioo (0 : ℝ) 1 := fun k => by
    have hd := (L.reaches_of_crossing k).2
    have hm := L.paramAt_mem (L.reaches_of_crossing k)
    have e := L.point_paramAt_one hd h
    refine ⟨hm.1.lt_of_ne fun h' => ?_, hm.2.lt_of_ne fun h' => ?_⟩
    · have := k.2
      rw [← h', point_zero] at e
      rw [e, sub_self, zero_mul] at this
      exact lt_irrefl _ this
    · have := k.2
      rw [h', point_one] at e
      rw [e, sub_self, mul_zero] at this
      exact lt_irrefl _ this
  have hdiff : ∀ k : L.Crossing h, S.node k.1 false ≠ S.node k.1 true := fun k e => by
    have := (L.reaches_of_crossing k).2
    simp [dir, e] at this
  set t := L.paramAt k.1 h
  set t' := L.paramAt k'.1 h
  have hx : L.point k.1 t 0 = L.point k'.1 t' 0 := by
    have := congrArg (fun p : ℝ[X] => p.coeff 0) h0
    simpa [pointPoly, coeff_shiftPoly_zero, sub_eq_zero] using this
  obtain ⟨b, a, hba⟩ := hev k.1
  have hco := congrArg (fun p : ℝ[X] => p.coeff (exponent a)) h0
  have he : exponent a ≠ 0 := by simp [exponent]
  simp only [pointPoly, coeff_sub, coeff_add, coeff_C_of_ne_zero he, coeff_C_mul,
    coeff_shiftPoly_event, coeff_zero, zero_add, sub_eq_zero] at hco
  obtain ⟨hm, hm'⟩ := inner k
  obtain ⟨hn, hn'⟩ := inner k'
  obtain ⟨b', hba', hw⟩ : ∃ b', S.node k'.1 b' = Shape.eventNode a ∧ share t b = share t' b' := by
    cases b
    · have hother : S.node k.1 true ≠ Shape.eventNode a := fun e => hdiff k (hba.trans e.symm)
      rw [if_pos hba, if_neg hother] at hco
      by_cases e0 : S.node k'.1 false = Shape.eventNode a
      · rw [if_pos e0, if_neg fun e => hdiff k' (e0.trans e.symm)] at hco
        exact ⟨false, e0, by simpa [share] using hco⟩
      · by_cases e1 : S.node k'.1 true = Shape.eventNode a
        · rw [if_neg e0, if_pos e1] at hco
          exact ⟨true, e1, by simpa [share] using hco⟩
        · rw [if_neg e0, if_neg e1] at hco
          simp [share, sub_eq_zero] at hco
          linarith
    · have hother : S.node k.1 false ≠ Shape.eventNode a := fun e => hdiff k (e.trans hba.symm)
      rw [if_pos hba, if_neg hother] at hco
      by_cases e0 : S.node k'.1 false = Shape.eventNode a
      · rw [if_pos e0, if_neg fun e => hdiff k' (e0.trans e.symm)] at hco
        exact ⟨false, e0, by simpa [share] using hco⟩
      · by_cases e1 : S.node k'.1 true = Shape.eventNode a
        · rw [if_neg e0, if_pos e1] at hco
          exact ⟨true, e1, by simpa [share] using hco⟩
        · rw [if_neg e0, if_neg e1] at hco
          simp [share] at hco
          linarith
  have split : ∀ (k : Fin S.numSegments) (t : ℝ) (b : Bool) (i : Fin 3), L.point k t i =
      share t b * L.pos (S.node k b) i + (1 - share t b) * L.pos (S.node k (!b)) i := by
    intro k t b i
    cases b <;> simp [point, dir, share] <;> ring_nf
  have hh := L.point_paramAt_one (L.reaches_of_crossing k).2 h
  have hh' := L.point_paramAt_one (L.reaches_of_crossing k').2 h
  rw [split k.1 t b 1, hba] at hh
  rw [split k'.1 t' b' 1, hba', ← hw] at hh'
  rw [split k.1 t b 0, hba, split k'.1 t' b' 0, hba', ← hw] at hx
  have hrest : 1 - share t b ≠ 0 := by cases b <;> simp [share] <;> linarith
  have h1 : L.pos (S.node k.1 (!b)) 1 = L.pos (S.node k'.1 (!b')) 1 :=
    mul_left_cancel₀ hrest (by linarith)
  have h2 : L.pos (S.node k.1 (!b)) 0 = L.pos (S.node k'.1 (!b')) 0 :=
    mul_left_cancel₀ hrest (by linarith)
  have mem : ∀ x, L.pos (Shape.eventNode x) 1 ∈ Ioo (-1 : ℝ) 1 := fun x => by
    rw [← height_eq]
    exact hL.height_mem x
  have hnode : S.node k.1 (!b) = S.node k'.1 (!b') := by
    rcases S.exists_eventNode_or_end (S.node k.1 (!b)) with ⟨x, hx'⟩ | ⟨i, hi⟩ <;>
      rcases S.exists_eventNode_or_end (S.node k'.1 (!b')) with ⟨y, hy'⟩ | ⟨j, hj⟩
    · rw [← hx', ← hy'] at h1 ⊢
      rw [← height_eq, ← height_eq] at h1
      rw [hR h1]
    · rw [← hx', hj] at h1
      have := mem x
      rw [h1] at this
      rcases j with j | j <;> norm_num [pos] at this
    · rw [hi, ← hy'] at h1
      have := mem y
      rw [← h1] at this
      rcases i with i | i <;> norm_num [pos] at this
    · rw [hi, hj] at h1 h2 ⊢
      rcases i with i | i <;> rcases j with j | j <;> norm_num [pos] at h1
      · rw [hb (show (L.bottom i).1.1 = (L.bottom j).1.1 by simpa [pos] using h2)]
      · rw [ht (show (L.top i).1.1 = (L.top j).1.1 by simpa [pos] using h2)]
  have hp : L.point k.1 t = L.point k'.1 t' := by
    ext i
    rw [split k.1 t b i, split k'.1 t' b' i, hba, hba', hnode, hw]
  rcases hL.embedded k.1 k'.1 t ⟨hm.le, hm'.le⟩ t' ⟨hn.le, hn'.le⟩ hp with ⟨e, -⟩ | ⟨c, -, e, -⟩
  · exact hne (Subtype.ext e)
  · change 0 < t at hm
    change t < 1 at hm'
    cases c <;> simp [e] at hm hm'

variable (L) in
/-- A layout has near regular ones in which, at the height of each event, the segments differ in
`x` from one another and from the event. -/
theorem exists_isNear_apart {η : ℝ} (hη : 0 < η)
    (hgood : ∀ L', L.IsNear L' η → L'.IsAdmissible)
    (hb : Function.Injective fun i => (L.bottom i).1.1)
    (ht : Function.Injective fun j => (L.top j).1.1)
    (hev : ∀ k, ∃ b a, S.node k b = Shape.eventNode a) :
    ∃ L', L.IsNear L' η ∧ L'.IsRegular ∧ ∀ a,
      Function.Injective (fun k => (L'.levelAt (L'.height a) k).1.1) ∧
        ∀ k, (L'.levelAt (L'.height a) k).1.1 ≠ L'.pos (Shape.eventNode a) 0 := by
  classical
  obtain ⟨M, hMR, hM⟩ := L.exists_isRegular_isNear (half_pos hη)
  have hMA := hgood M (hM.mono (by linarith))
  let bad : Set ℝ :=
    (⋃ a, ⋃ p : {p : M.Crossing (M.height a) × M.Crossing (M.height a) // p.1 ≠ p.2},
      {c | (M.pointPoly p.1.1.1 (M.paramAt p.1.1.1 (M.height a)) -
        M.pointPoly p.1.2.1 (M.paramAt p.1.2.1 (M.height a))).IsRoot c}) ∪
    ⋃ a, ⋃ k : M.Crossing (M.height a), {c | (M.pointPoly k.1 (M.paramAt k.1 (M.height a)) -
        (C (M.pos (Shape.eventNode a) 0) + shiftPoly (Shape.eventNode a))).IsRoot c}
  have hbad : bad.Finite := by
    refine (finite_iUnion fun a => finite_iUnion fun p => finite_setOfPred_isRoot
      (pointPoly_ne hMA hMR (by rwa [hM.1]) (by rwa [hM.2.1]) hev p.2)).union
      (finite_iUnion fun a => finite_iUnion fun k => finite_setOfPred_isRoot fun h0 => ?_)
    have he : exponent a ≠ 0 := by simp [exponent]
    have hco := congrArg (fun p : ℝ[X] => p.coeff (exponent a)) h0
    simp only [pointPoly, coeff_sub, coeff_add, coeff_C_of_ne_zero he, coeff_C_mul,
      coeff_shiftPoly_event, coeff_zero, zero_add] at hco
    have off : ∀ b, S.node k.1 b ≠ Shape.eventNode a := fun b e => by
      have := k.2
      cases b <;> simp [e, height_eq] at this
    simp [off] at hco
  obtain ⟨c, ⟨hc0, hc1⟩, hcb⟩ :=
    ((Ioo_infinite (lt_min (half_pos hη) one_pos)).sdiff hbad).nonempty
  have small : ∀ a : S.EventNode, ‖(EuclideanSpace.single 0 (c ^ exponent a) : Point)‖ < η / 2 :=
    fun a => by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
      refine lt_of_le_of_lt ?_ (hc1.trans_le (min_le_left _ _))
      exact pow_le_of_le_one hc0.le (hc1.le.trans (min_le_right _ _)) (by simp [exponent])
  have hnear : M.IsNear (M.shifted c) (η / 2) := by
    refine ⟨rfl, rfl, fun v => ?_, fun b => ?_⟩
    · rw [Prod.dist_eq]
      simpa [shifted, hη] using small (.inl v)
    · simpa [shifted] using small (.inr b)
  refine ⟨M.shifted c, by simpa using hM.trans hnear, ?_, fun a => ?_⟩
  · rw [IsRegular, height_shifted]
    exact hMR
  simp only [bad, mem_union, mem_iUnion, not_or, not_exists] at hcb
  have cross : ∀ k : (M.shifted c).Crossing ((M.shifted c).height a),
      ∃ k' : M.Crossing (M.height a), k'.1 = k.1 ∧ ((M.shifted c).levelAt _ k).1.1 =
        (M.pointPoly k'.1 (M.paramAt k'.1 (M.height a))).eval c := fun k => by
    have := k.2
    simp only [pos_shifted_one, height_shifted] at this
    refine ⟨⟨k.1, this⟩, rfl, ?_⟩
    rw [eval_pointPoly]
    simp [levelAt, levelPoint, planeCoords, paramAt, dir, pos_shifted_one, height_shifted]
  constructor
  · intro k₁ k₂ he
    obtain ⟨k, hk, ek⟩ := cross k₁
    obtain ⟨k', hk', ek'⟩ := cross k₂
    by_contra hne
    refine hcb.1 a ⟨(k, k'), fun e => hne (Subtype.ext (hk.symm.trans
      ((congrArg Subtype.val e).trans hk')))⟩ ?_
    simp only [mem_ofPred_eq, IsRoot.def, eval_sub, sub_eq_zero, ← ek, ← ek']
    exact he
  · intro k₁ he
    obtain ⟨k, -, ek⟩ := cross k₁
    refine hcb.2 a k ?_
    simp only [mem_ofPred_eq, IsRoot.def, eval_sub, eval_add, eval_C, sub_eq_zero, ← ek, he]
    simp [pos_shifted]

/-- At a passing vertex where no strand begins, segments apart from one another and from the
vertex make the chart apart. -/
theorem IsRead.isApart_height {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}
    (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hs : L.HasSlopes) (hreg : L.IsRegular)
    {a : S.EventNode} {x : TangleEnd κ} (hg : (L.eventAt a).event = .pass x)
    (hlo : ∀ i, C.lo i ≠ L.height a)
    (h₁ : Function.Injective fun k => (L.levelAt (L.height a) k).1.1)
    (h₂ : ∀ k, (L.levelAt (L.height a) k).1.1 ≠ L.pos (Shape.eventNode a) 0) :
    C.IsApart (L.height a) := by
  have key : ∀ i, L.height a ∈ Icc (C.lo i) (C.hi i) →
      (∃ k : L.Crossing (L.height a), strand k.1 = i ∧
        (L.levelAt (L.height a) k).1.1 = C.place i (L.height a) 0) ∨
      ∃ j, strand ((L.eventAt a).below j) = i ∧
        C.place i (L.height a) 0 = L.pos (Shape.eventNode a) 0 := fun i hi => by
    rcases hR.crossing_or_below hL hs hreg (hi.1.lt_of_ne (hlo i)) hi.2 with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · refine .inl ⟨k, rfl, ?_⟩
      rw [levelAt, hR.levelPoint_fst (L.reaches_of_crossing k)]
      simp [planeCoords]
    · exact .inr ⟨j, rfl, by rw [(hR.leg_below hL hs j).2.2]⟩
  intro i j hi hj hx
  rcases key i hi with ⟨k, rfl, ek⟩ | ⟨b, rfl, eb⟩ <;>
    rcases key j hj with ⟨k', rfl, ek'⟩ | ⟨b', rfl, eb'⟩
  · exact congrArg (fun k => strand k.1) (h₁ (ek.trans (hx.trans ek'.symm)))
  · exact absurd (ek.trans (hx.trans eb')) (h₂ k)
  · exact absurd (ek'.trans (hx.symm.trans eb)) (h₂ k')
  · have hb : ∀ b : Fin (L.eventAt a).event.src.length, (b : ℕ) = 0 := fun b => by
      have := b.2
      simp only [hg] at this
      simpa [Event.src] using this
    rw [Fin.ext ((hb b).trans (hb b').symm)]

end Layout

end Canon.Skein.RibbonLevel

end
