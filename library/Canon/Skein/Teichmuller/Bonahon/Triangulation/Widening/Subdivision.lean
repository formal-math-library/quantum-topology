import Canon.Skein.Teichmuller.Bonahon.Triangulation


noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace TriangulationWideningSubdivision

abbrev oneTriangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

theorem eqvGen_map {α β : Type*} {r : α → α → Prop} (φ : α → β)
    (h : ∀ x y, r x y → φ x = φ y) {x y : α} (hxy : Relation.EqvGen r x y) : φ x = φ y := by
  induction hxy with
  | rel x y hr => exact h x y hr
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem triangleEdge_apply (i : Fin 3) (t : I) : ((triangleEdge i t).1 : Fin 3 → ℝ) =
    (1 - (t : ℝ)) • (Pi.single i 1 : Fin 3 → ℝ) + (t : ℝ) • (Pi.single (i + 1) 1 : Fin 3 → ℝ) :=
  rfl

theorem subdivide_side_inr (Δ : CombinatorialTriangulation) (T : Δ.Face) (k i : Fin 3)
    (hi : i ≠ 0) : (Δ.subdivide T).side (.inr k) i = .inr (k - i) := by
  show Δ.subdivideSide T (.inr k) i = _
  simp only [subdivideSide, Sum.elim_inr, if_neg hi]

def subAff (m : Fin 3) (p : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ :=
  p.1 0 • (Pi.single m 1 : Fin 3 → ℝ) + p.1 1 • (Pi.single (m + 1) 1 : Fin 3 → ℝ) +
    (p.1 2 / 3) • (fun _ => 1 : Fin 3 → ℝ)

theorem subAff_zero (m : Fin 3) (p : stdSimplex ℝ (Fin 3)) :
    subAff m p m = p.1 0 + p.1 2 / 3 := by
  fin_cases m <;> simp only [subAff, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
    not_false_eq_true]

theorem subAff_one (m : Fin 3) (p : stdSimplex ℝ (Fin 3)) :
    subAff m p (m + 1) = p.1 1 + p.1 2 / 3 := by
  fin_cases m <;> simp only [subAff, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceAdd, Fin.reduceEq, zero_add, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq,
    one_ne_zero, not_false_eq_true]

theorem subAff_two (m : Fin 3) (p : stdSimplex ℝ (Fin 3)) :
    subAff m p (m + 2) = p.1 2 / 3 := by
  fin_cases m <;> simp only [subAff, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_of_ne, smul_eq_mul, mul_zero, mul_one, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true]

theorem continuous_subAff (m : Fin 3) : Continuous (subAff m) :=
  ((((continuous_apply 0).comp continuous_subtype_val).smul continuous_const).add
    (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const)).add
    ((((continuous_apply 2).comp continuous_subtype_val).div_const 3).smul continuous_const)

theorem stdSimplex_sum (p : stdSimplex ℝ (Fin 3)) : p.1 0 + p.1 1 + p.1 2 = 1 := by
  have h := p.2.2
  rwa [Fin.sum_univ_three] at h

theorem subAff_mem (m : Fin 3) (p : stdSimplex ℝ (Fin 3)) : subAff m p ∈ stdSimplex ℝ (Fin 3) := by
  have h0 := p.2.1 0
  have h1 := p.2.1 1
  have h2 := p.2.1 2
  have hs := stdSimplex_sum p
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases m <;> fin_cases j <;> simp only [subAff, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true] <;> linarith
  · fin_cases m <;> simp only [subAff, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Fin.sum_univ_three] <;> linarith

theorem fin3_add_two (m : Fin 3) : m + 1 + 2 = m := by
  fin_cases m <;> rfl

theorem fin3_add_one_add_one (m : Fin 3) : m + 1 + 1 = m + 2 := by
  fin_cases m <;> rfl

theorem subAff_injective (m : Fin 3) {p q : stdSimplex ℝ (Fin 3)} (h : subAff m p = subAff m q) :
    p = q := by
  have e0 := congrFun h m
  have e1 := congrFun h (m + 1)
  have e2 := congrFun h (m + 2)
  rw [subAff_zero, subAff_zero] at e0
  rw [subAff_one, subAff_one] at e1
  rw [subAff_two, subAff_two] at e2
  apply Subtype.ext
  funext j
  fin_cases j
  · show p.1 0 = q.1 0
    linarith
  · show p.1 1 = q.1 1
    linarith
  · show p.1 2 = q.1 2
    linarith

theorem subAff_adj (m : Fin 3) {p q : stdSimplex ℝ (Fin 3)} (h : subAff m p = subAff (m + 1) q) :
    ∃ t : I, p = triangleEdge 1 t ∧ q = triangleEdge 2 (σ t) := by
  have e0 := congrFun h m
  have e1 := congrFun h (m + 1)
  have e2 := congrFun h (m + 2)
  have a0 : subAff (m + 1) q m = q.1 2 / 3 := by
    have := subAff_two (m + 1) q
    rwa [fin3_add_two] at this
  have a2 : subAff (m + 1) q (m + 2) = q.1 1 + q.1 2 / 3 := by
    have := subAff_one (m + 1) q
    rwa [fin3_add_one_add_one] at this
  rw [subAff_zero, a0] at e0
  rw [subAff_one, subAff_zero] at e1
  rw [subAff_two, a2] at e2
  have hp0 := p.2.1 0
  have hp1 := p.2.1 1
  have hp2 := p.2.1 2
  have hq0 := q.2.1 0
  have hq1 := q.2.1 1
  have hq2 := q.2.1 2
  have hp := stdSimplex_sum p
  have hq := stdSimplex_sum q
  refine ⟨⟨p.1 2, hp2, by linarith⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [triangleEdge_apply]
    funext j
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
      not_false_eq_true] <;> linarith
  · apply Subtype.ext
    rw [triangleEdge_apply]
    funext j
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, one_ne_zero,
      not_false_eq_true, coe_symm_eq, sub_sub_cancel] <;> linarith

theorem subAff_triangleEdge_one (m : Fin 3) (t : I) :
    subAff m (triangleEdge 1 t) = subAff (m + 1) (triangleEdge 2 (σ t)) := by
  funext j
  simp only [subAff, triangleEdge_apply, coe_symm_eq]
  fin_cases m <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, zero_smul, sub_sub_cancel]

theorem subAff_triangleEdge_zero (m : Fin 3) (t : I) :
    subAff m (triangleEdge 0 t) = (triangleEdge m t).1 := by
  funext j
  simp only [subAff, triangleEdge_apply]
  fin_cases m <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, zero_div, zero_smul, Pi.zero_apply]

theorem exists_min_coord (y : Fin 3 → ℝ) :
    ∃ m : Fin 3, y (m + 2) ≤ y m ∧ y (m + 2) ≤ y (m + 1) := by
  rcases le_total (y 0) (y 1) with h01 | h01 <;> rcases le_total (y 0) (y 2) with h02 | h02 <;>
    rcases le_total (y 1) (y 2) with h12 | h12
  all_goals first
    | (refine ⟨1, ?_, ?_⟩ <;> simp only [show (1 : Fin 3) + 2 = 0 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl] <;> linarith)
    | (refine ⟨2, ?_, ?_⟩ <;> simp only [show (2 : Fin 3) + 2 = 1 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl] <;> linarith)
    | (refine ⟨0, ?_, ?_⟩ <;> simp only [show (0 : Fin 3) + 2 = 2 from rfl,
        show (0 : Fin 3) + 1 = 1 from rfl] <;> linarith)

theorem exists_subAff_eq (y : stdSimplex ℝ (Fin 3)) : ∃ m p, subAff m p = y.1 := by
  obtain ⟨m, hm0, hm1⟩ := exists_min_coord y.1
  have hs : y.1 m + y.1 (m + 1) + y.1 (m + 2) = 1 := by
    have h := y.2.2
    rw [Fin.sum_univ_three] at h
    fin_cases m <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd, zero_add] at h ⊢ <;> linarith
  have h2 := y.2.1 (m + 2)
  refine ⟨m, ⟨![y.1 m - y.1 (m + 2), y.1 (m + 1) - y.1 (m + 2), 3 * y.1 (m + 2)],
    fun j => by
      fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_nonneg, Nat.ofNat_pos,
        mul_nonneg_iff_of_pos_left] <;> linarith,
    by
      simp only [Fin.isValue, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linarith⟩, ?_⟩
  funext j
  simp only [subAff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  fin_cases m <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, OfNat.ofNat_ne_zero, mul_div_cancel_left₀, sub_add_cancel]

theorem fin3_cases (k l : Fin 3) : l = k ∨ l = k + 1 ∨ k = l + 1 := by
  revert k l
  decide

theorem fin3_glue_cases : ∀ k l i j : Fin 3, ¬(k = l ∧ i = j) →
    ((if i = 0 then .inl k else .inr (k - i) : Fin 3 ⊕ Fin 3) =
      if j = 0 then .inl l else .inr (l - j)) →
    (i = 1 ∧ j = 2 ∧ l = k + 1) ∨ (i = 2 ∧ j = 1 ∧ k = l + 1) := by
  decide

def subFun (r : Fin 3) (x : Σ _ : (oneTriangle.subdivide ()).Face, stdSimplex ℝ (Fin 3)) :
    stdSimplex ℝ (Fin 3) :=
  ⟨subAff (Sum.elim (fun _ => 0) (fun k => k + r) x.1) x.2, subAff_mem _ _⟩

theorem continuous_subFun (r : Fin 3) : Continuous (subFun r) :=
  continuous_sigma fun a =>
    (continuous_subAff (Sum.elim (fun _ => 0) (fun k => k + r) a)).subtype_mk (subAff_mem _)

theorem subdivide_oneTriangle_side_one (k : Fin 3) :
    (oneTriangle.subdivide ()).side (.inr k) 1 =
      (oneTriangle.subdivide ()).side (.inr (k + 1)) 2 := by
  rw [subdivide_side_inr _ _ _ _ (by decide), subdivide_side_inr _ _ _ _ (by decide)]
  congr 1
  revert k
  decide

theorem subFun_rel (r k : Fin 3) (p q : stdSimplex ℝ (Fin 3))
    (h : subAff (k + r) p = subAff (k + 1 + r) q) :
    Relation.EqvGen (fun x y => ∃ f g i j t, (f, i) ≠ (g, j) ∧
      (oneTriangle.subdivide ()).side f i = (oneTriangle.subdivide ()).side g j ∧ x.1 = f ∧
        x.2 = triangleEdge i t ∧ y.1 = g ∧ y.2 = triangleEdge j (σ t))
      (⟨.inr k, p⟩ : Σ _ : (oneTriangle.subdivide ()).Face, stdSimplex ℝ (Fin 3))
      ⟨.inr (k + 1), q⟩ := by
  rw [add_right_comm] at h
  obtain ⟨t, rfl, rfl⟩ := subAff_adj _ h
  exact .rel _ _ ⟨.inr k, .inr (k + 1), 1, 2, t,
    fun e => absurd (congrArg Prod.snd e) (by decide : (1 : Fin 3) ≠ 2),
    subdivide_oneTriangle_side_one k, rfl, rfl, rfl, rfl⟩

def subReal (r : Fin 3) : (oneTriangle.subdivide ()).Realization (stdSimplex ℝ (Fin 3)) where
  toFun := ⟨subFun r, continuous_subFun r⟩
  isQuotientMap := IsClosedMap.isQuotientMap (continuous_subFun r).isClosedMap
    (continuous_subFun r) fun y => by
      obtain ⟨m, p, hp⟩ := exists_subAff_eq y
      exact ⟨⟨.inr (m - r), p⟩, Subtype.ext (by
        show subAff (m - r + r) p = y.1
        rw [sub_add_cancel, hp])⟩
  apply_eq_iff x y := by
    constructor
    · intro hxy
      obtain ⟨a | k, p⟩ := x
      · exact absurd rfl a.2
      obtain ⟨b | l, q⟩ := y
      · exact absurd rfl b.2
      have h : subAff (k + r) p = subAff (l + r) q := congrArg Subtype.val hxy
      rcases fin3_cases k l with rfl | rfl | rfl
      · obtain rfl := subAff_injective _ h
        exact .refl _
      · exact subFun_rel r k p q h
      · exact .symm _ _ (subFun_rel r l q p h.symm)
    · refine eqvGen_map _ ?_
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨f, g, i, j, t, hne, hs, h1, h2, h3, h4⟩
      simp only at h1 h2 h3 h4
      subst h1 h2 h3 h4
      rcases x1 with a | k <;> rcases y1 with b | l
      · exact absurd rfl a.2
      · exact absurd rfl a.2
      · exact absurd rfl b.2
      have hs' : ((if i = 0 then .inl k else .inr (k - i) : Fin 3 ⊕ Fin 3) =
          if j = 0 then .inl l else .inr (l - j)) := hs
      have hne' : ¬(k = l ∧ i = j) := fun e => hne (by rw [e.1, e.2])
      rcases fin3_glue_cases k l i j hne' hs' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · apply Subtype.ext
        show subAff (k + r) _ = subAff (k + 1 + r) _
        rw [add_right_comm]
        exact subAff_triangleEdge_one _ t
      · apply Subtype.ext
        show subAff (l + 1 + r) _ = subAff (l + r) _
        rw [add_right_comm, subAff_triangleEdge_one (l + r) (σ t), symm_symm]

def oneReal : oneTriangle.Realization (stdSimplex ℝ (Fin 3)) where
  toFun := ⟨fun x => x.2, continuous_sigma fun _ => continuous_id⟩
  isQuotientMap := IsClosedMap.isQuotientMap
    (Continuous.isClosedMap (continuous_sigma fun _ => continuous_id))
    (continuous_sigma fun _ => continuous_id) fun y => ⟨⟨(), y⟩, rfl⟩
  apply_eq_iff x y := by
    constructor
    · intro h
      obtain ⟨⟨⟩, p⟩ := x
      obtain ⟨⟨⟩, q⟩ := y
      obtain rfl : p = q := h
      exact .refl _
    · refine eqvGen_map _ ?_
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨f, g, i, j, t, hne, hs, h1, h2, h3, h4⟩
      exact absurd (by rw [show i = j from hs]) hne

theorem isSubdivision_oneTriangle : oneReal.IsSubdivision (subReal 0) := by
  refine ⟨fun f => absurd rfl f.2, ?_, fun k t => Subtype.ext ?_⟩
  · apply Set.ext
    intro y
    simp only [mem_iUnion, mem_range]
    refine ⟨fun _ => ⟨y, rfl⟩, fun _ => ?_⟩
    obtain ⟨m, p, hp⟩ := exists_subAff_eq y
    exact ⟨m - 0, p, Subtype.ext (by rw [← hp]; exact congrArg (subAff · p) (sub_add_cancel m 0))⟩
  · show subAff (k + 0) _ = _
    rw [add_zero, subAff_triangleEdge_zero]
    rfl

theorem not_isInteriorEdge_oneTriangle : ∀ e, ¬oneTriangle.IsInteriorEdge e := by
  unfold IsInteriorEdge
  simp only [Nat.card_eq_fintype_card]
  decide

end TriangulationWideningSubdivision
