import Canon.Topology.VectorBundle.StringStructure
import Canon.AlgebraicTopology.OrthogonalSpace.Clifford
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading

open CliffordAlgebra

namespace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem negNormSq_value (v : V) : negNormSq V v = -‖v‖ ^ 2 := by
  rw [negNormSq, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    innerₗ_apply_apply, real_inner_self_eq_norm_sq]

theorem negNormSq_eq_neg_of_apply (Q : QuadraticForm ℝ V) (hQ : ∀ v, Q v = ‖v‖ ^ 2) :
    negNormSq V = -Q :=
  QuadraticMap.ext fun v => by rw [negNormSq_value, neg_apply, hQ]

namespace CheckSpinPinEven

theorem ι_mul_self (u : V) (hu : ‖u‖ = 1) :
    ι (negNormSq V) u * ι (negNormSq V) u = -1 := by
  rw [ι_sq_scalar, negNormSq_value, hu, one_pow, map_neg, map_one]

theorem neg_one_mem_spin : (-1 : (CliffordAlgebra (negNormSq V))ˣ) ∈ spin V :=
  Subgroup.subset_closure (Or.inl (by rw [Units.val_neg, Units.val_one]))

theorem exists_spin_eq_mul (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ t ∈ spin V, t.val = ι (negNormSq V) u * ι (negNormSq V) v := by
  refine ⟨⟨ι _ u * ι _ v, ι _ v * ι _ u, ?_, ?_⟩,
    Subgroup.subset_closure (Or.inr ⟨u, v, hu, hv, rfl⟩), rfl⟩
  · rw [mul_assoc, ← mul_assoc (ι _ v), ι_mul_self v hv, neg_one_mul, mul_neg,
      ι_mul_self u hu, neg_neg]
  · rw [mul_assoc, ← mul_assoc (ι _ u), ι_mul_self u hu, neg_one_mul, mul_neg,
      ι_mul_self v hv, neg_neg]

theorem exists_pin_eq_ι (u : V) (hu : ‖u‖ = 1) :
    ∃ p ∈ pin V, p.val = ι (negNormSq V) u :=
  ⟨⟨ι _ u, -ι _ u, by rw [mul_neg, ι_mul_self u hu, neg_neg],
      by rw [neg_mul, ι_mul_self u hu, neg_neg]⟩,
    Subgroup.subset_closure (Or.inr ⟨u, hu, rfl⟩), rfl⟩

theorem exists_conj (e : V) (he : ‖e‖ = 1) (r : (CliffordAlgebra (negNormSq V))ˣ)
    (hr : r ∈ spin V) :
    ∃ r' ∈ spin V, ι (negNormSq V) e * r.val = r'.val * ι (negNormSq V) e := by
  have hee := ι_mul_self e he
  induction hr using Subgroup.closure_induction with
  | mem s hs =>
    obtain hs | ⟨u, v, hu, hv, hs⟩ := hs
    · exact ⟨-1, neg_one_mem_spin, by
        rw [hs, Units.val_neg, Units.val_one, mul_neg_one, neg_one_mul]⟩
    · obtain ⟨t1, ht1, ht1v⟩ := exists_spin_eq_mul e u he hu
      obtain ⟨t2, ht2, ht2v⟩ := exists_spin_eq_mul v e hv he
      refine ⟨-1 * (t1 * t2), mul_mem neg_one_mem_spin (mul_mem ht1 ht2), ?_⟩
      rw [hs, Units.val_mul, Units.val_mul, ht1v, ht2v, Units.val_neg, Units.val_one]
      simp only [mul_assoc, hee, neg_mul, mul_neg, mul_one, neg_neg, one_mul]
  | one => exact ⟨1, one_mem _, by rw [Units.val_one, mul_one, one_mul]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', ha', hav⟩ := ha
    obtain ⟨b', hb', hbv⟩ := hb
    refine ⟨a' * b', mul_mem ha' hb', ?_⟩
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, hav, mul_assoc, hbv, ← mul_assoc]
  | inv a _ ha =>
    obtain ⟨a', ha', hav⟩ := ha
    refine ⟨a'⁻¹, inv_mem ha', ?_⟩
    calc ι _ e * (a⁻¹).val = (a'⁻¹).val * (a'.val * ι _ e) * (a⁻¹).val := by
          rw [← mul_assoc (a'⁻¹).val, Units.inv_mul, one_mul]
      _ = (a'⁻¹).val * (ι _ e * a.val) * (a⁻¹).val := by rw [hav]
      _ = (a'⁻¹).val * ι _ e := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]

theorem spin_le_pin : spin V ≤ pin V := by
  refine (Subgroup.closure_le _).2 ?_
  rintro s (hs | ⟨u, v, hu, hv, hs⟩)
  · exact Subgroup.subset_closure
      (Or.inl ⟨-1, by rw [abs_neg, abs_one], by rw [hs, map_neg, map_one]⟩)
  · obtain ⟨p, hp, hpv⟩ := exists_pin_eq_ι u hu
    obtain ⟨q, hq, hqv⟩ := exists_pin_eq_ι v hv
    rw [show s = p * q from Units.ext (by rw [hs, Units.val_mul, hpv, hqv])]
    exact mul_mem hp hq

theorem mem_evenOdd_zero_of_involute_eq (x : CliffordAlgebra (negNormSq V))
    (hx : involute x = x) : x ∈ evenOdd (negNormSq V) 0 := by
  have htop : x ∈ evenOdd (negNormSq V) 0 ⊔ evenOdd (negNormSq V) 1 := by
    rw [(evenOdd_isCompl (negNormSq V)).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp htop
  rw [map_add, involute_eq_of_mem_even ha, involute_eq_of_mem_odd hb] at hx
  have hnb : -b = b := add_left_cancel hx
  have h2 : (2 : ℝ) • b = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hnb]
    exact neg_add_cancel b
  have hb0 : b = 0 := by
    rw [← one_smul ℝ b, ← inv_mul_cancel₀ (two_ne_zero' ℝ), mul_smul, h2, smul_zero]
  rw [hb0, add_zero]
  exact ha

theorem involute_val_of_mem_spin (x : (CliffordAlgebra (negNormSq V))ˣ) (hx : x ∈ spin V) :
    involute x.val = x.val := by
  induction hx using Subgroup.closure_induction with
  | mem s hs =>
    obtain hs | ⟨u, v, -, -, hs⟩ := hs
    · rw [hs, map_neg, map_one]
    · rw [hs, map_mul, involute_ι, involute_ι, neg_mul_neg]
  | one => rw [Units.val_one, map_one]
  | mul a b _ _ ha hb => rw [Units.val_mul, map_mul, ha, hb]
  | inv a _ ha =>
    have h : involute (a⁻¹).val * a.val = 1 := by
      rw [← ha, ← map_mul, Units.inv_mul, map_one]
    calc involute (a⁻¹).val = involute (a⁻¹).val * (a.val * (a⁻¹).val) := by
          rw [Units.mul_inv, mul_one]
      _ = (a⁻¹).val := by rw [← mul_assoc, h, one_mul]

theorem val_mem_even_of_mem_spin (x : (CliffordAlgebra (negNormSq V))ˣ) (hx : x ∈ spin V) :
    x.val ∈ evenOdd (negNormSq V) 0 :=
  mem_evenOdd_zero_of_involute_eq _ (involute_val_of_mem_spin x hx)

theorem pin_cases (y : (CliffordAlgebra (negNormSq V))ˣ) (hy : y ∈ pin V) :
    y ∈ spin V ∨ ∃ u : V, ‖u‖ = 1 ∧ ∃ t ∈ spin V, y.val = t.val * ι (negNormSq V) u := by
  induction hy using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨r, hr, hs⟩ | ⟨v, hv, hs⟩ := hs
    · left
      rcases (abs_eq zero_le_one).mp hr with rfl | rfl
      · rw [show s = 1 from Units.ext (by rw [hs, map_one, Units.val_one])]
        exact one_mem _
      · rw [show s = -1 from Units.ext (by rw [hs, map_neg, map_one, Units.val_neg, Units.val_one])]
        exact neg_one_mem_spin
    · exact Or.inr ⟨v, hv, 1, one_mem _, by rw [hs, Units.val_one, one_mul]⟩
  | one => exact Or.inl (one_mem _)
  | mul a b _ _ ha hb =>
    rcases ha with ha | ⟨u1, hu1, t1, ht1, h1⟩ <;> rcases hb with hb | ⟨u2, hu2, t2, ht2, h2⟩
    · exact Or.inl (mul_mem ha hb)
    · exact Or.inr ⟨u2, hu2, a * t2, mul_mem ha ht2, by
        rw [Units.val_mul, Units.val_mul, h2, mul_assoc]⟩
    · obtain ⟨b', hb', hbv⟩ := exists_conj u1 hu1 b hb
      exact Or.inr ⟨u1, hu1, t1 * b', mul_mem ht1 hb', by
        rw [Units.val_mul, h1, Units.val_mul, mul_assoc, hbv, mul_assoc]⟩
    · obtain ⟨t2', ht2', h2'⟩ := exists_conj u1 hu1 t2 ht2
      obtain ⟨p, hp, hpv⟩ := exists_spin_eq_mul u1 u2 hu1 hu2
      refine Or.inl ?_
      rw [show a * b = t1 * t2' * p from Units.ext (by
        rw [Units.val_mul, h1, h2, Units.val_mul, Units.val_mul, hpv, mul_assoc,
          ← mul_assoc (ι _ u1), h2']
        simp only [mul_assoc])]
      exact mul_mem (mul_mem ht1 ht2') hp
  | inv a _ ha =>
    rcases ha with ha | ⟨u, hu, t, ht, h⟩
    · exact Or.inl (inv_mem ha)
    · obtain ⟨t', ht', h'⟩ := exists_conj u hu t⁻¹ (inv_mem ht)
      refine Or.inr ⟨u, hu, -1 * t', mul_mem neg_one_mem_spin ht', ?_⟩
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [h, Units.val_mul, Units.val_neg, Units.val_one, mul_assoc (-1 : CliffordAlgebra _),
        ← h', neg_one_mul, mul_neg, mul_assoc, ← mul_assoc (ι _ u) (ι _ u), ι_mul_self u hu,
        neg_one_mul, mul_neg, neg_neg, Units.mul_inv]

end CheckSpinPinEven

theorem mem_spin_iff_mem_pin_and_even (x : (CliffordAlgebra (negNormSq V))ˣ) :
    x ∈ spin V ↔ x ∈ pin V ∧ (x : CliffordAlgebra (negNormSq V)) ∈ evenOdd (negNormSq V) 0 := by
  refine ⟨fun hx => ⟨CheckSpinPinEven.spin_le_pin hx,
    CheckSpinPinEven.val_mem_even_of_mem_spin x hx⟩, fun ⟨hp, he⟩ => ?_⟩
  rcases CheckSpinPinEven.pin_cases x hp with h | ⟨u, hu, t, ht, h⟩
  · exact h
  · exfalso
    have h1 : x.val ∈ evenOdd (negNormSq V) 1 := by
      rw [h]
      have hm := evenOdd_mul_le (Q := negNormSq V) 0 1
        (Submodule.mul_mem_mul (CheckSpinPinEven.val_mem_even_of_mem_spin t ht)
          (ι_mem_evenOdd_one (negNormSq V) u))
      rwa [zero_add] at hm
    have hz : x.val = 0 :=
      Submodule.disjoint_def.mp (evenOdd_isCompl (negNormSq V)).disjoint _ he h1
    have h2 := x.mul_inv
    rw [hz, zero_mul] at h2
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    exact zero_ne_one h2

end InnerProductSpace
