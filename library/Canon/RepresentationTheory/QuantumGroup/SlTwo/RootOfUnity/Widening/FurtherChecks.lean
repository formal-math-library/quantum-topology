import Canon.RepresentationTheory.QuantumGroup.SlTwo.BorelDouble


noncomputable section

open FreeAlgebra (ι)

namespace QuantumSl2

namespace UqTilde

variable {k : Type*} [Field k]

theorem boundaryQuot_lHalf (q : kˣ) :
    RingQuot.mkAlgHom k (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
        (BorelDouble.gen q .lHalfInv) =
      RingQuot.mkAlgHom k (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
        (BorelDouble.gen q .kHalf) ∧
    RingQuot.mkAlgHom k (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
        (BorelDouble.gen q .lHalf) =
      RingQuot.mkAlgHom k (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
        (BorelDouble.gen q .kHalfInv) := by
  set m := RingQuot.mkAlgHom k
    (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
  have rel {a b} (h : BorelRel q a b) :
      m (RingQuot.mkAlgHom k (BorelRel q) a) = m (RingQuot.mkAlgHom k (BorelRel q) b) :=
    congrArg m (RingQuot.mkAlgHom_rel k h)
  have hk := rel .kHalf_mul_inv
  have hk' := rel .inv_mul_kHalf
  have hl := rel .lHalf_mul_inv
  have hl' := rel .inv_mul_lHalf
  simp only [map_mul, map_one] at hk hk' hl hl'
  have hH : m (BorelDouble.gen q .kHalfInv) * m (BorelDouble.gen q .lHalfInv) = 1 := by
    rw [← map_mul, ← map_one m]
    exact RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩
  simp only [BorelDouble.gen] at hH ⊢
  have h1 : m (RingQuot.mkAlgHom k (BorelRel q) (ι k .lHalfInv)) =
      m (RingQuot.mkAlgHom k (BorelRel q) (ι k .kHalf)) := by
    calc _ = m (RingQuot.mkAlgHom k (BorelRel q) (ι k .kHalf)) *
          (m (RingQuot.mkAlgHom k (BorelRel q) (ι k .kHalfInv)) *
            m (RingQuot.mkAlgHom k (BorelRel q) (ι k .lHalfInv))) := by
          rw [← mul_assoc, hk, one_mul]
      _ = _ := by rw [hH, mul_one]
  refine ⟨h1, ?_⟩
  calc _ = m (RingQuot.mkAlgHom k (BorelRel q) (ι k .lHalf)) *
        (m (RingQuot.mkAlgHom k (BorelRel q) (ι k .kHalf)) *
          m (RingQuot.mkAlgHom k (BorelRel q) (ι k .kHalfInv))) := by rw [hk, mul_one]
    _ = _ := by rw [← h1, ← mul_assoc, hl, one_mul]

theorem exists_algHom_toBoundaryQuot (q : kˣ) :
    ∃ f : UqTilde q →ₐ[k]
        RingQuot (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1),
      ∀ g : HalfLetter, f (UqTilde.gen q g) =
        RingQuot.mkAlgHom k (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q (match g with
            | .E => .E | .F => .F | .kHalf => .kHalf | .kHalfInv => .kHalfInv)) := by
  set m := RingQuot.mkAlgHom k
    (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
  have rel {a b} (h : BorelRel q a b) :
      m (RingQuot.mkAlgHom k (BorelRel q) a) = m (RingQuot.mkAlgHom k (BorelRel q) b) :=
    congrArg m (RingQuot.mkAlgHom_rel k h)
  obtain ⟨-, hl⟩ := boundaryQuot_lHalf (k := k) q
  simp only [BorelDouble.gen] at hl
  have hEF := rel .E_F
  simp only [map_smul, map_sub, map_mul, map_pow] at hEF
  rw [hl] at hEF
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => m (BorelDouble.gen q (match g with
      | .E => .E | .F => .F | .kHalf => .kHalf | .kHalfInv => .kHalfInv)), ?_⟩, ?_⟩
  · intro x y r
    cases r <;> simp only [map_mul, map_one, map_sub, map_smul, map_pow,
      FreeAlgebra.lift_ι_apply, BorelDouble.gen]
    · simpa only [map_mul, map_one] using rel .kHalf_mul_inv
    · simpa only [map_mul, map_one] using rel .inv_mul_kHalf
    · simpa only [map_mul, map_smul] using rel .E_kHalf
    · simpa only [map_mul, map_smul] using rel .F_kHalf
    · exact hEF
  · intro g
    simp only [UqTilde.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem twist_one_one_gen (q : kˣ) :
    BorelDouble.twist q 1 1 (BorelDouble.gen q .kHalf) = UqTilde.gen q .kHalf ∧
    BorelDouble.twist q 1 1 (BorelDouble.gen q .kHalfInv) = UqTilde.gen q .kHalfInv ∧
    BorelDouble.twist q 1 1 (BorelDouble.gen q .lHalf) = UqTilde.gen q .kHalfInv ∧
    BorelDouble.twist q 1 1 (BorelDouble.gen q .lHalfInv) = UqTilde.gen q .kHalf ∧
    BorelDouble.twist q 1 1 (BorelDouble.gen q .E) = UqTilde.gen q .E ∧
    BorelDouble.twist q 1 1 (BorelDouble.gen q .F) = UqTilde.gen q .F := by
  simp only [BorelDouble.twist, BorelDouble.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, inv_one, Units.val_one, Int.cast_one, mul_one, one_pow, one_smul,
    and_self]

theorem exists_algEquiv_boundaryQuot (q : kˣ) :
    ∃ e : UqTilde q ≃ₐ[k]
        RingQuot (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1),
      e (UqTilde.gen q .kHalf) = RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .kHalf) ∧
      e (UqTilde.gen q .kHalfInv) = RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .kHalfInv) ∧
      e (UqTilde.gen q .E) = RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .E) ∧
      e (UqTilde.gen q .F) = RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .F) ∧
      e.symm (RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .lHalf)) = UqTilde.gen q .kHalfInv ∧
      e.symm (RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .lHalfInv)) = UqTilde.gen q .kHalf ∧
      (∀ x : BorelDouble q, e.symm (RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1) x) =
          BorelDouble.twist q 1 1 x) ∧
      (UqTilde.Uq q).map (e : UqTilde q →ₐ[k]
        RingQuot (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)) =
        Algebra.adjoin k {RingQuot.mkAlgHom k
          (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
            (BorelDouble.gen q .kHalf) ^ 2,
          RingQuot.mkAlgHom k
            (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
              (BorelDouble.gen q .kHalfInv) ^ 2,
          RingQuot.mkAlgHom k
            (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
              (BorelDouble.gen q .E),
          RingQuot.mkAlgHom k
            (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
              (BorelDouble.gen q .F)} := by
  obtain ⟨f, hf⟩ := exists_algHom_toBoundaryQuot (k := k) q
  obtain ⟨hl', hl⟩ := boundaryQuot_lHalf (k := k) q
  obtain ⟨tk, tki, tl, tli, tE, tF⟩ := twist_one_one_gen (k := k) q
  have hH : BorelDouble.twist q 1 1 (BorelDouble.boundaryElement q) =
      BorelDouble.twist q 1 1 1 := by
    rw [BorelDouble.boundaryElement, map_mul, tki, tli, map_one, UqTilde.gen, UqTilde.gen,
      ← map_mul, ← map_one (RingQuot.mkAlgHom k (HalfRel q))]
    exact RingQuot.mkAlgHom_rel k .inv_mul_kHalf
  let g : RingQuot (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1) →ₐ[k]
      UqTilde q := RingQuot.liftAlgHom k ⟨BorelDouble.twist q 1 1, by
        rintro a b ⟨rfl, rfl⟩; exact hH⟩
  have hg (x : BorelDouble q) : g (RingQuot.mkAlgHom k
      (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1) x) =
        BorelDouble.twist q 1 1 x :=
    RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x
  have hgf : g.comp f = AlgHom.id k (UqTilde q) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext x
    have := hf x
    simp only [UqTilde.gen] at this
    cases x <;> simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, this, hg,
      tk, tki, tE, tF] <;> rfl
  have hfg : f.comp g = AlgHom.id k _ := by
    apply RingQuot.ringQuot_ext'
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext x
    have hfk := hf .kHalf
    have hfki := hf .kHalfInv
    have hfE := hf .E
    have hfF := hf .F
    cases x <;> simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
    · rw [← BorelDouble.gen, hg, tk, hfk]
    · rw [← BorelDouble.gen, hg, tki, hfki]
    · rw [← BorelDouble.gen, hg, tl, hfki, hl]
    · rw [← BorelDouble.gen, hg, tli, hfk, hl']
    · rw [← BorelDouble.gen, hg, tE, hfE]
    · rw [← BorelDouble.gen, hg, tF, hfF]
  let e := AlgEquiv.ofAlgHom f g hfg hgf
  have he (x : UqTilde q) : e x = f x := rfl
  have hes (y) : e.symm y = g y := rfl
  refine ⟨e, by rw [he, hf], by rw [he, hf], by rw [he, hf], by rw [he, hf],
    by rw [hes, hg, tl], by rw [hes, hg, tli], fun x => by rw [hes, hg], ?_⟩
  rw [UqTilde.Uq, AlgHom.map_adjoin]
  simp only [Set.image_insert_eq, Set.image_singleton, AlgEquiv.coe_toAlgHom, map_pow, he, hf]

theorem exists_algEquiv_boundaryQuot_of_ne (q : kˣ) (_hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) :
    ∃ e : UqTilde q ≃ₐ[k]
        RingQuot (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1),
      e (UqTilde.gen q .kHalf) = RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .kHalf) ∧
      e (UqTilde.gen q .kHalfInv) = RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .kHalfInv) ∧
      e (UqTilde.gen q .E) = RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .E) ∧
      e (UqTilde.gen q .F) = RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .F) ∧
      e.symm (RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .lHalf)) = UqTilde.gen q .kHalfInv ∧
      e.symm (RingQuot.mkAlgHom k
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
          (BorelDouble.gen q .lHalfInv)) = UqTilde.gen q .kHalf := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6, -⟩ := exists_algEquiv_boundaryQuot (k := k) q
  exact ⟨e, h1, h2, h3, h4, h5, h6⟩

theorem twist_one_one_surjective (q : kˣ) :
    Function.Surjective (BorelDouble.twist (k := k) q 1 1) := by
  obtain ⟨e, -, -, -, -, -, -, he, -⟩ := exists_algEquiv_boundaryQuot (k := k) q
  intro y
  obtain ⟨x, hx⟩ := RingQuot.mkAlgHom_surjective k
    (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1) (e y)
  exact ⟨x, by rw [← he, hx, AlgEquiv.symm_apply_apply]⟩

theorem ker_twist_one_one (q : kˣ) :
    TwoSidedIdeal.ker (BorelDouble.twist (k := k) q 1 1) =
      TwoSidedIdeal.span {BorelDouble.boundaryElement q - 1} := by
  obtain ⟨e, -, -, -, -, -, -, he, -⟩ := exists_algEquiv_boundaryQuot (k := k) q
  set m := RingQuot.mkAlgHom k
    (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
  set J := TwoSidedIdeal.span {BorelDouble.boundaryElement q - 1}
  have hJ : J.ringCon.mk' (BorelDouble.boundaryElement q) = J.ringCon.mk' 1 :=
    Quotient.sound' ((J.rel_iff _ _).2 (TwoSidedIdeal.subset_span rfl))
  let φ := RingQuot.lift (r := fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1)
    ⟨J.ringCon.mk', by rintro a b ⟨rfl, rfl⟩; exact hJ⟩
  have hφ (x : BorelDouble q) : φ (m x) = J.ringCon.mk' x := by
    have hm : m x = RingQuot.mkRingHom
        (fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1) x := by
      rw [← RingQuot.mkAlgHom_coe k]
      rfl
    rw [hm]
    exact RingQuot.lift_mkRingHom_apply _ _ _
  ext x
  rw [TwoSidedIdeal.mem_ker, ← he, map_eq_zero_iff _ e.symm.injective]
  constructor
  · intro h
    rw [← TwoSidedIdeal.ker_ringCon_mk' J, TwoSidedIdeal.mem_ker, ← hφ, h, map_zero]
  · intro h
    refine (TwoSidedIdeal.mem_ker (f := m)).1 ?_
    refine (TwoSidedIdeal.span_le (I := TwoSidedIdeal.ker m)).2 ?_ h
    rintro _ rfl
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero]
    exact RingQuot.mkAlgHom_rel k
      (s := fun a b : BorelDouble q => a = BorelDouble.boundaryElement q ∧ b = 1) ⟨rfl, rfl⟩

end UqTilde

end QuantumSl2

end
