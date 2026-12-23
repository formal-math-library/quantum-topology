import Canon.RingTheory.HopfAlgebra.Weak.Structure

open Coalgebra TensorProduct WeakHopfAlgebra

namespace WeakHopfAlgebra.StructureSanity

/-- `ℚ × ℚ` (discrete groupoid on two objects) is a weak Hopf algebra with `S = id`. -/
instance instProd : WeakHopfAlgebra ℚ (ℚ × ℚ) where
  comul_mul a b := by
    obtain ⟨a₁, a₂⟩ := a; obtain ⟨b₁, b₂⟩ := b
    simp only [Prod.mk_mul_mk, Prod.comul_apply, CommSemiring.comul_apply, TensorProduct.map_tmul,
        LinearMap.coe_inl, LinearMap.coe_inr, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, mul_zero, Prod.mk_zero_zero, zero_mul, tmul_zero, add_zero, zero_add]
  rTensor_comul_comul_one := by
    simp only [Prod.comul_apply, Prod.fst_one, CommSemiring.comul_apply, TensorProduct.map_tmul,
        LinearMap.coe_inl, Prod.snd_one, LinearMap.coe_inr, map_add, LinearMap.rTensor_tmul,
        tmul_zero, map_zero, add_zero, zero_add, add_tmul, tmul_add, TensorProduct.assoc_symm_tmul,
        mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, Prod.mk_mul_mk, mul_zero,
        one_mul, Prod.mk_zero_zero, zero_tmul]
  rTensor_comul_comul_one' := by
    simp only [Prod.comul_apply, Prod.fst_one, CommSemiring.comul_apply, TensorProduct.map_tmul,
        LinearMap.coe_inl, Prod.snd_one, LinearMap.coe_inr, map_add, LinearMap.rTensor_tmul,
        tmul_zero, map_zero, add_zero, zero_add, tmul_add, TensorProduct.assoc_symm_tmul, add_tmul,
        mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Prod.mk_mul_mk, mul_one,
        mul_zero, Prod.mk_zero_zero, zero_tmul]
  counit_mul_mul f g h := by
    obtain ⟨f₁, f₂⟩ := f; obtain ⟨g₁, g₂⟩ := g; obtain ⟨h₁, h₂⟩ := h
    simp only [Prod.mk_mul_mk, Prod.counit_apply, CommSemiring.counit_apply, Prod.comul_apply,
        CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.coe_inl, LinearMap.coe_inr,
        map_add, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, mul_one,
        mul_zero, add_zero, LinearMap.mulRight_apply, zero_mul, zero_add, LinearMap.mul'_apply]
    ring
  counit_mul_mul' f g h := by
    obtain ⟨f₁, f₂⟩ := f; obtain ⟨g₁, g₂⟩ := g; obtain ⟨h₁, h₂⟩ := h
    simp only [Prod.mk_mul_mk, Prod.counit_apply, CommSemiring.counit_apply, Prod.comul_apply,
        CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.coe_inl, LinearMap.coe_inr,
        map_add, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply, one_mul,
        zero_mul, add_zero, LinearMap.mulLeft_apply, mul_zero, zero_add, LinearMap.mul'_apply]
    ring
  antipode := LinearMap.id
  mul_antipode_lTensor_comul h := by
    obtain ⟨h₁, h₂⟩ := h
    simp only [LinearMap.lTensor_id, Prod.comul_apply, CommSemiring.comul_apply,
        TensorProduct.map_tmul, LinearMap.coe_inl, LinearMap.coe_inr, LinearMap.id_coe, id_eq,
        map_add, LinearMap.mul'_apply, Prod.mk_mul_mk, one_mul, mul_zero, Prod.mk_add_mk, add_zero,
        zero_add, targetCounitalMap, Prod.fst_one, Prod.snd_one, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply, mk_apply,
        LinearMap.mulLeft_apply, add_mul, Algebra.TensorProduct.tmul_mul_tmul, zero_mul, mul_one,
        LinearMap.rTensor_tmul, Prod.counit_apply, CommSemiring.counit_apply,
        TensorProduct.lid_tmul, Prod.smul_mk, smul_eq_mul]
  mul_antipode_rTensor_comul h := by
    obtain ⟨h₁, h₂⟩ := h
    simp only [LinearMap.rTensor_id, Prod.comul_apply, CommSemiring.comul_apply,
        TensorProduct.map_tmul, LinearMap.coe_inl, LinearMap.coe_inr, LinearMap.id_coe, id_eq,
        map_add, LinearMap.mul'_apply, Prod.mk_mul_mk, one_mul, mul_zero, Prod.mk_add_mk, add_zero,
        zero_add, sourceCounitalMap, Prod.fst_one, Prod.snd_one, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, mk_apply, LinearMap.mulRight_apply, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.lTensor_tmul, Prod.counit_apply,
        CommSemiring.counit_apply, TensorProduct.rid_tmul, Prod.smul_mk, smul_eq_mul]
  antipode_mul_antipode h := by
    obtain ⟨h₁, h₂⟩ := h
    simp only [LinearMap.rTensor_id, LinearMap.comp_id, Prod.comul_apply, CommSemiring.comul_apply,
        TensorProduct.map_tmul, LinearMap.coe_inl, LinearMap.coe_inr, map_add,
        LinearMap.rTensor_tmul, map_zero, add_zero, zero_add, LinearMap.mul'_apply,
        Prod.mk_mul_mk, mul_one, mul_zero, LinearMap.id_coe, id_eq, one_mul, Prod.mk_add_mk]

/-- The trivial Hopf algebra `ℚ` is a weak Hopf algebra with `S = id`. -/
instance instRat : WeakHopfAlgebra ℚ ℚ where
  comul_mul a b := by simp only [CommSemiring.comul_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one]
  rTensor_comul_comul_one := by simp only [CommSemiring.comul_apply, LinearMap.rTensor_tmul,
      TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rTensor_comul_comul_one' := by simp only [CommSemiring.comul_apply, LinearMap.rTensor_tmul,
      TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  counit_mul_mul f g h := by simp only [CommSemiring.counit_apply, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      mul_one, LinearMap.mulRight_apply, LinearMap.mul'_apply]; ring
  counit_mul_mul' f g h := by simp only [CommSemiring.counit_apply, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
      one_mul, LinearMap.mulLeft_apply, LinearMap.mul'_apply]; ring
  antipode := LinearMap.id
  mul_antipode_lTensor_comul h := by simp only [LinearMap.lTensor_id, CommSemiring.comul_apply,
      LinearMap.id_coe, id_eq, LinearMap.mul'_apply, one_mul, targetCounitalMap, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply, mk_apply,
      LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul,
      CommSemiring.counit_apply, TensorProduct.lid_tmul, smul_eq_mul]
  mul_antipode_rTensor_comul h := by simp only [LinearMap.rTensor_id, CommSemiring.comul_apply,
      LinearMap.id_coe, id_eq, LinearMap.mul'_apply, one_mul, sourceCounitalMap, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, mk_apply, LinearMap.mulRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.lTensor_tmul,
      CommSemiring.counit_apply, TensorProduct.rid_tmul, smul_eq_mul]
  antipode_mul_antipode h := by simp only [LinearMap.rTensor_id, LinearMap.comp_id,
      CommSemiring.comul_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, mul_one, LinearMap.id_coe, id_eq, one_mul]

/-- The antipode of `ℚ × ℚ` is the identity. -/
theorem antipode_prod (x : ℚ × ℚ) : antipode ℚ x = x := rfl

/-- In `ℚ × ℚ`, `ε_t = id`. -/
theorem targetCounitalMap_prod (x : ℚ × ℚ) : targetCounitalMap ℚ (ℚ × ℚ) x = x := by
  obtain ⟨a, b⟩ := x
  simp only [targetCounitalMap, Prod.comul_apply, Prod.fst_one, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearMap.coe_inl, Prod.snd_one, LinearMap.coe_inr,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply, mk_apply,
      LinearMap.mulLeft_apply, add_mul, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_mul_mk,
      one_mul, zero_mul, mul_one, map_add, LinearMap.rTensor_tmul, Prod.counit_apply,
      CommSemiring.counit_apply, add_zero, zero_add, TensorProduct.lid_tmul, Prod.smul_mk,
      smul_eq_mul, mul_zero, Prod.mk_add_mk]

section OfHopf
variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- For a (Mathlib) bialgebra, `ε_t(h) = ε(h) 1`. -/
theorem targetCounitalMap_of_bialgebra (h : A) :
    targetCounitalMap R A h = algebraMap R A (counit h) := by
  simp only [targetCounitalMap, Bialgebra.comul_one, LinearMap.mulLeft_one, LinearMap.id_comp,
      LinearMap.rTensor_comp_flip_mk, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.flip_apply, mk_apply, TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one]

/-- For a (Mathlib) bialgebra, `ε_s(h) = ε(h) 1`. -/
theorem sourceCounitalMap_of_bialgebra (h : A) :
    sourceCounitalMap R A h = algebraMap R A (counit h) := by
  simp only [sourceCounitalMap, Bialgebra.comul_one, LinearMap.mulRight_one, LinearMap.id_comp,
      LinearMap.lTensor_comp_mk, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      mk_apply, TensorProduct.rid_tmul, Algebra.algebraMap_eq_smul_one]

/-- A (Mathlib) Hopf algebra is a weak Hopf algebra with the same antipode. -/
noncomputable abbrev ofHopf : WeakHopfAlgebra R A where
  comul_mul := Bialgebra.comul_mul
  rTensor_comul_comul_one := by simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one]
  rTensor_comul_comul_one' := by simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one]
  counit_mul_mul f g h := by
    have key : ∀ t : A ⊗[R] A, LinearMap.mul' R R (TensorProduct.map
        (counit ∘ₗ LinearMap.mulLeft R f) (counit ∘ₗ LinearMap.mulRight R h) t) =
        counit f * counit h * counit (TensorProduct.lid R A (counit.rTensor A t)) := by
      intro t
      induction t with
      | zero => simp only [map_zero, mul_zero]
      | add x y hx hy => simp only [map_add, hx, hy, mul_add]
      | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mulLeft_apply, Bialgebra.counit_mul, LinearMap.mulRight_apply,
          LinearMap.mul'_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul,
          smul_eq_mul]; ring
    rw [key, Coalgebra.rTensor_counit_comul]
    simp only [Bialgebra.counit_mul, TensorProduct.lid_tmul, one_smul]; ring
  counit_mul_mul' f g h := by
    have key : ∀ t : A ⊗[R] A, LinearMap.mul' R R (TensorProduct.map
        (counit ∘ₗ LinearMap.mulRight R h) (counit ∘ₗ LinearMap.mulLeft R f) t) =
        counit f * counit h * counit (TensorProduct.lid R A (counit.rTensor A t)) := by
      intro t
      induction t with
      | zero => simp only [map_zero, mul_zero]
      | add x y hx hy => simp only [map_add, hx, hy, mul_add]
      | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mulRight_apply, Bialgebra.counit_mul, LinearMap.mulLeft_apply,
          LinearMap.mul'_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul,
          smul_eq_mul]; ring
    rw [key, Coalgebra.rTensor_counit_comul]
    simp only [Bialgebra.counit_mul, TensorProduct.lid_tmul, one_smul]; ring
  antipode := HopfAlgebraStruct.antipode R
  mul_antipode_lTensor_comul h := by
    rw [HopfAlgebra.mul_antipode_lTensor_comul_apply, targetCounitalMap_of_bialgebra]
  mul_antipode_rTensor_comul h := by
    rw [HopfAlgebra.mul_antipode_rTensor_comul_apply, sourceCounitalMap_of_bialgebra]
  antipode_mul_antipode h := by
    have key : ∀ t : A ⊗[R] A, LinearMap.mul' R A (TensorProduct.map
        (LinearMap.mul' R A ∘ₗ (HopfAlgebraStruct.antipode R).rTensor A)
        (HopfAlgebraStruct.antipode R) ((comul (R := R) (A := A)).rTensor A t)) =
        HopfAlgebraStruct.antipode R (TensorProduct.lid R A (counit.rTensor A t)) := by
      intro t
      induction t with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.coe_comp,
            Function.comp_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply, LinearMap.mul'_apply,
            TensorProduct.lid_tmul, Algebra.smul_def]
        rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]
    rw [key, Coalgebra.rTensor_counit_comul]
    simp only [TensorProduct.lid_tmul, one_smul]

end OfHopf

/-- In `ℚ × ℚ`, `ε_s = id`. -/
theorem sourceCounitalMap_prod (x : ℚ × ℚ) : sourceCounitalMap ℚ (ℚ × ℚ) x = x := by
  obtain ⟨a, b⟩ := x
  simp [sourceCounitalMap, mul_add, Algebra.TensorProduct.tmul_mul_tmul]

/-- If `Δ(1) = 1 ⊗ 1`, then `ε_t(h) = ε(h) 1`. -/
theorem targetCounitalMap_of_comul_one {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] (h1 : comul (R := R) (1 : A) = 1) (h : A) :
    targetCounitalMap R A h = algebraMap R A (counit h) := by
  simp only [targetCounitalMap, h1, LinearMap.mulLeft_one, LinearMap.id_comp,
      LinearMap.rTensor_comp_flip_mk, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.flip_apply, mk_apply, TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one]

/-- If `Δ(1) = 1 ⊗ 1`, then `ε_s(h) = ε(h) 1`. -/
theorem sourceCounitalMap_of_comul_one {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] (h1 : comul (R := R) (1 : A) = 1) (h : A) :
    sourceCounitalMap R A h = algebraMap R A (counit h) := by
  simp only [sourceCounitalMap, h1, LinearMap.mulRight_one, LinearMap.id_comp,
      LinearMap.lTensor_comp_mk, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      mk_apply, TensorProduct.rid_tmul, Algebra.algebraMap_eq_smul_one]

/-- In `ℚ`, `Δ(1) = 1 ⊗ 1`. -/
theorem comul_one_rat : comul (R := ℚ) (1 : ℚ) = 1 := by
  simp only [CommSemiring.comul_apply, Algebra.TensorProduct.one_def]

/-- Every (Mathlib) Hopf algebra is a weak Hopf algebra. -/
theorem nonempty_of_hopfAlgebra {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] :
    Nonempty (WeakHopfAlgebra R A) :=
  ⟨ofHopf⟩

/-- If `Δ(1) = 1 ⊗ 1`, the counit is multiplicative: `ε(ab) = ε(a) ε(b)`. -/
theorem counit_mul_of_comul_one {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] (h1 : comul (R := R) (1 : A) = 1) (a b : A) :
    counit (R := R) (a * b) = counit a * counit b := by
  have := WeakHopfAlgebra.counit_mul_mul (R := R) a 1 b
  rw [mul_one, h1, Algebra.TensorProduct.one_def] at this
  simpa only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_one, one_mul,
    LinearMap.mul'_apply] using this

/-- When `Δ(1) = 1 ⊗ 1` (a Hopf algebra), the tensor product `Δ(1)(V ⊗ W)` of `Rep(A)` is all of
`V ⊗_k W`. -/
theorem tensorRep_eq_top_of_comul_one {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] (h1 : comul (R := R) (1 : A) = 1) (V W : Type*) [AddCommMonoid V]
    [Module R V] [Module A V] [IsScalarTower R A V] [AddCommMonoid W] [Module R W] [Module A W]
    [IsScalarTower R A W] : tensorRep R A V W = ⊤ :=
  eq_top_iff.2 fun x _ => ⟨x, by simp only [tensorAction, LinearMap.coe_comp,
    Function.comp_apply, h1, AlgHom.toLinearMap_apply, map_one, Module.End.one_apply]⟩

/-- `Δ(h)` acts on `V ⊗ W` factorwise: if `Δ(h) = a ⊗ b`, then `h · (v ⊗ w) = a v ⊗ b w`. -/
theorem tensorAction_tmul_of_comul_eq {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] (V W : Type*) [AddCommMonoid V] [Module R V] [Module A V]
    [IsScalarTower R A V] [AddCommMonoid W] [Module R W] [Module A W] [IsScalarTower R A W]
    {h a b : A} (hc : comul (R := R) h = a ⊗ₜ[R] b) (v : V) (w : W) :
    tensorAction R A V W h (v ⊗ₜ[R] w) = (a • v) ⊗ₜ[R] (b • w) := by
  simp [tensorAction, hc, Module.endTensorEndAlgHom_apply, Algebra.lsmul_coe]

/-- For `ℚ × ℚ` acting on itself, `e₁ ⊗ e₂ ∉ Δ(1)(A ⊗ A)`: the tensor product of `Rep(A)` is a
proper subspace of `V ⊗_k W`. -/
theorem tmul_not_mem_tensorRep_prod :
    ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) ∉ tensorRep ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) := by
  rintro ⟨y, hy⟩
  let f : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
    LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)
  have hc : comul (R := ℚ) (1 : ℚ × ℚ) = ((1, 0) ⊗ₜ[ℚ] (1, 0)) + ((0, 1) ⊗ₜ[ℚ] (0, 1)) := by
    simp only [Prod.comul_apply, Prod.fst_one, CommSemiring.comul_apply, TensorProduct.map_tmul,
      LinearMap.coe_inl, Prod.snd_one, LinearMap.coe_inr]
  have key : ∀ t, f (tensorAction ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) 1 t) = 0 := by
    intro t
    induction t with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul v w =>
      obtain ⟨v₁, v₂⟩ := v
      obtain ⟨w₁, w₂⟩ := w
      simp [f, tensorAction, hc, Module.endTensorEndAlgHom_apply, Algebra.lsmul_coe]
  have := key y
  rw [hy] at this
  simp [f] at this

/-- In `ℚ × ℚ`, `e₁` acts on `1 ∈ A_t` (the unit object) by `ε_t(e₁ · 1) = e₁`, not by the
counit `ε(e₁) = 1`. -/
theorem unitAction_prod :
    (unitAction ℚ (ℚ × ℚ) (1, 0) ⟨1, 1, targetCounitalMap_prod 1⟩ : ℚ × ℚ) = (1, 0) := by
  simp only [unitAction, LinearMap.mk₂_apply, mul_one, targetCounitalMap_prod]

/-- A nonzero weak Hopf algebra with `Δ(1) = 1 ⊗ 1` (a Hopf algebra) is connected: `A_t = k 1`. -/
theorem isConnected_of_comul_one {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]
    [Nontrivial A] (h1 : comul (R := R) (1 : A) = 1) : WeakHopfAlgebra.IsConnected R A := by
  refine ⟨inferInstance, fun z _ hz => ?_⟩
  obtain ⟨h, rfl⟩ := LinearMap.mem_range.1 hz
  exact Algebra.mem_bot.2 ⟨counit h, (targetCounitalMap_of_comul_one h1 h).symm⟩

/-- `ℚ × ℚ` is not connected: `e₁` is central and lies in `A_t` but is not a scalar. -/
theorem not_isConnected_prod : ¬ WeakHopfAlgebra.IsConnected ℚ (ℚ × ℚ) := by
  rintro ⟨-, h⟩
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h (1, 0) (Subalgebra.mem_center_iff.2 fun b => mul_comm b _)
    ⟨(1, 0), targetCounitalMap_prod _⟩)
  have h₁ := congrArg Prod.fst hc
  have h₂ := congrArg Prod.snd hc
  simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h₁ h₂
  exact one_ne_zero (h₁.symm.trans h₂)

/-- The zero weak Hopf algebra is not connected (its unit object `0` is not simple). -/
theorem not_isConnected_of_subsingleton {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] [Subsingleton A] : ¬ WeakHopfAlgebra.IsConnected R A :=
  fun h => not_nontrivial A h.1

/-- The zero weak Hopf algebra is not coconnected (its dual is zero). -/
theorem not_isCoconnected_of_subsingleton {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] [Module.Free R A] [Module.Finite R A] [Subsingleton A] :
    ¬ WeakHopfAlgebra.IsCoconnected R A := by
  rintro ⟨⟨x, y, hxy⟩, -⟩
  refine hxy (WithConv.ext (LinearMap.ext fun a => ?_))
  rw [Subsingleton.elim a 0, map_zero, map_zero]

/-- The trivial Hopf algebra `ℚ` is coconnected: every functional on `ℚ` is a multiple of the
counit, the unit of `ℚ*`. -/
theorem isCoconnected_rat : WeakHopfAlgebra.IsCoconnected ℚ ℚ := by
  refine ⟨⟨⟨1, 0, fun h => ?_⟩⟩, fun z _ _ => Algebra.mem_bot.2 ⟨z 1, ?_⟩⟩
  · have := congrArg (fun φ : WithConv (Module.Dual ℚ ℚ) => φ 1) h
    simp at this
  · refine WithConv.ext (LinearMap.ext_ring ?_)
    change algebraMap ℚ (WithConv (Module.Dual ℚ ℚ)) (z 1) 1 = z 1
    simp

/-- `ℚ` is biconnected. -/
theorem isBiconnected_rat : WeakHopfAlgebra.IsBiconnected ℚ ℚ :=
  ⟨isConnected_of_comul_one comul_one_rat, isCoconnected_rat⟩

/-- `ℚ × ℚ` is not biconnected (it is not connected). -/
theorem not_isBiconnected_prod : ¬ WeakHopfAlgebra.IsBiconnected ℚ (ℚ × ℚ) :=
  fun h => not_isConnected_prod h.1

/-- A biconnected weak Hopf algebra is coconnected. -/
theorem IsBiconnected.isCoconnected {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] [Module.Free R A] [Module.Finite R A]
    (h : WeakHopfAlgebra.IsBiconnected R A) : WeakHopfAlgebra.IsCoconnected R A :=
  h.2

/-- A nonzero weak Hopf algebra with `Δ(1) = 1 ⊗ 1` (a Hopf algebra) is indecomposable. -/
theorem isIndecomposable_of_comul_one {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] [Nontrivial A] (h1 : comul (R := R) (1 : A) = 1) :
    WeakHopfAlgebra.IsIndecomposable R A := by
  refine ⟨inferInstance, fun z _ hz _ => ?_⟩
  obtain ⟨h, rfl⟩ := LinearMap.mem_range.1 hz
  exact Algebra.mem_bot.2 ⟨counit h, (targetCounitalMap_of_comul_one h1 h).symm⟩

/-- `ℚ × ℚ` is decomposable: `e₁ ∈ A_t ∩ A_s ∩ Z(A)` is not a scalar. -/
theorem not_isIndecomposable_prod : ¬ WeakHopfAlgebra.IsIndecomposable ℚ (ℚ × ℚ) := by
  rintro ⟨-, h⟩
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h (1, 0) (Subalgebra.mem_center_iff.2 fun b => mul_comm b _)
    ⟨(1, 0), targetCounitalMap_prod _⟩ ⟨(1, 0), sourceCounitalMap_prod _⟩)
  have h₁ := congrArg Prod.fst hc
  have h₂ := congrArg Prod.snd hc
  simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h₁ h₂
  exact one_ne_zero (h₁.symm.trans h₂)

/-- The zero weak Hopf algebra is not indecomposable. -/
theorem not_isIndecomposable_of_subsingleton {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] [Subsingleton A] : ¬ WeakHopfAlgebra.IsIndecomposable R A :=
  fun h => not_nontrivial A h.1

/-- Every (Mathlib) Hopf algebra is regular: `A_min = k 1` and `S(1) = 1`, though `S² ≠ id` in
general. -/
theorem isRegular_ofHopf {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] :
    letI : WeakHopfAlgebra R A := ofHopf
    WeakHopfAlgebra.IsRegular R A := by
  let _ : WeakHopfAlgebra R A := ofHopf
  intro x hx
  have hbot : minimalSubalgebra R A ≤ ⊥ := Algebra.adjoin_le <| by
    rintro _ (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact Algebra.mem_bot.2 ⟨counit h, (targetCounitalMap_of_bialgebra h).symm⟩
    · exact Algebra.mem_bot.2 ⟨counit h, (sourceCounitalMap_of_bialgebra h).symm⟩
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (hbot hx)
  change HopfAlgebraStruct.antipode R (HopfAlgebraStruct.antipode R (algebraMap R A c)) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, HopfAlgebra.antipode_one,
    HopfAlgebra.antipode_one]

/-- `ℚ × ℚ` (`S = id`) is regular. -/
theorem isRegular_prod : WeakHopfAlgebra.IsRegular ℚ (ℚ × ℚ) := fun _ _ => rfl

/-- Agreement of `WeakHopfAlgebra` with EGNO Definition 7.23.1 / Exercise 7.23.2(ii): a weak Hopf
algebra whose coproduct is unit-preserving, `Δ(1) = 1 ⊗ 1`, is an ordinary Hopf algebra — its
counit is multiplicative and its antipode satisfies `h₁ S(h₂) = ε(h) 1 = S(h₁) h₂`.
Catalogue: qt-def-weak-hopf-algebra. -/
theorem weakHopfAlgebra_agreement {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] (h1 : comul (R := R) (1 : A) = 1) :
    (∀ a b : A, counit (R := R) (a * b) = counit a * counit b) ∧
      (∀ h : A, LinearMap.mul' R A ((WeakHopfAlgebra.antipode R).lTensor A (comul h)) =
        algebraMap R A (counit h)) ∧
      ∀ h : A, LinearMap.mul' R A ((WeakHopfAlgebra.antipode R).rTensor A (comul h)) =
        algebraMap R A (counit h) :=
  ⟨counit_mul_of_comul_one h1, fun h => by
    rw [WeakHopfAlgebra.mul_antipode_lTensor_comul, targetCounitalMap_of_comul_one h1], fun h => by
    rw [WeakHopfAlgebra.mul_antipode_rTensor_comul, sourceCounitalMap_of_comul_one h1]⟩

/-- Agreement of `WeakHopfAlgebra` with the converse: a (Mathlib) Hopf algebra is a weak
Hopf algebra with `Δ(1) = 1 ⊗ 1` and the same antipode.
Catalogue: qt-def-weak-hopf-algebra. -/
theorem weakHopfAlgebra_ofHopf_agreement {R A : Type*} [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] :
    letI : WeakHopfAlgebra R A := ofHopf
    comul (R := R) (1 : A) = 1 ∧
      ∀ h : A, WeakHopfAlgebra.antipode R h = HopfAlgebraStruct.antipode R h :=
  ⟨Bialgebra.comul_one, fun _ => rfl⟩

/-- Agreement of `targetCounitalMap` / `sourceCounitalMap` with EGNO (7.92)-(7.93): writing
`Δ(1) = ∑ᵢ aᵢ ⊗ bᵢ` (Sweedler `1₁ ⊗ 1₂`), `ε_t(h) = ∑ᵢ ε(aᵢ h) bᵢ` and `ε_s(h) = ∑ᵢ aᵢ ε(h bᵢ)`.
Catalogue: qt-def-target-and-source-counital-maps-of-a-weak-hopf-algebra. -/
theorem counitalMap_agreement {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]
    {ι : Type*} (s : Finset ι) (a b : ι → A)
    (h1 : comul (R := R) (1 : A) = ∑ i ∈ s, a i ⊗ₜ[R] b i) (h : A) :
    targetCounitalMap R A h = ∑ i ∈ s, counit (R := R) (a i * h) • b i ∧
      sourceCounitalMap R A h = ∑ i ∈ s, counit (R := R) (h * b i) • a i := by
  constructor
  · simp only [targetCounitalMap, h1, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.flip_apply, mk_apply, LinearMap.mulLeft_apply, Finset.sum_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_sum, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul]
  · simp only [sourceCounitalMap, h1, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, mk_apply, LinearMap.mulRight_apply, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sum, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul]

/-- Agreement of `minimalSubalgebra` with EGNO §7.23 / ENO §4.1: `A_min` is the subalgebra
generated by `A_t = ε_t(A)` and `A_s = ε_s(A)`, i.e. the smallest subalgebra containing both.
Catalogue: qt-con-minimal-weak-hopf-subalgebra. -/
theorem minimalSubalgebra_agreement {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] (S : Subalgebra R A) :
    minimalSubalgebra R A ≤ S ↔
      (∀ h : A, targetCounitalMap R A h ∈ S) ∧ ∀ h : A, sourceCounitalMap R A h ∈ S := by
  rw [minimalSubalgebra, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff,
    Set.range_subset_iff]
  rfl

/-- In `ℚ × ℚ` (`ε_t = ε_s = id`), `A_min` is all of `A`: it contains `e₁ = ε_t(e₁)`, `e₂`.
Catalogue: qt-con-minimal-weak-hopf-subalgebra. -/
theorem minimalSubalgebra_prod : minimalSubalgebra ℚ (ℚ × ℚ) = ⊤ := by
  refine eq_top_iff.2 fun x _ => Algebra.subset_adjoin (Or.inl ⟨x, targetCounitalMap_prod x⟩)

section UnitObject
variable {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

/-- `ε_t(h) = Σ ε(1₁ h) 1₂` written as `lid ∘ ((ε ∘ (· h)) ⊗ id)` applied to `Δ(1)`. -/
theorem targetCounitalMap_eq_lid_rTensor (h : A) :
    targetCounitalMap R A h = TensorProduct.lid R A
      ((counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R h).rTensor A
        (comul (R := R) (1 : A))) := by
  have key : ∀ t : A ⊗[R] A, t * h ⊗ₜ[R] (1 : A) = (LinearMap.mulRight R h).rTensor A t := by
    intro t
    induction t with
    | zero => rw [zero_mul, map_zero]
    | add x y hx hy => rw [add_mul, map_add, hx, hy]
    | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul,
        LinearMap.mulRight_apply]
  simp only [targetCounitalMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.flip_apply, mk_apply, LinearMap.mulLeft_apply, key, LinearMap.rTensor_comp_apply]

/-- `ε(c · Σ f(a) b) = Σ f(a) ε(c b)` for `Σ a ⊗ b ∈ A ⊗ A`. -/
theorem counit_mul_lid_rTensor (c : A) (f : A →ₗ[R] R) (t : A ⊗[R] A) :
    counit (R := R) (c * TensorProduct.lid R A (f.rTensor A t)) =
      LinearMap.mul' R R (TensorProduct.map f (counit ∘ₗ LinearMap.mulLeft R c) t) := by
  induction t with
  | zero => simp only [map_zero, mul_zero]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul a b => simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Algebra.mul_smul_comm,
      map_smul, smul_eq_mul, TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mul'_apply]

/-- `ε_t(Σ f(a) b) = Σ f(a) ε_t(b)` for `Σ a ⊗ b ∈ A ⊗ A`. -/
theorem targetCounitalMap_lid_rTensor (f : A →ₗ[R] R) (t : A ⊗[R] A) :
    targetCounitalMap R A (TensorProduct.lid R A (f.rTensor A t)) =
      TensorProduct.lid R A (f.rTensor A ((targetCounitalMap R A).lTensor A t)) := by
  induction t with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul,
      map_smul]

/-- `(id ⊗ ε_t)Δ(1) = Δ(1)`: apply `id ⊗ ε ⊗ id` to the two forms of `(Δ ⊗ id)Δ(1)`. -/
theorem lTensor_targetCounitalMap_comul_one :
    (targetCounitalMap R A).lTensor A (comul (R := R) (1 : A)) = comul (R := R) (1 : A) := by
  let M : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] A :=
    (TensorProduct.lid R A ∘ₗ (counit (R := R) (A := A)).rTensor A).lTensor A
  have hL : M (TensorProduct.assoc R A A A ((comul (R := R) (A := A)).rTensor A
      (comul (R := R) (1 : A)))) = comul (R := R) (1 : A) := by
    have hs : ∀ (s : A ⊗[R] A) (b : A), M (TensorProduct.assoc R A A A (s ⊗ₜ[R] b)) =
        TensorProduct.rid R A ((counit (R := R) (A := A)).lTensor A s) ⊗ₜ[R] b := by
      intro s b
      induction s with
      | zero => simp only [zero_tmul, map_zero]
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul c d => simp only [TensorProduct.assoc_tmul, M, LinearMap.lTensor_tmul,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul]
    have : ∀ t : A ⊗[R] A, M (TensorProduct.assoc R A A A ((comul (R := R) (A := A)).rTensor A t))
        = t := by
      intro t
      induction t with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => rw [LinearMap.rTensor_tmul, hs, Coalgebra.lTensor_counit_comul,
          TensorProduct.rid_tmul, one_smul]
    exact this _
  have hR : ∀ X Y : A ⊗[R] A, M (TensorProduct.assoc R A A A
      ((TensorProduct.assoc R A A A).symm ((1 : A) ⊗ₜ[R] X) * Y ⊗ₜ[R] (1 : A))) =
      (TensorProduct.lid R A ∘ₗ (counit (R := R) (A := A)).rTensor A ∘ₗ
        LinearMap.mulLeft R X ∘ₗ (TensorProduct.mk R A A).flip 1).lTensor A Y := by
    intro X Y
    induction Y with
    | zero => simp only [zero_tmul, mul_zero, map_zero]
    | add y y' hy hy' => simp only [add_tmul, mul_add, map_add, hy, hy']
    | tmul a b =>
      induction X with
      | zero => simp only [tmul_zero, map_zero, zero_mul, LinearMap.lTensor_tmul,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply, mk_apply,
          LinearMap.mulLeft_apply, LinearEquiv.coe_coe]
      | add x x' hx hx' =>
        simp only [LinearMap.lTensor_tmul, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.flip_apply, mk_apply, LinearMap.mulLeft_apply, tmul_add, map_add,
          add_mul] at hx hx' ⊢
        rw [hx, hx']
      | tmul c d => simp only [LinearMap.lTensor_tmul, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.flip_apply, mk_apply, LinearMap.mulLeft_apply, LinearEquiv.coe_coe,
          TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          TensorProduct.assoc_tmul, M, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
          TensorProduct.tmul_smul]
  have e := congrArg (fun t => M (TensorProduct.assoc R A A A t))
    (WeakHopfAlgebra.rTensor_comul_comul_one' (R := R) (A := A))
  rw [hL, hR] at e
  exact e.symm

/-- `ε_t(1) = 1`. -/
theorem targetCounitalMap_apply_one : targetCounitalMap R A 1 = 1 := by
  rw [targetCounitalMap_eq_lid_rTensor]
  have : (counit (R := R) (A := A) ∘ₗ LinearMap.mulRight R (1 : A)) = counit := by
    simp only [LinearMap.mulRight_one, LinearMap.comp_id]
  rw [this, Coalgebra.rTensor_counit_comul]
  simp only [TensorProduct.lid_tmul, one_smul]

/-- `ε_t` is idempotent: it is the identity on `A_t = ε_t(A)` (7.93). -/
theorem targetCounitalMap_targetCounitalMap (y : A) :
    targetCounitalMap R A (targetCounitalMap R A y) = targetCounitalMap R A y := by
  rw [targetCounitalMap_eq_lid_rTensor y, targetCounitalMap_lid_rTensor,
    lTensor_targetCounitalMap_comul_one]

/-- `ε_t(x ε_t(y)) = ε_t(x y)`, by `ε(f h) = ε(f 1₂) ε(1₁ h)` (the axiom
`ε(fgh) = ε(fg₂)ε(g₁h)`). -/
theorem targetCounitalMap_mul_targetCounitalMap (x y : A) :
    targetCounitalMap R A (x * targetCounitalMap R A y) = targetCounitalMap R A (x * y) := by
  rw [targetCounitalMap_eq_lid_rTensor, targetCounitalMap_eq_lid_rTensor (x * y)]
  congr 3
  ext a
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply]
  have h1 := counit_mul_mul' (R := R) (a * x) 1 y
  rw [mul_one] at h1
  rw [← mul_assoc, ← mul_assoc, h1, targetCounitalMap_eq_lid_rTensor y, counit_mul_lid_rTensor]

/-- The unit object `A_t` of `Rep(A)` contains `1` (Exercise 7.23.3, first half of ⸤subalgebra⸥). -/
theorem unitRep_one_mem : (1 : A) ∈ unitRep R A :=
  ⟨1, targetCounitalMap_apply_one⟩

/-- Module law of the unit object: `1 · z = ε_t(z) = z` for `z ∈ A_t`. -/
theorem unitAction_one_apply (z : unitRep R A) : unitAction R A 1 z = z := by
  obtain ⟨z, y, rfl⟩ := z
  refine Subtype.ext ?_
  change targetCounitalMap R A (1 * targetCounitalMap R A y) = targetCounitalMap R A y
  rw [one_mul, targetCounitalMap_targetCounitalMap]

/-- Module law of the unit object: `(g h) · z = g · (h · z)`, i.e.
`ε_t(g ε_t(h z)) = ε_t(g h z)`. -/
theorem unitAction_mul_apply (g h : A) (z : unitRep R A) :
    unitAction R A (g * h) z = unitAction R A g (unitAction R A h z) := by
  refine Subtype.ext ?_
  change targetCounitalMap R A (g * h * z) =
    targetCounitalMap R A (g * targetCounitalMap R A (h * z))
  rw [targetCounitalMap_mul_targetCounitalMap, mul_assoc]

/-- `unitAction` makes `A_t` an `A`-module: the unit object of `Rep(A)`, `h · z = ε_t(h z)`. -/
theorem exists_module_unitRep : ∃ M : Module A (unitRep R A),
    ∀ (h : A) (z : unitRep R A), (letI := M; h • z) = unitAction R A h z :=
  ⟨Module.compHom (unitRep R A)
    ({ toFun := unitAction R A
       map_one' := LinearMap.ext fun z => unitAction_one_apply z
       map_mul' := fun g h => LinearMap.ext fun z => unitAction_mul_apply g h z
       map_zero' := map_zero _
       map_add' := map_add _ } : A →+* Module.End R (unitRep R A)), fun _ _ => rfl⟩

end UnitObject

end WeakHopfAlgebra.StructureSanity

namespace CategoryTheory.StructureSanity

universe u v w

open MonoidalCategory

section WeakQuasiHopf

variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {R : Type u} [Ring R] [Algebra k R]
  (F : QuasiTensorFunctor k C (AlgCat.Bimodules k R))

/-- The coproduct of `End_k(F)` is multiplicative. -/
theorem endComul_mul (a b : F.EndAlgebra) : F.endComul (a * b) = F.endComul a * F.endComul b := by
  refine NatTrans.ext (funext fun XY => ?_)
  simp only [QuasiTensorFunctor.endComul, End.mul_def, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]

/-- The coproduct of `End_k(F)` sends `0` to `0`. -/
theorem endComul_zero : F.endComul 0 = 0 := by
  refine NatTrans.ext (funext fun XY => ?_)
  simp [QuasiTensorFunctor.endComul]

/-- The counit of `End_k(F)` is multiplicative. -/
theorem endCounit_mul (a b : F.EndAlgebra) :
    F.endCounit (a * b) = F.endCounit a * F.endCounit b := by
  simp only [QuasiTensorFunctor.endCounit, End.mul_def, NatTrans.comp_app, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, Category.id_comp]

/-- The counit of `End_k(F)` sends `0` to `0`. -/
theorem endCounit_zero : F.endCounit 0 = 0 := by
  simp [QuasiTensorFunctor.endCounit]

/-- The coproduct of `End_k(F)` is unital: `Δ(1) = 1` in `End_k(F ⊗_R F)`. -/
theorem endComul_one : F.endComul 1 = 1 := by
  refine NatTrans.ext (funext fun XY => ?_)
  simp only [QuasiTensorFunctor.endComul, End.one_def, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, NatTrans.id_app]
  erw [Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  rfl

/-- The counit of `End_k(F)` is unital: `ε(1) = 1`. -/
theorem endCounit_one : F.endCounit 1 = 1 := by
  simp only [QuasiTensorFunctor.endCounit, End.one_def, NatTrans.id_app]
  erw [Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

/-- The associator of `End_k(F)` at `(X, Y, Z)` is
`α⁻¹ ∘ (1 ⊗ J_{Y,Z}⁻¹) ∘ J_{X,Y⊗Z}⁻¹ ∘ F(α_{X,Y,Z}) ∘ J_{X⊗Y,Z} ∘ (J_{X,Y} ⊗ 1)`. -/
theorem endAssociator_hom_app (X Y Z : C) :
    F.endAssociator.hom.app (X, Y, Z) = (Bimod.forget _).map
      ((F.tensorIso.hom.app (X, Y) ▷ F.toFunctor.obj Z) ≫ F.tensorIso.hom.app (X ⊗ Y, Z) ≫
        F.toFunctor.map (α_ X Y Z).hom ≫ F.tensorIso.inv.app (X, Y ⊗ Z) ≫
        (F.toFunctor.obj X ◁ F.tensorIso.inv.app (Y, Z)) ≫
        (α_ (F.toFunctor.obj X) (F.toFunctor.obj Y) (F.toFunctor.obj Z)).inv) := by
  change (Bimod.forget _).map
      (tensorHom (C := AlgCat.Bimodules k R) (F.tensorIso.hom.app (X, Y))
          (𝟙 (F.toFunctor.obj Z)) ≫ F.tensorIso.hom.app (X ⊗ Y, Z) ≫
        F.toFunctor.map (α_ X Y Z).hom ≫ F.tensorIso.inv.app (X, Y ⊗ Z) ≫
        tensorHom (C := AlgCat.Bimodules k R) (𝟙 (F.toFunctor.obj X))
          (F.tensorIso.inv.app (Y, Z)) ≫
        (α_ (F.toFunctor.obj X) (F.toFunctor.obj Y) (F.toFunctor.obj Z)).inv) = _
  rw [tensorHom_id]
  erw [id_tensorHom]
  rfl

end WeakQuasiHopf

/-- The forgetful fiber functor `Rep(G) → Vec`. -/
noncomputable def forgetFiber (G : Type) [Group G] : FiberFunctor ℚ (FDRep ℚ G) where
  toFunctor := Action.forget (FGModuleCat ℚ) G

/-- The forgetful fiber functor on `Rep(G)` is classical, for every group `G`. -/
theorem isClassical_forgetFiber (G : Type) [Group G] : (forgetFiber G).IsClassical :=
  fun _ => rfl

/-- A classical fiber functor kills exactly the zero representations. -/
theorem IsClassical.finrank_eq_zero_iff {G : Type} [Group G] {F : FiberFunctor ℚ (FDRep ℚ G)}
    (hF : F.IsClassical) (V : FDRep ℚ G) :
    Module.finrank ℚ (F.toFunctor.obj V).obj = 0 ↔ Module.finrank ℚ V.V.obj = 0 := by
  rw [hF V]

/-- Classicality is invariant under isomorphism of fiber functors. -/
theorem isClassical_iff_of_iso {k : Type u} [Field k] {G : Type u} [Group G]
    {F F' : FiberFunctor k (FDRep k G)} (e : F.toFunctor ≅ F'.toFunctor) :
    F.IsClassical ↔ F'.IsClassical := by
  have h : ∀ V : FDRep k G, Module.finrank k (F.toFunctor.obj V).obj =
      Module.finrank k (F'.toFunctor.obj V).obj := fun V =>
    (FGModuleCat.isoToLinearEquiv (e.app V)).finrank_eq
  exact ⟨fun hF V => (h V).symm.trans (hF V), fun hF V => (h V).trans (hF V)⟩

/-- A classical fiber functor sends the trivial representation `𝟙 = k` to a line. -/
theorem IsClassical.finrank_unit {k : Type u} [Field k] {G : Type u} [Group G]
    {F : FiberFunctor k (FDRep k G)} (hF : F.IsClassical) :
    Module.finrank k (F.toFunctor.obj (𝟙_ (FDRep k G))).obj = 1 := by
  rw [hF]
  exact Module.finrank_self k

section SubgroupAlgebra

open TwistedMonoidGradedVect

variable {k : Type} [Field k] {G : Type} [Group G] (ω : G × G × G → kˣ) (L : Subgroup G)

/-- `A(L)` vanishes in every degree `g ∉ L`. -/
theorem subsingleton_subgroupAlgebra (g : Additive G) (hg : g.toMul ∉ L) :
    Subsingleton ((subgroupAlgebra ω L : MonoidGradedVect k G) g) := by
  have : IsEmpty {a : L // (a : G) = g.toMul} := ⟨fun a => hg (a.2 ▸ a.1.2)⟩
  change Subsingleton ({a : L // (a : G) = g.toMul} →₀ k)
  infer_instance

/-- `A(L)` is nonzero in every degree `g ∈ L`. -/
theorem nontrivial_subgroupAlgebra (g : Additive G) (hg : g.toMul ∈ L) :
    Nontrivial ((subgroupAlgebra ω L : MonoidGradedVect k G) g) := by
  have : Nonempty {a : L // (a : G) = g.toMul} := ⟨⟨⟨g.toMul, hg⟩, rfl⟩⟩
  change Nontrivial ({a : L // (a : G) = g.toMul} →₀ k)
  infer_instance

variable [DecidableEq G] [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ);
  groupCohomology.IsMulActionCocycle₃ ω)]

/-- The multiplication of `A(L, ψ)` sends `δ_x ⊗ δ_y` to `ψ(x, y) δ_{xy}`. -/
theorem subgroupAlgebraMul_single (ψ : L → L → kˣ) (x y : L) :
    (GradedObject.Monoidal.ιTensorObj (C := ModuleCat k)
      (subgroupAlgebra ω L : MonoidGradedVect k G) (subgroupAlgebra ω L : MonoidGradedVect k G)
      (Additive.ofMul (x : G)) (Additive.ofMul (y : G)) (Additive.ofMul ((x * y : L) : G)) rfl ≫
        subgroupAlgebraMul ω L ψ (Additive.ofMul ((x * y : L) : G))).hom
      (Finsupp.single ⟨x, rfl⟩ 1 ⊗ₜ Finsupp.single ⟨y, rfl⟩ 1) =
    (ψ x y : k) • (Finsupp.single ⟨x * y, rfl⟩ 1 :
      {z : L // (z : G) = (Additive.ofMul ((x * y : L) : G)).toMul} →₀ k) := by
  simp only [subgroupAlgebraMul]
  erw [GradedObject.Monoidal.ι_tensorObjDesc, ModuleCat.hom_ofHom]
  show Finsupp.linearCombination k (M := {z : L // (z : G) = x * y} →₀ k) _
    (finsuppTensorFinsupp' k {a : L // (a : G) = x} {a : L // (a : G) = y}
      (Finsupp.single ⟨x, rfl⟩ 1 ⊗ₜ[k] Finsupp.single ⟨y, rfl⟩ 1)) = _
  rw [finsuppTensorFinsupp'_single_tmul_single, Finsupp.linearCombination_single, one_mul,
    one_smul]

end SubgroupAlgebra

end CategoryTheory.StructureSanity
