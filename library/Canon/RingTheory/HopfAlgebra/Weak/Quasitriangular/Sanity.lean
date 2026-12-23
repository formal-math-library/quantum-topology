import Canon.Lemmas.ComplementaryLemmas.WeakHopf.GroupAction
import Canon.RingTheory.HopfAlgebra.Weak.Basic.Sanity
import Canon.RingTheory.HopfAlgebra.Weak.Quasitriangular
import Mathlib.Algebra.Algebra.Subalgebra.Pi
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Tactic.LinearCombination

open Coalgebra TensorProduct WeakHopfAlgebra

namespace WeakHopfAlgebra.QuasitriangularSanity

local notation "C3" => MonoidAlgebra ℚ (Multiplicative (ZMod 3))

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

/-- The antipode of `ℚ` is the identity. -/
theorem antipode_rat (x : ℚ) : antipode ℚ x = x := rfl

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

/-- In `ℚ`, `ε_t = id`. -/
theorem targetCounitalMap_rat (x : ℚ) : targetCounitalMap ℚ ℚ x = x := by
  simp only [targetCounitalMap, CommSemiring.comul_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.flip_apply, mk_apply, LinearMap.mulLeft_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.rTensor_tmul,
      CommSemiring.counit_apply, TensorProduct.lid_tmul, smul_eq_mul]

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

/-- `ℚ[C₃]` is a weak Hopf algebra through its Hopf algebra structure. -/
noncomputable instance instC3 : WeakHopfAlgebra ℚ C3 := ofHopf

/-- The antipode of `ℚ[C₃]` is Mathlib's. -/
theorem antipode_C3 (x : C3) : antipode ℚ x = HopfAlgebraStruct.antipode ℚ x := rfl

/-- The generator `g` of `C₃` in `ℚ[C₃]`. -/
noncomputable abbrev gC3 : C3 := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- `g⁻¹ = g²` in `C₃`. -/
theorem inv_ofAdd_one : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 2 := by
  decide

/-- `1 ≠ g` in `C₃`. -/
theorem one_ne_ofAdd_one : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 := by decide

/-- The coefficient functional `δ_x` on `ℚ[C₃]`. -/
noncomputable def deltaC3 (x : Multiplicative (ZMod 3)) : Module.Dual ℚ C3 :=
  Finsupp.lapply x ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- `δ_x(y) = [y = x]` on group elements. -/
theorem deltaC3_single (x y : Multiplicative (ZMod 3)) (r : ℚ) :
    deltaC3 x (MonoidAlgebra.single y r) = if y = x then r else 0 := by
  simp only [deltaC3, MonoidAlgebra.coeffLinearEquiv, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, Equiv.linearEquiv_apply, MonoidAlgebra.coeffEquiv_apply,
      MonoidAlgebra.coeff_single, Finsupp.lapply_apply, Finsupp.single_apply]

/-- For the discrete groupoid `ℚ × ℚ`, with `π₁ = fst`, `π₂ = snd` the primitive idempotents of
`A*`, the off-diagonal block `A₁₂ = p₂ A p₁` is zero. -/
theorem block_prod_fst_snd : block ℚ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) = ⊥ := by
  rw [block, LinearMap.range_eq_bot]
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, b⟩ := x
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Prod.comul_apply,
      CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.coe_inl, LinearMap.coe_inr,
      map_add, LinearMap.lTensor_tmul, LinearMap.coe_snd, antipode_prod, tmul_zero, zero_add,
      TensorProduct.rid_tmul, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, map_zero,
      LinearMap.rTensor_tmul, LinearMap.fst_apply, zero_tmul, LinearMap.zero_apply]

/-- For `ℚ × ℚ`, `e₁ = (1, 0)` lies in the diagonal block `A₁₁`. -/
theorem mem_block_prod_fst : ((1 : ℚ), (0 : ℚ)) ∈
    block ℚ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) := by
  rw [block]
  exact LinearMap.mem_range.2 ⟨((1 : ℚ), (0 : ℚ)), by simp only [LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, Prod.comul_apply, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearMap.coe_inl, map_zero, add_zero,
      LinearMap.lTensor_tmul, LinearMap.coe_fst, antipode_prod, TensorProduct.rid_tmul, one_smul,
      LinearMap.rTensor_tmul, LinearMap.fst_apply, TensorProduct.lid_tmul]⟩

/-- In `ℚ[C₃]`, `g ∈ block(δ_g, δ_{g²})`: `π(g) g π'(S g) = δ_g(g) δ_{g²}(g⁻¹) g = g`, which uses
both the antipode and the order of the two functionals. -/
theorem gC3_mem_block : gC3 ∈
    block ℚ (deltaC3 (Multiplicative.ofAdd 1)) (deltaC3 (Multiplicative.ofAdd 2)) := by
  rw [block]
  exact LinearMap.mem_range.2 ⟨gC3, by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        MonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.comul_eq_tmul_self,
        LinearMap.lTensor_tmul, antipode_C3, MonoidAlgebra.antipode_single, inv_ofAdd_one,
        CommSemiring.antipode_eq_id, LinearMap.id_coe, id_eq, deltaC3_single, ↓reduceIte,
        TensorProduct.rid_tmul, one_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]⟩

/-- On the weak Hopf algebra `ℚ × ℚ`, `R = R̄ = Δ(1)` (the symmetric braiding of
`Rep(ℚ × ℚ) = Vec ⊕ Vec`): the trivial, symmetric quasitriangular structure on a genuinely weak
carrier (`Δ(1) ≠ 1 ⊗ 1`); booked `degenerate` (R-matrix trivial), see the Inhabitants section. -/
def rMatrixProd : RMatrix ℚ (ℚ × ℚ) where
  r := comul 1
  rBar := comul 1
  comm_comul_one_mul := by
    rw [Coalgebra.comm_comul, ← WeakHopfAlgebra.comul_mul, mul_one]
  mul_comul_one := by rw [← WeakHopfAlgebra.comul_mul, mul_one]
  comul_one_mul_rBar := by rw [← WeakHopfAlgebra.comul_mul, mul_one]
  rBar_mul_comm_comul_one := by
    rw [Coalgebra.comm_comul, ← WeakHopfAlgebra.comul_mul, mul_one]
  mul_rBar := by rw [Coalgebra.comm_comul, ← WeakHopfAlgebra.comul_mul, mul_one]
  rBar_mul := by rw [← WeakHopfAlgebra.comul_mul, mul_one]
  comm_comul_mul := fun h => by rw [Coalgebra.comm_comul]; exact mul_comm _ _
  lTensor_comul := by simp only [Prod.comul_apply, Prod.fst_one, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearMap.coe_inl, Prod.snd_one, LinearMap.coe_inr, map_add,
      LinearMap.lTensor_tmul, map_zero, add_zero, zero_add, mk_apply, add_tmul,
      TensorProduct.assoc_tmul, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Prod.mk_mul_mk, mul_one, mul_zero, one_mul, Prod.mk_zero_zero, zero_tmul]
  rTensor_comul := by simp only [Prod.comul_apply, Prod.fst_one, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearMap.coe_inl, Prod.snd_one, LinearMap.coe_inr, map_add,
      LinearMap.rTensor_tmul, tmul_zero, map_zero, add_zero, zero_add, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, mk_apply, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      mul_add, one_mul, Prod.mk_mul_mk, mul_zero, Prod.mk_zero_zero]

/-- On the weak Hopf algebra `ℚ × ℚ`, `R = R̄ = Δ(1)` is an R-matrix (the symmetric braiding of
`Rep(ℚ × ℚ) = Vec ⊕ Vec`). -/
theorem exists_rMatrix_prod : ∃ ρ : RMatrix ℚ (ℚ × ℚ), ρ.r = comul 1 ∧ ρ.rBar = comul 1 :=
  ⟨rMatrixProd, rfl, rfl⟩

/-- On the cocommutative Hopf algebra `ℚ[C₃]`, `R = 1 ⊗ 1` is an R-matrix. -/
theorem exists_rMatrix_C3 : ∃ ρ : RMatrix ℚ C3, ρ.r = 1 :=
  ⟨{ r := 1
     rBar := 1
     comm_comul_one_mul := by simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def,
         comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
     mul_comul_one := by simp only [Bialgebra.comul_one, mul_one]
     comul_one_mul_rBar := by simp only [Bialgebra.comul_one, mul_one]
     rBar_mul_comm_comul_one := by simp only [Algebra.TensorProduct.one_def, Bialgebra.comul_one,
         comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
     mul_rBar := by simp only [Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul,
         mul_one, Bialgebra.comul_one, comm_tmul]
     rBar_mul := by simp only [mul_one, Bialgebra.comul_one]
     comm_comul_mul := fun h => by simp only [comm_comul, mul_one, one_mul]
     lTensor_comul := by simp only [Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul,
         Bialgebra.comul_one, mk_apply, TensorProduct.assoc_tmul,
         Algebra.TensorProduct.tmul_mul_tmul, mul_one]
     rTensor_comul := by simp only [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
         Bialgebra.comul_one, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, mk_apply,
         Algebra.TensorProduct.tmul_mul_tmul, mul_one] }, rfl⟩

/-- `R = 0` is not an R-matrix of `ℚ × ℚ` (it has no inverse `R̄` with `R R̄ = Δᵒᵖ(1)`). -/
theorem not_exists_rMatrix_prod_zero : ¬ ∃ ρ : RMatrix ℚ (ℚ × ℚ), ρ.r = 0 := by
  rintro ⟨ρ, hρ⟩
  have h := ρ.mul_rBar
  rw [hρ, zero_mul] at h
  have h' := congrArg (LinearMap.mul' ℚ (ℚ × ℚ)) h
  simp only [map_zero, Prod.comul_apply, Prod.fst_one, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearMap.coe_inl, Prod.snd_one, LinearMap.coe_inr, map_add,
      comm_tmul, LinearMap.mul'_apply, Prod.mk_mul_mk, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      zero_add] at h'
  exact absurd (congrArg Prod.fst h') (by simp only [Prod.fst_zero, zero_ne_one, not_false_eq_true])

/-- If `R = a ⊗ b` then `u = S(b) a` (`u = S(R⁽²⁾) R⁽¹⁾`, not `S(R⁽¹⁾) R⁽²⁾` or `R⁽¹⁾ S(R⁽²⁾)`). -/
theorem drinfeldElement_of_r_eq_tmul {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] (ρ : RMatrix R A) (a b : A) (h : ρ.r = a ⊗ₜ[R] b) :
    ρ.drinfeldElement = antipode R b * a := by
  simp only [RMatrix.drinfeldElement, h, comm_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      LinearMap.mul'_apply]

/-- For `R = Δ(1)` on `ℚ × ℚ` the Drinfeld element is `Σ S(eᵢ) eᵢ = 1`. -/
theorem drinfeldElement_prod (ρ : RMatrix ℚ (ℚ × ℚ)) (h : ρ.r = comul 1) :
    ρ.drinfeldElement = 1 := by
  simp only [RMatrix.drinfeldElement, h, Prod.comul_apply, Prod.fst_one, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearMap.coe_inl, Prod.snd_one, LinearMap.coe_inr, map_add,
      comm_tmul, antipode_prod, LinearMap.id_coe, id_eq, LinearMap.mul'_apply, Prod.mk_mul_mk,
      mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add, Prod.mk_eq_one, and_self]

/-- For `R = Δ(1)` on `ℚ × ℚ`, `ν = 1` is a ribbon element (`Δ(1) = R₂₁ R`, not `1 ⊗ 1`). -/
theorem isRibbonElement_one_prod (ρ : RMatrix ℚ (ℚ × ℚ)) (h : ρ.r = comul 1) :
    ρ.IsRibbonElement 1 := by
  refine ⟨isUnit_one, Subalgebra.one_mem _, by rw [antipode_prod], ?_⟩
  rw [h, Coalgebra.comm_comul, ← WeakHopfAlgebra.comul_mul, mul_one,
    ← Algebra.TensorProduct.one_def, mul_one]

/-- `0` is never a ribbon element of `ℚ × ℚ`, though it is central, `S`-fixed and has
`Δ(0) = R₂₁ R (0 ⊗ 0)`. -/
theorem not_isRibbonElement_zero (ρ : RMatrix ℚ (ℚ × ℚ)) : ¬ ρ.IsRibbonElement 0 :=
  fun h => not_isUnit_zero h.1

/-- In `ℚ[C₃]`, `g` is a central group-like unit but not a ribbon element, since `S(g) = g² ≠ g`. -/
theorem not_isRibbonElement_gC3 (ρ : RMatrix ℚ C3) : ¬ ρ.IsRibbonElement gC3 := by
  intro h
  have h1 := congrArg (deltaC3 (Multiplicative.ofAdd 1)) h.2.2.1
  simp only [antipode_C3, MonoidAlgebra.antipode_single, inv_ofAdd_one, CommSemiring.antipode_eq_id,
      LinearMap.id_coe, id_eq, deltaC3_single, EmbeddingLike.apply_eq_iff_eq, ↓reduceIte,
      ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not] at h1
  exact absurd h1 (by decide)

/-- For `ℚ × ℚ`, `C⁰ = A_t ∩ Z(A)` contains `e₁ = (1, 0)`: it is `A`, not the scalars. -/
theorem mem_coHochschildCochains_prod_zero :
    ((1 : ℚ), (0 : ℚ)) ∈ coHochschildCochains ℚ (ℚ × ℚ) ⊤ 0 := by
  rw [coHochschildCochains]
  exact Submodule.mem_inf.2 ⟨LinearMap.mem_range.2 ⟨((1 : ℚ), (0 : ℚ)), targetCounitalMap_prod _⟩,
    (Subalgebra.mem_toSubmodule _).2 ((Subalgebra.mem_centralizer_iff ℚ).2 fun b _ => mul_comm b _)⟩

/-- For the Hopf algebra `ℚ[C₃]`, `C⁰ = A_t ∩ Z(A) = ℚ 1`, so the central element `g` is not in
it. -/
theorem gC3_not_mem_coHochschildCochains : gC3 ∉ coHochschildCochains ℚ C3 ⊤ 0 := by
  rw [coHochschildCochains]
  intro h
  obtain ⟨x, hx⟩ := LinearMap.mem_range.1 (Submodule.mem_inf.1 h).1
  rw [targetCounitalMap_of_bialgebra] at hx
  have := congrArg (fun y : C3 => y.coeff (Multiplicative.ofAdd 1)) hx
  simp only [MonoidAlgebra.coe_algebraMap, Algebra.algebraMap_self, RingHom.coe_id,
      Function.comp_apply, id_eq, MonoidAlgebra.coeff_single, ne_eq, one_ne_ofAdd_one,
      not_false_eq_true, Finsupp.single_eq_of_ne', Finsupp.single_eq_same, zero_ne_one] at this

/-- For `ℚ × ℚ`, `δ¹(1) = Ad(1)(1 ⊗ 1 − Δ(1) + 1 ⊗ 1) = Δ(1)`. -/
theorem coHochschildDifferential_prod_one :
    coHochschildDifferential ℚ (ℚ × ℚ) 1 ((1 : ℚ), (1 : ℚ)) =
      (comul (R := ℚ) (1 : ℚ × ℚ) : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) := by
  simp only [Nat.rec_one, Nat.add_one_sub_one, Nat.rec_zero, coHochschildDifferential,
      Nat.reduceAdd, adjointAction, iteratedComul, LinearMap.rTensor_id, LinearMap.id_comp,
      LinearMap.flip_mul, LinearMap.coe_comp, Function.comp_apply, Prod.comul_apply, Prod.fst_one,
      CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.coe_inl, Prod.snd_one,
      LinearMap.coe_inr, map_add, lift.tmul, LinearMap.compl₁₂_apply, tmul_zero, map_zero, add_zero,
      antipode_prod, zero_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      pow_zero, coface, one_smul, pow_one, even_two, Even.neg_pow, one_pow, LinearMap.add_apply,
      mk_apply, LinearMap.smul_apply, smul_add, neg_smul, LinearMap.flip_apply,
      LinearMap.llcomp_apply, LinearMap.mul_apply_apply, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, Prod.mk_mul_mk, mul_neg, mul_zero,
      Prod.mk_zero_zero, ← neg_add, add_neg_cancel]

/-- In the Hopf algebra `ℚ[C₃]`, `Δₙ(1) = 1`. -/
theorem iteratedComul_C3_one : ∀ n : ℕ, iteratedComul ℚ C3 n 1 = 1
  | 0 => rfl
  | n + 1 => by
    show (iteratedComul ℚ C3 n).rTensor C3 (comul (1 : C3)) = (1 : tensorPow ℚ C3 n ⊗[ℚ] C3)
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def (A := C3) (B := C3),
      LinearMap.rTensor_tmul, iteratedComul_C3_one n]
    all_goals rfl

/-- In the Hopf algebra `ℚ[C₃]`, `Ad(1)` is the identity. -/
theorem adjointAction_C3_one (n : ℕ) (x : tensorPow ℚ C3 n) : adjointAction ℚ C3 n 1 x = x := by
  simp only [adjointAction, LinearMap.comp_apply, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def (A := C3) (B := C3), TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.llcomp_apply, LinearMap.mul_apply', LinearMap.flip_apply,
    antipode_C3, HopfAlgebra.antipode_one, iteratedComul_C3_one, one_mul, mul_one]

/-- For any weak Hopf algebra, `Ad(h)(1) = h₁ S(h₂) = ε_t(h)` on `A`; without the antipode in `Ad`
this would be `h₁ h₂` (`g²`, not `1 = ε_t(g)`, for `g ∈ C₃`). -/
theorem adjointAction_zero_apply_one {R A : Type*} [CommRing R] [Ring A] [WeakHopfAlgebra R A]
    (h : A) : adjointAction R A 0 h 1 = targetCounitalMap R A h := by
  have key : ∀ t : A ⊗[R] A, TensorProduct.lift ((LinearMap.llcomp R A A A).compl₁₂
      (LinearMap.mul R A) ((LinearMap.mul R A).flip ∘ₗ antipode R)) t 1 =
        LinearMap.mul' R A ((antipode R).lTensor A t) := by
    intro t
    induction t with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul x y =>
      simp only [lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.llcomp_apply, LinearMap.flip_apply, LinearMap.mul_apply_apply, one_mul,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [← mul_antipode_lTensor_comul (R := R) h, ← key]
  simp only [Nat.rec_zero, adjointAction, iteratedComul, LinearMap.comp_id, LinearMap.id_comp,
    LinearMap.coe_comp, Function.comp_apply]

/-- For `ℚ[C₃]`, `δ²(1 ⊗ g) = 1⊗1⊗g − 1⊗1⊗g + 1⊗g⊗g − 1⊗g⊗1` (cofaces in the right places). -/
theorem coHochschildDifferential_C3_two :
    coHochschildDifferential ℚ C3 2 ((1 : C3) ⊗ₜ[ℚ] gC3) =
      (((1 : C3) ⊗ₜ[ℚ] gC3) ⊗ₜ[ℚ] gC3 - ((1 : C3) ⊗ₜ[ℚ] gC3) ⊗ₜ[ℚ] (1 : C3) :
        (C3 ⊗[ℚ] C3) ⊗[ℚ] C3) := by
  rw [coHochschildDifferential, LinearMap.comp_apply, adjointAction_C3_one]
  simp only [Nat.add_one_sub_one, Nat.rec_one, Nat.reduceAdd, coface, zero_add, Nat.rec_zero,
      smul_ite, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, zero_le, ↓reduceIte,
      pow_zero, one_smul, Std.le_refl, pow_succ, mul_neg, mul_one, Nat.not_ofNat_le_one, neg_neg,
      Nat.succ_ne_self, LinearMap.add_apply, LinearMap.rTensor_tmul, mk_apply, LinearMap.smul_apply,
      Bialgebra.comul_one, Algebra.TensorProduct.one_def (A := C3) (B := C3), neg_smul,
      add_neg_cancel, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.lTensor_tmul, MonoidAlgebra.isGroupLikeElem_single_one,
      IsGroupLikeElem.comul_eq_tmul_self, TensorProduct.assoc_symm_tmul, LinearMap.flip_apply]
  all_goals abel_nf

/-- In `ℚ`, `δ¹(c) = c ⊗ 1`. -/
theorem coHochschildDifferential_rat_one (c : ℚ) :
    coHochschildDifferential ℚ ℚ 1 c = (c ⊗ₜ[ℚ] (1 : ℚ) : ℚ ⊗[ℚ] ℚ) := by
  simp only [Nat.rec_one, Nat.add_one_sub_one, Nat.rec_zero, coHochschildDifferential,
      Nat.reduceAdd, adjointAction, iteratedComul, LinearMap.rTensor_id, LinearMap.id_comp,
      LinearMap.flip_mul, LinearMap.coe_comp, Function.comp_apply, CommSemiring.comul_apply,
      lift.tmul, LinearMap.compl₁₂_apply, antipode_rat, zero_add, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton, pow_zero, coface, one_smul, pow_one, even_two,
      Even.neg_pow, one_pow, LinearMap.add_apply, mk_apply, LinearMap.smul_apply, neg_smul,
      add_neg_cancel, LinearMap.flip_apply, LinearMap.llcomp_apply, LinearMap.mul_apply_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- Every `c ∈ ℚ` is a 1-cochain of `(ℚ, ℚ)`. -/
theorem mem_coHochschildCochains_rat_one (c : ℚ) : c ∈ coHochschildCochains ℚ ℚ ⊤ 1 := by
  rw [coHochschildCochains]
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · simp only [Nat.reduceAdd, Nat.add_one_sub_one, Nat.rec_zero, adjointAction, iteratedComul,
      LinearMap.comp_id, LinearMap.flip_mul, LinearMap.id_comp, LinearMap.coe_comp,
      Function.comp_apply, CommSemiring.comul_apply, lift.tmul, LinearMap.compl₁₂_apply,
      antipode_rat, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.llcomp_apply,
      LinearMap.mul_apply_apply, one_mul, LinearMap.id_coe, id_eq, sub_self]
  · simp only [Nat.reduceAdd, Nat.add_one_sub_one, Nat.rec_zero, Algebra.mem_top,
      targetCounitalMap_rat, sub_self, LinearMap.ker_zero, iInf_pos, iInf_top, Submodule.mem_top]

/-- For `ℚ × ℚ`, every element lies in `C⁰ = A_t ∩ Z(A)`. -/
theorem mem_coHochschildCochains_prod_zero_of (x : ℚ × ℚ) :
    x ∈ coHochschildCochains ℚ (ℚ × ℚ) ⊤ 0 := by
  rw [coHochschildCochains]
  exact Submodule.mem_inf.2 ⟨LinearMap.mem_range.2 ⟨x, targetCounitalMap_prod x⟩,
    (Subalgebra.mem_toSubmodule _).2 ((Subalgebra.mem_centralizer_iff ℚ).2 fun b _ => mul_comm b _)⟩

/-- `H⁰(ℚ × ℚ, ℚ × ℚ) = End(𝟙)` is 2-dimensional: the unit of `Rep(ℚ × ℚ)` has two simple
summands. -/
theorem finrank_coHochschildCohomology_prod_zero :
    Module.finrank ℚ (CoHochschildCohomology ℚ (⊤ : Subalgebra ℚ (ℚ × ℚ)) 0) = 2 := by
  have hC : coHochschildCochains ℚ (ℚ × ℚ) ⊤ 0 = ⊤ :=
    eq_top_iff.2 fun x _ => mem_coHochschildCochains_prod_zero_of x
  have hZ : coHochschildCocycles ℚ (⊤ : Subalgebra ℚ (ℚ × ℚ)) 0 = ⊤ := by
    rw [coHochschildCocycles, hC, top_inf_eq, LinearMap.ker_eq_top]
    refine LinearMap.ext fun x => ?_
    change x - (antipode ℚ : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) x = 0
    rw [antipode_prod, sub_self]
  have hB : (coHochschildCoboundaries ℚ (⊤ : Subalgebra ℚ (ℚ × ℚ)) 0).comap
      (coHochschildCocycles ℚ (⊤ : Subalgebra ℚ (ℚ × ℚ)) 0).subtype = ⊥ := by
    rw [coHochschildCoboundaries, Submodule.comap_bot, Submodule.ker_subtype]
  refine (Submodule.quotEquivOfEqBot _ hB).finrank_eq.trans ?_
  rw [hZ, finrank_top]
  show Module.finrank ℚ (ℚ × ℚ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- `H¹(ℚ, ℚ) = 0`: a 1-cocycle `c` has `δ¹(c) = c ⊗ 1 = 0`. -/
theorem subsingleton_coHochschildCohomology_rat_one :
    Subsingleton (CoHochschildCohomology ℚ (⊤ : Subalgebra ℚ ℚ) 1) := by
  have hz : ∀ z : coHochschildCocycles ℚ (⊤ : Subalgebra ℚ ℚ) 1, z = 0 := by
    intro z
    have h := LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).2
    rw [coHochschildDifferential_rat_one] at h
    have h' := congrArg (TensorProduct.lid ℚ ℚ) h
    rw [TensorProduct.lid_tmul, map_zero, smul_eq_mul, mul_one] at h'
    exact Subtype.ext h'
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [hz x, hz y]

/-- `H²(ℚ, ℚ) = 0`: every 2-cocycle `t ∈ ℚ ⊗ ℚ` is `δ¹(lid t)`. -/
theorem subsingleton_coHochschildCohomology_rat_two :
    Subsingleton (CoHochschildCohomology ℚ (⊤ : Subalgebra ℚ ℚ) 2) := by
  have key : ∀ t : ℚ ⊗[ℚ] ℚ, (TensorProduct.lid ℚ ℚ t) ⊗ₜ[ℚ] (1 : ℚ) = t := by
    intro t
    induction t with
    | zero => simp only [map_zero, zero_tmul]
    | add x y hx hy => rw [map_add, add_tmul, hx, hy]
    | tmul a b =>
      rw [TensorProduct.lid_tmul, smul_eq_mul, mul_comm, ← smul_eq_mul, TensorProduct.smul_tmul,
        smul_eq_mul, mul_one]
  have h0 : ∀ a : CoHochschildCohomology ℚ (⊤ : Subalgebra ℚ ℚ) 2, a = 0 := by
    intro a
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, coHochschildCoboundaries]
    refine LinearMap.mem_range.2 ⟨⟨TensorProduct.lid ℚ ℚ z.1,
      mem_coHochschildCochains_rat_one _⟩, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [coHochschildDifferential_rat_one]
    exact key _
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

namespace Radford

noncomputable section

/-- `ℤ/2`, multiplicatively. -/
abbrev G := Multiplicative (ZMod 2)

/-- The carrier `ℚ[ℤ/2]`. -/
abbrev H := MonoidAlgebra ℚ G

/-- `ℚ[ℤ/2]` as a weak Hopf algebra, through its (Mathlib) Hopf algebra structure. -/
instance instRadWeak : WeakHopfAlgebra ℚ H := ofHopf

/-- The generator `g` of `ℤ/2`, a group-like element of `H`. -/
def gen : H := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- The scalar `1/2 ∈ H`. -/
def half : H := algebraMap ℚ H (1 / 2)

/-- The idempotent `e = (1 - g)/2` of the sign character. -/
def e : H := half * (1 - gen)

/-- `g² = 1` in `ℤ/2`. -/
theorem ofAdd_mul_self : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
  decide

/-- `g⁻¹ = g` in `ℤ/2`. -/
theorem ofAdd_inv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide

/-- `g ≠ 1` in `ℤ/2`. -/
theorem ofAdd_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide

/-- `g * g = 1` in `H`. -/
theorem gen_mul_gen : gen * gen = 1 := by
  show MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) *
    MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 = MonoidAlgebra.single 1 1
  rw [MonoidAlgebra.single_mul_single, ofAdd_mul_self, mul_one]

/-- `g ≠ 1` in `H`. -/
theorem gen_ne_one : gen ≠ 1 := fun h => by
  have h' : MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ) =
      MonoidAlgebra.single 1 1 := h
  exact ofAdd_ne_one (MonoidAlgebra.single_left_injective one_ne_zero h')

/-- `½ + ½ = 1` in `H`. -/
theorem half_add_half : half + half = 1 := by
  rw [half, ← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]

/-- `e` is idempotent. -/
theorem e_mul_e : e * e = e := by
  rw [e]; linear_combination (half * half) * gen_mul_gen + (half * (1 - gen)) * half_add_half

/-- `2e = 1 - g`. -/
theorem two_e : e + e = 1 - gen := by
  rw [e]; linear_combination (1 - gen) * half_add_half

/-- `Δ(g) = g ⊗ g`. -/
theorem comul_gen : comul (R := ℚ) gen = gen ⊗ₜ gen :=
  (MonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) (A := ℚ) (G := G)
    (Multiplicative.ofAdd 1)).comul_eq_tmul_self

/-- `S(g) = g⁻¹ = g`. -/
theorem antipode_gen : HopfAlgebraStruct.antipode ℚ gen = gen := by
  rw [gen, MonoidAlgebra.antipode_single, ofAdd_inv, HopfAlgebra.antipode_one]

/-- `S(½) = ½`. -/
theorem antipode_half : HopfAlgebraStruct.antipode ℚ half = half := by
  rw [half, Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]

/-- `S(e) = e`. -/
theorem antipode_e : HopfAlgebraStruct.antipode ℚ e = e := by
  rw [e, HopfAlgebra.antipode_mul_distrib, antipode_half, map_sub, HopfAlgebra.antipode_one,
    antipode_gen]

/-- The weak antipode of `instRadWeak` is Mathlib's. -/
theorem weak_antipode_eq (x : H) :
    WeakHopfAlgebra.antipode ℚ x = HopfAlgebraStruct.antipode ℚ x := rfl

/-- `x ↦ x ⊗ 1`. -/
def κ₁ : H →ₐ[ℚ] H ⊗[ℚ] H := Algebra.TensorProduct.includeLeft
/-- `x ↦ 1 ⊗ x`. -/
def κ₂ : H →ₐ[ℚ] H ⊗[ℚ] H := Algebra.TensorProduct.includeRight

/-- `κ₁ x = x ⊗ 1`. -/
theorem κ₁_apply (x : H) : κ₁ x = x ⊗ₜ 1 := rfl
/-- `κ₂ x = 1 ⊗ x`. -/
theorem κ₂_apply (x : H) : κ₂ x = 1 ⊗ₜ x := rfl

/-- `x ⊗ y = κ₁ x * κ₂ y`. -/
theorem tmul_eq₂ (x y : H) : x ⊗ₜ[ℚ] y = κ₁ x * κ₂ y := by
  simp only [κ₁_apply, κ₂_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- `Δ(g) = g ⊗ g`, as an algebra map. -/
theorem comulAlgHom_gen : Bialgebra.comulAlgHom ℚ H gen = gen ⊗ₜ gen := comul_gen

/-- `Δ(e) = e ⊗ 1 + 1 ⊗ e - 2 e ⊗ e`. -/
theorem comulAlgHom_e :
    Bialgebra.comulAlgHom ℚ H e = e ⊗ₜ 1 + 1 ⊗ₜ e - (e ⊗ₜ e + e ⊗ₜ e) := by
  have hC : algebraMap ℚ (H ⊗[ℚ] H) (1 / 2) + algebraMap ℚ (H ⊗[ℚ] H) (1 / 2) = 1 := by
    rw [← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]
  simp only [e, half, map_mul, map_sub, map_one, AlgHom.commutes, comulAlgHom_gen, tmul_eq₂]
  linear_combination
    (algebraMap ℚ (H ⊗[ℚ] H) (1 / 2) * (1 - κ₁ gen - κ₂ gen + κ₁ gen * κ₂ gen)) * hC

/-- `Δ(e) = e ⊗ 1 + 1 ⊗ e - 2 e ⊗ e`. -/
theorem comul_e : comul (R := ℚ) e = e ⊗ₜ 1 + 1 ⊗ₜ e - (e ⊗ₜ e + e ⊗ₜ e) := comulAlgHom_e

/-- The unit of `H ⊗ H`. -/
theorem one_tmul_one' : (1 : H) ⊗ₜ[ℚ] (1 : H) = 1 := rfl

/-- The unit of `H ⊗ (H ⊗ H)`. -/
theorem one_tmul_one : (1 : H) ⊗ₜ[ℚ] (1 : H ⊗[ℚ] H) = 1 := rfl

/-- `Δᵒᵖ(1) = 1`. -/
theorem comm_comul_one : TensorProduct.comm ℚ H H (comul (R := ℚ) (1 : H)) = 1 := by
  rw [Bialgebra.comul_one, ← one_tmul_one', TensorProduct.comm_tmul]

/-- `(id ⊗ Δ)(1) = 1`. -/
theorem lTensor_comul_one : (comul (R := ℚ) (A := H)).lTensor H (1 : H ⊗[ℚ] H) = 1 := by
  rw [← one_tmul_one', LinearMap.lTensor_tmul, Bialgebra.comul_one, one_tmul_one]

/-- `1₁₃ = 1`. -/
theorem mk_lTensor_one : (TensorProduct.mk ℚ H H 1).lTensor H (1 : H ⊗[ℚ] H) = 1 := by
  rw [← one_tmul_one', LinearMap.lTensor_tmul, TensorProduct.mk_apply, one_tmul_one', one_tmul_one]

/-- `assoc (1 ⊗ 1) = 1`. -/
theorem assoc_one_tmul_one :
    TensorProduct.assoc ℚ H H H ((1 : H ⊗[ℚ] H) ⊗ₜ[ℚ] (1 : H)) = 1 := by
  rw [← one_tmul_one', TensorProduct.assoc_tmul, one_tmul_one', one_tmul_one]

/-- `assoc ((Δ ⊗ id)(1)) = 1`. -/
theorem assoc_rTensor_comul_one :
    TensorProduct.assoc ℚ H H H ((comul (R := ℚ) (A := H)).rTensor H (1 : H ⊗[ℚ] H)) = 1 := by
  rw [← one_tmul_one', LinearMap.rTensor_tmul, Bialgebra.comul_one, assoc_one_tmul_one]

/-- `R = 1 ⊗ 1 - 2 e ⊗ e = ½(1⊗1 + 1⊗g + g⊗1 - g⊗g)`. -/
def Rm : H ⊗[ℚ] H := 1 - (e ⊗ₜ[ℚ] e + e ⊗ₜ[ℚ] e)

/-- `e ⊗ e` is idempotent. -/
theorem tmul_e_mul_tmul_e : (e ⊗ₜ[ℚ] e) * (e ⊗ₜ[ℚ] e) = e ⊗ₜ[ℚ] e := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, e_mul_e]

/-- `R² = 1`. -/
theorem Rm_mul_Rm : Rm * Rm = 1 := by
  rw [Rm]; linear_combination 4 * tmul_e_mul_tmul_e

/-- `R₂₁ = R` (algebra form). -/
theorem commAlg_Rm : Algebra.TensorProduct.comm ℚ H H Rm = Rm := by
  simp only [Rm, map_sub, map_add, map_one, Algebra.TensorProduct.comm_tmul]

/-- `R₂₁ = R`. -/
theorem comm_Rm : TensorProduct.comm ℚ H H Rm = Rm := commAlg_Rm

/-- `m(R) = 1 - 2e = g`. -/
theorem mul'_Rm : LinearMap.mul' ℚ H Rm = gen := by
  rw [Rm, ← one_tmul_one']
  simp only [map_sub, map_add, LinearMap.mul'_apply, mul_one, e_mul_e]
  linear_combination -two_e

/-- `R ≠ 1 ⊗ 1`. -/
theorem Rm_ne_one : Rm ≠ 1 := fun h => gen_ne_one (by
  rw [← mul'_Rm, h, ← one_tmul_one', LinearMap.mul'_apply, mul_one])

/-- Axiom `Δᵒᵖ(1) R = R`. -/
theorem comm_comul_one_mul_Rm : TensorProduct.comm ℚ H H (comul (R := ℚ) (1 : H)) * Rm = Rm := by
  rw [comm_comul_one, one_mul]

/-- Axiom `R Δ(1) = R`. -/
theorem Rm_mul_comul_one : Rm * comul (R := ℚ) (1 : H) = Rm := by
  rw [Bialgebra.comul_one, mul_one]

/-- Axiom `Δ(1) R̄ = R̄`. -/
theorem comul_one_mul_Rm : comul (R := ℚ) (1 : H) * Rm = Rm := by
  rw [Bialgebra.comul_one, one_mul]

/-- Axiom `R̄ Δᵒᵖ(1) = R̄`. -/
theorem Rm_mul_comm_comul_one : Rm * TensorProduct.comm ℚ H H (comul (R := ℚ) (1 : H)) = Rm := by
  rw [comm_comul_one, mul_one]

/-- Axiom `R R̄ = Δᵒᵖ(1)`. -/
theorem Rm_mul_Rm_eq_comm_comul_one :
    Rm * Rm = TensorProduct.comm ℚ H H (comul (R := ℚ) (1 : H)) := by
  rw [comm_comul_one, Rm_mul_Rm]

/-- Axiom `R̄ R = Δ(1)`. -/
theorem Rm_mul_Rm_eq_comul_one : Rm * Rm = comul (R := ℚ) (1 : H) := by
  rw [Bialgebra.comul_one, Rm_mul_Rm]

/-- Axiom `Δᵒᵖ(h) R = R Δ(h)` (`ℚ[ℤ/2]` is cocommutative, `H ⊗ H` commutative). -/
theorem comm_comul_mul_Rm (h : H) :
    TensorProduct.comm ℚ H H (comul (R := ℚ) h) * Rm = Rm * comul h := by
  rw [Coalgebra.comm_comul ℚ h, mul_comm]

/-- Axiom `(id ⊗ Δ)R = R₁₃ R₁₂`. -/
theorem lTensor_comul_Rm : (comul (R := ℚ) (A := H)).lTensor H Rm =
    (TensorProduct.mk ℚ H H 1).lTensor H Rm * TensorProduct.assoc ℚ H H H (Rm ⊗ₜ[ℚ] (1 : H)) := by
  have hXY : (e ⊗ₜ[ℚ] ((1 : H) ⊗ₜ[ℚ] e)) * (e ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] (1 : H))) =
      e ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] e) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, e_mul_e]
  simp only [Rm, map_sub, map_add, lTensor_comul_one, mk_lTensor_one, LinearMap.lTensor_tmul,
    comul_e, TensorProduct.mk_apply, TensorProduct.sub_tmul, TensorProduct.add_tmul,
    assoc_one_tmul_one, TensorProduct.assoc_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
  linear_combination (-4) * hXY

/-- Axiom `(Δ ⊗ id)R = R₁₃ R₂₃`. -/
theorem rTensor_comul_Rm :
    TensorProduct.assoc ℚ H H H ((comul (R := ℚ) (A := H)).rTensor H Rm) =
      (TensorProduct.mk ℚ H H 1).lTensor H Rm * ((1 : H) ⊗ₜ[ℚ] Rm) := by
  have hXW : (e ⊗ₜ[ℚ] ((1 : H) ⊗ₜ[ℚ] e)) * ((1 : H) ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] e)) =
      e ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] e) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, e_mul_e]
  simp only [Rm, map_sub, map_add, assoc_rTensor_comul_one, mk_lTensor_one,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, comul_e, TensorProduct.mk_apply,
    TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.assoc_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_sub, one_tmul_one]
  linear_combination (-4) * hXW

/-- Radford's quasitriangular structure on the group algebra `ℚ[ℤ/2]` (viewed as a weak Hopf
algebra): `R = R̄ = 1 ⊗ 1 - 2 e ⊗ e = ½(1⊗1 + 1⊗g + g⊗1 - g⊗g)`, the `R`-matrix of the
bicharacter `(a, b) ↦ (-1)^{ab}`. Non-trivial: `R ≠ 1 ⊗ 1 = Δ(1)`, Drinfeld element `u = g ≠ 1`,
`Rep` = super vector spaces.
Catalogue: qt-def-quasitriangular-weak-hopf-algebra. -/
def rRad_prepWitness : RMatrix ℚ H where
  r := Rm
  rBar := Rm
  comm_comul_one_mul := comm_comul_one_mul_Rm
  mul_comul_one := Rm_mul_comul_one
  comul_one_mul_rBar := comul_one_mul_Rm
  rBar_mul_comm_comul_one := Rm_mul_comm_comul_one
  mul_rBar := Rm_mul_Rm_eq_comm_comul_one
  rBar_mul := Rm_mul_Rm_eq_comul_one
  comm_comul_mul := comm_comul_mul_Rm
  lTensor_comul := lTensor_comul_Rm
  rTensor_comul := rTensor_comul_Rm

/-- Radford's `R` on `ℚ[ℤ/2]` is not `1 ⊗ 1`.
Catalogue: qt-def-quasitriangular-weak-hopf-algebra. -/
theorem rRad_prepWitness_r_ne_one : rRad_prepWitness.r ≠ 1 := Rm_ne_one

/-- Radford's `R` on `ℚ[ℤ/2]` is not the symmetric `R`-matrix `Δ(1)`.
Catalogue: qt-def-quasitriangular-weak-hopf-algebra. -/
theorem rRad_prepWitness_r_ne_comul_one : rRad_prepWitness.r ≠ comul (R := ℚ) (1 : H) :=
  fun h => Rm_ne_one (h.trans Bialgebra.comul_one)

/-- The Drinfeld element of Radford's `R` is `u = S(R⁽²⁾) R⁽¹⁾ = g`.
Catalogue: qt-con-drinfeld-element. -/
theorem drinfeldElement_rRad_prepWitness : rRad_prepWitness.drinfeldElement = gen := by
  rw [RMatrix.drinfeldElement, show rRad_prepWitness.r = Rm from rfl, comm_Rm, Rm,
    ← one_tmul_one']
  simp only [map_sub, map_add, TensorProduct.map_tmul, weak_antipode_eq, HopfAlgebra.antipode_one,
    antipode_e, LinearMap.id_apply, LinearMap.mul'_apply, mul_one, e_mul_e]
  linear_combination -two_e

/-- `ν = g` is a ribbon element of Radford's `(ℚ[ℤ/2], R)`: a central unit, `S(g) = g`, and
`Δ(g) = g ⊗ g = R₂₁ R (g ⊗ g)` since `R₂₁ R = R² = 1`.
Catalogue: qt-def-ribbon-element-2. -/
theorem isRibbonElement_gen_rRad_prepWitness : rRad_prepWitness.IsRibbonElement gen :=
  ⟨⟨⟨gen, gen, gen_mul_gen, gen_mul_gen⟩, rfl⟩,
    Subalgebra.mem_center_iff.2 fun b => mul_comm b gen,
    by rw [weak_antipode_eq, antipode_gen],
    by rw [show rRad_prepWitness.r = Rm from rfl, comm_Rm, Rm_mul_Rm, one_mul, comul_gen]⟩

end

end Radford

/-- `A^{⊗1} = ℚ × ℚ` has dimension 2 and `A^{⊗3}` has dimension 8 for `A = ℚ × ℚ`: the
tensor powers are neither the one-point (zero) space nor mis-indexed.
Catalogue: qt-con-the-co-hochschild-complex-c-a-b-of-a-weak-hopf-algebra-pair. -/
theorem finrank_tensorPow_prod :
    Module.finrank ℚ (tensorPow ℚ (ℚ × ℚ) 0) = 2 ∧
      Module.finrank ℚ (tensorPow ℚ (ℚ × ℚ) 2) = 8 := by
  constructor
  · show Module.finrank ℚ (ℚ × ℚ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  · show Module.finrank ℚ (((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) ⊗[ℚ] (ℚ × ℚ)) = 8
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_prod,
      Module.finrank_self]

/-- `e₁ = (1, 0)` is a 0-cocycle of `(ℚ × ℚ, ℚ × ℚ)` while the generator `g` of `ℚ[C₃]` is not a
0-cocycle of `(ℚ[C₃], ℚ[C₃])`: the cocycle submodule is neither `⊥` nor `⊤`.
Catalogue: qt-def-cohomology-h-n-a-b-of-a-weak-hopf-algebra-pair. -/
theorem coHochschildCocycles_prod_C3_zero :
    ((1 : ℚ), (0 : ℚ)) ∈ coHochschildCocycles ℚ (⊤ : Subalgebra ℚ (ℚ × ℚ)) 0 ∧
      gC3 ∉ coHochschildCocycles ℚ (⊤ : Subalgebra ℚ C3) 0 := by
  constructor
  · rw [coHochschildCocycles]
    refine Submodule.mem_inf.2 ⟨mem_coHochschildCochains_prod_zero, ?_⟩
    rw [LinearMap.mem_ker]
    change ((1 : ℚ), (0 : ℚ)) - (antipode ℚ : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) ((1 : ℚ), (0 : ℚ)) = 0
    rw [antipode_prod, sub_self]
  · rw [coHochschildCocycles]
    exact fun h => gC3_not_mem_coHochschildCochains (Submodule.mem_inf.1 h).1

/-- `1 ⊗ 1 = δ¹(1)` is a nonzero 2-coboundary of `(ℚ, ℚ)`, while `e₁ = (1, 0)` is not a
1-coboundary of `(ℚ × ℚ, ℚ × ℚ)` (there `δ⁰ = id − S = 0`): neither `⊥` nor `⊤`.
Catalogue: qt-def-cohomology-h-n-a-b-of-a-weak-hopf-algebra-pair. -/
theorem coHochschildCoboundaries_rat_prod :
    ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) : ℚ ⊗[ℚ] ℚ) ∈ coHochschildCoboundaries ℚ (⊤ : Subalgebra ℚ ℚ) 2 ∧
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) : ℚ ⊗[ℚ] ℚ) ≠ 0 ∧
      ((1 : ℚ), (0 : ℚ)) ∉ coHochschildCoboundaries ℚ (⊤ : Subalgebra ℚ (ℚ × ℚ)) 1 := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [coHochschildCoboundaries]
    exact LinearMap.mem_range.2 ⟨⟨1, mem_coHochschildCochains_rat_one 1⟩,
      coHochschildDifferential_rat_one 1⟩
  · have h' := congrArg (TensorProduct.lid ℚ ℚ) h
    rw [TensorProduct.lid_tmul, map_zero, smul_eq_mul, mul_one] at h'
    exact one_ne_zero h'
  · rw [coHochschildCoboundaries] at h
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 h
    change (x : ℚ × ℚ) - (antipode ℚ : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) x = ((1 : ℚ), (0 : ℚ)) at hx
    rw [antipode_prod, sub_self] at hx
    exact absurd (congrArg Prod.fst hx) (by simp)

/-! ### The diagonal matrices inside all matrices

The groupoid algebra of the pair groupoid on two points is the algebra `A` of the `2 × 2` matrices,
whose matrix units are group-like; its diagonal matrices form a weak Hopf subalgebra `B`, the groupoid
algebra of the identities. The unit object of `Rep(B)` has two simple summands, that of `Rep(A)` is
simple. -/

section Diagonal

open QT.Witnesses.RingTheory.HopfAlgebra.Weak.Basic

attribute [local instance] pairWeakHopfAlgebra

/-- In the groupoid algebra of the pair groupoid, `ε_t` is the identity on diagonal matrices. -/
theorem targetCounitalMap_diagonal (d : Fin 2 → ℚ) :
    targetCounitalMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix.diagonal d) = Matrix.diagonal d := by
  have h : Matrix.diagonal d = ∑ i, Matrix.single i i (d i) := by
    simp [← Matrix.ext_iff, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.single]
  rw [h, map_sum]
  simp only [pair_targetCounitalMap_single]

/-- The image of `ε_t` in the groupoid algebra of the pair groupoid is the subalgebra of the
diagonal matrices. -/
theorem range_targetCounitalMap_pair : LinearMap.range (targetCounitalMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)) =
    Subalgebra.toSubmodule (Matrix.diagonalAlgHom ℚ).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    induction x using Matrix.induction_on' with
    | h_zero => rw [map_zero]; exact zero_mem _
    | h_add p q hp hq => rw [map_add]; exact add_mem hp hq
    | h_std_basis i j x =>
      rw [pair_targetCounitalMap_single]
      exact ⟨Pi.single i x, Matrix.diagonal_single i x⟩
  · rintro _ ⟨d, rfl⟩
    exact ⟨Matrix.diagonal d, targetCounitalMap_diagonal d⟩

/-- The `0`-cochains of the diagonal matrices `B` inside all matrices `A` are the diagonal matrices:
they commute with `B`, though not with `A`. -/
theorem coHochschildCochains_diagonalMatrices_zero :
    coHochschildCochains ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix.diagonalAlgHom ℚ).range 0 =
      Subalgebra.toSubmodule (Matrix.diagonalAlgHom ℚ).range := by
  rw [coHochschildCochains, range_targetCounitalMap_pair, inf_eq_left]
  rintro _ ⟨d, rfl⟩
  refine (Subalgebra.mem_centralizer_iff ℚ).2 ?_
  rintro _ ⟨e, rfl⟩
  exact (map_mul (Matrix.diagonalAlgHom ℚ) e d).symm.trans
    ((congrArg _ (mul_comm e d)).trans (map_mul (Matrix.diagonalAlgHom ℚ) d e))

/-- `H⁰(A,B)` is the endomorphism ring of the unit object of `Rep(B)`, which is two-dimensional for the
diagonal matrices `B` inside all matrices `A`. -/
theorem finrank_coHochschildCohomology_diagonalMatrices_zero :
    Module.finrank ℚ (CoHochschildCohomology ℚ
      (Matrix.diagonalAlgHom ℚ : (Fin 2 → ℚ) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ).range 0) = 2 := by
  have hZ : coHochschildCocycles ℚ (Matrix.diagonalAlgHom ℚ : (Fin 2 → ℚ) →ₐ[ℚ] _).range 0 =
      Subalgebra.toSubmodule (Matrix.diagonalAlgHom ℚ).range := by
    rw [coHochschildCocycles, coHochschildCochains_diagonalMatrices_zero, inf_eq_left]
    rintro _ ⟨d, rfl⟩
    exact sub_eq_zero.2 (Matrix.diagonal_transpose d).symm
  refine (Submodule.quotEquivOfEqBot _ ?_).finrank_eq.trans ?_
  · rw [coHochschildCoboundaries, Submodule.comap_bot, Submodule.ker_subtype]
  · rw [hZ]
    refine (LinearEquiv.ofInjective (Matrix.diagonalAlgHom ℚ : (Fin 2 → ℚ) →ₐ[ℚ] _).toLinearMap
      Matrix.diagonal_injective).finrank_eq.symm.trans ?_
    simp

/-- The `0`-cochains of the pair `A ⊆ A` are smaller: the diagonal matrix unit `e₁₁` is not central. -/
theorem single_notMem_coHochschildCochains_top :
    Matrix.single 0 0 1 ∉ coHochschildCochains ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⊤ 0 := fun h => by
  have h₁ := (Subalgebra.mem_centralizer_iff ℚ).1 (Submodule.mem_inf.1 h).2 (Matrix.single 0 1 1)
    Algebra.mem_top
  have h₂ := congrFun (congrFun h₁ 0) 1
  simp [Matrix.mul_apply, Matrix.single] at h₂

end Diagonal

/-! ### Functions with diagonal values

A finite group `G` acts on a finite set `X`. The functions on `G` with values in the matrices over `X`
form a weak Hopf algebra `A`, in which those with diagonal values form the subalgebra `B`. -/

section Action

open ComplementaryLemmas.WeakHopf

attribute [local instance] actionWeakHopfAlgebra

variable {G X R : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
  [MulAction G X] [CommRing R]

/-- The constant function whose value is a diagonal matrix unit is a `0`-cochain of the pair `B ⊆ A`. -/
theorem targetIdempotent_mem_coHochschildCochains (x : X) :
    targetIdempotent G R x ∈ coHochschildCochains R (G → Matrix X X R)
      (Subalgebra.pi Set.univ fun _ => (Matrix.diagonalAlgHom R).range) 0 := by
  refine Submodule.mem_inf.2 ⟨⟨matrixUnit R 1 x x, by rw [targetCounitalMap_matrixUnit, if_pos rfl]⟩,
    (Subalgebra.mem_centralizer_iff R).2 fun b hb => funext fun g => ?_⟩
  obtain ⟨d, hd⟩ := hb g (Set.mem_univ g)
  have h : targetIdempotent G R x g = Matrix.diagonalAlgHom R (Pi.single x 1) := by
    simp only [targetIdempotent, Finset.sum_apply, matrixUnit_apply, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    exact (Matrix.diagonal_single x 1).symm
  rw [Pi.mul_apply, Pi.mul_apply, h, ← hd]
  exact ((map_mul _ d _).symm.trans (congrArg _ (mul_comm d _))).trans (map_mul _ _ d)

end Action

end WeakHopfAlgebra.QuasitriangularSanity
