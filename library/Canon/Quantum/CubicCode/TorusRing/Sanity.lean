import Canon.Quantum.CubicCode.TorusRing
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Fintype.Pi

/-!
# Tests for the polynomial ring of the cubic code

The tests check the relations of `R_L`, identify it with the group algebra of the group of sites
of the torus, of dimension `L ^ 3`, and show that `I_L` contains its two polynomials, is a proper
ideal, and is not the ideal of the base point on a torus of even side, and that `R_2 / I_2` has
dimension `3`, half the number of logical qubits on the torus of side `2`.
-/

namespace Quantum

namespace CubicCode

namespace TorusRingTest

open MvPolynomial

variable (L : ℕ)

/-- The variables have `L`-th power `1`. -/
theorem pow_eq_one (i : Fin 3) :
    (Ideal.Quotient.mk _ (X i) : torusRing L) ^ L = 1 := by
  rw [← map_pow, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- An `𝔽₂`-algebra map out of `R_L` is given by three elements with `L`-th power `1`. -/
theorem exists_algHom {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (a : Fin 3 → A)
    (ha : ∀ i, a i ^ L = 1) :
    ∃ f : torusRing L →ₐ[ZMod 2] A, ∀ i, f (Ideal.Quotient.mk _ (X i)) = a i := by
  refine ⟨Ideal.Quotient.liftₐ _ (aeval a) ?_, fun i => ?_⟩
  · intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      simp [ha i]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X a i)

/-- `R_L` maps to the patterns on the sites of the torus, the variables to the unit vectors. -/
theorem exists_algHom_groupAlgebra [NeZero L] :
    ∃ f : torusRing L →ₐ[ZMod 2] AddMonoidAlgebra (ZMod 2) (Fin 3 → ZMod L),
      ∀ i, f (Ideal.Quotient.mk _ (X i)) = AddMonoidAlgebra.single (Pi.single i 1) 1 := by
  refine exists_algHom L _ fun i => ?_
  rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.one_def]
  congr 1
  ext j
  simp

/-- `R_L` is the algebra of patterns on the sites of the torus, the variables being the unit
vectors. -/
theorem exists_algEquiv_groupAlgebra [NeZero L] :
    ∃ e : torusRing L ≃ₐ[ZMod 2] AddMonoidAlgebra (ZMod 2) (Fin 3 → ZMod L),
      ∀ i, e (Ideal.Quotient.mk _ (X i)) = AddMonoidAlgebra.single (Pi.single i 1) 1 := by
  obtain ⟨f, hf⟩ := exists_algHom_groupAlgebra L
  let x : Fin 3 → torusRing L := fun i => Ideal.Quotient.mk _ (X i)
  have hx : ∀ i (a b : ZMod L), x i ^ (a + b).val = x i ^ a.val * x i ^ b.val := fun i a b => by
    rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ (pow_eq_one L i)]
  let m : Multiplicative (Fin 3 → ZMod L) →* torusRing L :=
    { toFun := fun g => ∏ i, x i ^ (g.toAdd i).val
      map_one' := by simp
      map_mul' := fun g g' => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => hx i _ _ }
  let g := AddMonoidAlgebra.lift (ZMod 2) (torusRing L) (Fin 3 → ZMod L) m
  have hgf : ∀ i, g (AddMonoidAlgebra.single (Pi.single i 1) 1) = x i := fun i => by
    rw [AddMonoidAlgebra.lift_single, one_smul]
    show ∏ j, x j ^ (Pi.single (M := fun _ => ZMod L) i 1 j).val = x i
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same]
      rcases Nat.eq_zero_or_pos (1 % L) with h | h
      · rw [ZMod.val_one_eq_one_mod, h, pow_zero]
        conv_rhs => rw [← pow_one (x i), pow_eq_pow_mod _ (pow_eq_one L i), h, pow_zero]
      · have h1 : 1 % L = 1 := by have := Nat.mod_le 1 L; omega
        rw [ZMod.val_one_eq_one_mod, h1, pow_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, ZMod.val_zero, pow_zero]
    · simp
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine AddMonoidAlgebra.algHom_ext (fun v => ?_) (Subsingleton.elim _ _)
    rw [AlgHom.comp_apply, AddMonoidAlgebra.lift_single, one_smul, AlgHom.id_apply]
    show f (∏ i, x i ^ (v i).val) = _
    simp only [map_prod, map_pow, x, hf, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.prod_single, Finset.prod_const_one]
    congr 1
    refine funext fun j => ?_
    rw [Finset.sum_apply, Finset.sum_eq_single j] <;>
      simp +contextual
  · refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
    show g (f (x i)) = x i
    rw [hf, hgf]

/-- `R_L` has dimension `L ^ 3` over `𝔽₂`. -/
theorem finrank_torusRing [NeZero L] : Module.finrank (ZMod 2) (torusRing L) = L ^ 3 := by
  obtain ⟨e, -⟩ := exists_algEquiv_groupAlgebra L
  rw [e.toLinearEquiv.finrank_eq]
  simp [Module.finrank_eq_card_basis
    (AddMonoidAlgebra.basis (Fin 3 → ZMod L) (ZMod 2)), ZMod.card]

/-- The two polynomials lie in `I_L`, and so does their sum. -/
theorem mem_cubicIdeal :
    (Ideal.Quotient.mk _ (1 + X 0 + X 1 + X 2) : torusRing L) ∈ cubicIdeal L ∧
      (Ideal.Quotient.mk _ (1 + X 0 * X 1 + X 1 * X 2 + X 2 * X 0) : torusRing L) ∈
        cubicIdeal L ∧
      (Ideal.Quotient.mk _ (X 0 + X 1 + X 2 + X 0 * X 1 + X 1 * X 2 + X 2 * X 0) : torusRing L) ∈
        cubicIdeal L := by
  have h1 : (Ideal.Quotient.mk _ (1 + X 0 + X 1 + X 2) : torusRing L) ∈ cubicIdeal L :=
    Ideal.subset_span (Or.inl rfl)
  have h2 : (Ideal.Quotient.mk _ (1 + X 0 * X 1 + X 1 * X 2 + X 2 * X 0) : torusRing L) ∈
      cubicIdeal L := Ideal.subset_span (Or.inr rfl)
  refine ⟨h1, h2, ?_⟩
  have h3 := Ideal.add_mem _ h1 h2
  rw [← map_add] at h3
  convert h3 using 2
  linear_combination -(CharTwo.two_eq_zero : (2 : MvPolynomial (Fin 3) (ZMod 2)) = 0)

/-- A map out of `R_L` that kills the two polynomials kills `I_L`. -/
theorem le_ker {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (f : torusRing L →ₐ[ZMod 2] A)
    (a : Fin 3 → A) (ha : ∀ i, f (Ideal.Quotient.mk _ (X i)) = a i)
    (h1 : 1 + a 0 + a 1 + a 2 = 0) (h2 : 1 + a 0 * a 1 + a 1 * a 2 + a 2 * a 0 = 0) :
    cubicIdeal L ≤ RingHom.ker f := by
  refine Ideal.span_le.2 ?_
  rintro x (rfl | rfl)
  · simpa [RingHom.mem_ker, ha] using h1
  · simpa [RingHom.mem_ker, ha] using h2

/-- `I_L` is a proper ideal: both polynomials vanish at `x = y = z = 1`. -/
theorem cubicIdeal_ne_top : cubicIdeal L ≠ ⊤ := by
  obtain ⟨f, hf⟩ := exists_algHom L (fun _ => (1 : ZMod 2)) (by simp)
  intro h
  have h1 := le_ker L f _ hf (by decide) (by decide) (h ▸ Submodule.mem_top (x := (1 : torusRing L)))
  simp [RingHom.mem_ker] at h1

/-- On a torus of even side no variable is `1` modulo `I_L`: the point with two coordinates
`1 + ε` and one coordinate `1` over the dual numbers satisfies the relations. -/
theorem variable_sub_one_notMem (hL : Even L) (i : Fin 3) :
    (Ideal.Quotient.mk _ (X i) : torusRing L) - 1 ∉ cubicIdeal L := by
  have h2 : ((1 : ZMod 2) + 1) = 0 := by decide
  have he : ((1 : DualNumber (ZMod 2)) + DualNumber.eps) ^ 2 = 1 := by
    ext <;> simp [pow_two, h2]
  let a : Fin 3 → DualNumber (ZMod 2) :=
    fun j => if j = i + 2 then 1 else 1 + DualNumber.eps
  obtain ⟨f, hf⟩ := exists_algHom L a (by
    intro j
    obtain ⟨m, hm⟩ := hL
    rw [hm]
    simp only [a]
    split <;> simp [← two_mul, pow_mul, he])
  intro h
  have h1 := le_ker L f _ hf
    (by fin_cases i <;> (simp [a]; ext <;> simp [h2]))
    (by fin_cases i <;> (simp [a]; ext <;> simp [h2])) h
  rw [RingHom.mem_ker, map_sub, map_one, hf] at h1
  have h3 := congrArg TrivSqZeroExt.snd h1
  simp [a] at h3

/-- On a torus of even side `x - 1` is not in `I_L`. -/
theorem sub_one_notMem (hL : Even L) :
    (Ideal.Quotient.mk _ (X 0) : torusRing L) - 1 ∉ cubicIdeal L :=
  variable_sub_one_notMem L hL 0

/-- For the torus of side `1` the ring `R_1` is `𝔽₂`. -/
theorem bijective_algebraMap_one :
    Function.Bijective (algebraMap (ZMod 2) (torusRing 1)) := by
  obtain ⟨f, -⟩ := exists_algHom 1 (fun _ => (1 : ZMod 2)) (by simp)
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · have h := congrArg f hxy
    rwa [f.commutes, f.commutes] at h
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨a, rfl⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp
      have hX : (Ideal.Quotient.mk _ (X i) : torusRing 1) = 1 := by simpa using pow_eq_one 1 i
      exact ⟨a, by rw [map_mul, hX, mul_one, ha]⟩

/-- `R_1` has two elements and dimension `1` over `𝔽₂`. -/
theorem card_torusRing_one : Nat.card (torusRing 1) = 2 := by
  rw [← Nat.card_eq_of_bijective _ bijective_algebraMap_one, Nat.card_zmod]

/-- On the torus of side `2` the quotient `R_2 / I_2` is `𝔽₂[a, b] / (a, b) ^ 2`, where
`a = x + 1`, `b = y + 1` and `z + 1 = a + b`, of dimension `3`. -/
theorem finrank_quotient_cubicIdeal_two :
    Module.finrank (ZMod 2) (torusRing 2 ⧸ cubicIdeal 2) = 3 := by
  have h2 : ((1 : ZMod 2) + 1) = 0 := by decide
  let v : Fin 3 → TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) :=
    fun i => 1 + TrivSqZeroExt.inr (![((1 : ZMod 2), (0 : ZMod 2)), (0, 1), (1, 1)] i)
  have hv : ∀ i, v i ^ 2 = 1 := fun i => by ext <;> fin_cases i <;> simp [v, pow_two, h2]
  obtain ⟨f, hf⟩ := exists_algHom 2 v hv
  have hle : cubicIdeal 2 ≤ RingHom.ker f :=
    le_ker 2 f v hf (by ext <;> simp [v, h2]) (by ext <;> simp [v, h2])
  let F : torusRing 2 ⧸ cubicIdeal 2 →ₐ[ZMod 2] TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) :=
    Ideal.Quotient.liftₐ _ f fun x hx => hle hx
  let y : Fin 3 → torusRing 2 ⧸ cubicIdeal 2 :=
    fun i => Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (X i))
  have hy : ∀ i, y i ^ 2 = 1 := fun i => by
    rw [← map_pow, pow_eq_one, map_one]
  have e1 : 1 + y 0 + y 1 + y 2 = 0 := by
    simpa [y] using Ideal.Quotient.eq_zero_iff_mem.2 (mem_cubicIdeal 2).1
  have e2 : 1 + y 0 * y 1 + y 1 * y 2 + y 2 * y 0 = 0 := by
    simpa [y] using Ideal.Quotient.eq_zero_iff_mem.2 (mem_cubicIdeal 2).2.1
  have t2 : (2 : torusRing 2 ⧸ cubicIdeal 2) = 0 := by
    have h := congrArg
      ((Ideal.Quotient.mk (cubicIdeal 2)).comp (algebraMap (ZMod 2) (torusRing 2))) h2
    rw [map_add, map_one, map_zero] at h; linear_combination h
  have ha := hy 0; have hb := hy 1
  have hab : (y 0 + 1) * (y 1 + 1) = 0 := by
    linear_combination e2 - (y 0 + y 1) * e1 + ha + hb + (1 + y 0 + y 1 + y 0 * y 1) * t2
  let l : ZMod 2 × ZMod 2 →ₗ[ZMod 2] torusRing 2 ⧸ cubicIdeal 2 :=
    (LinearMap.toSpanSingleton (ZMod 2) _ (y 0 + 1)).coprod
      (LinearMap.toSpanSingleton (ZMod 2) _ (y 1 + 1))
  have hl : ∀ p q, l p * l q = 0 := fun p q => by
    have a2 : (y 0 + 1) * (y 0 + 1) = 0 := by linear_combination ha + (y 0 + 1) * t2
    have b2 : (y 1 + 1) * (y 1 + 1) = 0 := by linear_combination hb + (y 1 + 1) * t2
    simp only [l, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, add_mul, mul_add,
      smul_mul_smul_comm]
    simp [← mul_add, ← add_mul, a2, b2, hab, mul_comm (y 1 + 1) (y 0 + 1)]
  let G : TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) →ₐ[ZMod 2] torusRing 2 ⧸ cubicIdeal 2 :=
    TrivSqZeroExt.liftEquivOfComm ⟨l, hl⟩
  have hFy : ∀ i, F (y i) = v i := fun i => hf i
  have e : (torusRing 2 ⧸ cubicIdeal 2) ≃ₐ[ZMod 2] TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) :=
    AlgEquiv.ofAlgHom F G
    (TrivSqZeroExt.algHom_ext fun p => by
      obtain ⟨p, q⟩ := p
      have : G (TrivSqZeroExt.inr (p, q)) = l (p, q) := by simp [G]
      simp [this, l, hFy, v]
      ext <;> simp
      linear_combination (p + q) * h2)
    (Ideal.Quotient.algHom_ext _ (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => by
      show G (F (y i)) = y i
      rw [hFy]
      simp only [v, map_add, map_one]
      fin_cases i <;> simp [G, l]
      · linear_combination t2
      · linear_combination t2
      · linear_combination -e1 + (y 0 + y 1 + 2) * t2)))
  rw [e.toLinearEquiv.finrank_eq]
  exact (Module.finrank_prod (R := ZMod 2) (M := ZMod 2) (M' := ZMod 2 × ZMod 2)).trans (by simp)

end TorusRingTest

end CubicCode

end Quantum
