import Canon.Other.Proofs.Lemmas.QuantumGroup.LatticeAtOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CoefficientsAtOne
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PartialTrace
import Canon.Other.Proofs.QuantumInvariant.ModuleInvariant

/-!
# The module operator at one

Over `ℚ(s)` with `ζ = s ^ L` the R-matrix of a simple module of type one is, in a lattice basis,
the identity at `s = 1`, and the pivotal element is too. So the operator of the module is the flip
at one, as is its inverse, and its twist is one there.
-/

noncomputable section

open TensorProduct Finsupp

namespace Canon.LusztigSpecialisation

open regularAtOne

variable {I : Type*} [Fintype I] {D : CartanDatum I} {L : ℕ} {V : Type*} [AddCommGroup V]
  [Module (RatFunc ℚ) V] [Module (LusztigSpecialisation D (qVar ^ L)) V]
  [IsScalarTower (RatFunc ℚ) (LusztigSpecialisation D (qVar ^ L)) V] {κ : Type*}

lemma qFactorial_mem_regularAtOne (d m : ℕ) :
    qFactorial ((qVar ^ L : (RatFunc ℚ)ˣ) ^ d) m ∈ regularAtOne := by
  rw [← lusztigForm.evalLaurent_map_laurentQ (qVar ^ L), ← map_pow, ← map_qFactorial]
  exact evalLaurent_mem_regularAtOne _

omit [Fintype I] in
lemma zpow_pow_mem (d : ℕ) (a : ℤ) :
    ((((qVar ^ L : (RatFunc ℚ)ˣ) ^ d) ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ regularAtOne := by
  rw [← pow_mul, ← zpow_natCast, ← zpow_mul]
  exact zpow_qVar_mem _

omit [Fintype I] in
/-- A coefficient of the R-matrix other than the first vanishes at one. -/
lemma rMatrixCoefficient_mem (word : List I) {m : Fin word.length → ℕ} (hm : m ≠ 0) :
    rMatrixCoefficient D (qVar ^ L) word m ∈ multiples 1 := by
  classical
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
  set u : Fin word.length → RatFunc ℚ := fun r => 1 -
    (((((qVar ^ L : (RatFunc ℚ)ˣ) ^ D.d (word.get r)) ^ 2)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) with hu
  have h1 : ∀ r, u r ∈ multiples 1 := fun r => by
    have e : ((((qVar ^ L : (RatFunc ℚ)ˣ) ^ D.d (word.get r)) ^ 2)⁻¹) =
        qVar ^ (-((L * D.d (word.get r) * 2 : ℕ) : ℤ)) := by
      rw [← pow_mul, ← pow_mul, zpow_neg, zpow_natCast, mul_assoc]
    rw [hu]
    simp only [e]
    rw [← neg_sub]
    exact neg_mem (zpow_qVar_sub_one_mem _)
  have h0 : ∀ r, u r ∈ regularAtOne := fun r => by
    obtain ⟨y, hy, e⟩ := mem_multiples.1 (h1 r)
    exact e ▸ mul_mem (pow_mem uniformizer_mem 1) hy
  have hpow : ∀ (d n : ℕ), (((qVar ^ L : (RatFunc ℚ)ˣ) ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ n ∈
      regularAtOne := fun d n => pow_mem (by simpa using zpow_pow_mem (L := L) d 1) n
  rw [rMatrixCoefficient, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
  refine mul_mem_multiples (i := 1) (j := 0) ?_ (mem_multiples_zero.2 (prod_mem fun r' _ =>
    mul_mem (mul_mem (hpow _ _) (pow_mem (h0 r') _)) (qFactorial_mem_regularAtOne _ _)))
  refine mul_mem_multiples (i := 1) (j := 0) (mul_mem_multiples (i := 0) (j := 1)
    (mem_multiples_zero.2 (hpow _ _)) ?_) (mem_multiples_zero.2 (qFactorial_mem_regularAtOne _ _))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [hn, pow_succ]
  exact mul_mem_multiples (i := 0) (j := 1) (mem_multiples_zero.2 (pow_mem (h0 r) n)) (h1 r)

variable (b : Module.Basis κ (RatFunc ℚ) V)
  (hstable : ∀ (u : lusztigForm D) (j : κ),
    ofForm D (qVar ^ L) u • b j ∈ Submodule.span regularAtOne (Set.range b))

include hstable in
omit [Fintype I] in
lemma ofForm_smul_mem_latticeMultiples [Fintype κ] (u : lusztigForm D) {i : ℕ} {x : V}
    (hx : x ∈ latticeMultiples b i) :
    ofForm D (qVar ^ L) u • x ∈ latticeMultiples b i :=
  apply_mem_latticeMultiples b b (i := 0)
    (f := Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) V (ofForm D (qVar ^ L) u))
    ((mem_operatorMultiples b b).2 fun j => mem_latticeMultiples_of_mem_span b (hstable u j)) hx

variable [Fintype κ] (hwt : ∀ j, b j ∈ Submodule.span regularAtOne
    {v | v ∈ Submodule.span regularAtOne (Set.range b) ∧ ∃ μ, v ∈ weightSpace D (qVar ^ L) V μ})

include hwt in
omit [Fintype I] [Fintype κ] in
/-- The pivotal element is the identity at one. -/
lemma pivotal_sub_one_mem {f : Module.End (RatFunc ℚ) V}
    (hf : ∀ v, f v = pivotalElement D (qVar ^ L) • v) :
    f - 1 ∈ operatorMultiples b b 1 := by
  refine (mem_operatorMultiples b b).2 fun j => ?_
  have h := hwt j
  generalize b j = z at h ⊢
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨hv, μ, hμ⟩ := hv
    obtain ⟨e, he⟩ := exists_K_smul (mem_weightSpace.1 hμ).1 D.twoRho
    rw [LinearMap.sub_apply, Module.End.one_apply, hf, pivotalElement, he,
        show ∀ (c : RatFunc ℚ) (x : V), c • x - x = (c - 1) • x from
      fun c x => by rw [sub_smul, one_smul]]
    exact smul_mem_latticeMultiples b (i := 1) (j := 0) (zpow_qVar_sub_one_mem e)
      (mem_latticeMultiples_of_mem_span b hv)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    change (f - 1) ((c : RatFunc ℚ) • x) ∈ _
    rw [map_smul]
    exact smul_mem_latticeMultiples b (i := 0) (j := 1) (mem_multiples_zero.2 c.2) hx

include hstable hwt in
/-- The R-matrix is the identity at one. -/
lemma rMatrix_sub_one_mem {word : List I} {R : V ⊗[RatFunc ℚ] V →ₗ[RatFunc ℚ] V ⊗[RatFunc ℚ] V}
    (hR : IsRMatrixAction D (qVar ^ L) qVar word V V R) :
    R - 1 ∈ operatorMultiples (b.tensorProduct b) (b.tensorProduct b) 1 := by
  classical
  obtain ⟨-, -, -, -, hR⟩ := hR
  refine (mem_operatorMultiples _ _).2 fun ⟨i, j⟩ => ?_
  rw [Module.Basis.tensorProduct_apply]
  have key : ∀ μ ν, ∀ v ∈ weightSpace D (qVar ^ L) V μ, v ∈ latticeMultiples b 0 →
      ∀ w ∈ weightSpace D (qVar ^ L) V ν, w ∈ latticeMultiples b 0 →
        (R - 1) (v ⊗ₜ w) ∈ latticeMultiples (b.tensorProduct b) 1 := by
    intro μ ν v hv hv0 w hw hw0
    obtain ⟨hfin, e⟩ := hR μ ν v hv w hw
    have hterm : ∀ m, m ≠ 0 → rMatrixTerm D (qVar ^ L) qVar word V V m μ ν v w ∈
        latticeMultiples (b.tensorProduct b) 1 := fun m hm => by
      refine smul_mem_latticeMultiples _ (i := 1) (j := 0) (mul_mem_multiples (i := 1) (j := 0)
        (rMatrixCoefficient_mem word hm) (mem_multiples_zero.2 (zpow_qVar_mem _))) ?_
      exact tmul_mem_latticeMultiples b b (i := 0) (j := 0)
        (ofForm_smul_mem_latticeMultiples b hstable _ hv0)
        (ofForm_smul_mem_latticeMultiples b hstable _ hw0)
    have h0 : rMatrixTerm D (qVar ^ L) qVar word V V 0 μ ν v w =
        ((qVar ^ (D.symmetriserGcd * D.weightExponent μ ν) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (v ⊗ₜ w) := by
      rw [rMatrixTerm, formMonomialE_zero, formMonomialF_zero, map_one, one_smul, one_smul]
      simp [rMatrixCoefficient, monomialWeight, qFactorial_zero]
    rw [LinearMap.sub_apply, Module.End.one_apply, e,
      finsum_eq_finsetSum_of_support_subset _ (s := insert 0 hfin.toFinset) (by simp),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 _), h0, add_sub_right_comm,
      show ∀ (c : RatFunc ℚ) (x : V ⊗[RatFunc ℚ] V), c • x - x = (c - 1) • x from
        fun c x => by rw [sub_smul, one_smul]]
    refine add_mem (smul_mem_latticeMultiples _ (i := 1) (j := 0) (zpow_qVar_sub_one_mem _)
      (tmul_mem_latticeMultiples b b (i := 0) (j := 0) hv0 hw0)) ?_
    exact sum_mem fun m hm => hterm m (Finset.ne_of_mem_erase hm)
  have h1 := hwt i
  have h2 := hwt j
  generalize b i = z at h1 ⊢
  generalize b j = z' at h2 ⊢
  induction h1 using Submodule.span_induction with
  | mem v hv =>
    induction h2 using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨hv, μ, hμ⟩ := hv
      obtain ⟨hw, ν, hν⟩ := hw
      exact key μ ν v hμ (mem_latticeMultiples_of_mem_span b hv) w hν
        (mem_latticeMultiples_of_mem_span b hw)
    | zero => rw [tmul_zero, map_zero]; exact zero_mem _
    | add p q _ _ hp hq => rw [tmul_add, map_add]; exact add_mem hp hq
    | smul c p _ hp =>
      change (R - 1) (v ⊗ₜ ((c : RatFunc ℚ) • p)) ∈ _
      rw [tmul_smul, map_smul]
      exact smul_mem_latticeMultiples _ (i := 0) (j := 1) (mem_multiples_zero.2 c.2) hp
  | zero => rw [zero_tmul, map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [add_tmul, map_add]; exact add_mem hp hq
  | smul c p _ hp =>
    change (R - 1) (((c : RatFunc ℚ) • p) ⊗ₜ _) ∈ _
    rw [← smul_tmul', map_smul]
    exact smul_mem_latticeMultiples _ (i := 0) (j := 1) (mem_multiples_zero.2 c.2) hp

omit [Fintype I] [Module (LusztigSpecialisation D (qVar ^ L)) V]
  [IsScalarTower (RatFunc ℚ) (LusztigSpecialisation D (qVar ^ L)) V] [Fintype κ] in
lemma flip_mem :
    (TensorProduct.comm (RatFunc ℚ) V V).toLinearMap ∈
      operatorMultiples (b.tensorProduct b) (b.tensorProduct b) 0 :=
  (mem_operatorMultiples _ _).2 fun ⟨i, j⟩ => by
    rw [Module.Basis.tensorProduct_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      ← Module.Basis.tensorProduct_apply]
    exact basis_mem_latticeMultiples _ _

variable [FiniteDimensional (RatFunc ℚ) V]

include hstable hwt in
/-- The operator of the module, its inverse and its twist are the flip and one at `s = 1`, and
`μ` is the identity there. -/
theorem moduleOperator_atOne [Nonempty κ] {word : List I}
    {e : EnhancedYangBaxterOperator (RatFunc ℚ) V}
    (he : IsModuleOperator D (qVar ^ L) qVar V word e) :
    (∀ positive : Bool, ((e.a ^ (if positive then (-1 : ℤ) else 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (if positive then e.R.toLinearMap else e.R.symm.toLinearMap) ∈
        operatorMultiples (b.tensorProduct b) (b.tensorProduct b) 0 ∧
      ((e.a ^ (if positive then (-1 : ℤ) else 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (if positive then e.R.toLinearMap else e.R.symm.toLinearMap) -
          (TensorProduct.comm (RatFunc ℚ) V V).toLinearMap ∈
        operatorMultiples (b.tensorProduct b) (b.tensorProduct b) 1) ∧
      e.μ.toLinearMap ∈ operatorMultiples b b 0 := by
  classical
  obtain ⟨⟨R, hR, heR⟩, hμ, hb⟩ := he
  set B := b.tensorProduct b
  set P : Module.End (RatFunc ℚ) (V ⊗[RatFunc ℚ] V) :=
    (TensorProduct.comm (RatFunc ℚ) V V).toLinearMap
  have hP : P ∈ operatorMultiples B B 0 := flip_mem b
  have hPP : P * P = 1 := TensorProduct.ext' fun x y => by simp [P]
  have hN : e.R.toLinearMap - P ∈ operatorMultiples B B 1 := by
    rw [heR, show P ∘ₗ R - P = P * (R - 1) by rw [mul_sub, mul_one]; rfl]
    exact mul_mem_operatorMultiples B (i := 0) (j := 1) hP (rMatrix_sub_one_mem b hstable hwt hR)
  have of_sub : ∀ {T : Module.End (RatFunc ℚ) (V ⊗[RatFunc ℚ] V)},
      T - P ∈ operatorMultiples B B 1 → T ∈ operatorMultiples B B 0 := fun {T} h => by
    have h' : T - P ∈ operatorMultiples B B 0 := operatorMultiples_antitone B B zero_le_one h
    simpa using add_mem h' hP
  have hS := sub_mem_operatorMultiples_of_mul_eq_one B (X' := e.R.symm.toLinearMap) hP hPP hN
    (TensorProduct.ext' fun x y => by simp)
  have hμ1 := pivotal_sub_one_mem b hwt (f := e.μ.toLinearMap) hμ
  have hμ0 : e.μ.toLinearMap ∈ operatorMultiples b b 0 := by
    simpa using add_mem (operatorMultiples_antitone b b zero_le_one hμ1)
      (one_mem_operatorMultiples b)
  have hlt : ∀ {i : ℕ} {f : Module.End (RatFunc ℚ) V}, f ∈ operatorMultiples b b i →
      f.lTensor V ∈ operatorMultiples B B i := fun {i f} hf =>
    (mem_operatorMultiples _ _).2 fun ⟨p, q⟩ => by
      rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, ← zero_add i]
      exact tmul_mem_latticeMultiples b b (basis_mem_latticeMultiples b p)
        ((mem_operatorMultiples b b).1 hf q)
  have hd : (Fintype.card κ : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have ha : ∀ {T : Module.End (RatFunc ℚ) (V ⊗[RatFunc ℚ] V)} {a : RatFunc ℚ},
      T - P ∈ operatorMultiples B B 1 →
      partialTraceRight (T ∘ₗ e.μ.toLinearMap.lTensor V) = a • 1 → a - 1 ∈ multiples 1 := by
    intro T a hT h
    have hdiff : T * e.μ.toLinearMap.lTensor V - P ∈ operatorMultiples B B 1 := by
      rw [show T * e.μ.toLinearMap.lTensor V - P =
        (T - P) * e.μ.toLinearMap.lTensor V + P * (e.μ.toLinearMap - 1).lTensor V by
          rw [LinearMap.lTensor_sub, Module.End.one_eq_id, LinearMap.lTensor_id,
            ← Module.End.one_eq_id, sub_mul, mul_sub, mul_one]
          abel]
      exact add_mem (mul_mem_operatorMultiples B (i := 1) (j := 0) hT (hlt hμ0))
        (mul_mem_operatorMultiples B (i := 0) (j := 1) hP (hlt hμ1))
    have htr := trace_mem_multiples B hdiff
    have htP : LinearMap.trace (RatFunc ℚ) _ P = Fintype.card κ := by
      rw [LinearMap.trace_eq_matrix_trace (RatFunc ℚ) B, Matrix.trace, Fintype.sum_prod_type]
      simp [Matrix.diag, LinearMap.toMatrix_apply, B, P, Finsupp.single_apply,
        Finset.sum_ite_eq']
    rw [map_sub, htP, Module.End.mul_eq_comp, trace_eq_trace_partialTraceRight, h, map_smul,
      LinearMap.trace_one, Module.finrank_eq_card_basis b, smul_eq_mul, ← sub_one_mul] at htr
    have hc : (Fintype.card κ : RatFunc ℚ)⁻¹ ∈ multiples 0 :=
      mem_multiples_zero.2 (by simpa using C_mem ((Fintype.card κ : ℚ)⁻¹))
    simpa [mul_assoc, hd] using mul_mem_multiples htr hc
  have hscale : ∀ {T : Module.End (RatFunc ℚ) (V ⊗[RatFunc ℚ] V)} {a : RatFunc ℚ},
      T - P ∈ operatorMultiples B B 1 → a - 1 ∈ multiples 1 →
      a • T - P ∈ operatorMultiples B B 1 := fun {T a} hT h => by
    rw [show a • T - P = (a - 1) • T + (T - P) from LinearMap.ext fun x => by simp [sub_smul]]
    exact add_mem (smul_mem_operatorMultiples B B (i := 1) (j := 0) h (of_sub hT)) hT
  refine ⟨fun positive => ?_, hμ0⟩
  have main : ((e.a ^ (if positive then (-1 : ℤ) else 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (if positive then e.R.toLinearMap else e.R.symm.toLinearMap) - P ∈
        operatorMultiples B B 1 := by
    cases positive
    · refine hscale hS.2 ?_
      simpa using ha hN (by simpa [hb] using e.partialTrace_R)
    · refine hscale hN ?_
      simpa using ha hS.2 (by simpa [hb] using e.partialTrace_R_symm)
  exact ⟨of_sub main, main⟩

end Canon.LusztigSpecialisation

end
