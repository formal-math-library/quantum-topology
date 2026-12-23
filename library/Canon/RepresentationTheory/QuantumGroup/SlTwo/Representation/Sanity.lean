import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation.Widening.Agreement
import Canon.QT.Witnesses.RepresentationTheory.QuantumGroup.SlTwo.Representation
import Canon.Lemmas.QuantumSl2.UhTwoDimRep

/-!
# Tests for finite-dimensional representations of `U_h(sl₂)`

`QuantumSl2.FinRep`: a representation is `ℚ[[h]]ⁿ` as a module over `ℚ[[h]]`, so it has no
`h`-torsion; `ℚ[[h]]` acts through `U_h`; the relations `HE - EH = 2E` and `HF - FH = -2F` hold on
every representation; the representation `V₁` of rank two with `H = diag(1, -1)`, `E = e₁₂`,
`F = e₂₁`; the zero and the trivial representation; and two modules over `ℚ[[h]]` that carry no
representation: `ℚ[[h]]/(h)`, which is not free, and a free module of infinite rank.

`QuantumSl2.quantumTrace`: `K⁻¹ K = 1`; the quantum trace of `K x` is the trace of `x`, that of `K`
the rank; `tr_q(xy) = tr_q((K y K⁻¹) x)`; invariance under isomorphism; on `V₁` the quantum
dimension is `v + v⁻¹`, with `tr_q(H) = v⁻¹ - v`, `tr_q(EF) = v⁻¹ ≠ v = tr_q(FE)`; on the trivial
representation `tr_q(1) = 1`.

`QuantumSl2.irreducibleClass`: the trivial representation is a member of `V₀`, and so is every
representation of rank one; `V₁` is a member of the class of index `1` and has a highest weight
vector of weight `1`; the classes are disjoint, closed under isomorphism and do not contain the
zero representation; a representation of rank two outside the class of index `1`; and no
representation is a simple module over `U_h`.

`QuantumSl2.repClass`: the classes of `V₀`, `V₁`, `V₂`, `V₃` are `1`, `X`, `X² - 1`, `X³ - 2X`;
the product with `V₁`, and the Clebsch–Gordan rule `[V_m][V_n] = [V_{m-n}] + ⋯ + [V_{m+n}]`;
the value `n + 1` at `X = 2` (the rank) and the quantum integer `[n + 1]` at `X = v + v⁻¹`
(the quantum dimension); base change; the classes form the basis `repBasis`; and the class of
`V₂` is not the square of the class of `V₁`.
-/

namespace QuantumSl2.FinRepSanity

open PowerSeries

universe u

section Laws

variable (V : FinRep.{u})

/-- Free of finite rank: the underlying `ℚ[[h]]`-module is `ℚ[[h]]ⁿ` for some `n`. -/
theorem exists_linearEquiv_pi : ∃ n : ℕ, Nonempty (V ≃ₗ[ℚ⟦X⟧] (Fin n → ℚ⟦X⟧)) :=
  ⟨Module.finrank ℚ⟦X⟧ V, ⟨(Module.finBasis ℚ⟦X⟧ V).equivFun⟩⟩

/-- A representation has no `h`-torsion. -/
theorem eq_zero_of_X_smul_eq_zero (v : V) (h : (X : ℚ⟦X⟧) • v = 0) : v = 0 :=
  (smul_eq_zero.1 h).resolve_left X_ne_zero

/-- The scalars `ℚ[[h]]` act through `U_h`. -/
theorem algebraMap_smul (c : ℚ⟦X⟧) (v : V) : algebraMap ℚ⟦X⟧ Uh c • v = c • v :=
  _root_.algebraMap_smul Uh c v

/-- Each element of `U_h` acts by a `ℚ[[h]]`-linear map. -/
theorem smul_smul_comm (x : Uh) (c : ℚ⟦X⟧) (v : V) : x • c • v = c • x • v :=
  SMulCommClass.smul_comm x c v

/-- `HE - EH = 2E` in `U_h`. -/
theorem H_mul_E_sub :
    (gen 0 .H * gen 0 .E - gen 0 .E * gen 0 .H : Uh) = gen 0 .E + gen 0 .E := by
  have hmem : (wordGen 0 .H * wordGen 0 .E - wordGen 0 .E * wordGen 0 .H - 2 * wordGen 0 .E :
      (Words 1)⟦X⟧) ∈ relationIdeal 1 := by
    rw [relationIdeal]
    refine (TwoSidedIdeal.mem_iInf (I := fun m : ℕ => TwoSidedIdeal.span (relations 1) ⊔
      TwoSidedIdeal.span {X ^ m})).2 fun m => ?_
    exact (le_sup_left : TwoSidedIdeal.span (relations 1) ≤ _)
      (TwoSidedIdeal.subset_span (Or.inl ⟨0, Or.inl rfl⟩))
  have hrel : RingQuot.mkAlgHom ℚ⟦X⟧ (fun a b : (Words 1)⟦X⟧ => a - b ∈ relationIdeal 1)
      (wordGen 0 .H * wordGen 0 .E - wordGen 0 .E * wordGen 0 .H - 2 * wordGen 0 .E) =
      RingQuot.mkAlgHom ℚ⟦X⟧ _ 0 := by
    apply RingQuot.mkAlgHom_rel
    rwa [sub_zero]
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_ofNat, map_zero, two_mul] at hrel
  simp only [gen]
  rw [← sub_eq_zero, ← hrel]

/-- The relation `HE - EH = 2E` holds on every representation. -/
theorem H_smul_E_smul_sub (v : V) :
    (gen 0 .H : Uh) • (gen 0 .E : Uh) • v - (gen 0 .E : Uh) • (gen 0 .H : Uh) • v =
      (2 : ℚ⟦X⟧) • (gen 0 .E : Uh) • v := by
  rw [← mul_smul, ← mul_smul, ← sub_smul, H_mul_E_sub, add_smul, two_smul]

end Laws

section Examples

open QT.Witnesses.RepresentationTheory.QuantumGroup.SlTwo.Representation

/-- The representation `V₁`: rank two, with a basis `b₀, b₁` on which `H = diag(1, -1)`,
`E b₁ = b₀`, `E b₀ = 0`, `F b₀ = b₁`, `F b₁ = 0`. -/
theorem exists_rank_two : ∃ (V : FinRep.{0}) (b : Module.Basis (Fin 2) ℚ⟦X⟧ V),
    (gen 0 .H : Uh) • b 0 = b 0 ∧ (gen 0 .H : Uh) • b 1 = -b 1 ∧
    (gen 0 .E : Uh) • b 0 = 0 ∧ (gen 0 .E : Uh) • b 1 = b 0 ∧
    (gen 0 .F : Uh) • b 0 = b 1 ∧ (gen 0 .F : Uh) • b 1 = 0 := by
  refine ⟨repV1, Pi.basisFun ℚ⟦X⟧ (Fin 2), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · change (gen 0 _ : Uh) • (Pi.basisFun ℚ⟦X⟧ (Fin 2) _ : V1) = _
    rw [gen_smul_V1]
    ext j
    fin_cases j <;> simp [sl2Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> rfl

/-- The zero module is a representation, of rank `0`. -/
theorem exists_rank_zero : ∃ V : FinRep.{0}, Module.finrank ℚ⟦X⟧ V = 0 :=
  ⟨⟨PUnit⟩, Module.finrank_zero_of_subsingleton⟩

/-- There is an augmentation `U_h → ℚ[[h]]`, a map of `ℚ[[h]]`-algebras sending `H`, `E`, `F` to
`0`. -/
theorem exists_augmentation : ∃ ε : Uh →ₐ[ℚ⟦X⟧] ℚ⟦X⟧, ∀ g : Generator, ε (gen 0 g) = 0 := by
  let φ : (Words 1)⟦X⟧ →ₐ[ℚ⟦X⟧] ℚ⟦X⟧ :=
    { PowerSeries.map (FreeAlgebra.algebraMapInv : Words 1 →ₐ[ℚ] ℚ).toRingHom with
      commutes' := invariantsAgreement_aug_algebraMap }
  refine ⟨RingQuot.liftAlgHom ℚ⟦X⟧ ⟨φ, fun a b hab => ?_⟩, fun g => ?_⟩
  · rw [← sub_eq_zero, ← map_sub]
    exact invariantsAgreement_aug_relationIdeal hab
  · rw [gen, RingQuot.liftAlgHom_mkAlgHom_apply]
    exact invariantsAgreement_aug_wordGen 0 g

/-- The trivial representation: rank one, with `H`, `E`, `F` acting by zero. -/
theorem exists_trivial : ∃ V : FinRep.{0}, Module.finrank ℚ⟦X⟧ V = 1 ∧
    ∀ (g : Generator) (v : V), (gen 0 g : Uh) • v = 0 := by
  obtain ⟨ε, hε⟩ := exists_augmentation
  let _ : Module Uh ℚ⟦X⟧ := Module.compHom ℚ⟦X⟧ ε.toRingHom
  have ht : IsScalarTower ℚ⟦X⟧ Uh ℚ⟦X⟧ := ⟨fun c x v => by
    change ε (c • x) * v = c * (ε x * v)
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
  refine ⟨⟨ℚ⟦X⟧⟩, Module.finrank_self ℚ⟦X⟧, fun g v => ?_⟩
  change ε (gen 0 g) * v = 0
  rw [hε, zero_mul]

end Examples

section NonExamples

/-- The module `ℚ[[h]]/(h)` carries no representation: it is not free. -/
theorem not_exists_linearEquiv_quotient :
    ¬∃ V : FinRep.{0}, Nonempty (V ≃ₗ[ℚ⟦X⟧] (ℚ⟦X⟧ ⧸ Ideal.span {(X : ℚ⟦X⟧)})) := by
  rintro ⟨V, ⟨e⟩⟩
  have hX : (X : ℚ⟦X⟧) • (Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧)}) 1) = 0 := by
    change Submodule.Quotient.mk ((X : ℚ⟦X⟧) • (1 : ℚ⟦X⟧)) = 0
    rw [smul_eq_mul, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have h1 : e.symm (Ideal.Quotient.mk _ 1) = 0 := by
    refine eq_zero_of_X_smul_eq_zero V _ ?_
    rw [← map_smul, hX, map_zero]
  rw [LinearEquiv.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  exact X_prime.not_isUnit (isUnit_of_dvd_one h1)

/-- The free module `ℚ[[h]]^(ℕ)` carries no representation: its rank is infinite. -/
theorem not_exists_linearEquiv_finsupp :
    ¬∃ V : FinRep.{0}, Nonempty (V ≃ₗ[ℚ⟦X⟧] (ℕ →₀ ℚ⟦X⟧)) := by
  rintro ⟨V, ⟨e⟩⟩
  have : Module.Finite ℚ⟦X⟧ (ℕ →₀ ℚ⟦X⟧) := Module.Finite.equiv e
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ⟦X⟧) (ι := ℕ))
  exact not_finite ℕ

end NonExamples

end QuantumSl2.FinRepSanity

namespace QuantumSl2.QuantumTraceSanity

open PowerSeries

universe u

/-- `exp(shH) exp(thH) = exp((s + t)hH)` for the power series in the letter `H`. -/
theorem wordExpH_mul {n : ℕ} (i : Fin n) (s t : ℚ) :
    wordExpH i s * wordExpH i t = wordExpH i (s + t) := by
  ext k
  simp only [wordExpH, coeff_mul, coeff_mk]
  have h : ∀ p ∈ Finset.antidiagonal k,
      (s ^ p.1 / p.1.factorial : ℚ) • FreeAlgebra.ι ℚ (i, Generator.H) ^ p.1 *
        (t ^ p.2 / p.2.factorial : ℚ) • FreeAlgebra.ι ℚ (i, Generator.H) ^ p.2 =
      ((k.choose p.1 : ℚ) * (s ^ p.1 * t ^ p.2) / k.factorial) •
        FreeAlgebra.ι ℚ (i, Generator.H) ^ k := by
    intro p hp
    have hk := Finset.mem_antidiagonal.1 hp
    rw [smul_mul_smul_comm, ← pow_add, hk]
    congr 1
    have hc : (k.choose p.1 : ℚ) * p.1.factorial * p.2.factorial = k.factorial := by
      rw [← hk, Nat.choose_symm_add]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
    have h1 : (p.1.factorial : ℚ) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
    have h2 : (p.2.factorial : ℚ) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
    have h3 : (k.choose p.1 : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (hk ▸ Nat.le_add_right p.1 p.2)).ne'
    rw [← hc]
    field_simp
  rw [Finset.sum_congr rfl h, ← Finset.sum_smul, (Commute.all s t).add_pow']
  congr 1
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [nsmul_eq_mul, div_eq_mul_inv]

/-- `exp(0 · hH) = 1`. -/
theorem wordExpH_zero {n : ℕ} (i : Fin n) : wordExpH i 0 = 1 := by
  ext k
  rw [wordExpH, coeff_mk, coeff_one]
  cases k with
  | zero => simp
  | succ k => simp

/-- `K⁻¹ K = 1` in `U_h^{⊗̂ n}`. -/
theorem Kinv_mul_K {n : ℕ} (i : Fin n) : (Kinv i * K i : TensorPower n) = 1 := by
  rw [Kinv, K, ← map_mul, wordExpH_mul]
  norm_num [wordExpH_zero]

/-- `K K⁻¹ = 1` in `U_h^{⊗̂ n}`. -/
theorem K_mul_Kinv {n : ℕ} (i : Fin n) : (K i * Kinv i : TensorPower n) = 1 := by
  rw [Kinv, K, ← map_mul, wordExpH_mul]
  norm_num [wordExpH_zero]

section Laws

variable (V : FinRep.{u})

/-- The quantum trace of `x` is the trace of the action of `K⁻¹ x`. -/
theorem quantumTrace_apply (x : Uh) : quantumTrace V x =
    LinearMap.trace ℚ⟦X⟧ V (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ V (Kinv 0 * x)) := rfl

/-- The quantum trace of `K x` is the ordinary trace of the action of `x`. -/
theorem quantumTrace_K_mul (x : Uh) : quantumTrace V (K 0 * x) =
    LinearMap.trace ℚ⟦X⟧ V (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ V x) := by
  rw [quantumTrace_apply, ← mul_assoc, Kinv_mul_K, one_mul]

/-- The quantum trace of `K` is the rank. -/
theorem quantumTrace_K : quantumTrace V (K 0) = Module.finrank ℚ⟦X⟧ V := by
  have h := quantumTrace_K_mul V 1
  rw [mul_one, map_one] at h
  rw [h, LinearMap.trace_one]

/-- The quantum trace is not cyclic but twisted by conjugation with `K`:
`tr_q(xy) = tr_q((K y K⁻¹) x)`. -/
theorem quantumTrace_mul (x y : Uh) :
    quantumTrace V (x * y) = quantumTrace V (K 0 * y * Kinv 0 * x) := by
  rw [quantumTrace_apply, quantumTrace_apply, ← mul_assoc (Kinv 0) x y, map_mul,
    LinearMap.trace_mul_comm, ← map_mul]
  congr 2
  rw [mul_assoc (K 0), mul_assoc (K 0), ← mul_assoc (Kinv 0), Kinv_mul_K, one_mul, mul_assoc]

/-- The quantum trace on the zero representation is zero. -/
theorem quantumTrace_of_subsingleton [Subsingleton V] : quantumTrace V = 0 := by
  ext x
  have h : Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ V (Kinv 0 * x) = 0 :=
    LinearMap.ext fun v => Subsingleton.elim _ _
  rw [quantumTrace_apply, h, map_zero, LinearMap.zero_apply]

end Laws

/-- Isomorphic representations have the same quantum trace. -/
theorem quantumTrace_eq_of_linearEquiv {V W : FinRep.{u}} (e : V ≃ₗ[Uh] W) :
    quantumTrace V = quantumTrace W := by
  ext x
  let e' : V ≃ₗ[ℚ⟦X⟧] W :=
    { e with
      map_smul' := fun c v => by
        show e (c • v) = c • e v
        rw [← algebraMap_smul Uh c v, map_smul, algebraMap_smul] }
  have h : Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ W (Kinv 0 * x) =
      e'.conj (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ V (Kinv 0 * x)) := by
    ext w
    rw [LinearEquiv.conj_apply_apply]
    show _ = e ((Kinv 0 * x) • e.symm w)
    rw [map_smul, LinearEquiv.apply_symm_apply]
    rfl
  rw [quantumTrace_apply, quantumTrace_apply, h, LinearMap.trace_conj']

section Examples

open UhTwoDimRep

attribute [local instance] UhTwoDimRep.vecModule UhTwoDimRep.vecTower

/-- The quantum trace on `ℚ[[h]]²`, through the matrix `(xᵢⱼ)` of `x`: `v⁻¹ x₀₀ + v x₁₁`,
`v = exp(h/2)`. -/
theorem quantumTrace_vec (x : Uh) : quantumTrace (⟨Fin 2 → ℚ⟦X⟧⟩ : FinRep.{0}) x =
    rescale (-1 / 2 : ℚ) (exp ℚ) * uhRep x 0 0 + rescale (1 / 2 : ℚ) (exp ℚ) * uhRep x 1 1 := by
  have h : Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (Fin 2 → ℚ⟦X⟧) (Kinv 0 * x) = endRep (Kinv 0 * x) := rfl
  rw [quantumTrace_apply, h, trace_endRep, map_mul, uhRep_Kinv, Matrix.trace_fin_two]
  simp [Matrix.diagonal_mul]

/-- The quantum trace on `V₁` (rank two, `H = diag(1, -1)`, `E b₁ = b₀`, `F b₀ = b₁`): the
quantum dimension is `v + v⁻¹ = [2]`, and `tr_q(H) = v⁻¹ - v`, `tr_q(E) = tr_q(F) = 0`,
`tr_q(EF) = v⁻¹`, `tr_q(FE) = v`, for `v = exp(h/2)`. -/
theorem exists_quantumTrace_rank_two : ∃ (V : FinRep.{0}) (b : Module.Basis (Fin 2) ℚ⟦X⟧ V),
    (gen 0 .H : Uh) • b 0 = b 0 ∧ (gen 0 .H : Uh) • b 1 = -b 1 ∧
    (gen 0 .E : Uh) • b 0 = 0 ∧ (gen 0 .E : Uh) • b 1 = b 0 ∧
    (gen 0 .F : Uh) • b 0 = b 1 ∧ (gen 0 .F : Uh) • b 1 = 0 ∧
    quantumTrace V 1 = rescale (1 / 2 : ℚ) (exp ℚ) + rescale (-1 / 2 : ℚ) (exp ℚ) ∧
    quantumTrace V (gen 0 .H) = rescale (-1 / 2 : ℚ) (exp ℚ) - rescale (1 / 2 : ℚ) (exp ℚ) ∧
    quantumTrace V (gen 0 .E) = 0 ∧ quantumTrace V (gen 0 .F) = 0 ∧
    quantumTrace V (gen 0 .E * gen 0 .F) = rescale (-1 / 2 : ℚ) (exp ℚ) ∧
    quantumTrace V (gen 0 .F * gen 0 .E) = rescale (1 / 2 : ℚ) (exp ℚ) := by
  refine ⟨⟨Fin 2 → ℚ⟦X⟧⟩, Pi.basisFun ℚ⟦X⟧ (Fin 2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (gen 0 .H : Uh) • (Pi.basisFun ℚ⟦X⟧ (Fin 2) 0 : Fin 2 → ℚ⟦X⟧) = _
    rw [gen_H_smul]
    funext j
    fin_cases j <;> simp
  · change (gen 0 .H : Uh) • (Pi.basisFun ℚ⟦X⟧ (Fin 2) 1 : Fin 2 → ℚ⟦X⟧) = _
    rw [gen_H_smul]
    funext j
    fin_cases j <;> simp
  · change (gen 0 .E : Uh) • (Pi.basisFun ℚ⟦X⟧ (Fin 2) 0 : Fin 2 → ℚ⟦X⟧) = (0 : Fin 2 → ℚ⟦X⟧)
    rw [gen_E_smul]
    funext j
    fin_cases j <;> simp
  · change (gen 0 .E : Uh) • (Pi.basisFun ℚ⟦X⟧ (Fin 2) 1 : Fin 2 → ℚ⟦X⟧) = _
    rw [gen_E_smul]
    funext j
    fin_cases j <;> simp
  · change (gen 0 .F : Uh) • (Pi.basisFun ℚ⟦X⟧ (Fin 2) 0 : Fin 2 → ℚ⟦X⟧) = _
    rw [gen_F_smul]
    funext j
    fin_cases j <;> simp
  · change (gen 0 .F : Uh) • (Pi.basisFun ℚ⟦X⟧ (Fin 2) 1 : Fin 2 → ℚ⟦X⟧) = (0 : Fin 2 → ℚ⟦X⟧)
    rw [gen_F_smul]
    funext j
    fin_cases j <;> simp
  · rw [quantumTrace_vec, map_one]
    simp [add_comm]
  · rw [quantumTrace_vec, uhRep_gen]
    simp [genMatrix, sub_eq_add_neg]
  · rw [quantumTrace_vec, uhRep_gen]
    simp [genMatrix]
  · rw [quantumTrace_vec, uhRep_gen]
    simp [genMatrix]
  · rw [quantumTrace_vec, map_mul, uhRep_gen, uhRep_gen]
    simp [genMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [quantumTrace_vec, map_mul, uhRep_gen, uhRep_gen]
    simp [genMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- There is a representation of rank two whose quantum dimension `tr_q(1)` is `v + v⁻¹`. -/
theorem exists_quantumTrace_one : ∃ V : FinRep.{0}, Module.finrank ℚ⟦X⟧ V = 2 ∧
    quantumTrace V 1 = rescale (1 / 2 : ℚ) (exp ℚ) + rescale (-1 / 2 : ℚ) (exp ℚ) := by
  obtain ⟨V, b, -, -, -, -, -, -, h, -⟩ := exists_quantumTrace_rank_two
  exact ⟨V, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin], h⟩

/-- The quantum trace is not a trace: `tr_q(xy) ≠ tr_q(yx)` for some `x`, `y`. -/
theorem exists_quantumTrace_mul_ne : ∃ (V : FinRep.{0}) (x y : Uh),
    quantumTrace V (x * y) ≠ quantumTrace V (y * x) := by
  obtain ⟨V, b, -, -, -, -, -, -, -, -, -, -, hEF, hFE⟩ := exists_quantumTrace_rank_two
  refine ⟨V, gen 0 .E, gen 0 .F, fun h => ?_⟩
  rw [hEF, hFE] at h
  have h1 := congrArg (coeff 1) h
  rw [coeff_rescale, coeff_rescale, coeff_exp] at h1
  norm_num at h1

/-- There is an augmentation `U_h → ℚ[[h]]` killing `H`, `E`, `F` and sending `K⁻¹` to `1`. -/
theorem exists_augmentation_Kinv : ∃ ε : Uh →ₐ[ℚ⟦X⟧] ℚ⟦X⟧,
    (∀ g : Generator, ε (gen 0 g) = 0) ∧ ε (Kinv 0) = 1 := by
  let φ : (Words 1)⟦X⟧ →ₐ[ℚ⟦X⟧] ℚ⟦X⟧ :=
    { PowerSeries.map (FreeAlgebra.algebraMapInv : Words 1 →ₐ[ℚ] ℚ).toRingHom with
      commutes' := invariantsAgreement_aug_algebraMap }
  refine ⟨RingQuot.liftAlgHom ℚ⟦X⟧ ⟨φ, fun a b hab => ?_⟩, fun g => ?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub]
    exact invariantsAgreement_aug_relationIdeal hab
  · rw [gen, RingQuot.liftAlgHom_mkAlgHom_apply]
    exact invariantsAgreement_aug_wordGen 0 g
  · rw [Kinv, RingQuot.liftAlgHom_mkAlgHom_apply]
    change PowerSeries.map _ (wordExpH 0 (-1 / 2)) = 1
    ext k
    rw [coeff_map, wordExpH, coeff_mk, coeff_one]
    cases k <;> simp [FreeAlgebra.algebraMapInv]

/-- On the trivial representation (rank one, `H`, `E`, `F` acting by zero) the quantum trace of
`1` is `1` and that of `H`, `E`, `F` is `0`. -/
theorem exists_quantumTrace_trivial : ∃ V : FinRep.{0}, Module.finrank ℚ⟦X⟧ V = 1 ∧
    (∀ (g : Generator) (v : V), (gen 0 g : Uh) • v = 0) ∧ quantumTrace V 1 = 1 ∧
    ∀ g : Generator, quantumTrace V (gen 0 g) = 0 := by
  obtain ⟨ε, hε, hK⟩ := exists_augmentation_Kinv
  let _ : Module Uh ℚ⟦X⟧ := Module.compHom ℚ⟦X⟧ ε.toRingHom
  have ht : IsScalarTower ℚ⟦X⟧ Uh ℚ⟦X⟧ := ⟨fun c x v => by
    change ε (c • x) * v = c * (ε x * v)
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
  have htr : ∀ x : Uh, quantumTrace (⟨ℚ⟦X⟧⟩ : FinRep.{0}) x = ε x := fun x => by
    have h : Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ ℚ⟦X⟧ (Kinv 0 * x) = ε x • LinearMap.id := by
      refine LinearMap.ext fun w => ?_
      change ε (Kinv 0 * x) * w = ε x * w
      rw [map_mul, hK, one_mul]
    rw [quantumTrace_apply, h, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one,
      smul_eq_mul, mul_one]
  refine ⟨⟨ℚ⟦X⟧⟩, Module.finrank_self ℚ⟦X⟧, fun g v => ?_, ?_, fun g => ?_⟩
  · change ε (gen 0 g) * v = 0
    rw [hε, zero_mul]
  · rw [htr, map_one]
  · rw [htr, hε]

end Examples

end QuantumSl2.QuantumTraceSanity

namespace QuantumSl2.IrreducibleClassSanity

open PowerSeries

universe u

section Laws

variable {V : FinRep.{u}}

/-- A submodule over `U_h` is closed under the scalars `ℚ[[h]]`. -/
theorem smul_mem (W : Submodule Uh V) (c : ℚ⟦X⟧) {v : V} (hv : v ∈ W) : c • v ∈ W := by
  rw [← algebraMap_smul Uh c v]
  exact W.smul_mem _ hv

/-- An `h`-saturated submodule contains `v` as soon as it contains `hⁿ v`. -/
theorem mem_of_X_pow_smul_mem {W : Submodule Uh V}
    (hW : ∀ v : V, (X : ℚ⟦X⟧) • v ∈ W → v ∈ W) (n : ℕ) {v : V}
    (hv : (X : ℚ⟦X⟧) ^ n • v ∈ W) : v ∈ W := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', mul_smul] at hv
    exact ih (hW _ hv)

/-- The members of `V_d` have rank `d + 1`. -/
theorem finrank_eq_of_mem {d : ℕ} (h : V ∈ irreducibleClass d) :
    Module.finrank ℚ⟦X⟧ V = d + 1 :=
  h.2

/-- The classes `V_d` are pairwise disjoint. -/
theorem disjoint_irreducibleClass {d e : ℕ} (h : d ≠ e) :
    Disjoint (irreducibleClass.{u} d) (irreducibleClass.{u} e) :=
  Set.disjoint_left.2 fun _ hd he => h (Nat.succ_injective (hd.2.symm.trans he.2))

/-- The zero representation is not irreducible. -/
theorem not_isIrreducible_of_subsingleton [Subsingleton V] : ¬V.IsIrreducible :=
  fun h => not_nontrivial_iff_subsingleton.2 ‹_› h.1

/-- The zero representation lies in no class `V_d`. -/
theorem notMem_irreducibleClass_of_subsingleton [Subsingleton V] (d : ℕ) :
    V ∉ irreducibleClass d :=
  fun h => not_isIrreducible_of_subsingleton h.1

/-- A representation isomorphic to a member of `V_d` is a member of `V_d`. -/
theorem mem_irreducibleClass_of_linearEquiv {V W : FinRep.{u}} (e : V ≃ₗ[Uh] W) {d : ℕ}
    (h : V ∈ irreducibleClass d) : W ∈ irreducibleClass d := by
  obtain ⟨⟨hnt, hirr⟩, hrk⟩ := h
  refine ⟨⟨e.injective.nontrivial, fun W' hW' => ?_⟩, ?_⟩
  · have hsat : ∀ v : V, (X : ℚ⟦X⟧) • v ∈ W'.comap e.toLinearMap → v ∈ W'.comap e.toLinearMap :=
      fun v hv => hW' (e v) (by
        have h := (e.restrictScalars ℚ⟦X⟧).map_smul (X : ℚ⟦X⟧) v
        change e ((X : ℚ⟦X⟧) • v) = (X : ℚ⟦X⟧) • e v at h
        rw [← h]
        exact hv)
    rcases hirr _ hsat with h0 | h1
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun w hw => ?_)
      have hmem : e.symm w ∈ W'.comap e.toLinearMap := by
        change e (e.symm w) ∈ W'
        rwa [e.apply_symm_apply]
      rw [h0, Submodule.mem_bot] at hmem
      exact e.symm.map_eq_zero_iff.1 hmem
    · refine Or.inr (eq_top_iff.2 fun w _ => ?_)
      have hmem : e.symm w ∈ W'.comap e.toLinearMap := h1 ▸ Submodule.mem_top
      change e (e.symm w) ∈ W' at hmem
      rwa [e.apply_symm_apply] at hmem
  · rw [← hrk]
    exact (e.restrictScalars ℚ⟦X⟧).finrank_eq.symm

/-- A representation of rank one is irreducible. -/
theorem isIrreducible_of_finrank_eq_one (h : Module.finrank ℚ⟦X⟧ V = 1) : V.IsIrreducible := by
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℚ⟦X⟧) (by omega)
  refine ⟨hnt, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hbot
  let b : Module.Basis (Fin 1) ℚ⟦X⟧ V := Module.finBasisOfFinrankEq ℚ⟦X⟧ V h
  have hrepr : ∀ v : V, v = b.repr v 0 • b 0 := fun v => by
    conv_lhs => rw [← b.sum_repr v]
    simp
  have hc0 : b.repr w 0 ≠ 0 := fun h0 => hw0 (by rw [hrepr w, h0, zero_smul])
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 X_prime.irreducible
  have hb : b 0 ∈ W := by
    have h1 : (X : ℚ⟦X⟧) ^ n • ((u : ℚ⟦X⟧) • b 0) ∈ W := by
      rw [smul_smul, mul_comm, ← hu, ← hrepr w]
      exact hw
    have h2 := smul_mem W (↑u⁻¹ : ℚ⟦X⟧) (mem_of_X_pow_smul_mem hW n h1)
    rwa [smul_smul, Units.inv_mul, one_smul] at h2
  refine eq_top_iff.2 fun v _ => ?_
  rw [hrepr v]
  exact smul_mem W _ hb

/-- No representation is a simple module over `U_h`: `hV` is a submodule, and it is neither `0`
nor `V` unless `V = 0`. This is why irreducibility is asked of `h`-saturated submodules only. -/
theorem not_isSimpleModule (V : FinRep.{u}) : ¬IsSimpleModule Uh V := by
  intro hs
  have hnt : Nontrivial V := IsSimpleModule.nontrivial Uh V
  let W : Submodule Uh V :=
    { carrier := {w | ∃ v : V, w = (X : ℚ⟦X⟧) • v}
      add_mem' := by
        rintro _ _ ⟨v, rfl⟩ ⟨v', rfl⟩
        exact ⟨v + v', (smul_add _ _ _).symm⟩
      zero_mem' := ⟨0, (smul_zero _).symm⟩
      smul_mem' := by
        rintro x _ ⟨v, rfl⟩
        exact ⟨x • v, smul_comm x (X : ℚ⟦X⟧) v⟩ }
  let b := Module.finBasis ℚ⟦X⟧ V
  have hpos : 0 < Module.finrank ℚ⟦X⟧ V := Module.finrank_pos
  let i : Fin (Module.finrank ℚ⟦X⟧ V) := ⟨0, hpos⟩
  rcases eq_bot_or_eq_top W with hW | hW
  · have h1 : (X : ℚ⟦X⟧) • b i ∈ W := ⟨b i, rfl⟩
    rw [hW, Submodule.mem_bot] at h1
    exact b.ne_zero i ((smul_eq_zero.1 h1).resolve_left X_ne_zero)
  · have h1 : b i ∈ W := hW ▸ Submodule.mem_top
    obtain ⟨v, hv⟩ := h1
    have h2 := congrArg (fun w => b.repr w i) hv
    simp only [map_smul, Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.smul_apply,
      smul_eq_mul] at h2
    exact X_prime.not_isUnit (isUnit_of_dvd_one (Dvd.intro _ h2.symm))

end Laws

section Examples

open UhTwoDimRep

attribute [local instance] UhTwoDimRep.vecModule UhTwoDimRep.vecTower

/-- The trivial representation (rank one, `H`, `E`, `F` acting by zero) is a member of `V₀`. -/
theorem trivialRep_mem_irreducibleClass_zero : ∃ V ∈ irreducibleClass.{0} 0,
    ∀ (g : Generator) (v : V), (gen 0 g : Uh) • v = 0 := by
  obtain ⟨V, hV, h⟩ := FinRepSanity.exists_trivial
  exact ⟨V, ⟨isIrreducible_of_finrank_eq_one hV, hV⟩, h⟩

/-- The representation `ℚ[[h]]²` with `H = diag(1, -1)`, `E = e₁₂`, `F = e₂₁` is a member of
`V₁`, and it carries a highest weight vector of weight `1`: the index of the class is the highest
weight. -/
theorem exists_mem_irreducibleClass_one_hwv : ∃ V ∈ irreducibleClass.{0} 1,
    Nonempty (HighestWeightVector V 1) := by
  refine ⟨⟨Fin 2 → ℚ⟦X⟧⟩, ⟨⟨inferInstanceAs (Nontrivial (Fin 2 → ℚ⟦X⟧)),
    eq_bot_or_eq_top_of_saturated⟩, Module.finrank_fin_fun ℚ⟦X⟧⟩, ⟨?_⟩⟩
  exact
    { vec := (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧)
      E_smul := highest_single.1
      H_smul := by
        rw [Nat.cast_one, one_smul]
        exact highest_single.2.1
      span_eq := eq_top_iff.2 fun w _ => by
        rw [← cyclic_single w]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl) }

/-- Not every representation of rank two is a member of `V₁`: `ℚ[[h]]²` with `H`, `E`, `F`
acting by zero is not irreducible, the first coordinate axis being an `h`-saturated
submodule. -/
theorem exists_finrank_eq_two_notMem : ∃ V : FinRep.{0}, Module.finrank ℚ⟦X⟧ V = 2 ∧
    (∀ (g : Generator) (v : V), (gen 0 g : Uh) • v = 0) ∧ V ∉ irreducibleClass 1 := by
  obtain ⟨ε, hε⟩ := FinRepSanity.exists_augmentation
  let _ : Module Uh (ℚ⟦X⟧ × ℚ⟦X⟧) := Module.compHom (ℚ⟦X⟧ × ℚ⟦X⟧) ε.toRingHom
  have hsm : ∀ (x : Uh) (p : ℚ⟦X⟧ × ℚ⟦X⟧), x • p = ε x • p := fun _ _ => rfl
  have ht : IsScalarTower ℚ⟦X⟧ Uh (ℚ⟦X⟧ × ℚ⟦X⟧) := ⟨fun c x v => by
    rw [hsm, hsm, map_smul, smul_assoc]⟩
  refine ⟨⟨ℚ⟦X⟧ × ℚ⟦X⟧⟩, ?_, fun g v => ?_, fun h => ?_⟩
  · rw [Module.finrank_prod, Module.finrank_self]
  · change (gen 0 g : Uh) • (v : ℚ⟦X⟧ × ℚ⟦X⟧) = 0
    rw [hsm, hε, zero_smul]
  · let W : Submodule Uh (ℚ⟦X⟧ × ℚ⟦X⟧) :=
      { carrier := {p | p.2 = 0}
        add_mem' := fun {p p'} (hp : p.2 = 0) (hp' : p'.2 = 0) => by
          change (p + p').2 = 0
          rw [Prod.snd_add, hp, hp', add_zero]
        zero_mem' := rfl
        smul_mem' := fun x p (hp : p.2 = 0) => by
          change (x • p).2 = 0
          rw [hsm, Prod.smul_snd, hp, smul_zero] }
    have hsat : ∀ p : ℚ⟦X⟧ × ℚ⟦X⟧, (X : ℚ⟦X⟧) • p ∈ W → p ∈ W := fun p hp =>
      (mul_eq_zero.1 (show (X : ℚ⟦X⟧) * p.2 = 0 from hp)).resolve_left X_ne_zero
    rcases h.1.2 W hsat with h0 | h1
    · have h10 : ((1, 0) : ℚ⟦X⟧ × ℚ⟦X⟧) ∈ W := rfl
      rw [h0, Submodule.mem_bot] at h10
      exact one_ne_zero (congrArg Prod.fst h10)
    · have h01 : ((0, 1) : ℚ⟦X⟧ × ℚ⟦X⟧) ∈ W := h1 ▸ Submodule.mem_top
      exact one_ne_zero (show (1 : ℚ⟦X⟧) = 0 from h01)

end Examples

end QuantumSl2.IrreducibleClassSanity

namespace QuantumSl2.RepClassSanity

open Polynomial TensorProduct

section Values

variable (A : Type*) [CommRing A]

/-- The class of the trivial representation `V₀` is the unit of the representation ring. -/
theorem repClass_zero : repClass A 0 = 1 := by
  simp [repClass]

/-- The class of `V₁` is the generator `X` of the representation ring. -/
theorem repClass_one : repClass A 1 = X := by
  simp [repClass]

/-- The class of `V₂` is `X² - 1`: `V₁ ⊗ V₁ = V₂ ⊕ V₀`. -/
theorem repClass_two : repClass A 2 = X ^ 2 - 1 := by
  simp [repClass, Polynomial.Chebyshev.S_two]

/-- The class of `V₃` is `X³ - 2X`. -/
theorem repClass_three : repClass A 3 = X ^ 3 - 2 * X := by
  have h := Polynomial.Chebyshev.S_add_two A 1
  simp only [repClass]
  norm_num at h ⊢
  rw [h, Polynomial.Chebyshev.S_two]
  ring

/-- The product with the generator: `V₁ ⊗ V_{n+1} = V_{n+2} ⊕ V_n`. -/
theorem X_mul_repClass (n : ℕ) : X * repClass A (n + 1) = repClass A (n + 2) + repClass A n := by
  have h := Polynomial.Chebyshev.S_add_two A n
  simp only [repClass]
  push_cast
  rw [h]
  ring

/-- The same product rule for the integer-indexed polynomials `S_m`. -/
theorem chebyshevS_mul_chebyshevS (m : ℤ) (n : ℕ) :
    Polynomial.Chebyshev.S A m * Polynomial.Chebyshev.S A n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.Chebyshev.S A (m - n + 2 * k) := by
  have hX : ∀ j : ℤ, X * Polynomial.Chebyshev.S A j =
      Polynomial.Chebyshev.S A (j + 1) + Polynomial.Chebyshev.S A (j - 1) := fun j => by
    rw [Polynomial.Chebyshev.S_add_one]; ring
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simp
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h := hX m
    simp only [Nat.cast_one, Polynomial.Chebyshev.S_one, Nat.cast_zero, mul_zero, add_zero,
      mul_one]
    rw [mul_comm, h]
    have e : m - 1 + 2 = m + 1 := by ring
    rw [e, add_comm]
  | more n ih0 ih1 =>
    have e2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e2, Polynomial.Chebyshev.S_add_two, mul_sub, ← e1, mul_left_comm, ih1 m, ih0 m,
      Finset.mul_sum]
    simp_rw [hX]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ _ (n + 2),
      Finset.sum_range_succ (fun k => Polynomial.Chebyshev.S A (m - ↑(n + 1) + 2 * ↑k + 1)) (n + 1)]
    have h1 : ∀ k : ℕ, m - ((n + 1 : ℕ) : ℤ) + 2 * (k : ℤ) + 1 = m - (n : ℤ) + 2 * (k : ℤ) :=
      fun k => by push_cast; ring
    have h2 : ∀ k : ℕ, m - ((n + 1 : ℕ) : ℤ) + 2 * (k : ℤ) - 1 =
        m - ((n + 2 : ℕ) : ℤ) + 2 * (k : ℤ) := fun k => by push_cast; ring
    simp_rw [h1, h2]
    have h3 : m - (n : ℤ) + 2 * ((n + 1 : ℕ) : ℤ) = m - ((n + 2 : ℕ) : ℤ) + 2 * ((n + 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h3, ← e2, show n + 1 + 1 = n + 2 from rfl]
    abel

/-- The Clebsch–Gordan rule of the representation ring: for `n ≤ m`,
`[V_m] [V_n] = [V_{m-n}] + [V_{m-n+2}] + ⋯ + [V_{m+n}]`. -/
theorem repClass_mul_repClass (m n : ℕ) (h : n ≤ m) :
    repClass A m * repClass A n = ∑ k ∈ Finset.range (n + 1), repClass A (m - n + 2 * k) := by
  simp only [repClass]
  rw [chebyshevS_mul_chebyshevS]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  push_cast [Nat.cast_sub h]
  ring

/-- The rank: at `X = 2`, the rank of `V₁`, the class of `V_n` takes the value `n + 1`. -/
theorem eval_two_repClass (n : ℕ) : (repClass A n).eval 2 = n + 1 := by
  simp [repClass, Polynomial.Chebyshev.S_eval_two]

/-- The quantum dimension: at `X = v + v⁻¹`, the quantum dimension of `V₁`, the class of `V_n`
takes the value `[n + 1] = (v^{n+1} - v^{-n-1}) / (v - v⁻¹)`. -/
theorem eval_add_repClass (v w : A) (h : v * w = 1) (n : ℕ) :
    (v - w) * (repClass A n).eval (v + w) = v ^ (n + 1) - w ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [repClass]
  | one => simp [repClass]; ring
  | more n ih0 ih1 =>
    have e2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    simp only [repClass] at ih0 ih1 ⊢
    rw [e2, Polynomial.Chebyshev.S_add_two, ← e1, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, mul_sub, mul_left_comm, ih1, ih0]
    linear_combination (v ^ (n + 1) - w ^ (n + 1)) * h

/-- The classes are compatible with a change of the ring of coefficients. -/
theorem map_repClass {B : Type*} [CommRing B] (f : A →+* B) (n : ℕ) :
    (repClass A n).map f = repClass B n := by
  simp [repClass, Polynomial.Chebyshev.map_S]

/-- The basis `repBasis A` of the representation ring consists of the classes of the `V_n`. -/
theorem repBasis_apply (n : ℕ) : repBasis A n = repClass A n := by
  have h : repBasisInt n = Polynomial.Chebyshev.S ℤ n := by
    unfold repBasisInt
    exact Polynomial.Sequence.basis_eq_self ..
  rw [repBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply, h, repClass]
  change (polyEquivTensor' ℤ A).symm (1 ⊗ₜ[ℤ] Polynomial.Chebyshev.S ℤ n) = _
  rw [coe_polyEquivTensor'_symm, polyEquivTensor_symm_apply_tmul_eq_smul, one_smul,
    Polynomial.Chebyshev.map_S]

end Values

/-- The class of `V₂` is not the square of the class of `V₁`: the representation `V₁ ⊗ V₁`
is not irreducible. -/
theorem repClass_two_ne_sq : repClass ℤ 2 ≠ repClass ℤ 1 ^ 2 := by
  rw [repClass_two, repClass_one]
  intro h
  have := congrArg (Polynomial.eval 0) h
  norm_num at this

end QuantumSl2.RepClassSanity
