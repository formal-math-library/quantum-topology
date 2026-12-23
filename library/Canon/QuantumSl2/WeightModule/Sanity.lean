/-
Tests for `Canon.QuantumSl2.WeightModule`: weight modules of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumSl2.ClebschGordan
import Canon.Lemmas.QuantumSl2.Weyl
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.QuantumGroup.RootLattice
import Mathlib.CategoryTheory.Simple

/-!
# Tests: weight modules of quantum `sl₂`

* The relations of the quantum group hold on every weight module: `K E = q² E K`,
  `K F = q⁻² F K`, `K K⁻¹ = 1` and `(q - q⁻¹) (E F - F E) = K - K⁻¹`.
* The quantum integers of the weights of a weight module sum to zero; hence one vector of
  weight `1` does not span a weight module.
* The fundamental module `V`: its weights and the matrices of `E`, `F`, `K`; its endomorphisms
  are the scalars; its quantum dimension is `q + q⁻¹`; there is no nonzero morphism from the unit
  module to it.
* The Weyl modules: for every `n` a module of dimension `n + 1` with weights `n, n - 2, …, -n` and
  the quantum dimension `[n + 1]_q`, whose endomorphisms are the scalars when `[n + 1]_q` is not
  zero; for `n = 1` it is `V`.
* The quotients of the Verma modules: for every `n` a module with the same weights, with basis the
  vectors `F ^ i v₀`, whose endomorphisms are the scalars.  It is isomorphic to the Weyl module when
  `[1]_q, …, [n]_q` are not zero, and not when `n = 2` and `[2]_q = 0`.
* The tensor square `V ⊗ V`: the entries of `E` and `F`, given by the coproduct; the quantum
  dimension `(q + q⁻¹) ^ 2`; the endomorphisms are spanned by two elements, built from the
  invariant vector and the invariant form.
* The modules `V_n`: no morphisms between different ones; `E ^ (n + 1) = F ^ (n + 1) = 0`; the
  Clebsch–Gordan rule `V_{n+1} ⊗ V_1 = V_{n+2} ⊕ V_n`; `V_n` is a summand of a tensor power of
  `V`.
* When `q` is not a root of unity: a highest weight vector has weight `n ≥ 0` and is killed by
  `F ^ (n + 1)`; every weight module is a direct sum of modules `V_n` (complete reducibility);
  the modules `V_n` are simple and every simple weight module is isomorphic to one of them; the
  Clebsch–Gordan rule `V_i ⊗ V_j = ⨁_{l ≤ min(i, j)} V_{i + j - 2 l}`; the weights determine
  the decomposition.
* Every weight module has a dual.
* When `q` is not a root of unity, `K` acts by `1` on a weight module with one basis vector.
* For `q ^ 2 ≠ 1` the commutator is `(K - K⁻¹) / (q - q⁻¹)`; at `q = 1` it is the law
  `E F - F E = H` of the Lie algebra `sl₂`.
* The link with the quantum group by generators and relations, `QuantumGroup.Uq` for the Cartan
  datum of `sl₂`: for `q ^ 2 ≠ 1` the matrices `E`, `F`, `K` of a weight module give a
  representation of it; when `q` is not a root of unity, every matrix representation of it in
  which the `K_μ` act diagonally by integer powers of `q` is a weight module.
-/

namespace QuantumSl2.WeightModuleB.Sanity

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- `K E = q² E K` on every weight module. -/
theorem K_mul_E (X : WeightModuleB q) : X.K * X.E = ((q : k) ^ 2) • (X.E * X.K) := by
  rw [WeightModuleB.K_mul_E, WeightModuleB.val_zpow_two]

/-- `K F = q⁻² F K` on every weight module. -/
theorem K_mul_F (X : WeightModuleB q) :
    X.K * X.F = (((q⁻¹ : kˣ) : k) ^ 2) • (X.F * X.K) := by
  rw [WeightModuleB.K_mul_F, ← WeightModuleB.val_zpow_two, inv_zpow, zpow_neg]

/-- `K K⁻¹ = 1` on every weight module. -/
theorem K_mul_Kinv (X : WeightModuleB q) : X.K * X.Kinv = 1 :=
  WeightModuleB.K_mul_Kinv X

/-- The relation `(q - q⁻¹) (E F - F E) = K - K⁻¹` of the quantum group holds on every weight
module. -/
theorem sub_smul_comm (X : WeightModuleB q) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) • (X.E * X.F - X.F * X.E) = X.K - X.Kinv :=
  lam_smul_comm X

/-- The quantum integers of the weights of a weight module sum to zero: the trace of the
commutator of `E` and `F` vanishes. -/
theorem sum_qInt_wt (X : WeightModuleB q) : ∑ i, QuantumGroup.qInt q (X.wt i) = 0 := by
  have h := congrArg Matrix.trace X.comm
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_diagonal] at h
  exact h.symm

/-- One vector of weight `1` does not span a weight module: `[1]_q = 1` is not zero. -/
theorem not_exists_unique_wt_one :
    ¬ ∃ X : WeightModuleB q, ∃ i : X.ι, (∀ j, j = i) ∧ X.wt i = 1 := by
  rintro ⟨X, i, hi, hw⟩
  have h := sum_qInt_wt X
  rw [Finset.sum_eq_single i (fun j _ hj => absurd (hi j) hj)
    (fun h => absurd (Finset.mem_univ i) h), hw, QuantumGroup.qInt_one] at h
  exact one_ne_zero h

/-- On the fundamental module `K` is the diagonal matrix with entries `q` and `q⁻¹`. -/
theorem stdModule_K :
    (stdModule q).K = !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)] :=
  WeightModuleB.stdModule_K q

/-- Every endomorphism of the fundamental module is a scalar. -/
theorem end_stdModule (f : stdModule q ⟶ stdModule q) : ∃ c : k, f = c • 𝟙 (stdModule q) :=
  WeightModuleB.end_stdModule f

/-- The quantum dimension `Tr(K)` of the fundamental module is `q + q⁻¹`. -/
theorem qTrace_id_stdModule :
    WeightModuleB.qTrace (𝟙 (stdModule q)) = (q : k) + ((q⁻¹ : kˣ) : k) :=
  WeightModuleB.qTrace_id_stdModule q

/-- There is no nonzero morphism from the unit module to the fundamental module. -/
theorem hom_unit_stdModule (f : 𝟙_ (WeightModuleB q) ⟶ stdModule q) : f = 0 := by
  let M : Matrix (Fin 2) Unit k := f.1
  have hw : ∀ (i : Fin 2) (j : Unit), M i j ≠ 0 → (![1, -1] : Fin 2 → ℤ) i = 0 := f.2.2.2
  apply WeightModuleB.hom_ext
  change M = 0
  ext i j
  by_contra h
  have := hw i j h
  fin_cases i <;> simp at this

/-- The Weyl module of highest weight `n`, with basis `v₀, …, vₙ`, has dimension `n + 1`. -/
theorem card_weylModule (n : ℕ) : Fintype.card (weylModule q n).ι = n + 1 :=
  WeightModuleB.card_weylModule q n

/-- In the Weyl module of highest weight `n` the basis vector `vᵢ` has weight `n - 2 i`. -/
theorem weylModule_wt (n : ℕ) (i : Fin (n + 1)) : (weylModule q n).wt i = (n : ℤ) - 2 * (i : ℕ) :=
  rfl

/-- In the Weyl module of highest weight `n`, `F vⱼ = [j + 1]_q vⱼ₊₁`: the entry of `F` in row `i`
and column `j` is `[j + 1]_q` when `i = j + 1` and `0` otherwise. -/
theorem weylModule_F_apply (n : ℕ) (i j : Fin (n + 1)) :
    (weylModule q n).F i j =
      if (i : ℕ) = j + 1 then QuantumGroup.qInt q ((j : ℕ) + 1 : ℤ) else 0 :=
  rfl

/-- In the Weyl module of highest weight `n`, `E vᵢ₊₁ = [n - i]_q vᵢ`: the entry of `E` in row `i`
and column `j` is `[n - i]_q` when `j = i + 1` and `0` otherwise. -/
theorem weylModule_E_apply (n : ℕ) (i j : Fin (n + 1)) :
    (weylModule q n).E i j =
      if (j : ℕ) = i + 1 then QuantumGroup.qInt q ((n : ℤ) - (i : ℕ)) else 0 :=
  rfl

/-- Every endomorphism of a Weyl module whose quantum dimension is not zero is a scalar. -/
theorem end_weylModule (n : ℕ) (hn : QuantumGroup.qInt q ((n : ℤ) + 1) ≠ 0)
    (f : weylModule q n ⟶ weylModule q n) : ∃ c : k, f = c • 𝟙 (weylModule q n) :=
  WeightModuleB.end_weylModule hn f

/-- The quotient of the Verma module of highest weight `n`, with basis `v₀, …, vₙ`, has dimension
`n + 1`. -/
theorem card_vermaQuotient (n : ℕ) : Fintype.card (vermaQuotient q n).ι = n + 1 :=
  Fintype.card_fin (n + 1)

/-- In the quotient of the Verma module of highest weight `n` the basis vector `vᵢ` has weight
`n - 2 i`. -/
theorem vermaQuotient_wt (n : ℕ) (i : Fin (n + 1)) :
    (vermaQuotient q n).wt i = (n : ℤ) - 2 * (i : ℕ) :=
  rfl

/-- In the quotient of the Verma module of highest weight `n`, `F vⱼ = vⱼ₊₁`: the entry of `F` in
row `i` and column `j` is `1` when `i = j + 1` and `0` otherwise. -/
theorem vermaQuotient_F_apply (n : ℕ) (i j : Fin (n + 1)) :
    (vermaQuotient q n).F i j = if (i : ℕ) = j + 1 then 1 else 0 :=
  rfl

/-- In the quotient of the Verma module of highest weight `n`, `E vᵢ₊₁ = [i + 1]_q [n - i]_q vᵢ`:
the entry of `E` in row `i` and column `j` is `[i + 1]_q [n - i]_q` when `j = i + 1` and `0`
otherwise. -/
theorem vermaQuotient_E_apply (n : ℕ) (i j : Fin (n + 1)) :
    (vermaQuotient q n).E i j = if (j : ℕ) = i + 1 then
      QuantumGroup.qInt q ((i : ℕ) + 1 : ℤ) * QuantumGroup.qInt q ((n : ℤ) - (i : ℕ))
      else 0 :=
  rfl

/-- Every endomorphism of the quotient of a Verma module is a scalar, because `v₀` generates the
module. -/
theorem end_vermaQuotient (n : ℕ) (f : vermaQuotient q n ⟶ vermaQuotient q n) :
    ∃ c : k, f = c • 𝟙 (vermaQuotient q n) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) k := f.1
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    Matrix.of fun i j : Fin (n + 1) => if (i : ℕ) = j + 1 then 1 else 0
  have hF : M * F = F * M := f.2.2.1
  have hM : M = Matrix.diagonal fun i => M i i := by
    ext i j
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij]
      by_contra h
      have hw : (n : ℤ) - 2 * ((i : ℕ) : ℤ) = (n : ℤ) - 2 * ((j : ℕ) : ℤ) := f.2.2.2 i j h
      exact hij (Fin.ext (by omega))
  have hdiag : ∀ (i : ℕ) (hi : i < n + 1), M ⟨i, hi⟩ ⟨i, hi⟩ = M 0 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h := congrFun (congrFun hF ⟨i + 1, hi⟩) ⟨i, by omega⟩
      rw [hM, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
      simp only [F, Matrix.of_apply, if_true, mul_one, one_mul] at h
      exact h.trans (ih (by omega))
  refine ⟨M 0 0, WeightModuleB.hom_ext ?_⟩
  change M = M 0 0 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
  rw [hM, Matrix.smul_one_eq_diagonal, Matrix.diagonal_apply_eq]
  exact congrArg _ (funext fun i => hdiag i i.2)

/-- The quotient of the Verma module of highest weight `n` is isomorphic to the Weyl module when the
quantum integers `[1]_q, …, [n]_q` do not vanish. -/
theorem nonempty_vermaQuotient_iso (n : ℕ)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → QuantumGroup.qInt q (i : ℤ) ≠ 0) :
    Nonempty (vermaQuotient q n ≅ weylModule q n) :=
  have := isIso_vermaQuotientHom h
  ⟨asIso (vermaQuotientHom q n)⟩

/-- For `[2]_q = 0`, that is for `q ^ 2 = -1`, the Weyl module of highest weight `2` has `E v₂ = v₁`
and `F v₁ = 0`. -/
theorem weylModule_two_of_qInt_two (h : QuantumGroup.qInt q 2 = 0) :
    (weylModule q 2).E = !![0, 0, 0; 0, 0, 1; 0, 0, 0] ∧
      (weylModule q 2).F = !![0, 0, 0; 1, 0, 0; 0, 0, 0] := by
  constructor <;> refine Matrix.ext fun (i j : Fin 3) => ?_
  · refine (weylModule_E_apply 2 i j).trans ?_
    fin_cases i <;> fin_cases j <;> simp [h]
  · refine (weylModule_F_apply 2 i j).trans ?_
    fin_cases i <;> fin_cases j <;> simp [h]

/-- For `[2]_q = 0` the quotient of the Verma module of highest weight `2` has `E = 0`. -/
theorem vermaQuotient_two_E_of_qInt_two (h : QuantumGroup.qInt q 2 = 0) :
    (vermaQuotient q 2).E = 0 := by
  refine Matrix.ext fun (i j : Fin 3) => (vermaQuotient_E_apply 2 i j).trans ?_
  change _ = (0 : k)
  fin_cases i <;> fin_cases j <;> simp [h]

/-- For `[2]_q = 0` the quotient of the Verma module of highest weight `2` is not isomorphic to the
Weyl module. -/
theorem isEmpty_vermaQuotient_iso (h : QuantumGroup.qInt q 2 = 0) :
    IsEmpty (vermaQuotient q 2 ≅ weylModule q 2) := by
  refine ⟨fun e => ?_⟩
  let A : Matrix (Fin 3) (Fin 3) k := e.hom.1
  let B : Matrix (Fin 3) (Fin 3) k := e.inv.1
  let E : Matrix (Fin 3) (Fin 3) k := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
  have hAB : A * B = 1 := congrArg Subtype.val e.inv_hom_id
  have hE : E * A = 0 := by
    have h1 := WeightModuleB.hom_mul_E e.hom
    rw [vermaQuotient_two_E_of_qInt_two h, Matrix.mul_zero, (weylModule_two_of_qInt_two h).1] at h1
    exact h1.symm
  have h0 : E = 0 := by rw [← Matrix.mul_one E, ← hAB, ← Matrix.mul_assoc, hE, Matrix.zero_mul]
  simpa [E] using congrFun (congrFun h0 1) 2

/-- The quantum dimension `Tr(K)` of the Weyl module of highest weight `n` is the quantum integer
`[n + 1]_q`. -/
theorem qTrace_id_weylModule (n : ℕ) :
    WeightModuleB.qTrace (𝟙 (weylModule q n)) = QuantumGroup.qInt q ((n : ℤ) + 1) :=
  WeightModuleB.qTrace_id_weylModule q n

/-- The Weyl module of highest weight `1` is the fundamental module. -/
theorem nonempty_weylModule_one_iso : Nonempty (weylModule q 1 ≅ stdModule q) :=
  WeightModuleB.nonempty_weylModule_one_iso q

/-- The fundamental module has basis `v₀`, `v₁` of weights `1`, `-1`. -/
theorem stdModule_wt : (stdModule q).wt = ![1, -1] :=
  rfl

/-- On the fundamental module `E v₁ = v₀` and `E v₀ = 0`. -/
theorem stdModule_E : (stdModule q).E = !![0, 1; 0, 0] :=
  rfl

/-- On the fundamental module `F v₀ = v₁` and `F v₁ = 0`. -/
theorem stdModule_F : (stdModule q).F = !![0, 0; 1, 0] :=
  rfl

/-- On a tensor product the generators act through the coproduct: on `V ⊗ V` the entry of `E`
from `vₐ ⊗ v_b` to `vᵢ ⊗ vⱼ` is that of `E ⊗ K + 1 ⊗ E`, so that
`E (v₁ ⊗ v₁) = q⁻¹ v₀ ⊗ v₁ + v₁ ⊗ v₀` and `E (v₁ ⊗ v₀) = q v₀ ⊗ v₀`. -/
theorem tensorSq_E_apply (i j a b : Fin 2) :
    (stdModule q ⊗ stdModule q).E (i, j) (a, b) =
      (if i = 0 ∧ a = 1 ∧ j = b then
        (if j = 0 then (q : k) else ((q⁻¹ : kˣ) : k)) else 0) +
        (if i = a ∧ j = 0 ∧ b = 1 then 1 else 0) :=
  WeightModuleB.tensorSq_E_apply q i j a b

/-- On `V ⊗ V` the entry of `F` from `vₐ ⊗ v_b` to `vᵢ ⊗ vⱼ` is that of `F ⊗ 1 + K⁻¹ ⊗ F`, so that
`F (v₀ ⊗ v₀) = v₁ ⊗ v₀ + q⁻¹ v₀ ⊗ v₁`. -/
theorem tensorSq_F_apply (i j a b : Fin 2) :
    (stdModule q ⊗ stdModule q).F (i, j) (a, b) =
      (if i = 1 ∧ a = 0 ∧ j = b then 1 else 0) +
        (if i = a ∧ j = 1 ∧ b = 0 then
          (if i = 0 then ((q⁻¹ : kˣ) : k) else (q : k)) else 0) :=
  WeightModuleB.tensorSq_F_apply q i j a b

/-- The quantum dimension is multiplicative on the tensor square of the fundamental module. -/
theorem qTrace_id_tensorSq :
    WeightModuleB.qTrace (𝟙 (stdModule q ⊗ stdModule q)) =
      ((q : k) + ((q⁻¹ : kˣ) : k)) ^ 2 :=
  WeightModuleB.qTrace_id_tensorSq q

/-- The endomorphisms of `V ⊗ V` form a space spanned by two elements: the identity and the
composite of the invariant form `V ⊗ V ⟶ 𝟙` with the invariant vector `𝟙 ⟶ V ⊗ V`. -/
theorem end_tensorSq (f : stdModule q ⊗ stdModule q ⟶ stdModule q ⊗ stdModule q) :
    ∃ a b : k, f = a • 𝟙 (stdModule q ⊗ stdModule q) +
      b • (WeightModuleB.ev q ≫ WeightModuleB.coev q) :=
  WeightModuleB.end_tensorSq f

/-- The invariant vector of `V ⊗ V` is `q v₀ ⊗ v₁ - v₁ ⊗ v₀`. -/
theorem coev_apply (i j : Fin 2) :
    (WeightModuleB.coev q).1 (i, j) () =
      if (i, j) = (0, 1) then (q : k) else if (i, j) = (1, 0) then -1 else 0 :=
  rfl

/-- The invariant form on `V ⊗ V` is `v₀ ⊗ v₁ ↦ 1`, `v₁ ⊗ v₀ ↦ -q⁻¹`. -/
theorem ev_apply (i j : Fin 2) :
    (WeightModuleB.ev q).1 () (i, j) =
      if (i, j) = (0, 1) then 1 else if (i, j) = (1, 0) then -((q⁻¹ : kˣ) : k) else 0 :=
  rfl

/-- There are no non-zero morphisms between the modules `V_n` and `V_m` of different highest
weights, when the quantum integers `[1]_q, …, [n]_q` and `[1]_q, …, [m]_q` do not vanish. -/
theorem hom_weylModule_eq_zero {n m : ℕ} (hnm : n ≠ m)
    (hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt q (j : ℤ) ≠ 0)
    (f : weylModule q n ⟶ weylModule q m) : f = 0 :=
  QuantumSl2.hom_weylModule_eq_zero hnm hn hm f

/-- The modules `V_n` are killed by `E ^ (n + 1)` and `F ^ (n + 1)`: for `n < ℓ` they are
modules of the small quantum group, in which `E ^ ℓ = F ^ ℓ = 0`. -/
theorem weylModule_pow_eq_zero (n : ℕ) :
    (weylModule q n).E ^ (n + 1) = 0 ∧ (weylModule q n).F ^ (n + 1) = 0 :=
  ⟨WeightModuleB.E_pow_eq_zero _ (WeightModuleB.card_weylModule q n).le,
    WeightModuleB.F_pow_eq_zero _ (WeightModuleB.card_weylModule q n).le⟩

/-- The Clebsch–Gordan rule `V_{n+1} ⊗ V_1 = V_{n+2} ⊕ V_n`, valid when `[n + 2]_q ≠ 0`:
inclusions of and projections onto the two summands, with the relations of a direct sum. -/
theorem exists_clebschGordan (n : ℕ) (h : QuantumGroup.qInt q ((n : ℤ) + 2) ≠ 0) :
    ∃ (i₁ : weylModule q (n + 2) ⟶ weylModule q (n + 1) ⊗ stdModule q)
      (p₁ : weylModule q (n + 1) ⊗ stdModule q ⟶ weylModule q (n + 2))
      (i₂ : weylModule q n ⟶ weylModule q (n + 1) ⊗ stdModule q)
      (p₂ : weylModule q (n + 1) ⊗ stdModule q ⟶ weylModule q n),
      i₁ ≫ p₁ = 𝟙 _ ∧ i₂ ≫ p₂ = 𝟙 _ ∧ i₁ ≫ p₂ = 0 ∧ i₂ ≫ p₁ = 0 ∧
        p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ :=
  ⟨cgInclTop q n, cgProjTop q n, cgInclBot q n, cgProjBot q n, cgInclTop_comp_cgProjTop h,
    cgInclBot_comp_cgProjBot h, cgInclTop_comp_cgProjBot, cgInclBot_comp_cgProjTop,
    cgProjTop_comp_cgInclTop_add h⟩

/-- The module `V_n` is a direct summand of a tensor power of the fundamental module when the
quantum integers `[2]_q, …, [n]_q` do not vanish. -/
theorem isFundamentalSummand_weylModule (n : ℕ)
    (hq : ∀ j : ℕ, 2 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0) :
    IsFundamentalSummand q (weylModule q n) :=
  QuantumSl2.isFundamentalSummand_weylModule n hq

/-- When `q` is not a root of unity, a non-zero highest weight vector `x` of a weight module (a
vector of weight `μ` that `E` kills) has weight `μ = n ≥ 0`, and `F ^ (n + 1) x = 0`: the
module that `x` generates is a quotient of the Verma module `M_n` in which the vectors `F ^ j x`,
`j > n`, vanish. -/
theorem exists_eq_natCast_of_highest (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (X : WeightModuleB q)
    (μ : ℤ) (x : X.ι → k) (hx : x ≠ 0) (hwt : ∀ i, x i ≠ 0 → X.wt i = μ)
    (hE : X.E.mulVec x = 0) : ∃ n : ℕ, μ = n ∧ (X.F ^ (n + 1)).mulVec x = 0 :=
  WeightModuleB.IsWt.exists_eq_natCast (qInt_ne_zero_of_not_isRoot hq) hwt hE hx

/-- **Complete reducibility.** When `q` is not a root of unity, every weight module is a direct
sum of modules `V_n`: there are inclusions `v j : V_{n j} ⟶ X` and projections
`u j : X ⟶ V_{n j}` with `v j ≫ u j = 𝟙`, `v i ≫ u j = 0` for `i ≠ j` and
`∑ j, u j ≫ v j = 𝟙`.  Since the endomorphisms of the `V_n` are the scalars and there are no
non-zero morphisms between different ones, the weight modules form a semisimple category with
simple objects `V_0, V_1, V_2, …`. -/
theorem exists_weylModule_decomposition (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (X : WeightModuleB q) :
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (u : ∀ j, X ⟶ weylModule q (n j))
      (v : ∀ j, weylModule q (n j) ⟶ X),
      (∀ j, v j ≫ u j = 𝟙 _) ∧ (∀ i j, i ≠ j → v i ≫ u j = 0) ∧ ∑ j, u j ≫ v j = 𝟙 X :=
  WeightModuleB.exists_weylModule_decomposition (qInt_ne_zero_of_not_isRoot hq) X

/-- When `q` is not a root of unity the modules `V_n` are simple: a monomorphism into `V_n` is
zero or an isomorphism. -/
theorem simple_weylModule (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (n : ℕ) :
    Simple (weylModule q n) := by
  have hid : ∀ m : ℕ, (𝟙 (weylModule q m)) ≠ 0 := by
    intro m h
    have h2 := congrFun (congrFun (congrArg Subtype.val h) (0 : Fin (m + 1))) (0 : Fin (m + 1))
    change (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k) 0 0 = (0 : k) at h2
    rw [Matrix.one_apply_eq] at h2
    exact one_ne_zero h2
  refine ⟨fun {Y} f hf => ⟨fun hiso h0 => ?_, fun hne => ?_⟩⟩
  · subst h0
    exact hid n (by rw [← IsIso.inv_hom_id (0 : Y ⟶ weylModule q n), Limits.comp_zero])
  · obtain ⟨J, _, m, u, v, hvu, -, hsum⟩ := exists_weylModule_decomposition hq Y
    have hex : ∃ j, v j ≫ f ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      calc f = (∑ j, u j ≫ v j) ≫ f := by rw [hsum, Category.id_comp]
        _ = 0 := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc, hall j, Limits.comp_zero]
    obtain ⟨j, hj⟩ := hex
    have hmn : m j = n := by
      by_contra hmn
      exact hj (hom_weylModule_eq_zero hmn
        (fun i hi _ => qInt_ne_zero_of_not_isRoot hq i (by omega))
        (fun i hi _ => qInt_ne_zero_of_not_isRoot hq i (by omega)) _)
    subst hmn
    obtain ⟨c, hc⟩ :=
      end_weylModule (m j) (qInt_ne_zero_of_not_isRoot hq (m j + 1) (by omega)) (v j ≫ f)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hj (by rw [hc, zero_smul])
    have hsplit : IsSplitEpi f :=
      IsSplitEpi.mk' ⟨c⁻¹ • v j, by
        rw [Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    exact isIso_of_mono_of_isSplitEpi f

/-- When `q` is not a root of unity, every simple weight module is isomorphic to one of the
modules `V_n`: these are all the irreducible modules on which `K` acts by integer powers of
`q`. -/
theorem exists_iso_weylModule_of_simple (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (X : WeightModuleB q)
    [Simple X] : ∃ n : ℕ, Nonempty (X ≅ weylModule q n) := by
  obtain ⟨J, _, n, u, v, hvu, -, hsum⟩ := exists_weylModule_decomposition hq X
  have hJ : Nonempty J := by
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact id_nonzero X hsum.symm
  obtain ⟨j⟩ := hJ
  have hmono : Mono (v j) := (SplitMono.mk (u j) (hvu j)).mono
  have hne : v j ≠ 0 := by
    intro h
    have h1 := hvu j
    rw [h, Limits.zero_comp] at h1
    have h2 := congrFun (congrFun (congrArg Subtype.val h1) (0 : Fin (n j + 1)))
      (0 : Fin (n j + 1))
    change (0 : k) = (1 : Matrix (Fin (n j + 1)) (Fin (n j + 1)) k) 0 0 at h2
    rw [Matrix.one_apply_eq] at h2
    exact zero_ne_one h2
  have hiso : IsIso (v j) := (Simple.mono_isIso_iff_nonzero (v j)).mpr hne
  exact ⟨n j, ⟨(asIso (v j)).symm⟩⟩

/-- **The Clebsch–Gordan rule.** When `q` is not a root of unity,
`V_i ⊗ V_j = ⨁_{l = 0}^{min(i, j)} V_{i + j - 2 l}`: inclusions `v l` of and projections `u l`
onto the summands, with the relations of a direct sum. -/
theorem exists_clebschGordan_decomposition (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (i j : ℕ) :
    ∃ (u : ∀ l : Fin (min i j + 1),
        weylModule q i ⊗ weylModule q j ⟶ weylModule q (i + j - 2 * (l : ℕ)))
      (v : ∀ l : Fin (min i j + 1),
        weylModule q (i + j - 2 * (l : ℕ)) ⟶ weylModule q i ⊗ weylModule q j),
      (∀ l, v l ≫ u l = 𝟙 _) ∧ (∀ l l', l ≠ l' → v l ≫ u l' = 0) ∧ ∑ l, u l ≫ v l = 𝟙 _ :=
  WeightModuleB.exists_clebschGordan_decomposition (qInt_ne_zero_of_not_isRoot hq) i j

/-- The weights determine the decomposition: in a decomposition of a weight module into modules
`V_n`, the number of summands `V_N` is the number of basis vectors of weight `N` minus the
number of basis vectors of weight `N + 2`. -/
theorem card_wt_eq_add_of_decomposition {X : WeightModuleB q} {J : Type} [Fintype J]
    [DecidableEq J] (n : J → ℕ) (u : ∀ j, X ⟶ weylModule q (n j))
    (v : ∀ j, weylModule q (n j) ⟶ X) (hvu : ∀ j, v j ≫ u j = 𝟙 _)
    (horth : ∀ i j, i ≠ j → v i ≫ u j = 0) (hsum : ∑ j, u j ≫ v j = 𝟙 X) (N : ℕ) :
    Fintype.card {i // X.wt i = (N : ℤ)} =
      Fintype.card {j // n j = N} + Fintype.card {i // X.wt i = (N : ℤ) + 2} :=
  WeightModuleB.card_wt_eq_add_of_decomposition n u v hvu horth hsum N

/-- Every weight module has a dual. -/
theorem exists_exactPairing (X : WeightModuleB q) :
    ∃ Y : WeightModuleB q, Nonempty (ExactPairing X Y) :=
  ⟨X.dual, ⟨WeightModuleB.exactPairing X⟩⟩

/-- When `q` is not a root of unity, `K` acts by `1` on a weight module with one basis vector:
the one-dimensional representation on which `K` acts by `-1` is not a weight module. -/
theorem K_eq_one_of_unique (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (X : WeightModuleB q) (i : X.ι)
    (hi : ∀ j, j = i) : X.K = 1 := by
  have hv : (q : k) - (q : k)⁻¹ ≠ 0 := by
    intro h0
    have hq0 : (q : k) ≠ 0 := q.ne_zero
    have h1 : (q : k) ^ 2 = 1 := by
      field_simp at h0
      linear_combination h0
    refine hq 2 (by norm_num) (Units.ext ?_)
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, h1, Units.val_one]
  have h := sum_qInt_wt X
  rw [Finset.sum_eq_single i (fun j _ hj => absurd (hi j) hj)
    (fun h => absurd (Finset.mem_univ i) h), QuantumGroup.qInt_eq_zero_iff q hv] at h
  have hw : X.wt i = 0 := by
    by_contra hne
    exact hq (2 * X.wt i) (by omega) h
  ext a b
  rw [WeightModuleB.K_apply, hi a, hi b, if_pos rfl, hw, zpow_zero, Units.val_one,
    Matrix.one_apply_eq]

/-- The relation `E F - F E = (K - K⁻¹) / (q - q⁻¹)` of the quantum group holds on every weight
module when `q ^ 2 ≠ 1`. -/
theorem comm_eq_inv_smul (hq : (q : k) ^ 2 ≠ 1) (X : WeightModuleB q) :
    X.E * X.F - X.F * X.E = ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (X.K - X.Kinv) := by
  have hd : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
    intro h
    refine hq ?_
    rw [pow_two]
    nth_rewrite 2 [sub_eq_zero.mp h]
    exact q.mul_inv
  rw [← sub_smul_comm X, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- At `q = 1` the law on the commutator is that of the Lie algebra `sl₂`: `E F - F E = H`,
where `H` acts on a basis vector of weight `n` by `n`. -/
theorem comm_one (X : WeightModuleB (1 : kˣ)) :
    X.E * X.F - X.F * X.E = Matrix.diagonal fun i => ((X.wt i : ℤ) : k) := by
  rw [X.comm]
  congr 1
  funext i
  have h : ((X.wt i).sign : k) * ((X.wt i).natAbs : k) = ((X.wt i : ℤ) : k) := by
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_natAbs]
  simpa [QuantumGroup.qInt] using h

/-- The Cartan datum of `sl₂`: one simple root, Cartan matrix `(2)`, symmetrizer `1`. -/
def sl2Datum : QuantumGroup.CartanDatum Unit where
  cartan _ _ := 2
  d _ := 1
  cartan_diag _ := rfl
  cartan_nonpos i j h := absurd (Subsingleton.elim i j) h
  d_pos _ := Nat.one_pos
  symm _ _ := rfl

/-- In the root lattice datum of `sl₂` the element `μ = m α` pairs with the simple root to
`(α | μ) = 2 m`, and the simple root is `1 α`. -/
theorem sl2Datum_pairing (μ : Unit →₀ ℤ) :
    (QuantumGroup.RootDatum.rootLattice sl2Datum).pairing () μ = 2 * μ () ∧
      (QuantumGroup.RootDatum.rootLattice sl2Datum).root () = Finsupp.single () 1 := by
  simp [QuantumGroup.RootDatum.rootLattice, sl2Datum, Finsupp.sum_fintype, mul_comm]

/-- Link with the quantum group by generators and relations: when `q ^ 2 ≠ 1`, the matrices of
a weight module define a representation of the algebra `QuantumGroup.Uq` of `sl₂`, in which the
generators `E`, `F` act by the matrices `E`, `F` and the generator `K_μ`, `μ = m α`, acts on a
basis vector of weight `n` by `q ^ (m n)`; so `K = K_α` acts by the matrix `K`. -/
theorem exists_uq_algHom (hq : (q : k) ^ 2 ≠ 1) (X : WeightModuleB q) :
    ∃ ρ : QuantumGroup.Uq k q (QuantumGroup.RootDatum.rootLattice sl2Datum) →ₐ[k]
        Matrix X.ι X.ι k,
      ρ (QuantumGroup.Uq.E k q _ ()) = X.E ∧ ρ (QuantumGroup.Uq.F k q _ ()) = X.F ∧
      ρ (QuantumGroup.Uq.K k q _ (Finsupp.single () 1)) = X.K ∧
      ∀ μ : Unit →₀ ℤ, ρ (QuantumGroup.Uq.K k q _ μ) =
        Matrix.diagonal fun i => ((q ^ (μ () * X.wt i) : kˣ) : k) := by
  have hd : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
    intro h
    refine hq ?_
    rw [pow_two]
    nth_rewrite 2 [sub_eq_zero.mp h]
    exact q.mul_inv
  have hp := fun μ => (sl2Datum_pairing μ).1
  have key : ∀ fK : (Unit →₀ ℤ) → Matrix X.ι X.ι k,
      (fK = fun μ => Matrix.diagonal fun i => ((q ^ (μ () * X.wt i) : kˣ) : k)) →
      ∃ ρ : QuantumGroup.Uq k q (QuantumGroup.RootDatum.rootLattice sl2Datum) →ₐ[k]
        Matrix X.ι X.ι k, ρ (QuantumGroup.Uq.E k q _ ()) = X.E ∧
        ρ (QuantumGroup.Uq.F k q _ ()) = X.F ∧ ∀ μ, ρ (QuantumGroup.Uq.K k q _ μ) = fK μ := by
    rintro fK rfl
    refine ⟨QuantumGroup.Uq.lift (fun _ => X.E) (fun _ => X.F)
      (fun μ => Matrix.diagonal fun i => ((q ^ (μ () * X.wt i) : kˣ) : k))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, QuantumGroup.Uq.lift_E .., QuantumGroup.Uq.lift_F ..,
      fun μ => QuantumGroup.Uq.lift_K ..⟩
    · simp
    · intro μ ν
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      simp [add_mul, zpow_add]
    · intro μ i
      ext a b
      rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, hp]
      by_cases h : X.E a b = 0
      · simp [h]
      · rw [X.E_wt a b h, smul_eq_mul, mul_add, zpow_add, Units.val_mul, mul_comm (μ ()) 2]
        ring
    · intro μ i
      ext a b
      rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, hp]
      by_cases h : X.F a b = 0
      · simp [h]
      · rw [X.F_wt a b h, smul_eq_mul, mul_sub, zpow_sub, Units.val_mul, mul_comm (μ ()) 2,
          zpow_neg]
        ring
    · intro i
      rw [X.comm]
      ext a b
      have hk := QuantumGroup.sub_inv_mul_qInt q (X.wt a)
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        have e1 : (QuantumGroup.RootDatum.rootLattice sl2Datum).root () () = 1 := by
          simp [QuantumGroup.RootDatum.rootLattice]
        have e2 : (-(QuantumGroup.RootDatum.rootLattice sl2Datum).root ()) () = -1 := by
          simp [QuantumGroup.RootDatum.rootLattice]
        have e3 : sl2Datum.d () = 1 := rfl
        rw [e1, e2, one_mul, neg_one_mul, ← hk, e3, pow_one, ← mul_assoc, inv_mul_cancel₀ hd,
          one_mul]
      · simp [Matrix.diagonal_apply_ne _ hab]
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨ρ, hE, hF, hK⟩ := key _ rfl
  refine ⟨ρ, hE, hF, ?_, hK⟩
  rw [hK]
  simp [WeightModuleB.K]

/-- The notion of the source back: when `q` is not a root of unity, a matrix representation of
the algebra `QuantumGroup.Uq` of `sl₂` in which the generator `K_μ`, `μ = m α`, acts on the
basis vector `i` by `q ^ (m wt i)` for integers `wt i` (a representation of type I in a basis
of eigenvectors of `K`) is a weight module with the same matrices of `E` and `F`. -/
theorem exists_of_uq_algHom (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) {ι : Type} [Fintype ι]
    [DecidableEq ι] (wt : ι → ℤ)
    (ρ : QuantumGroup.Uq k q (QuantumGroup.RootDatum.rootLattice sl2Datum) →ₐ[k] Matrix ι ι k)
    (hK : ∀ μ : Unit →₀ ℤ, ρ (QuantumGroup.Uq.K k q _ μ) =
      Matrix.diagonal fun i => ((q ^ (μ () * wt i) : kˣ) : k)) :
    ∃ (X : WeightModuleB q) (e : ι ≃ X.ι), (∀ i, X.wt (e i) = wt i) ∧
      (∀ i j, X.E (e i) (e j) = ρ (QuantumGroup.Uq.E k q _ ()) i j) ∧
      ∀ i j, X.F (e i) (e j) = ρ (QuantumGroup.Uq.F k q _ ()) i j := by
  have hd : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
    intro h
    refine hq 2 (by norm_num) (Units.ext ?_)
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, pow_two, Units.val_one]
    nth_rewrite 2 [sub_eq_zero.mp h]
    exact q.mul_inv
  have hp := fun μ => (sl2Datum_pairing μ).1
  have hroot := (sl2Datum_pairing 0).2
  have hK1 := hK (Finsupp.single () 1)
  have hK2 := hK (-Finsupp.single () 1)
  simp only [Finsupp.single_eq_same, one_mul, Finsupp.coe_neg, Pi.neg_apply, neg_mul] at hK1 hK2
  have hE := congrArg ρ (QuantumGroup.Uq.K_mul_E (k := k) (q := q)
    (R := QuantumGroup.RootDatum.rootLattice sl2Datum) (Finsupp.single () 1) ())
  have hF := congrArg ρ (QuantumGroup.Uq.K_mul_F (k := k) (q := q)
    (R := QuantumGroup.RootDatum.rootLattice sl2Datum) (Finsupp.single () 1) ())
  have hEF := congrArg ρ (QuantumGroup.Uq.E_mul_F_sub (k := k) (q := q)
    (R := QuantumGroup.RootDatum.rootLattice sl2Datum) ())
  rw [map_mul, map_smul, map_mul, hK1, hp] at hE hF
  rw [map_sub, map_mul, map_mul, map_smul, map_sub, hroot, hK1, hK2] at hEF
  refine ⟨⟨ι, wt, ρ (QuantumGroup.Uq.E k q _ ()), ρ (QuantumGroup.Uq.F k q _ ()), ?_, ?_, ?_⟩,
    Equiv.refl ι, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro i j hij
    have h := congrFun (congrFun hE i) j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at h
    simp only [Finsupp.single_eq_same, mul_one] at h
    have h2 : ((q ^ wt i : kˣ) : k) = ((q ^ (2 + wt j) : kˣ) : k) := by
      rw [zpow_add, Units.val_mul]
      apply mul_right_cancel₀ hij
      linear_combination h
    have h3 : q ^ (wt i - (wt j + 2)) = 1 := by
      rw [zpow_sub, Units.ext h2, add_comm, mul_inv_cancel]
    by_contra hne
    exact hq _ (sub_ne_zero.mpr hne) h3
  · intro i j hij
    have h := congrFun (congrFun hF i) j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at h
    simp only [Finsupp.single_eq_same, mul_one] at h
    have h2 : ((q ^ wt i : kˣ) : k) = ((q ^ (-2 + wt j) : kˣ) : k) := by
      rw [zpow_add, Units.val_mul]
      apply mul_right_cancel₀ hij
      linear_combination h
    have h3 : q ^ (wt i - (wt j - 2)) = 1 := by
      rw [zpow_sub, Units.ext h2, sub_eq_neg_add, mul_inv_cancel]
    by_contra hne
    exact hq _ (sub_ne_zero.mpr hne) h3
  · rw [hEF]
    ext a b
    have hk := QuantumGroup.sub_inv_mul_qInt q (wt a)
    have e3 : sl2Datum.d () = 1 := rfl
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [e3, pow_one, ← hk, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    · simp [Matrix.diagonal_apply_ne _ hab]

end QuantumSl2.WeightModuleB.Sanity
