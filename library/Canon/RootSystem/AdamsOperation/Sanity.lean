/-
Tests for Adams operations and their expansions in Weyl characters.
-/
import Canon.RootSystem.AdamsOperation
import Canon.QuantumGroup.WeylCharacter.Sanity
import Canon.QuantumInvariant.WeightForm.Sanity
import Canon.Lemmas.RootSystem.AdamsExpansion
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.WeylMultiplicity

/-!
# Tests for `Canon.RootSystem.AdamsOperation`

* The operation sends `e^ν` to `e^(m ν)`, is the identity for `m = 1`, sends an element to its
  augmentation for `m = 0`, and composes by multiplication of the indices.
* For `sl₂`: `ψ_2 V_1 = V_2 - V_0` and `ψ_3 V_1 = V_3 - V_1`, and no other family is an
  expansion; a family on a weight that is not dominant is not one, although the characters agree.
* For `sl₃`: `ψ_2` of the vector representation is `V(2,0) - V(0,1)`; the operation evaluates
  characters at powers of points of the torus; in finite type an expansion exists.
* In finite type an expansion is unique; for `m = 1` it is the weight itself; outside finite type,
  and for a weight that is not dominant, there is none.
-/

namespace QuantumGroup

namespace AdamsOperationSanity

open CartanDatum AddMonoidAlgebra

section Operation

variable {P : Type*} [AddCommMonoid P]

/-- The operation sends `a e^ν` to `a e^(m ν)`. -/
theorem adamsOperation_single (m : ℕ) (ν : P) (a : ℤ) :
    adamsOperation m (single ν a) = single (m • ν) a := by
  simp [adamsOperation]

/-- The first Adams operation is the identity. -/
theorem adamsOperation_one (χ : AddMonoidAlgebra ℤ P) : adamsOperation 1 χ = χ := by
  induction χ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg]
  | single ν a => rw [adamsOperation_single, one_smul]

/-- The operations compose by multiplication of their indices. -/
theorem adamsOperation_comp (m n : ℕ) (χ : AddMonoidAlgebra ℤ P) :
    adamsOperation m (adamsOperation n χ) = adamsOperation (m * n) χ := by
  induction χ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single ν a => rw [adamsOperation_single, adamsOperation_single, adamsOperation_single,
      ← mul_smul]

/-- The operation with `m = 0` sends `a e^ν` to `a e^0`. -/
theorem adamsOperation_zero_single (ν : P) (a : ℤ) :
    adamsOperation 0 (single ν a) = single 0 a := by
  rw [adamsOperation_single, zero_smul]

/-- The operation is not the multiplication by `m`, nor the `m`-th power: on `2 e^1` in `ℤ[ℕ]` the
second operation gives `2 e^2`. -/
theorem adamsOperation_two_nat :
    adamsOperation 2 (single (1 : ℕ) (2 : ℤ)) = single 2 2 ∧
      adamsOperation 2 (single (1 : ℕ) (2 : ℤ)) ≠ single (1 : ℕ) (2 : ℤ) ^ 2 ∧
        adamsOperation 2 (single (1 : ℕ) (2 : ℤ)) ≠ (2 : ℤ) • single (1 : ℕ) (2 : ℤ) := by
  refine ⟨by rw [adamsOperation_single]; rfl, ?_, ?_⟩
  · rw [adamsOperation_single, single_pow]
    intro h
    have := congrArg (fun f : AddMonoidAlgebra ℤ ℕ => f.coeff 2) h
    simp at this
  · rw [adamsOperation_single]
    intro h
    have := congrArg (fun f : AddMonoidAlgebra ℤ ℕ => f.coeff 2) h
    simp at this

/-- On values: the operation evaluates the `m`-th power of a point of the torus. -/
theorem lift_adamsOperation {K : Type*} [CommRing K]
    (m : ℕ) (y : Multiplicative P →* K) (χ : AddMonoidAlgebra ℤ P) :
    AddMonoidAlgebra.lift ℤ K P y (adamsOperation m χ) = AddMonoidAlgebra.lift ℤ K P (y ^ m) χ := by
  induction χ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single ν a => rw [adamsOperation_single, lift_single, lift_single, MonoidHom.pow_apply, ← map_pow, ofAdd_nsmul]

end Operation

section Unique

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- In finite type an expansion is unique. -/
theorem isAdamsExpansion_unique {m : ℕ} {x : I → ℤ} {c c' : (I → ℤ) →₀ ℤ}
    (h : C.IsAdamsExpansion m x c) (h' : C.IsAdamsExpansion m x c') : c = c' := by
  classical
  obtain ⟨hC, -, hd, he⟩ := h
  obtain ⟨-, -, hd', he'⟩ := h'
  ext z
  by_cases hz : z ∈ c.support ∪ c'.support
  · have hsum : ∀ e : (I → ℤ) →₀ ℤ, e.support ⊆ c.support ∪ c'.support →
        (e.sum fun μ a => a • C.weylCharacter μ) =
          ∑ μ ∈ c.support ∪ c'.support, e μ • C.weylCharacter μ := fun e hs =>
      Finsupp.sum_of_support_subset e hs _ fun μ _ => zero_smul ℤ _
    have heq := he.symm.trans he'
    rw [hsum c Finset.subset_union_left, hsum c' Finset.subset_union_right] at heq
    have hdom : ∀ μ ∈ c.support ∪ c'.support, C.IsDominant μ := fun μ hμ =>
      (Finset.mem_union.1 hμ).elim (hd μ) (hd' μ)
    have h0 := IsFiniteType.eq_zero_of_sum_smul_weylCharacter_eq_zero hC _ hdom (fun μ => c μ - c' μ)
      (by simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]) hz
    exact sub_eq_zero.1 h0
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hz
    rw [hz.1, hz.2]

/-- The first Adams operation of a simple module is that module. -/
theorem isAdamsExpansion_one (hC : C.IsFiniteType) {x : I → ℤ} (hx : C.IsDominant x) :
    C.IsAdamsExpansion 1 x (Finsupp.single x 1) := by
  classical
  refine ⟨hC, hx, fun μ hμ => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hμ)]; exact hx
  · rw [adamsOperation_one, Finsupp.sum_single_index (by simp), one_smul]

/-- There is no expansion for a weight that is not dominant. -/
theorem not_isAdamsExpansion_of_not_isDominant {m : ℕ} {x : I → ℤ} (hx : ¬ C.IsDominant x)
    (c : (I → ℤ) →₀ ℤ) : ¬ C.IsAdamsExpansion m x c :=
  fun h => hx h.2.1

/-- There is no expansion for a datum that is not of finite type. -/
theorem not_isAdamsExpansion_of_not_isFiniteType (hC : ¬ C.IsFiniteType) {m : ℕ} (x : I → ℤ)
    (c : (I → ℤ) →₀ ℤ) : ¬ C.IsAdamsExpansion m x c :=
  fun h => hC h.1

/-- In finite type every dominant weight has an expansion for every index. -/
theorem exists_isAdamsExpansion (hC : C.IsFiniteType) (m : ℕ) {x : I → ℤ} (hx : C.IsDominant x) :
    ∃ c, C.IsAdamsExpansion m x c := by
  obtain ⟨c, ⟨hc, hcE⟩, -⟩ := hC.existsUnique_mapDomain_nsmul_weylCharacter_eq_sum m x
  exact ⟨c, hC, hx, hc, hcE⟩

end Unique

/-! ### `sl₂` -/

/-- The weight `k ϖ` of `sl₂`. -/
private abbrev wt (k : ℤ) : Fin 1 → ℤ := fun _ => k

/-- For `sl₂` the character of `k ϖ`, `k ≥ 0`, is `∑ j ≤ k, e^((k - 2j) ϖ)`. -/
theorem weylCharacter_wt (k : ℕ) : (typeA 1).weylCharacter (wt k) =
    ∑ j ∈ Finset.range (k + 1), single (wt ((k : ℤ) - 2 * j)) (1 : ℤ) := by
  rw [WeylCharacterSanity.weylCharacter_of_unique (typeA 1) (wt k) k rfl]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext i
  simp [wt, simpleRoot, Subsingleton.elim (default : Fin 1) i, (typeA 1).cartan_diag]
  ring

/-- A multiple of the weight `k ϖ` is `(m k) ϖ`. -/
theorem nsmul_wt (m : ℕ) (k : ℤ) : m • wt k = wt (m * k) := by
  funext i
  simp [wt]

/-- The second Adams operation of the standard module of `sl₂` is `V_2 - V_0`. -/
theorem isAdamsExpansion_two_typeA1 :
    (typeA 1).IsAdamsExpansion 2 (wt 1) (Finsupp.single (wt 2) 1 + Finsupp.single (wt 0) (-1)) := by
  classical
  refine ⟨WeightFormSanity.isSimple_typeA1.1, fun _ => zero_le_one, fun μ hμ => ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hμ) with h | h <;>
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)] <;>
      intro i <;> simp [wt]
  · rw [Finsupp.sum_add_index' (h := fun μ a => a • (typeA 1).weylCharacter μ)
        (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have h1 := weylCharacter_wt 1
    have h2 := weylCharacter_wt 2
    have h0 := weylCharacter_wt 0
    norm_num [Finset.sum_range_succ] at h0 h1 h2
    rw [h0, h1, h2, map_add, adamsOperation_single, adamsOperation_single, nsmul_wt, nsmul_wt]
    norm_num
    abel

/-- The third Adams operation of the standard module of `sl₂` is `V_3 - V_1`. -/
theorem isAdamsExpansion_three_typeA1 :
    (typeA 1).IsAdamsExpansion 3 (wt 1) (Finsupp.single (wt 3) 1 + Finsupp.single (wt 1) (-1)) := by
  classical
  refine ⟨WeightFormSanity.isSimple_typeA1.1, fun _ => zero_le_one, fun μ hμ => ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hμ) with h | h <;>
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)] <;>
      intro i <;> simp [wt]
  · rw [Finsupp.sum_add_index' (h := fun μ a => a • (typeA 1).weylCharacter μ)
        (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have h1 := weylCharacter_wt 1
    have h3 := weylCharacter_wt 3
    norm_num [Finset.sum_range_succ] at h1 h3
    rw [h1, h3, map_add, adamsOperation_single, adamsOperation_single, nsmul_wt, nsmul_wt]
    norm_num
    abel

/-- The tensor square is not the Adams operation: `V_2 + V_0` is not an expansion. -/
theorem not_isAdamsExpansion_square_typeA1 :
    ¬ (typeA 1).IsAdamsExpansion 2 (wt 1)
      (Finsupp.single (wt 2) 1 + Finsupp.single (wt 0) 1) := by
  classical
  intro h
  have h' := DFunLike.congr_fun (isAdamsExpansion_unique h isAdamsExpansion_two_typeA1) (wt 0)
  have hne : wt 0 ≠ wt 2 := fun e => by simpa [wt] using congrFun e 0
  simp [hne] at h'

/-- The coefficients sit on dominant weights: as `χ_(-ϖ) = 0`, the family `1` at `0` and at
`-ϖ` has the combination of characters `ψ_1 χ_0`, but it is not an expansion. -/
theorem not_isAdamsExpansion_wall :
    ¬ (typeA 1).IsAdamsExpansion 1 (fun _ => 0)
      (Finsupp.single (fun _ => 0) 1 + Finsupp.single (fun _ => -1) 1) := by
  classical
  intro h
  have hne : (fun _ : Fin 1 => (-1 : ℤ)) ≠ fun _ => 0 := fun e => by simpa using congrFun e 0
  have := h.2.2.1 (fun _ => -1) (by simp [hne]) 0
  simp at this

/-- There is no expansion of `-ϖ`, although its character is zero and so is the empty
combination. -/
theorem not_isAdamsExpansion_neg :
    ¬ (typeA 1).IsAdamsExpansion 2 (fun _ => -1) 0 := by
  intro h
  have := h.2.1 0
  simp at this

/-! ### `sl₃` -/

/-- `sl₃`: the second operation of the vector representation is `V(2,0) - V(0,1)`. -/
theorem isAdamsExpansion_two_typeA2 :
    (typeA 2).IsAdamsExpansion 2 ![1, 0] (Finsupp.single ![2, 0] 1 + Finsupp.single ![0, 1] (-1)) := by
  classical
  have hC := typeA2_isFiniteType_and_isIndecomposable.1
  refine ⟨hC, fun i => by fin_cases i <;> simp, fun μ hμ => ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hμ) with h | h <;>
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)] <;>
      intro i <;> fin_cases i <;> simp
  · rw [Finsupp.sum_add_index' (h := fun μ a => a • (typeA 2).weylCharacter μ)
        (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have h1 : (typeA 2).weylCharacter ![1, 0] = _ :=
      WeylCharacterSanity.weylCharacter_typeA2_fundamental (typeA 2) (by decide)
    have h01 : (typeA 2).weylCharacter ![0, 1] = _ := (typeA 2).weylCharacter_fundamental_dual_of_typeA2 (by decide)
    have hρ := (WeylCharacterSanity.weylAlternant_rho_ne_zero_of_isFiniteType hC).2
    have h20 : (typeA 2).weylCharacter ![2, 0] =
        single ![2, 0] 1 + single ![0, 1] 1 + single ![-2, 2] 1 + single ![1, -1] 1 +
          single ![-1, 0] 1 + single ![0, -2] 1 := by
      refine WeylCharacterSanity.weylCharacter_eq_of_mul_eq _ hρ ?_
      have ha := fun x => (WeylCharacterSanity.weylAlternant_typeA2 (typeA 2) (by decide) x).2
      rw [ha, ha]
      simp only [CartanDatum.rho, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [mul_add, sub_mul, add_mul, single_mul_single, Matrix.cons_add_cons, Matrix.empty_add_empty, mul_one]
      norm_num
      abel
    rw [h1, h01, h20]
    simp only [map_add, adamsOperation_single, Matrix.smul_cons, Matrix.smul_empty]
    norm_num
    abel

end AdamsOperationSanity

end QuantumGroup
