/-
Proof of the classification of the prime modular categories of rank at most five.
-/
import Canon.TensorCat.LowRankClassification.Statements
import Canon.TensorCat.LowRankClassification.Proofs.FusionRules
import Canon.Lemmas.TensorCat.LowRank.Grothendieck
import Canon.Lemmas.LowRank.RulesDistinct

/-!
# Prime modular categories of rank at most five: the proof

`TensorCat.primeModular_rank_le_five_classification_proved` proves the statement
`TensorCat.primeModular_rank_le_five_classification` from three ingredients.

* The numbers of a modular category over `ℂ` are congruence data
  (`TensorCat.IsModular.exists_isCongruenceData`), those of a prime one are prime data
  (`TensorCat.IsPrimeModular.isPrimeData`), and the fusion rule of prime congruence data with two
  to five labels is one of twelve standard rules (`ModularData.IsCongruenceData.isStandardRule`).
* Each of the twelve categories of the list is a prime modular category of its rank
  (`Canon/TensorCat/LowRankClassification/Proofs/Entries.lean`,
  `Proofs/IntegerWeightModular.lean`), and its rule among the twelve is found from its invertible
  and its self-dual simple objects (`Proofs/FusionRules.lean`).
* Fusion categories with equivalent fusion rules are Grothendieck equivalent, and conversely
  (`TensorCat.isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv`,
  `TensorCat.IsGrothendieckEquivalent.fusionRuleEquiv`); the twelve rules are told apart by
  their numbers of labels, of invertible labels and of self-dual labels
  (`ModularData.FusionRuleEquiv.ruleSignature_eq`).
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory QuantumGroup Tilting

/-- Classification of the prime modular categories of rank at most `5`, up to Grothendieck
equivalence.

Route: the source gives no proof and cites Rowell, Stong and Wang for the rank at most `4` and
Bruillard, Ng, Rowell and Wang for the rank `5`; they find the possible fusion rules from the
Galois symmetry of the modular data and realise each by a quantum group. The numbers of a modular
category over `ℂ` are congruence data, `TensorCat.IsModular.exists_isCongruenceData`: the Verlinde
formula and the balancing equation are in `TensorCat.IsRibbon.isPremodularData`, Vafa's theorem is
`TensorCat.IsModular.exists_twistScalar_pow_eq_one`, and the Galois symmetry of de Boer, Goeree,
Coste and Gannon, with the action of the squares of the automorphisms on the twists due to Dong,
Lin and Ng, is `TensorCat.IsModular.exists_perm_sign_galois`, which rests on the congruence
subgroup theorem of Ng and Schauenburg, `TensorCat.IsModular.Gamma_le_ker_modularRep`. Primality
passes to the numbers by Müger's criterion for modular subcategories,
`TensorCat.IsPrimeModular.isPrimeData`. The fusion rule of prime congruence data with two to five
labels is one of twelve, `ModularData.IsCongruenceData.isStandardRule`: when all labels are
invertible by `ModularData.IsCongruenceData.fusionRuleEquiv_groupRule_of_pointed`; when some
label besides the unit is invertible and some label is not by
`ModularData.IsCongruenceData.fusionRuleEquiv_su2Rule_two`,
`ModularData.IsCongruenceData.false_of_card_eq_four_of_mixed` and
`ModularData.IsCongruenceData.fusionRuleEquiv_su2Rule_four_of_mixed`; when no label but the unit
is invertible by `ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_one`,
`ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_two`,
`ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_three` and
`ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_four_or_psu3FourRule`, by cases on the
cycles of a Galois permutation that moves the unit
(`ModularData.IsCongruenceData.exists_galois_one_ne_one`). The categories of quantum groups are
modular by `Tilting.isModular_quotient_negligible_proved`, in the form
`Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular`, and their subcategories of integer
weights by `Tilting.quantumGroupCategory.isModularSubcategory_integerWeight`; the ranks count the
weights of the Weyl alcove, `Tilting.quantumGroupCategory.rank_eq_ncard_alcove`; a modular
category of prime rank is prime by Müger's factorisation,
`TensorCat.IsModular.isPrimeModular_of_prime_rank`, and the three entries of rank `4` are prime by
`TensorCat.IsModular.isPrimeModular_of_rank_eq_four`; the pointed and the weakly integral entries
are found from Weyl's dimension formula, `Tilting.quantumGroupCategory.isPointed_iff` and
`Tilting.quantumGroupCategory.isWeaklyIntegral_iff`. Fusion categories with equivalent fusion rules
are Grothendieck equivalent, and conversely:
`TensorCat.isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv`,
`TensorCat.IsGrothendieckEquivalent.fusionRuleEquiv`; the twelve rules differ in their numbers of
labels, of invertible labels and of self-dual labels,
`ModularData.FusionRuleEquiv.ruleSignature_eq`.
Departures: the fusion rules of the twelve entries are not computed from the quantum groups; each
entry is a prime modular category of its rank, so its rule is one of the twelve, and its invertible
and its self-dual simple objects tell which (`Proofs/FusionRules.lean`). The orders of the twists
are not bounded by the Cauchy theorem and Frobenius–Schur indicators, as in the cited proofs, but
through the action of the Galois group on the rows of `S / D` and on the twists `θ / γ`. -/
theorem primeModular_rank_le_five_classification_proved :
    let A : ∀ n : ℕ, CartanDatum (Fin n) := fun n =>
      ⟨CartanMatrix.A n, fun _ => 1, congrFun (CartanMatrix.A_diag n),
        CartanMatrix.A_apply_le_zero_of_ne n, fun _ => Nat.one_pos,
        fun i j => congrArg _ ((CartanMatrix.A_isSymm n).apply i j).symm⟩
    let D : CartanDatum (Fin 4) :=
      ⟨CartanMatrix.D 4, fun _ => 1, CartanMatrix.D_diag 4, CartanMatrix.D_off_diag_nonpos 4,
        fun _ => Nat.one_pos, fun i j => congrArg _ ((CartanMatrix.D_isSymm 4).apply i j).symm⟩
    let G : ∀ {n : ℕ}, CartanDatum (Fin n) → ℕ → Type 1 := fun C k =>
      quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)
    let H : ∀ {n : ℕ}, CartanDatum (Fin n) → ℕ → Type 1 := fun C k =>
      (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index)).FullSubcategory
    (∀ (𝒞 : Type u) [Category.{v} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalCategory 𝒞],
      let L : Fin 12 → Prop :=
        ![IsGrothendieckEquivalent 𝒞 (H (A 1) 3),
          IsGrothendieckEquivalent 𝒞 (G (A 1) 1),
          IsGrothendieckEquivalent 𝒞 (G (A 2) 1),
          IsGrothendieckEquivalent 𝒞 (G (A 1) 2),
          IsGrothendieckEquivalent 𝒞 (H (A 1) 5),
          IsGrothendieckEquivalent 𝒞 (G (A 3) 1),
          IsGrothendieckEquivalent 𝒞 (G D 1),
          IsGrothendieckEquivalent 𝒞 (H (A 1) 7),
          IsGrothendieckEquivalent 𝒞 (G (A 4) 1),
          IsGrothendieckEquivalent 𝒞 (G (A 1) 4),
          IsGrothendieckEquivalent 𝒞 (H (A 1) 9),
          IsGrothendieckEquivalent 𝒞 (H (A 2) 4)]
      (∀ i j, L i → L j → i = j) ∧
      ∀ [BraidedCategory 𝒞] [RightRigidCategory 𝒞] (θ : 𝟭 𝒞 ≅ 𝟭 𝒞),
        IsPrimeModular ℂ θ → 2 ≤ rank 𝒞 → rank 𝒞 ≤ 5 → ∃! i, L i) ∧
    let M : ∀ {n : ℕ}, CartanDatum (Fin n) → ℕ → ℕ → Prop := fun C k r =>
      ∃ (_ : BraidedCategory (G C k)) (_ : RightRigidCategory (G C k))
        (θ : 𝟭 (G C k) ≅ 𝟭 (G C k)),
        quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) θ ∧ IsPrimeModular ℂ θ ∧
          rank (G C k) = r
    let M' : ∀ {n : ℕ}, CartanDatum (Fin n) → ℕ → ℕ → Prop := fun C k r =>
      ∃ (_ : BraidedCategory (G C k)) (_ : RightRigidCategory (H C k))
        (θ : 𝟭 (G C k) ≅ 𝟭 (G C k)),
        quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) θ ∧
        IsPrimeModular ℂ
          (restrictTwist (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index))
            θ) ∧
        rank (H C k) = r
    M' (A 1) 3 2 ∧ M (A 1) 1 2 ∧ IsPointed (G (A 1) 1) ∧
    M (A 2) 1 3 ∧ IsPointed (G (A 2) 1) ∧ M (A 1) 2 3 ∧
    IsWeaklyIntegral ℂ (G (A 1) 2) ∧ M' (A 1) 5 3 ∧
    M (A 3) 1 4 ∧ IsPointed (G (A 3) 1) ∧ M D 1 4 ∧ IsPointed (G D 1) ∧
    M' (A 1) 7 4 ∧
    M (A 4) 1 5 ∧ IsPointed (G (A 4) 1) ∧ M (A 1) 4 5 ∧
    IsWeaklyIntegral ℂ (G (A 1) 4) ∧ M' (A 1) 9 5 ∧ M' (A 2) 4 5 := by
  intro A D G H
  -- each entry is a fusion category with its standard rule
  have e0 : IsFusion ℂ (H (A 1) 3) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (H (A 1) 3) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.psu2Rule 1) :=
    quantumGroupCategory.integerWeight.fusionRuleEquiv_typeA_one_levelRMatrixRoot_three
  have e1 : IsFusion ℂ (G (A 1) 1) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (G (A 1) 1) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.groupRule (ZMod 2)) :=
    quantumGroupCategory.fusionRuleEquiv_typeA_one_levelRMatrixRoot_one
  have e2 : IsFusion ℂ (G (A 2) 1) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (G (A 2) 1) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.groupRule (ZMod 3)) :=
    quantumGroupCategory.fusionRuleEquiv_typeA_two_levelRMatrixRoot_one
  have e3 : IsFusion ℂ (G (A 1) 2) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (G (A 1) 2) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.su2Rule 2) :=
    quantumGroupCategory.fusionRuleEquiv_typeA_one_levelRMatrixRoot_two
  have e4 : IsFusion ℂ (H (A 1) 5) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (H (A 1) 5) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.psu2Rule 2) :=
    quantumGroupCategory.integerWeight.fusionRuleEquiv_typeA_one_levelRMatrixRoot_five
  have e5 : IsFusion ℂ (G (A 3) 1) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (G (A 3) 1) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.groupRule (ZMod 4)) :=
    quantumGroupCategory.fusionRuleEquiv_typeA_three_levelRMatrixRoot_one
  have e6 : IsFusion ℂ (G D 1) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (G D 1) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.groupRule (ZMod 2 × ZMod 2)) :=
    quantumGroupCategory.fusionRuleEquiv_typeD4_levelRMatrixRoot_one
  have e7 : IsFusion ℂ (H (A 1) 7) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (H (A 1) 7) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.psu2Rule 3) :=
    quantumGroupCategory.integerWeight.fusionRuleEquiv_typeA_one_levelRMatrixRoot_seven
  have e8 : IsFusion ℂ (G (A 4) 1) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (G (A 4) 1) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.groupRule (ZMod 5)) :=
    quantumGroupCategory.fusionRuleEquiv_typeA_four_levelRMatrixRoot_one
  have e9 : IsFusion ℂ (G (A 1) 4) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (G (A 1) 4) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.su2Rule 4) :=
    quantumGroupCategory.fusionRuleEquiv_typeA_one_levelRMatrixRoot_four
  have e10 : IsFusion ℂ (H (A 1) 9) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (H (A 1) 9) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.psu2Rule 4) :=
    quantumGroupCategory.integerWeight.fusionRuleEquiv_typeA_one_levelRMatrixRoot_nine
  have e11 : IsFusion ℂ (H (A 2) 4) ∧ ModularData.FusionRuleEquiv
      (fun x y z : SimpleClass (H (A 2) 4) => fusionCoeff ℂ x.out y.out z.out)
      (ModularData.psu3FourRule) :=
    quantumGroupCategory.integerWeight.fusionRuleEquiv_typeA_two_levelRMatrixRoot_four
  refine ⟨fun 𝒞 _ _ _ _ => ?_, ?_⟩
  · intro L
    -- the signatures of the rules of the twelve entries: numbers of labels, of invertible
    -- labels and of self-dual labels
    let sig : Fin 12 → ℕ × ℕ × ℕ :=
      ![(2, 1, 2), (2, 2, 2), (3, 3, 1), (3, 2, 3), (3, 1, 3), (4, 4, 2), (4, 4, 4), (4, 1, 4),
        (5, 5, 1), (5, 2, 5), (5, 1, 5), (5, 1, 3)]
    have hsig : Function.Injective sig := by decide
    -- a category equivalent to the `i`-th entry is equivalent to a fusion category whose rule
    -- has the `i`-th signature
    have hT : ∀ i, L i → ∃ (E : Type 1) (_ : Category.{0} E) (_ : Preadditive E)
        (_ : Linear ℂ E) (_ : MonoidalCategory E) (_ : IsFusion ℂ E) (J : Type)
        (_ : Fintype J) (_ : DecidableEq J) (R : J → J → J → ℕ),
        IsGrothendieckEquivalent 𝒞 E ∧
          ModularData.FusionRuleEquiv
            (fun x y z : SimpleClass E => fusionCoeff ℂ x.out y.out z.out) R ∧
          ModularData.ruleSignature R = sig i := by
      intro i
      fin_cases i
      · exact fun h => ⟨_, _, _, _, _, e0.1, _, _, _, _, h, e0.2,
          ModularData.ruleSignature_psu2Rule_one⟩
      · exact fun h => ⟨_, _, _, _, _, e1.1, _, _, _, _, h, e1.2,
          ModularData.ruleSignature_groupRule_zmod_two⟩
      · exact fun h => ⟨_, _, _, _, _, e2.1, _, _, _, _, h, e2.2,
          ModularData.ruleSignature_groupRule_zmod_three⟩
      · exact fun h => ⟨_, _, _, _, _, e3.1, _, _, _, _, h, e3.2,
          ModularData.ruleSignature_su2Rule_two⟩
      · exact fun h => ⟨_, _, _, _, _, e4.1, _, _, _, _, h, e4.2,
          ModularData.ruleSignature_psu2Rule_two⟩
      · exact fun h => ⟨_, _, _, _, _, e5.1, _, _, _, _, h, e5.2,
          ModularData.ruleSignature_groupRule_zmod_four⟩
      · exact fun h => ⟨_, _, _, _, _, e6.1, _, _, _, _, h, e6.2,
          ModularData.ruleSignature_groupRule_zmod_two_prod⟩
      · exact fun h => ⟨_, _, _, _, _, e7.1, _, _, _, _, h, e7.2,
          ModularData.ruleSignature_psu2Rule_three⟩
      · exact fun h => ⟨_, _, _, _, _, e8.1, _, _, _, _, h, e8.2,
          ModularData.ruleSignature_groupRule_zmod_five⟩
      · exact fun h => ⟨_, _, _, _, _, e9.1, _, _, _, _, h, e9.2,
          ModularData.ruleSignature_su2Rule_four⟩
      · exact fun h => ⟨_, _, _, _, _, e10.1, _, _, _, _, h, e10.2,
          ModularData.ruleSignature_psu2Rule_four⟩
      · exact fun h => ⟨_, _, _, _, _, e11.1, _, _, _, _, h, e11.2,
          ModularData.ruleSignature_psu3FourRule⟩
    -- Grothendieck equivalent fusion categories have equivalent rules, of equal signatures
    have hU : ∀ i j, L i → L j → i = j := by
      intro i j hi hj
      obtain ⟨E, _, _, _, _, _, J, _, _, R, hE, hR, hs⟩ := hT i hi
      obtain ⟨E', _, _, _, _, _, J', _, _, R', hE', hR', hs'⟩ := hT j hj
      have h1 : IsGrothendieckEquivalent E E' := hE.symm.trans hE'
      have h2 := (hR.symm.trans ((h1.fusionRuleEquiv ℂ).trans hR')).ruleSignature_eq
      exact hsig (hs.symm.trans (h2.trans hs'))
    refine ⟨hU, ?_⟩
    intro _ _ θ hθ h2 h5
    -- the rule of a prime modular category of rank `2` to `5` is standard, hence that of an
    -- entry
    have hF : IsFusion ℂ 𝒞 := hθ.1.1.1
    have hN := hθ.isStandardRule h2 h5
    have hex : ∃ i, L i := by
      have := e0.1; have := e1.1; have := e2.1; have := e3.1; have := e4.1; have := e5.1
      have := e6.1; have := e7.1; have := e8.1; have := e9.1; have := e10.1; have := e11.1
      rcases hN with h | h | h | h | h | h | h | h | h | h | h | h
      · exact ⟨0, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e0.2⟩
      · exact ⟨1, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e1.2⟩
      · exact ⟨2, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e2.2⟩
      · exact ⟨3, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e3.2⟩
      · exact ⟨4, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e4.2⟩
      · exact ⟨5, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e5.2⟩
      · exact ⟨6, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e6.2⟩
      · exact ⟨7, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e7.2⟩
      · exact ⟨8, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e8.2⟩
      · exact ⟨9, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e9.2⟩
      · exact ⟨10, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e10.2⟩
      · exact ⟨11, isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv ℂ h e11.2⟩
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hi, fun j hj => hU j i hj hi⟩
  · exact ⟨quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one 3 (by decide)
        (by norm_num),
      quantumGroupCategory.exists_isPrimeModular_typeA_one_levelRMatrixRoot (k := 1) Nat.prime_two,
      quantumGroupCategory.isPointed_typeA_levelRMatrixRoot_one le_rfl (by norm_num),
      quantumGroupCategory.exists_isPrimeModular_typeA_levelRMatrixRoot_one (n := 2) (by norm_num)
        Nat.prime_three,
      quantumGroupCategory.isPointed_typeA_levelRMatrixRoot_one (by norm_num) (by norm_num),
      quantumGroupCategory.exists_isPrimeModular_typeA_one_levelRMatrixRoot (k := 2)
        Nat.prime_three,
      quantumGroupCategory.isWeaklyIntegral_typeA_one_levelRMatrixRoot (Or.inl rfl),
      quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one 5 (by decide)
        (by norm_num),
      quantumGroupCategory.exists_isPrimeModular_typeA_three_levelRMatrixRoot_one,
      quantumGroupCategory.isPointed_typeA_levelRMatrixRoot_one (by norm_num) (by norm_num),
      quantumGroupCategory.exists_isPrimeModular_typeD4_levelRMatrixRoot_one,
      quantumGroupCategory.isPointed_typeD4_levelRMatrixRoot_one,
      quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one_seven,
      quantumGroupCategory.exists_isPrimeModular_typeA_levelRMatrixRoot_one (n := 4) (by norm_num)
        Nat.prime_five,
      quantumGroupCategory.isPointed_typeA_levelRMatrixRoot_one (by norm_num) le_rfl,
      quantumGroupCategory.exists_isPrimeModular_typeA_one_levelRMatrixRoot (k := 4)
        Nat.prime_five,
      quantumGroupCategory.isWeaklyIntegral_typeA_one_levelRMatrixRoot (Or.inr rfl),
      quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one 9 (by decide)
        (by norm_num),
      quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_two_four⟩

end TensorCat
