import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.WeightBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterExpansion
import Canon.Other.Proofs.QuantumGroup.Hopf
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Characters of tensor products

Off roots of unity the character of a finite-dimensional module of type 1 is a non-negative
combination of Weyl characters, and the character of a tensor product is the product of the
characters. So the multiplicities in products of Weyl characters are not negative: they count the
simple factors of tensor products of simple modules.

## Main results

* `Canon.QuantumGroup.exists_formalCharacter_eq_sum`
* `Canon.QuantumGroup.TensorModule.formalCharacter_eq_mul`
* `Canon.CartanDatum.IsFiniteType.formalCharacter_tensor_dominantModule`
* `Canon.CartanDatum.IsFiniteType.tensorMultiplicity_nonneg`
-/

noncomputable section

open TensorProduct Finsupp

namespace Canon.QuantumGroup

universe u w v

variable {I : Type u} {D : CartanDatum I} {k : Type w} [Field k] {q : kˣ}

/-- An isomorphism of modules preserves the formal character. -/
lemma formalCharacter_congr {V : Type*} [AddCommGroup V] [Module k V]
    [Module (QuantumGroup D.rootLattice q) V] [IsScalarTower k (QuantumGroup D.rootLattice q) V]
    {W : Type*} [AddCommGroup W] [Module k W] [Module (QuantumGroup D.rootLattice q) W]
    [IsScalarTower k (QuantumGroup D.rootLattice q) W]
    (e : V ≃ₗ[QuantumGroup D.rootLattice q] W) :
    formalCharacter D q V = formalCharacter D q W := by
  refine finsum_congr fun μ => ?_
  have h : (weightSpace D q V μ).map (e.restrictScalars k).toLinearMap = weightSpace D q W μ := by
    refine le_antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨x, hx, rfl⟩ := hy
      exact smul_mem_weightSpace_map e.toLinearMap hx
    · exact ⟨e.symm y, smul_mem_weightSpace_map e.symm.toLinearMap hy, e.apply_symm_apply y⟩
  rw [← h, LinearEquiv.finrank_map_eq]

/-- Off roots of unity the character of a finite-dimensional module of type 1 is a combination,
with non-negative coefficients, of the characters of dominant weights. -/
theorem exists_formalCharacter_eq_sum (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (V : Type v) [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
    [IsScalarTower k (QuantumGroup D.rootLattice q) V] [FiniteDimensional k V]
    (hV : IsTypeOne D q V) :
    ∃ c : (I → ℤ) →₀ ℤ, 0 ≤ c ∧ (∀ κ ∈ c.support, D.weightLattice.IsDominant κ) ∧
      formalCharacter D q V = c.sum fun κ n => n • D.weylCharacter κ := by
  classical
  have := hD.1
  induction hn : Module.finrank k V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  subst hn
  rcases subsingleton_or_nontrivial V with hs | hs
  · refine ⟨0, le_rfl, by simp, ?_⟩
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ => ?_)
    rw [formalCharacter_coeff _ hq, Module.finrank_zero_of_subsingleton]
    simp
  obtain ⟨μ, v, hv⟩ := exists_singular hq hD hV
  set S := Submodule.span (QuantumGroup D.rootLattice q) {v} with hS
  have : FiniteDimensional k S := FiniteDimensional.finiteDimensional_submodule
    (S.restrictScalars k)
  have : FiniteDimensional k (V ⧸ S) :=
    Module.Finite.of_surjective (S.mkQ.restrictScalars k) S.mkQ_surjective
  let v' : S := ⟨v, Submodule.mem_span_singleton_self v⟩
  have hv' : IsHighestWeightVector D q S μ v' :=
    ⟨fun e => hv.1 (congrArg Subtype.val e), (weightSpace_submodule S).2 hv.2.1,
      fun i => Subtype.ext (hv.2.2 i)⟩
  have hgen : Submodule.span (QuantumGroup D.rootLattice q) {v'} = ⊤ :=
    Submodule.map_injective_of_injective S.injective_subtype
      (by rw [Submodule.map_span, Submodule.map_subtype_top, Set.image_singleton]; exact hS.symm)
  have : IsSimpleModule (QuantumGroup D.rootLattice q) S :=
    isSimpleModule_of_generated hv'.2.1 hv'.2.2 hgen hD hq hv'.1
  have hμ : D.weightLattice.IsDominant μ := isDominant_of_singular hq hv
  obtain ⟨e⟩ := nonempty_equiv_dominantModule hq hD hv'
  have hcharS : formalCharacter D q S = D.weylCharacter μ := by
    rw [formalCharacter_congr e]
    exact (isWeylCharacter_dominantModule hD hq hμ).weylCharacter_eq.symm
  have hlt : Module.finrank k (V ⧸ S) < Module.finrank k V := by
    have h := (S.restrictScalars k).finrank_quotient_add_finrank
    have hpos : 0 < Module.finrank k (S.restrictScalars k) :=
      have : Nontrivial (S.restrictScalars k) := ⟨⟨v', 0, hv'.1⟩⟩
      Module.finrank_pos
    have hQ : Module.finrank k (V ⧸ S) = Module.finrank k (V ⧸ S.restrictScalars k) :=
      (Submodule.Quotient.restrictScalarsEquiv k S).finrank_eq.symm
    omega
  obtain ⟨c, hc0, hc, he⟩ := ih _ hlt (V ⧸ S) (hV.of_surjective S.mkQ S.mkQ_surjective) rfl
  refine ⟨c + single μ 1, add_nonneg hc0 (single_nonneg.2 zero_le_one), fun κ hκ => ?_, ?_⟩
  · rcases Finset.mem_union.1 (support_add hκ) with h | h
    · exact hc κ h
    · rwa [Finset.mem_singleton.1 (support_single_subset h)]
  · rw [sum_add_index' (h := fun κ n => n • D.weylCharacter κ) (fun κ => zero_smul _ _)
      (fun κ a b => add_smul a b _),
      sum_single_index (h := fun κ n => n • D.weylCharacter κ) (zero_smul _ _), one_smul, ← he,
      ← hcharS]
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun ν => ?_)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, formalCharacter_coeff _ hq,
      formalCharacter_coeff _ hq, formalCharacter_coeff _ hq,
      ← finrank_weightSpace_add hq hV S.mkQ S.mkQ_surjective S.ker_mkQ ν]
    push_cast
    ring

/-- The character counts a basis of weight vectors by weight. -/
lemma formalCharacter_eq_sum_basis {V : Type*} [AddCommGroup V] [Module k V]
    [Module (QuantumGroup D.rootLattice q) V] [IsScalarTower k (QuantumGroup D.rootLattice q) V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) {μ : ι → I → ℤ}
    (hb : ∀ t, b t ∈ weightSpace D q V (μ t)) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    formalCharacter D q V = ∑ t, AddMonoidAlgebra.single (μ t) 1 := by
  classical
  have := Module.Finite.of_basis b
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun ν => ?_)
  rw [formalCharacter_coeff _ hq, finrank_weightSpace_eq_card b hb hq, Nat.card_eq_fintype_card,
    Fintype.card_subtype, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- A finite-dimensional module of type 1 has a basis of weight vectors. -/
lemma IsTypeOne.exists_weightBasis {V : Type*} [AddCommGroup V] [Module k V]
    [Module (QuantumGroup D.rootLattice q) V] [IsScalarTower k (QuantumGroup D.rootLattice q) V]
    (hV : IsTypeOne D q V) :
    ∃ (s : Set V) (b : Module.Basis s k V), ∀ t : s, ∃ μ, b t ∈ weightSpace D q V μ := by
  obtain ⟨s, hs, hspan, hli⟩ :=
    exists_linearIndependent k {v : V | ∃ μ, v ∈ weightSpace D q V μ}
  have htop : ⊤ ≤ Submodule.span k (Set.range fun t : s => (t : V)) := by
    rw [Subtype.range_coe, hspan, ← show ⨆ μ, weightSpace D q V μ = ⊤ from hV, iSup_le_iff]
    exact fun μ x hx => Submodule.subset_span ⟨μ, hx⟩
  exact ⟨s, Module.Basis.mk hli htop, fun t => by
    obtain ⟨μ, hμ⟩ := hs t.2
    exact ⟨μ, by rwa [Module.Basis.mk_apply]⟩⟩

variable (D q) (V W : Type v) [AddCommGroup V] [Module k V]
  [Module (QuantumGroup D.rootLattice q) V] [IsScalarTower k (QuantumGroup D.rootLattice q) V]
  [AddCommGroup W] [Module k W]
  [Module (QuantumGroup D.rootLattice q) W] [IsScalarTower k (QuantumGroup D.rootLattice q) W]

/-- The action of the quantum group on a tensor product through the comultiplication. -/
def tensorAction : QuantumGroup D.rootLattice q →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    ((Algebra.TensorProduct.map (Algebra.lsmul k k V) (Algebra.lsmul k k W)).comp
      (comulHom D.rootLattice q))

/-- The tensor product of two modules, as a module over the quantum group. -/
def TensorModule (_D : CartanDatum I) (_q : kˣ) (V W : Type v) [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] : Type v :=
  V ⊗[k] W

namespace TensorModule

instance : AddCommGroup (TensorModule D q V W) := inferInstanceAs (AddCommGroup (V ⊗[k] W))

instance : Module k (TensorModule D q V W) := inferInstanceAs (Module k (V ⊗[k] W))

instance : Module (QuantumGroup D.rootLattice q) (TensorModule D q V W) :=
  Module.compHom (V ⊗[k] W) (tensorAction D q V W).toRingHom

instance : IsScalarTower k (QuantumGroup D.rootLattice q) (TensorModule D q V W) where
  smul_assoc c u x := by
    show tensorAction D q V W (c • u) x = c • tensorAction D q V W u x
    rw [map_smul]
    rfl

/-- The character of a tensor product is the product of the characters. -/
theorem formalCharacter_eq_mul [FiniteDimensional k V] [FiniteDimensional k W]
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hV : IsTypeOne D q V) (hW : IsTypeOne D q W) :
    IsTypeOne D q (TensorModule D q V W) ∧ FiniteDimensional k (TensorModule D q V W) ∧
      formalCharacter D q (TensorModule D q V W) =
        formalCharacter D q V * formalCharacter D q W := by
  obtain ⟨s, b, hb⟩ := hV.exists_weightBasis
  obtain ⟨t, c, hc⟩ := hW.exists_weightBasis
  choose μ hμ using hb
  choose ν hν using hc
  have : Finite s := Module.Finite.finite_basis b
  have : Finite t := Module.Finite.finite_basis c
  cases nonempty_fintype s
  cases nonempty_fintype t
  let B : Module.Basis (s × t) k (TensorModule D q V W) := b.tensorProduct c
  have hB : ∀ p : s × t, B p ∈ weightSpace D q (TensorModule D q V W) (μ p.1 + ν p.2) := by
    intro p
    rw [mem_weightSpace]
    intro i
    show tensorAction D q V W (Ki i) (b.tensorProduct c p) =
      (((q ^ D.d i) ^ (μ p.1 i + ν p.2 i) : kˣ) : k) • b.tensorProduct c p
    have h1 : (K (D.rootLattice.root i) : QuantumGroup D.rootLattice q) • b p.1 =
        (((q ^ D.d i) ^ μ p.1 i : kˣ) : k) • b p.1 := mem_weightSpace.1 (hμ p.1) i
    have h2 : (K (D.rootLattice.root i) : QuantumGroup D.rootLattice q) • c p.2 =
        (((q ^ D.d i) ^ ν p.2 i : kˣ) : k) • c p.2 := mem_weightSpace.1 (hν p.2) i
    rw [Module.Basis.tensorProduct_apply, tensorAction, AlgHom.comp_apply, AlgHom.comp_apply, Ki_eq,
      comulHom_K, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, Algebra.lsmul_coe, Algebra.lsmul_coe]
    dsimp only
    rw [h1, h2, TensorProduct.smul_tmul_smul, zpow_add, Units.val_mul]
  refine ⟨?_, Module.Finite.of_basis B, ?_⟩
  · rw [IsTypeOne, eq_top_iff, ← B.span_eq, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (hB p)
  · rw [formalCharacter_eq_sum_basis B hB hq, formalCharacter_eq_sum_basis b hμ hq,
      formalCharacter_eq_sum_basis c hν hq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp [AddMonoidAlgebra.single_mul_single]

end TensorModule

end Canon.QuantumGroup

namespace Canon.CartanDatum

open QuantumGroup

variable {I : Type*} {D : CartanDatum I}

/-- The character of the tensor product of the simple modules of two dominant weights is the
combination of Weyl characters with the tensor multiplicities as coefficients. -/
theorem IsFiniteType.formalCharacter_tensor_dominantModule (h : D.IsFiniteType) {k : Type*}
    [Field k] {q : kˣ} (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {l m : I → ℤ}
    (hl : D.weightLattice.IsDominant l) (hm : D.weightLattice.IsDominant m) :
    formalCharacter D q (TensorModule D q (DominantModule D q l) (DominantModule D q m)) =
      (D.tensorMultiplicity l m).sum fun κ n => n • D.weylCharacter κ := by
  have := finiteDimensional_dominantModule hl hq h
  have := finiteDimensional_dominantModule hm hq h
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  obtain ⟨hv', hE', hgen'⟩ := generator_spec (D := D) (q := q) (l := m)
  rw [(TensorModule.formalCharacter_eq_mul D q _ _ hq (isTypeOne_of_generated hv hE hgen)
    (isTypeOne_of_generated hv' hE' hgen')).2.2,
    ← (isWeylCharacter_dominantModule h hq hl).weylCharacter_eq,
    ← (isWeylCharacter_dominantModule h hq hm).weylCharacter_eq, (h.tensorMultiplicity_spec l m).2]

/-- The tensor multiplicities are not negative. -/
theorem IsFiniteType.tensorMultiplicity_nonneg (h : D.IsFiniteType) (l m κ : I → ℤ) :
    0 ≤ D.tensorMultiplicity l m κ := by
  by_cases hl : D.weightLattice.IsDominant l
  · by_cases hm : D.weightLattice.IsDominant m
    · have hq : ∀ n : ℕ, 0 < n → (Units.mk0 (2 : ℚ) two_ne_zero) ^ n ≠ 1 := fun n hn e => by
        have e' : (2 : ℚ) ^ n = 1 := by simpa [Units.ext_iff] using e
        exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne').ne' e'
      set q := Units.mk0 (2 : ℚ) two_ne_zero
      have := finiteDimensional_dominantModule hl hq h
      have := finiteDimensional_dominantModule hm hq h
      obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
      obtain ⟨hv', hE', hgen'⟩ := generator_spec (D := D) (q := q) (l := m)
      obtain ⟨hT, hfin, -⟩ := TensorModule.formalCharacter_eq_mul D q _ _ hq
        (isTypeOne_of_generated hv hE hgen) (isTypeOne_of_generated hv' hE' hgen')
      obtain ⟨c, hc0, hc, e⟩ := exists_formalCharacter_eq_sum h hq
        (TensorModule D q (DominantModule D q l) (DominantModule D q m)) hT
      rw [h.formalCharacter_tensor_dominantModule hq hl hm] at e
      rw [h.eq_of_sum_weylCharacter_eq (h.tensorMultiplicity_spec l m).1 hc e]
      exact hc0 κ
    · rw [h.tensorMultiplicity_eq (c := 0) (by simp)
        (by rw [weylCharacter_of_not_dominant hm, mul_zero, sum_zero_index])]
      simp
  · rw [h.tensorMultiplicity_eq (c := 0) (by simp)
      (by rw [weylCharacter_of_not_dominant hl, zero_mul, sum_zero_index])]
    simp

end Canon.CartanDatum

end
