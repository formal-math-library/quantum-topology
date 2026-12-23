import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Simple
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Closure
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylMultiplicity
import Canon.Other.Proofs.Lemmas.QuantumGroup.SpecialisationWeights

/-!
# Characters and multiplicities of modules with Weyl filtrations

A finite-dimensional module over the specialised Lusztig form has a character, the formal sum of
its weight multiplicities. It is additive on exact sequences and multiplicative on tensor products
of modules of type 1, and the character of a Weyl module is Weyl's, whatever the parameter. So the
multiplicity of a Weyl module in a Weyl filtration is read off from the character by the Weyl
denominator, and that of `W(c)` in a filtration of `W(a) ⊗ W(b)` is the classical tensor
multiplicity.

## Main definitions

* `Canon.LusztigSpecialisation.formalCharacter`: the character.
* `Canon.LusztigSpecialisation.weylMultiplicity`: the multiplicity of a Weyl module.

## Main statements

* `Canon.LusztigSpecialisation.formalCharacter_weylModule`
* `Canon.LusztigSpecialisation.formalCharacter_tensor`
* `Canon.LusztigSpecialisation.weylMultiplicity_eq_card`
* `Canon.LusztigSpecialisation.HasWeylFiltration.formalCharacter_eq_sum`
* `Canon.LusztigSpecialisation.weylMultiplicity_weylModule_tensor`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finsupp Module
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} (D : CartanDatum I) {k : Type u} [Field k] [CharZero k] (ζ : kˣ)

/-- The character of a module over the specialised form: the formal sum of the dimensions of its
weight spaces.

-/
def formalCharacter (V : Type u) [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V] :
    AddMonoidAlgebra ℤ (I → ℤ) :=
  ∑ᶠ μ : I → ℤ, AddMonoidAlgebra.single μ (finrank k (weightSpace D ζ V μ) : ℤ)

open scoped Classical in
/-- The multiplicity of the Weyl module of highest weight `κ` in a module with a Weyl filtration,
read off from the character; it is zero at a weight that is not dominant. -/
def weylMultiplicity (V : Type u) [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    (κ : I → ℤ) : ℤ :=
  if D.weightLattice.IsDominant κ then
    (formalCharacter D ζ V * D.alternatingSum D.weylVector).coeff (κ + D.weylVector)
  else 0

variable {D ζ} {U V W : Type u} [AddCommGroup U] [Module k U] [Module (LusztigSpecialisation D ζ) U]
  [IsScalarTower k (LusztigSpecialisation D ζ) U] [AddCommGroup V] [Module k V]
  [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
  [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]

/-- The coefficients of the character are the weight multiplicities. -/
theorem formalCharacter_coeff [FiniteDimensional k V] (μ : I → ℤ) :
    (formalCharacter D ζ V).coeff μ = finrank k (weightSpace D ζ V μ) := by
  classical
  have hfin : (Function.support fun ν : I → ℤ =>
      AddMonoidAlgebra.single ν (finrank k (weightSpace D ζ V ν) : ℤ)).Finite :=
    (finite_weights (D := D) (ζ := ζ) (V := V)).subset fun ν hν hbot => hν (by simp [hbot])
  rw [formalCharacter, finsum_eq_sum _ hfin, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Set.Finite.mem_toFinset, Function.mem_support]
  split_ifs with h
  · rfl
  · rw [not_not, AddMonoidAlgebra.single_eq_zero] at h
    exact h.symm

/-- The character of a basis of weight vectors is the sum of their weights. -/
theorem formalCharacter_eq_sum_basis {ι : Type*} [Fintype ι] (b : Basis ι k V) {wt : ι → I → ℤ}
    (hb : ∀ t, b t ∈ weightSpace D ζ V (wt t)) :
    formalCharacter D ζ V = ∑ t, AddMonoidAlgebra.single (wt t) 1 := by
  classical
  have := Module.Finite.of_basis b
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun ν => ?_)
  rw [formalCharacter_coeff, finrank_eq_card_of_basis_mem iSupIndep_weightSpace b wt hb,
    Nat.card_eq_fintype_card, Fintype.card_subtype, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- Isomorphic modules have the same character. -/
theorem formalCharacter_congr (e : V ≃ₗ[LusztigSpecialisation D ζ] W) :
    formalCharacter D ζ V = formalCharacter D ζ W := by
  refine finsum_congr fun μ => ?_
  have h : (weightSpace D ζ V μ).map (e.restrictScalars k).toLinearMap =
      weightSpace D ζ W μ := by
    refine le_antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨x, hx, rfl⟩ := hy
      exact map_mem_weightSpace e.toLinearMap hx
    · exact ⟨e.symm y, map_mem_weightSpace e.symm.toLinearMap hy, e.apply_symm_apply y⟩
  rw [← h, LinearEquiv.finrank_map_eq]

/-- The character of a zero module is zero. -/
theorem formalCharacter_of_subsingleton [Subsingleton V] : formalCharacter D ζ V = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun μ => by simp [Module.finrank_zero_of_subsingleton]

/-- The character is additive on exact sequences with a middle term of type 1. -/
theorem formalCharacter_of_exact [FiniteDimensional k V] (hV : IsTypeOne D ζ V)
    {f : U →ₗ[LusztigSpecialisation D ζ] V} {g : V →ₗ[LusztigSpecialisation D ζ] W}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    formalCharacter D ζ V = formalCharacter D ζ U + formalCharacter D ζ W := by
  have : FiniteDimensional k U := Module.Finite.of_injective (f.restrictScalars k) hf
  have : FiniteDimensional k W := Module.Finite.of_surjective (g.restrictScalars k) hg
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ => ?_)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, formalCharacter_coeff, formalCharacter_coeff,
    formalCharacter_coeff]
  let φ : weightSpace D ζ U μ →ₗ[k] weightSpace D ζ V μ :=
    (f.restrictScalars k).restrict fun x hx => map_mem_weightSpace f hx
  let ψ : weightSpace D ζ V μ →ₗ[k] weightSpace D ζ W μ :=
    (g.restrictScalars k).restrict fun x hx => map_mem_weightSpace g hx
  have hψ : Function.Surjective ψ := fun ⟨w, hw⟩ => by
    obtain ⟨x, hx, rfl⟩ := hV.exists_preimage g hg hw
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : LinearMap.ker ψ = LinearMap.range φ := by
    ext ⟨x, hx⟩
    constructor
    · intro hx'
      obtain ⟨y, rfl⟩ := (hfg x).1 (congrArg Subtype.val (LinearMap.mem_ker.1 hx'))
      refine ⟨⟨y, mem_weightSpace.2 ⟨fun i => hf ?_, fun i t => hf ?_⟩⟩, rfl⟩
      · rw [map_smul, LinearMap.map_smul_of_tower]; exact (mem_weightSpace.1 hx).1 i
      · rw [map_smul, LinearMap.map_smul_of_tower]; exact (mem_weightSpace.1 hx).2 i t
    · rintro ⟨y, hy⟩
      refine LinearMap.mem_ker.2 (Subtype.ext ?_)
      show g x = 0
      rw [show x = f y.1 from (congrArg Subtype.val hy).symm]
      exact (hfg _).2 ⟨_, rfl⟩
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  have h1 := ψ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hψ, finrank_top, hker, LinearMap.finrank_range_of_inj hφ] at h1
  push_cast [← h1]
  ring

/-- The character of a tensor product of modules of type 1 is the product of their characters. -/
theorem formalCharacter_tensor {X Y : FinDimModule k (LusztigSpecialisation D ζ)}
    (hX : IsTypeOne D ζ X) (hY : IsTypeOne D ζ Y) :
    formalCharacter D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) =
      formalCharacter D ζ X * formalCharacter D ζ Y := by
  obtain ⟨s, _, b, wb, hb⟩ := exists_weightBasis D ζ X hX
  obtain ⟨t, _, c, wc, hc⟩ := exists_weightBasis D ζ Y hY
  let B : Basis (s × t) k (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) := b.tensorProduct c
  have hB : ∀ p, B p ∈ weightSpace D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ))
      (wb p.1 + wc p.2) := fun p => by
    rw [show B p = b p.1 ⊗ₜ[k] c p.2 from Basis.tensorProduct_apply b c p.1 p.2]
    exact tmul_mem_weightSpace (hb p.1) (hc p.2)
  rw [formalCharacter_eq_sum_basis B hB, formalCharacter_eq_sum_basis b hb,
    formalCharacter_eq_sum_basis c hc, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp [AddMonoidAlgebra.single_mul_single]

/-- At every parameter the character of a Weyl module is Weyl's. -/
theorem formalCharacter_weylModule (hD : D.IsFiniteType) (n : I → ℕ) :
    formalCharacter D ζ (WeylModule D ζ n) = D.weylCharacter fun i => (n i : ℤ) := by
  have := finite_weylModule_of_isFiniteType (ζ := ζ) hD n
  have := QuantumGroup.finiteDimensional_highestWeightModule (n := n) hD
  have := QuantumGroup.isSimpleModule_highestWeightModule D n
  have hq := NegativeHalf.qVar_pow_ne_one
  have hl : D.weightLattice.IsDominant fun i => (n i : ℤ) := fun i => Int.natCast_nonneg _
  have hv : QuantumGroup.IsHighestWeightVector D qVar (QuantumGroup.HighestWeightModule D n)
      (fun i => (n i : ℤ)) (QuantumGroup.highestWeightVector D n) :=
    ⟨QuantumGroup.highestWeightVector_ne_zero,
      QuantumGroup.mem_weightSpace.2 fun i => QuantumGroup.Ki_smul_highestWeightVector i,
      fun i => QuantumGroup.E_smul_highestWeightVector i⟩
  obtain ⟨e⟩ := QuantumGroup.nonempty_equiv_dominantModule hq hD hv
  rw [(QuantumGroup.isWeylCharacter_dominantModule hD hq hl).weylCharacter_eq,
    ← QuantumGroup.formalCharacter_congr e]
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ => ?_)
  rw [formalCharacter_coeff, QuantumGroup.formalCharacter_coeff μ hq,
    finrank_weightSpace_weylModule]

/-- Isomorphic modules have the same multiplicities. -/
theorem weylMultiplicity_congr (e : V ≃ₗ[LusztigSpecialisation D ζ] W) (κ : I → ℤ) :
    weylMultiplicity D ζ V κ = weylMultiplicity D ζ W κ := by
  rw [weylMultiplicity, weylMultiplicity, formalCharacter_congr e]

/-- The multiplicities are additive on exact sequences with a middle term of type 1. -/
theorem weylMultiplicity_of_exact [FiniteDimensional k V] (hV : IsTypeOne D ζ V)
    {f : U →ₗ[LusztigSpecialisation D ζ] V} {g : V →ₗ[LusztigSpecialisation D ζ] W}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (κ : I → ℤ) :
    weylMultiplicity D ζ V κ = weylMultiplicity D ζ U κ + weylMultiplicity D ζ W κ := by
  unfold weylMultiplicity
  split_ifs
  · rw [formalCharacter_of_exact hV hf hg hfg, add_mul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
  · rw [add_zero]

/-- The multiplicities are the coefficients of any expansion of the character in Weyl
characters. -/
theorem weylMultiplicity_eq_of_formalCharacter_eq_sum (hD : D.IsFiniteType) {c : (I → ℤ) →₀ ℤ}
    (hc : ∀ κ ∈ c.support, D.weightLattice.IsDominant κ)
    (e : formalCharacter D ζ V = c.sum fun κ m => m • D.weylCharacter κ) (κ : I → ℤ) :
    weylMultiplicity D ζ V κ = c κ := by
  unfold weylMultiplicity
  split_ifs with h
  · rw [e, hD.coeff_sum_weylCharacter_mul hc h]
  · rw [Finsupp.notMem_support_iff.1 fun hm => h (hc κ hm)]

open scoped Classical in
/-- A Weyl module occurs once in itself. -/
theorem weylMultiplicity_weylModule (hD : D.IsFiniteType) (n : I → ℕ) (κ : I → ℤ) :
    weylMultiplicity D ζ (WeylModule D ζ n) κ = if κ = (fun i => (n i : ℤ)) then 1 else 0 := by
  refine (weylMultiplicity_eq_of_formalCharacter_eq_sum hD
    (c := single (fun i => (n i : ℤ)) 1) (fun μ hμ => ?_) ?_ κ).trans ?_
  · rw [Finset.mem_singleton.1 (support_single_subset hμ)]
    exact fun i => Int.natCast_nonneg _
  · rw [formalCharacter_weylModule hD,
      sum_single_index (h := fun κ m => m • D.weylCharacter κ) (zero_smul _ _), one_smul]
  · rw [Finsupp.single_apply]
    simp only [eq_comm]

/-- The multiplicity of a Weyl module in any Weyl filtration is the number of steps with that
highest weight. -/
theorem weylMultiplicity_eq_card (hD : D.IsFiniteType) [FiniteDimensional k V]
    (hV : IsTypeOne D ζ V) {m : ℕ} {S : Fin (m + 1) → Submodule (LusztigSpecialisation D ζ) V}
    (h0 : S 0 = ⊥) (hm : S (Fin.last m) = ⊤) (n : Fin m → I → ℕ)
    (hS : ∀ j : Fin m, S j.castSucc ≤ S j.succ ∧
      Nonempty ((↥(S j.succ) ⧸ (S j.castSucc).submoduleOf (S j.succ))
        ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ (n j)))
    (κ : I → ℤ) :
    weylMultiplicity D ζ V κ = Nat.card {j : Fin m // (fun i => (n j i : ℤ)) = κ} := by
  classical
  have key : ∀ j : Fin (m + 1), weylMultiplicity D ζ (S j) κ =
      ∑ i : Fin m, if i.castSucc < j ∧ (fun a => (n i a : ℤ)) = κ then 1 else 0 := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have : Subsingleton (S 0) := by rw [h0]; infer_instance
      simp [weylMultiplicity, formalCharacter_of_subsingleton]
    | succ j ih =>
      obtain ⟨hle, ⟨e⟩⟩ := hS j
      have : FiniteDimensional k (S j.succ) :=
        Module.Finite.of_injective ((S j.succ).subtype.restrictScalars k) Subtype.val_injective
      rw [weylMultiplicity_of_exact (hV.submodule (S j.succ))
          (f := Submodule.inclusion hle) (g := e.toLinearMap ∘ₗ Submodule.mkQ _)
          (Submodule.inclusion_injective hle) (e.surjective.comp (Submodule.mkQ_surjective _))
          (fun y => ?_) κ, ih, weylMultiplicity_weylModule hD]
      · have hsum : ∀ i : Fin m, (if i.castSucc < j.succ ∧ (fun a => (n i a : ℤ)) = κ
            then (1 : ℤ) else 0) =
            (if i.castSucc < j.castSucc ∧ (fun a => (n i a : ℤ)) = κ then 1 else 0) +
              if i = j then (if κ = fun a => (n j a : ℤ) then 1 else 0) else 0 := fun i => by
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h, h.ne, h.le, Fin.castSucc_lt_succ_iff]
          · simp [Fin.castSucc_lt_succ_iff, eq_comm]
          · simp [h.ne', not_le.2 h, not_lt.2 h.le, Fin.castSucc_lt_succ_iff]
        rw [Finset.sum_congr rfl fun i _ => hsum i, Finset.sum_add_distrib,
          Finset.sum_ite_eq' _ j, if_pos (Finset.mem_univ j)]
      · refine (LinearEquiv.map_eq_zero_iff e).trans ((Submodule.Quotient.mk_eq_zero _).trans ?_)
        exact ⟨fun h => ⟨⟨_, h⟩, Subtype.ext rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
  rw [weylMultiplicity_congr (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hm.symm)), key,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
  simp [Fin.castSucc_lt_last]

/-- A module with a Weyl filtration has non-negative multiplicities. -/
theorem HasWeylFiltration.weylMultiplicity_nonneg (hD : D.IsFiniteType) [FiniteDimensional k V]
    (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V) (κ : I → ℤ) :
    0 ≤ weylMultiplicity D ζ V κ := by
  obtain ⟨m, S, h0, hm, hS⟩ := hW
  choose hle n hn using hS
  rw [weylMultiplicity_eq_card hD hV h0 hm n (fun j => ⟨hle j, hn j⟩)]
  exact Nat.cast_nonneg _

/-- The character of a module with a Weyl filtration is the combination of Weyl characters with
the multiplicities as coefficients. -/
theorem HasWeylFiltration.formalCharacter_eq_sum (hD : D.IsFiniteType) [FiniteDimensional k V]
    (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V) :
    ∃ c : (I → ℤ) →₀ ℤ, (∀ κ ∈ c.support, D.weightLattice.IsDominant κ) ∧
      (∀ κ, c κ = weylMultiplicity D ζ V κ) ∧
      formalCharacter D ζ V = c.sum fun κ m => m • D.weylCharacter κ := by
  classical
  obtain ⟨m, S, h0, hm, hS⟩ := hW
  choose hle n hn using hS
  have key : ∀ j : Fin (m + 1), ∃ c : (I → ℤ) →₀ ℤ,
      (∀ κ ∈ c.support, D.weightLattice.IsDominant κ) ∧
      formalCharacter D ζ (S j) = c.sum fun κ m => m • D.weylCharacter κ := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have : Subsingleton (S 0) := by rw [h0]; infer_instance
      exact ⟨0, by simp, by simp [formalCharacter_of_subsingleton]⟩
    | succ j ih =>
      obtain ⟨c, hc, e⟩ := ih
      have : FiniteDimensional k (S j.succ) :=
        Module.Finite.of_injective ((S j.succ).subtype.restrictScalars k) Subtype.val_injective
      obtain ⟨g⟩ := hn j
      refine ⟨c + single (fun i => (n j i : ℤ)) 1, fun κ hκ => ?_, ?_⟩
      · rcases Finset.mem_union.1 (support_add hκ) with h | h
        · exact hc κ h
        · rw [Finset.mem_singleton.1 (support_single_subset h)]
          exact fun i => Int.natCast_nonneg _
      rw [formalCharacter_of_exact (hV.submodule (S j.succ))
          (f := Submodule.inclusion (hle j)) (g := g.toLinearMap ∘ₗ Submodule.mkQ _)
          (Submodule.inclusion_injective (hle j)) (g.surjective.comp (Submodule.mkQ_surjective _))
          (fun y => ?_), e, formalCharacter_weylModule hD,
        sum_add_index' (h := fun κ m => m • D.weylCharacter κ) (fun κ => zero_smul _ _)
          (fun κ a b => add_smul a b _),
        sum_single_index (h := fun κ m => m • D.weylCharacter κ) (zero_smul _ _), one_smul]
      refine (LinearEquiv.map_eq_zero_iff g).trans ((Submodule.Quotient.mk_eq_zero _).trans ?_)
      exact ⟨fun h => ⟨⟨_, h⟩, Subtype.ext rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
  obtain ⟨c, hc, e⟩ := key (Fin.last m)
  rw [← formalCharacter_congr (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hm.symm))] at e
  exact ⟨c, hc, fun κ => (weylMultiplicity_eq_of_formalCharacter_eq_sum hD hc e κ).symm, e⟩

/-- The character of a Weyl module as an object is Weyl's. -/
theorem formalCharacter_weylModuleObject (hD : D.IsFiniteType) (n : I → ℕ) :
    formalCharacter D ζ (weylModuleObject D ζ hD n) = D.weylCharacter fun i => (n i : ℤ) :=
  formalCharacter_weylModule (ζ := ζ) hD n

/-- The multiplicity of `W(κ)` in `W(a) ⊗ W(b)` is the classical tensor multiplicity, at every
parameter. -/
theorem weylMultiplicity_weylModule_tensor (hD : D.IsFiniteType) (a b : I → ℕ) (κ : I → ℤ) :
    weylMultiplicity D ζ
        (weylModuleObject D ζ hD a ⊗ weylModuleObject D ζ hD b :
          FinDimModule k (LusztigSpecialisation D ζ)) κ =
      D.tensorMultiplicity (fun i => (a i : ℤ)) (fun i => (b i : ℤ)) κ := by
  obtain ⟨hsupp, hprod⟩ := hD.tensorMultiplicity_spec (fun i => (a i : ℤ)) (fun i => (b i : ℤ))
  refine weylMultiplicity_eq_of_formalCharacter_eq_sum hD hsupp ?_ κ
  have ha : IsTypeOne D ζ (weylModuleObject D ζ hD a) := isTypeOne_weylModule D ζ a
  have hb : IsTypeOne D ζ (weylModuleObject D ζ hD b) := isTypeOne_weylModule D ζ b
  rw [formalCharacter_tensor ha hb, formalCharacter_weylModuleObject,
    formalCharacter_weylModuleObject, hprod]

end Canon.LusztigSpecialisation

end
