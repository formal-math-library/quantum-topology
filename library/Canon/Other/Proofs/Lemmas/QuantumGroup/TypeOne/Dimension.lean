import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.HighestWeight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Weight multiplicities below a highest weight

A module of type 1 with weights below `l` and finite-dimensional weight spaces on which the Casimir
operator acts as on a highest weight module of weight `l` has the weight multiplicities of an
integral combination of Verma modules of the highest weights `l - ζ`, where `ζ` runs through the
finitely many non-negative elements of exponent zero.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

universe u w v

variable {I : Type u} {D : CartanDatum I} {k : Type w} [Field k] {q : kˣ}
  {V : Type v} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V]

/-- A surjection of modules of type 1 splits the dimension of every weight space. -/
lemma finrank_weightSpace_add (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hV : IsTypeOne D q V)
    {V' : Type*} [AddCommGroup V'] [Module k V'] [Module (QuantumGroup D.rootLattice q) V']
    [IsScalarTower k (QuantumGroup D.rootLattice q) V']
    (φ : V →ₗ[QuantumGroup D.rootLattice q] V') (hφ : Function.Surjective φ)
    {W : Submodule (QuantumGroup D.rootLattice q) V} (hW : LinearMap.ker φ = W) (μ : I → ℤ)
    [FiniteDimensional k (weightSpace D q V μ)] :
    Module.finrank k (weightSpace D q W μ) + Module.finrank k (weightSpace D q V' μ) =
      Module.finrank k (weightSpace D q V μ) := by
  subst hW
  set f : weightSpace D q V μ →ₗ[k] weightSpace D q V' μ :=
    ((φ.restrictScalars k).comp (weightSpace D q V μ).subtype).codRestrict _
      fun v => smul_mem_weightSpace_map φ v.2 with hfdef
  set g : weightSpace D q (LinearMap.ker φ) μ →ₗ[k] weightSpace D q V μ :=
    (((LinearMap.ker φ).subtype.restrictScalars k).comp
      (weightSpace D q (LinearMap.ker φ) μ).subtype).codRestrict _
      fun v => (weightSpace_submodule _).1 v.2 with hgdef
  have hg : Function.Injective g := fun a b e =>
    Subtype.ext (Subtype.ext (congrArg (fun x : weightSpace D q V μ => (x : V)) e))
  have hrange : LinearMap.range g = LinearMap.ker f := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      exact Subtype.ext (LinearMap.mem_ker.1 x.1.2)
    · have hx0 : φ (x : V) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
      exact ⟨⟨⟨x, hx0⟩, (weightSpace_submodule _).2 x.2⟩, rfl⟩
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨x, hx, e⟩ := hV.exists_weight_preimage hq φ hφ y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have key := f.finrank_range_add_finrank_ker
  rw [hf, finrank_top, ← hrange, LinearMap.finrank_range_of_inj hg] at key
  rwa [add_comm]

namespace Verma

variable (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {l : I → ℤ}

include hD hq

lemma weightSpace_eq_map (η : I →₀ ℤ) :
    weightSpace D q (Verma D q l) (l - D.weightLattice.rootHom η) =
      (Pos.degreePart D q η).map (mk D q l).toLinearMap := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨y, hy, rfl⟩ := exists_of_mem_weightSpace hD hq hx
    exact ⟨y, hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mk_mem_weightSpace hy

lemma finrank_weightSpace (η : I →₀ ℤ) :
    Module.finrank k (weightSpace D q (Verma D q l) (l - D.weightLattice.rootHom η)) =
      Module.finrank k (Pos.degreePart D q η) := by
  rw [weightSpace_eq_map hD hq]
  exact LinearEquiv.finrank_map_eq (mk D q l) _

lemma finiteDimensional_weightSpace (μ : I → ℤ) :
    FiniteDimensional k (weightSpace D q (Verma D q l) μ) := by
  have := hD.1
  by_cases hμ : weightSpace D q (Verma D q l) μ = ⊥
  · rw [hμ]; infer_instance
  obtain ⟨η, -, rfl⟩ := hasWeightsBelow hq μ hμ
  rw [weightSpace_eq_map hD hq]
  infer_instance

end Verma

/-- Type 1, weights below `l`, finite-dimensional weight spaces, and the Casimir operator acts on
the weight `l - η` as on a module of highest weight `l`. -/
structure HasCasimirBelow [Finite I] (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (l : I → ℤ) (V : Type v) [AddCommGroup V] [Module k V]
    [Module (QuantumGroup D.rootLattice q) V] [IsScalarTower k (QuantumGroup D.rootLattice q) V] :
    Prop where
  typeOne : IsTypeOne D q V
  below : HasWeightsBelow D q V l
  finite : ∀ μ, FiniteDimensional k (weightSpace D q V μ)
  casimir_eq : ∀ (hb : IsPositivelyBounded D q V) (η : I →₀ ℤ) (w : V),
    w ∈ weightSpace D q V (l - D.weightLattice.rootHom η) →
      casimir hb w = ((q ^ (-D.levelExponent l η) : kˣ) : k) • w

namespace HasCasimirBelow

variable [Finite I] {hD : D.IsFiniteType} {hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1} {l : I → ℤ}

lemma submodule (h : HasCasimirBelow hD hq l V)
    (W : Submodule (QuantumGroup D.rootLattice q) V) : HasCasimirBelow hD hq l W where
  typeOne := h.typeOne.submodule hq W
  below μ hμ := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
    exact h.below μ ((Submodule.ne_bot_iff _).2
      ⟨x, (weightSpace_submodule W).1 hx, by simpa using hx0⟩)
  finite μ := by
    have := h.finite μ
    exact Module.Finite.of_injective (((W.subtype.restrictScalars k).comp
      (weightSpace D q W μ).subtype).codRestrict (weightSpace D q V μ)
        fun v => (weightSpace_submodule W).1 v.2)
      fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : weightSpace D q V μ => (x : V)) e))
  casimir_eq hb η w hw := by
    have hb' := h.below.isPositivelyBounded hD h.typeOne
    refine Subtype.ext ?_
    refine (map_casimir hb hb' W.subtype w).trans ?_
    rw [Submodule.coe_subtype, h.casimir_eq hb' η _ ((weightSpace_submodule W).1 hw),
      Submodule.coe_smul_of_tower]

lemma of_surjective {V' : Type v} [AddCommGroup V'] [Module k V']
    [Module (QuantumGroup D.rootLattice q) V'] [IsScalarTower k (QuantumGroup D.rootLattice q) V']
    (h : HasCasimirBelow hD hq l V) (φ : V →ₗ[QuantumGroup D.rootLattice q] V')
    (hφ : Function.Surjective φ) : HasCasimirBelow hD hq l V' where
  typeOne := h.typeOne.of_surjective φ hφ
  below μ hμ := by
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hμ
    obtain ⟨x, hx, rfl⟩ := h.typeOne.exists_weight_preimage hq φ hφ hy
    exact h.below μ ((Submodule.ne_bot_iff _).2 ⟨x, hx, fun e => hy0 (by rw [e, map_zero])⟩)
  finite μ := by
    have := h.finite μ
    refine Module.Finite.of_surjective (((φ.restrictScalars k).comp
      (weightSpace D q V μ).subtype).codRestrict (weightSpace D q V' μ)
        fun v => smul_mem_weightSpace_map φ v.2) fun y => ?_
    obtain ⟨x, hx, e⟩ := h.typeOne.exists_weight_preimage hq φ hφ y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  casimir_eq hb η w hw := by
    obtain ⟨x, hx, rfl⟩ := h.typeOne.exists_weight_preimage hq φ hφ hw
    have hb' := h.below.isPositivelyBounded hD h.typeOne
    rw [← map_casimir hb' hb φ x, h.casimir_eq hb' η x hx, φ.map_smul_of_tower]

/-- A Verma module of a weight `l - ζ` with `ζ` of exponent zero. -/
lemma verma {ζ : I →₀ ℤ} (h0 : 0 ≤ ζ) (hζ : D.levelExponent l ζ = 0) :
    HasCasimirBelow hD hq l (Verma D q (l - D.weightLattice.rootHom ζ)) where
  typeOne := Verma.isTypeOne
  below μ hμ := by
    obtain ⟨η, hη, rfl⟩ := Verma.hasWeightsBelow hq μ hμ
    exact ⟨ζ + η, add_nonneg h0 hη, by rw [map_add, sub_sub]⟩
  finite := Verma.finiteDimensional_weightSpace hD hq
  casimir_eq hb η w hw := by
    have e : η = ζ + (η - ζ) := (add_sub_cancel ζ η).symm
    rw [e, map_add, ← sub_sub] at hw
    have hgen : Submodule.span (QuantumGroup D.rootLattice q)
        {Verma.mk D q (l - D.weightLattice.rootHom ζ) 1} = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨y, rfl⟩ := (Verma.mk D q _).surjective x
      exact Submodule.mem_span_singleton.2 ⟨negHom D q y, by rw [Verma.negHom_smul, mul_one]⟩
    rw [casimir_of_generated Verma.mk_one_mem_weightSpace Verma.E_smul_mk_one hgen hD hq hb hw,
      show D.levelExponent l η = D.levelExponent (l - D.weightLattice.rootHom ζ) (η - ζ) by
        conv_lhs => rw [e, D.levelExponent_add, hζ, zero_add]]

/-- At a lowest level the weight vectors are singular and the exponent is zero. -/
lemma exists_singular_of_minimal (h : HasCasimirBelow hD hq l V) {η : I →₀ ℤ}
    (hne : weightSpace D q V (l - D.weightLattice.rootHom η) ≠ ⊥)
    (hmin : ∀ η', 0 ≤ η' → η' ≤ η →
      weightSpace D q V (l - D.weightLattice.rootHom η') ≠ ⊥ → η' = η) :
    D.levelExponent l η = 0 ∧ ∃ w ∈ weightSpace D q V (l - D.weightLattice.rootHom η),
      w ≠ 0 ∧ ∀ i, (E i : QuantumGroup D.rootLattice q) • w = 0 := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hE : ∀ i, (E i : QuantumGroup D.rootLattice q) • w = 0 := by
    intro i
    by_contra hne'
    have hmem := E_smul_mem_weightSpace hw i
    rw [show l - D.weightLattice.rootHom η + D.weightLattice.root i =
      l - D.weightLattice.rootHom (η - single i 1) by simp; abel] at hmem
    have hne'' : weightSpace D q V (l - D.weightLattice.rootHom (η - single i 1)) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨_, hmem, hne'⟩
    obtain ⟨η', hη', e⟩ := h.below _ hne''
    obtain rfl : η - single i 1 = η' := hD.rootHom_injective (sub_right_injective e)
    have := congrArg (fun z : I →₀ ℤ => z i)
      (hmin _ hη' (sub_le_self η (single_nonneg.2 zero_le_one)) hne'')
    simp at this
  refine ⟨?_, w, hw, hw0, hE⟩
  have hb := h.below.isPositivelyBounded hD h.typeOne
  have e := h.casimir_eq hb η w hw
  rw [casimir_eq_self hb hw hE, eq_comm, ← sub_eq_zero] at e
  nth_rw 2 [← one_smul k w] at e
  rw [← sub_smul, smul_eq_zero, or_iff_left hw0, sub_eq_zero, Units.val_eq_one, zpow_neg,
    inv_eq_one, ← pow_natAbs_eq_one] at e
  by_contra hG
  exact hq _ (Int.natAbs_pos.2 hG) e

end HasCasimirBelow

section Combination

variable [Finite I] {hD : D.IsFiniteType} {hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1} {l : I → ℤ}

/-- The weight multiplicities are an integral combination of those of Verma modules. -/
theorem HasCasimirBelow.exists_combination {V : Type (max u w)} [AddCommGroup V] [Module k V]
    [Module (QuantumGroup D.rootLattice q) V] [IsScalarTower k (QuantumGroup D.rootLattice q) V]
    (h : HasCasimirBelow hD hq l V) {Z : Finset (I →₀ ℤ)}
    (hZ : ∀ ζ, ζ ∈ Z ↔ 0 ≤ ζ ∧ D.levelExponent l ζ = 0) :
    ∃ c : (I →₀ ℤ) → ℤ, ∀ η,
      (Module.finrank k (weightSpace D q V (l - D.weightLattice.rootHom η)) : ℤ) =
        ∑ ζ ∈ Z, c ζ * Module.finrank k (Pos.degreePart D q (η - ζ)) := by
  classical
  suffices H : ∀ (N M : ℕ) (V : Type (max u w)) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module (QuantumGroup D.rootLattice q) V)
      (_ : IsScalarTower k (QuantumGroup D.rootLattice q) V), HasCasimirBelow hD hq l V →
      (Z.filter fun ξ => ∃ η, weightSpace D q V (l - D.weightLattice.rootHom η) ≠ ⊥ ∧ η ≤ ξ).card =
        N →
      (∑ ζ ∈ Z, Module.finrank k (weightSpace D q V (l - D.weightLattice.rootHom ζ))) = M →
      ∃ c : (I →₀ ℤ) → ℤ, ∀ η,
        (Module.finrank k (weightSpace D q V (l - D.weightLattice.rootHom η)) : ℤ) =
          ∑ ζ ∈ Z, c ζ * Module.finrank k (Pos.degreePart D q (η - ζ)) from
    H _ _ V _ _ _ _ h rfl rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro V _ _ _ _ h hN hM
  rcases Set.eq_empty_or_nonempty {η : I →₀ ℤ | 0 ≤ η ∧
      weightSpace D q V (l - D.weightLattice.rootHom η) ≠ ⊥} with he | ⟨η₀, hη₀⟩
  · refine ⟨0, fun η => ?_⟩
    have : weightSpace D q V (l - D.weightLattice.rootHom η) = ⊥ := by
      by_contra hne
      obtain ⟨η', hη', e⟩ := h.below _ hne
      obtain rfl : η = η' := hD.rootHom_injective (sub_right_injective e)
      exact Set.eq_empty_iff_forall_notMem.1 he η ⟨hη', hne⟩
    rw [this]
    simp
  obtain ⟨ζ, ⟨⟨hζ0, hζne⟩, hζle⟩, hmin⟩ :=
    ((Set.finite_Icc (0 : I →₀ ℤ) η₀).subset
      (t := {η | (0 ≤ η ∧ weightSpace D q V (l - D.weightLattice.rootHom η) ≠ ⊥) ∧ η ≤ η₀})
      fun η hη => ⟨hη.1.1, hη.2⟩).exists_minimal ⟨η₀, hη₀, le_rfl⟩
  have hmin' : ∀ η', 0 ≤ η' → η' ≤ ζ →
      weightSpace D q V (l - D.weightLattice.rootHom η') ≠ ⊥ → η' = ζ := fun η' h0 hle hne =>
    le_antisymm hle (hmin ⟨⟨h0, hne⟩, hle.trans hζle⟩ hle)
  obtain ⟨hG, w, hw, hw0, hEw⟩ := h.exists_singular_of_minimal hζne hmin'
  have hζZ : ζ ∈ Z := (hZ ζ).2 ⟨hζ0, hG⟩
  set W := Submodule.span (QuantumGroup D.rootLattice q) {w} with hWdef
  have hwW : w ∈ W := Submodule.mem_span_singleton_self _
  have hgen : Submodule.span (QuantumGroup D.rootLattice q) {(⟨w, hwW⟩ : W)} = ⊤ := by
    refine Submodule.map_injective_of_injective W.injective_subtype ?_
    rw [Submodule.map_span, Set.image_singleton, Submodule.map_top, W.range_subtype]
    rfl
  set ψ := Verma.desc (V := W) (v := ⟨w, hwW⟩) ((weightSpace_submodule W).2 hw)
    (fun i => Subtype.ext (by simpa using hEw i)) with hψdef
  have hψ : Function.Surjective ψ := desc_surjective _ _ hgen
  have hP := HasCasimirBelow.verma (hD := hD) (hq := hq) hζ0 hG
  have hKP := hP.submodule (LinearMap.ker ψ)
  have hQP := h.of_surjective W.mkQ W.mkQ_surjective
  have hsupp : ∀ η, weightSpace D q (LinearMap.ker ψ) (l - D.weightLattice.rootHom η) ≠ ⊥ →
      ζ ≤ η ∧ η ≠ ζ := by
    intro η hη
    obtain ⟨⟨x, hxψ⟩, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hη
    have hx' := (weightSpace_submodule _).1 hx
    have hxne : x ≠ 0 := fun e => hx0 (Subtype.ext e)
    obtain ⟨ν, hν, e⟩ := Verma.hasWeightsBelow hq _ ((Submodule.ne_bot_iff _).2 ⟨x, hx', hxne⟩)
    obtain rfl : η = ζ + ν := hD.rootHom_injective (sub_right_injective (b := l) (by
      show l - _ = l - _
      rw [e, map_add, sub_sub]))
    refine ⟨le_add_of_nonneg_right hν, fun e' => hxne ?_⟩
    rw [add_eq_left] at e'
    subst e'
    obtain ⟨y, hy, rfl⟩ := Verma.exists_of_mem_weightSpace hD hq (η := 0)
      (l := l - D.weightLattice.rootHom ζ) (x := x) (by simpa [map_add, sub_sub] using hx')
    rw [Pos.degreePart_zero, Submodule.mem_span_singleton] at hy
    obtain ⟨r, rfl⟩ := hy
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · refine absurd ?_ hw0
      have := congrArg Subtype.val (LinearMap.mem_ker.1 hxψ)
      rw [hψdef, map_smul, LinearMap.map_smul_of_tower, Verma.desc_mk, map_one, one_smul,
        Submodule.coe_smul_of_tower, Submodule.coe_zero, smul_eq_zero] at this
      exact this.resolve_left hr
  have hsub : ∀ {η}, weightSpace D q W (l - D.weightLattice.rootHom η) ≠ ⊥ →
      weightSpace D q V (l - D.weightLattice.rootHom η) ≠ ⊥ := by
    intro η hη
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hη
    exact (Submodule.ne_bot_iff _).2 ⟨x, (weightSpace_submodule W).1 hx, by simpa using hx0⟩
  have hquot : ∀ {η}, weightSpace D q (V ⧸ W) (l - D.weightLattice.rootHom η) ≠ ⊥ →
      weightSpace D q V (l - D.weightLattice.rootHom η) ≠ ⊥ := by
    intro η hη
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hη
    obtain ⟨x, hx, rfl⟩ := h.typeOne.exists_weight_preimage hq _ W.mkQ_surjective hy
    exact (Submodule.ne_bot_iff _).2 ⟨x, hx, fun e => hy0 (by rw [e, map_zero])⟩
  have hVQ := fun η => by
    have := h.finite (l - D.weightLattice.rootHom η)
    exact finrank_weightSpace_add hq h.typeOne W.mkQ W.mkQ_surjective W.ker_mkQ
      (l - D.weightLattice.rootHom η)
  have hKW := fun η => by
    have := hP.finite (l - D.weightLattice.rootHom η)
    exact finrank_weightSpace_add hq hP.typeOne ψ hψ (W := LinearMap.ker ψ) rfl
      (l - D.weightLattice.rootHom η)
  have hKN : (Z.filter fun ξ => ∃ η,
      weightSpace D q (LinearMap.ker ψ) (l - D.weightLattice.rootHom η) ≠ ⊥ ∧ η ≤ ξ).card < N := by
    rw [← hN]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun ξ hξ => ?_).2 ⟨ζ, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hξ ⊢
      obtain ⟨hξZ, η, hη, hle⟩ := hξ
      exact ⟨hξZ, ζ, hζne, (hsupp η hη).1.trans hle⟩
    · exact Finset.mem_filter.2 ⟨hζZ, ζ, hζne, le_rfl⟩
    · rintro hmem
      obtain ⟨-, η, hη, hle⟩ := Finset.mem_filter.1 hmem
      exact (hsupp η hη).2 (le_antisymm hle (hsupp η hη).1)
  obtain ⟨cK, hcK⟩ := ihN _ hKN _ _ _ _ _ _ hKP rfl rfl
  have hQM : (∑ ξ ∈ Z, Module.finrank k
      (weightSpace D q (V ⧸ W) (l - D.weightLattice.rootHom ξ))) < M := by
    rw [← hM]
    refine Finset.sum_lt_sum (fun ξ _ => (Nat.le_add_left _ _).trans_eq (hVQ ξ)) ⟨ζ, hζZ, ?_⟩
    rw [← hVQ ζ]
    refine lt_add_of_pos_left _ ?_
    have := (h.submodule W).finite (l - D.weightLattice.rootHom ζ)
    have : Nontrivial (weightSpace D q W (l - D.weightLattice.rootHom ζ)) :=
      ⟨⟨⟨_, (weightSpace_submodule W (w := ⟨w, hwW⟩)).2 hw⟩, 0,
        fun e => hw0 (congrArg Subtype.val (congrArg Subtype.val e))⟩⟩
    exact Module.finrank_pos
  have hQN : (Z.filter fun ξ => ∃ η,
      weightSpace D q (V ⧸ W) (l - D.weightLattice.rootHom η) ≠ ⊥ ∧ η ≤ ξ).card ≤ N := by
    rw [← hN]
    refine Finset.card_le_card fun ξ hξ => ?_
    rw [Finset.mem_filter] at hξ ⊢
    exact ⟨hξ.1, hξ.2.imp fun η hη => ⟨hquot hη.1, hη.2⟩⟩
  obtain ⟨cQ, hcQ⟩ : ∃ c : (I →₀ ℤ) → ℤ, ∀ η,
      (Module.finrank k (weightSpace D q (V ⧸ W) (l - D.weightLattice.rootHom η)) : ℤ) =
        ∑ ξ ∈ Z, c ξ * Module.finrank k (Pos.degreePart D q (η - ξ)) := by
    rcases lt_or_eq_of_le hQN with hlt | heq
    · exact ihN _ hlt _ _ _ _ _ _ hQP rfl rfl
    · exact ihM _ hQM _ _ _ _ _ hQP heq rfl
  refine ⟨fun ξ => (if ξ = ζ then 1 else 0) - cK ξ + cQ ξ, fun η => ?_⟩
  have e1 := hVQ η
  have e2 := hKW η
  have e3 := Verma.finrank_weightSpace hD hq (q := q) (l := l - D.weightLattice.rootHom ζ) (η - ζ)
  rw [sub_sub, ← map_add, add_sub_cancel] at e3
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hcK, ← hcQ,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos hζZ, ← e3]
  rw [← e1, ← e2]
  push_cast
  ring

end Combination

end Canon.QuantumGroup
