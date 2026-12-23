import Canon.Other.Proofs.Lemmas.QuantumGroup.BlockLinkage
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylFiltrationCharacter

/-!
# Layers of Weyl filtrations

The highest weights of the steps of a Weyl filtration are the weights of non-zero multiplicity.
They are weights of the module, every maximal weight is one, and those of a direct summand are
among those of the module. A layer of a tensor product `X ⊗ Y` differs from an image of a shifted
layer of `X` under the Weyl group by a weight of `Y`, and it occurs when this happens in one way
only.

## Main statements

* `Canon.LusztigSpecialisation.weylMultiplicity_tensor_eq_sum`
* `Canon.LusztigSpecialisation.exists_of_weylMultiplicity_tensor_ne_zero`
* `Canon.LusztigSpecialisation.weylMultiplicity_tensor_ne_zero`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finsupp Module
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type u} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- A weight of non-zero multiplicity is dominant. -/
lemma isDominant_of_weylMultiplicity_ne_zero {κ : I → ℤ} (h : weylMultiplicity D ζ V κ ≠ 0) :
    D.weightLattice.IsDominant κ := by
  by_contra hc
  exact h (if_neg hc)

/-- A weight of non-zero multiplicity is given by natural numbers. -/
lemma exists_natCast_of_weylMultiplicity_ne_zero {κ : I → ℤ}
    (h : weylMultiplicity D ζ V κ ≠ 0) : ∃ n : I → ℕ, κ = fun i => (n i : ℤ) :=
  ⟨fun i => (κ i).toNat,
    funext fun i => (Int.toNat_of_nonneg (isDominant_of_weylMultiplicity_ne_zero h i)).symm⟩

variable [FiniteDimensional k V]

/-- A weight of non-zero multiplicity is maximal in a subquotient. -/
theorem exists_isTopOfSubquotient_of_weylMultiplicity_ne_zero (hD : D.IsFiniteType)
    (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V) {κ : I → ℤ}
    (h : weylMultiplicity D ζ V κ ≠ 0) :
    ∃ N N' : Submodule (LusztigSpecialisation D ζ) V, IsTopOfSubquotient D ζ V N N' κ := by
  obtain ⟨m, S, h0, hm, hS⟩ := hW
  choose hle n hn using hS
  rw [weylMultiplicity_eq_card hD hV h0 hm n fun j => ⟨hle j, hn j⟩, Nat.cast_ne_zero,
    Nat.card_ne_zero] at h
  obtain ⟨⟨j, rfl⟩⟩ := h.1
  obtain ⟨e⟩ := hn j
  exact ⟨_, _, isTopOfSubquotient_of_equiv hD hV e⟩

/-- A weight of non-zero multiplicity is a weight of the module. -/
theorem weightSpace_ne_bot_of_weylMultiplicity_ne_zero (hD : D.IsFiniteType)
    (hV : IsTypeOne D ζ V) (hW : HasWeylFiltration D ζ V) {κ : I → ℤ}
    (h : weylMultiplicity D ζ V κ ≠ 0) : weightSpace D ζ V κ ≠ ⊥ := by
  obtain ⟨N, N', ⟨u, hu, -, hn⟩, -⟩ :=
    exists_isTopOfSubquotient_of_weylMultiplicity_ne_zero hD hV hW h
  exact (Submodule.ne_bot_iff _).2 ⟨u, hu, fun e => hn (e ▸ N.zero_mem)⟩

/-- A maximal weight has non-zero multiplicity. -/
theorem IsMaximalWeight.weylMultiplicity_ne_zero (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V)
    (hW : HasWeylFiltration D ζ V) {n : I → ℕ}
    (hmax : IsMaximalWeight D ζ V fun i => (n i : ℤ)) :
    weylMultiplicity D ζ V (fun i => (n i : ℤ)) ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hmax.1
  obtain ⟨f, -, hf, hQ⟩ := exists_weylModuleHom_of_isMaximalWeight hD hV hW hmax hv hv0
  set R := LinearMap.range f with hR
  have hq : Function.Surjective R.mkQ := Submodule.mkQ_surjective R
  have : FiniteDimensional k (V ⧸ R) :=
    Module.Finite.of_surjective (R.mkQ.restrictScalars k) hq
  have h1 := weylMultiplicity_of_exact hV hf hq (LinearMap.exact_map_mkQ_range f)
    fun i => (n i : ℤ)
  rw [weylMultiplicity_weylModule hD, if_pos rfl] at h1
  have := hQ.weylMultiplicity_nonneg hD (hV.of_surjective hq)
    fun i => (n i : ℤ)
  omega

/-- The multiplicities of two complementary submodules add up. -/
theorem weylMultiplicity_of_isCompl (hV : IsTypeOne D ζ V)
    {p q : Submodule (LusztigSpecialisation D ζ) V} (h : IsCompl p q) (κ : I → ℤ) :
    weylMultiplicity D ζ V κ = weylMultiplicity D ζ p κ + weylMultiplicity D ζ q κ :=
  weylMultiplicity_of_exact hV p.injective_subtype (Submodule.projectionOnto_surjective h.symm)
    (LinearMap.exact_iff.2 (by rw [Submodule.ker_projectionOnto, Submodule.range_subtype])) κ

/-- The layers of a direct summand are layers of the module. -/
theorem weylMultiplicity_ne_zero_of_isCompl (hD : D.IsFiniteType) (hV : IsTypeOne D ζ V)
    (hW : HasWeylFiltration D ζ V) {p q : Submodule (LusztigSpecialisation D ζ) V}
    (h : IsCompl p q) {κ : I → ℤ} (hκ : weylMultiplicity D ζ p κ ≠ 0) :
    weylMultiplicity D ζ V κ ≠ 0 := by
  have : ∀ r : Submodule (LusztigSpecialisation D ζ) V, FiniteDimensional k r := fun r =>
    Module.Finite.of_injective (r.subtype.restrictScalars k) r.injective_subtype
  rw [weylMultiplicity_of_isCompl hV h]
  have h1 := (hW.of_isCompl hD hV h).weylMultiplicity_nonneg hD (hV.submodule p) κ
  have h2 := (hW.of_isCompl hD hV h.symm).weylMultiplicity_nonneg hD (hV.submodule q) κ
  omega

/-- Each layer lies in an indecomposable direct summand. -/
theorem exists_isCompl_weylMultiplicity_ne_zero (hV : IsTypeOne D ζ V)
    {κ : I → ℤ} (hκ : weylMultiplicity D ζ V κ ≠ 0) :
    ∃ p q : Submodule (LusztigSpecialisation D ζ) V, IsCompl p q ∧
      IsIndecomposableModule (LusztigSpecialisation D ζ) p ∧ weylMultiplicity D ζ p κ ≠ 0 := by
  have : IsArtinian (LusztigSpecialisation D ζ) V := isArtinian_of_tower k inferInstance
  obtain ⟨p, ⟨⟨q, hpq⟩, hp⟩, hmin⟩ := IsArtinian.set_has_minimal
    {p : Submodule (LusztigSpecialisation D ζ) V |
      (∃ q, IsCompl p q) ∧ weylMultiplicity D ζ p κ ≠ 0}
    ⟨⊤, ⟨⊥, isCompl_top_bot⟩, by rwa [weylMultiplicity_congr Submodule.topEquiv]⟩
  have : FiniteDimensional k p :=
    Module.Finite.of_injective (p.subtype.restrictScalars k) p.injective_subtype
  refine ⟨p, q, hpq, ⟨?_, fun a b hab => ?_⟩, hp⟩
  · by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hp (by simp [weylMultiplicity, formalCharacter_of_subsingleton])
  by_contra! hne
  have hlt : ∀ a b : Submodule (LusztigSpecialisation D ζ) p, IsCompl a b → b ≠ ⊥ →
      weylMultiplicity D ζ a κ = 0 := by
    intro a b hab hb
    by_contra ha
    have hle : a.map p.subtype < p := by
      refine lt_of_le_of_ne (Submodule.map_subtype_le p a) fun e => hb ?_
      rw [← hab.symm.inf_eq_bot, inf_eq_left.2]
      intro x _
      obtain ⟨y, hy, hyx⟩ := e.ge x.2
      rwa [← Subtype.ext hyx]
    refine hmin (a.map p.subtype) ⟨⟨b.map p.subtype ⊔ q, ?_, ?_⟩, ?_⟩ hle
    · have hd : Disjoint (a.map p.subtype) (b.map p.subtype) :=
        Submodule.disjoint_map p.injective_subtype hab.disjoint
      refine hd.disjoint_sup_right_of_disjoint_sup_left ?_
      rw [← Submodule.map_sup, hab.sup_eq_top, Submodule.map_subtype_top]
      exact hpq.disjoint
    · rw [codisjoint_iff, ← sup_assoc, ← Submodule.map_sup, hab.sup_eq_top,
        Submodule.map_subtype_top, hpq.sup_eq_top]
    · rwa [← weylMultiplicity_congr (Submodule.equivMapOfInjective p.subtype p.injective_subtype a)]
  rw [weylMultiplicity_of_isCompl (hV.submodule p) hab, hlt a b hab hne.2,
    hlt b a hab.symm hne.1] at hp
  exact hp rfl

/-- The multiplicities of a tensor product `X ⊗ Y` from those of `X` and the weights of `Y`. -/
theorem weylMultiplicity_tensor_eq_sum (hD : D.IsFiniteType) [Fintype D.weightLattice.weylGroup]
    {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (hX : IsTypeOne D ζ X)
    (hXW : HasWeylFiltration D ζ X) (hY : IsTypeOne D ζ Y) {κ : I → ℤ}
    (hκ : D.weightLattice.IsDominant κ) :
    ∃ S : Finset (I → ℤ), (∀ σ, σ ∈ S ↔ weylMultiplicity D ζ X σ ≠ 0) ∧
      weylMultiplicity D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) κ =
        ∑ σ ∈ S, weylMultiplicity D ζ X σ * ∑ w : D.weightLattice.weylGroup,
          (LinearEquiv.det w.1 : ℤ) *
            finrank k (weightSpace D ζ Y (κ + D.weylVector - w.1 (σ + D.weylVector))) := by
  classical
  obtain ⟨c, hc, hcm, e⟩ := hXW.formalCharacter_eq_sum hD hX
  refine ⟨c.support, fun σ => by rw [mem_support_iff, hcm], ?_⟩
  rw [weylMultiplicity, if_pos hκ, formalCharacter_tensor hX hY, mul_comm (formalCharacter D ζ X),
    mul_assoc, e, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [smul_mul_assoc, (hD.weylCharacter_spec (hc σ hσ)).2.2, mul_smul_comm,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hcm, CartanDatum.alternatingSum,
    finsum_eq_sum_of_fintype, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [AddMonoidAlgebra.coeff_mul_single_apply, formalCharacter_coeff, ← sub_eq_add_neg,
    mul_comm]

/-- A layer of `X ⊗ Y` differs from the image of a shifted layer of `X` under the Weyl group by a
weight of `Y`. -/
theorem exists_of_weylMultiplicity_tensor_ne_zero (hD : D.IsFiniteType)
    {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (hX : IsTypeOne D ζ X)
    (hXW : HasWeylFiltration D ζ X) (hY : IsTypeOne D ζ Y) {κ : I → ℤ}
    (h : weylMultiplicity D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) κ ≠ 0) :
    ∃ σ, weylMultiplicity D ζ X σ ≠ 0 ∧ ∃ w ∈ D.weightLattice.weylGroup,
      weightSpace D ζ Y (κ + D.weylVector - w (σ + D.weylVector)) ≠ ⊥ := by
  have := hD.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  obtain ⟨S, hS, e⟩ := weylMultiplicity_tensor_eq_sum hD hX hXW hY
    (isDominant_of_weylMultiplicity_ne_zero h)
  rw [e] at h
  obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  exact ⟨σ, (hS σ).1 hσ, w.1, w.2, fun hb => hw (by rw [hb, finrank_bot, Nat.cast_zero, mul_zero])⟩

/-- If a shifted layer of `X` is the only image of a layer that differs from `κ + ρ` by a weight of
`Y`, then `κ` is a layer of `X ⊗ Y`. -/
theorem weylMultiplicity_tensor_ne_zero (hD : D.IsFiniteType)
    {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (hX : IsTypeOne D ζ X)
    (hXW : HasWeylFiltration D ζ X) (hY : IsTypeOne D ζ Y) {κ σ : I → ℤ}
    (hκ : D.weightLattice.IsDominant κ) (hσ : weylMultiplicity D ζ X σ ≠ 0)
    (hw : weightSpace D ζ Y (κ - σ) ≠ ⊥)
    (honly : ∀ σ', weylMultiplicity D ζ X σ' ≠ 0 → ∀ w ∈ D.weightLattice.weylGroup,
      weightSpace D ζ Y (κ + D.weylVector - w (σ' + D.weylVector)) ≠ ⊥ →
        w (σ' + D.weylVector) = σ + D.weylVector) :
    weylMultiplicity D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) κ ≠ 0 := by
  have := hD.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  obtain ⟨S, hS, e⟩ := weylMultiplicity_tensor_eq_sum hD hX hXW hY hκ
  have hpos : ∀ {σ'}, weylMultiplicity D ζ X σ' ≠ 0 → ∀ i, 0 < (σ' + D.weylVector) i :=
    fun {σ'} h i => by
      have : 0 ≤ σ' i := isDominant_of_weylMultiplicity_ne_zero h i
      simp [CartanDatum.weylVector]
      omega
  have honly' : ∀ σ', weylMultiplicity D ζ X σ' ≠ 0 → ∀ w : D.weightLattice.weylGroup,
      weightSpace D ζ Y (κ + D.weylVector - w.1 (σ' + D.weylVector)) ≠ ⊥ → σ' = σ ∧ w = 1 := by
    intro σ' h' w hb
    have e' := honly σ' h' w.1 w.2 hb
    have hw1 : w.1 = 1 := hD.eq_one_of_apply_pos w.2 (hpos h') (e' ▸ hpos hσ)
    rw [hw1] at e'
    exact ⟨add_right_cancel (show σ' + D.weylVector = σ + D.weylVector from e'), Subtype.ext hw1⟩
  rw [e, Finset.sum_eq_single σ (fun σ' h' hne => mul_eq_zero_of_right _ <|
      Finset.sum_eq_zero fun w _ => mul_eq_zero_of_right _ <| Nat.cast_eq_zero.2 <|
        Submodule.finrank_eq_zero.2 <| by_contra fun hb => hne (honly' σ' ((hS σ').1 h') w hb).1)
    fun h' => absurd ((hS σ).2 hσ) h',
    Finset.sum_eq_single (1 : D.weightLattice.weylGroup) (fun w _ hne => mul_eq_zero_of_right _ <|
      Nat.cast_eq_zero.2 <| Submodule.finrank_eq_zero.2 <| by_contra fun hb =>
        hne (honly' σ hσ w hb).2)
    fun h' => absurd (Finset.mem_univ _) h']
  refine mul_ne_zero hσ (mul_ne_zero (Units.ne_zero _) (Nat.cast_ne_zero.2 fun h0 => hw ?_))
  rw [show ((1 : D.weightLattice.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (σ + D.weylVector) =
    σ + D.weylVector from rfl, add_sub_add_right_eq_sub] at h0
  exact Submodule.finrank_eq_zero.1 h0

end Canon.LusztigSpecialisation

end
