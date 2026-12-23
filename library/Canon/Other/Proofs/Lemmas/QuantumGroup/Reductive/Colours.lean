import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Level
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Invariants

/-!
# The colours of the integral representations of a reductive group

The colours are the highest weights that occur in integral representations, each with an integral
representation of least level in which it occurs and an idempotent up to a scalar cutting out a
summand of that highest weight. Every representation is, up to a scalar, a sum of colours of at
most its level, and non-zero invariants pair to non-zero numbers.

## Main definitions

* `Canon.RepQFd.ColourFamily`: such a choice of colours.

## Main statements

* `Canon.RepQFd.nonempty_colourFamily`
* `Canon.RepQFd.ColourFamily.exists_decomposition`
* `Canon.RepQFd.exists_pairing_ne_zero`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.RepQFd

open WeightRepresentation
open RootDatum (weightNorm)

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  [Module.Free ℤ X] [Module.Finite ℤ X] {d : ℕ}

/-- The weight of a highest weight vector of an extension has norm at most the level. -/
theorem weightNorm_weight_le {V : RepQFd R d} (h : (extension V).HighestVector) :
    weightNorm h.weight ≤ level V := by
  obtain ⟨c, hc, v, hv⟩ := exists_smul_eq_tmul h.vec
  refine weightNorm_le_level (v := v) (mem_weightSpace_of_tmul (hv ▸ Submodule.smul_mem _ _ h.mem))
    fun h0 => h.ne_zero ?_
  rw [h0, TensorProduct.tmul_zero] at hv
  exact (smul_eq_zero.1 hv).resolve_left (by simpa using hc)

variable (R d) in
/-- A choice of colours: for each highest weight an object, an endomorphism cutting out a summand
of that weight, and for each level the finite set of weights that occur at it. -/
structure ColourFamily where
  /-- The object of a weight. -/
  obj : X → RepQFd R d
  /-- The idempotent up to a scalar of a weight. -/
  proj : ∀ μ, obj μ ⟶ obj μ
  /-- The scalar of the idempotent of a weight. -/
  scalar : X → ℤ[T;T⁻¹]
  scalar_ne_zero : ∀ μ, scalar μ ≠ 0
  proj_comp : ∀ μ, proj μ ≫ proj μ = scalar μ • proj μ
  /-- The weights that occur at a level. -/
  colours : ℕ → Finset X
  colours_mono : Monotone colours
  zero_mem : ∀ N, (0 : X) ∈ colours N
  level_obj : ∀ {N μ}, μ ∈ colours N → level (obj μ) ≤ N
  weightNorm_le : ∀ {N μ}, μ ∈ colours N → weightNorm μ ≤ N
  weight_mem : ∀ (V : RepQFd R d) (h : (extension V).HighestVector), h.weight ∈ colours (level V)
  exists_isColour : ∀ {N μ}, μ ∈ colours N → ∃ w₀, IsColour (obj μ) (proj μ) (scalar μ) μ w₀
  exists_generator : ∀ {N μ}, μ ∈ colours N → ∃ (h : (extension (obj μ)).HighestVector)
    (p : extension (obj μ) ⟶ h.rep), h.weight = μ ∧ h.generated.incl ≫ p = 𝟙 _ ∧
      mapBaseChange (FractionRing ℤ[T;T⁻¹]) (proj μ).hom =
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (scalar μ) • (p ≫ h.generated.incl)
  isDominant : ∀ {N μ}, μ ∈ colours N → R.IsDominant μ

/-- The vector `1` of the unit as a highest weight vector of its extension. -/
def unitHighestVector : (extension (𝟙_ (RepQFd R d))).HighestVector where
  weight := 0
  vec := (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹])
  ne_zero h := one_ne_zero (α := ℤ[T;T⁻¹]) (tmul_one_injective (K := FractionRing ℤ[T;T⁻¹])
    (V := WeightRepresentation.unit R (rootVariable ^ d : ℤ[T;T⁻¹]ˣ))
    (h.trans (TensorProduct.tmul_zero _ _).symm))
  mem := (𝟙_ (RepQFd R d)).obj.tmul_mem_baseChangeWeightSpace _ 1
    (mem_unit_weightSpace_zero R _ (1 : ℤ[T;T⁻¹]))
  E_eq_zero _ := (LinearMap.baseChange_tmul _ _ _).trans (TensorProduct.tmul_zero _ _)

/-- Colour families exist. -/
theorem nonempty_colourFamily (hD : D.IsFiniteType) (hd : 0 < d) :
    Nonempty (ColourFamily R d) := by
  classical
  let Occurs : ℕ → X → Prop := fun N μ =>
    ∃ V : RepQFd R d, level V ≤ N ∧ ∃ h : (extension V).HighestVector, h.weight = μ
  have data : ∀ μ : X, ∃ (W : RepQFd R d) (e : W ⟶ W) (r : ℤ[T;T⁻¹]), r ≠ 0 ∧ e ≫ e = r • e ∧
      ∀ hμ : ∃ N, Occurs N μ, level W ≤ Nat.find hμ ∧ (∃ w₀, IsColour W e r μ w₀) ∧
        R.IsDominant μ ∧
        ∃ (h : (extension W).HighestVector) (p : extension W ⟶ h.rep), h.weight = μ ∧
          h.generated.incl ≫ p = 𝟙 _ ∧ mapBaseChange (FractionRing ℤ[T;T⁻¹]) e.hom =
            algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) r • (p ≫ h.generated.incl) := by
    intro μ
    by_cases hμ : ∃ N, Occurs N μ
    · obtain ⟨V, hV, h, rfl⟩ := Nat.find_spec hμ
      obtain ⟨e, r, w₀, p, hc, hp, he⟩ := exists_isColour hD hd h
      exact ⟨V, e, r, hc.scalar_ne_zero, hc.comp_self, fun _ =>
        ⟨hV, ⟨w₀, hc⟩, isDominant_weight hd h, h, p, rfl, hp, he⟩⟩
    · refine ⟨𝟙_ _, 0, 1, one_ne_zero, ?_, fun h => absurd h hμ⟩
      rw [Limits.comp_zero, smul_zero]
  choose W e r hr hcomp hdata using data
  let colours : ℕ → Finset X := fun N =>
    (finite_setOf_weightNorm_le N).toFinset.filter (Occurs N)
  have hmem : ∀ {N μ}, μ ∈ colours N → ∃ h : ∃ N, Occurs N μ, Nat.find h ≤ N := fun {N μ} h =>
    ⟨⟨N, (Finset.mem_filter.1 h).2⟩, Nat.find_le (Finset.mem_filter.1 h).2⟩
  have hocc : ∀ {N} (V : RepQFd R d) (h : (extension V).HighestVector), level V ≤ N →
      h.weight ∈ colours N := fun {N} V h hN => Finset.mem_filter.2
    ⟨Set.Finite.mem_toFinset _ |>.2 ((weightNorm_weight_le h).trans hN), V, hN, h, rfl⟩
  exact ⟨
    { obj := W
      proj := e
      scalar := r
      scalar_ne_zero := hr
      proj_comp := hcomp
      colours := colours
      colours_mono := fun M N hMN μ h => by
        obtain ⟨V, hV, h', rfl⟩ := (Finset.mem_filter.1 h).2
        exact hocc V h' (hV.trans hMN)
      zero_mem := fun N =>
        hocc (N := N) _ unitHighestVector (level_unit.le.trans (Nat.zero_le N))
      level_obj := fun {N μ} h => by
        obtain ⟨hμ, hle⟩ := hmem h
        exact ((hdata μ hμ).1).trans hle
      weightNorm_le := fun {N μ} h =>
        ((finite_setOf_weightNorm_le N).mem_toFinset).1 (Finset.mem_filter.1 h).1
      weight_mem := fun V h => hocc V h le_rfl
      exists_isColour := fun {N μ} h => (hdata μ (hmem h).1).2.1
      exists_generator := fun {N μ} h => (hdata μ (hmem h).1).2.2.2
      isDominant := fun {N μ} h => (hdata μ (hmem h).1).2.2.1 }⟩

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Morphisms of extensions over a common denominator. -/
theorem exists_common_denominator {m : ℕ} {V W : Fin m → RepQFd R d}
    (f : ∀ k, extension (V k) ⟶ extension (W k)) :
    ∃ c : ℤ[T;T⁻¹], c ≠ 0 ∧ ∃ g : ∀ k, V k ⟶ W k, ∀ k,
      mapBaseChange (FractionRing ℤ[T;T⁻¹]) (g k).hom =
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) c • f k := by
  choose c hc g hg using fun k => exists_smul_eq_mapBaseChange (f k)
  refine ⟨∏ k, c k, Finset.prod_ne_zero_iff.2 fun k _ => hc k,
    fun k => ⟨(∏ l ∈ Finset.univ.erase k, c l) • g k⟩, fun k => ?_⟩
  change mapBaseChange _ ((∏ l ∈ Finset.univ.erase k, c l) • g k) = _
  rw [mapBaseChange_smul, ← hg, smul_smul, ← map_mul,
    Finset.prod_erase_mul _ _ (Finset.mem_univ k)]

/-- Up to a scalar every representation is a sum of colours of at most its level. -/
theorem ColourFamily.exists_decomposition (F : ColourFamily R d) (hD : D.IsFiniteType)
    (hd : 0 < d) (V : RepQFd R d) :
    ∃ (c : ℤ[T;T⁻¹]) (m : ℕ) (a : Fin m → X) (p : ∀ k, V ⟶ F.obj (a k))
      (i : ∀ k, F.obj (a k) ⟶ V), c ≠ 0 ∧ (∀ k, a k ∈ F.colours (level V)) ∧
        c • 𝟙 V = ∑ k, p k ≫ F.proj (a k) ≫ i k := by
  have hq := extension_parameter_pow_ne_one hd
  obtain ⟨m, h, p, hsum⟩ := exists_sum_eq_id hD hq (extension V)
  choose g q hgw hgq hge using fun k => F.exists_generator (F.weight_mem V (h k))
  let φ := fun k => ((h k).nonempty_iso hD hq (g k) (hgw k).symm).some
  obtain ⟨c₁, hc₁, P, hP⟩ := exists_common_denominator
    (V := fun _ => V) (W := fun k => F.obj (h k).weight)
    (fun k => p k ≫ (φ k).hom ≫ (g k).generated.incl)
  obtain ⟨c₂, hc₂, Q, hQ⟩ := exists_common_denominator
    (V := fun k => F.obj (h k).weight) (W := fun _ => V)
    (fun k => q k ≫ (φ k).inv ≫ (h k).generated.incl)
  refine ⟨c₁ * c₂ * ∏ k, F.scalar (h k).weight, m, fun k => (h k).weight,
    fun k => (∏ l ∈ Finset.univ.erase k, F.scalar (h l).weight) • P k, Q,
    mul_ne_zero (mul_ne_zero hc₁ hc₂) (Finset.prod_ne_zero_iff.2 fun k _ => F.scalar_ne_zero _),
    fun k => F.weight_mem V (h k),
    InducedCategory.hom_ext (mapBaseChange_injective (K := FractionRing ℤ[T;T⁻¹]) ?_)⟩
  let Φ : (V ⟶ V) →+ (extension V ⟶ extension V) :=
    { toFun := fun f => mapBaseChange (FractionRing ℤ[T;T⁻¹]) f.hom
      map_zero' := hom_ext (LinearMap.baseChange_zero (A := FractionRing ℤ[T;T⁻¹]))
      map_add' := fun f f' => mapBaseChange_add _ f.hom f'.hom }
  change Φ _ = Φ _
  rw [map_sum]
  have hterm : ∀ k, Φ (((∏ l ∈ Finset.univ.erase k, F.scalar (h l).weight) • P k) ≫
      F.proj (h k).weight ≫ Q k) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (c₁ * c₂ * ∏ l, F.scalar (h l).weight) •
        (p k ≫ (h k).generated.incl) := fun k => by
    change mapBaseChange _ (((∏ l ∈ Finset.univ.erase k, F.scalar (h l).weight) • (P k).hom) ≫
      (F.proj (h k).weight).hom ≫ (Q k).hom) = _
    rw [Linear.smul_comp, mapBaseChange_smul, mapBaseChange_comp, mapBaseChange_comp, hP, hQ, hge]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, reassoc_of% hgq,
      Iso.hom_inv_id_assoc]
    congr 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    simp only [map_mul]
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.smul_sum, hsum]
  change mapBaseChange _ ((c₁ * c₂ * ∏ k, F.scalar (h k).weight) • 𝟙 V.obj) = _
  rw [mapBaseChange_smul, mapBaseChange_id]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- A non-zero morphism into the unit pairs with an invariant to a non-zero number. -/
theorem exists_pairing_ne_zero (hD : D.IsFiniteType) (hd : 0 < d) {V : RepQFd R d}
    (ψ : V ⟶ 𝟙_ (RepQFd R d)) (hψ : ψ ≠ 0) : ∃ φ : 𝟙_ (RepQFd R d) ⟶ V, φ ≫ ψ ≠ 0 := by
  classical
  have hq := extension_parameter_pow_ne_one hd
  set f := mapBaseChange (FractionRing ℤ[T;T⁻¹]) ψ.hom with hf
  obtain ⟨m, h, p, hsum⟩ := exists_sum_eq_id hD hq (extension V)
  obtain ⟨k, hk⟩ : ∃ k, (h k).generated.incl ≫ f ≠ 0 := by
    by_contra! h0
    refine hψ (InducedCategory.hom_ext (mapBaseChange_injective (K := FractionRing ℤ[T;T⁻¹]) ?_))
    change f = mapBaseChange _ 0
    rw [← Category.id_comp f, ← hsum, Preadditive.sum_comp]
    simp only [Category.assoc, h0, Limits.comp_zero, Finset.sum_const_zero]
    exact (hom_ext (LinearMap.baseChange_zero (A := FractionRing ℤ[T;T⁻¹]))).symm
  have hfv : f.toLinearMap (h k).vec ≠ 0 := fun e0 =>
    hk ((h k).hom_ext_vec (by
      change f.toLinearMap (h k).vec = (0 : (h k).rep ⟶ _).toLinearMap (h k).self.vec
      rw [e0, zero_toLinearMap, LinearMap.zero_apply]))
  have hw : (h k).weight = 0 := by
    by_contra hne
    refine hfv ?_
    have hmem := f.map_mem _ _ (h k).mem
    have hbot : (𝟙_ (RepQFd R d)).obj.baseChangeWeightSpace (FractionRing ℤ[T;T⁻¹])
        (h k).weight ≤ ⊥ := fun y hy =>
      (𝟙_ (RepQFd R d)).obj.mem_of_mem_baseChangeWeightSpace _ LinearMap.id (fun x hx => by
        rw [show (𝟙_ (RepQFd R d)).obj.weightSpace (h k).weight = ⊥ from
          unit_weightSpace_eq_bot R _ hne, Submodule.mem_bot] at hx
        rw [hx, TensorProduct.tmul_zero]
        exact Submodule.zero_mem _) hy
    exact (Submodule.mem_bot _).1 (hbot hmem)
  obtain ⟨c, hc, v, hv⟩ := exists_smul_eq_tmul (h k).vec
  have hcK : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) c ≠ 0 := by simpa using hc
  have hinv : V.obj.IsInvariant v := ⟨hw ▸ mem_weightSpace_of_tmul
    (hv ▸ Submodule.smul_mem _ _ (h k).mem), fun i => ⟨apply_eq_zero_of_baseChange _ (by
      rw [← hv, map_smul, show (V.obj.E i).baseChange _ (h k).vec = 0 from (h k).E_eq_zero i,
        smul_zero]), apply_eq_zero_of_baseChange _ (by
      rw [← hv, map_smul, show (V.obj.F i).baseChange _ (h k).vec = 0 from
        F_eq_zero_of_weight_eq_zero hd (h k) hw i, smul_zero])⟩⟩
  refine ⟨⟨V.obj.invariantHom hinv⟩, fun e0 => hfv ?_⟩
  have e1 : ψ.hom.toLinearMap ((1 : ℤ[T;T⁻¹]) • v) = 0 :=
    LinearMap.congr_fun (congrArg (fun g : 𝟙_ (RepQFd R d) ⟶ 𝟙_ _ => g.hom.toLinearMap) e0)
      (1 : ℤ[T;T⁻¹])
  rw [one_smul] at e1
  have e2 : f.toLinearMap (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) c • (h k).vec) = 0 := by
    rw [hv]
    change ψ.hom.toLinearMap.baseChange _ (1 ⊗ₜ v) = 0
    rw [LinearMap.baseChange_tmul, e1, TensorProduct.tmul_zero]
  rw [map_smul, smul_eq_zero] at e2
  exact e2.resolve_left hcK

end Canon.RepQFd

end
