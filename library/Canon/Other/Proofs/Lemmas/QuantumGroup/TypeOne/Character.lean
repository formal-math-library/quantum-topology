import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Dimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.SimpleModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylAntisymmetric

/-!
# The character of the simple module of a dominant weight

Weyl's formula. The module of the weight zero is one-dimensional, which inverts the generating
series of the dimensions of the half by a finite element; the reflection symmetry of the modules
makes this element antisymmetric, and so is its product with the character of the module of a
dominant weight `l`, whose only strictly dominant term is then `e^(l + ρ)`.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

universe u w v

variable {I : Type u} {D : CartanDatum I} {k : Type w} [Field k] {q : kˣ}
  {V : Type v} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V]
  (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

variable (D q) in
/-- The dimension of the part of degree `η` of the half, as an integer. -/
def partFinrank (η : I →₀ ℤ) : ℤ := Module.finrank k (Pos.degreePart D q η)

lemma partFinrank_of_not_nonneg {η : I →₀ ℤ} (h : ¬0 ≤ η) : partFinrank D q η = 0 := by
  rw [partFinrank, Pos.degreePart_eq_bot h, finrank_bot, Nat.cast_zero]

lemma partFinrank_zero : partFinrank D q (0 : I →₀ ℤ) = 1 := by
  rw [partFinrank, Pos.degreePart_zero, finrank_span_singleton one_ne_zero, Nat.cast_one]

lemma formalCharacter_coeff [FiniteDimensional k V] (μ : I → ℤ) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    (formalCharacter D q V).coeff μ = Module.finrank k (weightSpace D q V μ) := by
  classical
  have hfin : (Function.support fun ν : I → ℤ =>
      AddMonoidAlgebra.single ν (Module.finrank k (weightSpace D q V ν) : ℤ)).Finite :=
    (finite_weights (V := V) (D := D) hq).subset fun ν hν hbot => hν (by simp [hbot])
  rw [formalCharacter, finsum_eq_sum _ hfin, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Set.Finite.mem_toFinset, Function.mem_support]
  split_ifs with h
  · rfl
  · rw [not_not, AddMonoidAlgebra.single_eq_zero] at h
    exact h.symm

include hq in
/-- The weight multiplicities of an integrable module are stable under the simple reflections. -/
lemma finrank_weightSpace_reflection (hint : IsIntegrable D q V)
    [∀ μ, FiniteDimensional k (weightSpace D q V μ)] (μ : I → ℤ) (i : I) :
    Module.finrank k (weightSpace D q V (D.weightLattice.reflection i μ)) =
      Module.finrank k (weightSpace D q V μ) := by
  obtain ⟨f, hf⟩ := exists_injective_weightSpace_reflection hq hint μ i
  obtain ⟨g, hg⟩ :=
    exists_injective_weightSpace_reflection hq hint (D.weightLattice.reflection i μ) i
  refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_injective hf)
  refine (LinearMap.finrank_le_finrank_of_injective hg).trans_eq ?_
  rw [show D.weightLattice.reflection i μ - D.weightLattice.reflection i μ i •
    D.weightLattice.root i = μ from D.weightLattice.reflection_reflection i μ]

section DominantModule

variable {l : I → ℤ}

include hD hq

/-- A degree where only one singular vector reaches: the multiplicity is the difference of two
dimensions of the half. -/
lemma finrank_weightSpace_dominantModule_of_le (hl : D.weightLattice.IsDominant l) {i : I}
    (hi : l i = 0) (η : I →₀ ℤ) (hle : ∀ j, j ≠ i → η j ≤ l j) :
    (Module.finrank k (weightSpace D q (DominantModule D q l)
        (l - D.weightLattice.rootHom η)) : ℤ) =
      partFinrank D q η - partFinrank D q (η - single i 1) := by
  classical
  have := hD.1
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  set S := singularSubmodule D q l with hSdef
  set T := (Pos.degreePart D q (η - single i 1)).map (LinearMap.mulRight k (theta D q i))
    with hTdef
  set φ : Pos.degreePart D q η →ₗ[k]
      weightSpace D q (DominantModule D q l) (l - D.weightLattice.rootHom η) :=
    (((S.mkQ.restrictScalars k).comp (Verma.mk D q l).toLinearMap).comp
      (Pos.degreePart D q η).subtype).codRestrict _
      fun y => smul_mem_weightSpace_map S.mkQ (Verma.mk_mem_weightSpace y.2) with hφdef
  have hφ : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun x => by
    obtain ⟨y, hy, e⟩ := exists_negHom_smul hv hE hgen hD hq x.2
    refine ⟨⟨y, hy⟩, Subtype.ext (Eq.trans ?_ e)⟩
    rw [← map_smul, Verma.negHom_smul, mul_one]
    rfl
  have hker : (LinearMap.ker φ).map (Pos.degreePart D q η).subtype = T := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨y, hy⟩, hy0, rfl⟩
      have hyS : Verma.mk D q l y ∈ S :=
        (Submodule.Quotient.mk_eq_zero S).1 (congrArg Subtype.val (LinearMap.mem_ker.1 hy0))
      have hleS : S ≤ ⨆ j, LinearMap.range (Verma.desc (singularVector_spec hl hq j).1
          (singularVector_spec hl hq j).2) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        exact Submodule.mem_iSup_of_mem j ⟨Verma.mk D q _ 1, by simp [Verma.desc_mk]⟩
      show y ∈ T
      rw [← Pos.degreeProj_of_mem hy, ← (Verma.mk D q l).symm_apply_apply y]
      refine Submodule.iSup_induction _
        (motive := fun z => Pos.degreeProj D q η ((Verma.mk D q l).symm z) ∈ T) (hleS hyS) ?_
        (by simp) ?_
      · rintro j _ ⟨z, rfl⟩
        obtain ⟨z, rfl⟩ := (Verma.mk D q _).surjective z
        rw [Verma.desc_mk, singularVector, Verma.negHom_smul, LinearEquiv.symm_apply_apply]
        have hdeg : theta D q j ^ ((l j).toNat + 1) ∈
            Pos.degreePart D q (((l j).toNat + 1) • single j 1) := by
          induction ((l j).toNat + 1) with
          | zero => simpa using Pos.one_mem_degreePart
          | succ m ih =>
            rw [pow_succ', succ_nsmul']
            exact Pos.mul_mem_degreePart (Pos.theta_mem_degreePart j) ih
        rw [Pos.degreeProj_mul hdeg]
        rcases eq_or_ne j i with rfl | hj
        · rw [hi, Int.toNat_zero, zero_add, one_nsmul, pow_one]
          exact ⟨_, Pos.degreeProj_mem _ _, rfl⟩
        · have hneg : ¬0 ≤ η - ((l j).toNat + 1) • single j 1 := fun h => by
            have := h j
            have := hle j hj
            have := Int.self_le_toNat (l j)
            simp at *
            omega
          have h0 := Pos.degreeProj_mem (D := D) (q := q) (η - ((l j).toNat + 1) • single j 1) z
          rw [Pos.degreePart_eq_bot hneg, Submodule.mem_bot] at h0
          rw [h0, zero_mul]
          exact zero_mem _
      · intro a b ha hb
        rw [map_add, map_add]
        exact add_mem ha hb
    · rintro _ ⟨y, hy, rfl⟩
      have hyθ : y * theta D q i ∈ Pos.degreePart D q η := by
        simpa using Pos.mul_mem_degreePart hy (Pos.theta_mem_degreePart i)
      refine ⟨⟨_, hyθ⟩, LinearMap.mem_ker.2 (Subtype.ext ?_), rfl⟩
      show S.mkQ (Verma.mk D q l (y * theta D q i)) = 0
      have e : singularVector D q l i = Verma.mk D q l (theta D q i) := by
        rw [singularVector, hi, Int.toNat_zero, zero_add, pow_one]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← Verma.negHom_smul, ← e]
      exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hT : Module.finrank k T = Module.finrank k (Pos.degreePart D q (η - single i 1)) := by
    refine (LinearEquiv.finrank_eq ?_).symm
    refine LinearEquiv.ofBijective (((LinearMap.mulRight k (theta D q i)).comp
      (Pos.degreePart D q (η - single i 1)).subtype).codRestrict T fun y => ⟨y, y.2, rfl⟩) ⟨?_, ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext ?_
      exact Pos.eq_zero_of_mul_theta_eq_zero hq (isNondegenerateAt hq _) y.2
          (congrArg Subtype.val hy)
    · rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have key := φ.finrank_range_add_finrank_ker
  rw [hφ, finrank_top, ← Submodule.finrank_map_subtype_eq _ (LinearMap.ker φ), hker, hT] at key
  rw [partFinrank, partFinrank, ← key]
  push_cast
  ring

lemma finrank_weightSpace_dominantModule_zero (η : I →₀ ℤ) :
    (Module.finrank k (weightSpace D q (DominantModule D q (0 : I → ℤ))
        ((0 : I → ℤ) - D.weightLattice.rootHom η)) : ℤ) = single (0 : I →₀ ℤ) 1 η := by
  classical
  have := hD.1
  have hl : D.weightLattice.IsDominant (0 : I → ℤ) := fun i => by simp
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := (0 : I → ℤ))
  have hb := hasWeightsBelow_of_generated hv hE hgen hq
  rcases eq_or_ne η 0 with rfl | hη
  · have e : weightSpace D q (DominantModule D q (0 : I → ℤ)) (0 : I → ℤ) = Submodule.span k
        {(singularSubmodule D q 0).mkQ (Verma.mk D q 0 1)} :=
      le_antisymm (fun x hx => mem_span_of_mem_weightSpace hv hE hgen hD hq hx)
        ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
    rw [map_zero, sub_zero, e, finrank_span_singleton (generator_ne_zero hl hq)]
    simp
  · suffices h : weightSpace D q (DominantModule D q (0 : I → ℤ))
        ((0 : I → ℤ) - D.weightLattice.rootHom η) = ⊥ by
      rw [h, finrank_bot]; simp [Finsupp.single_eq_of_ne hη]
    by_contra hne
    obtain ⟨η', hη', e⟩ := hb _ hne
    obtain rfl : η = η' := hD.rootHom_injective (sub_right_injective e)
    have h1 := form_le_of_weight hq hD (isIntegrable_dominantModule hq hD) hl hb η hη' hne
    have h2 := hD.2 η hη
    have h3 : D.weightPairing (0 : I → ℤ) η = 0 := by
      simpa using D.weightPairing_smul 0 (0 : I → ℤ) η
    omega

lemma hasCasimirBelow_dominantModule (hl : D.weightLattice.IsDominant l) [Finite I] :
    HasCasimirBelow hD hq l (DominantModule D q l) := by
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  have := finiteDimensional_dominantModule hl hq hD
  exact ⟨isTypeOne_of_generated hv hE hgen, hasWeightsBelow_of_generated hv hE hgen hq,
    fun μ => inferInstance, fun hb η w hw => casimir_of_generated hv hE hgen hD hq hb hw⟩

/-- The differences of neighbouring dimensions of the half are symmetric under the reflection. -/
lemma partFinrank_sub_reflection (i : I) (η : I →₀ ℤ) :
    partFinrank D q (D.simpleReflection i η) -
        partFinrank D q (D.simpleReflection i η - single i 1) =
      partFinrank D q η - partFinrank D q (η - single i 1) := by
  classical
  have := hD.1
  set l : I → ℤ := fun j => if j = i then 0 else max (η j) 0 with hldef
  have hl : D.weightLattice.IsDominant l := fun j => by
    show 0 ≤ l j
    simp only [hldef]; split_ifs <;> simp
  have hi : l i = 0 := if_pos rfl
  have hj : ∀ j, j ≠ i → D.simpleReflection i η j = η j := fun j hj => by
    rw [D.simpleReflection_eq_sub_single, Finsupp.sub_apply, Finsupp.single_eq_of_ne hj, sub_zero]
  have hle : ∀ j, j ≠ i → η j ≤ l j := fun j h => by simp [hldef, h]
  have := finiteDimensional_dominantModule hl hq hD
  rw [← finrank_weightSpace_dominantModule_of_le hD hq hl hi η hle,
    ← finrank_weightSpace_dominantModule_of_le hD hq hl hi (D.simpleReflection i η)
      (fun j h => hj j h ▸ hle j h),
    ← finrank_weightSpace_reflection hq (isIntegrable_dominantModule hq hD)
      (l - D.weightLattice.rootHom η) i]
  rw [map_sub, D.weightLattice.reflection_rootHom, RootDatum.reflection_apply _ i l,
    show D.weightLattice.coroot i l = 0 from hi, zero_smul, sub_zero]

end DominantModule

section Denominator

/-- An element that annihilates the differences of neighbouring dimensions of the half is zero. -/
lemma eq_zero_of_linearCombination_eq_zero {i : I} {e : (I →₀ ℤ) →₀ ℤ}
    (he : ∀ η, linearCombination ℤ
      (fun ζ => partFinrank D q (η - ζ) - partFinrank D q (η - ζ - single i 1)) e = 0) :
    e = 0 := by
  classical
  by_contra hne
  obtain ⟨ξ, hξ, hmin⟩ := e.support.exists_minimal (support_nonempty_iff.2 hne)
  refine mem_support_iff.1 hξ ?_
  have h := he ξ
  rw [linearCombination_apply, Finsupp.sum, Finset.sum_eq_single ξ] at h
  · rwa [sub_self, partFinrank_zero, zero_sub, partFinrank_of_not_nonneg (fun h' => by
      have := h' i; simp at this), sub_zero, smul_eq_mul, mul_one] at h
  · intro ζ hζ hne'
    have h1 : ¬0 ≤ ξ - ζ := fun h' =>
      hne' (le_antisymm (sub_nonneg.1 h') (hmin hζ (sub_nonneg.1 h')))
    rw [partFinrank_of_not_nonneg h1, partFinrank_of_not_nonneg fun h' => h1
      (h'.trans (sub_le_self _ (single_nonneg.2 zero_le_one))), sub_zero, smul_zero]
  · exact fun h => absurd hξ h

include hD hq

/-- The inverse of the generating series of the dimensions of the half is finite and antisymmetric
under the shifted reflections. -/
lemma exists_inverse_partFinrank :
    ∃ c : (I →₀ ℤ) →₀ ℤ, (∀ ζ ∈ c.support, 0 ≤ ζ ∧ D.levelExponent (0 : I → ℤ) ζ = 0) ∧
      (∀ η, linearCombination ℤ (fun ζ => partFinrank D q (η - ζ)) c =
        single (0 : I →₀ ℤ) (1 : ℤ) η) ∧
      ∀ i ξ, c (D.simpleReflection i ξ + single i 1) = -c ξ := by
  classical
  have := hD.1
  have hfin : {ζ : I →₀ ℤ | 0 ≤ ζ ∧ D.levelExponent (0 : I → ℤ) ζ = 0}.Finite :=
    (hD.finite_setOf_levelExponent_nonneg 0).subset fun ζ h => h.2.ge
  obtain ⟨c, hc⟩ := (hasCasimirBelow_dominantModule hD hq (l := (0 : I → ℤ))
    fun i => by simp).exists_combination (Z := hfin.toFinset) fun ζ => hfin.mem_toFinset
  set c' := Finsupp.onFinset hfin.toFinset (fun ζ => if ζ ∈ hfin.toFinset then c ζ else 0)
    fun ζ h => by by_contra hn; exact h (if_neg hn) with hc'
  have hval : ∀ η, linearCombination ℤ (fun ζ => partFinrank D q (η - ζ)) c' =
      single (0 : I →₀ ℤ) (1 : ℤ) η := fun η => by
    rw [← finrank_weightSpace_dominantModule_zero hD hq η, hc,
      linearCombination_onFinset]
    refine Finset.sum_congr rfl fun ζ hζ => ?_
    rw [if_pos hζ, smul_eq_mul, partFinrank]
  refine ⟨c', fun ζ h => hfin.mem_toFinset.1 (Finsupp.support_onFinset_subset h), hval,
    fun i ξ => ?_⟩
  set τ : (I →₀ ℤ) → (I →₀ ℤ) := fun ζ => D.simpleReflection i ζ + single i 1 with hτdef
  have hinv : ∀ ζ, D.simpleReflection i (D.simpleReflection i ζ) = ζ := fun ζ =>
    LinearEquiv.congr_fun (D.simpleReflection_mul_self i) ζ
  have hτ : Function.Involutive τ := fun ζ => by
    simp only [hτdef, map_add, hinv, D.simpleReflection_single_self]
    abel
  have hsum : c' + Finsupp.mapDomain τ c' = 0 := by
    refine eq_zero_of_linearCombination_eq_zero (D := D) (q := q) (i := i) fun η => ?_
    have hsplit : ∀ η, linearCombination ℤ
        (fun ζ => partFinrank D q (η - ζ) - partFinrank D q (η - ζ - single i 1)) c' =
        single (0 : I →₀ ℤ) (1 : ℤ) η - single (0 : I →₀ ℤ) (1 : ℤ) (η - single i 1) := fun η => by
      rw [← hval, ← hval]
      simp only [linearCombination_apply, Finsupp.sum, smul_sub, Finset.sum_sub_distrib,
        sub_right_comm]
    rw [map_add, linearCombination_mapDomain, hsplit]
    have e : (fun ζ => partFinrank D q (η - τ ζ) - partFinrank D q (η - τ ζ - single i 1)) =
        fun ζ => partFinrank D q (D.simpleReflection i (η - single i 1) - ζ) -
          partFinrank D q (D.simpleReflection i (η - single i 1) - ζ - single i 1) := by
      funext ζ
      rw [← partFinrank_sub_reflection hD hq i (η - τ ζ)]
      simp only [hτdef, map_sub, map_add, hinv, D.simpleReflection_single_self]
      abel_nf
    rw [Function.comp_def, e, hsplit]
    have h1 : D.simpleReflection i (η - single i 1) - single i 1 = D.simpleReflection i η := by
      rw [map_sub, D.simpleReflection_single_self]; abel
    have h2 : ∀ x, single (0 : I →₀ ℤ) (1 : ℤ) (D.simpleReflection i x) = single 0 1 x :=
        fun x => by
      simp [Finsupp.single_apply, eq_comm (a := (0 : I →₀ ℤ))]
    rw [h1, h2, h2]
    ring
  have h := DFunLike.congr_fun hsum (τ ξ)
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply hτ.injective, Finsupp.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

end Denominator

include hD hq in
/-- The character of the module of a dominant weight is Weyl's. -/
theorem isWeylCharacter_dominantModule {l : I → ℤ} (hl : D.weightLattice.IsDominant l) :
    D.IsWeylCharacter l (formalCharacter D q (DominantModule D q l)) := by
  classical
  have := hD.1
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  have := finiteDimensional_dominantModule hl hq hD
  have hint := isIntegrable_dominantModule (l := l) hq hD
  have hbelow := hasWeightsBelow_of_generated hv hE hgen hq
  obtain ⟨c₀, hc₀nn, hc₀, hc₀s⟩ := exists_inverse_partFinrank hD hq (D := D) (q := q)
  set φ : (I →₀ ℤ) → (I → ℤ) := fun ζ => D.weylVector - D.weightLattice.rootHom ζ with hφdef
  have hφ : Function.Injective φ := fun a b e => hD.rootHom_injective (sub_right_injective e)
  set P : AddMonoidAlgebra ℤ (I → ℤ) := .ofCoeff (Finsupp.mapDomain φ c₀) with hPdef
  have hφs : ∀ i ζ, φ (D.simpleReflection i ζ + single i 1) =
      D.weightLattice.reflection i (φ ζ) := fun i ζ => by
    simp only [hφdef, map_sub, map_add, D.weightLattice.reflection_rootHom,
      RootDatum.rootHom_single, one_smul]
    rw [RootDatum.reflection_apply _ i D.weylVector,
      show D.weightLattice.coroot i D.weylVector = 1 from rfl, one_smul]
    abel
  have hP : ∀ i μ, P.coeff (D.weightLattice.reflection i μ) = -P.coeff μ := fun i μ => by
    rw [hPdef, AddMonoidAlgebra.coeff_ofCoeff]
    by_cases hμ : μ ∈ Set.range φ
    · obtain ⟨ζ, rfl⟩ := hμ
      rw [← hφs, Finsupp.mapDomain_apply hφ, Finsupp.mapDomain_apply hφ, hc₀s]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hμ, Finsupp.mapDomain_of_notMem_range _ _ fun ⟨ζ,
          e⟩ => hμ
        ⟨_, (hφs i ζ).trans (by rw [e, D.weightLattice.reflection_reflection])⟩, neg_zero]
  set χ := formalCharacter D q (DominantModule D q l) with hχdef
  have hχ : ∀ i μ, χ.coeff (D.weightLattice.reflection i μ) = χ.coeff μ := fun i μ => by
    rw [hχdef, formalCharacter_coeff _ hq, formalCharacter_coeff _ hq,
      finrank_weightSpace_reflection hq hint]
  have hX : ∀ i μ, (χ * P).coeff (D.weightLattice.reflection i μ) = -(χ * P).coeff μ := by
    intro i μ
    have hy : P.coeff = -Finsupp.mapDomain (D.weightLattice.reflection i) P.coeff := by
      ext ν
      have e := Finsupp.mapDomain_apply (D.weightLattice.reflection i).injective P.coeff
        (D.weightLattice.reflection i ν)
      rw [D.weightLattice.reflection_reflection] at e
      rw [Finsupp.neg_apply, e, hP, neg_neg]
    rw [AddMonoidAlgebra.coeff_mul_apply_right, AddMonoidAlgebra.coeff_mul_apply_right]
    conv_lhs => rw [hy]
    rw [Finsupp.sum_neg_index (fun _ => mul_zero _), Finsupp.sum_mapDomain_index_inj
      (D.weightLattice.reflection i).injective]
    simp only [Finsupp.sum, mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← map_sub, hχ]
  have hfin : {ζ : I →₀ ℤ | 0 ≤ ζ ∧ D.levelExponent l ζ = 0}.Finite :=
    (hD.finite_setOf_levelExponent_nonneg l).subset fun ζ h => h.2.ge
  obtain ⟨c, hc⟩ := (hasCasimirBelow_dominantModule hD hq hl).exists_combination
    (Z := hfin.toFinset) fun ζ => hfin.mem_toFinset
  have hcoeff : ∀ η, (χ * P).coeff (l + D.weylVector - D.weightLattice.rootHom η) =
      if η ∈ hfin.toFinset then c η else 0 := fun η => by
    rw [AddMonoidAlgebra.coeff_mul_apply_right, hPdef, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapDomain_index_inj hφ, Finsupp.sum]
    have step : ∀ ζ, χ.coeff (l + D.weylVector - D.weightLattice.rootHom η + -φ ζ) =
        ∑ ξ ∈ hfin.toFinset, c ξ * partFinrank D q (η - ζ - ξ) := fun ζ => by
      rw [hχdef, formalCharacter_coeff _ hq, show l + D.weylVector - D.weightLattice.rootHom η +
        -φ ζ = l - D.weightLattice.rootHom (η - ζ) by simp only [hφdef, map_sub]; module, hc]
      rfl
    simp only [step, Finset.sum_mul]
    rw [Finset.sum_comm]
    have inner : ∀ ξ, ∑ ζ ∈ c₀.support, c ξ * partFinrank D q (η - ζ - ξ) * c₀ ζ =
        if η = ξ then c ξ else 0 := fun ξ => by
      have h := hc₀ (η - ξ)
      rw [linearCombination_apply, Finsupp.sum, Finsupp.single_apply] at h
      simp only [smul_eq_mul] at h
      rw [show (if η = ξ then c ξ else 0) = c ξ * (if (0 : I →₀ ℤ) = η - ξ then 1 else 0) by
        simp [eq_comm (a := (0 : I →₀ ℤ)), sub_eq_zero], ← h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ζ _ => by rw [sub_right_comm]; ring
    simp only [inner, Finset.sum_ite_eq]
  have hbelow' : ∀ μ, (χ * P).coeff μ ≠ 0 →
      ∃ η, 0 ≤ η ∧ μ = l + D.weylVector - D.weightLattice.rootHom η := by
    intro μ hμ
    rw [AddMonoidAlgebra.coeff_mul_apply_right, hPdef, AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapDomain_index_inj hφ] at hμ
    obtain ⟨ζ, hζ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    have hne' := left_ne_zero_of_mul hne
    rw [hχdef, formalCharacter_coeff _ hq, Nat.cast_ne_zero] at hne'
    obtain ⟨η, hη, e⟩ := hbelow _ fun hbot => hne' (by rw [hbot, finrank_bot])
    refine ⟨η + ζ, add_nonneg hη (hc₀nn ζ hζ).1, ?_⟩
    simp only [hφdef] at e
    rw [map_add]
    linear_combination (norm := module) e
  have hone : (χ * P).coeff (l + D.weylVector) = 1 := by
    have h := hcoeff 0
    rw [map_zero, sub_zero] at h
    rw [h, if_pos (hfin.mem_toFinset.2 ⟨le_rfl, by simp⟩)]
    have e := hc 0
    have hw : weightSpace D q (DominantModule D q l) l = Submodule.span k
        {(singularSubmodule D q l).mkQ (Verma.mk D q l 1)} :=
      le_antisymm (fun x hx => mem_span_of_mem_weightSpace hv hE hgen hD hq hx)
        ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
    rw [map_zero, sub_zero, hw, finrank_span_singleton (generator_ne_zero hl hq),
      Finset.sum_eq_single_of_mem 0 (hfin.mem_toFinset.2 ⟨le_rfl, by simp⟩)] at e
    · rw [sub_self, Pos.degreePart_zero, finrank_span_singleton one_ne_zero] at e
      simpa using e.symm
    · intro ζ hζ hne
      rw [Pos.degreePart_eq_bot fun h' => hne
        (le_antisymm (by simpa using h') (hfin.mem_toFinset.1 hζ).1), finrank_bot]
      simp
  have hpos : ∀ j, 0 < (l + D.weylVector) j := fun j => by
    have : 0 ≤ l j := hl j
    simp [CartanDatum.weylVector]; omega
  have hmax : ∀ μ, (χ * P).coeff μ ≠ 0 → (∀ j, 0 < μ j) → μ = l + D.weylVector := by
    intro μ hμ hdom
    obtain ⟨η, hη, rfl⟩ := hbelow' μ hμ
    rw [hcoeff] at hμ
    split_ifs at hμ with h
    · by_cases h0 : η = 0
      · simp [h0]
      have hd : D.weightLattice.IsDominant (l - D.weightLattice.rootHom η) := fun j => by
        have := hdom j
        show 0 ≤ (l - D.weightLattice.rootHom η) j
        simp [CartanDatum.weylVector] at this ⊢
        omega
      exact absurd (hfin.mem_toFinset.1 h).2 (D.levelExponent_pos hl hd hη h0).ne'
    · exact absurd rfl hμ
  have hden : P = D.alternatingSum D.weylVector := by
    refine hD.eq_alternatingSum (fun _ => one_pos) hP ?_ ?_ ?_
    · rw [hPdef, AddMonoidAlgebra.coeff_ofCoeff, show D.weylVector = φ 0 by simp [hφdef],
        Finsupp.mapDomain_apply hφ]
      have h := hc₀ 0
      rw [linearCombination_apply, Finsupp.sum, Finset.sum_eq_single 0] at h
      · simpa [partFinrank_zero] using h
      · intro ζ hζ hne
        rw [partFinrank_of_not_nonneg fun h' => hne
          (le_antisymm (by simpa using h') (hc₀nn ζ hζ).1), smul_zero]
      · intro h0
        rw [notMem_support_iff.1 h0, zero_smul]
    · intro μ hμ
      rw [hPdef, AddMonoidAlgebra.coeff_ofCoeff] at hμ
      obtain ⟨ζ, rfl⟩ : μ ∈ Set.range φ := by
        by_contra h; exact hμ (Finsupp.mapDomain_of_notMem_range _ _ h)
      rw [Finsupp.mapDomain_apply hφ] at hμ
      exact ⟨ζ, (hc₀nn ζ (mem_support_iff.2 hμ)).1, rfl⟩
    · intro μ hμ hdom
      rw [hPdef, AddMonoidAlgebra.coeff_ofCoeff] at hμ
      obtain ⟨ζ, rfl⟩ : μ ∈ Set.range φ := by
        by_contra h; exact hμ (Finsupp.mapDomain_of_notMem_range _ _ h)
      rw [Finsupp.mapDomain_apply hφ] at hμ
      have hnn := hc₀nn ζ (mem_support_iff.2 hμ)
      by_contra hne
      have hζ0 : ζ ≠ 0 := fun e => hne (by simp [hφdef, e])
      have hd : D.weightLattice.IsDominant ((0 : I → ℤ) - D.weightLattice.rootHom ζ) := fun j => by
        have := hdom j
        show 0 ≤ ((0 : I → ℤ) - D.weightLattice.rootHom ζ) j
        simp [hφdef, CartanDatum.weylVector] at this ⊢
        omega
      exact (D.levelExponent_pos (fun i => by simp) hd hnn.1 hζ0).ne' hnn.2
  exact ⟨hD, hl, hden ▸ hD.eq_alternatingSum hpos hX hone hbelow' hmax⟩

end Canon.QuantumGroup
