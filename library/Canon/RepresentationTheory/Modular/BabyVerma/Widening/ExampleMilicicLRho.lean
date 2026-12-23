import Canon.RepresentationTheory.Modular.BabyVerma

noncomputable section

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BabyVermaExample

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra LieAlgebra.IsKilling

section General

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

/-- In `M(0)` (Borel character `0`), `x m` lies in the sum of the proper submodules for every
`x ∈ 𝔤`: it lies in the image of the augmentation ideal `ker ε`, which misses the generator. -/
theorem vermaModule_smul_mem_supProper (𝔟 : LieSubalgebra K L) (c : LieCharacter K 𝔟)
    (hc : c = 0) (x : L) (m : inducedCharacterModule 𝔟 c) :
    ι K x • m ∈ Submodule.supProper (UniversalEnvelopingAlgebra K L) (inducedCharacterModule 𝔟 c) := by
  subst hc
  let S : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L) :=
    Submodule.span _ (Set.range fun x : 𝔟 ↦ ι K (x : L) - algebraMap K _ ((0 : LieCharacter K 𝔟) x))
  have hS : S ≤ RingHom.ker (counitAlgHom K L) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, LieHom.zero_apply, map_zero, sub_zero,
      counitAlgHom, lift_ι_apply]
  let N : Submodule (UniversalEnvelopingAlgebra K L) (inducedCharacterModule 𝔟 0) :=
    Submodule.map S.mkQ (RingHom.ker (counitAlgHom K L))
  have hN : N ≠ ⊤ := by
    intro htop
    obtain ⟨k, hk, hk1⟩ := (Submodule.mem_map.1
      (htop ▸ Submodule.mem_top : (Submodule.Quotient.mk 1 : inducedCharacterModule 𝔟 0) ∈ N))
    have h1 : k - 1 ∈ RingHom.ker (counitAlgHom K L) := hS ((Submodule.Quotient.eq S).1 hk1)
    rw [RingHom.mem_ker] at hk h1
    rw [map_sub, hk, map_one, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  refine le_sSup (α := Submodule _ _) hN (Submodule.mem_map.2 ⟨ι K x * u, ?_, ?_⟩)
  swap
  · rw [Submodule.mkQ_apply, ← smul_eq_mul, Submodule.Quotient.mk_smul]
  rw [RingHom.mem_ker, map_mul]
  simp only [counitAlgHom, lift_ι_apply, LieHom.zero_apply, zero_mul]

/-- The Borel character extending the weight `0` is `0`. -/
theorem extendCharacter_zero (H 𝔟 : LieSubalgebra K L) (hH : H ≤ 𝔟) :
    extendCharacter H 𝔟 hH 0 = 0 := by
  unfold extendCharacter
  split_ifs with h
  · exact h.unique h.exists.choose_spec
      (fun x => by simp only [LieHom.zero_apply, LinearMap.zero_apply])
  · rfl

/-- `M(0) ≠ 0` for any `𝔟`: the augmentation kills the defining ideal but not `1`. -/
theorem vermaModule_zero_nontrivial (𝔟 : LieSubalgebra K L) : Nontrivial (inducedCharacterModule 𝔟 0) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro htop
  have hle : Submodule.span (UniversalEnvelopingAlgebra K L)
      (Set.range fun x : 𝔟 ↦ ι K (x : L) - algebraMap K _ ((0 : LieCharacter K 𝔟) x)) ≤
      RingHom.ker (counitAlgHom K L) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, LieHom.zero_apply, map_zero, sub_zero,
      counitAlgHom, lift_ι_apply]
  have h1 := hle (htop ▸ Submodule.mem_top : (1 : UniversalEnvelopingAlgebra K L) ∈ _)
  simp only [RingHom.mem_ker, map_one, one_ne_zero] at h1

/-- The Verma module of the weight `0` is nonzero, for any `H ≤ 𝔟`. -/
theorem vermaModuleOfWeight_zero_nontrivial (H 𝔟 : LieSubalgebra K L) (hH : H ≤ 𝔟) :
    Nontrivial (vermaModuleOfWeight H 𝔟 hH 0) := by
  unfold vermaModuleOfWeight
  rw [extendCharacter_zero]
  exact vermaModule_zero_nontrivial _

end General

section Killing

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- `𝔤` acts by `0` on Miličić's `L(ρ)`, whose highest weight is `ρ - ρ = 0`. -/
theorem rho_smul (x : L) (m : IsKilling.simpleQuotientVerma H b (b.rho - b.rho)) : ι K x • m = 0 := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine vermaModule_smul_mem_supProper _ _ ?_ x m
  rw [sub_self]
  exact extendCharacter_zero H (standardParabolic H b ∅)
    (fun _ hx ↦ LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx)))

/-- `U(𝔤)` acts on Miličić's `L(ρ)` through the augmentation: `u m = ε(u) m`. -/
theorem rho_smul_eq_counit (u : UniversalEnvelopingAlgebra K L)
    (m : IsKilling.simpleQuotientVerma H b (b.rho - b.rho)) : u • m = counitAlgHom K L u • m := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom K L t = u := RingCon.mkₐ_surjective _ u
  induction t using TensorAlgebra.induction generalizing m with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul, Algebra.algebraMap_self,
      RingHom.id_apply]
  | ι x =>
    change ι K x • m = counitAlgHom K L (ι K x) • m
    rw [rho_smul]
    simp only [counitAlgHom, lift_ι_apply, LieHom.zero_apply, zero_smul]
  | mul a c ha hc =>
    rw [map_mul, map_mul, mul_smul, hc, ← algebraMap_smul (UniversalEnvelopingAlgebra K L),
      ← mul_smul, ← Algebra.commutes, mul_smul, ha, algebraMap_smul, smul_smul, mul_comm]
  | add a c ha hc =>
    rw [map_add, map_add, add_smul, add_smul, ha, hc]

/-- Miličić's `L(ρ)` is spanned by the image of the generator of `M(0)`: its dimension is at
most `1`, under the section's hypotheses. -/
theorem finrank_rho_le_one :
    Module.finrank K (IsKilling.simpleQuotientVerma H b (b.rho - b.rho)) ≤ 1 := by
  refine finrank_le_one (Submodule.Quotient.mk (Submodule.Quotient.mk 1)) fun w => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  refine ⟨counitAlgHom K L u, ?_⟩
  rw [← rho_smul_eq_counit]
  simp only [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- Miličić's `L(ρ)`, when nonzero, is one-dimensional: it is spanned by the image of the
generator of `M(0)`. -/
theorem finrank_rho_of_nontrivial [Nontrivial (IsKilling.simpleQuotientVerma H b (b.rho - b.rho))] :
    Module.finrank K (IsKilling.simpleQuotientVerma H b (b.rho - b.rho)) = 1 := by
  let v : IsKilling.simpleQuotientVerma H b (b.rho - b.rho) :=
    Submodule.Quotient.mk (Submodule.Quotient.mk 1)
  have hspan : ∀ w : IsKilling.simpleQuotientVerma H b (b.rho - b.rho),
      ∃ c : K, c • v = w := by
    intro w
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    refine ⟨counitAlgHom K L u, ?_⟩
    rw [← rho_smul_eq_counit]
    simp only [v, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hv : v ≠ 0 := by
    intro h0
    obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne (IsKilling.simpleQuotientVerma H b (b.rho - b.rho))
    obtain ⟨c₁, rfl⟩ := hspan w₁
    obtain ⟨c₂, rfl⟩ := hspan w₂
    exact hne (by rw [h0, smul_zero, smul_zero])
  exact (finrank_eq_one_iff_of_nonzero' v hv).2 hspan

end Killing

/-- The zero Lie algebra over `ℚ`. -/
def L0 : Type := Unit

/-- The zero group. -/
instance : AddCommGroup L0 := inferInstanceAs (AddCommGroup PUnit)
/-- The zero `ℚ`-vector space. -/
instance : Module ℚ L0 := inferInstanceAs (Module ℚ PUnit)
/-- `L0` has one element. -/
instance : Subsingleton L0 := inferInstanceAs (Subsingleton PUnit)

/-- The zero bracket. -/
instance : LieRing L0 where
  bracket _ _ := 0
  add_lie _ _ _ := Subsingleton.elim _ _
  lie_add _ _ _ := Subsingleton.elim _ _
  lie_self _ := Subsingleton.elim _ _
  leibniz_lie _ _ _ := Subsingleton.elim _ _

/-- `L0` is a Lie algebra over `ℚ`. -/
instance : LieAlgebra ℚ L0 where
  lie_smul _ _ _ := Subsingleton.elim _ _

/-- `L0` is finite-dimensional (of dimension `0`). -/
instance : FiniteDimensional ℚ L0 := ⟨⟨∅, by
  ext x
  simp only [Finset.coe_empty, Submodule.span_empty, Subsingleton.elim x 0, zero_mem]⟩⟩

/-- `L0` is abelian. -/
instance : IsLieAbelian L0 := ⟨fun _ _ => Subsingleton.elim _ _⟩

/-- The Killing form of `L0` is nondegenerate (vacuously: the space is `0`). -/
instance : IsKilling ℚ L0 := ⟨by ext x; simp only [Subsingleton.elim x 0, zero_mem]⟩

/-- `⊤` acts triangularizably on `L0`. -/
instance : IsTriangularizable ℚ (⊤ : LieSubalgebra ℚ L0) L0 :=
  ⟨fun _ => by ext x; simp only [Subsingleton.elim x 0, zero_mem]⟩

/-- The (empty) base of the empty root system of the zero Lie algebra. -/
def b0 : (rootSystem (⊤ : LieSubalgebra ℚ L0)).Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := by
    exfalso; apply i.1.genWeightSpace_ne_bot; ext x; simp only [Subsingleton.elim x 0, zero_mem]
  coroot_mem_or_neg_mem i := by
    exfalso; apply i.1.genWeightSpace_ne_bot; ext x; simp only [Subsingleton.elim x 0, zero_mem]

/-- In `U(0)` every element is the scalar `ε(u)`. -/
theorem L0_eq_algebraMap (u : UniversalEnvelopingAlgebra ℚ L0) :
    u = algebraMap ℚ _ (counitAlgHom ℚ L0 u) := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℚ L0 t = u := RingCon.mkₐ_surjective _ u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]; rfl
  | ι x =>
    change ι ℚ x = algebraMap ℚ _ (counitAlgHom ℚ L0 (ι ℚ x))
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  | mul a c ha hc => rw [map_mul, map_mul, map_mul, ← ha, ← hc]
  | add a c ha hc => rw [map_add, map_add, map_add, ← ha, ← hc]

/-- For the zero Lie algebra every nonzero submodule of `M(μ)` is everything, so the sum of the
proper submodules is `0`. -/
theorem supProper_verma_L0 (μ : Dual ℚ (⊤ : LieSubalgebra ℚ L0)) :
    Submodule.supProper (UniversalEnvelopingAlgebra ℚ L0)
      (IsKilling.verma (⊤ : LieSubalgebra ℚ L0) b0 μ) = ⊥ := by
  refine sSup_eq_bot.2 fun N hN => ?_
  by_contra hne
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hr : counitAlgHom ℚ L0 u ≠ 0 := by
    intro h0
    apply hm0
    rw [L0_eq_algebraMap u, h0, map_zero, Submodule.Quotient.mk_zero]
  apply hN
  rw [eq_top_iff]
  intro v _
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  set r := counitAlgHom ℚ L0 u with hrdef
  have hu : u = algebraMap ℚ _ r := L0_eq_algebraMap u
  have hw : w = (w * algebraMap ℚ _ r⁻¹) * u := by
    rw [hu, mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, mul_one]
  rw [hw, ← smul_eq_mul, Submodule.Quotient.mk_smul]
  exact N.smul_mem _ hm

/-- For the zero Lie algebra over `ℚ`, Miličić's `L(λ)` is nonzero for every `λ` (the only `λ`
is `0 = ρ`). -/
theorem simpleHighestWeight_sub_rho_L0_nontrivial (l : Dual ℚ (⊤ : LieSubalgebra ℚ L0)) :
    Nontrivial (IsKilling.simpleQuotientVerma (⊤ : LieSubalgebra ℚ L0) b0 (l - b0.rho)) := by
  have hl : l - b0.rho = 0 :=
    LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  unfold IsKilling.simpleQuotientVerma
  rw [hl, supProper_verma_L0, Submodule.Quotient.nontrivial_iff]
  have : Nontrivial (IsKilling.verma (⊤ : LieSubalgebra ℚ L0) b0 0) :=
    vermaModuleOfWeight_zero_nontrivial _ _ _
  exact bot_ne_top

/-- For the zero Lie algebra over `ℚ`, Miličić's `L(ρ)` is one-dimensional (not `0`). -/
theorem finrank_simpleHighestWeight_sub_rho_L0 :
    Module.finrank ℚ (IsKilling.simpleQuotientVerma (⊤ : LieSubalgebra ℚ L0) b0 (b0.rho - b0.rho)) =
      1 := by
  have := simpleHighestWeight_sub_rho_L0_nontrivial b0.rho
  exact finrank_rho_of_nontrivial _ b0

end BabyVermaExample
