import Canon.RepresentationTheory.Modular.BabyVerma
import Canon.RepresentationTheory.Modular.Weyl.Basic.Sanity
import Mathlib.Algebra.Ring.GeomSum

noncomputable section

universe u w

open LieAlgebra LieModule Module CategoryTheory UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BabyVermaSanity

section Baby

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L] (p : ℕ) (pMap : L → L)
  (χ : Dual K L) (𝔟 : LieSubalgebra K L) (c : LieCharacter K 𝔟)

/-- `𝔟` acts on the generator `v = [1]` of `Z_χ(λ)` by `λ`: `x v = λ(x) v`. -/
theorem babyVerma_generator_smul (x : 𝔟) :
    (ι K (x : L) • Submodule.Quotient.mk 1 : babyVermaModule p pMap χ 𝔟 c) =
      c x • Submodule.Quotient.mk 1 := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    smul_eq_mul, mul_one, Algebra.smul_def, mul_one]
  exact Submodule.subset_span (Or.inl ⟨x, rfl⟩)

/-- The `p`-centre acts on `Z_χ(λ)` through `χ`: `[x^p] = [x^{[p]} + χ(x)^p]` for every `x ∈ 𝔤`. -/
theorem babyVerma_pCenter (x : L) :
    (Submodule.Quotient.mk (ι K x ^ p) : babyVermaModule p pMap χ 𝔟 c) =
      Submodule.Quotient.mk (ι K (pMap x) + algebraMap K _ (χ x ^ p)) := by
  rw [Submodule.Quotient.eq, ← sub_sub]
  exact Submodule.subset_span (Or.inr ⟨x, rfl⟩)

/-- `Z_χ(λ) = 0` when `λ` is incompatible with `χ`: `λ(x)^p - λ(x^{[p]}) ≠ χ(x)^p` for some
`x ∈ 𝔟` with `x^{[p]} ∈ 𝔟`. -/
theorem babyVerma_subsingleton_of_incompatible (x y : 𝔟) (hy : pMap (x : L) = y)
    (hc : c x ^ p - c y ≠ χ x ^ p) : Subsingleton (babyVermaModule p pMap χ 𝔟 c) := by
  let S : Ideal (UniversalEnvelopingAlgebra K L) := Submodule.span _
    (Set.range (fun x : 𝔟 ↦ ι K (x : L) - algebraMap K _ (c x)) ∪
      Set.range fun x : L ↦ ι K x ^ p - ι K (pMap x) - algebraMap K _ (χ x ^ p))
  have h1 : ι K (x : L) ^ p - algebraMap K _ (c x ^ p) ∈ S := by
    rw [map_pow, ← (Algebra.commute_algebraMap_right (c x) (ι K (x : L))).geom_sum₂_mul p]
    exact S.mul_mem_left _ (Submodule.subset_span (Or.inl ⟨x, rfl⟩))
  have h2 : ι K (y : L) - algebraMap K _ (c y) ∈ S := Submodule.subset_span (Or.inl ⟨y, rfl⟩)
  have h3 : ι K (x : L) ^ p - ι K (pMap x) - algebraMap K _ (χ x ^ p) ∈ S :=
    Submodule.subset_span (Or.inr ⟨(x : L), rfl⟩)
  rw [hy] at h3
  have he : algebraMap K (UniversalEnvelopingAlgebra K L) (c x ^ p - c y - χ x ^ p) ∈ S := by
    convert S.add_mem (S.sub_mem h3 h1) h2 using 1
    simp only [map_sub]; abel
  have h1S := S.mul_mem_left (algebraMap K _ (c x ^ p - c y - χ x ^ p)⁻¹) he
  rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hc), map_one] at h1S
  exact Submodule.Quotient.subsingleton_iff.2 ((Ideal.eq_top_iff_one S).2 h1S)

/-- `Z_χ(λ) ≠ 0` when `λ` extends to a character `φ` of `𝔤` with `φ(x)^p - φ(x^{[p]}) = χ(x)^p`. -/
theorem babyVerma_nontrivial_of_character (φ : L →ₗ⁅K⁆ K) (hφc : ∀ x : 𝔟, φ x = c x)
    (hφχ : ∀ x, φ x ^ p - φ (pMap x) = χ x ^ p) : Nontrivial (babyVermaModule p pMap χ 𝔟 c) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro htop
  have hle : Submodule.span (UniversalEnvelopingAlgebra K L)
      (Set.range (fun x : 𝔟 ↦ ι K (x : L) - algebraMap K _ (c x)) ∪
        Set.range fun x : L ↦ ι K x ^ p - ι K (pMap x) - algebraMap K _ (χ x ^ p)) ≤
      RingHom.ker (lift K φ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · simp [hφc]
    · simp [hφχ]
  have h1 := hle (htop ▸ Submodule.mem_top : (1 : UniversalEnvelopingAlgebra K L) ∈ _)
  simp only [RingHom.mem_ker, map_one, one_ne_zero] at h1

/-- The head `L_k(λ) = Z_k(λ) ⧸ Rad Z_k(λ)` has zero radical. -/
theorem babySimple_jacobson_eq_bot :
    Module.jacobson (UniversalEnvelopingAlgebra K L) (babySimpleModule p pMap χ 𝔟 c) = ⊥ :=
  Module.jacobson_quotient_jacobson _ _

/-- `L_k(0) ≠ 0` (restricted, trivial weight): the head of a nonzero cyclic module is nonzero. -/
theorem babySimple_zero_nontrivial : Nontrivial (babySimpleModule p pMap 0 𝔟 0) := by
  have := babyVerma_nontrivial_of_character p pMap 0 𝔟 0 0 (fun _ => rfl) (fun _ => by simp)
  exact Submodule.Quotient.nontrivial_iff.2
    (Module.jacobson_lt_top (UniversalEnvelopingAlgebra K L) (babyVermaModule p pMap 0 𝔟 0)).ne

/-- Degenerate: `L_χ(λ) = 0` when `λ` is incompatible with `χ` (`λ(x)^p - λ(x^{[p]}) ≠ χ(x)^p` for
some `x ∈ 𝔟` with `x^{[p]} ∈ 𝔟`), since then `Z_χ(λ) = 0`. -/
theorem babySimpleModule_subsingleton_of_incompatible (x y : 𝔟) (hy : pMap (x : L) = y)
    (hc : c x ^ p - c y ≠ χ x ^ p) : Subsingleton (babySimpleModule p pMap χ 𝔟 c) := by
  have := babyVerma_subsingleton_of_incompatible p pMap χ 𝔟 c x y hy hc
  refine ⟨fun m m' => ?_⟩
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨m', rfl⟩ := Submodule.Quotient.mk_surjective _ m'
  rw [Subsingleton.elim m m']

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  (H : LieSubalgebra K L) (hH : H ≤ 𝔟) (b : P.Base) (d : M →+ Dual K H)

/-- The Borel character extending the weight `0` is `0`. -/
theorem extendCharacter_zero : extendCharacter H 𝔟 hH 0 = 0 := by
  unfold extendCharacter
  split_ifs with h
  · exact h.unique h.exists.choose_spec (fun x => by simp)
  · rfl

/-- `Z_1 = Z_0(1·0) = Z_0(0) ≠ 0`: the identity's baby Verma module is the trivial-weight one. -/
theorem babyVermaDot_one_nontrivial : Nontrivial (babyVermaDot p pMap 𝔟 H hH b d 1) := by
  have h0 : b.weylDot 1 0 = 0 := by simp [RootPairing.Base.weylDot]
  unfold babyVermaDot
  rw [h0, map_zero, extendCharacter_zero]
  exact babyVerma_nontrivial_of_character p pMap 0 𝔟 0 0 (fun _ => rfl) (fun _ => by simp)

/-- `Z_w` depends on `w` only through the dot orbit point `w·0`. -/
theorem babyVermaDot_congr (w w' : P.weylGroup) (h : b.weylDot w 0 = b.weylDot w' 0) :
    babyVermaDot p pMap 𝔟 H hH b d w = babyVermaDot p pMap 𝔟 H hH b d w' := by
  unfold babyVermaDot; rw [h]

/-- The dot action in `Z_w`: for the `SL₂` root datum, `Z_s = Z_0(d(-2))`, since
`s·0 = -α = -2` (not `s(0) = 0`, nor a constant weight). -/
theorem babyVermaDot_sl2_s (d : ℤ →+ Dual K H) :
    babyVermaDot p pMap 𝔟 H hH (WeylBasicSanity.sl2Base ℤ) d (WeylBasicSanity.s ℤ) =
      babyVermaModule p pMap 0 𝔟 (extendCharacter H 𝔟 hH (d (-2))) := by
  unfold babyVermaDot
  rw [WeylBasicSanity.sl2_weylDot_s]
  norm_num

/-- `L_1 ≠ 0`. -/
theorem babySimpleDot_one_nontrivial : Nontrivial (babySimpleDot p pMap 𝔟 H hH b d 1) := by
  have h0 : b.weylDot 1 0 = 0 := by simp [RootPairing.Base.weylDot]
  unfold babySimpleDot
  rw [h0, map_zero, extendCharacter_zero]
  exact babySimple_zero_nontrivial p pMap 𝔟

/-- `L_w` has zero radical (it is a head, not `Z_w`). -/
theorem babySimpleDot_jacobson_eq_bot (w : P.weylGroup) :
    Module.jacobson (UniversalEnvelopingAlgebra K L) (babySimpleDot p pMap 𝔟 H hH b d w) = ⊥ :=
  Module.jacobson_quotient_jacobson _ _

end Baby

section Milicic

open LieAlgebra.IsKilling

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- In Miličić's `L(λ)`, `𝔥` acts on the image of the generator by `λ - ρ` (not `λ`). -/
theorem simpleHighestWeight_sub_rho_weight (l : Dual K H)
    (hu : ∃! χ : LieCharacter K (standardParabolic H b ∅),
      ∀ x : H, χ ⟨x, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl x.2))⟩ = (l - b.rho) x) (h : H) :
    (ι K (h : L) • Submodule.Quotient.mk (Submodule.Quotient.mk 1 : IsKilling.verma H b (l - b.rho))
      : IsKilling.simpleQuotientVerma H b (l - b.rho)) =
      (l - b.rho) h • Submodule.Quotient.mk (Submodule.Quotient.mk 1) := by
  have hext : extendCharacter H (standardParabolic H b ∅)
      (fun _ hx ↦ LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx))) (l - b.rho) =
      hu.exists.choose := by unfold extendCharacter; exact dif_pos hu
  have hv : (ι K (h : L) • Submodule.Quotient.mk 1 : IsKilling.verma H b (l - b.rho)) =
      (l - b.rho) h • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hext,
      smul_eq_mul, mul_one, Algebra.smul_def, mul_one, ← hu.exists.choose_spec h]
    exact Submodule.subset_span ⟨⟨(h : L), LieSubalgebra.subset_lieSpan (Or.inl (Or.inl h.2))⟩, rfl⟩
  rw [← Submodule.Quotient.mk_smul, hv, Submodule.Quotient.mk_smul]

/-- Every proper submodule of `M(λ - ρ)` dies in Miličić's `L(λ)` (the quotient by the maximal
submodule). -/
theorem simpleHighestWeight_sub_rho_mk_eq_zero (l : Dual K H)
    (N : Submodule (UniversalEnvelopingAlgebra K L) (IsKilling.verma H b (l - b.rho))) (hN : N ≠ ⊤)
    (m : IsKilling.verma H b (l - b.rho)) (hm : m ∈ N) :
    (Submodule.Quotient.mk m : IsKilling.simpleQuotientVerma H b (l - b.rho)) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (le_sSup (α := Submodule _ _) hN hm)

omit [IsKilling K L] [FiniteDimensional K L] in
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

/-- `𝔤` acts by `0` on Miličić's `L(ρ)` (highest weight `ρ - ρ = 0`). -/
theorem simpleHighestWeight_sub_rho_rho_smul (x : L)
    (m : IsKilling.simpleQuotientVerma H b (b.rho - b.rho)) : ι K x • m = 0 := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine vermaModule_smul_mem_supProper _ _ ?_ x m
  rw [sub_self]
  exact extendCharacter_zero (standardParabolic H b ∅) H
    (fun _ hx ↦ LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx)))

end Milicic

section AJS

open DeformedWeightModule

variable {k X : Type*} {A : Type w} [CommRing k] [CommRing A] [Algebra k A] [AddCommMonoid X]
  [DecidableEq X] {U : Type*} [Ring U] [Algebra k U] {U0 Uplus : Subalgebra k U}
  {𝒰 : X → Submodule k U} {τ' : X → U0 →ₐ[k] U0} {π' : U0 →ₐ[k] A} (pr : ↥(U0 ⊔ Uplus) →ₐ[k] U0)
  (hpr : ∀ s, pr (Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus) s) = s)
  (hpr0 : ∀ ν ≠ 0, ∀ u : ↥(U0 ⊔ Uplus), (u : U) ∈ 𝒰 ν → pr u = 0)

/-- `A^μ` sits in degree `μ`: its `μ`-component is everything. -/
theorem borelWeightModule_grading_self (μ : X) :
    (borelWeightModule (τ' := τ') (π' := π') pr hpr hpr0 μ).grading μ = ⊤ := by
  show (if μ = μ then ⊤ else ⊥ : Submodule A A) = ⊤
  rw [if_pos rfl]

/-- `A^μ` has no component in a degree `ν ≠ μ`. -/
theorem borelWeightModule_grading_ne (μ ν : X) (h : ν ≠ μ) :
    (borelWeightModule (τ' := τ') (π' := π') pr hpr hpr0 μ).grading ν = ⊥ := by
  show (if ν = μ then ⊤ else ⊥ : Submodule A A) = ⊥
  rw [if_neg h]

/-- The positive part of nonzero degree kills `A^μ`. -/
theorem borelWeightModule_positive_smul (μ ν : X) (hν : ν ≠ 0) (u : ↥(U0 ⊔ Uplus))
    (hu : (u : U) ∈ 𝒰 ν) (m : A) :
    u • (show (borelWeightModule (τ' := τ') (π' := π') pr hpr hpr0 μ).carrier from m) = 0 := by
  show π' (τ' μ (pr u)) * m = 0
  rw [hpr0 ν hν u hu, map_zero, map_zero, zero_mul]

/-- The element `1` of `A^μ`, the image of which generates `Z_A(μ)`. -/
def gen (μ : X) : (borelWeightModule (τ' := τ') (π' := π') pr hpr hpr0 μ).carrier := (1 : A)

variable (Z : InductionFromBorel.{w} U0 Uplus 𝒰 τ' π') (μ : X)

/-- The generator `1 ⊗ 1` (the unit at `1 ∈ A^μ`) of `Z_A(μ)` has weight `μ`. -/
theorem inducedModule_generator_mem :
    (show Hom _ _ from Z.adj.unit.app (borelWeightModule pr hpr hpr0 μ)).hom (gen pr hpr hpr0 μ) ∈
      (inducedModule pr hpr hpr0 Z μ).grading μ :=
  (show Hom _ _ from Z.adj.unit.app (borelWeightModule pr hpr hpr0 μ)).map_grading μ
    (gen pr hpr hpr0 μ)
    (by show (1 : A) ∈ (if μ = μ then ⊤ else ⊥ : Submodule A A); rw [if_pos rfl]; trivial)

/-- Degenerate: over the zero ring `A`, `Z_A(μ) = 0`. -/
theorem inducedModule_subsingleton [Subsingleton A] :
    Subsingleton (inducedModule pr hpr hpr0 Z μ).carrier :=
  Module.subsingleton A _

variable (N : DeformedWeightModule.{w} 𝒰 U0.val τ' π') (v : N.carrier) (hvμ : v ∈ N.grading μ)
  (hv : ∀ u : ↥(U0 ⊔ Uplus), (u : U) • v = π' (τ' μ (pr u)) • v)

/-- `inducedModuleDesc` sends the generator to `v`: its adjunct `A^μ → Res N` maps `1` to `v`. -/
theorem inducedModuleDesc_generator :
    (show Hom _ _ from Z.adj.homEquiv _ _ (inducedModuleDesc pr hpr hpr0 Z μ N v hvμ hv)).hom
      (gen pr hpr hpr0 μ) = v := by
  unfold inducedModuleDesc
  rw [Equiv.apply_symm_apply]
  exact one_smul A v

/-- Uniqueness: a morphism `Z_A(μ) → N` whose adjunct sends `1` to `v` is `inducedModuleDesc`. -/
theorem inducedModuleDesc_unique (f : Z.functor.obj (borelWeightModule pr hpr hpr0 μ) ⟶ N)
    (hf : (show Hom _ _ from Z.adj.homEquiv _ _ f).hom (gen pr hpr hpr0 μ) = v) :
    f = inducedModuleDesc pr hpr hpr0 Z μ N v hvμ hv := by
  apply (Z.adj.homEquiv _ _).injective
  refine Hom.ext (LinearMap.ext fun (a : A) => ?_)
  have h1 : (show Hom _ _ from Z.adj.homEquiv _ _ f).hom a = a • v :=
    ((congrArg (fun x => (show Hom _ _ from Z.adj.homEquiv _ _ f).hom x) (mul_one a).symm).trans
      ((show Hom _ _ from Z.adj.homEquiv _ _ f).map_smulA a (gen pr hpr hpr0 μ))).trans
      (by rw [hf]; rfl)
  have h2 : (show Hom _ _ from Z.adj.homEquiv _ _
      (inducedModuleDesc pr hpr hpr0 Z μ N v hvμ hv)).hom a = a • v :=
    ((congrArg (fun x => (show Hom _ _ from Z.adj.homEquiv _ _
      (inducedModuleDesc pr hpr hpr0 Z μ N v hvμ hv)).hom x) (mul_one a).symm).trans
      ((show Hom _ _ from Z.adj.homEquiv _ _
        (inducedModuleDesc pr hpr hpr0 Z μ N v hvμ hv)).map_smulA a (gen pr hpr hpr0 μ))).trans
      (by rw [inducedModuleDesc_generator]; rfl)
  exact h1.trans h2.symm

/-- The universal property of `Z_A(μ)` in vectors: `Hom(Z_A(μ), N)` is the set of `v ∈ N_μ` on
which `U⁰U⁺` acts through the character `π ∘ τ_μ ∘ pr` of `A^μ` (`f ↦ f(1 ⊗ 1)`). -/
theorem inducedModule_homEquiv_vectors :
    Nonempty ((inducedModule pr hpr hpr0 Z μ ⟶ N) ≃
      {v : N.carrier // v ∈ N.grading μ ∧
        ∀ u : ↥(U0 ⊔ Uplus), (u : U) • v = π' (τ' μ (pr u)) • v}) := by
  refine ⟨{ toFun := fun f => ⟨(show Hom _ _ from Z.adj.homEquiv _ _ f).hom (gen pr hpr hpr0 μ),
              ?_, ?_⟩
            invFun := fun v => inducedModuleDesc pr hpr hpr0 Z μ N v.1 v.2.1 v.2.2
            left_inv := fun f => (inducedModuleDesc_unique pr hpr hpr0 Z μ N _ _ _ f rfl).symm
            right_inv := fun v => Subtype.ext
              (inducedModuleDesc_generator pr hpr hpr0 Z μ N v.1 v.2.1 v.2.2) }⟩
  · exact (show Hom _ _ from Z.adj.homEquiv _ _ f).map_grading μ (gen pr hpr hpr0 μ)
      (by show (1 : A) ∈ (if μ = μ then ⊤ else ⊥ : Submodule A A); rw [if_pos rfl]; trivial)
  · intro u
    let g : Hom _ _ := Z.adj.homEquiv _ _ f
    exact (g.hom.map_smul u (gen pr hpr hpr0 μ)).symm.trans
      (g.map_smulA (π' (τ' μ (pr u))) (gen pr hpr hpr0 μ))

/-- `T^w(U⁺)` contains `T_w(u)` for `u ∈ U⁺` (image under `T_w`, not `T_w⁻¹`). -/
theorem apply_mem_twistedPositive (T : U ≃ₐ[k] U) (u : U) (hu : u ∈ Uplus) :
    T u ∈ twistedPositive T Uplus :=
  Subalgebra.mem_map.2 ⟨u, hu, rfl⟩

/-- `w = 1`: `T^1(U⁺) = U⁺`. -/
theorem twistedPositive_refl : twistedPositive (AlgEquiv.refl : U ≃ₐ[k] U) Uplus = Uplus := by
  ext x; simp [twistedPositive]

attribute [local instance] TensorProduct.Algebra.module

/-- `L_F(μ)` has zero radical as a `U ⊗ F`-module. -/
theorem inducedModuleHead_jacobson_eq_bot :
    Module.jacobson (U ⊗[ℤ] A) (inducedModuleHead pr hpr hpr0 Z μ) = ⊥ :=
  Module.jacobson_quotient_jacobson _ _

/-- Degenerate: over the zero ring `A`, `L_A(μ) = 0` (a quotient of `Z_A(μ) = 0`). -/
theorem inducedModuleHead_subsingleton [Subsingleton A] :
    Subsingleton (inducedModuleHead pr hpr hpr0 Z μ) := by
  have := inducedModule_subsingleton pr hpr hpr0 Z μ
  refine ⟨fun m m' => ?_⟩
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨m', rfl⟩ := Submodule.Quotient.mk_surjective _ m'
  rw [Subsingleton.elim m m']

/-- `m ∈ Z_F(μ)` dies in `L_F(μ)` iff it lies in every maximal `U ⊗ F`-submodule. -/
theorem inducedModuleHead_mk_eq_zero_iff (m : (inducedModule pr hpr hpr0 Z μ).carrier) :
    (Submodule.Quotient.mk m : inducedModuleHead pr hpr hpr0 Z μ) = 0 ↔
      ∀ N' : Submodule (U ⊗[ℤ] A) (inducedModule pr hpr hpr0 Z μ).carrier, IsCoatom N' →
        m ∈ N' := by
  rw [Submodule.Quotient.mk_eq_zero, Module.jacobson, Submodule.mem_sInf]; rfl

/-- `u ⊗ a` acts on `Z_A(μ)` as `u` after `a`: the `U ⊗ A`-submodules are those stable under `U`
and under `A`. -/
theorem inducedModule_tmul_smul (u : U) (a : A) (m : (inducedModule pr hpr hpr0 Z μ).carrier) :
    (u ⊗ₜ[ℤ] a) • m = u • a • m :=
  rfl

end AJS

section AJSField

open DeformedWeightModule

attribute [local instance] TensorProduct.Algebra.module

variable {k X : Type*} {F : Type w} [CommRing k] [Field F] [Algebra k F] [AddCommMonoid X]
  [DecidableEq X] {U : Type*} [Ring U] [Algebra k U] {U0 Uplus : Subalgebra k U}
  {𝒰 : X → Submodule k U} {τ' : X → U0 →ₐ[k] U0} {π' : U0 →ₐ[k] F} (pr : ↥(U0 ⊔ Uplus) →ₐ[k] U0)
  (hpr : ∀ s, pr (Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus) s) = s)
  (hpr0 : ∀ ν ≠ 0, ∀ u : ↥(U0 ⊔ Uplus), (u : U) ∈ 𝒰 ν → pr u = 0)
  (Z : InductionFromBorel.{w} U0 Uplus 𝒰 τ' π') (μ : X)

/-- Over a field `F`, `L_F(μ) ≠ 0` whenever `Z_F(μ) ≠ 0` (e.g. `Z_F(μ) = F` of rank one, for an
empty root system, `U = U⁰ = k[ℤ]`, `F = k(ℤ)`, where the radical over `U` alone is all of `F`):
`Z_F(μ)` is finite-dimensional over `F`, hence Noetherian over `U ⊗ F`. -/
theorem inducedModuleHead_nontrivial [Nontrivial (inducedModule pr hpr hpr0 Z μ).carrier] :
    Nontrivial (inducedModuleHead pr hpr hpr0 Z μ) := by
  let _ : Algebra F (U ⊗[ℤ] F) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower F (U ⊗[ℤ] F) (inducedModule pr hpr hpr0 Z μ).carrier :=
    ⟨fun a t m => by
      rw [Algebra.smul_def, mul_smul]
      show ((1 : U) ⊗ₜ[ℤ] a) • t • m = a • t • m
      rw [TensorProduct.Algebra.smul_def, one_smul]⟩
  have : IsNoetherian (U ⊗[ℤ] F) (inducedModule pr hpr hpr0 Z μ).carrier :=
    isNoetherian_of_tower F inferInstance
  exact Submodule.Quotient.nontrivial_iff.2 (Module.jacobson_lt_top _ _).ne

/-- `L_F(μ) ≠ 0` when `Z_F(μ)` has rank one over `F`. -/
theorem inducedModuleHead_nontrivial_of_finrank_eq_one
    (h : Module.finrank F (inducedModule pr hpr hpr0 Z μ).carrier = 1) :
    Nontrivial (inducedModuleHead pr hpr hpr0 Z μ) :=
  haveI := Module.nontrivial_of_finrank_eq_succ h
  inducedModuleHead_nontrivial pr hpr hpr0 Z μ

end AJSField

section AJSTorus

open DeformedWeightModule

variable {k X : Type*} {A : Type w} [CommRing k] [CommRing A] [Algebra k A] [AddCommMonoid X]
  [DecidableEq X] {U : Type*} [Ring U] [Algebra k U] {U0 Uplus : Subalgebra k U}
  {𝒰 : X → Submodule k U} {τ' : X → U0 →ₐ[k] U0} {π' : U0 →ₐ[k] A} (pr : ↥(U0 ⊔ Uplus) →ₐ[k] U0)
  (hpr : ∀ s, pr (Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus) s) = s)
  (hpr0 : ∀ ν ≠ 0, ∀ u : ↥(U0 ⊔ Uplus), (u : U) ∈ 𝒰 ν → pr u = 0) (μ : X)

/-- `A^μ ∈ C''_A` sits in degree `μ`. -/
theorem torusWeightModule_grading_self :
    (torusWeightModule (τ' := τ') (π' := π') pr hpr hpr0 μ).grading μ = ⊤ := by
  show (if μ = μ then ⊤ else ⊥ : Submodule A A) = ⊤
  rw [if_pos rfl]

/-- `s ∈ U⁰` acts on `A^μ ∈ C''_A` by `π(τ_μ s)`. -/
theorem torusWeightModule_smul (s : U0) (a : A) :
    s • (show (torusWeightModule (τ' := τ') (π' := π') pr hpr hpr0 μ).carrier from a) =
      (show (torusWeightModule (τ' := τ') (π' := π') pr hpr hpr0 μ).carrier from
        π' (τ' μ s) * a) :=
  rfl

/-- The element `1` of `A^μ ∈ C''_A`. -/
def torusGen : (torusWeightModule (τ' := τ') (π' := π') pr hpr hpr0 μ).carrier := (1 : A)

/-- The generator `1 ⊗ 1` of `Φ_A(μ)` has weight `μ`. -/
theorem torusInducedModule_generator_mem (Φ : InductionFromTorus.{w} U0 𝒰 τ' π') :
    (show Hom _ _ from Φ.adj.unit.app (torusWeightModule pr hpr hpr0 μ)).hom
        (torusGen pr hpr hpr0 μ) ∈ (torusInducedModule pr hpr hpr0 Φ μ).grading μ :=
  (show Hom _ _ from Φ.adj.unit.app (torusWeightModule pr hpr hpr0 μ)).map_grading μ
    (torusGen pr hpr hpr0 μ)
    (by show (1 : A) ∈ (if μ = μ then ⊤ else ⊥ : Submodule A A); rw [if_pos rfl]; trivial)

/-- The generator `1 ⊗ 1` of `Φ'_A(μ)` has weight `μ`. -/
theorem borelInducedModule_generator_mem (Φ' : InductionToBorel.{w} U0 Uplus 𝒰 τ' π') :
    (show Hom _ _ from Φ'.adj.unit.app (torusWeightModule pr hpr hpr0 μ)).hom
        (torusGen pr hpr hpr0 μ) ∈ (borelInducedModule pr hpr hpr0 Φ' μ).grading μ :=
  (show Hom _ _ from Φ'.adj.unit.app (torusWeightModule pr hpr hpr0 μ)).map_grading μ
    (torusGen pr hpr hpr0 μ)
    (by show (1 : A) ∈ (if μ = μ then ⊤ else ⊥ : Submodule A A); rw [if_pos rfl]; trivial)

end AJSTorus

/-- The radical `Rad U` (the meet of the maximal submodules) of `U = ℤ/4` over itself contains
`2`: every maximal ideal of `ℤ/4` is prime and contains `2² = 0`. So `Rad(ℤ/4) ≠ 0`.
Catalogue: rt-def-radical-module. -/
theorem jacobson_zmod_four_two_mem : (2 : ZMod 4) ∈ Module.jacobson (ZMod 4) (ZMod 4) := by
  rw [Module.jacobson, Submodule.mem_sInf]
  intro m hm
  have hmax : Ideal.IsMaximal m := Ideal.isMaximal_def.2 hm
  have h0 : (2 : ZMod 4) ^ 2 ∈ m := by
    rw [show (2 : ZMod 4) ^ 2 = 0 by decide]
    exact m.zero_mem
  exact hmax.isPrime.mem_of_pow_mem 2 h0

/-- The radical of the semisimple module `K²` over a field `K` is `0`: each factor `K` has the
maximal submodule `0`.
Catalogue: rt-def-radical-module. -/
theorem jacobson_fin_two_field_eq_bot (K : Type*) [Field K] :
    Module.jacobson K (Fin 2 → K) = ⊥ := by
  have : (⊥ : Ideal K).IsMaximal := Ideal.bot_isMaximal
  refine Module.jacobson_pi_eq_bot K (fun _ : Fin 2 => K) fun _ => ?_
  show Module.jacobson K K = ⊥
  exact le_bot_iff.mp (Ring.jacobson_le_of_isMaximal ⊥)

end BabyVermaSanity
