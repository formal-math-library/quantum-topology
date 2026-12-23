import Canon.RingTheory.Coalgebra.CartierDuality

open Coalgebra TensorProduct WithConv Topology

/-- `ℕ → ℤ` with the product topology and its coordinate pseudobasis. -/
noncomputable def piNatPseudobasis : Module.Pseudobasis ℤ ℕ (ℕ → ℤ) where
  equivFun := LinearEquiv.refl ℤ _
  eq_induced := by
    show _ = TopologicalSpace.induced id _
    rw [induced_id]

/-- The `ℤ`-module `ℤ` with the indiscrete topology. -/
def IndiscreteInt : Type := ℤ

/-- The additive group of `IndiscreteInt` is that of `ℤ`. -/
instance : AddCommGroup IndiscreteInt := inferInstanceAs (AddCommGroup ℤ)

/-- The `ℤ`-module structure of `IndiscreteInt` is that of `ℤ`. -/
instance : Module ℤ IndiscreteInt := inferInstanceAs (Module ℤ ℤ)

/-- `IndiscreteInt` carries the indiscrete topology. -/
instance : TopologicalSpace IndiscreteInt := ⊤

namespace Module.Pseudobasis

/-- The product `ℤ^ℕ` with the product topology has a pseudobasis (the unit vectors). -/
theorem nonempty_pi : Nonempty (Module.Pseudobasis ℤ ℕ (ℕ → ℤ)) := ⟨piNatPseudobasis⟩

/-- `ℤ` with the indiscrete topology has no pseudobasis: the topology is part of the data. -/
theorem isEmpty_indiscreteInt (I : Type*) : IsEmpty (Module.Pseudobasis ℤ I IndiscreteInt) := by
  refine ⟨fun b ↦ ?_⟩
  have h1 : b.equivFun (1 : ℤ) ≠ 0 := fun h ↦
    one_ne_zero (α := ℤ) (b.equivFun.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, b.equivFun (1 : ℤ) i ≠ 0 := by
    by_contra! h; exact h1 (funext h)
  obtain ⟨S, hS⟩ : ∃ S : Set IndiscreteInt, S = b.equivFun ⁻¹' ((fun g : I → ℤ ↦ g i) ⁻¹' {0}) :=
    ⟨_, rfl⟩
  have key : IsOpen[TopologicalSpace.induced b.equivFun inferInstance] S := by
    rw [hS]; exact isOpen_induced ((isOpen_discrete {(0 : ℤ)}).preimage (continuous_apply i))
  have ho := (congrArg (fun t : TopologicalSpace IndiscreteInt ↦ @IsOpen IndiscreteInt t S)
    b.eq_induced).mpr key
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h | h
  · have h0 : (0 : IndiscreteInt) ∈ S := by simp [hS]
    rw [h] at h0; exact h0
  · have h1 : ((1 : ℤ) : IndiscreteInt) ∈ S := by rw [h]; trivial
    rw [hS] at h1
    exact hi h1

/-- Characterisation (ii) of (37.2.4): if the truncations `I_K`, `K ∈ 𝒦`, form a basis of
neighbourhoods of `0` (and `A ≠ 0`), every finite index set lies in some `K ∈ 𝒦`. -/
theorem exists_mem_superset_of_hasBasis {A R I : Type*} [CommRing A] [Nontrivial A]
    [AddCommGroup R] [Module A R] [TopologicalSpace R] (b : Module.Pseudobasis A I R)
    (𝒦 : Set (Set I)) (h : (nhds (0 : R)).HasBasis (· ∈ 𝒦) fun K ↦ (b.truncation K : Set R))
    (F : Set I) (hF : F.Finite) : ∃ K ∈ 𝒦, F ⊆ K := by
  classical
  have hset : (b.truncation F : Set R) = b.equivFun ⁻¹' (F.pi fun _ ↦ {0}) := by
    ext; simp [Module.Pseudobasis.truncation, Set.mem_pi]
  have key : IsOpen[TopologicalSpace.induced b.equivFun
      (@Pi.topologicalSpace I (fun _ ↦ A) fun _ ↦ ⊥)] (b.equivFun ⁻¹' (F.pi fun _ ↦ {0})) := by
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    exact isOpen_induced (isOpen_set_pi hF fun _ _ ↦ isOpen_discrete _)
  obtain ⟨S, hS⟩ : ∃ S : Set R, S = b.truncation F := ⟨_, rfl⟩
  have ho := (congrArg (fun t : TopologicalSpace R ↦ @IsOpen R t S) b.eq_induced).mpr
    (by rw [hS, hset]; exact key)
  rw [hS] at ho
  obtain ⟨K, hK, hsub⟩ := h.mem_iff.1 (ho.mem_nhds (zero_mem _))
  refine ⟨K, hK, fun i hiF ↦ by_contra fun hiK ↦ ?_⟩
  have hv : b.vec i ∈ b.truncation K := by
    simp only [Module.Pseudobasis.truncation, Module.Pseudobasis.vec, Submodule.mem_comap,
      Submodule.mem_pi, Submodule.mem_bot, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    intro j hj
    rw [Pi.single_apply, if_neg fun (h : j = i) ↦ hiK (h ▸ hj)]
  have := hsub hv
  simp only [SetLike.mem_coe, Module.Pseudobasis.truncation, Submodule.mem_comap,
    Submodule.mem_pi, Submodule.mem_bot, LinearEquiv.coe_coe] at this
  simpa [Module.Pseudobasis.vec] using this i hiF

end Module.Pseudobasis

namespace PseudobasisModuleCat

/-- `ℤ^ℕ` with the product topology is an object of `Mod^T_ℤ`, for the discrete topology of `ℤ`. -/
theorem exists_obj_eq_pi :
    ∃ M : PseudobasisModuleCat.{0, 0} ℤ, M.obj = TopModuleCat.of ℤ (ℕ → ℤ) :=
  ⟨⟨TopModuleCat.of ℤ (ℕ → ℤ), ℕ, ⟨piNatPseudobasis⟩⟩, rfl⟩

end PseudobasisModuleCat

namespace Algebra

/-- The algebra `ℤ^ℕ` (pointwise product, product topology) is an object of `AIT_ℤ`, with the
finite subsets of `ℕ` as directed set. -/
theorem hasPseudobasisIdeals_pi : Algebra.HasPseudobasisIdeals ℤ (ℕ → ℤ) := by
  have htr : ∀ K : Set ℕ, (piNatPseudobasis.truncation K : Set (ℕ → ℤ)) = K.pi fun _ ↦ {0} :=
    fun K ↦ by ext; simp [Module.Pseudobasis.truncation, piNatPseudobasis, Set.mem_pi]
  refine ⟨ℕ, piNatPseudobasis, {K | K.Finite}, fun K hK ↦ hK,
    fun K₁ h₁ K₂ h₂ ↦ ⟨K₁ ∪ K₂, h₁.union h₂, Set.subset_union_left, Set.subset_union_right⟩,
    fun K _ r s hs ↦ ?_, ?_⟩
  · rw [← SetLike.mem_coe, htr] at hs ⊢
    intro i hi
    simp only [Pi.mul_apply, Set.mem_singleton_iff]
    rw [show s i = 0 from hs i hi, mul_zero]
  · have hn : nhds (0 : ℕ → ℤ) = Filter.pi fun _ ↦ pure 0 := by
      rw [nhds_pi, nhds_discrete]; rfl
    rw [hn]
    exact (Filter.hasBasis_pi fun _ ↦ Filter.hasBasis_pure (0 : ℤ)).to_hasBasis
      (fun If hIf ↦ ⟨If.1, hIf.1, (htr _).subset⟩)
      (fun K hK ↦ ⟨(K, fun _ ↦ ()), ⟨hK, fun _ _ ↦ trivial⟩, (htr K).symm.subset⟩)

end Algebra

namespace Coalgebra

/-- The trivial coalgebra `ℤ` (`Δ r = 1 ⊗ r`) is an object of `Clg_ℤ`. -/
theorem hasFiniteSubcoalgebraBasis_self : Coalgebra.HasFiniteSubcoalgebraBasis ℤ ℤ := by
  refine ⟨inferInstance, Unit, Module.Basis.singleton Unit ℤ, {Set.univ}, by simp,
    fun _ _ _ _ ↦ ⟨Set.univ, rfl, Set.subset_univ _, Set.subset_univ _⟩, by simp, ?_⟩
  intro K hK
  rw [Set.mem_singleton_iff] at hK
  subst hK
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨1, (Module.Basis.singleton Unit ℤ).mem_span_image.2 (Set.subset_univ _)⟩ ⊗ₜ ⟨x, hx⟩, ?_⟩
  simp [CommSemiring.comul_apply]

/-- Every element of an object of `Clg_A` lies in a finitely generated subcoalgebra (the
exhaustion by the directed set `𝒦`). -/
theorem HasFiniteSubcoalgebraBasis.exists_fg {A U : Type*} [CommRing A] [AddCommGroup U]
    [Module A U] [Coalgebra A U] (h : Coalgebra.HasFiniteSubcoalgebraBasis A U) (x : U) :
    ∃ N : Submodule A U, N.FG ∧ x ∈ N ∧
      N.map (comul (R := A)) ≤ LinearMap.range (_root_.TensorProduct.map N.subtype N.subtype) := by
  classical
  obtain ⟨-, I, u, 𝒦, hfin, hdir, hcov, hsub⟩ := h
  have hmem : ∀ i, ∃ K ∈ 𝒦, i ∈ K := fun i ↦ by
    have := hcov ▸ Set.mem_univ i
    simpa using this
  choose k hk hik using hmem
  rcases 𝒦.eq_empty_or_nonempty with h𝒦 | ⟨K₀, hK₀⟩
  · have hI : IsEmpty I := ⟨fun i ↦ by simpa [h𝒦] using hk i⟩
    refine ⟨⊥, Submodule.fg_bot, (Submodule.mem_bot A).2
      (u.repr.injective (Finsupp.ext fun i ↦ (IsEmpty.false i).elim)), by simp⟩
  · have : Nonempty 𝒦 := ⟨⟨K₀, hK₀⟩⟩
    obtain ⟨z, hz⟩ := hdir.directed_val.finset_le
      ((u.repr x).support.image fun i ↦ (⟨k i, hk i⟩ : 𝒦))
    exact ⟨_, Submodule.fg_span ((hfin z z.2).image u), u.mem_span_image.2 fun i hi ↦
      hz _ (Finset.mem_image_of_mem _ hi) (hik i), hsub z z.2⟩

/-- In `D(U)` every evaluation `f ↦ f(u)` is continuous into the discrete ring `A`. -/
theorem continuous_cartierDual_eval {A U : Type*} [CommRing A] [AddCommGroup U] [Module A U]
    [Coalgebra A U] (u : U) :
    Continuous[Coalgebra.cartierDualTopology U, ⊥] fun f : WithConv (U →ₗ[A] A) ↦ f u := by
  let _ : TopologicalSpace A := ⊥
  let _ : TopologicalSpace (WithConv (U →ₗ[A] A)) := Coalgebra.cartierDualTopology U
  exact (continuous_apply u).comp continuous_induced_dom

/-- The topology of `D(ℤ^(ℕ))` is not discrete: `{0}` is not open, as every `M_κ`, `κ` finite,
contains a nonzero functional. -/
theorem cartierDualTopology_ne_bot : Coalgebra.cartierDualTopology (A := ℤ) (ℕ →₀ ℤ) ≠ ⊥ := by
  intro h
  have ho : @IsOpen (WithConv ((ℕ →₀ ℤ) →ₗ[ℤ] ℤ)) (Coalgebra.cartierDualTopology (ℕ →₀ ℤ))
      {0} := by
    rw [h]
    let _ : TopologicalSpace (WithConv ((ℕ →₀ ℤ) →ₗ[ℤ] ℤ)) := ⊥
    have : DiscreteTopology (WithConv ((ℕ →₀ ℤ) →ₗ[ℤ] ℤ)) := ⟨rfl⟩
    exact isOpen_discrete _
  rw [Coalgebra.cartierDualTopology] at ho
  obtain ⟨V, hV, hpre⟩ := ho
  have h0 : (0 : WithConv ((ℕ →₀ ℤ) →ₗ[ℤ] ℤ)) ∈
      (fun (f : WithConv ((ℕ →₀ ℤ) →ₗ[ℤ] ℤ)) u ↦ f u) ⁻¹' V := hpre ▸ rfl
  obtain ⟨F, W, hW, hFW⟩ := (isOpen_pi_iff (T := fun _ ↦ ⊥)).1 hV _ h0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ F, i n = 0 :=
    ⟨F.sup (fun i : ℕ →₀ ℤ ↦ i.support.sup id) + 1, fun i hi ↦ by
      by_contra hne
      have h1 := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
      have h2 := Finset.le_sup (f := fun i : ℕ →₀ ℤ ↦ i.support.sup id) hi
      simp only [id] at h1 h2
      omega⟩
  have hf : toConv (Finsupp.lapply n) ∈
      (fun (f : WithConv ((ℕ →₀ ℤ) →ₗ[ℤ] ℤ)) u ↦ f u) ⁻¹' V := by
    refine hFW fun a ha ↦ ?_
    have := (hW a ha).2
    have ha0 : (toConv (Finsupp.lapply (R := ℤ) (M := ℤ) n) : WithConv _) a = 0 := hn a ha
    simp only at this ⊢
    rw [ha0]
    exact this
  rw [hpre, Set.mem_singleton_iff] at hf
  have := congrArg (fun f : WithConv ((ℕ →₀ ℤ) →ₗ[ℤ] ℤ) ↦ f (Finsupp.single n 1)) hf
  simp at this

end Coalgebra

namespace ContinuousLinearMap

/-- A Cartier comultiplication on `D^T(ℤ)`: `μ f = f(1) · (id ⊗ id)`, the transpose of the
multiplication of `ℤ`. -/
noncomputable def intCartierDualComul : CartierDualComul ℤ ℤ where
  comul := LinearMap.toSpanSingleton ℤ _ (ContinuousLinearMap.id ℤ ℤ ⊗ₜ ContinuousLinearMap.id ℤ ℤ)
    ∘ₗ cartierDualCounit
  cartierPairing_comul f r s := by
    have h : f (r * s) = r * s * f 1 := by simpa using map_smul f (r * s) (1 : ℤ)
    rw [h]
    simp [cartierPairing, cartierDualCounit]
    ring

/-- The dual `D^T(ℤ)` admits a Cartier comultiplication (existence in the base case). -/
theorem nonempty_cartierDualComul_int : Nonempty (CartierDualComul ℤ ℤ) :=
  ⟨intCartierDualComul⟩

/-- Counit law at the level of pairings: `⟨μ f, 1 ⊗ s⟩ = f(s)`. -/
theorem CartierDualComul.cartierPairing_one_left {A R : Type*} [CommRing A] [TopologicalSpace A]
    [DiscreteTopology A] [CommRing R] [Algebra A R] [TopologicalSpace R]
    (c : CartierDualComul A R) (f : R →L[A] A) (s : R) : cartierPairing 1 s (c.comul f) = f s := by
  rw [c.cartierPairing_comul, one_mul]

end ContinuousLinearMap
