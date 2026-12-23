import Canon.RepresentationTheory.Modular.BabyVerma.Sanity

noncomputable section
universe u w
open LieAlgebra LieModule Module CategoryTheory UniversalEnvelopingAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
namespace BabyVermaSanity
section Baby
variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L] (p : ℕ) (pMap : L → L)
  (χ : Dual K L) (𝔟 : LieSubalgebra K L) (c : LieCharacter K 𝔟)

/-- Induction, both ways: for every `U_χ(𝔤)`-module `V` (each `x^p - x^{[p]}` acting by `χ(x)^p`),
`f ↦ f[1]` identifies `Hom_{U(𝔤)}(Z_χ(λ), V)` with the `v ∈ V` on which `𝔟` acts by `λ`, so
`babyVermaModule` is `U_χ(𝔤) ⊗_{U_χ(𝔟)} K_λ`. It holds for every `𝔟`, `pMap`, `χ`, `λ`: at a Borel
`𝔟` with `χ|𝔫 = 0`, `χ|𝔱 = AS(λ)` it is the printed `M_ζ`; off that regime the same formula is
taken (and is `0` where `λ` and `χ` are incompatible: `babyVerma_subsingleton_of_incompatible`).
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §3.1.4, unnumbered, p. 13. -/
theorem babyVerma_homEquiv {V : Type*} [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra K L) V]
    (hV : ∀ (x : L) (v : V),
      (ι K x ^ p - ι K (pMap x) - algebraMap K _ (χ x ^ p)) • v = 0) :
    Nonempty ((babyVermaModule p pMap χ 𝔟 c →ₗ[UniversalEnvelopingAlgebra K L] V) ≃
      {v : V // ∀ x : 𝔟,
        ι K (x : L) • v = algebraMap K (UniversalEnvelopingAlgebra K L) (c x) • v}) := by
  let S : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L) :=
    Submodule.span _
      (Set.range (fun x : 𝔟 ↦ ι K (x : L) - algebraMap K _ (c x)) ∪
        Set.range fun x : L ↦ ι K x ^ p - ι K (pMap x) - algebraMap K _ (χ x ^ p))
  have hS : ∀ v : V,
      (∀ x : 𝔟, ι K (x : L) • v = algebraMap K (UniversalEnvelopingAlgebra K L) (c x) • v) →
      S ≤ LinearMap.ker (LinearMap.toSpanSingleton _ V v) := by
    intro v hv
    refine Submodule.span_le.mpr ?_
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul,
        hv x, sub_self]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hV x v]
  refine ⟨{ toFun := fun f => ⟨f (Submodule.Quotient.mk 1), fun x => ?_⟩
            invFun := fun v => S.liftQ (LinearMap.toSpanSingleton _ V v.1) (hS v.1 v.2)
            left_inv := fun f => ?_
            right_inv := fun v => ?_ }⟩
  · have hx : (Submodule.Quotient.mk (ι K (x : L)) : babyVermaModule p pMap χ 𝔟 c) =
        Submodule.Quotient.mk (algebraMap K _ (c x)) :=
      (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ⟨x, rfl⟩))
    rw [← map_smul, ← map_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, hx]
  · refine Submodule.linearMap_qext _ (LinearMap.ext_ring ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.toSpanSingleton_apply, one_smul]
  · refine Subtype.ext ?_
    simp only [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- The restricted case `χ = 0`, `Z = U^{[p]}(𝔤) ⊗_{U^{[p]}(𝔟)} K_λ`: for every restricted module
`V` (`x^p` acting as `x^{[p]}`), `Hom_{U(𝔤)}(Z_0(λ), V)` is the set of `v ∈ V` on which `𝔟` acts by
`λ`. Binds `p` prime, as printed; `pMap` is any map (printed: the `p`-map of `𝔤_k`) and `𝔟` any
subalgebra (printed: a Borel), which the formula does not use.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 4. -/
theorem babyVerma_homEquiv_restricted [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra K L) V]
    (hV : ∀ (x : L) (v : V), ι K x ^ p • v = ι K (pMap x) • v) :
    Nonempty ((babyVermaModule p pMap 0 𝔟 c →ₗ[UniversalEnvelopingAlgebra K L] V) ≃
      {v : V // ∀ x : 𝔟,
        ι K (x : L) • v = algebraMap K (UniversalEnvelopingAlgebra K L) (c x) • v}) :=
  babyVerma_homEquiv p pMap 0 𝔟 c fun x v => by
    rw [LinearMap.zero_apply, zero_pow (Fact.out : p.Prime).ne_zero, map_zero, sub_zero, sub_smul,
      hV, sub_self]

/-- Agrees with the printed `L` (the unique simple homomorphic image of `Z`) where `Z_χ(λ)` has a
unique maximal submodule `M`: then `Rad Z_χ(λ) = M` and the head `babySimpleModule` is simple.
The uniqueness is bound (the print asserts it for the `Z_w`; no PBW here). Where it fails in Lean, as we read it: at
`Z = 0` there is no simple image and the head is `0`
(`babySimpleModule_subsingleton_of_incompatible`); with several maximal submodules the
description, as we formalise it, singles out no module and the head is `Z ⧸ Rad Z`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 4. -/
theorem babySimpleModule_isSimpleModule_of_unique
    (M : Submodule (UniversalEnvelopingAlgebra K L) (babyVermaModule p pMap χ 𝔟 c))
    (hM : IsCoatom M) (huniq : ∀ M', IsCoatom M' → M' = M) :
    Module.jacobson (UniversalEnvelopingAlgebra K L) (babyVermaModule p pMap χ 𝔟 c) = M ∧
      IsSimpleModule (UniversalEnvelopingAlgebra K L) (babySimpleModule p pMap χ 𝔟 c) := by
  have hj : Module.jacobson (UniversalEnvelopingAlgebra K L) (babyVermaModule p pMap χ 𝔟 c) =
      M :=
    le_antisymm (sInf_le hM) (le_sInf fun M' hM' => (huniq M' hM').ge)
  exact ⟨hj, isSimpleModule_iff_isCoatom.mpr (hj ▸ hM)⟩

end Baby
end BabyVermaSanity
end
