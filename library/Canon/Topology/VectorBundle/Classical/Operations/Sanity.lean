import Canon.Topology.VectorBundle.Classical.Operations
import Canon.CategoryTheory.Linear.TwoVectorSpace.KapranovVoevodsky
import Mathlib.LinearAlgebra.ExteriorPower.Basis

open Bundle Topology Complex

noncomputable section

namespace Bundle

/-- A map into the total space of a trivial bundle `X × F` is continuous when its base and fibre
components are. -/
private theorem continuous_trivial_mk {Y X F : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace F] {f : Y → X} {g : Y → F} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => (⟨f y, g y⟩ : TotalSpace F (Trivial X F)) :=
  (Trivial.isInducing_toProd X F).continuous_iff.2 (hf.prodMk hg)

namespace VectorBundleEnd

/-- The zero map is an endomorphism of the trivial line bundle `X × 𝕜`, injective on no fibre:
an endomorphism need not be an automorphism. Catches a definition asking the fibre maps to be
invertible.
Catalogue: ht-def-vector-bundle-endomorphism. -/
theorem exists_not_injective (𝕜 : Type*) [NontriviallyNormedField 𝕜] (X : Type*)
    [TopologicalSpace X] :
    ∃ a : VectorBundleEnd 𝕜 𝕜 (Trivial X 𝕜), ∀ x, ¬ Function.Injective (a.fiberMap x) := by
  have hp : Continuous fun p : TotalSpace 𝕜 (Trivial X 𝕜) => (p.proj, p.snd) :=
    (Trivial.isInducing_toProd X 𝕜).continuous
  refine ⟨⟨fun _ => 0, ?_⟩, fun x h => ?_⟩
  · exact continuous_trivial_mk (g := fun _ => (0 : 𝕜)) hp.fst continuous_const
  · exact zero_ne_one (α := 𝕜) (h (a₁ := (0 : 𝕜)) (a₂ := (1 : 𝕜))
    (by simp only [LinearMap.zero_apply]))

/-- No endomorphism of the trivial line bundle `ℝ × ℝ` is `0` on the fibre over `0` and the
identity on every other fibre: the total map of an endomorphism is continuous. Catches a
definition dropping continuity (a bare family of fibrewise linear maps).
Catalogue: ht-def-vector-bundle-endomorphism. -/
theorem not_exists_fiberMap_eq_ite :
    ¬ ∃ a : VectorBundleEnd ℝ ℝ (Trivial ℝ ℝ),
      ∀ x, a.fiberMap x = if x = 0 then 0 else LinearMap.id := by
  rintro ⟨a, ha⟩
  have hp : Continuous fun p : TotalSpace ℝ (Trivial ℝ ℝ) => (p.proj, p.snd) :=
    (Trivial.isInducing_toProd ℝ ℝ).continuous
  have hc : Continuous fun x : ℝ => (a.fiberMap x (1 : ℝ) : ℝ) :=
    hp.snd.comp (a.continuous_toFun.comp
      (continuous_trivial_mk (g := fun _ => (1 : ℝ)) continuous_id continuous_const))
  have ho := (isOpen_Iio (a := (1 / 2 : ℝ))).preimage hc
  have hs : (fun x : ℝ => (a.fiberMap x (1 : ℝ) : ℝ)) ⁻¹' Set.Iio (1 / 2) = {0} := by
    ext x
    by_cases hx : x = 0
    · simp only [ha, hx, one_div, Set.mem_preimage, ↓reduceIte, LinearMap.zero_apply,
        Set.mem_Iio, inv_pos, Nat.ofNat_pos, Set.mem_singleton_iff]
    · simp only [ha, hx, one_div, Set.mem_preimage, ↓reduceIte, LinearMap.id_coe, id_eq,
        Set.mem_Iio, Set.mem_singleton_iff, iff_false, not_lt]
      exact inv_le_one_of_one_le₀ one_le_two
  exact not_isOpen_singleton (0 : ℝ) (hs ▸ ho)

/-- The endomorphism `(z, v) ↦ (z, z v)` of the trivial complex line bundle `ℂ × ℂ → ℂ`: over
`z` the fibre map is multiplication by `z`, zero over `0` and invertible elsewhere, so it is
neither the zero endomorphism nor an automorphism.
Catalogue: ht-def-vector-bundle-endomorphism. -/
def complexLineMulEnd_prepWitness : VectorBundleEnd ℂ ℂ (Trivial ℂ ℂ) where
  fiberMap z := z • LinearMap.id
  continuous_toFun := by
    have h : Continuous fun p : ℂ × ℂ => (p.1, p.1 * p.2) :=
      continuous_fst.prodMk (continuous_fst.mul continuous_snd)
    convert (Trivial.homeomorphProd ℂ ℂ).symm.continuous.comp
      (h.comp (Trivial.homeomorphProd ℂ ℂ).continuous) using 1
    funext p
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, Function.comp_apply]
    rfl

/-- The fibre map of `complexLineMulEnd_prepWitness` over `z` is multiplication by `z`.
Catalogue: ht-def-vector-bundle-endomorphism. -/
theorem complexLineMulEnd_prepWitness_fiberMap_apply (z v : ℂ) :
    complexLineMulEnd_prepWitness.fiberMap z v = z * v :=
  rfl

/-- `complexLineMulEnd_prepWitness` is not an automorphism: its fibre map over `0` is not
injective.
Catalogue: ht-def-vector-bundle-endomorphism. -/
theorem complexLineMulEnd_prepWitness_not_injective_zero :
    ¬ Function.Injective (complexLineMulEnd_prepWitness.fiberMap 0) := fun h =>
  zero_ne_one (h (a₁ := (0 : ℂ)) (a₂ := 1)
    (by simp [complexLineMulEnd_prepWitness_fiberMap_apply]))

/-- `complexLineMulEnd_prepWitness` is bijective on every fibre over `z ≠ 0`, so it is not the
zero endomorphism.
Catalogue: ht-def-vector-bundle-endomorphism. -/
theorem complexLineMulEnd_prepWitness_bijective {z : ℂ} (hz : z ≠ 0) :
    Function.Bijective (complexLineMulEnd_prepWitness.fiberMap z) := by
  refine ⟨fun v w h => ?_, fun w => ⟨z⁻¹ * w, ?_⟩⟩
  · simpa [complexLineMulEnd_prepWitness_fiberMap_apply, hz] using h
  · simp [complexLineMulEnd_prepWitness_fiberMap_apply, hz]

end VectorBundleEnd

namespace ConjugateBundle

/-- Complex conjugation `ℂ̄ → ℂ`, `z ↦ z̄`, is `ℂ`-linear. -/
private def conjEquiv : ConjugateSpace ℂ ≃ₗ[ℂ] ℂ where
  toFun v := starRingEnd ℂ (ConjugateSpace.toConj.symm v)
  invFun z := ConjugateSpace.toConj (starRingEnd ℂ z)
  map_add' v w := map_add (starRingEnd ℂ) (ConjugateSpace.toConj.symm v)
    (ConjugateSpace.toConj.symm w)
  map_smul' c v := by
    change starRingEnd ℂ (starRingEnd ℂ c * ConjugateSpace.toConj.symm v) =
      c * starRingEnd ℂ (ConjugateSpace.toConj.symm v)
    rw [map_mul, Complex.conj_conj]
  left_inv v := by simp only [Complex.conj_conj, Equiv.apply_symm_apply]
  right_inv z := by simp only [Equiv.symm_apply_apply, Complex.conj_conj]

/-- The conjugate of the trivial complex line bundle `ε¹_ℂ = X × ℂ` is isomorphic to `ε¹_ℂ`, by
fibrewise complex conjugation `z ↦ z̄`. Its proof uses that `z ↦ z̄` is
`ℂ`-linear `ℂ̄ → ℂ`, which fails if the scalars of `Ē` are not conjugated.
Catalogue: ht-def-conjugate-bundle. -/
theorem nonempty_iso_trivial (X : Type*) [TopologicalSpace X] :
    Nonempty (VectorBundleIso ℂ (ConjugateSpace ℂ) (ConjugateBundle (Trivial X ℂ)) ℂ
      (Trivial X ℂ)) := by
  have hp : Continuous fun p : TotalSpace ℂ (Trivial X ℂ) => (p.proj, p.snd) :=
    (Trivial.isInducing_toProd X ℂ).continuous
  exact ⟨{ fiberEquiv := fun _ => conjEquiv
           continuous_toFun := continuous_trivial_mk (F := ℂ) hp.fst
             (Complex.continuous_conj.comp hp.snd)
           continuous_invFun := continuous_trivial_mk (F := ℂ) hp.fst
             (Complex.continuous_conj.comp hp.snd) }⟩

/-- Over a nonempty base, the identity of the total space of `ε¹_ℂ` is not an isomorphism
`ε¹_ℂ ≅ ε̄¹_ℂ`: in `ε̄¹_ℂ` one has `i · 1 = -i`. Catches `Ē = E` (scalars not conjugated).
Catalogue: ht-def-conjugate-bundle. -/
theorem not_exists_iso_toConj (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ¬ ∃ h : VectorBundleIso ℂ ℂ (Trivial X ℂ) (ConjugateSpace ℂ) (ConjugateBundle (Trivial X ℂ)),
      ∀ x v, h.fiberEquiv x v = ConjugateSpace.toConj v := by
  rintro ⟨h, hh⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 := (h.fiberEquiv x).map_smul I (1 : ℂ)
  rw [hh, hh] at h1
  change (I : ℂ) * 1 = starRingEnd ℂ I * 1 at h1
  rw [Complex.conj_I, mul_one, mul_one] at h1
  have h2 : I - -I = 0 := by rw [← h1, sub_self]
  rw [sub_neg_eq_add, ← two_mul, mul_eq_zero] at h2
  exact h2.elim (fun h => two_ne_zero h) Complex.I_ne_zero

end ConjugateBundle

namespace ConjugateSpaceSanity

/-- In the conjugate of a complex space the scalar `c` acts as `conj c` did. -/
theorem smul_toConj {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) (v : V) :
    c • ConjugateSpace.toConj v = ConjugateSpace.toConj (starRingEnd ℂ c • v) :=
  rfl

/-- In `ℂ̄` one has `I • 1 = -I`, and not `I`. -/
theorem I_smul_toConj_one :
    Complex.I • ConjugateSpace.toConj (1 : ℂ) = ConjugateSpace.toConj (-Complex.I) ∧
      Complex.I • ConjugateSpace.toConj (1 : ℂ) ≠ ConjugateSpace.toConj Complex.I := by
  have h : Complex.I • ConjugateSpace.toConj (1 : ℂ) = ConjugateSpace.toConj (-Complex.I) := by
    change ConjugateSpace.toConj (starRingEnd ℂ Complex.I * 1) = _
    rw [Complex.conj_I, mul_one]
  refine ⟨h, fun h' => ?_⟩
  have h'' : -Complex.I = Complex.I := ConjugateSpace.toConj.injective (h.symm.trans h')
  simp [neg_eq_iff_add_eq_zero] at h''

/-- Addition and norm are those of the space. -/
theorem add_norm_toConj {V : Type*} [NormedAddCommGroup V] (v w : V) :
    ConjugateSpace.toConj v + ConjugateSpace.toConj w = ConjugateSpace.toConj (v + w) ∧
      ‖ConjugateSpace.toConj v‖ = ‖v‖ :=
  ⟨rfl, rfl⟩

/-- The conjugate space agrees with `Module.Conjugate`, the conjugate module over a star ring:
the identity of the underlying group is linear. -/
theorem exists_linearEquiv_moduleConjugate (V : Type*) [AddCommGroup V] [Module ℂ V] :
    ∃ e : ConjugateSpace V ≃ₗ[ℂ] Module.Conjugate V,
      ∀ v, e (ConjugateSpace.toConj v) = Module.Conjugate.toConjugate v :=
  ⟨{ (Equiv.refl V : ConjugateSpace V ≃ Module.Conjugate V) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }, fun _ => rfl⟩

/-- Conjugating twice gives the space back, linearly. -/
theorem exists_linearEquiv_conjugateSpace_conjugateSpace (V : Type*) [AddCommGroup V]
    [Module ℂ V] :
    ∃ e : ConjugateSpace (ConjugateSpace V) ≃ₗ[ℂ] V,
      ∀ v, e (ConjugateSpace.toConj (ConjugateSpace.toConj v)) = v :=
  ⟨{ (Equiv.refl V : ConjugateSpace (ConjugateSpace V) ≃ V) with
      map_add' := fun _ _ => rfl
      map_smul' := fun c v => congrArg (fun d : ℂ => d • (show V from v)) (Complex.conj_conj c) },
    fun _ => rfl⟩

end ConjugateSpaceSanity

namespace ExteriorPowerBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} (E : B → Type*)
  [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]

/-- Every fibre of `λ⁰(E)` is a copy of `𝕜` (that is, `λ⁰(E) = ε¹`, fibrewise). Catches an
indexing shift `λᵏ(E) b = ⋀ᵏ⁺¹(E b)`.
Catalogue: ht-def-exterior-power-bundle-e. -/
theorem nonempty_fiber_zero (b : B) : Nonempty (ExteriorPowerBundle 𝕜 0 E b ≃ₗ[𝕜] 𝕜) :=
  ⟨exteriorPower.zeroEquiv 𝕜 (E b)⟩

/-- Every fibre of `λ¹(E)` is the fibre of `E` (`λ¹(E) ≅ E`, fibrewise). Catches an
indexing shift.
Catalogue: ht-def-exterior-power-bundle-e. -/
theorem nonempty_fiber_one (b : B) : Nonempty (ExteriorPowerBundle 𝕜 1 E b ≃ₗ[𝕜] E b) :=
  ⟨exteriorPower.oneEquiv 𝕜 (E b)⟩

/-- The fibres of `λ²(ε³)` have dimension `C(3, 2) = 3`. Catches the tensor power (`9`), the
symmetric power (`6`) and an indexing shift (`1`).
Catalogue: ht-def-exterior-power-bundle-e. -/
theorem finrank_two_euclideanTrivial_three {X : Type*} (x : X) :
    Module.finrank ℝ (ExteriorPowerBundle ℝ 2 (EuclideanTrivial X 3) x) = 3 := by
  rw [exteriorPower.finrank_eq, finrank_euclideanSpace_fin]
  rfl

variable {E} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] {k : ℕ} [TopologicalSpace (⋀[𝕜]^k F)]
  [IsModuleTopology 𝕜 (⋀[𝕜]^k F)]

/-- The projection `λᵏ(E) → B` is continuous. Catches a total-space topology that forgets the
base (e.g. the indiscrete one).
Catalogue: ht-def-exterior-power-bundle-e. -/
theorem continuous_proj :
    Continuous (TotalSpace.proj : TotalSpace (⋀[𝕜]^k F) (ExteriorPowerBundle 𝕜 k E) → B) :=
  continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ =>
    continuous_coinduced_dom.2 (continuous_subtype_val.comp continuous_fst)

/-- Every chart `U × ⋀ᵏ F → λᵏ(E)` of a linear local trivialization is continuous. Catches a
total-space topology finer than the charts allow (e.g. the discrete one).
Catalogue: ht-def-exterior-power-bundle-e. -/
theorem continuous_chart (e : Trivialization F (π F E)) [e.IsLinear 𝕜] :
    Continuous (chart 𝕜 k e) :=
  continuous_iSup_rng (i := e) (continuous_iSup_rng (i := ‹e.IsLinear 𝕜›) continuous_coinduced_rng)

/-- `λ¹(E) ≅ E` as vector bundles, for a vector bundle with
finite-dimensional model over a complete field, by `exteriorPower.oneEquiv` on every fibre: the
identification is continuous in both directions for the chart topology of `λ¹(E)`. Catches charts
that do not follow the trivializations of `E` (e.g. the zero chart `(b, w) ↦ ⟨b, 0⟩`).
Catalogue: ht-def-exterior-power-bundle-e. -/
theorem nonempty_vectorBundleIso_one [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle 𝕜 F E]
    [TopologicalSpace (⋀[𝕜]^1 F)] [IsModuleTopology 𝕜 (⋀[𝕜]^1 F)] :
    Nonempty (VectorBundleIso 𝕜 (⋀[𝕜]^1 F) (ExteriorPowerBundle 𝕜 1 E) F E) := by
  have := IsModuleTopology.topologicalAddGroup 𝕜 (⋀[𝕜]^1 F)
  have nat : ∀ {b : B} (f : F →ₗ[𝕜] E b) (w : ⋀[𝕜]^1 F),
      exteriorPower.oneEquiv 𝕜 (E b) (exteriorPower.map 1 f w) =
        f (exteriorPower.oneEquiv 𝕜 F w) := fun f w =>
    LinearMap.congr_fun (exteriorPower.oneEquiv_naturality f) w
  refine ⟨{ fiberEquiv := fun b => exteriorPower.oneEquiv 𝕜 (E b)
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  ·
    refine continuous_iSup_dom.2 fun e => continuous_iSup_dom.2 fun he => ?_
    refine continuous_coinduced_dom.2 ?_
    have := he
    have h1 : Continuous (exteriorPower.oneEquiv 𝕜 F) :=
      IsModuleTopology.continuous_of_linearMap (exteriorPower.oneEquiv 𝕜 F).toLinearMap
    have hc : Continuous fun p : e.baseSet × ⋀[𝕜]^1 F =>
        e.toOpenPartialHomeomorph.symm ((p.1 : B), exteriorPower.oneEquiv 𝕜 F p.2) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk (h1.comp continuous_snd))
        fun p => e.mk_mem_target.2 p.1.2
    refine hc.congr fun p => ?_
    rw [← e.mk_symm p.1.2]
    change _ = TotalSpace.mk' F (p.1 : B)
      (exteriorPower.oneEquiv 𝕜 (E p.1) (exteriorPower.map 1 (e.symmₗ 𝕜 (p.1 : B)) p.2))
    rw [nat, e.symmₗ_apply p.1.2]
  ·
    refine continuous_iff_continuousAt.2 fun x => ?_
    let e := trivializationAt F E x.proj
    have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    have : e.IsLinear 𝕜 := inferInstanceAs ((trivializationAt F E x.proj).IsLinear 𝕜)
    refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
      (e.open_source.mem_nhds hx)
    have h2 : Continuous (exteriorPower.oneEquiv 𝕜 F).symm :=
      LinearMap.continuous_of_finiteDimensional (exteriorPower.oneEquiv 𝕜 F).symm.toLinearMap
    let g : e.source → e.baseSet × ⋀[𝕜]^1 F := fun y =>
      (⟨y.1.proj, e.mem_source.1 y.2⟩, (exteriorPower.oneEquiv 𝕜 F).symm (e y.1).2)
    have hg : Continuous g :=
      ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).subtype_mk _ |>.prodMk
        (h2.comp (continuous_snd.comp
          (e.continuousOn.comp_continuous continuous_subtype_val Subtype.property)))
    refine ((continuous_chart (k := 1) e).comp hg).congr fun y => ?_
    have hb : y.1.proj ∈ e.baseSet := e.mem_source.1 y.2
    change TotalSpace.mk' (⋀[𝕜]^1 F) (E := ExteriorPowerBundle 𝕜 1 E) y.1.proj
      (exteriorPower.map 1 (e.symmₗ 𝕜 y.1.proj) ((exteriorPower.oneEquiv 𝕜 F).symm (e y.1).2)) =
      TotalSpace.mk' (⋀[𝕜]^1 F) y.1.proj ((exteriorPower.oneEquiv 𝕜 (E y.1.proj)).symm y.1.snd)
    congr 1
    apply (exteriorPower.oneEquiv 𝕜 (E y.1.proj)).injective
    rw [nat, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, e.symmₗ_apply hb,
      e.symm_apply_apply_mk hb]

end ExteriorPowerBundle

/-- The swap `E₁ ⊕ E₂ ≅ E₂ ⊕ E₁` of a Whitney sum. -/
private def prodSwap {R X F₁ F₂ : Type*} [Semiring R] {E₁ E₂ : X → Type*}
    [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module R (E₁ x)] [∀ x, AddCommMonoid (E₂ x)]
    [∀ x, Module R (E₂ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] :
    VectorBundleIso R (F₁ × F₂) (E₁ ×ᵇ E₂) (F₂ × F₁) (E₂ ×ᵇ E₁) where
  fiberEquiv x := LinearEquiv.prodComm R (E₁ x) (E₂ x)
  continuous_toFun := (FiberBundle.Prod.isInducing_diag F₂ E₂ F₁ E₁).continuous_iff.2
    (continuous_swap.comp (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous)
  continuous_invFun := (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous_iff.2
    (continuous_swap.comp (FiberBundle.Prod.isInducing_diag F₂ E₂ F₁ E₁).continuous)

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [TopologicalSpace X]

namespace StablyIsomorphic

/-- If `E₁ ⊕ ε¹ ≈ E₂ ⊕ ε¹` then `E₁ ≈s E₂`: a common trivial summand cancels stably. Catches
plain isomorphism in place of stable isomorphism (`n = 0` only).
Catalogue: ht-def-stable-isomorphism-of-vector-bundles. -/
theorem of_iso_add_one {F₁ F₂ : Type*} {E₁ E₂ : X → Type*} [∀ x, AddCommMonoid (E₁ x)]
    [∀ x, Module 𝕜 (E₁ x)] [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
    (h : Nonempty (VectorBundleIso 𝕜 (F₁ × EuclideanSpace 𝕜 (Fin 1)) (E₁ ×ᵇ TrivialOfRank 𝕜 X 1)
      (F₂ × EuclideanSpace 𝕜 (Fin 1)) (E₂ ×ᵇ TrivialOfRank 𝕜 X 1))) :
    StablyIsomorphic 𝕜 F₁ E₁ F₂ E₂ :=
  ⟨1, h⟩

/-- Over a nonempty base, `ε¹` and `ε⁰` are not stably isomorphic: stable isomorphism preserves
rank. Catches stable equivalence (different `n, m`) in place of stable isomorphism.
Catalogue: ht-def-stable-isomorphism-of-vector-bundles. -/
theorem not_trivial_one_zero [Nonempty X] :
    ¬ StablyIsomorphic 𝕜 (EuclideanSpace 𝕜 (Fin 1)) (TrivialOfRank 𝕜 X 1)
      (EuclideanSpace 𝕜 (Fin 0)) (TrivialOfRank 𝕜 X 0) := by
  rintro ⟨n, ⟨h⟩⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have := (h.fiberEquiv x).finrank_eq
  change Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 1) × EuclideanSpace 𝕜 (Fin n)) =
    Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 0) × EuclideanSpace 𝕜 (Fin n)) at this
  simp only [Module.finrank_prod, finrank_euclideanSpace_fin] at this
  omega

end StablyIsomorphic

namespace StablyEquivalent

/-- Over any base, `ε¹ ∼ ε⁰`: `ε¹ ⊕ ε⁰ ≈ ε⁰ ⊕ ε¹`. Catches stable isomorphism (a common `n`) in
place of stable equivalence.
Catalogue: ht-def-stable-equivalence-of-vector-bundles. -/
theorem trivial_one_zero :
    StablyEquivalent 𝕜 (EuclideanSpace 𝕜 (Fin 1)) (TrivialOfRank 𝕜 X 1)
      (EuclideanSpace 𝕜 (Fin 0)) (TrivialOfRank 𝕜 X 0) :=
  ⟨0, 1, ⟨prodSwap⟩⟩

/-- Stably isomorphic bundles are stably equivalent. Catches a stable equivalence demanding
distinct ranks of the trivial summands.
Catalogue: ht-def-stable-equivalence-of-vector-bundles. -/
theorem of_stablyIsomorphic {F₁ F₂ : Type*} {E₁ E₂ : X → Type*} [∀ x, AddCommMonoid (E₁ x)]
    [∀ x, Module 𝕜 (E₁ x)] [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
    (h : StablyIsomorphic 𝕜 F₁ E₁ F₂ E₂) : StablyEquivalent 𝕜 F₁ E₁ F₂ E₂ :=
  let ⟨n, h⟩ := h
  ⟨n, n, h⟩

end StablyEquivalent

end Bundle

