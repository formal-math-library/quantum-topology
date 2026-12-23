import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.CentralCharacter
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Center.Preadditive

universe u v w

open CategoryTheory

noncomputable section

namespace CategoryTheory.CatCenter

variable {C : Type*} [Category C] [Preadditive C] {k Z : Type*} [CommRing k] [Ring Z]
  [Algebra k Z] (ζ : Z →+* CatCenter C)

/-- The fibre over a `k`-point is the base change to that point: `Z` acts on `X` by `χ` iff
`ker χ` acts on `X` by `0` (`C_{{χ}} = C_χ`).
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
theorem isOverPoint_iff_isOverClosed_ker (χ : Z →ₐ[k] k) (X : C) :
    IsOverPoint ζ χ X ↔ IsOverClosed ζ (RingHom.ker χ) X := by
  refine ⟨fun h z hz ↦ ?_, fun h z ↦ ?_⟩
  · rw [h z, RingHom.mem_ker.1 hz, map_zero, map_zero]
    exact NatTrans.app_zero X
  · have hz : z - algebraMap k Z (χ z) ∈ RingHom.ker χ := RingHom.mem_ker.2 (by simp)
    have := h _ hz
    rwa [map_sub, app_sub, sub_eq_zero] at this

/-- Over the empty subscheme `V(⊤) = ∅` only zero objects lie.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
theorem isOverClosed_top_iff (X : C) : IsOverClosed ζ ⊤ X ↔ Limits.IsZero X := by
  refine ⟨fun h ↦ ?_, fun hX z _ ↦ hX.eq_of_src _ _⟩
  have h1 := h 1 Submodule.mem_top
  rw [map_one] at h1
  exact (Limits.IsZero.iff_id_eq_zero X).2 h1

/-- Over the whole of `Spec Z` (`V(⊥)`) every object lies.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
theorem isOverClosed_bot (X : C) : IsOverClosed ζ ⊥ X := fun z hz ↦ by
  rw [Ideal.mem_bot.1 hz, map_zero]
  exact NatTrans.app_zero X

/-- For `ℤ × ℤ` acting through the first factor, every object lies over the point `fst`, and
only zero objects lie over the point `snd`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.1, unnumbered.
Catalogue: rt-con-fibering-abelian-category-spectrum-center. -/
theorem isOverPoint_fst_and_snd (X : C) :
    IsOverPoint ((Int.castRingHom (CatCenter C)).comp (RingHom.fst ℤ ℤ)) (AlgHom.fst ℤ ℤ ℤ) X ∧
      (IsOverPoint ((Int.castRingHom (CatCenter C)).comp (RingHom.fst ℤ ℤ)) (AlgHom.snd ℤ ℤ ℤ) X
        ↔ Limits.IsZero X) := by
  refine ⟨fun z ↦ ?_, fun h ↦ ?_, fun hX z ↦ hX.eq_of_src _ _⟩
  · have e : ((Int.castRingHom (CatCenter C)).comp (RingHom.fst ℤ ℤ)) z =
        ((Int.castRingHom (CatCenter C)).comp (RingHom.fst ℤ ℤ))
          (algebraMap ℤ (ℤ × ℤ) (AlgHom.fst ℤ ℤ ℤ z)) := by simp
    rw [e]
  · have h1 := h (1, 0)
    have e1 : ((Int.castRingHom (CatCenter C)).comp (RingHom.fst ℤ ℤ)) (1, 0) = 1 := by simp
    have e2 : ((Int.castRingHom (CatCenter C)).comp (RingHom.fst ℤ ℤ))
        (algebraMap ℤ (ℤ × ℤ) (AlgHom.snd ℤ ℤ ℤ (1, 0))) = 0 := by simp
    rw [e1, e2] at h1
    exact (Limits.IsZero.iff_id_eq_zero X).2 h1

/-- Over a field, the fibres over distinct points `χ ≠ χ'` meet only in zero objects.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.1, unnumbered.
Catalogue: rt-con-fibering-abelian-category-spectrum-center. -/
theorem isZero_of_isOverPoint_of_ne {K : Type*} [Field K] [Algebra K Z] {χ χ' : Z →ₐ[K] K}
    (hne : χ ≠ χ') {X : C} (h : IsOverPoint ζ χ X) (h' : IsOverPoint ζ χ' X) :
    Limits.IsZero X := by
  obtain ⟨z, hz⟩ : ∃ z, χ z ≠ χ' z := by
    by_contra hc
    exact hne (AlgHom.ext fun z ↦ not_not.1 fun h ↦ hc ⟨z, h⟩)
  have h0 : (ζ (algebraMap K Z (χ z - χ' z))).app X = 0 := by
    rw [map_sub, map_sub, app_sub, ← h z, ← h' z, sub_self]
  have h1 : (ζ (algebraMap K Z ((χ z - χ' z)⁻¹ * (χ z - χ' z)))).app X = 0 := by
    rw [map_mul, map_mul, mul_app', h0, Limits.zero_comp]
  rw [inv_mul_cancel₀ (sub_ne_zero.2 hz), map_one, map_one] at h1
  exact (Limits.IsZero.iff_id_eq_zero X).2 h1

section Linear

variable [Linear k C]

/-- The coaction is `X` with `z` acting by `ζ(z)_X`: forgetting the `Z`-module structure gives
back `C` (`coact ⋙ forget = 𝟭 C`, the counit law).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §4.6.6–4.6.8, (4.15)–(4.18).
Catalogue: rt-con-coaction-functor-center-critical-level-kac-moody-modules. -/
theorem coaction_comp_forget (ζ : Z →ₐ[k] CatCenter C) :
    coaction ζ ⋙ (IsModuleObject k).ι ⋙ Action.forget C Z = 𝟭 C ∧
      ∀ (X : C) (z : Z), ((coaction ζ).obj X).obj.ρ z = (ζ z).app X :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- The coaction is fully faithful: every endomorphism of `X` commutes with `Z(C)`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §4.6.6–4.6.8, (4.15)–(4.18).
Catalogue: rt-con-coaction-functor-center-critical-level-kac-moody-modules. -/
theorem coaction_full_faithful (ζ : Z →ₐ[k] CatCenter C) :
    (coaction ζ).Full ∧ (coaction ζ).Faithful := by
  refine ⟨⟨fun {X Y} f ↦ ⟨f.hom.hom, ?_⟩⟩, ⟨fun {X Y} f g h ↦ ?_⟩⟩
  · exact ObjectProperty.hom_ext _ (Action.Hom.ext rfl)
  · exact congrArg (fun φ ↦ φ.hom.hom) h

/-- The coaction lands in `Z`-module objects: the action of `Z` on `coact X` is additive, so
`0 ∈ Z` acts by `0`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §4.6.6–4.6.8, (4.15)–(4.18).
Catalogue: rt-con-coaction-functor-center-critical-level-kac-moody-modules. -/
theorem coaction_obj_rho_zero (ζ : Z →ₐ[k] CatCenter C) (X : C) :
    ((coaction ζ).obj X).obj.ρ 0 = 0 := by
  have h := ((coaction ζ).obj X).property.1 0 0
  rw [add_zero] at h
  exact (left_eq_add.1 h)

/-- The trivial monoid action on a nonzero object is not a `Z`-module object (`0` must act by `0`).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §4.6.6–4.6.8, (4.15)–(4.18).
Catalogue: rt-con-coaction-functor-center-critical-level-kac-moody-modules. -/
theorem not_isModuleObject_trivial (X : C) (hX : ¬ Limits.IsZero X) :
    ¬ IsModuleObject k (Action.trivial Z X) := fun h ↦ hX <| by
  have h1 : (1 : End X) = 1 + 1 := h.1 0 0
  exact (Limits.IsZero.iff_id_eq_zero X).2 (by simpa using h1)

/-- The module objects are the objects with a map of `k`-algebras from `Z` to their endomorphisms.
Catalogue: rt-con-coaction-functor-center-critical-level-kac-moody-modules. -/
theorem isModuleObject_iff_exists_algHom (A : Action C Z) :
    IsModuleObject k A ↔ ∃ φ : Z →ₐ[k] End A.V, ∀ z, φ z = A.ρ z := by
  constructor
  · rintro ⟨hadd, hsmul⟩
    have h0 : A.ρ 0 = 0 := left_eq_add.1 ((congrArg A.ρ (add_zero 0)).symm.trans (hadd 0 0))
    exact ⟨{ A.ρ with
      map_zero' := h0
      map_add' := hadd
      commutes' := fun r ↦ (hsmul r).trans (Algebra.algebraMap_eq_smul_one r).symm }, fun _ ↦ rfl⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨fun a b ↦ by rw [← hφ, ← hφ, ← hφ, map_add], fun r ↦ ?_⟩
    rw [← hφ, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rfl

variable (k C) in
/-- Over the point `Spec k` the module objects are the objects of `C`: the coaction of `k` by
scalars is an equivalence.
Catalogue: rt-con-coaction-functor-center-critical-level-kac-moody-modules. -/
theorem isEquivalence_coaction_ofId :
    (coaction (Algebra.ofId k (CatCenter C))).IsEquivalence where
  full := (coaction_full_faithful _).1
  faithful := (coaction_full_faithful _).2
  essSurj := ⟨fun A ↦ ⟨A.obj.V, ⟨(IsModuleObject k).isoMk (Action.mkIso (Iso.refl _) fun r ↦ by
    have h1 : ((coaction (Algebra.ofId k (CatCenter C))).obj A.obj.V).obj.ρ r = r • 𝟙 A.obj.V :=
      ((coaction (Algebra.ofId k (CatCenter C))).obj A.obj.V).property.2 r
    have h2 : A.obj.ρ r = r • 𝟙 A.obj.V := A.property.2 r
    exact (Category.comp_id _).trans ((h1.trans h2.symm).trans (Category.id_comp _).symm))⟩⟩⟩

/-- Non-instance: the complex numbers, acting on the line `ℂ` through complex conjugation, act
additively, but not by the scalars of the category of vector spaces, so this is no module object.
Catalogue: rt-con-coaction-functor-center-critical-level-kac-moody-modules. -/
theorem exists_additive_not_isModuleObject : ∃ A : Action (ModuleCat.{0} ℂ) ℂ,
    (∀ a b : ℂ, A.ρ (a + b) = A.ρ a + A.ρ b) ∧ ¬ IsModuleObject ℂ A := by
  let φ : ℂ →+* End (ModuleCat.of ℂ ℂ) := (algebraMap ℂ _).comp (starRingEnd ℂ)
  refine ⟨⟨ModuleCat.of ℂ ℂ, φ⟩, map_add φ, fun h ↦ ?_⟩
  have h0 : φ Complex.I = (starRingEnd ℂ Complex.I) • 1 :=
    Algebra.algebraMap_eq_smul_one (A := End (ModuleCat.of ℂ ℂ)) (starRingEnd ℂ Complex.I)
  have h1 : (starRingEnd ℂ Complex.I) * 1 = Complex.I * (1 : ℂ) :=
    congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ ↦ f.hom (1 : ℂ))
      (h0.symm.trans (h.2 Complex.I))
  have h2 := congrArg Complex.im h1
  norm_num at h2

/-- Over the closed `Y = Spec (Z / I) → Spec Z`, every object of the affine base change `C_Y`
lies over `V(I)`: `I` acts on it by `0`.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
theorem isOverClosed_of_affineBaseChange_quotient {Z' : Type*} [CommRing Z'] [Algebra k Z']
    (ζ' : Z' →ₐ[k] CatCenter C) (I : Ideal Z')
    (X : AffineBaseChange ζ' (Ideal.Quotient.mkₐ k I)) :
    IsOverClosed (ζ' : Z' →+* CatCenter C) I X.obj.obj.V := by
  intro z hz
  have h0 := X.obj.property.1 0 0
  rw [add_zero] at h0
  have h1 : X.obj.obj.ρ (Ideal.Quotient.mkₐ k I z) = (ζ' z).app X.obj.obj.V := X.property z
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hz] at h1
  exact h1.symm.trans (left_eq_add.1 h0)

/-- Over `Y = Spec Z` itself (`f = id`) the coaction of every object lies over `Y`.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
theorem isOverAffine_id_coaction {Z' : Type*} [CommRing Z'] [Algebra k Z']
    (ζ' : Z' →ₐ[k] CatCenter C) (X : C) :
    IsOverAffine ζ' (AlgHom.id k Z') ((coaction ζ').obj X) := fun _ ↦ rfl

end Linear

end CategoryTheory.CatCenter

namespace LieAlgebra

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {O : Type*} [CommRing O] [Algebra k O]

/-- Under `FF : Fun Op ≃ Z_c(ĝ)`, the fibre over an oper `χ` is the fibre of `ĝ_c-mod` over the
point `χ ∘ FF⁻¹` of `Spec Z_c(ĝ)` (`Z_c(ĝ)` acting tautologically).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §5.2.7–5.2.8.
Catalogue: rt-def-category-c-mod-critical-level-modules-central-character. -/
theorem criticalFiber_eq [FiniteDimensional k g]
    (FF : O ≃ₐ[k] CatCenter (CriticalSmoothModule k g)) (χ : O →ₐ[k] k) :
    CriticalFiber FF χ = CatCenter.Fiber (RingHom.id _) (χ.comp FF.symm.toAlgHom) := by
  refine congrArg ObjectProperty.FullSubcategory
    (funext fun X ↦ propext ⟨fun h z ↦ ?_, fun h o ↦ ?_⟩)
  · simpa using h (FF.symm z)
  · simpa using h (FF o)

/-- Degenerate cases of `ĝ_c-mod_χ`: the zero module lies in every fibre, and the fibres over
distinct opers `χ ≠ χ'` meet only in zero modules.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-category-c-mod-critical-level-modules-central-character. -/
theorem isZero_mem_criticalFiber_and_disjoint [FiniteDimensional k g]
    (FF : O ≃ₐ[k] CatCenter (CriticalSmoothModule k g)) (X : CriticalSmoothModule k g) :
    (Limits.IsZero X → ∀ χ : O →ₐ[k] k, CatCenter.IsOverPoint FF.toAlgHom.toRingHom χ X) ∧
      ∀ χ χ' : O →ₐ[k] k, χ ≠ χ' → CatCenter.IsOverPoint FF.toAlgHom.toRingHom χ X →
        CatCenter.IsOverPoint FF.toAlgHom.toRingHom χ' X → Limits.IsZero X := by
  refine ⟨fun hX _ _ ↦ hX.eq_of_src _ _, fun χ χ' hne h h' ↦ ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, χ o ≠ χ' o := by
    by_contra hc
    exact hne (AlgHom.ext fun o ↦ not_not.1 fun h ↦ hc ⟨o, h⟩)
  exact CatCenter.isZero_of_isOverPoint_of_ne _ hne h h'

/-- Base change at the critical level: for `Y = {χ}` (`I_Y = ker χ`),
`ĝ_c-mod_Y = ĝ_c-mod_χ`.
See more: Frenkel, Langlands correspondence for loop groups, §10.1, p. 308, prose.
Catalogue: rt-def-base-changed-category-c-mod-y-y-closed-subvariety-mapping-op. -/
theorem criticalBaseChange_ker [FiniteDimensional k g]
    (FF : O ≃ₐ[k] CatCenter (CriticalSmoothModule k g)) (χ : O →ₐ[k] k) :
    CriticalBaseChange FF (RingHom.ker χ) = CriticalFiber FF χ := by
  refine congrArg ObjectProperty.FullSubcategory (funext fun X ↦ propext ?_)
  exact (CatCenter.isOverPoint_iff_isOverClosed_ker _ χ X).symm

namespace FormalAffineKacMoody

variable (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)
  {W : Type*} [AddCommGroup W] [Module (Enveloping k g κ hκ hκs) W] (v : W)
  (hv : ∀ u ∈ FormalLoopAlgebra.congruence k g 0, loop k g κ hκ hκs u • v = 0)

/-- The lift sends the vacuum `|0⟩` of `V_κ(𝔤)` to `v`.
See more: Frenkel, Langlands correspondence for loop groups, §7.1, unnumbered (formula 7.1-1).
Catalogue: rt-not-notation-w-free-field-realization-homomorphism. -/
theorem VacuumModule.lift_vacuum :
    VacuumModule.lift κ hκ hκs W v hv (vacuum k g κ hκ hκs) = v := by
  rw [VacuumModule.lift, vacuum, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply,
    one_smul]

/-- `lift([a]) = a·v`: the lift is the `U_κ(ĝ)`-linear map determined by the vacuum.
See more: Frenkel, Langlands correspondence for loop groups, §7.1, unnumbered (formula 7.1-1).
Catalogue: rt-not-notation-w-free-field-realization-homomorphism. -/
theorem VacuumModule.lift_mk (a : Enveloping k g κ hκ hκs) :
    VacuumModule.lift κ hκ hκs W v hv (Submodule.Quotient.mk a) = a • v := by
  rw [VacuumModule.lift, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]

/-- Degenerate case `v = 0`: the lift is the zero map (so `w_κ`'s injectivity does not transfer
to `VacuumModule.lift`).
See more: Frenkel, Langlands correspondence for loop groups, §7.1, unnumbered (formula 7.1-1).
Catalogue: rt-not-notation-w-free-field-realization-homomorphism. -/
theorem VacuumModule.lift_zero
    (hv : ∀ u ∈ FormalLoopAlgebra.congruence k g 0, loop k g κ hκ hκs u • (0 : W) = 0) :
    VacuumModule.lift κ hκ hκs W 0 hv = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [VacuumModule.lift, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, smul_zero,
    LinearMap.zero_apply]

end FormalAffineKacMoody

end LieAlgebra

namespace UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra.reesAlgebra

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

set_option hygiene false in local notation "Uℏ" => ↥(reesAlgebra R L)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {M : Type w} [AddCommGroup M] [Module R M] [Module Uℏ M] [Module Uℏᵐᵒᵖ M]
  [IsScalarTower R Uℏ M] [IsScalarTower R Uℏᵐᵒᵖ M] [SMulCommClass Uℏ Uℏᵐᵒᵖ M]
  {𝔫' : LieSubalgebra R L} {ψ : LieAlgebra.LieCharacter R 𝔫'} {dρ : 𝔫' →ₗ⁅R⁆ Module.End R M}
  (hℏ : ∀ (y : 𝔫') (m : M), hbar R L • dρ y m =
    gen R (y : L) • m - MulOpposite.op (gen R (y : L)) • m)
  (hdρ : ∀ (y y' : 𝔫') (m : M),
    dρ y (MulOpposite.op (gen R (y' : L)) • m) = MulOpposite.op (gen R (y' : L)) • dρ y m +
      MulOpposite.op (gen R ((⁅y, y'⁆ : 𝔫') : L)) • m)
  (hfin : ∀ m : M, ∃ V : Submodule R M, m ∈ V ∧ Module.Finite R V ∧
    ∀ (y : 𝔫'), ∀ v ∈ V, dρ y v ∈ V)

/-- The Whittaker relation `m ỹ − ψ(y) m` (sign `−ψ` on the second copy) holds in `κℏ`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
theorem op_smul_sub_mem_kostantRelations (y : 𝔫') (m : M) :
    MulOpposite.op (gen R (y : L)) • m - ψ y • m ∈ kostantRelations M 𝔫' ψ :=
  Submodule.subset_span ⟨y, m, rfl⟩

/-- `ň⁻` acts on the coinvariants through `dρ`: `dρ(y)[m] = [dρ(y) m]`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
theorem kostantAd_mk (y : 𝔫') (m : M) :
    kostantAd M 𝔫' ψ dρ hdρ y (Submodule.Quotient.mk m) = Submodule.Quotient.mk (dρ y m) :=
  rfl

end UniversalEnvelopingAlgebra

namespace LieAlgebra.LieCharacter

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The one vector `1` generates the line `ℚ` as a Lie algebra. -/
theorem lieSpan_range_one_rat : LieSubalgebra.lieSpan ℚ ℚ (Set.range ![(1 : ℚ)]) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  have h1 : (1 : ℚ) ∈ LieSubalgebra.lieSpan ℚ ℚ (Set.range ![(1 : ℚ)]) :=
    LieSubalgebra.subset_lieSpan ⟨0, rfl⟩
  simpa using (LieSubalgebra.lieSpan ℚ ℚ (Set.range ![(1 : ℚ)])).smul_mem x h1

/-- The line `ℚ` is abelian, so `1` is independent modulo its derived algebra. -/
theorem linearIndependent_mkQ_one_rat : LinearIndependent ℚ
    ((LieAlgebra.derivedSeries ℚ ℚ 1 : Submodule ℚ ℚ).mkQ ∘ ![(1 : ℚ)]) := by
  have hd : LieAlgebra.derivedSeries ℚ ℚ 1 = ⊥ := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_eq_bot_iff]
    intro x _ y _
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
  rw [linearIndependent_unique_iff]
  intro h
  have h1 : (1 : ℚ) ∈ (LieAlgebra.derivedSeries ℚ ℚ 1 : Submodule ℚ ℚ) :=
    (Submodule.Quotient.mk_eq_zero _).1 h
  rw [hd] at h1
  exact one_ne_zero ((LieSubmodule.mem_bot (R := ℚ) (L := ℚ) (M := ℚ) (1 : ℚ)).1 h1)

/-- Guard: the zero character is not normalised on the abelian line `ℚ` (standing for
`ň⁻(sl₂)`; the identification is not formalised) with `f = 1`, since `0 ≠ 1`. Without the
normalisation condition, `ψ = 0` would be admitted.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
theorem not_isBFNormalised_zero_rat :
    ¬ LieAlgebra.LieCharacter.IsBFNormalised (0 : LieAlgebra.LieCharacter ℚ ℚ) ![(1 : ℚ)] :=
  fun h ↦ zero_ne_one (h.2.2 0)

/-- A sound datum is normalised: on the abelian line `ℚ` (standing for `ň⁻(sl₂)`; the
identification is not formalised) with `f = 1`, the character `ψ = id` (`ψ(f) = 1`).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
theorem isBFNormalised_id_rat :
    LieAlgebra.LieCharacter.IsBFNormalised (LieHom.id : LieAlgebra.LieCharacter ℚ ℚ) ![(1 : ℚ)] :=
  ⟨lieSpan_range_one_rat, linearIndependent_mkQ_one_rat, fun i ↦ by fin_cases i; rfl⟩

end LieAlgebra.LieCharacter

namespace UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra.reesAlgebra

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {M : Type w} [AddCommGroup M] [Module R M] [Module ↥(reesAlgebra R L) M]
  [Module (↥(reesAlgebra R L))ᵐᵒᵖ M] [IsScalarTower R ↥(reesAlgebra R L) M]
  [IsScalarTower R (↥(reesAlgebra R L))ᵐᵒᵖ M]
  [SMulCommClass ↥(reesAlgebra R L) (↥(reesAlgebra R L))ᵐᵒᵖ M]
  {𝔫' : LieSubalgebra R L} {ψ : LieAlgebra.LieCharacter R 𝔫'} {dρ : 𝔫' →ₗ⁅R⁆ Module.End R M}
  {ι : Type*} {f : ι → 𝔫'} (hψ : ψ.IsBFNormalised f)
  (hℏ : ∀ (y : 𝔫') (m : M), hbar R L • dρ y m =
    gen R (y : L) • m - MulOpposite.op (gen R (y : L)) • m)
  (hdρ : ∀ (y y' : 𝔫') (m : M),
    dρ y (MulOpposite.op (gen R (y' : L)) • m) = MulOpposite.op (gen R (y' : L)) • dρ y m +
      MulOpposite.op (gen R ((⁅y, y'⁆ : 𝔫') : L)) • m)
  (hfin : ∀ m : M, ∃ V : Submodule R M, m ∈ V ∧ Module.Finite R V ∧
    ∀ (y : 𝔫'), ∀ v ∈ V, dρ y v ∈ V)

/-- The regime `ψ = 0`, which the normalisation in `κℏ` excludes unless `𝔫' = 0` or `R` is
trivial: the relations are the untwisted ones `m ỹ` (coinvariants of the right
`Uℏ(ň⁻)`-action), not the Whittaker ones.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
theorem kostantRelations_zero (𝔫'' : LieSubalgebra R L) :
    kostantRelations M 𝔫'' 0 = Submodule.span R
      {m | ∃ (y : 𝔫'') (m' : M), m = MulOpposite.op (gen R (y : L)) • m'} := by
  simp only [kostantRelations, LieHom.zero_apply, zero_smul, sub_zero]

include hℏ hfin in
/-- `[m] ∈ κℏ(M)` iff `dρ(y) m` is a Whittaker relation for every `y ∈ ň⁻`, at a normalised
`ψ`. This follows the source's description of `κℏ(M)` as the `ň⁻`-invariants of the
coinvariants; here `κℏ` requires `ψ` to be normalised.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
theorem mk_mem_kostant_iff_of_isBFNormalised (m : M) :
    Submodule.Quotient.mk m ∈ kostant M 𝔫' ψ f hψ dρ hℏ hdρ hfin ↔
      ∀ y : 𝔫', dρ y m ∈ kostantRelations M 𝔫' ψ := by
  simp only [kostant, Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall_congr' fun y ↦ Submodule.Quotient.mk_eq_zero _

include hℏ hfin in
/-- First and second copies agree on `κℏ(M)` at a normalised `ψ`: for `[m] ∈ κℏ(M)` also
`ỹ m − ψ(y) m` is a relation. This follows the source's argument in §2.3; here `κℏ` requires
`ψ` to be normalised.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
theorem gen_smul_sub_mem_kostantRelations_of_isBFNormalised {m : M}
    (hm : Submodule.Quotient.mk m ∈ kostant M 𝔫' ψ f hψ dρ hℏ hdρ hfin) (y : 𝔫') :
    gen R (y : L) • m - ψ y • m ∈ kostantRelations M 𝔫' ψ := by
  have hl : ∀ (u : ↥(reesAlgebra R L)) (x : M), x ∈ kostantRelations M 𝔫' ψ →
      u • x ∈ kostantRelations M 𝔫' ψ := fun u x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y', m', rfl⟩ := hx
      rw [smul_sub, smul_comm u (MulOpposite.op _), smul_comm u (ψ y')]
      exact Submodule.subset_span ⟨y', _, rfl⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [smul_add]; exact add_mem hx hx'
    | smul r x _ hx => rw [smul_comm u r]; exact Submodule.smul_mem _ r hx
  have h1 := hl (hbar R L) _ ((mk_mem_kostant_iff_of_isBFNormalised hψ hℏ hdρ hfin m).1 hm y)
  rw [hℏ] at h1
  have e : gen R (y : L) • m - ψ y • m = (gen R (y : L) • m - MulOpposite.op (gen R (y : L)) • m)
      + (MulOpposite.op (gen R (y : L)) • m - ψ y • m) := by abel
  rw [e]
  exact add_mem h1 (Submodule.subset_span ⟨y, m, rfl⟩)

/-- Degenerate case `ň⁻ = 0` at a normalised `ψ` (`g` is then empty unless `R` is trivial):
`κℏ(M)` is the whole quotient. This follows the source's construction; here `κℏ` requires `ψ`
to be normalised.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
theorem kostant_bot_of_isBFNormalised (ψ : LieAlgebra.LieCharacter R (⊥ : LieSubalgebra R L))
    {κ : Type*} (g : κ → (⊥ : LieSubalgebra R L)) (hψ : ψ.IsBFNormalised g)
    (dρ : (⊥ : LieSubalgebra R L) →ₗ⁅R⁆ Module.End R M)
    (hℏ : ∀ (y : (⊥ : LieSubalgebra R L)) (m : M), hbar R L • dρ y m =
      gen R (y : L) • m - MulOpposite.op (gen R (y : L)) • m)
    (hdρ : ∀ (y y' : (⊥ : LieSubalgebra R L)) (m : M),
      dρ y (MulOpposite.op (gen R (y' : L)) • m) = MulOpposite.op (gen R (y' : L)) • dρ y m +
        MulOpposite.op (gen R ((⁅y, y'⁆ : (⊥ : LieSubalgebra R L)) : L)) • m)
    (hfin : ∀ m : M, ∃ V : Submodule R M, m ∈ V ∧ Module.Finite R V ∧
      ∀ (y : (⊥ : LieSubalgebra R L)), ∀ v ∈ V, dρ y v ∈ V) :
    kostant M ⊥ ψ g hψ dρ hℏ hdρ hfin = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (mk_mem_kostant_iff_of_isBFNormalised hψ hℏ hdρ hfin m).2 fun y ↦ ?_
  obtain rfl : y = 0 := Subtype.ext ((LieSubalgebra.mem_bot _).1 y.2)
  rw [map_zero, LinearMap.zero_apply]
  exact zero_mem _

/-- Agreement at `M = Dℏ` at a normalised `ψ` (bimodule structure of the reduced copy,
`dρ = ad|_{ň⁻}`): `kostantRelations` is `whittakerRelations`, `kostantAd` is `adCoinvariants`,
and `κℏ(Dℏ)` is `kostantIndAlgebra`. This follows the source's construction; here `κℏ`
requires `ψ` to be normalised.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.3.
Catalogue: rt-con-kostant-functor. -/
theorem kostant_hbarDiffOperators_of_isBFNormalised (Dh : HbarDiffOperators.{_, _, w} R L)
    [Module ↥(reesAlgebra R L) Dh.D] [Module (↥(reesAlgebra R L))ᵐᵒᵖ Dh.D]
    [IsScalarTower R ↥(reesAlgebra R L) Dh.D] [IsScalarTower R (↥(reesAlgebra R L))ᵐᵒᵖ Dh.D]
    [SMulCommClass ↥(reesAlgebra R L) (↥(reesAlgebra R L))ᵐᵒᵖ Dh.D]
    (hl : ∀ (u : ↥(reesAlgebra R L)) (d : Dh.D), u • d = Dh.reduced u * d)
    (hr : ∀ (u : ↥(reesAlgebra R L)) (d : Dh.D), MulOpposite.op u • d = d * Dh.reduced u)
    (𝔫' : LieSubalgebra R L) (ψ : LieAlgebra.LieCharacter R 𝔫') {κ : Type*} (g : κ → 𝔫')
    (hψ : ψ.IsBFNormalised g) :
    ∃ h : kostantRelations Dh.D 𝔫' ψ = Dh.whittakerRelations 𝔫' ψ,
      (∀ y : 𝔫', (Submodule.quotEquivOfEq _ _ h).toLinearMap ∘ₗ
          kostantAd Dh.D 𝔫' ψ (Dh.ad.comp 𝔫'.incl)
            (fun y y' d ↦ by
              simp only [hr, LieHom.coe_comp, Function.comp_apply, LieSubalgebra.coe_incl,
                Dh.ad_mul, Dh.ad_reduced, LieSubalgebra.coe_bracket]) y =
        Dh.adCoinvariants 𝔫' ψ y ∘ₗ (Submodule.quotEquivOfEq _ _ h).toLinearMap) ∧
      (kostant Dh.D 𝔫' ψ g hψ (Dh.ad.comp 𝔫'.incl)
          (fun y d ↦ by
            simp only [hl, hr, LieHom.coe_comp, Function.comp_apply, LieSubalgebra.coe_incl,
              Dh.hbar_ad])
          (fun y y' d ↦ by
            simp only [hr, LieHom.coe_comp, Function.comp_apply, LieSubalgebra.coe_incl,
              Dh.ad_mul, Dh.ad_reduced, LieSubalgebra.coe_bracket])
          (fun d ↦ (Dh.locallyFinite d).imp fun _ hV ↦ ⟨hV.1, hV.2.1, fun y ↦ hV.2.2 y⟩)).map
        (Submodule.quotEquivOfEq _ _ h).toLinearMap = Dh.kostantIndAlgebra 𝔫' ψ := by
  have h : kostantRelations Dh.D 𝔫' ψ = Dh.whittakerRelations 𝔫' ψ := by
    simp only [kostantRelations, HbarDiffOperators.whittakerRelations, hr]
  refine ⟨h, fun y ↦ Submodule.linearMap_qext _ (LinearMap.ext fun d ↦ rfl), ?_⟩
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have e : (Submodule.quotEquivOfEq _ _ h).symm (Submodule.Quotient.mk d) =
      Submodule.Quotient.mk d :=
    (LinearEquiv.symm_apply_eq _).2 (Submodule.quotEquivOfEq_mk _ _ h d).symm
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, e,
    HbarDiffOperators.mk_mem_kostantIndAlgebra_iff]
  simp only [kostant, Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall_congr' fun y ↦ (Submodule.Quotient.mk_eq_zero _).trans (h ▸ Iff.rfl)

end UniversalEnvelopingAlgebra
