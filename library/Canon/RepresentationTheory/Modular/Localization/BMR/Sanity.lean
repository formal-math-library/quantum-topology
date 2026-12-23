import Canon.RepresentationTheory.Modular.Localization.BMR
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

universe u w w' w''

open CategoryTheory Opposite

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BMRSanity

section PMap

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- Sanity (characterisation): Jacobson's sum for `p = 2` is `s₁(x,y) = ⁅y, x⁆` (the all-`x` word
has weight `2⁻¹` and value `0`); fails for weights counting `y`, or `ad u` applied to `y`.
Catalogue: rt-def-restricted-lie-algebra. -/
theorem jacobsonSum_two {L : Type*} [LieRing L] [LieAlgebra k L] (x y : L) :
    LieAlgebra.jacobsonSum k 2 x y = ⁅y, x⁆ := by
  have hu : (Finset.univ : Finset (Fin 1 → Bool)) = {![true], ![false]} := by decide
  rw [LieAlgebra.jacobsonSum, show 2 - 1 = 1 from rfl, hu, Finset.sum_insert (by decide),
    Finset.sum_singleton]
  show ((List.count true [true] + 1 : ℕ) : k)⁻¹ • ⁅x, x⁆ +
    ((List.count true [false] + 1 : ℕ) : k)⁻¹ • ⁅y, x⁆ = ⁅y, x⁆
  rw [lie_self, smul_zero, zero_add, show List.count true [false] = 0 from rfl, zero_add,
    Nat.cast_one, inv_one, one_smul]

/-- Characterisation: Jacobson's sum for `p = 3` in characteristic `3` is
`s₁ + s₂ = ⁅y,⁅y,x⁆⁆ - ⁅x,⁅y,x⁆⁆` (`s₂ = 2⁻¹⁅x,⁅y,x⁆⁆`).
Catalogue: rt-def-restricted-lie-algebra. -/
theorem jacobsonSum_three [CharP k 3] {L : Type*} [LieRing L] [LieAlgebra k L] (x y : L) :
    LieAlgebra.jacobsonSum k 3 x y = ⁅y, ⁅y, x⁆⁆ - ⁅x, ⁅y, x⁆⁆ := by
  have h3 : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
  have h2 : (2 : k)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by linear_combination -h3)
  have hu : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![true, true], ![true, false], ![false, true], ![false, false]} := by decide
  rw [LieAlgebra.jacobsonSum, show 3 - 1 = 2 from rfl, hu, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  show ((List.count true [true, true] + 1 : ℕ) : k)⁻¹ • ⁅x, ⁅x, x⁆⁆ +
    (((List.count true [true, false] + 1 : ℕ) : k)⁻¹ • ⁅x, ⁅y, x⁆⁆ +
    (((List.count true [false, true] + 1 : ℕ) : k)⁻¹ • ⁅y, ⁅x, x⁆⁆ +
    ((List.count true [false, false] + 1 : ℕ) : k)⁻¹ • ⁅y, ⁅y, x⁆⁆)) = _
  rw [lie_self, lie_zero, lie_zero, smul_zero, smul_zero, zero_add, zero_add,
    show List.count true [true, false] = 1 from rfl,
    show List.count true [false, false] = 0 from rfl, zero_add, Nat.cast_one, inv_one, one_smul,
    show ((1 + 1 : ℕ) : k) = 2 by norm_num, h2, neg_smul, one_smul, neg_add_eq_sub]

/-- `(p : A) = 0` in a `k`-algebra when `k` has characteristic `p`. -/
theorem natCast_eq_zero (p : ℕ) [CharP k p] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero, map_zero]

/-- Sanity (Jacobson): in characteristic `2` the square map of any associative algebra is a
p-map; fails if the Jacobson term, the power of `ad` or the semilinearity is dropped.
Catalogue: rt-def-restricted-lie-algebra. -/
theorem exists_pMap_sq [CharP k 2] : ∃ f : LieAlgebra.PMap k A 2, ∀ a, f.toFun a = a ^ 2 := by
  refine ⟨⟨fun a => a ^ 2, fun c a => smul_pow c a 2, fun a => ?_, fun x y => ?_⟩, fun _ => rfl⟩
  · ext z
    rw [← sub_eq_zero]
    simp only [LieAlgebra.ad_apply, sq, Module.End.mul_apply, Ring.lie_def]
    calc _ = ((2 : ℕ) : A) * (a * z * a - z * a * a) := by push_cast; noncomm_ring
      _ = 0 := by rw [natCast_eq_zero (k := k) 2, zero_mul]
  · rw [jacobsonSum_two, Ring.lie_def, ← sub_eq_zero]
    calc _ = ((2 : ℕ) : A) * (x * y) := by push_cast; noncomm_ring
      _ = 0 := by rw [natCast_eq_zero (k := k) 2, zero_mul]

/-- Sanity (Jacobson): in characteristic `3` the cube map of any associative algebra is a
p-map; checks the signs and the weights `1, 2⁻¹` of `s₁, s₂`.
Catalogue: rt-def-restricted-lie-algebra. -/
theorem exists_pMap_cube [CharP k 3] : ∃ f : LieAlgebra.PMap k A 3, ∀ a, f.toFun a = a ^ 3 := by
  refine ⟨⟨fun a => a ^ 3, fun c a => smul_pow c a 3, fun a => ?_, fun x y => ?_⟩, fun _ => rfl⟩
  · ext z
    rw [← sub_eq_zero]
    simp only [LieAlgebra.ad_apply, pow_succ, pow_zero, one_mul, Module.End.mul_apply,
      Ring.lie_def]
    calc _ = ((3 : ℕ) : A) * (a * a * z * a - a * z * a * a) := by push_cast; noncomm_ring
      _ = 0 := by rw [natCast_eq_zero (k := k) 3, zero_mul]
  · rw [jacobsonSum_three, Ring.lie_def, Ring.lie_def, Ring.lie_def, ← sub_eq_zero]
    calc _ = ((3 : ℕ) : A) * (x * y * x + y * x * y) := by push_cast; noncomm_ring
      _ = 0 := by rw [natCast_eq_zero (k := k) 3, zero_mul]

/-- Helper (a model of `PMap`): the cube map on a `k`-algebra, `k` of characteristic `3`. -/
noncomputable def cubePMap (k A : Type*) [Field k] [Ring A] [Algebra k A] [CharP k 3] :
    LieAlgebra.PMap k A 3 :=
  (exists_pMap_cube (k := k) (A := A)).choose

end PMap

section DividedPow

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- `m! ≠ 0` in `k` for `m < p`. -/
theorem factorial_ne_zero {m : ℕ} (hm : m < p) : (m.factorial : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p, Nat.Prime.dvd_factorial Fact.out]
  exact not_le.mpr hm

/-- Sanity (characterisation): `m! E^{(m)} = Eᵐ` for `m < p`; fails for `Eᵐ` or `m! Eᵐ`.
Catalogue: rt-def-divided-power. -/
theorem factorial_smul_dividedPow (a : A) (m : Fin p) :
    ((m : ℕ).factorial : k) • Algebra.dividedPow k p a m = a ^ (m : ℕ) := by
  rw [Algebra.dividedPow, smul_smul, mul_inv_cancel₀ (factorial_ne_zero m.isLt), one_smul]

/-- Sanity (characterisation): `E^{(m)} E^{(n)} = C(m+n, n) E^{(m+n)}` for `m + n < p`.
Catalogue: rt-def-divided-power. -/
theorem dividedPow_mul (a : A) (m n : ℕ) (h : m + n < p) :
    Algebra.dividedPow k p a ⟨m, by omega⟩ * Algebra.dividedPow k p a ⟨n, by omega⟩ =
      ((m + n).choose n : k) • Algebra.dividedPow k p a ⟨m + n, h⟩ := by
  have key : ((m + n).choose n : k) * (m.factorial : k) * (n.factorial : k) =
      ((m + n).factorial : k) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_choose_mul_factorial_mul_factorial]
  have hC : ((m + n).choose n : k) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (key ▸ factorial_ne_zero h))
  simp only [Algebra.dividedPow, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
  congr 1
  rw [← key, mul_assoc, mul_inv, mul_inv_cancel_left₀ hC, mul_inv, mul_comm]

/-- Sanity (agreement): on `k` itself, `E^{(m)}` is Mathlib's `OfInvertibleFactorial.dpow` on `⊤`.
Catalogue: rt-def-divided-power. -/
theorem dividedPow_eq_dpow [DecidablePred fun x : k => x ∈ (⊤ : Ideal k)] (a : k) (m : Fin p) :
    Algebra.dividedPow k p a m = DividedPowers.OfInvertibleFactorial.dpow ⊤ m a := by
  rw [DividedPowers.OfInvertibleFactorial.dpow_eq_of_mem (I := ⊤) Submodule.mem_top,
    Ring.inverse_eq_inv', Algebra.dividedPow, smul_eq_mul]

end DividedPow

section Semisimple

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- An element acting by a scalar is semisimple (so `1 ∈ G_ss`); fails for
⸢unipotent⸣.
Catalogue: rt-not-notation-g-ss-h-ss-sets-semisimple-elements. -/
theorem mem_semisimpleElements_of_scalar (ρ : Representation k G V) (g : G) (c : k)
    (h : ρ g = algebraMap k (Module.End k V) c) : g ∈ ρ.semisimpleElements := by
  change Module.End.IsSemisimple (ρ g)
  rw [h, ← Module.End.isSemisimple_sub_algebraMap_iff (μ := c), sub_self]
  exact Module.End.isSemisimple_zero

/-- The nilpotent `N (a, b) = (b, 0)` on `k × k`. -/
def jordanNil (k : Type*) [Field k] : Module.End k (k × k) :=
  (LinearMap.inl k k k).comp (LinearMap.snd k k k)

/-- `ℕ` acting on `k × k` through the unipotent Jordan block `1 + N`. -/
def jordanRep (k : Type*) [Field k] : Representation k (Multiplicative ℕ) (k × k) :=
  powersHom _ (1 + jordanNil k)

/-- Non-instance: the unipotent Jordan block `[[1,1],[0,1]]` is not semisimple.
Catalogue: rt-not-notation-g-ss-h-ss-sets-semisimple-elements. -/
theorem jordan_not_mem_semisimpleElements :
    Multiplicative.ofAdd 1 ∉ (jordanRep k).semisimpleElements := by
  intro h
  change Module.End.IsSemisimple (jordanRep k (Multiplicative.ofAdd 1)) at h
  have h1 : Module.End.IsSemisimple (1 + jordanNil k) := by
    simpa only [jordanRep, powersHom_apply, toAdd_ofAdd, pow_one] using h
  have hN : Module.End.IsSemisimple (jordanNil k) := by
    have := (Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : k))).mpr h1
    simpa only [map_one, add_sub_cancel_left] using this
  have hnil : IsNilpotent (jordanNil k) :=
    ⟨2, LinearMap.ext fun v => by
      simp only [jordanNil, sq, Module.End.mul_apply, LinearMap.coe_comp, LinearMap.coe_inl,
        LinearMap.coe_snd, Function.comp_apply, LinearMap.zero_apply, Prod.mk_eq_zero, and_self]⟩
  have h0 := LinearMap.congr_fun (Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hN) (0, 1)
  simp only [jordanNil, LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_snd,
    Function.comp_apply, LinearMap.zero_apply, Prod.mk_eq_zero, one_ne_zero, and_true] at h0

end Semisimple

section BottSamelson

variable (R : Type*) [CommSemiring R] (n : ℕ)

/-- Sanity (characterisation): `ι σ` toggles the last letter of `σ` and keeps the others.
Catalogue: rt-con-fixed-point-free-involution-i. -/
theorem subwordInvolution_apply (σ : Fin (n + 1) → Bool) :
    BottSamelson.subwordInvolution n σ = Function.update σ (Fin.last n) (!σ (Fin.last n)) := rfl

/-- Sanity (characterisation): the algebra map `ι` is `(ι z)_σ = z_{ι σ}`.
Catalogue: rt-con-fixed-point-free-involution-i. -/
theorem involutionAlgEquiv_apply (z : (Fin (n + 1) → Bool) → R) (σ : Fin (n + 1) → Bool) :
    BottSamelson.involutionAlgEquiv R n z σ = z (BottSamelson.subwordInvolution n σ) := by
  have hs : (BottSamelson.subwordInvolution n).symm = BottSamelson.subwordInvolution n :=
    Function.Involutive.toPerm_symm _
  simp only [BottSamelson.involutionAlgEquiv, AlgEquiv.piCongrLeft_apply, Equiv.piCongrLeft_apply,
    hs, eq_rec_constant]

/-- `Δ z` takes the value `z_γ` at both `γ` and `γ s_l`; fails for the
first letter truncated, or `γ s_l` sent to `0`.
Catalogue: rt-con-diagonal-embedding. -/
theorem diagonal_snoc (z : (Fin n → Bool) → R) (γ : Fin n → Bool) (b : Bool) :
    BottSamelson.diagonal R n z (Fin.snoc γ b) = z γ := by
  simp only [BottSamelson.diagonal, AlgHom.pi_apply, Fin.init_snoc, Pi.evalAlgHom_apply]

/-- Sanity (characterisation): `ι` interchanges `γ` and `γ s_l`, i.e. toggles the last letter.
Catalogue: rt-con-fixed-point-free-involution-i. -/
theorem subwordInvolution_snoc (γ : Fin n → Bool) (b : Bool) :
    BottSamelson.subwordInvolution n (Fin.snoc γ b) = Fin.snoc γ (!b) := by
  rw [subwordInvolution_apply, Fin.snoc_last, Fin.update_snoc_last]

/-- Sanity (non-instance): `ι` has no fixed point.
Catalogue: rt-con-fixed-point-free-involution-i. -/
theorem subwordInvolution_ne (σ : Fin (n + 1) → Bool) : BottSamelson.subwordInvolution n σ ≠ σ := by
  intro h
  have := congr_fun h (Fin.last n)
  rw [subwordInvolution_apply, Function.update_self] at this
  cases hb : σ (Fin.last n) <;>
    simp only [hb, Bool.not_false, Bool.not_true, Bool.true_eq_false, Bool.false_eq_true] at this

/-- Sanity (characterisation, Fiebig §6.1): the image of `Δ` is the set of `ι`-invariant elements.
Catalogue: rt-con-fixed-point-free-involution-i. -/
theorem range_diagonal (z : (Fin (n + 1) → Bool) → R) :
    (∃ w, BottSamelson.diagonal R n w = z) ↔ BottSamelson.involutionAlgEquiv R n z = z := by
  constructor
  · rintro ⟨w, rfl⟩
    funext σ
    rw [involutionAlgEquiv_apply, ← Fin.snoc_init_self σ, subwordInvolution_snoc, diagonal_snoc,
      diagonal_snoc]
  · intro hz
    refine ⟨fun γ => z (Fin.snoc γ false), funext fun σ => ?_⟩
    have hι := congr_fun hz σ
    rw [involutionAlgEquiv_apply] at hι
    rw [← Fin.snoc_init_self σ] at hι ⊢
    rw [diagonal_snoc]
    cases hb : σ (Fin.last n)
    · rfl
    · rw [subwordInvolution_snoc, hb] at hι
      exact hι

end BottSamelson

section GlobalSections

variable {X : Type u} [TopologicalSpace X] {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {U : Type u} [Ring U] (φ : U →+* R.obj.obj (op ⊤))

/-- Sanity (characterisation): `Γ(𝒟) = Γ(X, 𝒟)` with `Ũ` acting through `φ` by left multiplication.
Catalogue: rt-con-derived-global-sections-functor-r-d-d-modules-modules. -/
theorem globalSections_unit_smul (a : U) (s : R.obj.obj (op ⊤)) :
    ∃ e : (SheafOfModules.globalSections φ).obj (SheafOfModules.unit R) ≃ R.obj.obj (op ⊤),
      e (a • e.symm s) = φ a * s :=
  ⟨Equiv.refl _, rfl⟩

/-- Sanity (characterisation): `Γ(f)` is `f` on sections over `X`.
Catalogue: rt-con-derived-global-sections-functor-r-d-d-modules-modules. -/
theorem globalSections_map {M N : SheafOfModules.{u} R} (f : M ⟶ N) (s : M.val.obj (op ⊤)) :
    ∃ eM : (SheafOfModules.globalSections φ).obj M ≃ M.val.obj (op ⊤),
      ∃ eN : (SheafOfModules.globalSections φ).obj N ≃ N.val.obj (op ⊤),
        eN (((SheafOfModules.globalSections φ).map f).hom (eM.symm s)) = (f.val.app (op ⊤)).hom s :=
  ⟨Equiv.refl _, Equiv.refl _, rfl⟩

/-- Sanity (degenerate): `Γ` of a zero `𝒟`-module is zero.
Catalogue: rt-con-derived-global-sections-functor-r-d-d-modules-modules. -/
theorem globalSections_isZero {M : SheafOfModules.{u} R} (hM : Limits.IsZero M) :
    Limits.IsZero ((SheafOfModules.globalSections φ).obj M) :=
  Functor.map_isZero _ hM

/-- Characterisation: the lift exists whenever `Γ` maps `P` into `Q` (here `Q` is the
essential image of `P` under `Γ`, `Γ` of every `𝒟`-module not assumed in it) and is `Γ` after
the forgetful functors.
Catalogue: rt-con-specialized-global-section-functors-d-d-their-derived-versio. -/
theorem globalSectionsLift_forget (P : ObjectProperty (SheafOfModules.{u} R)) :
    ∃ F : P.FullSubcategory ⥤ (P.map (SheafOfModules.globalSections φ)).FullSubcategory,
      Nonempty (F ⋙ ObjectProperty.ι _ ≅ P.ι ⋙ SheafOfModules.globalSections φ) :=
  ⟨SheafOfModules.globalSectionsLift φ P _ fun M hM => ⟨M, hM, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩

/-- Sanity (characterisation): the lifted functor sends `M ∈ P` to `Γ(M)`.
Catalogue: rt-con-specialized-global-section-functors-d-d-their-derived-versio. -/
theorem globalSectionsLift_obj (P : ObjectProperty (SheafOfModules.{u} R))
    (Q : ObjectProperty (ModuleCat.{u} U))
    (h : ∀ M, P M → Q ((SheafOfModules.globalSections φ).obj M)) (M : P.FullSubcategory) :
    Nonempty (((SheafOfModules.globalSectionsLift φ P Q h).obj M).obj ≅
      (SheafOfModules.globalSections φ).obj M.obj) :=
  ⟨Iso.refl _⟩

/-- Sanity (characterisation): `Γ_{D̃,λ}` is additive, `Γ(f + g) = Γ(f) + Γ(g)` on morphisms of `P`;
fails for a lift of a non-additive functor (e.g. a constant functor at a nonzero module).
Catalogue: rt-con-specialized-global-section-functors-d-d-their-derived-versio. -/
theorem globalSectionsLift_additive (P : ObjectProperty (SheafOfModules.{u} R))
    (Q : ObjectProperty (ModuleCat.{u} U))
    (h : ∀ M, P M → Q ((SheafOfModules.globalSections φ).obj M)) :
    (SheafOfModules.globalSectionsLift φ P Q h).Additive := by
  have : (SheafOfModules.globalSectionsLift φ P Q h ⋙ Q.ι).Additive :=
    inferInstanceAs (P.ι ⋙ SheafOfModules.globalSections φ).Additive
  exact Functor.additive_of_comp_faithful _ Q.ι

/-- Sanity (degenerate): for `P` the zero `𝒟`-modules, `Γ_{D̃,λ}` sends every object of `P` to a
zero object of `Q`; fails for a lift of a functor not preserving zero objects.
Catalogue: rt-con-specialized-global-section-functors-d-d-their-derived-versio. -/
theorem globalSectionsLift_isZero (Q : ObjectProperty (ModuleCat.{u} U))
    (h : ∀ M, Limits.IsZero M → Q ((SheafOfModules.globalSections φ).obj M))
    (M : (ObjectProperty.FullSubcategory fun M : SheafOfModules.{u} R => Limits.IsZero M)) :
    Limits.IsZero ((SheafOfModules.globalSectionsLift φ (fun M => Limits.IsZero M) Q h).obj M) :=
  Limits.IsZero.of_full_of_faithful_of_isZero Q.ι _
    (Functor.map_isZero (SheafOfModules.globalSections φ) M.property)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} U)] [EnoughInjectives (SheafOfModules.{u} R)]

/-- Sanity (agreement): on a bounded below complex `K` of injective `𝒟`-modules,
`RΓ(K) ≅ Γ(K)`; fails for the derived functor of any other functor (e.g. `0`).
Catalogue: rt-con-derived-global-sections-functor-r-d-d-modules-modules. -/
theorem derivedGlobalSections_injective (K : HomotopyCategory.Plus (SheafOfModules.{u} R))
    [∀ n : ℤ, Injective (K.obj.as.X n)] :
    Nonempty (DerivedCategory.Qh.obj ((HomotopyCategory.Plus.ι _).obj
      ((SheafOfModules.globalSections φ).mapHomotopyCategoryPlus.obj K)) ≅
        (SheafOfModules.derivedGlobalSectionsAlong φ).obj (DerivedCategory.Plus.Qh.obj K)) := by
  have := (HomotopyCategory.Plus.localizerMorphism_derives ((SheafOfModules.globalSections
    φ).mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι _ ⋙
    DerivedCategory.Qh)).hasPointwiseRightDerivedFunctor
  have hI : IsIso ((Functor.totalRightDerivedUnit ((SheafOfModules.globalSections
    φ).mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι _ ⋙ DerivedCategory.Qh)
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)).app K) := inferInstance
  exact ⟨@asIso _ _ _ _ _ hI⟩

/-- Sanity (characterisation): `RΓ_{D̃,λ}` is compatible with the forgetful functors: on a bounded
below complex `K` of objects of `P` it is `RΓ_𝒟` of `K` viewed as a complex of `𝒟`-modules; fails
for any other functor on `D⁺(P)` (e.g. a shift of it).
Catalogue: rt-con-specialized-global-section-functors-d-d-their-derived-versio. -/
theorem derivedGlobalSectionsLift_fac (P : ObjectProperty (SheafOfModules.{u} R))
    [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    [P.IsClosedUnderFiniteProducts] [HasDerivedCategory.{w''} P.FullSubcategory] :
    Nonempty (DerivedCategory.Plus.Qh ⋙
        SheafOfModules.derivedGlobalSectionsLift.{u, w, w', w''} φ P ≅
      P.ι.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⋙
        SheafOfModules.derivedGlobalSectionsAlong φ) :=
  ⟨by
    dsimp only [SheafOfModules.derivedGlobalSectionsLift]
    exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Localization.fac _ _ _) _ ≪≫ Functor.associator _ _ _⟩

end GlobalSections

end BMRSanity
