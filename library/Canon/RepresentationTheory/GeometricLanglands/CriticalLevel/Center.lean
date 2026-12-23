import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Central
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

universe u v w

open scoped TensorProduct

noncomputable section

namespace LaurentSeries

open PowerSeries

variable (k : Type u) [Field k]

/-- `Der O → Der_k k((t))`, `ξ ↦ ξ(t) ∂_t = (ξ(t)/t)·t∂_t`, a Lie algebra map (Canon's
`eulerDerivation` is `t∂_t`).
See more: Frenkel, Langlands correspondence for loop groups, p. 96, prose.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def vectorFieldDerivation :
    Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Derivation k (LaurentSeries k) (LaurentSeries k) where
  toFun ξ := (HahnSeries.ofPowerSeries ℤ k (ξ X) * HahnSeries.single (-1) 1) • eulerDerivation k
  map_add' ξ η := by simp only [Derivation.add_apply, map_add, add_mul, add_smul]
  map_smul' c ξ := by
    refine Derivation.ext fun a ↦ ?_
    simp only [Derivation.smul_apply, PowerSeries.smul_eq_C_mul, map_mul,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, smul_eq_mul, smul_mul_assoc,
      RingHom.id_apply]
  map_lie' {ξ η} := by
    have hD (ζ : Derivation k k⟦X⟧ k⟦X⟧) (f : k⟦X⟧) : ζ f = ζ X * PowerSeries.derivative k f := by
      set D : Derivation k k⟦X⟧ k⟦X⟧ := ζ - ζ X • PowerSeries.derivative k with hD
      have hDX : D X = 0 := by
        simp only [D, Derivation.coe_sub, Derivation.coe_smul, Pi.sub_apply, Pi.smul_apply,
          derivative_X, smul_eq_mul, mul_one, sub_self]
      have hpoly (p : Polynomial k) : D (p : k⟦X⟧) = 0 := by
        have := Derivation.comp_aeval_eq (X : k⟦X⟧) D p
        rw [hDX, smul_zero] at this
        have h : Polynomial.aeval (R := k) (X : k⟦X⟧) = Polynomial.coeToPowerSeries.algHom k :=
          Polynomial.algHom_ext (by
            rw [Polynomial.aeval_X, Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X,
              Algebra.algebraMap_self, PowerSeries.map_id, id_eq])
        rwa [h, Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self,
          PowerSeries.map_id] at this
      suffices D f = 0 by
        rwa [hD, Derivation.coe_sub, Derivation.coe_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, sub_eq_zero] at this
      ext n
      rw [eq_X_pow_mul_shift_add_trunc (n + 1) f, map_add, hpoly, add_zero, Derivation.leibniz,
        Derivation.leibniz_pow, hDX]
      simp only [mul_zero, smul_zero, add_zero, smul_eq_mul, coeff_X_pow_mul', map_zero]
      rw [if_neg (by omega)]
    have hE (p : k⟦X⟧) : eulerDerivation k (HahnSeries.ofPowerSeries ℤ k p) =
        HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k p) := by
      have hneg (q : k⟦X⟧) {n : ℤ} (hn : n < 0) : (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        rintro ⟨i, rfl⟩
        exact absurd hn (not_lt.mpr (Int.natCast_nonneg i))
      ext n
      change (n : k) * _ = _
      rw [show n = (n - 1) + 1 by ring, HahnSeries.coeff_single_mul_add, one_mul]
      obtain ⟨m, hm⟩ | hn := em (∃ m : ℕ, n = m + 1)
      · rw [hm, add_sub_cancel_right, ← Nat.cast_one, ← Nat.cast_add,
          LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
          coeff_derivative]
        push_cast; ring
      · have hn' : n - 1 < 0 := by
          by_contra h; exact hn ⟨(n - 1).toNat, by omega⟩
        rw [hneg _ hn']
        obtain rfl | hn0 := eq_or_ne n 0
        · rw [sub_add_cancel, Int.cast_zero, zero_mul]
        · rw [sub_add_cancel, hneg _ (by omega), mul_zero]
    refine Derivation.ext fun a ↦ ?_
    set s : LaurentSeries k := HahnSeries.single (-1) 1
    set t : LaurentSeries k := HahnSeries.single 1 1
    have hst : s * t = 1 := by
      simp only [s, t, HahnSeries.single_mul_single, mul_one]; rfl
    simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul,
      Derivation.leibniz, hE, hD ξ (η X), hD η (ξ X), map_sub, map_mul]
    linear_combination (-eulerDerivation k a * s * (HahnSeries.ofPowerSeries ℤ k (ξ X) *
      HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k (η X)) -
      HahnSeries.ofPowerSeries ℤ k (η X) *
      HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k (ξ X)))) * hst

/-- The formula for `vectorFieldDerivation`.
See more: Frenkel, Langlands correspondence for loop groups, p. 96, prose.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem vectorFieldDerivation_apply (ξ : Derivation k k⟦X⟧ k⟦X⟧) (f : LaurentSeries k) :
    vectorFieldDerivation k ξ f =
      HahnSeries.ofPowerSeries ℤ k (ξ X) * HahnSeries.single (-1) 1 * eulerDerivation k f :=
  rfl

end LaurentSeries

namespace LieAlgebra

open LieModule.Cohomology

variable (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- `t^N 𝔤[[t]] ⊆ 𝔤((t))`: the image of `𝔤 ⊗ k[[t]]` under multiplication by `t^N`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-center-completed-enveloping-algebra-affine-kac-moody-algebra. -/
def FormalLoopAlgebra.congruence (N : ℕ) : Submodule k (formalLoopAlgebra k g) :=
  LinearMap.range (((LinearMap.mulLeft k (HahnSeries.single (N : ℤ) (1 : k))).comp
    (IsScalarTower.toAlgHom k (PowerSeries k) (LaurentSeries k)).toLinearMap).rTensor g)

section DerO

open LaurentSeries PowerSeries

omit [CharZero k] in
/-- `add_lie` in `𝔤((t))`, stated at the loop-algebra instance.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem loop_add_lie (u u' v : formalLoopAlgebra k g) :
    ⁅u + u', v⁆ = ⁅u, v⁆ + ⁅u', v⁆ :=
  add_lie u u' v
omit [CharZero k] in
/-- `lie_add` in `𝔤((t))`, stated at the loop-algebra instance.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem loop_lie_add (u v v' : formalLoopAlgebra k g) :
    ⁅u, v + v'⁆ = ⁅u, v⁆ + ⁅u, v'⁆ :=
  lie_add u v v'
omit [CharZero k] in
/-- `zero_lie` in `𝔤((t))`, stated at the loop-algebra instance.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem loop_zero_lie (v : formalLoopAlgebra k g) :
    ⁅(0 : formalLoopAlgebra k g), v⁆ = 0 :=
  zero_lie v
omit [CharZero k] in
/-- `lie_zero` in `𝔤((t))`, stated at the loop-algebra instance.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem loop_lie_zero (u : formalLoopAlgebra k g) :
    ⁅u, (0 : formalLoopAlgebra k g)⁆ = 0 :=
  lie_zero u

end DerO

variable (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

section DerO

open LaurentSeries PowerSeries

/-- The cocycle of `ĝ_κ` as a bilinear map on `𝔤((t))`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
abbrev cocycleMap : formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g →ₗ[k]
    TrivialLieModule k (formalLoopAlgebra k g) k := (kacMoodyCocycle k g κ hκ hκs : _)

/-- The affine Kac–Moody algebra `ĝ_κ = 𝔤((t)) ⊕ k·1` of level `κ`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-center-completed-enveloping-algebra-affine-kac-moody-algebra. -/
abbrev FormalAffineKacMoody : Type (max u v) := ofTwoCocycle (kacMoodyCocycle k g κ hκ hκs)

end DerO

namespace FormalAffineKacMoody

/-- The central element `1 = (0, 1)` of `ĝ_κ`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-center-completed-enveloping-algebra-affine-kac-moody-algebra. -/
def one : center k (FormalAffineKacMoody k g κ hκ hκs) :=
  ⟨ofProd _ (0, (TrivialLieModule.equiv k _ k).symm 1), (LieModule.mem_maxTrivSubmodule ..).mpr
    fun x ↦ by
      simp only [bracket_ofTwoCocycle, Equiv.symm_apply_apply, lie_zero, twoCochain_val_apply,
        map_zero, trivial_lie_zero, add_zero, sub_self]; rfl⟩

/-- `U_κ(ĝ) = U(ĝ_κ)/(1 - 1)`, whose modules are the `ĝ_κ`-modules on which `1` acts as `1`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-center-completed-enveloping-algebra-affine-kac-moody-algebra. -/
abbrev Enveloping : Type (max u v) := NormalizedEnvelopingAlgebra k (one k g κ hκ hκs)

/-- The image in `U_κ(ĝ)` of a loop `u ∈ 𝔤((t))`, i.e. of `(u, 0) ∈ ĝ_κ`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-center-completed-enveloping-algebra-affine-kac-moody-algebra. -/
def loop (u : formalLoopAlgebra k g) : Enveloping k g κ hκ hκs :=
  NormalizedEnvelopingAlgebra.mk k _ (UniversalEnvelopingAlgebra.ι k (ofProd _ (u, 0)))

/-- A `ĝ_κ`-module is smooth if each vector is killed by `t^N 𝔤[[t]]` for some `N`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-center-completed-enveloping-algebra-affine-kac-moody-algebra. -/
def IsSmooth (M : Type w) [AddCommGroup M] [Module (Enveloping k g κ hκ hκs) M] : Prop :=
  ∀ v : M, ∃ N : ℕ, ∀ u ∈ FormalLoopAlgebra.congruence k g N, loop k g κ hκ hκs u • v = 0

/-- The category `ĝ_κ-mod` of smooth `ĝ_κ`-modules on which `1` acts as the identity.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-center-completed-enveloping-algebra-affine-kac-moody-algebra. -/
abbrev SmoothModule : Type _ :=
  CategoryTheory.ObjectProperty.FullSubcategory
    fun M : ModuleCat.{w} (Enveloping k g κ hκ hκs) ↦ IsSmooth k g κ hκ hκs M

/-- `Z_κ(ĝ)`, the centre of `ĝ_κ-mod` (Frenkel: the centre of the completed enveloping algebra
`Ũ_κ(ĝ)`), with the modules in `ModuleCat.{max u v}`, the universe of `U_κ(ĝ)`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-center-completed-enveloping-algebra-affine-kac-moody-algebra. -/
abbrev CompletedCenter : Type _ :=
  CategoryTheory.CatCenter (SmoothModule.{u, v, max u v} k g κ hκ hκs)

/-- The vacuum module `V_κ(𝔤) = U_κ(ĝ) ⊗_{U(𝔤[[t]] ⊕ k1)} k = U_κ(ĝ)/U_κ(ĝ)·𝔤[[t]]`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
abbrev VacuumModule : Type (max u v) :=
  Enveloping k g κ hκ hκs ⧸ Submodule.span (Enveloping k g κ hκ hκs)
    (loop k g κ hκ hκs '' (FormalLoopAlgebra.congruence k g 0 : Set (formalLoopAlgebra k g)))

/-- The vacuum vector `|0⟩ ∈ V_κ(𝔤)`, the class of `1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def vacuum : VacuumModule k g κ hκ hκs := Submodule.Quotient.mk 1

/-- The `𝔤[[t]]`-invariants `V_κ(𝔤)^{𝔤[[t]]}` of the vacuum module.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §8.4, unnumbered.
Catalogue: rt-not-notation-z-center-vacuum-algebra-critical-level. -/
def vacuumInvariants : Submodule k (VacuumModule k g κ hκ hκs) where
  carrier := {v | ∀ u ∈ FormalLoopAlgebra.congruence k g 0, loop k g κ hκ hκs u • v = 0}
  add_mem' {a b} ha hb u hu := by
    change loop k g κ hκ hκs u • (a + b) = 0; rw [smul_add, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := smul_zero _
  smul_mem' c v hv u hu := by
    change loop k g κ hκ hκs u • (c • v) = 0
    rw [algebra_compatible_smul (Enveloping k g κ hκ hκs) c v, smul_smul, ← Algebra.commutes,
      ← smul_smul, hv u hu, smul_zero]

section DerO

open LaurentSeries PowerSeries

/-- `Der O` acting on `ĝ_κ` by Lie derivations: `ξ ⊗ 1` on `𝔤((t))`, `0` on `1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def derivation : Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆
    LieDerivation k (FormalAffineKacMoody k g κ hκ hκs) (FormalAffineKacMoody k g κ hκ hκs) where
  toFun ξ :=
    { toFun x := ofProd _
        ((vectorFieldDerivation k ξ).toLinearMap.rTensor g ((ofProd _).symm x).1, 0)
      map_add' x y := by
        rw [of_symm_add, Prod.fst_add, map_add, ← of_add, Prod.mk_add_mk, add_zero]
      map_smul' c x := by
        rw [of_symm_smul, Prod.smul_fst, map_smul, RingHom.id_apply, ← of_smul, Prod.smul_mk,
          smul_zero]
      leibniz' x y := by
        have hlie (u v : formalLoopAlgebra k g) :
            (vectorFieldDerivation k ξ).toLinearMap.rTensor g ⁅u, v⁆ =
              ⁅u, (vectorFieldDerivation k ξ).toLinearMap.rTensor g v⁆ -
                ⁅v, (vectorFieldDerivation k ξ).toLinearMap.rTensor g u⁆ := by
          induction u using TensorProduct.induction_on with
          | zero => simp only [loop_zero_lie, loop_lie_zero, map_zero, sub_zero]
          | add u u' hu hu' => simp only [loop_add_lie, loop_lie_add, map_add, hu, hu']; abel
          | tmul f a =>
            induction v using TensorProduct.induction_on with
            | zero => simp only [loop_zero_lie, loop_lie_zero, map_zero, sub_zero]
            | add v v' hv hv' => simp only [loop_add_lie, loop_lie_add, map_add, hv, hv']; abel
            | tmul h b =>
              simp only [ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
                Derivation.leibniz, smul_eq_mul]
              rw [show ⁅b, a⁆ = -⁅a, b⁆ from (lie_skew b a).symm, TensorProduct.tmul_neg,
                sub_neg_eq_add, TensorProduct.add_tmul]
        have hcoc (u v : formalLoopAlgebra k g) :
            cocycleMap k g κ hκ hκs u ((vectorFieldDerivation k ξ).toLinearMap.rTensor g v) =
              cocycleMap k g κ hκ hκs v ((vectorFieldDerivation k ξ).toLinearMap.rTensor g u) := by
          induction u using TensorProduct.induction_on with
          | zero => simp only [map_zero, LinearMap.zero_apply]
          | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
          | tmul f a =>
            induction v using TensorProduct.induction_on with
            | zero => simp only [map_zero, LinearMap.zero_apply]
            | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
            | tmul h b =>
              simp only [cocycleMap, kacMoodyCocycle, LinearMap.rTensor_tmul,
                vectorFieldDerivation_apply, LinearMap.compr₂_apply,
                LinearMap.BilinForm.tensorDistrib_tmul, residuePairing, constantPairing,
                LinearMap.comp_apply, Derivation.coeFn_coe, LinearMap.mul_apply',
                HahnSeries.coeff.linearMap_apply, hκs.eq a b]
              congr 3; ring
        have hsub (a b) : ofProd (kacMoodyCocycle k g κ hκ hκs) a -
            ofProd (kacMoodyCocycle k g κ hκ hκs) b = ofProd _ (a - b) := rfl
        simp only [LinearMap.coe_mk, AddHom.coe_mk, bracket_ofTwoCocycle, Equiv.symm_apply_apply,
          hsub]
        congr 1
        refine Prod.ext ?_ ?_
        · exact hlie _ _
        · simp only [trivial_lie_zero, add_zero, sub_zero, Prod.snd_sub]
          rw [eq_comm, sub_eq_zero]
          exact hcoc _ _ }
  map_add' ξ η := LieDerivation.ext fun x ↦ by
    simp only [LieDerivation.add_apply, LieDerivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, Derivation.coe_add_linearMap, LinearMap.rTensor_add, LinearMap.add_apply]
    rw [← of_add, Prod.mk_add_mk, add_zero]
  map_smul' c ξ := LieDerivation.ext fun x ↦ by
    simp only [LieDerivation.smul_apply, LieDerivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk,
      map_smul, Derivation.coe_smul_linearMap, LinearMap.rTensor_smul, LinearMap.smul_apply,
      RingHom.id_apply]
    rw [← of_smul, Prod.smul_mk, smul_zero]
  map_lie' {ξ η} := LieDerivation.ext fun x ↦ by
    have hsub (a b) : ofProd (kacMoodyCocycle k g κ hκ hκs) a -
        ofProd (kacMoodyCocycle k g κ hκ hκs) b = ofProd _ (a - b) := rfl
    simp only [LieDerivation.commutator_apply, LieDerivation.mk_coe, LinearMap.coe_mk,
      AddHom.coe_mk, LieHom.map_lie, Derivation.commutator_coe_linear_map, Ring.lie_def,
      LinearMap.rTensor_sub, Module.End.mul_eq_comp, LinearMap.rTensor_comp, LinearMap.sub_apply,
      LinearMap.comp_apply, Equiv.symm_apply_apply, hsub, Prod.mk_sub_mk, sub_zero]

section Enveloping

attribute [local instance 100] LieRing.ofAssociativeRing

open TrivSqZeroExt

/-- The image of `x ∈ ĝ_κ` in `U_κ(ĝ)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
abbrev ofLie : FormalAffineKacMoody k g κ hκ hκs →ₗ⁅k⁆ Enveloping k g κ hκ hκs :=
  (NormalizedEnvelopingAlgebra.mk k _).toLieHom.comp (UniversalEnvelopingAlgebra.ι k)

/-- `ĝ_κ → U_κ(ĝ)` maps brackets to commutators.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem ofLie_lie (x y : FormalAffineKacMoody k g κ hκ hκs) :
    ofLie k g κ hκ hκs ⁅x, y⁆ = ofLie k g κ hκ hκs x * ofLie k g κ hκ hκs y -
      ofLie k g κ hκ hκs y * ofLie k g κ hκ hκs x :=
  (ofLie k g κ hκ hκs).map_lie x y

/-- `1 ∈ ĝ_κ` maps to `1 ∈ U_κ(ĝ)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem ofLie_one : ofLie k g κ hκ hκs (one k g κ hκ hκs) = 1 :=
  (RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩).trans (map_one _)

/-- `x ↦ x + ε ξ(x)`, a Lie map `ĝ_κ → U_κ(ĝ)[ε]` (`ε² = 0`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def derivationLieHom (ξ : Derivation k k⟦X⟧ k⟦X⟧) : FormalAffineKacMoody k g κ hκ hκs →ₗ⁅k⁆
    TrivSqZeroExt (Enveloping k g κ hκ hκs) (Enveloping k g κ hκ hκs) where
  toFun x := inl (ofLie k g κ hκ hκs x) + inr (ofLie k g κ hκ hκs (derivation k g κ hκ hκs ξ x))
  map_add' x y := by simp only [map_add, inl_add, inr_add]; abel
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply, smul_add, inl_smul, inr_smul]
  map_lie' {x y} := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [Ring.lie_def, fst_sub, fst_mul, fst_add, fst_inl, fst_inr, add_zero, ofLie_lie]
    · simp only [Ring.lie_def, snd_sub, snd_mul, snd_add, fst_add, snd_inl, snd_inr, fst_inl,
        fst_inr, add_zero, zero_add, smul_eq_mul, op_smul_eq_mul,
        LieDerivation.apply_lie_eq_sub, map_sub, ofLie_lie]
      abel

/-- The formula for `derivationLieHom`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem derivationLieHom_apply (ξ : Derivation k k⟦X⟧ k⟦X⟧)
    (x : FormalAffineKacMoody k g κ hκ hκs) :
    derivationLieHom k g κ hκ hκs ξ x =
      inl (ofLie k g κ hκ hκs x) + inr (ofLie k g κ hκ hκs (derivation k g κ hκ hκs ξ x)) :=
  rfl

/-- The algebra map `U_κ(ĝ) → U_κ(ĝ)[ε]`, `a ↦ a + ε ξ(a)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def derivationLift (ξ : Derivation k k⟦X⟧ k⟦X⟧) : Enveloping k g κ hκ hκs →ₐ[k]
    TrivSqZeroExt (Enveloping k g κ hκ hκs) (Enveloping k g κ hκ hκs) :=
  RingQuot.liftAlgHom k ⟨UniversalEnvelopingAlgebra.lift k (derivationLieHom k g κ hκ hκs ξ), by
    rintro a b ⟨rfl, rfl⟩
    have h0 : derivation k g κ hκ hκs ξ (one k g κ hκ hκs) = 0 := by
      change ofProd _ ((vectorFieldDerivation k ξ).toLinearMap.rTensor g
        ((ofProd _).symm (ofProd _ (0, _))).1, 0) = 0
      rw [Equiv.symm_apply_apply, map_zero]
      exact of_zero (kacMoodyCocycle k g κ hκ hκs)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, map_one, derivationLieHom_apply, h0, map_zero,
      inr_zero, add_zero, ofLie_one, inl_one]⟩

/-- `derivationLift` on the image of `ĝ_κ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem derivationLift_ofLie (ξ : Derivation k k⟦X⟧ k⟦X⟧)
    (x : FormalAffineKacMoody k g κ hκ hκs) :
    derivationLift k g κ hκ hκs ξ (ofLie k g κ hκ hκs x) =
      inl (ofLie k g κ hκ hκs x) + inr (ofLie k g κ hκ hκs (derivation k g κ hκ hκs ξ x)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans
    (UniversalEnvelopingAlgebra.lift_ι_apply k (derivationLieHom k g κ hκ hκs ξ) x)

/-- The derivation of `U_κ(ĝ)` extending `ξ ∈ Der O`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def envelopingDerivationAux (ξ : Derivation k k⟦X⟧ k⟦X⟧) :
    Enveloping k g κ hκ hκs →ₗ[k] Enveloping k g κ hκ hκs where
  toFun a := (derivationLift k g κ hκ hκs ξ a).snd
  map_add' a b := by rw [map_add, snd_add]
  map_smul' c a := by rw [map_smul, snd_smul, RingHom.id_apply]

/-- `Der O` acting on `U_κ(ĝ)` by derivations, extending its action on `ĝ_κ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def envelopingDerivation :
    Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Module.End k (Enveloping k g κ hκ hκs) := by
  have hfst (ξ : Derivation k k⟦X⟧ k⟦X⟧) (a : Enveloping k g κ hκ hκs) :
      (derivationLift k g κ hκ hκs ξ a).fst = a := by
    have : (fstHom k (Enveloping k g κ hκ hκs) (Enveloping k g κ hκ hκs)).comp
        (derivationLift k g κ hκ hκs ξ) = AlgHom.id k _ := by
      refine RingQuot.ringQuot_ext' k _ _
        (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_))
      have := derivationLift_ofLie k g κ hκ hκs ξ x
      simp only [ofLie, LieHom.comp_apply, AlgHom.coe_toLieHom,
        NormalizedEnvelopingAlgebra.mk] at this
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_comp,
        this, fstHom_apply, fst_add, fst_inl, fst_inr, add_zero, AlgHom.id_apply]
    exact congr($this a)
  have hmul (ξ : Derivation k k⟦X⟧ k⟦X⟧) (a b : Enveloping k g κ hκ hκs) :
      envelopingDerivationAux k g κ hκ hκs ξ (a * b) =
        a * envelopingDerivationAux k g κ hκ hκs ξ b +
          envelopingDerivationAux k g κ hκ hκs ξ a * b := by
    simp only [envelopingDerivationAux, LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul,
      hfst, smul_eq_mul, op_smul_eq_mul]
  have hgen (ξ : Derivation k k⟦X⟧ k⟦X⟧) (x : FormalAffineKacMoody k g κ hκ hκs) :
      envelopingDerivationAux k g κ hκ hκs ξ (ofLie k g κ hκ hκs x) =
        ofLie k g κ hκ hκs (derivation k g κ hκ hκs ξ x) := by
    simp only [envelopingDerivationAux, LinearMap.coe_mk, AddHom.coe_mk, derivationLift_ofLie,
      snd_add, snd_inl, snd_inr, zero_add]
  have huniq (ξ : Derivation k k⟦X⟧ k⟦X⟧)
      (D : Enveloping k g κ hκ hκs →ₗ[k] Enveloping k g κ hκ hκs)
      (hDmul : ∀ a b, D (a * b) = a * D b + D a * b)
      (hDgen : ∀ x, D (ofLie k g κ hκ hκs x) =
        ofLie k g κ hκ hκs (derivation k g κ hκ hκs ξ x)) :
      D = envelopingDerivationAux k g κ hκ hκs ξ := by
    have h1 : D 1 = 0 := by
      have := hDmul 1 1
      rw [mul_one, one_mul, mul_one, left_eq_add] at this
      exact this
    let F : Enveloping k g κ hκ hκs →ₐ[k]
        TrivSqZeroExt (Enveloping k g κ hκ hκs) (Enveloping k g κ hκ hκs) :=
      { toFun a := inl a + inr (D a)
        map_one' := by rw [h1, inr_zero, add_zero, inl_one]
        map_mul' a b := by
          refine TrivSqZeroExt.ext ?_ ?_
          · simp only [fst_mul, fst_add, fst_inl, fst_inr, add_zero]
          · simp only [snd_mul, snd_add, fst_add, snd_inl, snd_inr, fst_inl, fst_inr, add_zero,
              zero_add, smul_eq_mul, op_smul_eq_mul, hDmul]
        map_zero' := by rw [map_zero, inl_zero, inr_zero, add_zero]
        map_add' a b := by rw [map_add, inl_add, inr_add]; abel
        commutes' c := by
          have hc : D (algebraMap k _ c) = 0 := by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
          simp only [hc, inr_zero, add_zero]
          rfl }
    have hF : F = derivationLift k g κ hκ hκs ξ := by
      refine RingQuot.ringQuot_ext' k _ _
        (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_))
      exact (congrArg (fun y ↦ inl (ofLie k g κ hκ hκs x) + inr y) (hDgen x)).trans
        (derivationLift_ofLie k g κ hκ hκs ξ x).symm
    refine LinearMap.ext fun a ↦ ?_
    have := congrArg TrivSqZeroExt.snd (congr($hF a))
    simp only [F, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add,
      snd_inl, snd_inr, zero_add] at this
    exact this
  exact
    { toFun := envelopingDerivationAux k g κ hκ hκs
      map_add' ξ η := (huniq _ _
        (fun a b ↦ by simp only [LinearMap.add_apply, hmul]; noncomm_ring)
        (fun x ↦ by simp only [LinearMap.add_apply, hgen, map_add, LieDerivation.add_apply])).symm
      map_smul' c ξ := (huniq _ _
        (fun a b ↦ by
          simp only [LinearMap.smul_apply, hmul, smul_add, mul_smul_comm, smul_mul_assoc])
        (fun x ↦ by simp only [LinearMap.smul_apply, hgen, map_smul,
          LieDerivation.smul_apply, RingHom.id_apply])).symm
      map_lie' {ξ η} := (huniq _ _
        (fun a b ↦ by
          simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, hmul, map_add]
          noncomm_ring)
        (fun x ↦ by simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
          hgen, LieHom.map_lie, LieDerivation.commutator_apply, map_sub])).symm }

/-- `envelopingDerivation ξ` is `envelopingDerivationAux ξ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem envelopingDerivation_apply (ξ : Derivation k k⟦X⟧ k⟦X⟧)
    (a : Enveloping k g κ hκ hκs) :
    envelopingDerivation k g κ hκ hκs ξ a = envelopingDerivationAux k g κ hκ hκs ξ a :=
  rfl

/-- `ξ ∈ Der O` on `V_κ(𝔤)`, induced from `U_κ(ĝ)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def vacuumDerivationAux (ξ : Derivation k k⟦X⟧ k⟦X⟧) : Module.End k (VacuumModule k g κ hκ hκs) :=
  let J := Submodule.span (Enveloping k g κ hκ hκs)
    (loop k g κ hκ hκs '' (FormalLoopAlgebra.congruence k g 0 : Set (formalLoopAlgebra k g)))
  have hJ (a : Enveloping k g κ hκ hκs) (ha : a ∈ J) :
      envelopingDerivation k g κ hκ hκs ξ a ∈ J := by
    have hfst (a : Enveloping k g κ hκ hκs) : (derivationLift k g κ hκ hκs ξ a).fst = a := by
      have : (fstHom k (Enveloping k g κ hκ hκs) (Enveloping k g κ hκ hκs)).comp
          (derivationLift k g κ hκ hκs ξ) = AlgHom.id k _ := by
        refine RingQuot.ringQuot_ext' k _ _
          (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_))
        have := derivationLift_ofLie k g κ hκ hκs ξ x
        simp only [ofLie, LieHom.comp_apply, AlgHom.coe_toLieHom,
          NormalizedEnvelopingAlgebra.mk] at this
        simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_comp,
          this, fstHom_apply, fst_add, fst_inl, fst_inr, add_zero, AlgHom.id_apply]
      exact congr($this a)
    have hmul (a b : Enveloping k g κ hκ hκs) : envelopingDerivation k g κ hκ hκs ξ (a * b) =
        a * envelopingDerivation k g κ hκ hκs ξ b + envelopingDerivation k g κ hκ hκs ξ a * b := by
      simp only [envelopingDerivation_apply, envelopingDerivationAux, LinearMap.coe_mk,
        AddHom.coe_mk, map_mul, snd_mul, hfst, smul_eq_mul, op_smul_eq_mul]
    have hvf (p : k⟦X⟧) : vectorFieldDerivation k ξ (HahnSeries.ofPowerSeries ℤ k p) =
        HahnSeries.ofPowerSeries ℤ k (ξ X * PowerSeries.derivative k p) := by
      have hneg (q : k⟦X⟧) {n : ℤ} (hn : n < 0) : (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        rintro ⟨i, rfl⟩
        exact absurd hn (not_lt.mpr (Int.natCast_nonneg i))
      have hE : eulerDerivation k (HahnSeries.ofPowerSeries ℤ k p) =
          HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k p) := by
        ext n
        change (n : k) * _ = _
        rw [show n = (n - 1) + 1 by ring, HahnSeries.coeff_single_mul_add, one_mul]
        obtain ⟨m, hm⟩ | hn := em (∃ m : ℕ, n = m + 1)
        · rw [hm, add_sub_cancel_right, ← Nat.cast_one, ← Nat.cast_add,
            LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
            coeff_derivative]
          push_cast; ring
        · have hn' : n - 1 < 0 := by
            by_contra h; exact hn ⟨(n - 1).toNat, by omega⟩
          rw [hneg _ hn']
          obtain rfl | hn0 := eq_or_ne n 0
          · rw [sub_add_cancel, Int.cast_zero, zero_mul]
          · rw [sub_add_cancel, hneg _ (by omega), mul_zero]
      have hst : (HahnSeries.single (-1 : ℤ) (1 : k)) * HahnSeries.single 1 1 = 1 := by
        rw [HahnSeries.single_mul_single, mul_one]; rfl
      rw [vectorFieldDerivation_apply, hE, map_mul]
      linear_combination (HahnSeries.ofPowerSeries ℤ k (ξ X) *
        HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k p)) * hst
    have hcong (u : formalLoopAlgebra k g) (hu : u ∈ FormalLoopAlgebra.congruence k g 0) :
        (vectorFieldDerivation k ξ).toLinearMap.rTensor g u ∈
          FormalLoopAlgebra.congruence k g 0 := by
      obtain ⟨w, rfl⟩ := hu
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact zero_mem _
      | add w w' hw hw' => rw [map_add, map_add]; exact add_mem hw hw'
      | tmul p x =>
        refine ⟨(ξ X * PowerSeries.derivative k p) ⊗ₜ x, ?_⟩
        simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          Nat.cast_zero, HahnSeries.single_zero_one, one_mul, AlgHom.toLinearMap_apply,
          IsScalarTower.coe_toAlgHom', LaurentSeries.coe_algebraMap, Derivation.coeFn_coe, hvf]
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      have hl : envelopingDerivation k g κ hκ hκs ξ (loop k g κ hκ hκs u) =
          loop k g κ hκ hκs ((vectorFieldDerivation k ξ).toLinearMap.rTensor g u) := by
        rw [envelopingDerivation_apply]
        simp only [envelopingDerivationAux, LinearMap.coe_mk, AddHom.coe_mk, loop]
        exact (congrArg TrivSqZeroExt.snd (derivationLift_ofLie k g κ hκ hκs ξ _)).trans
          (by rw [snd_add, snd_inl, snd_inr, zero_add]; rfl)
      rw [hl]
      exact Submodule.subset_span ⟨_, hcong u hu, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul b x hx hx' =>
      rw [smul_eq_mul, hmul]
      exact add_mem (Submodule.smul_mem _ b hx') (Submodule.smul_mem _ _ hx)
  (Submodule.Quotient.restrictScalarsEquiv k J).toLinearMap ∘ₗ
    (J.restrictScalars k).mapQ (J.restrictScalars k) (envelopingDerivation k g κ hκ hκs ξ)
      (fun a ha ↦ hJ a ha) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k J).symm.toLinearMap

/-- `vacuumDerivationAux` on classes.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem vacuumDerivationAux_mk (ξ : Derivation k k⟦X⟧ k⟦X⟧)
    (a : Enveloping k g κ hκ hκs) :
    vacuumDerivationAux k g κ hκ hκs ξ (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (envelopingDerivation k g κ hκ hκs ξ a) :=
  rfl

/-- The `Der O`-action on the vacuum module `V_κ(𝔤)` (the infinitesimal `Aut O`-action),
compatible with `ĝ_κ` and killing `|0⟩`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def vacuumDerivation :
    Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Module.End k (VacuumModule k g κ hκ hκs) where
  toFun := vacuumDerivationAux k g κ hκ hκs
  map_add' ξ η := LinearMap.ext fun v ↦ Submodule.Quotient.induction_on _ v fun a ↦ by
    simp only [LinearMap.add_apply, vacuumDerivationAux_mk, map_add, Submodule.Quotient.mk_add]
  map_smul' c ξ := LinearMap.ext fun v ↦ Submodule.Quotient.induction_on _ v fun a ↦ by
    simp only [LinearMap.smul_apply, vacuumDerivationAux_mk, map_smul, RingHom.id_apply,
      Submodule.Quotient.mk_smul]
  map_lie' {ξ η} := LinearMap.ext fun v ↦ Submodule.Quotient.induction_on _ v fun a ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, vacuumDerivationAux_mk,
      LieHom.map_lie, Submodule.Quotient.mk_sub]

/-- `vacuumDerivation` on classes.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem vacuumDerivation_mk (ξ : Derivation k k⟦X⟧ k⟦X⟧) (a : Enveloping k g κ hκ hκs) :
    vacuumDerivation k g κ hκ hκs ξ (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (envelopingDerivation k g κ hκ hκs ξ a) :=
  rfl

/-- `φ ↦ [ξ, φ]` on `End_{U_κ}(V_κ)`: `[ξ, φ]` is again `U_κ(ĝ)`-linear, because `ξ` acts
on `V_κ` compatibly with its action on `U_κ(ĝ)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def vacuumEndDerivationAux (ξ : Derivation k k⟦X⟧ k⟦X⟧)
    (φ : Module.End (Enveloping k g κ hκ hκs) (VacuumModule k g κ hκ hκs)) :
    Module.End (Enveloping k g κ hκ hκs) (VacuumModule k g κ hκ hκs) where
  toFun := ⇑(vacuumDerivation k g κ hκ hκs ξ ∘ₗ φ.restrictScalars k -
    φ.restrictScalars k ∘ₗ vacuumDerivation k g κ hκ hκs ξ :
      Module.End k (VacuumModule k g κ hκ hκs))
  map_add' := LinearMap.map_add _
  map_smul' a v := by
    have hfst (b : Enveloping k g κ hκ hκs) : (derivationLift k g κ hκ hκs ξ b).fst = b := by
      have : (fstHom k (Enveloping k g κ hκ hκs) (Enveloping k g κ hκ hκs)).comp
          (derivationLift k g κ hκ hκs ξ) = AlgHom.id k _ := by
        refine RingQuot.ringQuot_ext' k _ _
          (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_))
        have := derivationLift_ofLie k g κ hκ hκs ξ x
        simp only [ofLie, LieHom.comp_apply, AlgHom.coe_toLieHom,
          NormalizedEnvelopingAlgebra.mk] at this
        simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_comp,
          this, fstHom_apply, fst_add, fst_inl, fst_inr, add_zero, AlgHom.id_apply]
      exact congr($this b)
    have hmul (b c : Enveloping k g κ hκ hκs) :
        (envelopingDerivation k g κ hκ hκs ξ (b * c) : Enveloping k g κ hκ hκs) =
          b * envelopingDerivation k g κ hκ hκs ξ c +
            envelopingDerivation k g κ hκ hκs ξ b * c := by
      simp only [envelopingDerivation_apply, envelopingDerivationAux, LinearMap.coe_mk,
        AddHom.coe_mk, map_mul, snd_mul, hfst, smul_eq_mul, op_smul_eq_mul]
    have hsmul (b : Enveloping k g κ hκ hκs) (w : VacuumModule k g κ hκ hκs) :
        (vacuumDerivation k g κ hκ hκs ξ (b • w) : VacuumModule k g κ hκ hκs) =
          envelopingDerivation k g κ hκ hκs ξ b • w + b • vacuumDerivation k g κ hκ hκs ξ w :=
      Submodule.Quotient.induction_on _ w fun c ↦
        (congrArg Submodule.Quotient.mk (hmul b c)).trans
          ((Submodule.Quotient.mk_add _).trans (add_comm _ _))
    have h1 : (φ (a • v) : VacuumModule k g κ hκ hκs) = a • φ v := φ.map_smul a v
    have h2 : (φ (envelopingDerivation k g κ hκ hκs ξ a • v +
        a • vacuumDerivation k g κ hκ hκs ξ v) : VacuumModule k g κ hκ hκs) =
          envelopingDerivation k g κ hκ hκs ξ a • φ v +
            a • φ (vacuumDerivation k g κ hκ hκs ξ v) :=
      (φ.map_add _ _).trans (congrArg₂ (· + ·) (φ.map_smul _ _) (φ.map_smul _ _))
    show vacuumDerivation k g κ hκ hκs ξ (φ (a • v)) -
        φ (vacuumDerivation k g κ hκ hκs ξ (a • v)) =
      a • (vacuumDerivation k g κ hκ hκs ξ (φ v) - φ (vacuumDerivation k g κ hκ hκs ξ v))
    exact (congrArg₂ (· - ·) ((congrArg (vacuumDerivation k g κ hκ hκs ξ) h1).trans
      (hsmul a (φ v))) ((congrArg φ (hsmul a v)).trans h2)).trans
        ((add_sub_add_left_eq_sub _ _ _).trans (smul_sub a _ _).symm)

/-- The formula for `vacuumEndDerivationAux`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
@[simp] theorem vacuumEndDerivationAux_apply (ξ : Derivation k k⟦X⟧ k⟦X⟧)
    (φ : Module.End (Enveloping k g κ hκ hκs) (VacuumModule k g κ hκ hκs))
    (v : VacuumModule k g κ hκ hκs) :
    vacuumEndDerivationAux k g κ hκ hκs ξ φ v =
      vacuumDerivation k g κ hκ hκs ξ (φ v) - φ (vacuumDerivation k g κ hκ hκs ξ v) :=
  rfl

end Enveloping

end DerO

end FormalAffineKacMoody

variable [FiniteDimensional k g]

/-- The vacuum module `V_{κc}(𝔤)` at the critical level `κc = -½ Killing`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
abbrev CriticalVacuumModule : Type (max u v) :=
  FormalAffineKacMoody.VacuumModule k g (kacMoodyForm k g)
    (fun x y z ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg])
    ⟨fun x y ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩

/-- The Feigin–Frenkel algebra `z_𝔤(O) = End_{ĝ}(V_{κc}(𝔤))` (commutative by BD 2.5.2(i)).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
abbrev FeiginFrenkelAlgebra : Type (max u v) :=
  Module.End (FormalAffineKacMoody.Enveloping k g (kacMoodyForm k g) _ _) (CriticalVacuumModule k g)

/-- `z(𝔤)`, the centre of the vacuum vertex algebra `V_{-h∨}(𝔤)`: the vectors of `V_{κc}(𝔤)`
annihilated by `𝔤[[t]]`.
See more: Frenkel, Lectures on the Langlands program and conformal field theory, §8.4, unnumbered.
Catalogue: rt-not-notation-z-center-vacuum-algebra-critical-level. -/
abbrev criticalVacuumCenter : Submodule k (CriticalVacuumModule k g) :=
  FormalAffineKacMoody.vacuumInvariants k g (kacMoodyForm k g) _ _

/-- The `Der O`-action on `z_𝔤(O)`, `φ ↦ [ξ, φ]` through the action on `V_{κc}(𝔤)`: the
infinitesimal form of the `Aut O`-action of BD (the group `Aut O` is not built).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.7.2, unnumbered.
Catalogue: rt-def-center-vacuum-module-critical-level. -/
def feiginFrenkelDerivation (ξ : Derivation k (PowerSeries k) (PowerSeries k)) :
    Module.End k (FeiginFrenkelAlgebra k g) where
  toFun φ := FormalAffineKacMoody.vacuumEndDerivationAux k g (kacMoodyForm k g) _ _ ξ φ
  map_add' φ ψ := LinearMap.ext fun v ↦
    (congrArg₂ (· - ·) (map_add (FormalAffineKacMoody.vacuumDerivation k g _ _ _ ξ) (φ v) (ψ v))
      rfl).trans (add_sub_add_comm _ _ _ _)
  map_smul' c φ := LinearMap.ext fun v ↦
    (congrArg₂ (· - ·) (map_smul (FormalAffineKacMoody.vacuumDerivation k g _ _ _ ξ) c (φ v))
      rfl).trans (smul_sub c _ _).symm

end LieAlgebra

namespace PowerSeries

variable (k : Type u) [CommRing k]

/-- The action of `Der O` on the `λ`-densities `Ω^λ = O (dt)^λ` (carrier `O`, `f ↔ f (dt)^λ`):
`φ ∂_t · f (dt)^λ = (φ f' + λ f φ') (dt)^λ`, with `φ = ξ(t)` for `ξ ∈ Der O`.
See more: Frenkel, Langlands correspondence for loop groups, p. 96, prose.
Catalogue: rt-con-densities-disc. -/
def densityAction (lam : k) : Derivation k k⟦X⟧ k⟦X⟧ →ₗ[k] Module.End k k⟦X⟧ where
  toFun ξ := LinearMap.mulLeft k (ξ X) ∘ₗ (derivative k).toLinearMap +
    lam • LinearMap.mulLeft k (derivative k (ξ X))
  map_add' ξ η := LinearMap.ext fun f ↦ by
    simp only [Derivation.add_apply, map_add, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.smul_apply, add_mul, smul_add]; abel
  map_smul' c ξ := LinearMap.ext fun f ↦ by
    simp only [Derivation.smul_apply, Derivation.map_smul, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, RingHom.id_apply,
      smul_add, smul_mul_assoc, smul_comm c lam]

end PowerSeries

namespace AlgebraicGeometry

open PowerSeries TensorProduct

/-- An `^LG`-torsor `F_A = Spec P` over `Spec A` (`^LG = Spec H`) with a `Der O`-action compatible
with the one on `A`: a faithfully flat `A`-algebra `P` with a right `H`-coaction `ρ` (an
`A`-algebra map), `P ⊗_A P ≅ P ⊗ H` by `p ⊗ q ↦ (p ⊗ 1) ρ(q)`, and `Der O` acting on `A` and `P`
by derivations, compatibly with `A → P` and with `ρ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§5.2.15.
Catalogue: rt-con-der-o-action-gr-lifted-l-loc-torsor-f-module-v-la. -/
structure DerOTorsor (k A P H : Type*) [CommRing k] [CommRing A] [Algebra k A] [CommRing P]
    [Algebra k P] [Algebra A P] [IsScalarTower k A P] [CommRing H] [HopfAlgebra k H] where
  /-- The coaction `ρ : P → P ⊗ H`. -/
  coaction : P →ₐ[A] P ⊗[k] H
  coaction_counit : (TensorProduct.rid k P).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).lTensor P
    ∘ₗ (coaction.restrictScalars k).toLinearMap = LinearMap.id
  coaction_coassoc : (TensorProduct.assoc k P H H).toLinearMap ∘ₗ
    (coaction.restrictScalars k).toLinearMap.rTensor H ∘ₗ (coaction.restrictScalars k).toLinearMap
    = (Coalgebra.comul (R := k)).lTensor P ∘ₗ (coaction.restrictScalars k).toLinearMap
  bijective : Function.Bijective
    (Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft coaction fun _ _ ↦
      Commute.all _ _ : P ⊗[A] P →ₐ[A] P ⊗[k] H)
  faithfullyFlat : Module.FaithfullyFlat A P
  /-- `Der O → Der(A)`. -/
  derA : Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Derivation k A A
  /-- `Der O → Der(P)`. -/
  derP : Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Derivation k P P
  derP_algebraMap (ξ : Derivation k k⟦X⟧ k⟦X⟧) (a : A) :
    derP ξ (algebraMap A P a) = algebraMap A P (derA ξ a)
  coaction_derP (ξ : Derivation k k⟦X⟧ k⟦X⟧) (p : P) :
    coaction (derP ξ p) = (derP ξ : P →ₗ[k] P).rTensor H (coaction p)

variable {k A P H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing P] [Algebra k P]
  [Algebra A P] [IsScalarTower k A P] [CommRing H] [HopfAlgebra k H]

/-- `V^χ_{LA}`: the `A`-module attached to the torsor `F_A` and a left `H`-comodule `V`
(`δ : V → H ⊗ V`), namely the cotensor product
`P □_H V = {x ∈ P ⊗ V | (ρ ⊗ 1) x = (1 ⊗ δ) x}`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§5.2.15.
Catalogue: rt-con-der-o-action-gr-lifted-l-loc-torsor-f-module-v-la. -/
def DerOTorsor.twist (F : DerOTorsor k A P H) {V : Type*} [AddCommGroup V] [Module k V]
    (δ : V →ₗ[k] H ⊗[k] V) : Submodule A (P ⊗[k] V) :=
  LinearMap.eqLocus (AlgebraTensorModule.rTensor k V F.coaction.toLinearMap)
    ((AlgebraTensorModule.assoc k k A P H V).symm.toLinearMap ∘ₗ
      AlgebraTensorModule.lTensor A P δ)

/-- The action of `ξ ∈ Der O` on `V^χ_{LA}`: `ξ ⊗ 1` on `P ⊗ V`, restricted.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§5.2.15.
Catalogue: rt-con-der-o-action-gr-lifted-l-loc-torsor-f-module-v-la. -/
def DerOTorsor.twistAction (F : DerOTorsor k A P H) {V : Type*} [AddCommGroup V] [Module k V]
    (δ : V →ₗ[k] H ⊗[k] V) (ξ : Derivation k k⟦X⟧ k⟦X⟧) :
    Module.End k ((F.twist δ).restrictScalars k) :=
  ((F.derP ξ : P →ₗ[k] P).rTensor V).restrict fun x hx ↦ by
    let E := ((F.derP ξ : P →ₗ[k] P).rTensor H).rTensor V
    have h₁ (y : P ⊗[k] V) : AlgebraTensorModule.rTensor k V F.coaction.toLinearMap
        ((F.derP ξ : P →ₗ[k] P).rTensor V y) =
          E (AlgebraTensorModule.rTensor k V F.coaction.toLinearMap y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul p v =>
        simp only [E, LinearMap.rTensor_tmul, AlgebraTensorModule.rTensor_tmul,
          AlgHom.toLinearMap_apply]
        exact congrArg (· ⊗ₜ[k] v) (F.coaction_derP ξ p)
      | add y z hy hz => simp only [map_add, hy, hz]
    have h₂ (y : P ⊗[k] V) : (AlgebraTensorModule.assoc k k A P H V).symm
        (AlgebraTensorModule.lTensor A P δ ((F.derP ξ : P →ₗ[k] P).rTensor V y)) =
          E ((AlgebraTensorModule.assoc k k A P H V).symm
            (AlgebraTensorModule.lTensor A P δ y)) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul p v =>
        simp only [LinearMap.rTensor_tmul, AlgebraTensorModule.lTensor_tmul]
        induction δ v using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | tmul h v' => simp only [E, AlgebraTensorModule.assoc_symm_tmul,
            LinearMap.rTensor_tmul]
        | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
      | add y z hy hz => simp only [map_add, hy, hz]
    simp only [DerOTorsor.twist, Submodule.restrictScalars_mem, LinearMap.mem_eqLocus,
      LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hx ⊢
    rw [h₁, hx, ← h₂]

end AlgebraicGeometry
