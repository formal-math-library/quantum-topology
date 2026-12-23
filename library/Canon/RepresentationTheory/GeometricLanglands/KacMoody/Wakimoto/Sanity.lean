import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Wakimoto
import Mathlib.Algebra.Lie.Classical

open scoped TensorProduct DirectSum
open MvPolynomial CategoryTheory CategoryTheory.Limits

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.KacMoodyWakimotoSanity

section Modified

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A] {g : Type*} [LieRing g]
  [LieAlgebra k g] (τ : g →ₗ⁅k⁆ Derivation k A A)

/-- Characterisation: the modified operator `ξ_a + ψ_a` sends the function `1` to `ψ_a`. Fails
for the unmodified lifting, for `ξ_a - ψ_a`, and for an action forgetting the function part.
Catalogue: rt-con-modified-liftings-g-d-1-via-one-cocycles. -/
theorem toEnd_modifiedLifting_one (ω : oneCocycles τ) (x : g) :
    FirstOrderDiffOp.toEnd k A (modifiedLifting τ ω x) 1 = (ω : g →ₗ[k] A) x := by
  change (ω : g →ₗ[k] A) x * 1 + τ x 1 = _
  rw [mul_one, Derivation.map_one_eq_zero, add_zero]

/-- Agreement: `D_{≤1}(A)` acts faithfully on `A` (it is a space of operators). Fails for an action
forgetting the function part.
Catalogue: rt-con-modified-liftings-g-d-1-via-one-cocycles. -/
theorem toEnd_injective : Function.Injective (FirstOrderDiffOp.toEnd k A) := by
  intro x y h
  have hl : x.left = y.left := by
    have h1 := LinearMap.congr_fun h 1
    change x.left * 1 + x.right 1 = y.left * 1 + y.right 1 at h1
    simpa only [mul_one, Derivation.map_one_eq_zero, add_zero] using h1
  refine SemiDirectSum.ext hl (Derivation.ext fun a => ?_)
  have ha := LinearMap.congr_fun h a
  change x.left * a + x.right a = y.left * a + y.right a at ha
  rwa [hl, add_right_inj] at ha

/-- Degenerate (`A = k`, where `Der_k(k) = 0`): the modified operator `ξ_a + ψ_a` acts on `k` by
the scalar `ψ_a`. Fails for the unmodified lifting, for `ξ_a - ψ_a`, and for an action forgetting
the function part.
Catalogue: rt-con-modified-liftings-g-d-1-via-one-cocycles. -/
theorem toEnd_modifiedLifting_self (τ₀ : g →ₗ⁅k⁆ Derivation k k k) (ω : oneCocycles τ₀) (x : g)
    (a : k) : FirstOrderDiffOp.toEnd k k (modifiedLifting τ₀ ω x) a = (ω : g →ₗ[k] k) x * a := by
  change (ω : g →ₗ[k] k) x * a + τ₀ x a = _
  have h := (τ₀ x).map_algebraMap a
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [h, add_zero]

/-- Characterisation (only if, §5.2.4): if `a ↦ ψ_a + ξ_a` is a Lie map `𝔤 → D_{≤1}(A)`, then
`ψ` is a one-cocycle. Fails for a bracket on `D_{≤1}(A)` without the cross terms `ξ g - η f`.
Catalogue: rt-con-modified-liftings-g-d-1-via-one-cocycles. -/
theorem mem_oneCocycles_of_lieHom (f : g →ₗ⁅k⁆ FirstOrderDiffOp k A) (ψ : g →ₗ[k] A)
    (hl : ∀ x, (f x).left = ψ x) (hr : ∀ x, (f x).right = τ x) : ψ ∈ oneCocycles τ := by
  intro x y
  have h := congrArg SemiDirectSum.left (f.map_lie x y)
  change (f ⁅x, y⁆).left = (f x).left * (f y).left - (f y).left * (f x).left +
    (f x).right (f y).left - (f y).right (f x).left at h
  rw [hl, hl, hl, hr, hr, mul_comm, sub_self, zero_add] at h
  exact h

end Modified

section Family

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [Algebra k A] {g : Type*} [LieRing g]
  [LieAlgebra k g] {τ : g →ₗ⁅k⁆ Derivation k A A} {H : LieSubalgebra k g}

/-- Test (§5.2.4): under `ψ_λ` the vector `1 ∈ Fun N₊` has weight `λ`. Fails for `-λ`, for an
unmodified lifting, and for a family without the condition on `𝔥`.
Catalogue: rt-con-family-liftings-g-d-1-h. -/
theorem lifting_apply_one (F : LiftingFamily τ H) (lam : Module.Dual k H) (h : H) :
    FirstOrderDiffOp.toEnd k A (F.lifting lam h) 1 = algebraMap k A (lam h) := by
  change (F.cocycle lam : g →ₗ[k] A) h * 1 + τ h 1 = _
  rw [F.cocycle_apply_cartan, mul_one, Derivation.map_one_eq_zero, add_zero]

/-- Characterisation (§5.2.4): the cocycles of a family are `𝔥`-invariant,
`h · ψ_a = ψ_{[h,a]}`. Fails for a family without the condition on `𝔥`.
Catalogue: rt-con-family-liftings-g-d-1-h. -/
theorem cocycle_invariant (F : LiftingFamily τ H) (lam : Module.Dual k H) (h : H) (a : g) :
    τ h ((F.cocycle lam : g →ₗ[k] A) a) = (F.cocycle lam : g →ₗ[k] A) ⁅(h : g), a⁆ := by
  rw [(F.cocycle lam).2 (h : g) a, F.cocycle_apply_cartan, Derivation.map_algebraMap, sub_zero]

/-- For `𝔤 = 𝔥 = ℚ` acting trivially on `ℚ[y]`, the cocycles `a ↦ λ(a)` form a family.
Fails for laws no family can meet.
Catalogue: rt-con-family-liftings-g-d-1-h. -/
theorem liftingFamily_nonempty :
    Nonempty (LiftingFamily (0 : ℚ →ₗ⁅ℚ⁆ Derivation ℚ (MvPolynomial (Fin 1) ℚ)
      (MvPolynomial (Fin 1) ℚ)) ⊤) :=
  ⟨{ cocycle := fun lam => ⟨(Algebra.linearMap ℚ _) ∘ₗ lam ∘ₗ
        (LieSubalgebra.topEquiv (R := ℚ) (L := ℚ)).symm.toLinearEquiv.toLinearMap, fun x y => by
          simp [Ring.lie_def, mul_comm]⟩
     cocycle_apply_cartan := fun lam h => by
       simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply]
       rfl }⟩

end Family

section SlTwo

/-- `𝔤 = 𝔰𝔩₂(ℚ)`. -/
abbrev SlTwo : Type := SpecialLinear.sl (Fin 2) ℚ

/-- `Fun N₊ = ℚ[y]`, `N₊ = {(1 y; 0 1)}` the big cell of `SL₂`. -/
abbrev FunNPlus : Type := MvPolynomial (Fin 1) ℚ

/-- The matrix entry `(i, j)` of an element of `𝔰𝔩₂`, a linear form. -/
noncomputable def slEntry (i j : Fin 2) : SlTwo →ₗ[ℚ] ℚ :=
  Matrix.entryLinearMap ℚ ℚ i j ∘ₗ (SpecialLinear.sl (Fin 2) ℚ).toSubmodule.subtype

/-- `slEntry` is the matrix entry. -/
theorem slEntry_apply (i j : Fin 2) (M : SlTwo) :
    slEntry i j M = (M : Matrix (Fin 2) (Fin 2) ℚ) i j := rfl

/-- Elements of `𝔰𝔩₂` have trace zero. -/
theorem slEntry_one_one (M : SlTwo) : slEntry 1 1 M = -slEntry 0 0 M := by
  have h : Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℚ) = 0 := M.2
  rw [Matrix.trace_fin_two] at h
  rw [slEntry_apply, slEntry_apply]
  linear_combination h

/-- The entries of a commutator in `𝔰𝔩₂`. -/
theorem slEntry_lie (i j : Fin 2) (M N : SlTwo) : slEntry i j ⁅M, N⁆ =
    ∑ l, (slEntry i l M * slEntry l j N - slEntry i l N * slEntry l j M) := by
  simp only [slEntry_apply, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply,
    Matrix.mul_apply, Finset.sum_sub_distrib]

/-- The coefficient `b - 2ay - cy²` of `∂_y` in the vector field of
`M = a h + b e + c f`. -/
noncomputable def slTwoCoeff : SlTwo →ₗ[ℚ] FunNPlus :=
  (Algebra.linearMap ℚ FunNPlus ∘ₗ slEntry 0 1) -
    LinearMap.smulRight (slEntry 0 0) (C 2 * X 0) - LinearMap.smulRight (slEntry 1 0) (X 0 ^ 2)

/-- `slTwoCoeff` in coordinates. -/
theorem slTwoCoeff_apply (M : SlTwo) : slTwoCoeff M =
    C (slEntry 0 1 M) - C (slEntry 0 0 M) * (C 2 * X 0) - C (slEntry 1 0 M) * X 0 ^ 2 := by
  simp [slTwoCoeff, smul_eq_C_mul]

/-- `∂_y 2 = 0`. -/
theorem pderiv_two : pderiv (0 : Fin 1) (2 : FunNPlus) = 0 := by
  rw [← map_ofNat C 2, pderiv_C]

/-- The canonical lifting `𝔰𝔩₂ → Vect(N₊)` of the left action on the big cell,
`e ↦ ∂_y`, `h ↦ -2y ∂_y`, `f ↦ -y² ∂_y`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.2.4–§5.2.5. -/
noncomputable def slTwoLifting : SlTwo →ₗ⁅ℚ⁆ Derivation ℚ FunNPlus FunNPlus where
  toFun M := slTwoCoeff M • pderiv 0
  map_add' M N := by rw [map_add, add_smul]
  map_smul' c M := by rw [map_smul, smul_assoc]; rfl
  map_lie' {M N} := by
    refine derivation_ext fun i => ?_
    rw [Derivation.commutator_apply]
    simp only [Derivation.smul_apply, smul_eq_mul, Subsingleton.elim i 0, pderiv_X_self, mul_one,
      slTwoCoeff_apply, slEntry_lie, Fin.sum_univ_two, slEntry_one_one]
    simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, pderiv_X_self,
      smul_eq_mul, map_ofNat C 2, pderiv_two, map_add, map_neg, map_mul]
    ring

/-- The Cartan subalgebra `𝔥 ⊂ 𝔰𝔩₂` of diagonal matrices. -/
noncomputable def slTwoCartan : LieSubalgebra ℚ SlTwo where
  carrier := {M | slEntry 0 1 M = 0 ∧ slEntry 1 0 M = 0}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  add_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, map_add, hM.1, hM.2, hN.1, hN.2, add_zero, and_self]
  smul_mem' c M hM := by
    simp only [Set.mem_ofPred_eq, map_smul, hM.1, hM.2, smul_zero, and_self]
  lie_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, slEntry_lie, Fin.sum_univ_two, hM.1, hM.2, hN.1, hN.2]
    constructor <;> ring

/-- `h = diag(1, -1) ∈ 𝔰𝔩₂`. -/
def slTwoH : SlTwo := ⟨!![1, 0; 0, -1], by
  simp [SpecialLinear.sl, LinearMap.mem_ker, Matrix.trace_fin_two]⟩

/-- `h` as an element of the Cartan subalgebra. -/
def slTwoCartanH : slTwoCartan := ⟨slTwoH, by simp [slTwoCartan, slEntry_apply, slTwoH]⟩

/-- `𝔥 = ℚ h`, an element of `𝔥` being `a h` for its entry `a`. -/
theorem slTwoCartan_eq (h : slTwoCartan) : h = slEntry 0 0 (h : SlTwo) • slTwoCartanH := by
  obtain ⟨⟨M, hM⟩, h01, h10⟩ := h
  have h11 := slEntry_one_one ⟨M, hM⟩
  simp only [slEntry_apply] at h01 h10 h11
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
  fin_cases i <;> fin_cases j <;> simp [slTwoCartanH, slTwoH, slEntry_apply, h01, h10, h11]

/-- The cocycle `ω_λ(a h + b e + c f) = λ(h) (a + c y)`, i.e. `ω_λ(e) = 0`,
`ω_λ(h) = λ(h)`, `ω_λ(f) = λ(h) y`. -/
noncomputable def slTwoCocycleMap (lam : Module.Dual ℚ slTwoCartan) : SlTwo →ₗ[ℚ] FunNPlus :=
  lam slTwoCartanH • ((Algebra.linearMap ℚ FunNPlus ∘ₗ slEntry 0 0) +
    LinearMap.smulRight (slEntry 1 0) (X 0))

/-- `slTwoCocycleMap` in coordinates. -/
theorem slTwoCocycleMap_apply (lam : Module.Dual ℚ slTwoCartan) (M : SlTwo) :
    slTwoCocycleMap lam M =
      C (lam slTwoCartanH) * (C (slEntry 0 0 M) + C (slEntry 1 0 M) * X 0) := by
  simp [slTwoCocycleMap, smul_eq_C_mul]
  ring

/-- `ω_λ` is a one-cocycle for the canonical lifting. -/
noncomputable def slTwoCocycle (lam : Module.Dual ℚ slTwoCartan) : oneCocycles slTwoLifting :=
  ⟨slTwoCocycleMap lam, fun M N => by
    change _ = slTwoCoeff M * pderiv 0 _ - slTwoCoeff N * pderiv 0 _
    simp only [slTwoCocycleMap_apply, slTwoCoeff_apply, slEntry_lie, Fin.sum_univ_two,
      slEntry_one_one, Derivation.leibniz, pderiv_C, pderiv_X_self, smul_eq_mul, map_add,
      map_sub, map_neg, map_mul, map_ofNat C 2]
    ring⟩

/-- The source's family of liftings for `𝔤 = 𝔰𝔩₂(ℚ)`, `A = Fun N₊ = ℚ[y]` with the canonical
lifting `e ↦ ∂_y`, `h ↦ -2y ∂_y`, `f ↦ -y² ∂_y`, and `𝔥` the diagonal Cartan subalgebra:
`ψ_λ(e) = ∂_y`, `ψ_λ(h) = -2y ∂_y + λ(h)`, `ψ_λ(f) = -y² ∂_y + λ(h) y`, for every `λ ∈ 𝔥*`
(so `Fun N₊` is the contragredient Verma module `M_λ^*`).
See more: Frenkel, *Langlands correspondence for loop groups*, §5.2.4, p. 135 (pdf p. 148), prose.
Catalogue: rt-con-family-liftings-g-d-1-h. -/
noncomputable def slTwoLiftingFamily : LiftingFamily slTwoLifting slTwoCartan where
  cocycle := slTwoCocycle
  cocycle_apply_cartan lam h := by
    change slTwoCocycleMap lam h = _
    rw [slTwoCocycleMap_apply, h.2.2, map_zero, zero_mul, add_zero, ← map_mul,
      Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one]
    conv_rhs => rw [slTwoCartan_eq h, map_smul, smul_eq_mul, mul_comm]

/-- Test (§5.2.5, `𝔰𝔩₂`): `ψ_λ(f)` sends `1` to `λ(h) y`, the lowest-weight vector of
`M_λ^*` being `1`. Fails for the unmodified lifting and for `ω_λ(f) = 0`.
Catalogue: rt-con-family-liftings-g-d-1-h. -/
theorem slTwoLiftingFamily_f_one (lam : Module.Dual ℚ slTwoCartan) :
    FirstOrderDiffOp.toEnd ℚ FunNPlus (slTwoLiftingFamily.lifting lam
      ⟨!![0, 0; 1, 0], by simp [SpecialLinear.sl, LinearMap.mem_ker, Matrix.trace_fin_two]⟩) 1 =
      C (lam slTwoCartanH) * X 0 := by
  refine (toEnd_modifiedLifting_one slTwoLifting (slTwoCocycle lam) _).trans ?_
  change slTwoCocycleMap lam _ = _
  simp [slTwoCocycleMap_apply, slEntry_apply]

end SlTwo

section Explicit

variable {k : Type*} [CommRing k] {σ : Type*} {H : Type*} [AddCommGroup H] [Module k H]
  (wt : σ → Module.Dual k H) (lam : Module.Dual k H)

/-- Test (§5.2.4, (5.2-13)): `y_β` has weight `λ - β` (monomials have weight `λ` plus negative
roots). Fails for the sign `+Σ β(h) y_β ∂_β` and without `λ(h)`.
Catalogue: rt-con-explicit-formulas-basis-chevalley-generators. -/
theorem toEnd_cartanLifting_X (h : H) (β : σ) :
    FirstOrderDiffOp.toEnd k _ (cartanLifting wt lam h) (X β) = (lam h - wt β h) • X β := by
  change C (lam h) * X β + mkDerivation k (fun β => -(wt β h) • X β) (X β) = _
  rw [mkDerivation_X]
  simp only [sub_smul, neg_smul, smul_eq_C_mul]
  ring

/-- Characterisation (5.2-12), (5.2-13): `[ψ_λ(h), ∂/∂y_α] = α(h) ∂/∂y_α`, so the leading term of
`ψ_λ(e_i)` has weight `α_i`. Fails for the sign `+Σ β(h) y_β ∂_β`.
Catalogue: rt-con-explicit-formulas-basis-chevalley-generators. -/
theorem lie_cartanLifting_pderiv [DecidableEq σ] (h : H) (α : σ) :
    ⁅cartanLifting wt lam h, (⟨0, pderiv α⟩ : FirstOrderDiffOp k (MvPolynomial σ k))⁆ =
      wt α h • (⟨0, pderiv α⟩ : FirstOrderDiffOp k (MvPolynomial σ k)) := by
  refine SemiDirectSum.ext ?_ (derivation_ext fun β => ?_)
  · change C (lam h) * (0 : MvPolynomial σ k) - 0 * C (lam h) +
      mkDerivation k (fun β => -(wt β h) • X β) 0 - pderiv α (C (lam h)) =
      wt α h • (0 : MvPolynomial σ k)
    simp
  · change mkDerivation k (fun β => -(wt β h) • X β) (pderiv α (X β : MvPolynomial σ k)) -
      pderiv α (mkDerivation k (fun β => -(wt β h) • X β) (X β : MvPolynomial σ k)) =
      wt α h • pderiv α (X β : MvPolynomial σ k)
    rw [mkDerivation_X, pderiv_X, Derivation.map_smul, pderiv_X]
    by_cases hαβ : α = β
    · subst hαβ
      simp
    · rw [Pi.single_eq_of_ne' hαβ]
      simp

/-- Degenerate (no positive roots, `σ = ∅`, e.g. `𝔤 = 𝔥`): `ψ_λ(h)` is the constant `λ(h)` with
zero vector field. Fails for a lifting without `λ(h)` and for `λ(h)` placed in the vector field.
Catalogue: rt-con-explicit-formulas-basis-chevalley-generators. -/
theorem cartanLifting_of_isEmpty (wt₀ : Empty → Module.Dual k H) (h : H) :
    cartanLifting wt₀ lam h = ⟨C (lam h), 0⟩ :=
  SemiDirectSum.ext rfl (derivation_ext fun β => β.elim)

end Explicit

section Chevalley

variable {k : Type*} [CommRing k] {g : Type*} [AddCommGroup g] [Module k g]

/-- `1 ⊗ ψ*_n` (with `ψ*_n = φ` in slot `n`) evaluates on `tⁿ ⊗ x` to `φ(x)`. Fails for a
pairing with `t^{n+1}` or with the constant term.
Catalogue: rt-con-identification-chevalley-complex-l-g-m-g-c-g-c. -/
theorem chevalleyCochainMap_single (n : ℕ) (φ : Module.Dual k g) (x : g) :
    chevalleyCochainMap k g k 1 (1 ⊗ₜ exteriorPower.ιMulti k 1 fun _ => Finsupp.single n φ)
      (fun _ => PowerSeries.monomial n 1 ⊗ₜ x) = φ x := by
  simp [chevalleyCochainMap, jetDualPairing, exteriorPower.alternatingMapLinearEquiv_symm_apply]

/-- `1 ⊗ ψ*_n` vanishes on `t^{n+1} ⊗ x`. Fails for a pairing summing all coefficients.
Catalogue: rt-con-identification-chevalley-complex-l-g-m-g-c-g-c. -/
theorem chevalleyCochainMap_single_succ (n : ℕ) (φ : Module.Dual k g) (x : g) :
    chevalleyCochainMap k g k 1 (1 ⊗ₜ exteriorPower.ιMulti k 1 fun _ => Finsupp.single n φ)
      (fun _ => PowerSeries.monomial (n + 1) 1 ⊗ₜ x) = 0 := by
  simp [chevalleyCochainMap, jetDualPairing, exteriorPower.alternatingMapLinearEquiv_symm_apply,
    PowerSeries.coeff_monomial]

/-- Degenerate: in degree `0`, `m ⊗ 1` is the constant cochain `m`. Fails for a normalisation
scaling `m`.
Catalogue: rt-con-identification-chevalley-complex-l-g-m-g-c-g-c. -/
theorem chevalleyCochainMap_zero {M : Type*} [AddCommGroup M] [Module k M] (m : M) :
    chevalleyCochainMap k g M 0 (m ⊗ₜ exteriorPower.ιMulti k 0 Fin.elim0) Fin.elim0 = m := by
  simp [chevalleyCochainMap, exteriorPower.alternatingMapLinearEquiv_symm_apply]

end Chevalley

section Double

variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] {ι : Type*}
  {c : ComplexShape ι} {U K U' : HomologicalComplex V c} (i : U ⟶ K) (T : K ⟶ K) (p : K ⟶ U')
  (hi : i ≫ T = 0) (hp : T ≫ p = 0)

/-- Characterisation: the horizontal differential between the two middle columns is `T`. Fails
for `-T` or `0`.
Catalogue: rt-con-double-complex-computing-cohomology-local-chevalley-complex-. -/
theorem translationDoubleComplex_d_one :
    (CochainComplex.translationDoubleComplex i T p hi hp).d 1 2 = T := by
  simp [CochainComplex.translationDoubleComplex, CochainComplex.of.d]

/-- Characterisation: the first horizontal differential is the augmentation `i`. Fails for a
double complex without the column `U`.
Catalogue: rt-con-double-complex-computing-cohomology-local-chevalley-complex-. -/
theorem translationDoubleComplex_d_zero :
    (CochainComplex.translationDoubleComplex i T p hi hp).d 0 1 = i := by
  simp [CochainComplex.translationDoubleComplex, CochainComplex.of.d]

/-- Degenerate: the column `4` is zero (four columns). Fails for a longer row.
Catalogue: rt-con-double-complex-computing-cohomology-local-chevalley-complex-. -/
theorem translationDoubleComplex_X_four :
    IsZero ((CochainComplex.translationDoubleComplex i T p hi hp).X 4) :=
  isZero_zero _

end Double

section Lattice

open Bosonization

variable {k : Type*} [CommRing k] (lam : k) (n : ℤ)

/-- Test (§7.2.3): `[p₁, p₋₁] = 1` on the highest weight vector of `Π_{n+λ,n+λ}`. Fails for
swapped creation and annihilation modes.
Catalogue: rt-con-module-vertex-algebra-structure-0. -/
theorem mode_p_comm :
    LatticeFock.mode lam false 1 (LatticeFock.mode lam false (-1)
        (DirectSum.lof k ℤ (fun _ => PQFock k) n 1)) -
      LatticeFock.mode lam false (-1) (LatticeFock.mode lam false 1
        (DirectSum.lof k ℤ (fun _ => PQFock k) n 1)) =
      DirectSum.lof k ℤ (fun _ => PQFock k) n 1 := by
  simp [LatticeFock.mode, PQFock.mode, DirectSum.toModule_lof]

/-- Test (§7.2.3): `[q₁, q₋₁] = -1` on the highest weight vector. Fails for a `q` with the sign
of `p`.
Catalogue: rt-con-module-vertex-algebra-structure-0. -/
theorem mode_q_comm :
    LatticeFock.mode lam true 1 (LatticeFock.mode lam true (-1)
        (DirectSum.lof k ℤ (fun _ => PQFock k) n 1)) -
      LatticeFock.mode lam true (-1) (LatticeFock.mode lam true 1
        (DirectSum.lof k ℤ (fun _ => PQFock k) n 1)) =
      -DirectSum.lof k ℤ (fun _ => PQFock k) n 1 := by
  simp [LatticeFock.mode, PQFock.mode, DirectSum.toModule_lof]

/-- Test (§7.2.3): `p₀ = q₀ = n + λ` on the summand `Π_{n+λ,n+λ}` of `Π^λ`. Fails for `n - λ`
and for `Π_{n,n}`.
Catalogue: rt-con-module-vertex-algebra-structure-0. -/
theorem mode_zero (b : Bool) (v : PQFock k) :
    LatticeFock.mode lam b 0 (DirectSum.lof k ℤ (fun _ => PQFock k) n v) =
      ((n : k) + lam) • DirectSum.lof k ℤ (fun _ => PQFock k) n v := by
  cases b <;> simp [LatticeFock.mode, PQFock.mode, DirectSum.toModule_lof]

/-- Test (§7.2.3): `p_m |μ,ν⟩ = q_m |μ,ν⟩ = 0` for `m > 0`, here on `|0,0⟩ ∈ Π^0`. Fails for
multiplication by positive modes.
Catalogue: rt-con-module-vertex-algebra-structure-0. -/
theorem mode_pos_vacuum (b : Bool) (m : ℤ) (hm : 0 < m) :
    LatticeFock.mode (0 : k) b m (LatticeFock.vacuum k) = 0 := by
  cases b <;> simp [LatticeFock.mode, LatticeFock.vacuum, PQFock.mode, DirectSum.toModule_lof,
    not_lt.mpr hm.le, hm.ne']

end Lattice

end LieAlgebra.KacMoodyWakimotoSanity
