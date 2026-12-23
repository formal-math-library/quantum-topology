import Canon.Lemmas.QuantumAffine.GrothendieckGroup
import Canon.Lemmas.QuantumAffine.HighestPolynomialsUnique
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.BipartitionUnique
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.ClassGroupNonMember
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.ClassGroupSimple
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorRealSimple
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSignSquare
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSignTensorFlag
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.Lemmas.QuantumGroup.QuantumAffine.VectorSlThreeExample
import Canon.QuantumGroup.HernandezLeclerc.Category
import Canon.QuantumGroup.QuantumAffineRepGroup.Sanity
import Mathlib.Tactic

/-!
# Tests of the categories `C_ℓ` and of real and prime simple modules

The trivial module, the sign modules, and the evaluation modules of quantum affine `sl(2)`, whose
highest monomial is `Y_{a q⁻¹}`.  A product of two evaluation modules at `q = i` is outside `C_0`
by a composition factor that is neither a submodule nor a quotient.  The vector module of quantum
affine `sl(3)` shows that the roots allowed at a node depend on that node.  Real and prime modules
are tested on products of evaluation modules at `q = 2`, which is not a root of unity.
-/

namespace QuantumGroup

namespace HernandezLeclercCategorySanity

open QuantumGroup.QuantumAffine QuantumAffineExampleModules TensorProduct Polynomial
open QuantumAffineRepGroupSanity (exists_rank isHighestRootPath_A1 isHighestRootPath_A2)

/-- Values of `ξ`. -/
theorem bipartiteHeight_values :
    bipartiteHeight ({0, 2} : Finset (Fin 3)) 0 = 0 ∧
      bipartiteHeight ({0, 2} : Finset (Fin 3)) 1 = 1 ∧
      bipartiteHeight ({0, 2} : Finset (Fin 3)) 2 = 0 := by
  decide

/-- In type `A₃` the parts `{1, 3}` and `{2}` are a bipartition: the two heights along an edge
add up to `1`. -/
theorem bipartiteHeight_A_three (i j : Fin 3) (h : CartanMatrix.A 3 i j < 0) :
    bipartiteHeight ({0, 2} : Finset (Fin 3)) i + bipartiteHeight ({0, 2} : Finset (Fin 3)) j
      = 1 := by
  fin_cases i <;> fin_cases j <;> simp [bipartiteHeight, CartanMatrix.A] at h ⊢

/-- On a connected diagram there are exactly two such functions, `ξ` and `1 - ξ`. -/
theorem bipartiteHeight_unique {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hind : C.IsIndecomposable) {I₀ J₀ : Finset I}
    (hI : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hJ : ∀ i j, C.cartan i j < 0 → (i ∈ J₀ ↔ j ∉ J₀)) :
    (∀ i j, C.cartan i j < 0 → bipartiteHeight I₀ i + bipartiteHeight I₀ j = 1) ∧
      (bipartiteHeight J₀ = bipartiteHeight I₀ ∨
        bipartiteHeight J₀ = fun i => 1 - bipartiteHeight I₀ i) ∧
      bipartiteHeight I₀ᶜ = fun i => 1 - bipartiteHeight I₀ i := by
  refine ⟨fun i j h => ?_, bipartiteHeight_eq_or_eq_one_sub hind hI hJ, funext fun i => ?_⟩
  · have := hI i j h
    simp only [bipartiteHeight]
    split_ifs <;> tauto
  · by_cases hi : i ∈ I₀ <;> simp [bipartiteHeight, hi]

section General

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- A simple module is in `C_ℓ` exactly when the roots of its own polynomials are as asked. -/
theorem isInCategoryC_iff_of_simple (ξ : I → ℤ) (ℓ : ℕ) (V : TypeOneModule C q)
    [IsSimpleModule (QuantumAffine C q) V] :
    IsInCategoryC C q ξ ℓ V ↔ ∃ (π : I → ℂ[X]) (v : V), IsHighestLWeightVector C q V π v ∧
      ∀ i z, (π i).IsRoot z → ∃ k ≤ ℓ, z = ((q ^ (-(2 * (k : ℤ) + ξ i)) : ℂˣ) : ℂ) := by
  let N : Submodule (QuantumAffine C q) V := ⊥
  let e : (⊤ : Submodule (QuantumAffine C q) (V ⧸ N)) ≃ₗ[QuantumAffine C q] V :=
    Submodule.topEquiv.trans (Submodule.quotEquivOfEqBot N rfl)
  constructor
  · intro h
    obtain ⟨π, v, hv, hπ⟩ := h N ⊤ (IsSimpleModule.congr e)
    exact ⟨π, e v, isHighestLWeightVector_map e hv, hπ⟩
  · rintro ⟨π, v, hv, hπ⟩ M S hS
    have : Nontrivial S := IsSimpleModule.nontrivial (QuantumAffine C q) S
    rcases eq_bot_or_eq_top M with rfl | rfl
    · have : IsSimpleModule (QuantumAffine C q)
          (V ⧸ (⊥ : Submodule (QuantumAffine C q) V)) :=
        IsSimpleModule.congr (Submodule.quotEquivOfEqBot _ rfl)
      rcases eq_bot_or_eq_top S with rfl | rfl
      · exact absurd this (not_nontrivial_iff_subsingleton.2 inferInstance)
      · exact ⟨π, _, isHighestLWeightVector_map e.symm hv, hπ⟩
    · have : Subsingleton (V ⧸ (⊤ : Submodule (QuantumAffine C q) V)) :=
        Submodule.Quotient.subsingleton_iff.2 rfl
      exact absurd ‹Nontrivial S› (not_nontrivial_iff_subsingleton.2
        (Function.Injective.subsingleton (f := S.subtype) S.subtype_injective))

/-- A module in `C_ℓ` is in `C_m` for `ℓ ≤ m`. -/
theorem isInCategoryC_mono (ξ : I → ℤ) {ℓ m : ℕ} (hlm : ℓ ≤ m) (V : TypeOneModule C q)
    (h : IsInCategoryC C q ξ ℓ V) : IsInCategoryC C q ξ m V := by
  intro N S hS
  obtain ⟨π, v, hv, hπ⟩ := h N S hS
  refine ⟨π, v, hv, fun i z hz => ?_⟩
  obtain ⟨k, hk, hzk⟩ := hπ i z hz
  exact ⟨k, hk.trans hlm, hzk⟩

/-- A quotient of a module in `C_ℓ` is in `C_ℓ`. -/
theorem isInCategoryC_of_surjective (ξ : I → ℤ) (ℓ : ℕ) {V W : TypeOneModule C q}
    (g : V →ₗ[QuantumAffine C q] W) (hg : Function.Surjective g)
    (h : IsInCategoryC C q ξ ℓ V) : IsInCategoryC C q ξ ℓ W := by
  intro N S hS
  let f : V →ₗ[QuantumAffine C q] W ⧸ N := N.mkQ.comp g
  let e : (V ⧸ LinearMap.ker f) ≃ₗ[QuantumAffine C q] W ⧸ N :=
    f.quotKerEquivOfSurjective (N.mkQ_surjective.comp hg)
  let e' : S ≃ₗ[QuantumAffine C q] S.map e.symm.toLinearMap :=
    e.symm.submoduleMap S
  obtain ⟨π, v, hv, hπ⟩ := h (LinearMap.ker f) (S.map e.symm.toLinearMap)
    (IsSimpleModule.congr e'.symm)
  exact ⟨π, e'.symm v, isHighestLWeightVector_map e'.symm hv, hπ⟩

/-- A submodule of a module in `C_ℓ` is in `C_ℓ`. -/
theorem isInCategoryC_of_injective (ξ : I → ℤ) (ℓ : ℕ) {V W : TypeOneModule C q}
    (f : W →ₗ[QuantumAffine C q] V) (hf : Function.Injective f)
    (h : IsInCategoryC C q ξ ℓ V) : IsInCategoryC C q ξ ℓ W := by
  intro N S hS
  let g : (W ⧸ N) →ₗ[QuantumAffine C q] V ⧸ N.map f :=
    N.mapQ (N.map f) f (Submodule.le_comap_map f N)
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    exact hf hxy ▸ hy
  let e : S ≃ₗ[QuantumAffine C q] S.map g := Submodule.equivMapOfInjective g hg S
  obtain ⟨π, v, hv, hπ⟩ := h (N.map f) (S.map g) (IsSimpleModule.congr e.symm)
  exact ⟨π, e.symm v, isHighestLWeightVector_map e.symm hv, hπ⟩

/-- An extension of two modules in `C_ℓ` is in `C_ℓ`. -/
theorem isInCategoryC_of_extension (ξ : I → ℤ) (ℓ : ℕ) {V W U : TypeOneModule C q}
    (f : W →ₗ[QuantumAffine C q] V) (g : V →ₗ[QuantumAffine C q] U)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (hW : IsInCategoryC C q ξ ℓ W) (hU : IsInCategoryC C q ξ ℓ U) :
    IsInCategoryC C q ξ ℓ V := by
  intro N S hS
  let h₁ : W →ₗ[QuantumAffine C q] V ⧸ N := N.mkQ.comp f
  rcases (isSimpleModule_iff_isAtom.1 hS).le_iff.1
    (inf_le_left : S ⊓ LinearMap.range h₁ ≤ S) with h | h
  · -- the factor meets the image of `W` in zero: it is a factor of `U`
    let g₁ : (V ⧸ N) →ₗ[QuantumAffine C q] U ⧸ N.map g :=
      N.mapQ (N.map g) g (Submodule.le_comap_map g N)
    have hk : LinearMap.ker g₁ ≤ LinearMap.range h₁ := fun y hy => by
      obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      obtain ⟨n, hn, hnx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
      obtain ⟨w, hw⟩ : x - n ∈ LinearMap.range f := by
        rw [hfg, LinearMap.mem_ker, map_sub, hnx, sub_self]
      refine ⟨w, ?_⟩
      change N.mkQ (f w) = N.mkQ x
      rw [hw, map_sub, Submodule.mkQ_apply N n, (Submodule.Quotient.mk_eq_zero N).2 hn, sub_zero]
    let S' : Submodule (QuantumAffine C q) (U ⧸ N.map g) := S.map g₁
    have hinj : Function.Injective (g₁.domRestrict S) := by
      rw [← LinearMap.ker_eq_bot]
      refine eq_bot_iff.2 fun y hy => Subtype.ext ?_
      have hy' : (y : V ⧸ N) ∈ S ⊓ LinearMap.range h₁ := ⟨y.2, hk hy⟩
      rw [h] at hy'
      exact (Submodule.mem_bot _).1 hy'
    let e : S ≃ₗ[QuantumAffine C q] S' := LinearEquiv.ofBijective
      ((g₁.domRestrict S).codRestrict S' fun y => Submodule.mem_map_of_mem y.2)
      ⟨fun y z hyz => hinj (congrArg Subtype.val hyz),
        fun ⟨z, y, hy, hyz⟩ => ⟨⟨y, hy⟩, Subtype.ext hyz⟩⟩
    obtain ⟨π, v, hv, hπ⟩ := hU (N.map g) S' (IsSimpleModule.congr e.symm)
    exact ⟨π, e.symm v, isHighestLWeightVector_map e.symm hv, hπ⟩
  · -- the factor lies in the image of `W`: it is a factor of `W`
    let i : (W ⧸ LinearMap.ker h₁) →ₗ[QuantumAffine C q] V ⧸ N :=
      (LinearMap.ker h₁).liftQ h₁ le_rfl
    have hi : Function.Injective i :=
      LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    have hS' : (S.comap i).map i = S := Submodule.map_comap_eq_self (by
      rw [Submodule.range_liftQ]
      exact h ▸ inf_le_right)
    let e : S.comap i ≃ₗ[QuantumAffine C q] S :=
      (Submodule.equivMapOfInjective i hi _).trans (LinearEquiv.ofEq _ _ hS')
    obtain ⟨π, v, hv, hπ⟩ := hW (LinearMap.ker h₁) (S.comap i) (IsSimpleModule.congr e)
    exact ⟨π, e v, isHighestLWeightVector_map e hv, hπ⟩

end General

/-- Values. For `q` not a root of unity the simple `sl(2)`-module of highest monomial
`Y_1 Y_{q^4}` is in `C_2` for `ξ = 0`, its two roots having different `k`, and is not in `C_1`. -/
theorem isInCategoryC_two_roots (q : ℂˣ) (hq : ¬ IsOfFinOrder q)
    (W : TypeOneModule (CartanDatum.typeA 1) q)
    [IsSimpleModule (QuantumAffine (CartanDatum.typeA 1) q) W] (v : W)
    (hv : IsHighestLWeightVector (CartanDatum.typeA 1) q W
      (fun _ => (1 - X) * (1 - Polynomial.C ((q : ℂ) ^ 4) * X)) v) :
    IsInCategoryC (CartanDatum.typeA 1) q (fun _ => 0) 2 W ∧
      ¬ IsInCategoryC (CartanDatum.typeA 1) q (fun _ => 0) 1 W := by
  have hpow : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn h =>
    hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)
  constructor
  · refine (isInCategoryC_iff_of_simple _ _ _).2 ⟨_, v, hv, fun i z hz => ?_⟩
    simp only [Polynomial.IsRoot, eval_mul, eval_sub, eval_one, eval_X, eval_C, mul_eq_zero,
      sub_eq_zero] at hz
    rcases hz with hz | hz
    · exact ⟨0, Nat.zero_le 2, by simp [← hz]⟩
    · refine ⟨2, le_rfl, ?_⟩
      rw [show (q : ℂ) ^ 4 = ((q ^ 4 : ℂˣ) : ℂ) by simp] at hz
      rw [eq_inv_of_mul_eq_one_right hz.symm, ← Units.val_inv_eq_inv_val, ← zpow_natCast q 4,
        ← zpow_neg]
      norm_num
  · intro h
    obtain ⟨π, w, hw, hroot⟩ := (isInCategoryC_iff_of_simple _ _ _).1 h
    obtain rfl :=
      IsHighestLWeightVector.polynomials_unique (CartanDatum.isFiniteType_typeA 1) hq hw hv
    obtain ⟨k, hk, hz⟩ := hroot 0 ((q ^ (-4 : ℤ) : ℂˣ) : ℂ) (by
      simp [Polynomial.IsRoot, mul_inv_cancel₀, zpow_neg, zpow_ofNat])
    have := QuantumAffineExampleModules.zpow_injective hpow hz
    omega

section Trivial

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The trivial module is in every `C_ℓ`. -/
theorem isInCategoryC_trivial (ξ : I → ℤ) (ℓ : ℕ) :
    IsInCategoryC C q ξ ℓ (unitModule C q) := by
  classical
  have : IsSimpleModule (QuantumAffine C q) (unitModule C q) :=
    isSimpleModule_signModule C q _ _ _
  rw [isInCategoryC_iff_of_simple]
  refine ⟨fun _ => 1, RepModule.of (signEnd C q fun _ => 1) 1,
    ⟨(RepModule.of (signEnd C q fun _ => 1)).map_eq_zero_iff.not.2 one_ne_zero,
      (unitModule C q).typeOne.1 _, fun j r =>
      ((isTrivialModule_unitModule C q).2 _ j).2 1 r,
      fun j => ⟨by simp, fun _ => 1, fun s n => ?_, by simp, by simp⟩⟩,
    fun i z hz => absurd hz (by simp [Polynomial.IsRoot])⟩
  change (show ℂ from signHom C q (fun _ => 1) (phi C q s j _) * (1 : ℂ)) =
    (show ℂ from PowerSeries.coeff n (1 : PowerSeries ℂ) * (1 : ℂ))
  simp [signHom_phi, PowerSeries.coeff_one, s.ne_zero]

end Trivial

section SlTwo

variable (q a : ℂˣ) (hv : (qPow (CartanDatum.typeA 1) q 0 : ℂ) -
  ((qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0)

/-- The evaluation module is simple. -/
theorem isSimpleModule_eval :
    IsSimpleModule (QuantumAffine (CartanDatum.typeA 1) q) (evalTwo q a hv) :=
  (eval_isSimpleModule _ q a hv)

/-- The evaluation module of highest monomial `Y_{q^(ξ + 2k)}` is in `C_ℓ` for `k ≤ ℓ`. -/
theorem isInCategoryC_eval {ℓ k : ℕ} (hk : k ≤ ℓ) (ξ : Fin 1 → ℤ)
    (ha : a * (qPow (CartanDatum.typeA 1) q 0)⁻¹ = q ^ (2 * (k : ℤ) + ξ 0)) :
    IsInCategoryC (CartanDatum.typeA 1) q ξ ℓ (evalTwo q a hv) := by
  classical
  have := isSimpleModule_eval q a hv
  rw [isInCategoryC_iff_of_simple]
  refine ⟨_, _, eval_isHighestLWeightVector _ q a hv 0, fun i z hz => ?_⟩
  rw [Fin.eq_zero i, if_pos rfl, (QuantumAffineModuleSanity.krPolynomial_values _ q 0 _).1, ha,
    Polynomial.IsRoot] at hz
  refine ⟨k, hk, ?_⟩
  rw [Fin.eq_zero i, zpow_neg, Units.val_inv_eq_inv_val]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at hz
  exact eq_inv_of_mul_eq_one_right hz.symm

/-- Values. For `ξ = 0` the monomials `Y_1` and `Y_{q^2}` are in `C_1`; for `ξ = 1` it is `Y_q`
and `Y_{q^3}`. -/
theorem isInCategoryC_one_values :
    IsInCategoryC (CartanDatum.typeA 1) q (fun _ => 0) 1 (evalTwo q q hv) ∧
      IsInCategoryC (CartanDatum.typeA 1) q (fun _ => 0) 1 (evalTwo q (q ^ 3) hv) ∧
      IsInCategoryC (CartanDatum.typeA 1) q (fun _ => 1) 1 (evalTwo q (q ^ 4) hv) := by
  refine ⟨isInCategoryC_eval q q hv (Nat.zero_le 1) _ ?_,
    isInCategoryC_eval q (q ^ 3) hv le_rfl _ ?_, isInCategoryC_eval q (q ^ 4) hv le_rfl _ ?_⟩ <;>
  simp [qPow_A1] <;> group

/-- Non-example: for `q` not a root of unity the module of `Y_{q^4}` is not in `C_1` for `ξ = 0`,
and that of `Y_{q^2}` not in `C_0`. -/
theorem not_isInCategoryC_eval (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ¬ IsInCategoryC (CartanDatum.typeA 1) q (fun _ => 0) 1 (evalTwo q (q ^ 5) hv) ∧
      ¬ IsInCategoryC (CartanDatum.typeA 1) q (fun _ => 0) 0 (evalTwo q (q ^ 3) hv) := by
  have key : ∀ (e ℓ : ℕ), 2 * ℓ + 1 < e →
      ¬ IsInCategoryC (CartanDatum.typeA 1) q (fun _ => 0) ℓ (evalTwo q (q ^ e) hv) := by
    intro e ℓ he h
    have := isSimpleModule_eval q (q ^ e) hv
    obtain ⟨π, v, hπ, hroot⟩ := (isInCategoryC_iff_of_simple _ _ _).1 h
    obtain ⟨k, hk, hz⟩ := hroot 0 _ (isRoot_of_isHighestLWeightVector_eval q _ hv hq hπ)
    have h1 : ((q ^ (1 - (e : ℤ)) : ℂˣ) : ℂ) =
        ((q ^ (-(2 * (k : ℤ) + 0)) : ℂˣ) : ℂ) := by
      rw [← hz, zpow_sub, zpow_one, zpow_natCast]
      simp
    have := QuantumAffineExampleModules.zpow_injective hq h1
    omega
  exact ⟨key 5 1 (by norm_num), key 3 0 (by norm_num)⟩

end SlTwo

section SlThree

variable (q : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)

/-- The vector module is simple. -/
theorem isSimpleModule_vectorThree (a : ℂˣ) :
    IsSimpleModule (QuantumAffine (CartanDatum.typeA 2) q) (vectorThree a hv) :=
  slThree_isSimpleModule a hv

/-- Value. The vector module of highest monomial `Y_{1,1}` is in `C_0` for `ξ = (0, 1)`. -/
theorem isInCategoryC_vectorThree :
    IsInCategoryC (CartanDatum.typeA 2) q ![0, 1] 0 (vectorThree q hv) := by
  have := isSimpleModule_vectorThree q hv q
  rw [isInCategoryC_iff_of_simple]
  refine ⟨_, _, vectorThree_isHighestLWeightVector q hv, fun i z hz => ⟨0, le_rfl, ?_⟩⟩
  fin_cases i
  · simp [Polynomial.IsRoot, sub_eq_zero] at hz
    simp [← hz]
  · simp [Polynomial.IsRoot] at hz

/-- Non-example. With `ξ = (1, 0)` it is not in `C_0`: the root `1` is allowed only at the second
node. -/
theorem not_isInCategoryC_vectorThree (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ¬ IsInCategoryC (CartanDatum.typeA 2) q ![1, 0] 0 (vectorThree q hv) := by
  intro h
  have := isSimpleModule_vectorThree q hv q
  obtain ⟨π, v, hπ, hroot⟩ := (isInCategoryC_iff_of_simple _ _ _).1 h
  obtain ⟨k, hk, hz⟩ := hroot 0 _ (vectorThree_isRoot q hv hq hπ)
  obtain rfl := Nat.le_zero.1 hk
  exact absurd (QuantumAffineExampleModules.zpow_injective hq
    (show ((q ^ (0 : ℤ) : ℂˣ) : ℂ) = ((q ^ (-1 : ℤ) : ℂˣ) : ℂ) by simpa using hz)) (by decide)

end SlThree

section Products

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- A direct sum in `C_ℓ` has its second summand in `C_ℓ`. -/
theorem isInCategoryC_of_prod (ξ : I → ℤ) (ℓ : ℕ) (V W : TypeOneModule C q)
    (h : IsInCategoryC C q ξ ℓ (prodModule V W)) : IsInCategoryC C q ξ ℓ W :=
  isInCategoryC_of_surjective ξ ℓ
    (show (prodModule V W) →ₗ[QuantumAffine C q] W from LinearMap.snd (QuantumAffine C q) V W)
    (fun w => ⟨(0, w), rfl⟩) h

end Products

/-- Non-example: a direct sum with a summand outside `C_1` is outside `C_1`. -/
theorem not_isInCategoryC_prod (q : ℂˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hv : (qPow (CartanDatum.typeA 1) q 0 : ℂ) -
      ((qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0) :
    ¬ IsInCategoryC (CartanDatum.typeA 1) q (fun _ => 0) 1
      (prodModule (unitModule (CartanDatum.typeA 1) q) (evalTwo q (q ^ 5) hv)) :=
  fun h => (not_isInCategoryC_eval q hv hq).1 (isInCategoryC_of_prod _ _ _ _ h)

section Classes

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The span of all classes is everything, that of no classes is zero, and a span contains the
sums and differences of its classes. -/
theorem classGroup_values :
    classGroup C q (fun _ => True) = ⊤ ∧ classGroup C q (fun _ => False) = ⊥ ∧
      RepGroup.of C q (unitModule C q) + RepGroup.of C q (unitModule C q) ∈
        classGroup C q (fun V => IsTrivialModule C q V) ∧
      -RepGroup.of C q (unitModule C q) ∈
        classGroup C q (fun V => IsTrivialModule C q V) := by
  have ht : RepGroup.of C q (unitModule C q) ∈
      classGroup C q (fun V => IsTrivialModule C q V) :=
    AddSubgroup.subset_closure ⟨_, isTrivialModule_unitModule C q, rfl⟩
  refine ⟨eq_top_iff.2 ?_, ?_, add_mem ht ht, neg_mem ht⟩
  · intro z hz
    clear hz
    induction z using QuotientAddGroup.induction_on with
    | H z =>
      induction z using FreeAbelianGroup.induction_on with
      | zero => exact zero_mem _
      | of M => exact AddSubgroup.subset_closure ⟨M, trivial, rfl⟩
      | neg M h => exact neg_mem h
      | add a b ha hb => exact add_mem ha hb
  · simp [classGroup]

/-- The classes of the modules of even dimension do not span the trivial class. -/
theorem trivial_not_mem_classGroup_even :
    RepGroup.of C q (unitModule C q) ∉
      classGroup C q (fun V => Even (Module.finrank ℂ V)) := by
  obtain ⟨ψ, hψ⟩ := exists_rank C q
  intro h
  have key : classGroup C q (fun V => Even (Module.finrank ℂ V)) ≤
      (AddSubgroup.zmultiples (2 : ℤ)).comap ψ := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨c, hc⟩ := hV
    refine Int.mem_zmultiples_iff.2 ⟨c, ?_⟩
    rw [hψ, hc]
    push_cast
    ring
  have h2 := Int.mem_zmultiples_iff.1 (key h)
  rw [hψ, (isTrivialModule_unitModule C q).1] at h2
  norm_num at h2

/-- The group of `C_ℓ` is spanned by the classes of its simple objects, and grows with `ℓ`. -/
theorem classGroup_categoryC (hq : ¬ IsOfFinOrder q) (ξ : I → ℤ) {ℓ m : ℕ} (hlm : ℓ ≤ m) :
    classGroup C q (IsInCategoryC C q ξ ℓ) =
        classGroup C q (fun V => IsInCategoryC C q ξ ℓ V ∧
          IsSimpleModule (QuantumAffine C q) V) ∧
      classGroup C q (IsInCategoryC C q ξ ℓ) ≤ classGroup C q (IsInCategoryC C q ξ m) :=
  ⟨classGroup_isInCategoryC_eq_simple hq ξ ℓ, classGroup_isInCategoryC_mono ξ hlm⟩

end Classes

/-- In the group of `C_1` of `sl(2)` at `q = 2`: the class of the fundamental module of `Y_1`
is in it, that of `Y_{q^4}` is not. -/
theorem classGroup_categoryC_one_values :
    RepGroup.of CartanDatum.slTwo two (EvalTensor.evalTypeOne two) ∈
        classGroup CartanDatum.slTwo two
          (IsInCategoryC CartanDatum.slTwo two (bipartiteHeight (Finset.univ : Finset (Fin 1))) 1) ∧
      RepGroup.of CartanDatum.slTwo two (EvalTensor.evalTypeOne (two ^ 5)) ∉
        classGroup CartanDatum.slTwo two
          (IsInCategoryC CartanDatum.slTwo two (bipartiteHeight (Finset.univ : Finset (Fin 1))) 1) :=
  ⟨EvalTensor.of_evalTypeOne_mem_classGroup, EvalTensor.of_evalTypeOne_notMem_classGroup⟩

section RealPrime

/-- The trivial module of `sl(2)` is real. -/
theorem isRealSimple_trivial (q : ℂˣ) :
    IsRealSimple (CartanDatum.typeA 1) q (unitModule (CartanDatum.typeA 1) q) := by
  refine ⟨isSimpleModule_signModule _ q _ _ _, ⟨unitModule _ q, ?_⟩, fun T hT =>
    { toIsSimpleOrder := is_simple_module_of_finrank_eq_one (K := ℂ) (by
        rw [finrank_of_isTensorProduct hT, (isTrivialModule_unitModule _ q).1]) }⟩
  have hh : ∀ z (v : unitModule (CartanDatum.typeA 1) q), LinearEquiv.refl ℂ ℂ (z • v) =
      signHom (CartanDatum.typeA 1) q (fun _ => 1) z * LinearEquiv.refl ℂ ℂ v :=
    fun _ _ => rfl
  refine isTensorProduct_of_characters isHighestRootPath_A1.1 _ _ _
    (LinearEquiv.refl ℂ ℂ) (LinearEquiv.refl ℂ ℂ) (LinearEquiv.refl ℂ ℂ)
    hh hh hh ?_ ?_ ?_ fun s i => ?_
  · exact fun s i r => (signHom_values _ q _ s i r).1
  · exact fun s i r => (signHom_values _ q _ s i r).1
  · exact fun s i r => (signHom_values _ q _ s i r).1
  · simp [(signHom_values _ q _ s i 0).2]

/-- At `q = 2` every evaluation module of `sl(2)` is real. -/
theorem isRealSimple_eval (u : ℂˣ) :
    IsRealSimple CartanDatum.slTwo two (EvalTensor.evalTypeOne u) :=
  EvalTensor.isRealSimple_evalTypeOne u

/-- At `q = 2` the product `E(1) ⊗ E(4)` exists and is not real, not being simple. -/
theorem exists_not_isRealSimple :
    ∃ T, IsTensorProduct CartanDatum.slTwo two (EvalTensor.evalTypeOne 1)
        (EvalTensor.evalTypeOne EvalTensor.four) T ∧
      ¬ IsRealSimple CartanDatum.slTwo two T := by
  obtain ⟨T, hT, -⟩ := EvalTensor.exists_isTensorProduct_not_simple
  exact ⟨T, hT, EvalTensor.not_isRealSimple_of_isTensorProduct hT⟩

/-- The zero module is neither real nor prime. -/
theorem not_real_prime_of_subsingleton {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (q : ℂˣ) (V : TypeOneModule C q) [Subsingleton V] (p : TypeOneModule C q → Prop) :
    ¬ IsRealSimple C q V ∧ ¬ IsPrimeSimple C q p V := by
  have hV : ¬ IsSimpleModule (QuantumAffine C q) V := fun h =>
    not_nontrivial_iff_subsingleton.2 inferInstance (IsSimpleModule.nontrivial (QuantumAffine C q) V)
  exact ⟨fun h => hV h.1, fun h => hV h.2.2.1⟩

/-- A square of a real simple module has the square of the dimension and is simple. -/
theorem IsRealSimple.exists_square {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} {S : TypeOneModule C q} (h : IsRealSimple C q S) :
    ∃ T : TypeOneModule C q, IsSimpleModule (QuantumAffine C q) T ∧
      Module.finrank ℂ T = Module.finrank ℂ S ^ 2 := by
  obtain ⟨-, ⟨T, hT⟩, hTs⟩ := h
  exact ⟨T, hTs T hT, by rw [finrank_of_isTensorProduct hT, sq]⟩

/-- For the decomposable datum `A₁ × A₁`, which has no highest root and so no tensor products,
the trivial module is not real. -/
theorem not_isRealSimple_trivial_A1A1 (q : ℂˣ) :
    ¬ IsRealSimple typeA1A1 q (unitModule typeA1A1 q) := by
  rintro ⟨-, ⟨T, hT⟩, -⟩
  exact not_isTensorProduct_A1A1 q _ _ T hT

/-- The trivial module is not prime. -/
theorem not_isPrimeSimple_trivial {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (q : ℂˣ) (p : TypeOneModule C q → Prop) : ¬ IsPrimeSimple C q p (unitModule C q) :=
  fun h => h.2.2.2.1 (isTrivialModule_unitModule C q)

/-- Without tensor products there is no monoidal category and nothing is prime. -/
theorem not_isPrimeSimple_A1A1 (q : ℂˣ) (p : TypeOneModule typeA1A1 q → Prop)
    (S : TypeOneModule typeA1A1 q) : ¬ IsPrimeSimple typeA1A1 q p S := by
  rintro ⟨hcl, hS, -⟩
  obtain ⟨T, hT, -⟩ := hcl S S hS hS
  exact not_isTensorProduct_A1A1 q _ _ T hT

/-- At `q = 2` the evaluation modules of `sl(2)` are prime. -/
theorem isPrimeSimple_eval (u : ℂˣ) :
    IsPrimeSimple CartanDatum.slTwo two (fun _ => True) (EvalTensor.evalTypeOne u) :=
  EvalTensor.isPrimeSimple_evalTypeOne u EvalTensor.isTensorClosed_all trivial

/-- An object outside the category is not prime in it. -/
theorem not_isPrimeSimple_outside (u : ℂˣ) :
    ¬ IsPrimeSimple CartanDatum.slTwo two (fun V => IsSquare (Module.finrank ℂ V))
      (EvalTensor.evalTypeOne u) := by
  rintro ⟨-, ⟨a, ha⟩, -⟩
  rw [EvalTensor.finrank_evalTypeOne] at ha
  rcases lt_or_ge a 2 with h | h <;> nlinarith

/-- At `q = 2` the product `E(1) ⊗ E(1)` is simple and not prime among all modules, but prime in
the category of the modules of square dimension: primality is relative to the category. -/
theorem exists_simple_not_prime :
    ∃ T : TypeOneModule CartanDatum.slTwo two,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo two) T ∧
        ¬ IsTrivialModule CartanDatum.slTwo two T ∧
        ¬ IsPrimeSimple CartanDatum.slTwo two (fun _ => True) T ∧
        IsPrimeSimple CartanDatum.slTwo two (fun V => IsSquare (Module.finrank ℂ V)) T :=
  EvalTensor.exists_simple_not_isPrimeSimple

end RealPrime

section Middle

open QuantumAffineRepGroupSanity QuantumAffine.EvalSign

/-- Non-example: at `q = i` the product of the evaluation modules at `a` and `-a` is outside
`C_0`, though the bad composition factor, spanned by the class of `e₀₀` modulo the invariant
line, is neither a submodule nor a quotient: its constant Cartan series `-1` would need a
polynomial with a root other than `1`. -/
theorem not_isInCategoryC_middle (a : ℂˣ) :
    ¬ IsInCategoryC (CartanDatum.typeA 1) unitI (fun _ => 0) 0 (tensorModule a) := by
  intro h
  let U := QuantumAffine (CartanDatum.typeA 1) unitI
  let f : tensorModule a := socle a
  let e : tensorModule a := top a
  let N : Submodule U (tensorModule a) := Submodule.span U {f}
  have he : N.mkQ e ≠ 0 := fun h' => by
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero N).1 h')
    obtain ⟨c, hc⟩ := (smul_flag a z).1
    exact top_ne_smul_socle a c (hz.symm.trans hc)
  let S : Submodule U (tensorModule a ⧸ N) := Submodule.span U {N.mkQ e}
  have hline : ∀ u ∈ S, ∃ c : ℂ, u = c • N.mkQ e := by
    intro u hu
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨-, c, d, hcd⟩ := smul_flag a z
    refine ⟨c, ?_⟩
    have hd : d • f ∈ N := N.smul_of_tower_mem d (Submodule.mem_span_singleton_self f)
    rw [← map_smul, show z • e = c • e + d • f from hcd, map_add, LinearMap.map_smul_of_tower,
      Submodule.mkQ_apply N (d • f), (Submodule.Quotient.mk_eq_zero N).2 hd, add_zero]
  have hS : IsSimpleModule U S := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.2
      ⟨nontrivial_of_ne ⟨_, Submodule.mem_span_singleton_self _⟩ 0 fun h' =>
        he (congrArg Subtype.val h'), fun u hu w => ?_⟩
    obtain ⟨c, hc⟩ := hline u.1 u.2
    obtain ⟨d, hd⟩ := hline w.1 w.2
    have hc0 : c ≠ 0 := fun h' => hu (Subtype.ext (by simp [hc, h']))
    exact ⟨algebraMap ℂ U (d / c), Subtype.ext (by simp [hc, hd, algebraMap_smul, smul_smul, hc0])⟩
  obtain ⟨π, v, ⟨hv, -, -, hπ⟩, hroot⟩ := h N S hS
  obtain ⟨h0, Ψ, hΨ, hplus, -⟩ := hπ 0
  obtain ⟨c, hc⟩ := hline v.1 v.2
  have hc0 : c ≠ 0 := fun h' => hv (Subtype.ext (by simp [hc, h']))
  have hseries : Ψ 1 = PowerSeries.C (-1) := by
    ext n
    have hn := congrArg Subtype.val (hΨ 1 n)
    simp only [Submodule.coe_smul_of_tower, hc] at hn
    rw [smul_comm, ← map_smul N.mkQ,
      show phi (CartanDatum.typeA 1) unitI 1 0 (((1 : ℤˣ) : ℤ) * n) • e =
          (if n = 0 then -1 else 0 : ℂ) • e from
        (phi_flag a 1 n).1, LinearMap.map_smul_of_tower, smul_smul, smul_smul] at hn
    rw [PowerSeries.coeff_C]
    exact mul_right_cancel₀ hc0 ((smul_left_injective ℂ he hn).symm.trans (mul_comm _ _))
  have hone : ∀ z, (π 0).IsRoot z → z = 1 := fun z hz => by
    obtain ⟨k, hk, rfl⟩ := hroot 0 z hz
    simp [Nat.le_zero.1 hk]
  rw [hseries, qPow_A1, ← Polynomial.coe_C, ← Polynomial.coe_mul, Polynomial.coe_inj] at hplus
  rcases Nat.eq_zero_or_pos (π 0).natDegree with hd | hd
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0] at hplus
    have := congrArg (Polynomial.eval 0) hplus
    norm_num at this
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (π 0)
      (Polynomial.degree_ne_of_natDegree_ne hd.ne')
    obtain rfl := hone z hz
    have := congrArg (Polynomial.eval Complex.I) hplus
    simp [unitI, eval_comp, hz.eq_zero] at this
    exact absurd (hone (-1) this) (by norm_num)

/-- Non-example: at `q = i` a simple module of dimension two whose square exists and is not simple
is not real. -/
theorem exists_simple_not_isRealSimple :
    ∃ S : TypeOneModule CartanDatum.slTwo unitI,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo unitI) S ∧
        (∃ T, IsTensorProduct CartanDatum.slTwo unitI S S T) ∧
        ¬ IsRealSimple CartanDatum.slTwo unitI S := by
  obtain ⟨S, T, hS, hT, hTs⟩ := EvalSign.exists_simple_square_not_simple
  exact ⟨S, hS, ⟨T, hT⟩, fun h => hTs (h.2.2 T hT)⟩

end Middle

end HernandezLeclercCategorySanity

end QuantumGroup
