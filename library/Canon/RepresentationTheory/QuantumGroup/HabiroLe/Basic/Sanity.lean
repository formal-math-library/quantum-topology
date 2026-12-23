import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Module

noncomputable section

open TensorProduct
open scoped Matrix

namespace QuantumGroup

/-- `x^{(1)} = x`.
Checks: qt-def-generic-balanced-divided-power. -/
theorem balancedDividedPower_one_eq {K B : Type*} [Field K] [Ring B] [Algebra K B] (v : Kˣ)
    (d : ℤ) (x : B) : balancedDividedPower v d x 1 = x := by
  simp [balancedDividedPower, balancedFactorial, balancedInt]

/-- At `v = 2`, `d = 1`: `1^{(2)} = 1 / [2]! = 1 / (2 + 2⁻¹) = 2/5` (balanced, not `1 + v²`).
Checks: qt-def-generic-balanced-divided-power. -/
theorem balancedDividedPower_two_at_two :
    balancedDividedPower (Units.mk0 (2 : ℚ) two_ne_zero) 1 (1 : ℚ) 2 = 2 / 5 := by
  simp [balancedDividedPower, balancedFactorial, balancedInt, Finset.prod_range_succ,
    Finset.sum_range_succ, Units.val_zpow_eq_zpow_val]
  norm_num

/-- Lauda's divided power (p. 9; `[a]!` on p. 8): at `d = 1`,
over a field with `q² ≠ 1`, `x^{(a)} = x^a / [a]!` with `[j] = (q^j - q^{-j})/(q - q^{-1})`,
the quotient form.
Inside, the balanced integer times `q - q⁻¹` is `q^{n+1} - q^{-(n+1)}`. -/
theorem balancedDividedPower_one_eq_quotient {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (q : Kˣ) (hq : (q : K) ^ 2 ≠ 1) (x : B) (a : ℕ) :
    balancedDividedPower q 1 x a =
      (∏ j ∈ Finset.range a,
        (((q : K) ^ (j + 1) - (q : K)⁻¹ ^ (j + 1)) / ((q : K) - (q : K)⁻¹)))⁻¹ • x ^ a := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hne : (q : K) - (q : K)⁻¹ ≠ 0 := by
    intro h
    apply hq
    have h2 : (q : K) * ((q : K) - (q : K)⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ hq0, sub_eq_zero] at h2
    rw [sq, h2]
  have hint (n : ℕ) : balancedInt q ((n : ℤ) + 1) * ((q : K) - (q : K)⁻¹) =
      (q : K) ^ (n + 1) - (q : K)⁻¹ ^ (n + 1) := by
    have habs : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    have hsign : ((n : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
    rw [balancedInt, habs, hsign, Int.cast_one, one_mul, Finset.sum_mul]
    have hterm (j : ℕ) : (((q ^ (((n + 1 : ℕ) : ℤ) - 1 - 2 * j) : Kˣ) : K) *
        ((q : K) - (q : K)⁻¹)) =
        (q : K) ^ (((n : ℤ) + 1) - 2 * j) -
          (q : K) ^ (((n : ℤ) + 1) - 2 * ((j + 1 : ℕ) : ℤ)) := by
      rw [Units.val_zpow_eq_zpow_val]
      have e1 : ((n : ℤ) + 1) - 2 * j = (((n + 1 : ℕ) : ℤ) - 1 - 2 * j) + 1 := by
        push_cast
        ring
      have e2 : ((n : ℤ) + 1) - 2 * ((j + 1 : ℕ) : ℤ) = (((n + 1 : ℕ) : ℤ) - 1 - 2 * j) + (-1) := by
        push_cast
        ring
      rw [e1, e2, zpow_add₀ hq0, zpow_add₀ hq0, zpow_one, zpow_neg_one, mul_sub]
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun j : ℕ => (q : K) ^ (((n : ℤ) + 1) - 2 * (j : ℤ)))]
    push_cast
    rw [sub_zero, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 2
    push_cast
    ring
  simp only [balancedDividedPower, balancedFactorial, zpow_one]
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [eq_div_iff hne]
  exact hint j

namespace DrinfeldJimbo

variable {k : Type*} [Field k]

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

private theorem K_mul_K (μ ν : ι → ℤ) :
    (K μ * K ν : DrinfeldJimbo k A P C) = K (μ + ν) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_add (k := k) (A := A) (P := P) (C := C) μ ν)
  rw [map_mul] at h
  exact h

private theorem K_zero_eq_one : (K 0 : DrinfeldJimbo k A P C) = 1 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_zero (k := k) (A := A) (P := P) (C := C))
  rw [map_one] at h
  exact h

private theorem K_mul_K_neg (μ : ι → ℤ) : (K μ * K (-μ) : DrinfeldJimbo k A P C) = 1 := by
  rw [K_mul_K, add_neg_cancel, K_zero_eq_one]

private theorem K_neg_mul_K (μ : ι → ℤ) : (K (-μ) * K μ : DrinfeldJimbo k A P C) = 1 := by
  rw [K_mul_K, neg_add_cancel, K_zero_eq_one]

private theorem K_mul_E (μ : ι → ℤ) (i : ι) : (K μ * E i : DrinfeldJimbo k A P C) =
    (↑(ratParam k ^ (μ ᵥ* P) i) : RatFunc k) • (E i * K μ) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_E (k := k) (A := A) (P := P) (C := C) μ i)
  simp only [map_mul, map_smul] at h
  exact h

private theorem K_mul_F (μ : ι → ℤ) (i : ι) : (K μ * F i : DrinfeldJimbo k A P C) =
    (↑(ratParam k ^ (-(μ ᵥ* P) i)) : RatFunc k) • (F i * K μ) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_F (k := k) (A := A) (P := P) (C := C) μ i)
  simp only [map_mul, map_smul] at h
  exact h

private theorem E_mul_F_sub_F_mul_E (i : ι) : (E i * F i - F i * E i : DrinfeldJimbo k A P C) =
    ((↑(ratParam k ^ (A i i / 2)) : RatFunc k) - ↑(ratParam k ^ (-(A i i / 2))))⁻¹ •
      (K (C i) - K (-C i)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.E_F (k := k) (A := A) (P := P) (C := C) i i)
  simp only [map_sub, map_mul, map_smul, if_true] at h
  exact h

/-- The `K_μ` as units, `μ ↦ K_μ` a group homomorphism. -/
private def Kunits : Multiplicative (ι → ℤ) →* (DrinfeldJimbo k A P C)ˣ where
  toFun μ := ⟨K μ.toAdd, K (-μ.toAdd), K_mul_K_neg _, K_neg_mul_K _⟩
  map_one' := Units.ext K_zero_eq_one
  map_mul' μ ν := Units.ext (K_mul_K μ.toAdd ν.toAdd).symm

/-- Generator extensionality for algebra maps out of the presented algebra. -/
private theorem algHom_ext {B : Type*} [Semiring B] [Algebra (RatFunc k) B]
    {f g : DrinfeldJimbo k A P C →ₐ[RatFunc k] B} (hE : ∀ i, f (E i) = g (E i))
    (hF : ∀ i, f (F i) = g (F i)) (hK : ∀ μ, f (K μ) = g (K μ)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  cases x with
  | E i => exact hE i
  | F i => exact hF i
  | K μ => exact hK μ

/-- The character `E_i, F_i ↦ 0`, `K_μ ↦ 1`: the presented algebra is not trivial. -/
private def eps0 : DrinfeldJimbo k A P C →ₐ[RatFunc k] RatFunc k :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (fun g =>
    match g with
    | Generator.E _ => 0
    | Generator.F _ => 0
    | Generator.K _ => 1), by
      intro a b h
      induction h with
      | _ => simp [serre, map_sum, map_smul, map_mul, map_pow, apply_ite]⟩

private theorem X_inv_ne_X : (RatFunc.X : RatFunc k)⁻¹ ≠ RatFunc.X := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  intro h
  have h2 : (RatFunc.X : RatFunc k) * RatFunc.X = 1 := by
    nth_rewrite 1 [← h]
    exact inv_mul_cancel₀ hX
  have h3 : (Polynomial.X * Polynomial.X : Polynomial k) = 1 := by
    apply RatFunc.algebraMap_injective (K := k)
    simpa [RatFunc.algebraMap_X] using h2
  have h4 := congrArg (fun p : Polynomial k => p.coeff 0) h3
  simp at h4

/-- The antipode is forced on the torus: `S(K_μ) = K_{-μ}`.
Checks: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem HopfStructure.antipode_K_eq (H : HopfStructure k A P C) (μ : ι → ℤ) :
    H.antipode (K μ) = K (-μ) := by
  have h := LinearMap.congr_fun H.mul_antipode_rTensor (K μ)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, H.comul_K, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, H.counit_K, Algebra.linearMap_apply, map_one] at h
  calc H.antipode (K μ) = H.antipode (K μ) * (K μ * K (-μ)) := by rw [K_mul_K_neg, mul_one]
    _ = K (-μ) := by rw [← mul_assoc, h, one_mul]

/-- The antipode is forced on `E_i`: `S(E_i) = -K_{α_i}⁻¹ E_i` (Habiro–Lê §3.1.4).
Checks: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem HopfStructure.antipode_E_eq (H : HopfStructure k A P C) (i : ι) :
    H.antipode (E i) = -(K (-C i) * E i) := by
  have h := LinearMap.congr_fun H.mul_antipode_rTensor (E i)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, H.comul_E, map_add,
    LinearMap.rTensor_tmul, LinearMap.mul'_apply, H.counit_E, map_zero, mul_one,
    H.antipode_K_eq] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The Mathlib Hopf algebra of `H` has the existing algebra structure of the `RingQuot` and the
maps `Δ`, `ε`, `S` of `H`.
Checks: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
theorem HopfStructure.toHopfAlgebra_eq (H : HopfStructure k A P C) :
    H.toHopfAlgebra.toAlgebra = (inferInstance : Algebra (RatFunc k) (DrinfeldJimbo k A P C)) ∧
      H.toHopfAlgebra.comul = H.comul.toLinearMap ∧
      H.toHopfAlgebra.counit = H.counit.toLinearMap ∧
      H.toHopfAlgebra.antipode = H.antipode :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `τ` reverses products: `τ(E_i F_j) = F_j E_i` (in `U`, read through `ᵐᵒᵖ`).
Checks: qt-def-cartan-anti-automorphism-of-a-quantum-group. -/
theorem CartanAntiAutomorphism.unop_map_E_mul_F (τ : CartanAntiAutomorphism k A P C)
    (i j : ι) : MulOpposite.unop (τ.toAlgEquiv (E i * F j)) = F j * E i := by
  have hE : τ.toAlgEquiv (E i) = MulOpposite.op (E i) := τ.map_E i
  have hF : τ.toAlgEquiv (F j) = MulOpposite.op (F j) := τ.map_F j
  rw [map_mul, hE, hF, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op]

/-- `τ` inverts the torus: `τ(K_μ) K_μ = 1`.
Checks: qt-def-cartan-anti-automorphism-of-a-quantum-group. -/
theorem CartanAntiAutomorphism.unop_map_K_mul_K_eq_one (τ : CartanAntiAutomorphism k A P C)
    (μ : ι → ℤ) : MulOpposite.unop (τ.toAlgEquiv (K μ)) * K μ = 1 := by
  have hK : τ.toAlgEquiv (K μ) = MulOpposite.op (K (-μ)) := τ.map_K μ
  rw [hK, MulOpposite.unop_op, K_neg_mul_K]

/-- `τ` is an involution: `τ(τ(x)) = x`.
Checks: qt-def-cartan-anti-automorphism-of-a-quantum-group. -/
theorem CartanAntiAutomorphism.involutive (τ : CartanAntiAutomorphism k A P C)
    (x : DrinfeldJimbo k A P C) : (τ.toAlgEquiv (τ.toAlgEquiv x).unop).unop = x := by
  let f : DrinfeldJimbo k A P C →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
    ((AlgEquiv.opOp (RatFunc k) (DrinfeldJimbo k A P C)).symm.toAlgHom.comp
      (AlgHom.op τ.toAlgEquiv.toAlgHom)).comp τ.toAlgEquiv.toAlgHom
  have hE : ∀ i, τ.toAlgEquiv (E i) = MulOpposite.op (E i) := τ.map_E
  have hF : ∀ i, τ.toAlgEquiv (F i) = MulOpposite.op (F i) := τ.map_F
  have hK : ∀ μ, τ.toAlgEquiv (K μ) = MulOpposite.op (K (-μ)) := τ.map_K
  have hf : f = AlgHom.id _ _ := by
    apply algHom_ext
    · intro i
      show (τ.toAlgEquiv (τ.toAlgEquiv _).unop).unop = _
      rw [hE, MulOpposite.unop_op, hE, MulOpposite.unop_op]
      rfl
    · intro i
      show (τ.toAlgEquiv (τ.toAlgEquiv _).unop).unop = _
      rw [hF, MulOpposite.unop_op, hF, MulOpposite.unop_op]
      rfl
    · intro μ
      show (τ.toAlgEquiv (τ.toAlgEquiv _).unop).unop = _
      rw [hK, MulOpposite.unop_op, hK, MulOpposite.unop_op, neg_neg]
      rfl
  exact DFunLike.congr_fun hf x

/-- `ω` swaps `E_i` and `F_i` without sign: `ω(E_i + F_i) = E_i + F_i`.
Checks: qt-def-chevalley-cartan-involution-of-a-quantum-group. -/
theorem ChevalleyInvolution.map_E_add_F (ω : ChevalleyInvolution k A P C) (i : ι) :
    ω.toAlgEquiv (E i + F i) = E i + F i := by
  have hE : ω.toAlgEquiv (E i) = F i := ω.map_E i
  have hF : ω.toAlgEquiv (F i) = E i := ω.map_F i
  rw [map_add, hE, hF, add_comm]

/-- `ω` inverts the torus: `ω(K_μ) K_μ = 1`.
Checks: qt-def-chevalley-cartan-involution-of-a-quantum-group. -/
theorem ChevalleyInvolution.map_K_mul_K_eq_one (ω : ChevalleyInvolution k A P C)
    (μ : ι → ℤ) : ω.toAlgEquiv (K μ) * K μ = 1 := by
  have h : ω.toAlgEquiv (K μ) = K (-μ) := ω.map_K μ
  rw [h, K_neg_mul_K]

/-- `ω` is unique: two Chevalley involutions have the same underlying automorphism.
Checks: qt-def-chevalley-cartan-involution-of-a-quantum-group. -/
theorem ChevalleyInvolution.toAlgEquiv_unique (ω₁ ω₂ : ChevalleyInvolution k A P C) :
    ω₁.toAlgEquiv = ω₂.toAlgEquiv := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  cases g with
  | E i => exact (ω₁.map_E i).trans (ω₂.map_E i).symm
  | F i => exact (ω₁.map_F i).trans (ω₂.map_F i).symm
  | K μ => exact (ω₁.map_K μ).trans (ω₂.map_K μ).symm

/-- `ω` is an involution: `ω(ω(x)) = x`.
Checks: qt-def-chevalley-cartan-involution-of-a-quantum-group. -/
theorem ChevalleyInvolution.involutive (ω : ChevalleyInvolution k A P C)
    (x : DrinfeldJimbo k A P C) : ω.toAlgEquiv (ω.toAlgEquiv x) = x := by
  have hE : ∀ i, ω.toAlgEquiv (E i) = F i := ω.map_E
  have hF : ∀ i, ω.toAlgEquiv (F i) = E i := ω.map_F
  have hK : ∀ μ, ω.toAlgEquiv (K μ) = K (-μ) := ω.map_K
  have hf : ω.toAlgEquiv.toAlgHom.comp ω.toAlgEquiv.toAlgHom = AlgHom.id _ _ := by
    apply algHom_ext
    · intro i
      simp [hE, hF]
    · intro i
      simp [hE, hF]
    · intro μ
      simp [hK]
  exact DFunLike.congr_fun hf x

/-- `ω` carries `U⁺` into `U⁻`.
Checks: qt-def-chevalley-cartan-involution-of-a-quantum-group. -/
theorem ChevalleyInvolution.map_positivePart_le (ω : ChevalleyInvolution k A P C) :
    (positivePart k A P C).map ω.toAlgEquiv.toAlgHom ≤ negativePart k A P C := by
  unfold positivePart negativePart
  rw [AlgHom.map_adjoin]
  apply Algebra.adjoin_le
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact Algebra.subset_adjoin ⟨i, (ω.map_E i).symm⟩

/-- `ϕ(E_i K_{α_i}⁻¹) = -F_i`.
Checks: qt-def-the-mirror-automorphism. -/
theorem MirrorAutomorphism.map_E_mul_K_neg (φ : MirrorAutomorphism k A P C) (i : ι) :
    φ.toRingEquiv (E i * K (-C i)) = -F i := by
  have hE : φ.toRingEquiv (E i) = -(F i * K (C i)) := φ.map_E i
  have hK : φ.toRingEquiv (K (-C i)) = K (-C i) := φ.map_K _
  rw [map_mul, hE, hK]
  exact (neg_mul _ _).trans (congrArg Neg.neg ((mul_assoc _ _ _).trans
    ((congrArg (F i * ·) (K_mul_K_neg (k := k) (A := A) (P := P) (C := C) (C i))).trans
      (mul_one _))))

/-- `ϕ` inverts the scalar `v`: `ϕ(v · 1) = v⁻¹ · 1`.
Checks: qt-def-the-mirror-automorphism. -/
theorem MirrorAutomorphism.map_X_smul_one (φ : MirrorAutomorphism k A P C) :
    φ.toRingEquiv ((RatFunc.X : RatFunc k) • 1) = (RatFunc.X : RatFunc k)⁻¹ • 1 := by
  have h : φ.toRingEquiv ((RatFunc.X : RatFunc k) • 1) =
      φ.scalarMap RatFunc.X • φ.toRingEquiv 1 := φ.map_smul' _ _
  rw [h, map_one, φ.scalarMap_X]

/-- `ϕ` is not `k(v)`-linear: `ϕ(v · 1) ≠ v · 1`.
Checks: qt-def-the-mirror-automorphism. -/
theorem MirrorAutomorphism.not_linear (φ : MirrorAutomorphism k A P C) :
    φ.toRingEquiv ((RatFunc.X : RatFunc k) • (1 : DrinfeldJimbo k A P C)) ≠
      (RatFunc.X : RatFunc k) • (1 : DrinfeldJimbo k A P C) := by
  rw [φ.map_X_smul_one]
  intro h
  have := congrArg eps0 h
  simp only [map_smul, map_one, smul_eq_mul, mul_one] at this
  exact X_inv_ne_X this

/-- `ϕ` is not an involution on `E_i`: `ϕ(ϕ(E_i)) = K_{α_i}⁻¹ E_i K_{α_i}`.
Checks: qt-def-the-mirror-automorphism. -/
theorem MirrorAutomorphism.map_map_E (φ : MirrorAutomorphism k A P C) (i : ι) :
    φ.toRingEquiv (φ.toRingEquiv (E i)) = K (-C i) * E i * K (C i) := by
  have hE : ∀ i, φ.toRingEquiv (E i) = -(F i * K (C i)) := φ.map_E
  have hF : ∀ i, φ.toRingEquiv (F i) = -(K (-C i) * E i) := φ.map_F
  have hK : ∀ μ, φ.toRingEquiv (K μ) = K μ := φ.map_K
  rw [hE, map_neg, map_mul, hF, hK]
  have e : ∀ a b : DrinfeldJimbo k A P C, -(-a * b) = a * b := fun a b =>
    (congrArg _ (neg_mul a b)).trans (neg_neg (a * b))
  exact e _ _

/-- `U⁺` is stable under conjugation by the torus: `K_μ E_i K_μ⁻¹ ∈ U⁺`.
Checks: qt-def-triangular-borel-subalgebras-of-a-quantum-group. -/
theorem K_mul_E_mul_K_neg_mem_positivePart (μ : ι → ℤ) (i : ι) :
    K μ * E i * K (-μ) ∈ positivePart k A P C := by
  rw [K_mul_E, smul_mul_assoc, mul_assoc, K_mul_K_neg, mul_one]
  exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _

/-- Each `E_i` lies in `U⁺`.
Checks: qt-def-triangular-borel-subalgebras-of-a-quantum-group. -/
theorem E_mem_positivePart (i : ι) : E i ∈ positivePart k A P C :=
  Algebra.subset_adjoin ⟨i, rfl⟩

/-- Each `F_i` lies in `U⁻`.
Checks: qt-def-triangular-borel-subalgebras-of-a-quantum-group. -/
theorem F_mem_negativePart (i : ι) : F i ∈ negativePart k A P C :=
  Algebra.subset_adjoin ⟨i, rfl⟩

end General

/-- The Gram matrix of `sl₂`: `(α, α) = 2`.
Checks: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
def gramSl2 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 2

/-- The Gram matrix of `B₂`: `(α₁, α₁) = 4`, `(α₂, α₂) = 2`, `(α₁, α₂) = -2`.
Checks: qt-def-simply-connected-quantum-group. -/
def gramB2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![4, -2], ![-2, 2]]

variable (k) in
/-- The natural representation of `U_q(sl₂)` on generators: `E ↦ e₁₂`, `F ↦ e₂₁`,
`K_μ ↦ diag(v^μ, v^{-μ})`.
Checks: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
def natGen : Generator (Fin 1) (Fin 1) → Matrix (Fin 2) (Fin 2) (RatFunc k)
  | .E _ => Matrix.of ![![0, 1], ![0, 0]]
  | .F _ => Matrix.of ![![0, 0], ![1, 0]]
  | .K μ => Matrix.of ![![RatFunc.X ^ μ 0, 0], ![0, RatFunc.X ^ (-μ 0)]]

private theorem X_sub_X_inv_ne_zero : (RatFunc.X : RatFunc k) - RatFunc.X⁻¹ ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have h2 : (RatFunc.X : RatFunc k) * RatFunc.X = 1 := by
    rw [sub_eq_zero] at h
    calc (RatFunc.X : RatFunc k) * RatFunc.X = RatFunc.X * RatFunc.X⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ hX
  have h3 : (Polynomial.X * Polynomial.X : Polynomial k) = 1 := by
    apply RatFunc.algebraMap_injective (K := k)
    simpa [RatFunc.algebraMap_X] using h2
  have h4 := congrArg (fun p : Polynomial k => p.coeff 0) h3
  simp at h4

/-- The natural two-dimensional representation of `U_q(sl₂)` exists (rank one recovers
`U_q(sl₂)`): `E ↦ e₁₂`, `F ↦ e₂₁`, `K_{mα} ↦ diag(v^m, v^{-m})`.
Checks: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem uq_sl2_naturalRep :
    ∃ ρ : UqRoot k gramSl2 →ₐ[RatFunc k] Matrix (Fin 2) (Fin 2) (RatFunc k),
    ρ (E 0) = natGen k (.E 0) ∧ ρ (F 0) = natGen k (.F 0) ∧
      ∀ μ : Fin 1 → ℤ, ρ (K μ) = natGen k (.K μ) := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hne := X_sub_X_inv_ne_zero (k := k)
  refine ⟨RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (natGen k), ?_⟩,
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    fun μ => (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩
  intro x y h
  cases h with
  | K_zero =>
    simp only [map_one, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;> simp [natGen]
  | K_add μ ν =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGen, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | rfl | (simp only [← zpow_neg, ← zpow_add₀ hX] <;> congr 1 <;> ring)
  | K_E μ i =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGen, Matrix.mul_apply, Fin.sum_univ_two, ratParam, Units.val_zpow_eq_zpow_val,
        Matrix.vecMul, dotProduct, gramSl2]
    simp only [← zpow_neg, ← zpow_add₀ hX]
    congr 1
    ring
  | K_F μ i =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGen, Matrix.mul_apply, Fin.sum_univ_two, ratParam, Units.val_zpow_eq_zpow_val,
        Matrix.vecMul, dotProduct, gramSl2]
    simp only [← zpow_neg, ← zpow_add₀ hX]
    congr 1
    ring
  | E_F i j =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, if_true]
    have hd : natGen k (.K ((1 : Matrix (Fin 1) (Fin 1) ℤ) 0)) -
        natGen k (.K (-(1 : Matrix (Fin 1) (Fin 1) ℤ) 0)) =
          ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹) •
          (natGen k (.E 0) * natGen k (.F 0) - natGen k (.F 0) * natGen k (.E 0)) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [natGen]
    have hc : (((ratParam k ^ (gramSl2 0 0 / 2) : (RatFunc k)ˣ) : RatFunc k) -
        ((ratParam k ^ (-(gramSl2 0 0 / 2)) : (RatFunc k)ˣ) : RatFunc k)) =
          RatFunc.X - RatFunc.X⁻¹ := by
      simp [ratParam, gramSl2]
    rw [hd, hc, smul_smul, inv_mul_cancel₀ hne, one_smul]
  | serre_E i j h => exact absurd (Subsingleton.elim i j) h
  | serre_F i j h => exact absurd (Subsingleton.elim i j) h

/-- `E ≠ 0` in `U_q(sl₂)`: the relations do not kill the generators.
Checks: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem uq_sl2_E_ne_zero : (E 0 : UqRoot k gramSl2) ≠ 0 := by
  obtain ⟨ρ, hE, -, -⟩ := uq_sl2_naturalRep (k := k)
  intro h
  have h1 : natGen k (.E 0) = 0 := by rw [← hE, h, map_zero]
  have h2 := congrArg (fun M => M 0 1) h1
  simp [natGen] at h2

/-- In a representation of `U_q(sl₂)` with `E ↦ e₁₂`, every element of `U⁺` acts by a matrix
`a + b e₁₂`. -/
private theorem natRep_positivePart
    {ρ : UqRoot k gramSl2 →ₐ[RatFunc k] Matrix (Fin 2) (Fin 2) (RatFunc k)}
    (hE : ρ (E 0) = natGen k (.E 0)) {x : UqRoot k gramSl2}
    (hx : x ∈ positivePart k gramSl2 gramSl2 1) : ρ x 1 0 = 0 ∧ ρ x 0 0 = ρ x 1 1 := by
  unfold positivePart at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hE]
    simp [natGen]
  | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
  | add x y _ _ hx hy => simp [Matrix.add_apply, hx.1, hy.1, hx.2, hy.2]
  | mul x y _ _ hx hy => simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hy.1, hx.2, hy.2]

/-- In a representation of `U_q(sl₂)` with `F ↦ e₂₁`, every element of `U⁻` acts by a matrix
`a + b e₂₁`. -/
private theorem natRep_negativePart
    {ρ : UqRoot k gramSl2 →ₐ[RatFunc k] Matrix (Fin 2) (Fin 2) (RatFunc k)}
    (hF : ρ (F 0) = natGen k (.F 0)) {x : UqRoot k gramSl2}
    (hx : x ∈ negativePart k gramSl2 gramSl2 1) : ρ x 0 1 = 0 ∧ ρ x 0 0 = ρ x 1 1 := by
  unfold negativePart at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hF]
    simp [natGen]
  | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
  | add x y _ _ hx hy => simp [Matrix.add_apply, hx.1, hy.1, hx.2, hy.2]
  | mul x y _ _ hx hy => simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hy.1, hx.2, hy.2]

/-- `F ∉ U⁺` in `U_q(sl₂)`: in the natural representation `U⁺` is upper triangular and `F` is
not. The positive part is not the whole algebra.
Checks: qt-def-triangular-borel-subalgebras-of-a-quantum-group. -/
theorem uq_sl2_F_notMem_positivePart :
    (F 0 : UqRoot k gramSl2) ∉ positivePart k gramSl2 gramSl2 1 := by
  obtain ⟨ρ, hE, hF, -⟩ := uq_sl2_naturalRep (k := k)
  intro h
  have h1 := (natRep_positivePart hE h).1
  rw [hF] at h1
  simp [natGen] at h1

/-- `K_α ∉ U⁺` in `U_q(sl₂)`, where `α = 1` spans the root lattice `ℤ`: the positive part is
not the Borel subalgebra generated by `E` and the `K_μ`. In the natural representation `U⁺`
has equal diagonal entries and `K_α = diag(v, v⁻¹)` does not.
Checks: qt-def-triangular-borel-subalgebras-of-a-quantum-group. -/
theorem uq_sl2_K_notMem_positivePart :
    (K 1 : UqRoot k gramSl2) ∉ positivePart k gramSl2 gramSl2 1 := by
  obtain ⟨ρ, hE, -, hK⟩ := uq_sl2_naturalRep (k := k)
  intro h
  have h1 := (natRep_positivePart hE h).2
  rw [hK] at h1
  simp [natGen] at h1
  exact X_inv_ne_X h1.symm

/-- `E ∉ U⁻` in `U_q(sl₂)`.
Checks: qt-def-triangular-borel-subalgebras-of-a-quantum-group. -/
theorem uq_sl2_E_notMem_negativePart :
    (E 0 : UqRoot k gramSl2) ∉ negativePart k gramSl2 gramSl2 1 := by
  obtain ⟨ρ, hE, hF, -⟩ := uq_sl2_naturalRep (k := k)
  intro h
  have h1 := (natRep_negativePart hF h).1
  rw [hE] at h1
  simp [natGen] at h1

/-- `K_α ∉ U⁻` in `U_q(sl₂)`: the negative part is not the Borel subalgebra generated by `F`
and the `K_μ`.
Checks: qt-def-triangular-borel-subalgebras-of-a-quantum-group. -/
theorem uq_sl2_K_notMem_negativePart :
    (K 1 : UqRoot k gramSl2) ∉ negativePart k gramSl2 gramSl2 1 := by
  obtain ⟨ρ, -, hF, hK⟩ := uq_sl2_naturalRep (k := k)
  intro h
  have h1 := (natRep_negativePart hF h).2
  rw [hK] at h1
  simp [natGen] at h1
  exact X_inv_ne_X h1.symm

/-- In `U_q(sl₂)` the positive part is the algebra of polynomials in `E`.
Checks: qt-def-triangular-borel-subalgebras-of-a-quantum-group. -/
theorem uq_sl2_positivePart_eq_range_aeval :
    positivePart k gramSl2 gramSl2 1 = (Polynomial.aeval (E 0 : UqRoot k gramSl2)).range := by
  have h : Set.range (E : Fin 1 → UqRoot k gramSl2) = {E 0} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i 0]
      rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [positivePart, h, Algebra.adjoin_singleton_eq_range_aeval]

/-- In `U_q(sl₂)` the negative part is the algebra of polynomials in `F`.
Checks: qt-def-triangular-borel-subalgebras-of-a-quantum-group. -/
theorem uq_sl2_negativePart_eq_range_aeval :
    negativePart k gramSl2 gramSl2 1 = (Polynomial.aeval (F 0 : UqRoot k gramSl2)).range := by
  have h : Set.range (F : Fin 1 → UqRoot k gramSl2) = {F 0} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i 0]
      rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [negativePart, h, Algebra.adjoin_singleton_eq_range_aeval]

/-- The Cartan matrix `(2)` of `sl₂` on the index `Unit` of `QuantumGroup.Uqsl2`. -/
abbrev cartanSl2 : Matrix Unit Unit ℤ := .of fun _ _ => 2

/-- If `u x = c • x u` for a unit `u`, then `u^n x = c^n • x u^n` for every `n : ℤ`. -/
private theorem zpow_mul_of_mul_eq_smul {R B : Type*} [Field R] [Ring B] [Algebra R B]
    (u : Bˣ) (c : Rˣ) (x : B) (h : (u : B) * x = (c : R) • (x * u)) (n : ℤ) :
    ((u ^ n : Bˣ) : B) * x = ((c ^ n : Rˣ) : R) • (x * ↑(u ^ n)) := by
  have hnat : ∀ (u : Bˣ) (c : Rˣ), (u : B) * x = (c : R) • (x * u) → ∀ m : ℕ,
      ((u ^ m : Bˣ) : B) * x = ((c ^ m : Rˣ) : R) • (x * ↑(u ^ m)) := by
    intro u c h m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Units.val_mul, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih,
        smul_mul_assoc, smul_smul, pow_succ', Units.val_mul, mul_assoc]
  have hxu : x * u = ((c⁻¹ : Rˣ) : R) • ((u : B) * x) := by
    rw [h, smul_smul, Units.inv_mul, one_smul]
  have hinv : ((u⁻¹ : Bˣ) : B) * x = ((c⁻¹ : Rˣ) : R) • (x * ↑(u⁻¹)) := by
    calc ((u⁻¹ : Bˣ) : B) * x = ↑u⁻¹ * (x * ↑u) * ↑u⁻¹ := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = ((c⁻¹ : Rˣ) : R) • (x * ↑(u⁻¹)) := by
          rw [hxu, mul_smul_comm, smul_mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat u c h m
  | negSucc m => simpa only [zpow_negSucc, ← inv_pow] using hnat u⁻¹ c⁻¹ hinv (m + 1)

variable (k) in
/-- `K` as a unit of `U_q(sl₂)` (Forms), with inverse `K⁻¹`. -/
private def formsK : (Uqsl2 (ratParam k))ˣ where
  val := UqAt.gen cartanSl2 1 (ratParam k) (.K ())
  inv := UqAt.gen cartanSl2 1 (ratParam k) (.Kinv ())
  val_inv := by
    rw [UqAt.gen, UqAt.gen, ← map_mul, ← map_one (RingQuot.mkAlgHom (RatFunc k) _)]
    exact RingQuot.mkAlgHom_rel _ (QuantumGroup.UqAt.Rel.K_Kinv ())
  inv_val := by
    rw [UqAt.gen, UqAt.gen, ← map_mul, ← map_one (RingQuot.mkAlgHom (RatFunc k) _)]
    exact RingQuot.mkAlgHom_rel _ (QuantumGroup.UqAt.Rel.Kinv_K ())

private theorem forms_K_mul_E : (((UqAt.gen cartanSl2 1 (ratParam k) (.K ()))) * (UqAt.gen cartanSl2 1 (ratParam k) (.E ())) : Uqsl2 (ratParam k)) =
    (((ratParam k ^ (1 : Unit → ℕ) ()) ^ cartanSl2 () () : (RatFunc k)ˣ) : RatFunc k) •
      (((UqAt.gen cartanSl2 1 (ratParam k) (.E ()))) * (UqAt.gen cartanSl2 1 (ratParam k) (.K ()))) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (QuantumGroup.UqAt.Rel.K_E (k := RatFunc k) (A := cartanSl2) (d := 1) (q := ratParam k) () ())
  rw [map_mul, map_smul, map_mul] at h
  exact h

private theorem forms_K_mul_F : (((UqAt.gen cartanSl2 1 (ratParam k) (.K ()))) * (UqAt.gen cartanSl2 1 (ratParam k) (.F ())) : Uqsl2 (ratParam k)) =
    (((ratParam k ^ (1 : Unit → ℕ) ()) ^ (-cartanSl2 () ()) : (RatFunc k)ˣ) : RatFunc k) •
      (((UqAt.gen cartanSl2 1 (ratParam k) (.F ()))) * (UqAt.gen cartanSl2 1 (ratParam k) (.K ()))) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (QuantumGroup.UqAt.Rel.K_F (k := RatFunc k) (A := cartanSl2) (d := 1) (q := ratParam k) () ())
  rw [map_mul, map_smul, map_mul] at h
  exact h

private theorem forms_E_F : ((ratParam k : RatFunc k) - ((ratParam k)⁻¹ : (RatFunc k)ˣ)) •
    (((UqAt.gen cartanSl2 1 (ratParam k) (.E ()))) * ((UqAt.gen cartanSl2 1 (ratParam k) (.F ()))) - ((UqAt.gen cartanSl2 1 (ratParam k) (.F ()))) * (UqAt.gen cartanSl2 1 (ratParam k) (.E ())) : Uqsl2 (ratParam k)) =
      ((UqAt.gen cartanSl2 1 (ratParam k) (.K ()))) - (UqAt.gen cartanSl2 1 (ratParam k) (.Kinv ())) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (QuantumGroup.UqAt.Rel.E_F (k := RatFunc k) (A := cartanSl2) (d := 1) (q := ratParam k) ())
  rw [map_smul, map_sub, map_sub, map_mul, map_mul] at h
  simp only [Pi.one_apply, pow_one] at h
  exact h

variable (k) in
/-- The generator map `E ↦ E`, `F ↦ F`, `K_μ ↦ K^{μ 0}` into `U_q(sl₂)` (Forms). -/
private def toFormsGen : Generator (Fin 1) (Fin 1) → Uqsl2 (ratParam k)
  | .E _ => UqAt.gen cartanSl2 1 (ratParam k) (.E ())
  | .F _ => UqAt.gen cartanSl2 1 (ratParam k) (.F ())
  | .K μ => ↑(formsK k ^ μ 0)

private theorem ratParam_sub_inv_ne_zero :
    ((ratParam k : RatFunc k) - ((ratParam k)⁻¹ : (RatFunc k)ˣ)) ≠ 0 := by
  intro h
  have h' := sub_eq_zero.1 h
  simp only [ratParam, Units.val_inv_eq_inv_val, Units.val_mk0] at h'
  exact X_inv_ne_X h'.symm

variable (k) in
/-- `U_q` with Gram matrix `(2)` to `U_q(sl₂)` (Forms). -/
private def toForms : UqRoot k gramSl2 →ₐ[RatFunc k] Uqsl2 (ratParam k) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (toFormsGen k), by
    intro x y h
    cases h with
    | K_zero => simp [toFormsGen]
    | K_add μ ν => simp [toFormsGen, zpow_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, toFormsGen]
      rw [zpow_mul_of_mul_eq_smul (formsK k) _ _ forms_K_mul_E]
      congr 2
      simp only [Matrix.vecMul, dotProduct, gramSl2, Finset.univ_unique, Finset.sum_singleton,
        Matrix.of_apply, Pi.one_apply, pow_one, cartanSl2, ← zpow_mul]
      ring_nf
      rfl
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, toFormsGen]
      rw [zpow_mul_of_mul_eq_smul (formsK k) _ _ forms_K_mul_F]
      congr 2
      simp only [Matrix.vecMul, dotProduct, gramSl2, Finset.univ_unique, Finset.sum_singleton,
        Matrix.of_apply, Pi.one_apply, pow_one, cartanSl2, zpow_neg, inv_zpow, ← zpow_mul]
      ring_nf
      rfl
    | E_F i j =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, if_true, toFormsGen]
      have h2 : gramSl2 0 0 / 2 = 1 := by simp [gramSl2]
      have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0) = 1 := rfl
      rw [h2, Pi.neg_apply, h1, zpow_one, zpow_neg, zpow_one, zpow_neg, zpow_one]
      rw [show (↑(formsK k) - ↑(formsK k)⁻¹ : Uqsl2 (ratParam k)) = ((UqAt.gen cartanSl2 1 (ratParam k) (.K ()))) - (UqAt.gen cartanSl2 1 (ratParam k) (.Kinv ()))
        from rfl, ← forms_E_F, smul_smul, inv_mul_cancel₀ ratParam_sub_inv_ne_zero, one_smul]
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

/-- The generator map `E ↦ E_0`, `F ↦ F_0`, `K^{±1} ↦ K_{±α}` into `U_q` with Gram `(2)`. -/
private def ofFormsGen : Gen Unit → UqRoot k gramSl2
  | .E _ => E 0
  | .F _ => F 0
  | .K _ => K fun _ => 1
  | .Kinv _ => K (-fun _ => 1)

variable (k) in
/-- `U_q(sl₂)` (Forms) to `U_q` with Gram matrix `(2)`. -/
private def ofForms : Uqsl2 (ratParam k) →ₐ[RatFunc k] UqRoot k gramSl2 :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) ofFormsGen, by
    intro x y h
    have hC : ((1 : Matrix (Fin 1) (Fin 1) ℤ) 0) = fun _ => 1 := by
      funext j
      fin_cases j
      rfl
    cases h with
    | K_Kinv i => simpa [ofFormsGen] using K_mul_K_neg (k := k) (fun _ : Fin 1 => 1)
    | Kinv_K i => simpa [ofFormsGen] using K_neg_mul_K (k := k) (fun _ : Fin 1 => 1)
    | K_K i j => rfl
    | K_E i j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, ofFormsGen]
      rw [K_mul_E]
      congr 2
      simp [Matrix.vecMul, dotProduct, gramSl2]
    | K_F i j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, ofFormsGen]
      rw [K_mul_F]
      congr 2
      simp [Matrix.vecMul, dotProduct, gramSl2]
    | E_F i =>
      simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, ofFormsGen]
      have h2 : gramSl2 0 0 / 2 = 1 := by simp [gramSl2]
      rw [E_mul_F_sub_F_mul_E, hC, smul_smul, h2, zpow_one, zpow_neg, zpow_one]
      simp only [Pi.one_apply, pow_one]
      rw [mul_inv_cancel₀ ratParam_sub_inv_ne_zero, one_smul]
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

private theorem toForms_gen (g : Generator (Fin 1) (Fin 1)) :
    toForms k (RingQuot.mkAlgHom (RatFunc k) _ (FreeAlgebra.ι (RatFunc k) g)) = toFormsGen k g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

private theorem ofForms_gen (g : Gen Unit) :
    ofForms k (RingQuot.mkAlgHom (RatFunc k) _ (FreeAlgebra.ι (RatFunc k) g)) = ofFormsGen g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Test (`g = sl₂`): `U_q` with Gram matrix `(2)` is `U_q(sl₂)` of EGNO Definition 5.6.1
(`QuantumGroup.Uqsl2` at `q = v`, index `Fin 1` against `Unit`), by `E ↦ E`, `F ↦ F`,
`K_α ↦ K`.
Checks: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem uq_sl2_algEquiv_uqsl2 : ∃ e : UqRoot k gramSl2 ≃ₐ[RatFunc k] Uqsl2 (ratParam k),
    e (E 0) = UqAt.gen cartanSl2 1 (ratParam k) (.E ()) ∧
      e (F 0) = UqAt.gen cartanSl2 1 (ratParam k) (.F ()) ∧
      e (K fun _ => 1) = UqAt.gen cartanSl2 1 (ratParam k) (.K ()) := by
  have h1 : toForms k (K fun _ => 1) = UqAt.gen cartanSl2 1 (ratParam k) (.K ()) := by
    rw [toForms_gen]
    simp [toFormsGen, formsK]
  have hto : (toForms k).comp (ofForms k) = AlgHom.id _ _ := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext g
    cases g with
    | E i => exact (congrArg (toForms k) (ofForms_gen _)).trans (toForms_gen _)
    | F i => exact (congrArg (toForms k) (ofForms_gen _)).trans (toForms_gen _)
    | K i => exact (congrArg (toForms k) (ofForms_gen _)).trans h1
    | Kinv i =>
      refine (congrArg (toForms k) (ofForms_gen _)).trans ((toForms_gen _).trans ?_)
      simp [toFormsGen, formsK]
      rfl
  have hunit : Units.map (ofForms k).toRingHom.toMonoidHom (formsK k) =
      Kunits (Multiplicative.ofAdd fun _ => 1) :=
    Units.ext (ofForms_gen (.K ()))
  have hof : (ofForms k).comp (toForms k) = AlgHom.id _ _ := by
    apply algHom_ext
    · intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (congrArg (ofForms k) (toForms_gen _)).trans (ofForms_gen _)
    · intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (congrArg (ofForms k) (toForms_gen _)).trans (ofForms_gen _)
    · intro μ
      refine (congrArg (ofForms k) (toForms_gen _)).trans ?_
      show ofForms k ↑(formsK k ^ μ 0) = K μ
      have hu := congrArg Units.val (map_zpow (Units.map (ofForms k).toRingHom.toMonoidHom)
        (formsK k) (μ 0))
      rw [hunit, ← map_zpow] at hu
      refine hu.trans ?_
      show K (Multiplicative.toAdd (Multiplicative.ofAdd (fun _ : Fin 1 => (1 : ℤ)) ^ μ 0)) = K μ
      rw [toAdd_zpow, toAdd_ofAdd]
      congr 1
      funext j
      fin_cases j
      simp
  refine ⟨AlgEquiv.ofAlgHom (toForms k) (ofForms k) hto hof, toForms_gen _, toForms_gen _, h1⟩

/-- In `U_q(B₂)`: `K_{α₁} E₂ = v^{(α₁,α₂)} E₂ K_{α₁} = v^{-2} E₂ K_{α₁}`.
Checks: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem uq_B2_K_mul_E : (K (Pi.single 0 1) * E 1 : UqRoot k gramB2) =
    (RatFunc.X : RatFunc k) ^ (-2 : ℤ) • (E 1 * K (Pi.single 0 1)) := by
  rw [K_mul_E]
  congr 1
  simp [ratParam, Matrix.vecMul, dotProduct, Fin.sum_univ_two, gramB2]

/-- In `Ŭ_q(B₂)`: `K_{α₁} E₂ = v^{(α₁,α₂)} E₂ K_{α₁} = v^{-2} E₂ K_{α₁}`, `K_{α₁}` written in
fundamental-weight coordinates (`α₁ = 2ϖ₁ - 2ϖ₂`).
Checks: qt-def-simply-connected-quantum-group. -/
theorem uqSimplyConnected_B2_K_mul_E : (K (cartanOfGram gramB2 0) * E 1 :
    UqSimplyConnected k gramB2) =
      (RatFunc.X : RatFunc k) ^ (-2 : ℤ) • (E 1 * K (cartanOfGram gramB2 0)) := by
  rw [K_mul_E]
  congr 1
  simp [ratParam, Matrix.vecMul_diagonal, cartanOfGram, gramB2]

/-- In `Ŭ_q(B₂)`: `K_{α₁} F₂ = v^{2} F₂ K_{α₁}`.
Checks: qt-def-simply-connected-quantum-group. -/
theorem uqSimplyConnected_B2_K_mul_F : (K (cartanOfGram gramB2 0) * F 1 :
    UqSimplyConnected k gramB2) =
      (RatFunc.X : RatFunc k) ^ (2 : ℤ) • (F 1 * K (cartanOfGram gramB2 0)) := by
  rw [K_mul_F]
  congr 1

/-- Over the empty Cartan datum every algebra map out of `U` is determined (`U = ℚ(v)`). -/
private theorem algHom_ext_empty {B : Type*} [Semiring B] [Algebra (RatFunc ℚ) B]
    {f g : DrinfeldJimbo ℚ (0 : Matrix (Fin 0) (Fin 0) ℤ)
      (0 : Matrix (Fin 0) (Fin 0) ℤ) (0 : Matrix (Fin 0) (Fin 0) ℤ) →ₐ[RatFunc ℚ] B} : f = g :=
  algHom_ext (fun i => i.elim0) (fun i => i.elim0) fun μ => by
    obtain rfl : μ = 0 := Subsingleton.elim μ 0
    rw [K_zero_eq_one, map_one, map_one]

/-- Over the empty Cartan datum, `x = ε(x) · 1`. -/
private theorem eq_algebraMap_eps0_empty
    (x : DrinfeldJimbo ℚ (0 : Matrix (Fin 0) (Fin 0) ℤ)
      (0 : Matrix (Fin 0) (Fin 0) ℤ) (0 : Matrix (Fin 0) (Fin 0) ℤ)) :
    x = algebraMap (RatFunc ℚ) _ (eps0 x) :=
  DFunLike.congr_fun
    (algHom_ext_empty (f := AlgHom.id _ _) (g := (Algebra.ofId _ _).comp eps0)) x

/-- The DEGENERATE Hopf structure on the empty Cartan datum (`ι = Fin 0`, `U = ℚ(v)`):
`Δ(x) = x ⊗ 1`, `ε = eps0`, `S = id`.
Checks: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def hopfStructureEmpty : HopfStructure ℚ (0 : Matrix (Fin 0) (Fin 0) ℤ)
      (0 : Matrix (Fin 0) (Fin 0) ℤ) (0 : Matrix (Fin 0) (Fin 0) ℤ) where
  comul := Algebra.TensorProduct.includeLeft
  counit := eps0
  antipode := LinearMap.id
  coassoc := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
      Algebra.TensorProduct.includeLeft_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.assoc_tmul]
  rTensor_counit := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeLeft_apply, LinearMap.rTensor_tmul, TensorProduct.mk_apply]
    conv_rhs => rw [eq_algebraMap_eps0_empty x]
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  lTensor_counit := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeLeft_apply, LinearMap.lTensor_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply, map_one]
  mul_antipode_rTensor := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeLeft_apply, LinearMap.rTensor_tmul, LinearMap.id_apply,
      LinearMap.mul'_apply, mul_one, Algebra.linearMap_apply]
    exact eq_algebraMap_eps0_empty x
  mul_antipode_lTensor := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeLeft_apply, LinearMap.lTensor_tmul, LinearMap.id_apply,
      LinearMap.mul'_apply, mul_one, Algebra.linearMap_apply]
    exact eq_algebraMap_eps0_empty x
  comul_K μ := by
    obtain rfl : μ = 0 := Subsingleton.elim μ 0
    rw [K_zero_eq_one]
    rfl
  comul_E i := i.elim0
  comul_F i := i.elim0
  counit_K μ := (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  counit_E i := i.elim0
  counit_F i := i.elim0

end DrinfeldJimbo

end QuantumGroup

namespace QuantumGroup.PrepWitness

open DrinfeldJimbo

variable {k : Type*} [Field k]

theorem neg_smul_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (r : R) (a b : M) :
    -(r • (a - b)) = r • (b - a) := by
  rw [← smul_neg, neg_sub]

theorem smul_sub_eq_neg_smul_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (r : R)
    (a b : M) : r • (a - b) = (-r) • (b - a) := by
  rw [neg_smul, ← smul_neg, neg_sub]

theorem neg_neg_mul {R : Type*} [Ring R] (a b : R) : -(-a * b) = a * b := by
  rw [neg_mul, neg_neg]

theorem neg_mul_neg_assoc {R : Type*} [Ring R] (a b c : R) : -(a * -(b * c)) = a * b * c := by
  rw [mul_neg, neg_neg, mul_assoc]

theorem mul_neg_eq_neg_mul_mul {R : Type*} [Ring R] (a b c : R) :
    a * -(b * c) = -(a * b * c) := by
  rw [mul_neg, mul_assoc]

theorem neg_smul_mul_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (r : R) (a b c : S) :
    -(r • (a * (b * c))) = r • (-(a * b) * c) := by
  rw [neg_mul, mul_assoc, smul_neg]

theorem neg_mul_neg_sub_neg_mul_neg {R : Type*} [Ring R] (a b : R) :
    -a * -b - -b * -a = a * b - b * a := by
  rw [neg_mul_neg, neg_mul_neg]

theorem neg_mul_eq_smul_mul_neg {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (r : R)
    (x c d : S) (h : x * c = r • (d * x)) : -x * c = r • (d * -x) := by
  rw [neg_mul, h, mul_neg, smul_neg]

theorem neg_mul_mul_add_one_mul {R : Type*} [Ring R] (f a b : R) (h : a * b = 1) :
    -(f * a) * b + 1 * f = 0 := by
  rw [neg_mul, mul_assoc, h, mul_one, one_mul, neg_add_cancel]

theorem mul_one_add_mul_neg {R : Type*} [Ring R] (e a b : R) (h : a * b = 1) :
    e * 1 + a * -(b * e) = 0 := by
  rw [mul_one, mul_neg, ← mul_assoc, h, one_mul, add_neg_cancel]

theorem val_zpow_mul_val_zpow_neg (n : ℤ) :
    (↑((ratParam k) ^ n) : RatFunc k) * ↑((ratParam k) ^ (-n)) = 1 := by
  rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

theorem val_zpow_neg_mul_val_zpow (n : ℤ) :
    (↑((ratParam k) ^ (-n)) : RatFunc k) * ↑((ratParam k) ^ n) = 1 := by
  rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

variable (k) in
/-- `v⁻¹` is transcendental over `k`, like `v`. -/
theorem transcendental_X_inv : Transcendental k ((RatFunc.X : RatFunc k)⁻¹) :=
  fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

variable (k) in
/-- The ring endomorphism `v ↦ v⁻¹` of `k(v)`: the unique extension to the fraction field of the
(injective, by transcendence) evaluation `k[v] → k(v)`, `p ↦ p(v⁻¹)`. -/
def barScalarHom : RatFunc k →+* RatFunc k :=
  IsFractionRing.lift (A := Polynomial k) (K := RatFunc k)
    (g := (Polynomial.aeval ((RatFunc.X : RatFunc k)⁻¹)).toRingHom)
    (transcendental_iff_injective.mp (transcendental_X_inv k))

theorem barScalarHom_algebraMap (p : Polynomial k) :
    barScalarHom k (algebraMap (Polynomial k) (RatFunc k) p) =
      Polynomial.aeval ((RatFunc.X : RatFunc k)⁻¹) p := by
  unfold barScalarHom
  exact IsFractionRing.lift_algebraMap _ _

theorem barScalarHom_X : barScalarHom k (RatFunc.X : RatFunc k) = RatFunc.X⁻¹ := by
  have h := barScalarHom_algebraMap (k := k) Polynomial.X
  rwa [RatFunc.algebraMap_X, Polynomial.aeval_X] at h

theorem barScalarHom_C (c : k) : barScalarHom k (RatFunc.C c) = RatFunc.C c := by
  have h : barScalarHom k (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c)) =
      RatFunc.C c := by
    rw [barScalarHom_algebraMap, Polynomial.aeval_C, RatFunc.algebraMap_eq_C]
  rwa [RatFunc.algebraMap_C] at h

theorem barScalarHom_comp :
    (barScalarHom k).comp (barScalarHom k) = RingHom.id (RatFunc k) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
  apply Polynomial.ringHom_ext
  · intro a
    simp [RatFunc.algebraMap_C, barScalarHom_C]
  · simp [RatFunc.algebraMap_X, barScalarHom_X]

theorem barScalarHom_barScalarHom (c : RatFunc k) :
    barScalarHom k (barScalarHom k c) = c :=
  RingHom.congr_fun (barScalarHom_comp (k := k)) c

variable (k) in
/-- The bar involution of the scalars, `v ↦ v⁻¹` fixing `k`, as a ring automorphism of `k(v)`
(its own inverse). -/
def barScalar : RatFunc k ≃+* RatFunc k where
  toFun := barScalarHom k
  invFun := barScalarHom k
  left_inv := barScalarHom_barScalarHom
  right_inv := barScalarHom_barScalarHom
  map_mul' := map_mul (barScalarHom k)
  map_add' := map_add (barScalarHom k)

theorem barScalar_X : barScalar k (RatFunc.X : RatFunc k) = RatFunc.X⁻¹ := barScalarHom_X

theorem barScalar_C (c : k) : barScalar k (RatFunc.C c) = RatFunc.C c := barScalarHom_C c

theorem barScalar_barScalar (c : RatFunc k) : barScalar k (barScalar k c) = c :=
  barScalarHom_barScalarHom c

theorem barScalar_ratParam_zpow (n : ℤ) :
    barScalar k (↑((ratParam k) ^ n) : RatFunc k) = ↑((ratParam k) ^ (-n)) := by
  simp only [Units.val_zpow_eq_zpow_val, ratParam, Units.val_mk0, map_zpow₀, barScalar_X,
    inv_zpow']

theorem barScalar_ratParam_zpow_neg (n : ℤ) :
    barScalar k (↑((ratParam k) ^ (-n)) : RatFunc k) = ↑((ratParam k) ^ n) := by
  rw [barScalar_ratParam_zpow, neg_neg]

theorem barScalar_sub_inv (d : ℤ) :
    barScalar k (((↑((ratParam k) ^ d) : RatFunc k) - ↑((ratParam k) ^ (-d)))⁻¹) =
      -((↑((ratParam k) ^ d) : RatFunc k) - ↑((ratParam k) ^ (-d)))⁻¹ := by
  rw [map_inv₀, map_sub, barScalar_ratParam_zpow, barScalar_ratParam_zpow, neg_neg, ← inv_neg,
    neg_sub]

/-- A copy of the `k(v)`-algebra `U` whose scalar action is twisted by the bar involution:
`c • x = barScalar k c • x`. A `k(v)`-algebra map `U → Twist k U` is a `barScalar`-semilinear
ring map `U → U`. -/
def Twist (k U : Type*) : Type _ := U

instance {U : Type*} [Ring U] : Ring (Twist k U) := inferInstanceAs (Ring U)

instance {U : Type*} [Ring U] [Algebra (RatFunc k) U] : Algebra (RatFunc k) (Twist k U) :=
  RingHom.toAlgebra' (S := Twist k U) ((algebraMap (RatFunc k) U).comp (barScalar k).toRingHom)
    fun c x => Algebra.commutes (R := RatFunc k) (A := U) (barScalar k c) x

namespace Twist

variable {U : Type*} [Ring U] [Algebra (RatFunc k) U]

/-- The underlying element of `U`. -/
def val (x : Twist k U) : U := x

/-- An element of `U`, read in `Twist k U`. -/
def ofU (x : U) : Twist k U := x

theorem val_ofU (x : U) : (ofU (k := k) x).val = x := rfl

theorem ext_val {x y : Twist k U} (h : x.val = y.val) : x = y := h

theorem val_mul (x y : Twist k U) : (x * y).val = x.val * y.val := rfl

theorem val_sub (x y : Twist k U) : (x - y).val = x.val - y.val := rfl

theorem val_one : (1 : Twist k U).val = 1 := rfl

theorem val_smul (c : RatFunc k) (x : Twist k U) : (c • x).val = barScalar k c • x.val := by
  show algebraMap (RatFunc k) U (barScalar k c) * x.val = _
  exact (Algebra.smul_def _ _).symm

end Twist

section Relations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

theorem K_mul_K (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo k A P C) = K (μ + ν) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_add (k := k) (A := A) (P := P) (C := C) μ ν)
  rw [map_mul] at h
  exact h

theorem K_zero_eq_one : (K 0 : DrinfeldJimbo k A P C) = 1 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_zero (k := k) (A := A) (P := P) (C := C))
  rw [map_one] at h
  exact h

theorem K_mul_K_neg (μ : ι → ℤ) : (K μ * K (-μ) : DrinfeldJimbo k A P C) = 1 := by
  rw [K_mul_K, add_neg_cancel, K_zero_eq_one]

theorem K_neg_mul_K (μ : ι → ℤ) : (K (-μ) * K μ : DrinfeldJimbo k A P C) = 1 := by
  rw [K_mul_K, neg_add_cancel, K_zero_eq_one]

theorem K_mul_K_comm (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo k A P C) = K ν * K μ := by
  rw [K_mul_K, K_mul_K, add_comm]

theorem K_mul_E (μ : ι → ℤ) (i : ι) : (K μ * E i : DrinfeldJimbo k A P C) =
    (↑((ratParam k) ^ (μ ᵥ* P) i) : RatFunc k) • (E i * K μ) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_E (k := k) (A := A) (P := P) (C := C) μ i)
  simp only [map_mul, map_smul] at h
  exact h

theorem K_mul_F (μ : ι → ℤ) (i : ι) : (K μ * F i : DrinfeldJimbo k A P C) =
    (↑((ratParam k) ^ (-(μ ᵥ* P) i)) : RatFunc k) • (F i * K μ) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_F (k := k) (A := A) (P := P) (C := C) μ i)
  simp only [map_mul, map_smul] at h
  exact h

/-- Generator extensionality for algebra maps out of the presented algebra. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra (RatFunc k) B]
    {f g : DrinfeldJimbo k A P C →ₐ[RatFunc k] B} (hE : ∀ i, f (E i) = g (E i))
    (hF : ∀ i, f (F i) = g (F i)) (hK : ∀ μ, f (K μ) = g (K μ)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  cases x with
  | E i => exact hE i
  | F i => exact hF i
  | K μ => exact hK μ

/-- `[E_i, F_i] = (K_{α_i} - K_{α_i}⁻¹)/(v_i - v_i⁻¹)`, with the scalar written out. -/
theorem E_mul_F_sub_F_mul_E (i : ι) : (E i * F i - F i * E i : DrinfeldJimbo k A P C) =
    ((↑((ratParam k) ^ (A i i / 2)) : RatFunc k) - ↑((ratParam k) ^ (-(A i i / 2))))⁻¹ • (K (C i) - K (-C i)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.E_F (k := k) (A := A) (P := P) (C := C) i i)
  simpa only [map_sub, map_mul, map_smul, if_true] using h

theorem E_mul_F_sub_of_ne (i j : ι) (h : i ≠ j) :
    (E i * F j - F j * E i : DrinfeldJimbo k A P C) = 0 := by
  have h' := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.E_F (k := k) (A := A) (P := P) (C := C) i j)
  simpa only [map_sub, map_mul, map_zero, if_neg h] using h'

theorem F_mul_E_sub_E_mul_F (i : ι) : (F i * E i - E i * F i : DrinfeldJimbo k A P C) =
    ((↑((ratParam k) ^ (A i i / 2)) : RatFunc k) - ↑((ratParam k) ^ (-(A i i / 2))))⁻¹ • (K (-C i) - K (C i)) :=
  (neg_sub _ _).symm.trans ((congrArg Neg.neg (E_mul_F_sub_F_mul_E i)).trans
    (neg_smul_sub _ _ _))

theorem F_mul_E_sub_of_ne (i j : ι) (h : i ≠ j) :
    (F i * E j - E j * F i : DrinfeldJimbo k A P C) = 0 :=
  (neg_sub _ _).symm.trans ((congrArg Neg.neg (E_mul_F_sub_of_ne j i h.symm)).trans neg_zero)

theorem K_neg_mul_E (μ : ι → ℤ) (i : ι) : (K (-μ) * E i : DrinfeldJimbo k A P C) =
    (↑((ratParam k) ^ (-(μ ᵥ* P) i)) : RatFunc k) • (E i * K (-μ)) := by
  rw [K_mul_E, Matrix.neg_vecMul, Pi.neg_apply]

theorem K_neg_mul_F (μ : ι → ℤ) (i : ι) : (K (-μ) * F i : DrinfeldJimbo k A P C) =
    (↑((ratParam k) ^ (μ ᵥ* P) i) : RatFunc k) • (F i * K (-μ)) := by
  rw [K_mul_F, Matrix.neg_vecMul, Pi.neg_apply, neg_neg]

theorem E_mul_K_neg (μ : ι → ℤ) (i : ι) : (E i * K (-μ) : DrinfeldJimbo k A P C) =
    (↑((ratParam k) ^ (μ ᵥ* P) i) : RatFunc k) • (K (-μ) * E i) := by
  rw [K_neg_mul_E, smul_smul, val_zpow_mul_val_zpow_neg, one_smul]

theorem F_mul_K_neg (μ : ι → ℤ) (i : ι) : (F i * K (-μ) : DrinfeldJimbo k A P C) =
    (↑((ratParam k) ^ (-(μ ᵥ* P) i)) : RatFunc k) • (K (-μ) * F i) := by
  rw [K_neg_mul_F, smul_smul, val_zpow_neg_mul_val_zpow, one_smul]

/-- `K_μ (-F_i K_ν) = v^{-(μ,α_i)} (-F_i K_ν) K_μ`. -/
theorem K_mul_neg_F_mul_K (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(F i * K ν) : DrinfeldJimbo k A P C) =
      (↑((ratParam k) ^ (-(μ ᵥ* P) i)) : RatFunc k) • (-(F i * K ν) * K μ) := by
  have h1 : (K μ * F i : DrinfeldJimbo k A P C) * K ν =
      (↑((ratParam k) ^ (-(μ ᵥ* P) i)) : RatFunc k) • (F i * (K ν * K μ)) := by
    rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_K_comm]
  exact (mul_neg_eq_neg_mul_mul _ _ _).trans ((congrArg Neg.neg h1).trans
    (neg_smul_mul_eq _ _ _ _))

/-- `K_μ (-K_ν E_i) = v^{(μ,α_i)} (-K_ν E_i) K_μ`. -/
theorem K_mul_neg_K_mul_E (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(K ν * E i) : DrinfeldJimbo k A P C) =
      (↑((ratParam k) ^ (μ ᵥ* P) i) : RatFunc k) • (-(K ν * E i) * K μ) := by
  have h1 : (K μ * K ν : DrinfeldJimbo k A P C) * E i =
      (↑((ratParam k) ^ (μ ᵥ* P) i) : RatFunc k) • (K ν * (E i * K μ)) := by
    rw [K_mul_K_comm, mul_assoc, K_mul_E, mul_smul_comm]
  exact (mul_neg_eq_neg_mul_mul _ _ _).trans ((congrArg Neg.neg h1).trans
    (neg_smul_mul_eq _ _ _ _))

theorem F_mul_K_mul_K_neg_mul_E (ν : ι → ℤ) (i : ι) :
    (F i * K ν : DrinfeldJimbo k A P C) * (K (-ν) * E i) = F i * E i := by
  rw [← mul_assoc, mul_assoc (F i), K_mul_K_neg, mul_one]

theorem K_neg_mul_E_mul_F_mul_K (ν : ι → ℤ) (i : ι) :
    (K (-ν) * E i : DrinfeldJimbo k A P C) * (F i * K ν) = E i * F i := by
  rw [K_mul_E, smul_mul_assoc, mul_assoc, ← mul_assoc (K (-ν)), K_mul_F, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc, K_neg_mul_K, mul_one, val_zpow_mul_val_zpow_neg,
    one_smul]

/-- The `[E, F]` check for `ϕ`: `(-F K_ν)(-K_ν⁻¹ E) - (-K_ν⁻¹ E)(-F K_ν) = -[E, F]`. -/
theorem mirror_E_F_aux (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * -(K (-ν) * E i) - -(K (-ν) * E i) * -(F i * K ν) : DrinfeldJimbo k A P C) =
      -(E i * F i - F i * E i) :=
  (neg_mul_neg_sub_neg_mul_neg _ _).trans (by
    rw [F_mul_K_mul_K_neg_mul_E, K_neg_mul_E_mul_F_mul_K]
    exact (neg_sub _ _).symm)

theorem K_neg_mul_smul_one_mul_K (ν : ι → ℤ) (c : RatFunc k) :
    (K (-ν) * (c • (1 : DrinfeldJimbo k A P C)) * K ν) = c • 1 := by
  rw [mul_smul_comm, smul_mul_assoc, mul_one, K_neg_mul_K]

theorem K_neg_mul_K_mul_K (ν μ : ι → ℤ) :
    (K (-ν) * K μ * K ν : DrinfeldJimbo k A P C) = K μ := by
  rw [K_mul_K_comm, mul_assoc, K_neg_mul_K, mul_one]

theorem conj_mul (ν : ι → ℤ) (a b : DrinfeldJimbo k A P C) :
    K (-ν) * a * K ν * (K (-ν) * b * K ν) = K (-ν) * (a * b) * K ν := by
  simp only [mul_assoc]
  rw [← mul_assoc (K ν), K_mul_K_neg, one_mul]

theorem conj_add (ν : ι → ℤ) (a b : DrinfeldJimbo k A P C) :
    K (-ν) * a * K ν + K (-ν) * b * K ν = K (-ν) * (a + b) * K ν := by
  rw [mul_add, add_mul]

theorem K_mul_conj_mul_K_neg (ν : ι → ℤ) (x : DrinfeldJimbo k A P C) :
    K ν * (K (-ν) * x * K ν) * K (-ν) = x := by
  rw [← mul_assoc, ← mul_assoc, K_mul_K_neg, one_mul, mul_assoc, K_mul_K_neg, mul_one]

end Relations

section Chevalley

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

variable (k A P C) in
/-- The generator table of `ω`: `E_i ↦ F_i`, `F_i ↦ E_i`, `K_μ ↦ K_{-μ}`. -/
def chevalleyGen : Generator ι ι → DrinfeldJimbo k A P C
  | .E i => F i
  | .F i => E i
  | .K μ => K (-μ)

variable (k A P C) in
/-- `ω` as an algebra endomorphism of `U`: the table respects every relation, the quantum
Serre relation in the `E_i` going to the one in the `F_i` and conversely. -/
def chevalleyHom : DrinfeldJimbo k A P C →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (chevalleyGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, chevalleyGen, neg_zero, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, chevalleyGen]
      rw [K_mul_K, neg_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, chevalleyGen]
      exact K_neg_mul_F μ i
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, chevalleyGen]
      exact K_neg_mul_E μ i
    | E_F i j =>
      by_cases hij : i = j
      · subst hij
        simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, chevalleyGen,
          neg_neg]
        exact F_mul_E_sub_E_mul_F i
      · simp only [if_neg hij, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply,
          chevalleyGen]
        exact F_mul_E_sub_of_ne i j hij
    | serre_E i j h =>
      have h1 := RingQuot.mkAlgHom_rel (RatFunc k)
        (Rel.serre_F (k := k) (A := A) (P := P) (C := C) i j h)
      simpa only [serre, map_sum, map_smul, map_mul, map_pow, map_zero, FreeAlgebra.lift_ι_apply,
        chevalleyGen] using h1
    | serre_F i j h =>
      have h1 := RingQuot.mkAlgHom_rel (RatFunc k)
        (Rel.serre_E (k := k) (A := A) (P := P) (C := C) i j h)
      simpa only [serre, map_sum, map_smul, map_mul, map_pow, map_zero, FreeAlgebra.lift_ι_apply,
        chevalleyGen] using h1⟩

theorem chevalleyHom_E (i : ι) : chevalleyHom k A P C (E i) = F i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem chevalleyHom_F (i : ι) : chevalleyHom k A P C (F i) = E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem chevalleyHom_K (μ : ι → ℤ) : chevalleyHom k A P C (K μ) = K (-μ) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem chevalleyHom_comp :
    (chevalleyHom k A P C).comp (chevalleyHom k A P C) = AlgHom.id (RatFunc k) _ := by
  apply algHom_ext
  · intro i
    simp [chevalleyHom_E, chevalleyHom_F]
  · intro i
    simp [chevalleyHom_E, chevalleyHom_F]
  · intro μ
    simp [chevalleyHom_K]

variable (k A P C) in
/-- The Chevalley involution `ω` of `U_q(𝔤)` for every Cartan datum `(A, P, C)`: the algebra
automorphism `E_i ↦ F_i`, `F_i ↦ E_i`, `K_μ ↦ K_{-μ}`, its own inverse. -/
def chevalley : ChevalleyInvolution k A P C where
  toAlgEquiv := AlgEquiv.ofAlgHom (chevalleyHom k A P C) (chevalleyHom k A P C)
    chevalleyHom_comp chevalleyHom_comp
  map_E := chevalleyHom_E
  map_F := chevalleyHom_F
  map_K := chevalleyHom_K

end Chevalley

/-- `ω` on `U_q(sl₂)` (Gram matrix `(2)`, torus on the root lattice): `E ↦ F`, `F ↦ E`,
`K ↦ K⁻¹`. Non-degenerate: `U_q(sl₂)` has the faithful-on-generators natural representation
(`uq_sl2_E_ne_zero`), and `ω` swaps the distinct generators `E ≠ F`.
Catalogue: qt-def-chevalley-cartan-involution-of-a-quantum-group. -/
def chevalleySl2_prepWitness : ChevalleyInvolution ℚ gramSl2 gramSl2 1 :=
  chevalley ℚ gramSl2 gramSl2 1

/-- `ω` on `U_q(B₂)` (Gram matrix `gramB2 = [[4, -2], [-2, 2]]`, torus on the root lattice): a
rank-two Chevalley involution, where the quantum Serre relations are not vacuous and are carried
to each other (`E_i ↦ F_i`, `F_i ↦ E_i`, `K_μ ↦ K_{-μ}`; Habiro–Lê §3.2).
Catalogue: qt-def-chevalley-cartan-involution-of-a-quantum-group. -/
def chevalleyB2_prepWitness : ChevalleyInvolution ℚ gramB2 gramB2 1 :=
  chevalley ℚ gramB2 gramB2 1

section Bar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

variable (k A P C) in
/-- The generator table of `ῑ`: `E_i ↦ E_i`, `F_i ↦ F_i`, `K_μ ↦ K_{-μ}`, read in `Twist k U`. -/
def barGen : Generator ι ι → Twist k (DrinfeldJimbo k A P C)
  | .E i => Twist.ofU (E i)
  | .F i => Twist.ofU (F i)
  | .K μ => Twist.ofU (K (-μ))

variable (k A P C) [Subsingleton ι] in
/-- `ῑ` as a `k(v)`-algebra map `U → Twist k U`, i.e. a `v ↦ v⁻¹`-semilinear ring map `U → U`;
at rank one the quantum Serre relations are vacuous. -/
def barAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k] Twist k (DrinfeldJimbo k A P C) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (barGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, barGen, neg_zero]
      apply Twist.ext_val
      rw [Twist.val_ofU, Twist.val_one, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, barGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_ofU]
      rw [K_mul_K, neg_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, barGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (K_neg_mul_E μ i).trans (congrArg (fun r : RatFunc k => r • (E i * K (-μ)))
        (barScalar_ratParam_zpow ((μ ᵥ* P) i)).symm)
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, barGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (K_neg_mul_F μ i).trans (congrArg (fun r : RatFunc k => r • (F i * K (-μ)))
        (barScalar_ratParam_zpow_neg ((μ ᵥ* P) i)).symm)
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, barGen, neg_neg]
      apply Twist.ext_val
      simp only [Twist.val_sub, Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (E_mul_F_sub_F_mul_E i).trans ((smul_sub_eq_neg_smul_sub _ _ _).trans
        (congrArg (fun r : RatFunc k => r • (K (-C i) - K (C i)))
          (barScalar_sub_inv (k := k) (A i i / 2)).symm))
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

variable [Subsingleton ι]

theorem barAlg_E (i : ι) : (barAlg k A P C (E i)).val = E i :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem barAlg_F (i : ι) : (barAlg k A P C (F i)).val = F i :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem barAlg_K (μ : ι → ℤ) : (barAlg k A P C (K μ)).val = K (-μ) :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem barAlg_one : (barAlg k A P C 1).val = 1 := congrArg Twist.val (map_one _)

theorem barAlg_mul (x y : DrinfeldJimbo k A P C) :
    (barAlg k A P C (x * y)).val = (barAlg k A P C x).val * (barAlg k A P C y).val :=
  congrArg Twist.val (map_mul _ _ _)

theorem barAlg_add (x y : DrinfeldJimbo k A P C) :
    (barAlg k A P C (x + y)).val = (barAlg k A P C x).val + (barAlg k A P C y).val :=
  congrArg Twist.val (map_add _ _ _)

theorem barAlg_smul (c : RatFunc k) (x : DrinfeldJimbo k A P C) :
    (barAlg k A P C (c • x)).val = barScalar k c • (barAlg k A P C x).val :=
  (congrArg Twist.val (map_smul (barAlg k A P C) c x)).trans (Twist.val_smul _ _)

theorem barAlg_barAlg (x : DrinfeldJimbo k A P C) :
    (barAlg k A P C (barAlg k A P C x).val).val = x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) (Rel k A P C) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, barAlg_smul, barAlg_one, barAlg_smul,
      barAlg_one, barScalar_barScalar]
  | grade1 g =>
    cases g with
    | E i =>
      show (barAlg k A P C (barAlg k A P C (E i)).val).val = E i
      rw [barAlg_E, barAlg_E]
    | F i =>
      show (barAlg k A P C (barAlg k A P C (F i)).val).val = F i
      rw [barAlg_F, barAlg_F]
    | K μ =>
      show (barAlg k A P C (barAlg k A P C (K μ)).val).val = K μ
      rw [barAlg_K, barAlg_K, neg_neg]
  | mul a b ha hb => rw [map_mul, barAlg_mul, barAlg_mul, ha, hb]
  | add a b ha hb => rw [map_add, barAlg_add, barAlg_add, ha, hb]

end Bar

section CartanAnti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

variable (k A P C) in
/-- The generator table of `τ`, read in `Uᵐᵒᵖ`: `E_i ↦ E_i`, `F_i ↦ F_i`, `K_μ ↦ K_{-μ}`. -/
def tauGen : Generator ι ι → (DrinfeldJimbo k A P C)ᵐᵒᵖ
  | .E i => MulOpposite.op (E i)
  | .F i => MulOpposite.op (F i)
  | .K μ => MulOpposite.op (K (-μ))

variable (k A P C) [Subsingleton ι] in
/-- `τ` as an algebra map `U → Uᵐᵒᵖ` (an anti-homomorphism of `U`); rank one. -/
def tauAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k] (DrinfeldJimbo k A P C)ᵐᵒᵖ :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (tauGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, tauGen, neg_zero, K_zero_eq_one,
        MulOpposite.op_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, tauGen]
      rw [← MulOpposite.op_mul, K_mul_K, neg_add, add_comm]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, tauGen]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      congr 1
      exact E_mul_K_neg μ i
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, tauGen]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      congr 1
      exact F_mul_K_neg μ i
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, tauGen, neg_neg]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_sub,
        ← MulOpposite.op_smul]
      congr 1
      exact F_mul_E_sub_E_mul_F i
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

variable [Subsingleton ι]

theorem tauAlg_E (i : ι) : tauAlg k A P C (E i) = MulOpposite.op (E i) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem tauAlg_F (i : ι) : tauAlg k A P C (F i) = MulOpposite.op (F i) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem tauAlg_K (μ : ι → ℤ) : tauAlg k A P C (K μ) = MulOpposite.op (K (-μ)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

variable (k A P C) in
/-- The inverse of `τ`: `op x ↦ (τ x).unop`, an algebra map `Uᵐᵒᵖ → U`. -/
def tauInv : (DrinfeldJimbo k A P C)ᵐᵒᵖ →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
  ((AlgEquiv.opOp (RatFunc k) (DrinfeldJimbo k A P C)).symm.toAlgHom.comp
    (AlgHom.op (tauAlg k A P C)))

theorem tauInv_comp_tauAlg :
    (tauInv k A P C).comp (tauAlg k A P C) = AlgHom.id (RatFunc k) _ := by
  apply algHom_ext
  · intro i
    show (tauAlg k A P C (tauAlg k A P C (E i)).unop).unop = E i
    rw [tauAlg_E, MulOpposite.unop_op, tauAlg_E, MulOpposite.unop_op]
  · intro i
    show (tauAlg k A P C (tauAlg k A P C (F i)).unop).unop = F i
    rw [tauAlg_F, MulOpposite.unop_op, tauAlg_F, MulOpposite.unop_op]
  · intro μ
    show (tauAlg k A P C (tauAlg k A P C (K μ)).unop).unop = K μ
    rw [tauAlg_K, MulOpposite.unop_op, tauAlg_K, MulOpposite.unop_op, neg_neg]

theorem tauAlg_comp_tauInv :
    (tauAlg k A P C).comp (tauInv k A P C) = AlgHom.id (RatFunc k) _ := by
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective y
  have h := DFunLike.congr_fun (tauInv_comp_tauAlg (k := k) (A := A) (P := P) (C := C)) x
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at h ⊢
  exact MulOpposite.unop_injective h

variable (k A P C) in
/-- The anti-automorphism `τ` of `U_q(𝔤)` at rank one: `k(v)`-linear, `E_i ↦ E_i`, `F_i ↦ F_i`,
`K_μ ↦ K_{-μ}`, reversing products (an algebra isomorphism `U ≃ Uᵐᵒᵖ`). -/
def cartanAnti : CartanAntiAutomorphism k A P C where
  toAlgEquiv := AlgEquiv.ofAlgHom (tauAlg k A P C) (tauInv k A P C) tauAlg_comp_tauInv
    tauInv_comp_tauAlg
  map_E := tauAlg_E
  map_F := tauAlg_F
  map_K := tauAlg_K

end CartanAnti

/-- `τ` on `U_q(sl₂)` (Gram matrix `(2)`): Jantzen's anti-automorphism `E ↦ E`, `F ↦ F`,
`K ↦ K⁻¹`, reversing products (`τ(E F) = F E ≠ E F`, since `[E, F] ≠ 0` in `U_q(sl₂)`).
Catalogue: qt-def-cartan-anti-automorphism-of-a-quantum-group. -/
def tauSl2_prepWitness : CartanAntiAutomorphism ℚ gramSl2 gramSl2 1 :=
  cartanAnti ℚ gramSl2 gramSl2 1

section Mirror

variable {A P C : Matrix (Fin 1) (Fin 1) ℤ}

variable (k A P C) in
/-- The generator table of `ϕ`: `E_i ↦ -F_i K_{α_i}`, `F_i ↦ -K_{α_i}⁻¹ E_i`, `K_μ ↦ K_μ`, read
in `Twist k U`. -/
def mirrorGen : Generator (Fin 1) (Fin 1) → Twist k (DrinfeldJimbo k A P C)
  | .E i => Twist.ofU (-(F i * K (C i)))
  | .F i => Twist.ofU (-(K (-C i) * E i))
  | .K μ => Twist.ofU (K μ)

variable (k A P C) in
/-- `ϕ` as a `k(v)`-algebra map `U → Twist k U`, i.e. a `v ↦ v⁻¹`-semilinear ring map `U → U`. -/
def mirrorAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k] Twist k (DrinfeldJimbo k A P C) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (mirrorGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, mirrorGen]
      apply Twist.ext_val
      rw [Twist.val_ofU, Twist.val_one, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, mirrorGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_ofU]
      exact K_mul_K μ ν
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, mirrorGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (K_mul_neg_F_mul_K μ (C i) i).trans
        (congrArg (fun r : RatFunc k => r • (-(F i * K (C i)) * K μ))
          (barScalar_ratParam_zpow ((μ ᵥ* P) i)).symm)
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, mirrorGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (K_mul_neg_K_mul_E μ (-C i) i).trans
        (congrArg (fun r : RatFunc k => r • (-(K (-C i) * E i) * K μ))
          (barScalar_ratParam_zpow_neg ((μ ᵥ* P) i)).symm)
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, mirrorGen]
      apply Twist.ext_val
      simp only [Twist.val_sub, Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (mirror_E_F_aux (C i) i).trans ((congrArg Neg.neg (E_mul_F_sub_F_mul_E i)).trans
        ((neg_smul _ _).symm.trans (congrArg (fun r : RatFunc k => r • (K (C i) - K (-C i)))
          (barScalar_sub_inv (k := k) (A i i / 2)).symm)))
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

theorem mirrorAlg_E (i : Fin 1) : (mirrorAlg k A P C (E i)).val = -(F i * K (C i)) :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem mirrorAlg_F (i : Fin 1) : (mirrorAlg k A P C (F i)).val = -(K (-C i) * E i) :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem mirrorAlg_K (μ : Fin 1 → ℤ) : (mirrorAlg k A P C (K μ)).val = K μ :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem mirrorAlg_one : (mirrorAlg k A P C 1).val = 1 := congrArg Twist.val (map_one _)

theorem mirrorAlg_mul (x y : DrinfeldJimbo k A P C) :
    (mirrorAlg k A P C (x * y)).val = (mirrorAlg k A P C x).val * (mirrorAlg k A P C y).val :=
  congrArg Twist.val (map_mul _ _ _)

theorem mirrorAlg_add (x y : DrinfeldJimbo k A P C) :
    (mirrorAlg k A P C (x + y)).val = (mirrorAlg k A P C x).val + (mirrorAlg k A P C y).val :=
  congrArg Twist.val (map_add _ _ _)

theorem mirrorAlg_neg (x : DrinfeldJimbo k A P C) :
    (mirrorAlg k A P C (-x)).val = -(mirrorAlg k A P C x).val :=
  congrArg Twist.val (map_neg _ _)

theorem mirrorAlg_smul (c : RatFunc k) (x : DrinfeldJimbo k A P C) :
    (mirrorAlg k A P C (c • x)).val = barScalar k c • (mirrorAlg k A P C x).val :=
  (congrArg Twist.val (map_smul (mirrorAlg k A P C) c x)).trans (Twist.val_smul _ _)

/-- Habiro–Lê (57) at rank one: `ϕ² = Ad(K_{-α})`, `ϕ²(x) = K_{-α} x K_α`. -/
theorem mirrorAlg_mirrorAlg (x : DrinfeldJimbo k A P C) :
    (mirrorAlg k A P C (mirrorAlg k A P C x).val).val = K (-C 0) * x * K (C 0) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) (Rel k A P C) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mirrorAlg_smul, mirrorAlg_one,
      mirrorAlg_smul, mirrorAlg_one, barScalar_barScalar]
    exact (K_neg_mul_smul_one_mul_K _ _).symm
  | grade1 g =>
    cases g with
    | E i =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      show (mirrorAlg k A P C (mirrorAlg k A P C (E 0)).val).val = K (-C 0) * E 0 * K (C 0)
      rw [mirrorAlg_E, mirrorAlg_neg, mirrorAlg_mul, mirrorAlg_F, mirrorAlg_K]
      exact neg_neg_mul _ _
    | F i =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      show (mirrorAlg k A P C (mirrorAlg k A P C (F 0)).val).val = K (-C 0) * F 0 * K (C 0)
      rw [mirrorAlg_F, mirrorAlg_neg, mirrorAlg_mul, mirrorAlg_K, mirrorAlg_E]
      exact neg_mul_neg_assoc _ _ _
    | K μ =>
      show (mirrorAlg k A P C (mirrorAlg k A P C (K μ)).val).val = K (-C 0) * K μ * K (C 0)
      rw [mirrorAlg_K, mirrorAlg_K]
      exact (K_neg_mul_K_mul_K _ _).symm
  | mul a b ha hb =>
    rw [map_mul, mirrorAlg_mul, mirrorAlg_mul, ha, hb]
    exact conj_mul _ _ _
  | add a b ha hb =>
    rw [map_add, mirrorAlg_add, mirrorAlg_add, ha, hb]
    exact conj_add _ _ _

variable (k A P C) in
/-- The mirror automorphism `ϕ` of `U_q(sl₂)` (rank one, any Gram matrix and torus data on
`Fin 1`): the ring automorphism `E ↦ -F K_α`, `F ↦ -K_α⁻¹ E`, `K_μ ↦ K_μ`, semilinear over
`v ↦ v⁻¹`; its inverse is `x ↦ K_α ϕ(x) K_α⁻¹`, since `ϕ² = Ad(K_{-α})` (Habiro–Lê (57)). -/
def mirror : MirrorAutomorphism k A P C where
  toFun x := (mirrorAlg k A P C x).val
  invFun x := K (C 0) * (mirrorAlg k A P C x).val * K (-C 0)
  left_inv x := by
    show K (C 0) * (mirrorAlg k A P C (mirrorAlg k A P C x).val).val * K (-C 0) = x
    rw [mirrorAlg_mirrorAlg]
    exact K_mul_conj_mul_K_neg _ _
  right_inv x := by
    show (mirrorAlg k A P C (K (C 0) * (mirrorAlg k A P C x).val * K (-C 0))).val = x
    rw [mirrorAlg_mul, mirrorAlg_mul, mirrorAlg_K, mirrorAlg_K, mirrorAlg_mirrorAlg]
    exact K_mul_conj_mul_K_neg _ _
  map_mul' := mirrorAlg_mul
  map_add' := mirrorAlg_add
  scalarMap := barScalar k
  scalarMap_C := barScalar_C
  scalarMap_X := barScalar_X
  map_smul' := mirrorAlg_smul
  map_E := mirrorAlg_E
  map_F := mirrorAlg_F
  map_K := mirrorAlg_K

end Mirror

/-- `ϕ` on `U_q(sl₂)` (Gram matrix `(2)`): `E ↦ -F K`, `F ↦ -K⁻¹ E`, `K ↦ K`, `v ↦ v⁻¹`
(Habiro–Lê §3.2, the standard model of the notion). Non-degenerate: it exchanges the positive and
negative parts and is semilinear over the non-identity `v ↦ v⁻¹`.
Catalogue: qt-def-the-mirror-automorphism. -/
def mirrorSl2_prepWitness : MirrorAutomorphism ℚ gramSl2 gramSl2 1 := mirror ℚ gramSl2 gramSl2 1

section Hopf

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

variable (k A P C) in
/-- The counit `ε`: `E_i, F_i ↦ 0`, `K_μ ↦ 1`, for every Cartan datum. -/
def counitAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k] RatFunc k :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (fun g =>
    match g with
    | Generator.E _ => 0
    | Generator.F _ => 0
    | Generator.K _ => 1), by
      intro a b h
      induction h with
      | _ => simp [serre, map_sum, map_smul, map_mul, map_pow, apply_ite]⟩

theorem counitAlg_E (i : ι) : counitAlg k A P C (E i) = 0 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem counitAlg_F (i : ι) : counitAlg k A P C (F i) = 0 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem counitAlg_K (μ : ι → ℤ) : counitAlg k A P C (K μ) = 1 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

variable (k A P C) in
/-- The generator table of `Δ`: `E_i ↦ E_i ⊗ 1 + K_{α_i} ⊗ E_i`,
`F_i ↦ F_i ⊗ K_{α_i}⁻¹ + 1 ⊗ F_i`, `K_μ ↦ K_μ ⊗ K_μ`. -/
def comulGen : Generator ι ι → DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C
  | .E i => E i ⊗ₜ 1 + K (C i) ⊗ₜ E i
  | .F i => F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i
  | .K μ => K μ ⊗ₜ K μ

theorem comul_K_E (μ : ι → ℤ) (i : ι) :
    ((K μ ⊗ₜ K μ) * (E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
    (↑((ratParam k) ^ (μ ᵥ* P) i) : RatFunc k) • ((E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) * (K μ ⊗ₜ K μ)) := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, K_mul_E,
    smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, K_mul_K_comm μ (C i)]

theorem comul_K_F (μ : ι → ℤ) (i : ι) :
    ((K μ ⊗ₜ K μ) * (F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
    (↑((ratParam k) ^ (-(μ ᵥ* P) i)) : RatFunc k) •
      ((F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) * (K μ ⊗ₜ K μ)) := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, K_mul_F,
    smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, K_mul_K_comm μ (-C i)]

/-- The cross terms of `[Δ E_i, Δ F_i]` cancel: `K_α F ⊗ E K_α⁻¹ = F K_α ⊗ K_α⁻¹ E`. -/
theorem comul_cross (i : ι) :
    ((K (C i) * F i) ⊗ₜ (E i * K (-C i)) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
    (F i * K (C i)) ⊗ₜ (K (-C i) * E i) := by
  rw [K_mul_F, E_mul_K_neg, TensorProduct.smul_tmul_smul, val_zpow_neg_mul_val_zpow, one_smul]

theorem comul_E_F (i : ι) :
    ((E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) * (F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) -
      (F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) * (E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
    ((↑((ratParam k) ^ (A i i / 2)) : RatFunc k) - ↑((ratParam k) ^ (-(A i i / 2))))⁻¹ •
      (K (C i) ⊗ₜ K (C i) - K (-C i) ⊗ₜ K (-C i)) := by
  have h : ((E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) * (F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) -
      (F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) * (E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
      (E i * F i - F i * E i) ⊗ₜ K (-C i) + K (C i) ⊗ₜ (E i * F i - F i * E i) := by
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, comul_cross]
    abel
  rw [h, E_mul_F_sub_F_mul_E]
  simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, smul_sub]
  abel

variable [Subsingleton ι]

variable (k A P C) in
/-- `Δ` as an algebra map `U → U ⊗ U`; at rank one the quantum Serre relations are vacuous. -/
def comulAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k]
    DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (comulGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, comulGen, K_zero_eq_one,
        Algebra.TensorProduct.one_def]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGen,
        Algebra.TensorProduct.tmul_mul_tmul, K_mul_K]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen]
      exact comul_K_E μ i
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen]
      exact comul_K_F μ i
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen]
      exact comul_E_F i
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

theorem comulAlg_E (i : ι) : comulAlg k A P C (E i) = E i ⊗ₜ 1 + K (C i) ⊗ₜ E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem comulAlg_F (i : ι) : comulAlg k A P C (F i) = F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem comulAlg_K (μ : ι → ℤ) : comulAlg k A P C (K μ) = K μ ⊗ₜ K μ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `S` respects `K_μ E_i = v^{(μ,α_i)} E_i K_μ`, read in `U` with products reversed
(stated for any `ν` in place of `α_i`). -/
theorem antipode_K_E_aux (μ ν : ι → ℤ) (i : ι) :
    (-(K (-ν) * E i) * K (-μ) : DrinfeldJimbo k A P C) =
      (↑((ratParam k) ^ (μ ᵥ* P) i) : RatFunc k) • (K (-μ) * -(K (-ν) * E i)) := by
  apply neg_mul_eq_smul_mul_neg
  rw [mul_assoc, E_mul_K_neg, mul_smul_comm, ← mul_assoc, K_mul_K_comm (-ν) (-μ), mul_assoc]

/-- `S` respects `K_μ F_i = v^{-(μ,α_i)} F_i K_μ`, read in `U` with products reversed. -/
theorem antipode_K_F_aux (μ ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * K (-μ) : DrinfeldJimbo k A P C) =
      (↑((ratParam k) ^ (-(μ ᵥ* P) i)) : RatFunc k) • (K (-μ) * -(F i * K ν)) := by
  apply neg_mul_eq_smul_mul_neg
  rw [← mul_assoc (K (-μ)), K_neg_mul_F, smul_mul_assoc, smul_smul, val_zpow_neg_mul_val_zpow,
    one_smul, mul_assoc, mul_assoc, K_mul_K_comm ν (-μ)]

theorem antipode_E_F_aux (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * -(K (-ν) * E i) - -(K (-ν) * E i) * -(F i * K ν) :
      DrinfeldJimbo k A P C) = F i * E i - E i * F i :=
  (neg_mul_neg_sub_neg_mul_neg _ _).trans (by
    rw [F_mul_K_mul_K_neg_mul_E, K_neg_mul_E_mul_F_mul_K])

variable (k A P C) in
/-- The generator table of `S`, read in `Uᵐᵒᵖ`: `E_i ↦ -K_{α_i}⁻¹ E_i`, `F_i ↦ -F_i K_{α_i}`,
`K_μ ↦ K_{-μ}`. -/
def antipodeGen : Generator ι ι → (DrinfeldJimbo k A P C)ᵐᵒᵖ
  | .E i => MulOpposite.op (-(K (-C i) * E i))
  | .F i => MulOpposite.op (-(F i * K (C i)))
  | .K μ => MulOpposite.op (K (-μ))

variable (k A P C) in
/-- `S` as an algebra map `U → Uᵐᵒᵖ` (an anti-homomorphism of `U`); rank one. -/
def antipodeAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k] (DrinfeldJimbo k A P C)ᵐᵒᵖ :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (antipodeGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, antipodeGen, neg_zero, K_zero_eq_one,
        MulOpposite.op_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, antipodeGen]
      rw [← MulOpposite.op_mul, K_mul_K, neg_add, add_comm]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      exact congrArg MulOpposite.op (antipode_K_E_aux μ (C i) i)
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      exact congrArg MulOpposite.op (antipode_K_F_aux μ (C i) i)
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen,
        neg_neg]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_sub,
        ← MulOpposite.op_smul]
      exact congrArg MulOpposite.op ((antipode_E_F_aux (C i) i).trans (F_mul_E_sub_E_mul_F i))
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

variable (k A P C) in
/-- The antipode `S : U → U`, `k(v)`-linear and anti-multiplicative. -/
def antipodeLin : DrinfeldJimbo k A P C →ₗ[RatFunc k] DrinfeldJimbo k A P C where
  toFun x := (antipodeAlg k A P C x).unop
  map_add' x y := by rw [map_add, MulOpposite.unop_add]
  map_smul' c x := by rw [map_smul, MulOpposite.unop_smul, RingHom.id_apply]

theorem antipodeLin_mul (x y : DrinfeldJimbo k A P C) :
    antipodeLin k A P C (x * y) = antipodeLin k A P C y * antipodeLin k A P C x :=
  congrArg MulOpposite.unop (map_mul (antipodeAlg k A P C) x y)

theorem antipodeLin_one : antipodeLin k A P C 1 = 1 :=
  congrArg MulOpposite.unop (map_one (antipodeAlg k A P C))

theorem antipodeLin_E (i : ι) : antipodeLin k A P C (E i) = -(K (-C i) * E i) :=
  congrArg MulOpposite.unop
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem antipodeLin_F (i : ι) : antipodeLin k A P C (F i) = -(F i * K (C i)) :=
  congrArg MulOpposite.unop
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem antipodeLin_K (μ : ι → ℤ) : antipodeLin k A P C (K μ) = K (-μ) :=
  congrArg MulOpposite.unop
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem coassoc_algHom :
    (Algebra.TensorProduct.assoc (RatFunc k) (RatFunc k) (RatFunc k) (DrinfeldJimbo k A P C)
        (DrinfeldJimbo k A P C) (DrinfeldJimbo k A P C)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulAlg k A P C) (AlgHom.id _ _)).comp (comulAlg k A P C)) =
    (Algebra.TensorProduct.map (AlgHom.id _ _) (comulAlg k A P C)).comp (comulAlg k A P C) := by
  apply algHom_ext
  · intro i
    simp only [AlgHom.comp_apply, comulAlg_E, map_add, Algebra.TensorProduct.map_tmul,
      comulAlg_K, AlgHom.id_apply, map_one, AlgHom.coe_coe,
      Algebra.TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.one_def]
    abel
  · intro i
    simp only [AlgHom.comp_apply, comulAlg_F, map_add, Algebra.TensorProduct.map_tmul,
      comulAlg_K, AlgHom.id_apply, map_one, AlgHom.coe_coe,
      Algebra.TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.one_def]
    abel
  · intro μ
    simp only [AlgHom.comp_apply, comulAlg_K, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgHom.coe_coe, Algebra.TensorProduct.assoc_tmul]
    rfl

theorem rTensor_counit_algHom :
    (Algebra.TensorProduct.map (counitAlg k A P C) (AlgHom.id _ _)).comp (comulAlg k A P C) =
      Algebra.TensorProduct.includeRight := by
  apply algHom_ext
  · intro i
    simp [comulAlg_E, counitAlg_E, counitAlg_K]
  · intro i
    simp [comulAlg_F, counitAlg_F]
  · intro μ
    simp [comulAlg_K, counitAlg_K]

theorem lTensor_counit_algHom :
    (Algebra.TensorProduct.map (AlgHom.id _ _) (counitAlg k A P C)).comp (comulAlg k A P C) =
      Algebra.TensorProduct.includeLeft := by
  apply algHom_ext
  · intro i
    simp [comulAlg_E, counitAlg_E]
  · intro i
    simp [comulAlg_F, counitAlg_F, counitAlg_K]
  · intro μ
    simp [comulAlg_K, counitAlg_K]

/-- `m ∘ (S ⊗ id)` on a product with a pure tensor:
`(S ⊗ id)(t (c ⊗ d)) ↦ S(c) m(S ⊗ id)(t) d`.
-/
theorem mul'_rTensor_mul_tmul (t : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C)
    (c d : DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (t * (c ⊗ₜ d))) =
      antipodeLin k A P C c *
        LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ t) * d := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_mul]
    simp only [mul_assoc]
  | add t u ht hu => simp only [add_mul, mul_add, map_add, ht, hu]

theorem mul'_rTensor_mul_of_eq
    (t u : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) (r : RatFunc k)
    (ht : LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ t) = algebraMap _ _ r) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (t * u)) =
      r • LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    rw [mul'_rTensor_mul_tmul, ht, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  | add u w hu hw => simp only [mul_add, map_add, smul_add, hu, hw]

/-- `m ∘ (id ⊗ S)` on a product with a pure tensor: `(a ⊗ b) u ↦ a m(id ⊗ S)(u) S(b)`. -/
theorem mul'_lTensor_tmul_mul (a b : DrinfeldJimbo k A P C)
    (u : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ ((a ⊗ₜ b) * u)) =
      a * LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ u) *
        antipodeLin k A P C b := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_mul]
    simp only [mul_assoc]
  | add u w hu hw => simp only [add_mul, mul_add, map_add, hu, hw]

theorem mul'_lTensor_mul_of_eq
    (t u : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) (r : RatFunc k)
    (hu : LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ u) = algebraMap _ _ r) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ (t * u)) =
      r • LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [mul'_lTensor_tmul_mul, hu, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  | add t w ht hw => simp only [add_mul, map_add, smul_add, ht, hw]

theorem antipode_E_left (ν : ι → ℤ) (i : ι) :
    (-(K (-ν) * E i) * 1 + K (-ν) * E i : DrinfeldJimbo k A P C) = 0 := by
  rw [mul_one, neg_add_cancel]

theorem antipode_F_left (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * K (-ν) + 1 * F i : DrinfeldJimbo k A P C) = 0 :=
  neg_mul_mul_add_one_mul _ _ _ (K_mul_K_neg ν)

theorem antipode_E_right (ν : ι → ℤ) (i : ι) :
    (E i * 1 + K ν * -(K (-ν) * E i) : DrinfeldJimbo k A P C) = 0 :=
  mul_one_add_mul_neg _ _ _ (K_mul_K_neg ν)

theorem antipode_F_right (ν : ι → ℤ) (i : ι) :
    (F i * K (-(-ν)) + 1 * -(F i * K ν) : DrinfeldJimbo k A P C) = 0 := by
  rw [neg_neg, one_mul, add_neg_cancel]

theorem mul_antipode_rTensor_apply (x : DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (comulAlg k A P C x)) =
      algebraMap _ _ (counitAlg k A P C x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) (Rel k A P C) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, antipodeLin_one]
  | grade1 g =>
    cases g with
    | E i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (comulAlg k A P C (E i)))
        = algebraMap _ _ (counitAlg k A P C (E i))
      rw [comulAlg_E, counitAlg_E, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_E, antipodeLin_K,
        map_zero]
      exact antipode_E_left (C i) i
    | F i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (comulAlg k A P C (F i)))
        = algebraMap _ _ (counitAlg k A P C (F i))
      rw [comulAlg_F, counitAlg_F, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_F, antipodeLin_one,
        map_zero]
      exact antipode_F_left (C i) i
    | K μ =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (comulAlg k A P C (K μ)))
        = algebraMap _ _ (counitAlg k A P C (K μ))
      rw [comulAlg_K, counitAlg_K, LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipodeLin_K,
        K_neg_mul_K, map_one]
  | mul a b ha hb =>
    rw [map_mul, map_mul (comulAlg k A P C), mul'_rTensor_mul_of_eq _ _ _ ha, hb,
      map_mul (counitAlg k A P C), map_mul, Algebra.smul_def]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb, map_add]

theorem mul_antipode_lTensor_apply (x : DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ (comulAlg k A P C x)) =
      algebraMap _ _ (counitAlg k A P C x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) (Rel k A P C) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, antipodeLin_one]
  | grade1 g =>
    cases g with
    | E i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ (comulAlg k A P C (E i)))
        = algebraMap _ _ (counitAlg k A P C (E i))
      rw [comulAlg_E, counitAlg_E, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_E, antipodeLin_one,
        map_zero]
      exact antipode_E_right (C i) i
    | F i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ (comulAlg k A P C (F i)))
        = algebraMap _ _ (counitAlg k A P C (F i))
      rw [comulAlg_F, counitAlg_F, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_F, antipodeLin_K,
        map_zero]
      exact antipode_F_right (C i) i
    | K μ =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ (comulAlg k A P C (K μ)))
        = algebraMap _ _ (counitAlg k A P C (K μ))
      rw [comulAlg_K, counitAlg_K, LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodeLin_K,
        K_mul_K_neg, map_one]
  | mul a b ha hb =>
    rw [map_mul, map_mul (comulAlg k A P C), mul'_lTensor_mul_of_eq _ _ _ hb, ha,
      map_mul (counitAlg k A P C), map_mul, Algebra.smul_def]
    exact Algebra.commutes _ _
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb, map_add]

variable (k A P C) in
/-- The Hopf structure of `U_q(𝔤)` at rank one (any Gram matrix and torus data on a one-point
index type): `Δ(K_μ) = K_μ ⊗ K_μ`, `Δ(E) = E ⊗ 1 + K_α ⊗ E`, `Δ(F) = F ⊗ K_α⁻¹ + 1 ⊗ F`,
`ε(E, F, K_μ) = 0, 0, 1`, `S(E) = -K_α⁻¹ E`, `S(F) = -F K_α`, `S(K_μ) = K_{-μ}`. -/
def hopfRankOne : HopfStructure k A P C where
  comul := comulAlg k A P C
  counit := counitAlg k A P C
  antipode := antipodeLin k A P C
  coassoc := LinearMap.ext fun x => DFunLike.congr_fun coassoc_algHom x
  rTensor_counit := LinearMap.ext fun x => DFunLike.congr_fun rTensor_counit_algHom x
  lTensor_counit := LinearMap.ext fun x => DFunLike.congr_fun lTensor_counit_algHom x
  mul_antipode_rTensor := LinearMap.ext mul_antipode_rTensor_apply
  mul_antipode_lTensor := LinearMap.ext mul_antipode_lTensor_apply
  comul_K := comulAlg_K
  comul_E := comulAlg_E
  comul_F := comulAlg_F
  counit_K := counitAlg_K
  counit_E := counitAlg_E
  counit_F := counitAlg_F

end Hopf

/-- The Hopf algebra `U_q(sl₂)` of Habiro–Lê §3.1.4 (Gram matrix `(2)`, torus on the root
lattice, `K = K_α`, `K E K⁻¹ = v² E`): `Δ(E) = E ⊗ 1 + K ⊗ E`, `Δ(F) = F ⊗ K⁻¹ + 1 ⊗ F`,
`S(E) = -K⁻¹ E`, `S(F) = -F K`, `ε(E) = ε(F) = 0`, `ε(K) = 1` — the standard model.
Non-degenerate: `U_q(sl₂)` is not `ℚ(v)` (`E ≠ 0`, `uq_sl2_E_ne_zero`) and `Δ(E)` is not
primitive-trivial (`Δ(E) ≠ E ⊗ 1`).
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def hopfSl2_prepWitness : HopfStructure ℚ gramSl2 gramSl2 1 := hopfRankOne ℚ gramSl2 gramSl2 1

/-- The presentation of `U_q(sl₂)` is compatible with the standard coproduct. -/
theorem nonempty_hopfStructure_sl2 : Nonempty (HopfStructure ℚ gramSl2 gramSl2 1) :=
  ⟨hopfSl2_prepWitness⟩

end QuantumGroup.PrepWitness

namespace QuantumGroup

namespace DrinfeldJimbo

variable (k : Type*) [Field k]

/-- Test generators for the Serre element of `B₂`: `X₁ = e₁₂` (square zero), `X₂ = e₂₁`.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
def serreTestGen : Fin 2 → Matrix (Fin 2) (Fin 2) (RatFunc k) :=
  ![Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]]]

/-- For `B₂` (`a₁₂ = -1`, `v₁ = v²`) the Serre element at `X₁ = e₁₂`, `X₂ = e₂₁` is
`-[2]_{v²} X₁X₂X₁ = -(v² + v⁻²) e₁₂`: pins the value (middle binomial `[2; 1]_{v²}`), not `0`.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem serre_gramB2_serreTestGen :
    serre k gramB2 (serreTestGen k) 0 1 =
      -((RatFunc.X : RatFunc k) ^ 2 + (RatFunc.X : RatFunc k)⁻¹ ^ 2) • serreTestGen k 0 := by
  have h0 : serreTestGen k 0 ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [serreTestGen, pow_two, Matrix.mul_apply]
  have h1 : serreTestGen k 0 * serreTestGen k 1 * serreTestGen k 0 = serreTestGen k 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [serreTestGen, Matrix.mul_apply]
  have hn : (1 - 2 * gramB2 0 1 / gramB2 0 0).toNat = 2 := by simp [gramB2]
  have hd : gramB2 0 0 / 2 = 2 := by simp [gramB2]
  have hq : qBinomial ((ratParam k ^ (2 : ℤ)) ^ 2) ((2 : ℕ) : ℤ) 1 =
      qBinomialNat ((ratParam k ^ (2 : ℤ)) ^ 2) 2 1 := rfl
  have hb : balancedBinomial (ratParam k ^ (2 : ℤ)) ((2 : ℕ) : ℤ) 1 =
      (RatFunc.X : RatFunc k) ^ 2 + (RatFunc.X : RatFunc k)⁻¹ ^ 2 := by
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    rw [balancedBinomial, hq]
    simp [qBinomialNat, ratParam]
    field_simp
    ring
  rw [serre]
  simp only [hn, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb, h0]
  simp [h1]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ)

end DrinfeldJimbo

/-- The Cartan matrix of the `B₂` Gram matrix `((4, -2), (-2, 2))` is Mathlib's `Matrix.of` of
the entries `2(α_i, α_j)/(α_j, α_j)`: `((2, -2), (-1, 2))`.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem cartanOfGram_gramB2 :
    cartanOfGram DrinfeldJimbo.gramB2 = Matrix.of ![![2, -2], ![-1, 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cartanOfGram, DrinfeldJimbo.gramB2]

end QuantumGroup

namespace QuantumGroup.PrepWitness

/-- The iterate `y ↦ x y + z r^m y x`, `m = 0, 1, …, n-1`, last factor outermost. -/
def adIter {R S : Type*} [CommRing R] [Semiring S] [Algebra R S] (x : S) (r z : R) : ℕ → S → S
  | 0, y => y
  | n + 1, y => x * adIter x r z n y + (z * r ^ n) • (adIter x r z n y * x)

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

/-- The Gaussian binomial in `r`, by `B(m+1, k+1) = B(m, k) + r^{k+1} B(m, k+1)`. -/
def gaussBinom (r : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => gaussBinom r m k + r ^ (k + 1) * gaussBinom r m (k + 1)

theorem gaussBinom_zero_right (r : R) (m : ℕ) : gaussBinom r m 0 = 1 := by
  cases m <;> rfl

theorem gaussBinom_succ_succ (r : R) (m k : ℕ) :
    gaussBinom r (m + 1) (k + 1) = gaussBinom r m k + r ^ (k + 1) * gaussBinom r m (k + 1) := rfl

theorem gaussBinom_eq_zero (r : R) : ∀ m k : ℕ, m < k → gaussBinom r m k = 0
  | 0, _ + 1, _ => rfl
  | m + 1, k + 1, h => by
    rw [gaussBinom_succ_succ, gaussBinom_eq_zero r m k (by omega),
      gaussBinom_eq_zero r m (k + 1) (by omega)]
    ring

theorem gaussBinom_self (r : R) : ∀ m : ℕ, gaussBinom r m m = 1
  | 0 => rfl
  | m + 1 => by
    rw [gaussBinom_succ_succ, gaussBinom_self r m, gaussBinom_eq_zero r m (m + 1) (by omega)]
    ring

/-- The second Pascal rule `B(m+1, k+1) = r^{m-k} B(m, k) + B(m, k+1)`, written with `m = j + k`.
-/
theorem gaussBinom_succ_succ' (r : R) :
    ∀ j k : ℕ, gaussBinom r (j + k + 1) (k + 1) =
      r ^ j * gaussBinom r (j + k) k + gaussBinom r (j + k) (k + 1)
  | 0, k => by
    rw [gaussBinom_succ_succ, Nat.zero_add, gaussBinom_eq_zero r k (k + 1) (by omega)]
    ring
  | j + 1, 0 => by
    have h := gaussBinom_succ_succ' r j 0
    have h' : gaussBinom r (j + 1) 1 = 1 + r * gaussBinom r j 1 := by
      rw [gaussBinom_succ_succ, gaussBinom_zero_right]; ring
    simp only [Nat.add_zero, gaussBinom_zero_right] at h ⊢
    rw [gaussBinom_succ_succ, gaussBinom_zero_right]
    linear_combination r * h - h'
  | j + 1, k + 1 => by
    have h1 : gaussBinom r (j + k + 2) (k + 1) =
        r ^ (j + 1) * gaussBinom r (j + k + 1) k + gaussBinom r (j + k + 1) (k + 1) := by
      have := gaussBinom_succ_succ' r (j + 1) k
      rwa [show j + 1 + k + 1 = j + k + 2 by omega, show j + 1 + k = j + k + 1 by omega] at this
    have h2 : gaussBinom r (j + k + 2) (k + 2) =
        r ^ j * gaussBinom r (j + k + 1) (k + 1) + gaussBinom r (j + k + 1) (k + 2) := by
      have := gaussBinom_succ_succ' r j (k + 1)
      rwa [show j + (k + 1) + 1 = j + k + 2 by omega, show j + (k + 1) = j + k + 1 by omega]
        at this
    have p1 : gaussBinom r (j + k + 2) (k + 1) =
        gaussBinom r (j + k + 1) k + r ^ (k + 1) * gaussBinom r (j + k + 1) (k + 1) :=
      gaussBinom_succ_succ r (j + k + 1) k
    have p2 : gaussBinom r (j + k + 2) (k + 2) =
        gaussBinom r (j + k + 1) (k + 1) + r ^ (k + 2) * gaussBinom r (j + k + 1) (k + 2) :=
      gaussBinom_succ_succ r (j + k + 1) (k + 1)
    have f1 : gaussBinom r (j + k + 3) (k + 2) =
        gaussBinom r (j + k + 2) (k + 1) + r ^ (k + 2) * gaussBinom r (j + k + 2) (k + 2) :=
      gaussBinom_succ_succ r (j + k + 2) (k + 1)
    rw [show j + 1 + (k + 1) + 1 = j + k + 3 by omega, show j + 1 + (k + 1) = j + k + 2 by omega]
    linear_combination f1 + h1 - r ^ (j + 1) * p1 + r ^ (k + 2) * h2 - p2

theorem adIter_succ' (x : S) (r : R) :
    ∀ (n : ℕ) (z : R) (y : S),
      adIter x r z (n + 1) y = adIter x r (z * r) n (x * y + z • (y * x))
  | 0, z, y => by simp [adIter]
  | n + 1, z, y => by
    rw [adIter, adIter_succ' x r n z y, adIter]
    congr 2
    ring

theorem choose_two_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- The q-binomial theorem for left and right multiplication by `x`. -/
theorem adIter_eq_sum (x : S) (r : R) :
    ∀ (n : ℕ) (z : R) (y : S), adIter x r z n y =
      ∑ j ∈ Finset.range (n + 1),
        (z ^ j * r ^ (j.choose 2) * gaussBinom r n j) • (x ^ (n - j) * y * x ^ j)
  | 0, z, y => by simp [adIter, gaussBinom]
  | n + 1, z, y => by
    rw [adIter_succ', adIter_eq_sum x r n]
    have hsplit : ∀ j ∈ Finset.range (n + 1),
        ((z * r) ^ j * r ^ (j.choose 2) * gaussBinom r n j) •
          (x ^ (n - j) * (x * y + z • (y * x)) * x ^ j) =
        ((z * r) ^ j * r ^ (j.choose 2) * gaussBinom r n j) • (x ^ (n + 1 - j) * y * x ^ j) +
        (z ^ (j + 1) * r ^ ((j + 1).choose 2) * gaussBinom r n j) •
          (x ^ (n - j) * y * x ^ (j + 1)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e : n + 1 - j = n - j + 1 := by omega
      rw [e, choose_two_succ, pow_succ x (n - j), mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        smul_add, smul_smul]
      congr 1
      · simp only [mul_assoc]
      · congr 1
        · ring
        · simp only [mul_assoc, pow_succ']
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ' (fun j => ((z * r) ^ j * r ^ (j.choose 2) * gaussBinom r n j) •
        (x ^ (n + 1 - j) * y * x ^ j))]
    simp only [gaussBinom_succ_succ, mul_add, add_smul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun j => (z ^ (j + 1) * r ^ ((j + 1).choose 2) *
        (r ^ (j + 1) * gaussBinom r n (j + 1))) • (x ^ (n + 1 - (j + 1)) * y * x ^ (j + 1))),
      gaussBinom_eq_zero r n (n + 1) (by omega)]
    simp only [Nat.add_sub_add_right, mul_zero, zero_smul, add_zero, pow_zero, mul_one,
      gaussBinom_zero_right, Nat.sub_zero, one_mul]
    have h3 : ∀ j ∈ Finset.range n,
        ((z * r) ^ (j + 1) * r ^ ((j + 1).choose 2) * gaussBinom r n (j + 1)) •
          (x ^ (n - j) * y * x ^ (j + 1)) =
        (z ^ (j + 1) * r ^ ((j + 1).choose 2) * (r ^ (j + 1) * gaussBinom r n (j + 1))) •
          (x ^ (n - j) * y * x ^ (j + 1)) := by
      intro j _
      congr 1
      ring
    rw [Finset.sum_congr rfl h3]
    abel

section Serre

variable {a b c d : S} {r s : R}

theorem mul_mul_of_comm {u w : S} {t : R} (h : u * w = t • (w * u)) (Y : S) :
    u * (w * Y) = t • (w * (u * Y)) := by
  rw [← mul_assoc, h, smul_mul_assoc, mul_assoc]

theorem adIter_left_comm (hba : b * a = r • (a * b)) (hbc : b * c = s • (c * b)) :
    ∀ m : ℕ, b * adIter a r (-s) m c = (s * r ^ m) • (adIter a r (-s) m c * b)
  | 0 => by simpa [adIter] using hbc
  | m + 1 => by
    have ih := adIter_left_comm hba hbc m
    set X := adIter a r (-s) m c
    simp only [adIter]
    rw [mul_add, mul_smul_comm, ← mul_assoc b a X, hba, smul_mul_assoc, mul_assoc, ih,
      ← mul_assoc b X a, ih, smul_mul_assoc, mul_assoc X b a, hba]
    simp only [mul_smul_comm, smul_mul_assoc, add_mul, smul_add, smul_smul, mul_assoc]
    congr 1 <;> congr 1 <;> ring

theorem adIter_right_comm (hba : b * a = r • (a * b)) (hda : d * a = s • (a * d)) :
    ∀ l : ℕ, adIter b r (-s) l d * a = (s * r ^ l) • (a * adIter b r (-s) l d)
  | 0 => by simpa [adIter] using hda
  | l + 1 => by
    have ih := adIter_right_comm hba hda l
    set D := adIter b r (-s) l d
    have e1 : b * (a * D) = r • (a * (b * D)) := mul_mul_of_comm hba D
    have e2 : D * (a * b) = (s * r ^ l) • (a * (D * b)) := by
      rw [← mul_assoc, ih, smul_mul_assoc, mul_assoc]
    show (b * D + (-s * r ^ l) • (D * b)) * a =
      (s * r ^ (l + 1)) • (a * (b * D + (-s * r ^ l) • (D * b)))
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, hba, ih, e1,
      e2, smul_add, smul_smul]
    rw [pow_succ]
    module

/-- The coefficients of `a^k D_{n-k}` in the iterate of `c + d` under `a + b`. -/
def serreCoeff (r s : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    (1 - s ^ 2 * r ^ (2 * n - k)) * serreCoeff r s n k + r ^ (k + 1) * serreCoeff r s n (k + 1)

theorem serreCoeff_zero_right (n : ℕ) : serreCoeff r s n 0 = 1 := by
  cases n <;> rfl

theorem serreCoeff_eq_zero : ∀ n k : ℕ, n < k → serreCoeff r s n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [serreCoeff, serreCoeff_eq_zero n k (by omega), serreCoeff_eq_zero n (k + 1) (by omega)]
    ring

theorem serreCoeff_eq : ∀ n k : ℕ, k ≤ n → serreCoeff r s n k =
    gaussBinom r n k * ∏ j ∈ Finset.range k, (1 - s ^ 2 * r ^ (n - 1 - j))
  | _, 0, _ => by simp [serreCoeff_zero_right, gaussBinom_zero_right]
  | n + 1, k + 1, h => by
    set t := s ^ 2
    have hprod : ∏ j ∈ Finset.range (k + 1), (1 - t * r ^ (n + 1 - 1 - j)) =
        (∏ j ∈ Finset.range k, (1 - t * r ^ (n - 1 - j))) * (1 - t * r ^ n) := by
      rw [Finset.prod_range_succ']
      congr 1
      · exact Finset.prod_congr rfl fun j _ => by congr 3; omega
    rw [serreCoeff, hprod, serreCoeff_eq n k (by omega)]
    set Q := ∏ j ∈ Finset.range k, (1 - t * r ^ (n - 1 - j))
    have f := gaussBinom_succ_succ r n k
    rcases Nat.lt_or_ge k n with hk | hk
    · rw [serreCoeff_eq n (k + 1) (by omega), Finset.prod_range_succ]
      have hP := gaussBinom_succ_succ' r (n - k) k
      rw [show n - k + k = n by omega] at hP
      have e1 : r ^ (2 * n - k) = r ^ n * r ^ (n - k) := by rw [← pow_add]; congr 1; omega
      have e2 : r ^ (k + 1) * r ^ (n - 1 - k) = r ^ n := by rw [← pow_add]; congr 1; omega
      linear_combination (-Q) * f + (t * Q * r ^ n) * hP - (t * gaussBinom r n k * Q) * e1 -
        (t * gaussBinom r n (k + 1) * Q) * e2
    · obtain rfl : k = n := by omega
      rw [serreCoeff_eq_zero k (k + 1) (by omega), gaussBinom_self, gaussBinom_self,
        show 2 * k - k = k by omega]
      ring

theorem mul_pow_of_comm (hba : b * a = r • (a * b)) :
    ∀ k : ℕ, b * a ^ k = r ^ k • (a ^ k * b)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ← mul_assoc, mul_pow_of_comm hba k, smul_mul_assoc, mul_assoc, hba,
      mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ]

theorem adIter_term_step (hba : b * a = r • (a * b)) (hda : d * a = s • (a * d)) (k m : ℕ) :
    (a + b) * (a ^ k * adIter b r (-s) m d) +
      (-s * r ^ (m + k)) • (a ^ k * adIter b r (-s) m d * (a + b)) =
    (1 - s ^ 2 * r ^ (2 * (m + k) - k)) • (a ^ (k + 1) * adIter b r (-s) m d) +
      r ^ k • (a ^ k * adIter b r (-s) (m + 1) d) := by
  have hDa := adIter_right_comm hba hda m
  set D := adIter b r (-s) m d
  have hD : adIter b r (-s) (m + 1) d = b * D + (-s * r ^ m) • (D * b) := rfl
  have ha : a * (a ^ k * D) = a ^ k * (a * D) := by
    rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc]
  have hb : b * (a ^ k * D) = r ^ k • (a ^ k * (b * D)) := by
    rw [← mul_assoc, mul_pow_of_comm hba, smul_mul_assoc, mul_assoc]
  have he : r ^ (2 * (m + k) - k) = r ^ (m + k) * r ^ m := by rw [← pow_add]; congr 1; omega
  have hR : a ^ (k + 1) * D = a ^ k * (a * D) := by rw [pow_succ, mul_assoc]
  rw [hD, he, hR]
  simp only [add_mul, mul_add, mul_assoc, ha, hb, hDa, mul_smul_comm, smul_mul_assoc, smul_add,
    smul_smul]
  rw [pow_add]
  module

theorem adIter_add (hba : b * a = r • (a * b)) (hbc : b * c = s • (c * b))
    (hda : d * a = s • (a * d)) : ∀ n : ℕ, adIter (a + b) r (-s) n (c + d) =
      adIter a r (-s) n c + ∑ k ∈ Finset.range (n + 1),
        serreCoeff r s n k • (a ^ k * adIter b r (-s) (n - k) d)
  | 0 => by simp [adIter, serreCoeff_zero_right]
  | n + 1 => by
    have ih := adIter_add hba hbc hda n
    have hlin : ∀ (X : S) (Y : ℕ → S), (a + b) * (X + ∑ k ∈ Finset.range (n + 1), Y k) +
        (-s * r ^ n) • ((X + ∑ k ∈ Finset.range (n + 1), Y k) * (a + b)) =
        ((a + b) * X + (-s * r ^ n) • (X * (a + b))) + ∑ k ∈ Finset.range (n + 1),
          ((a + b) * Y k + (-s * r ^ n) • (Y k * (a + b))) := by
      intro X Y
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, smul_add, Finset.smul_sum,
        Finset.sum_add_distrib]
      abel
    have hA : (a + b) * adIter a r (-s) n c + (-s * r ^ n) • (adIter a r (-s) n c * (a + b)) =
        adIter a r (-s) (n + 1) c := by
      rw [mul_add, add_mul, smul_add, adIter_left_comm hba hbc n, adIter]
      module
    have key : ∀ k ∈ Finset.range (n + 1),
        (a + b) * (serreCoeff r s n k • (a ^ k * adIter b r (-s) (n - k) d)) +
          (-s * r ^ n) • (serreCoeff r s n k • (a ^ k * adIter b r (-s) (n - k) d) * (a + b)) =
        ((1 - s ^ 2 * r ^ (2 * n - k)) * serreCoeff r s n k) •
            (a ^ (k + 1) * adIter b r (-s) (n + 1 - (k + 1)) d) +
          (r ^ k * serreCoeff r s n k) • (a ^ k * adIter b r (-s) (n + 1 - k) d) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h := adIter_term_step hba hda k (n - k)
      rw [Nat.sub_add_cancel hk'] at h
      rw [Nat.add_sub_add_right, show n + 1 - k = n - k + 1 by omega, mul_smul_comm,
        smul_mul_assoc, smul_comm _ (serreCoeff r s n k), ← smul_add, h, smul_add, smul_smul,
        smul_smul, mul_comm (serreCoeff r s n k) (1 - _), mul_comm (serreCoeff r s n k) (r ^ k)]
    show (a + b) * adIter (a + b) r (-s) n (c + d) +
      (-s * r ^ n) • (adIter (a + b) r (-s) n (c + d) * (a + b)) = _
    rw [ih, hlin, hA, Finset.sum_congr rfl key, Finset.sum_add_distrib,
      Finset.sum_range_succ' _ (n + 1)]
    set g : ℕ → S := fun k =>
      (r ^ k * serreCoeff r s n k) • (a ^ k * adIter b r (-s) (n + 1 - k) d)
    have hg : ∑ k ∈ Finset.range (n + 1), g k =
        ∑ k ∈ Finset.range (n + 1), g (k + 1) + g 0 := by
      have h1 := Finset.sum_range_succ' g (n + 1)
      have h2 := Finset.sum_range_succ g (n + 1)
      have h3 : g (n + 1) = 0 := by simp [g, serreCoeff_eq_zero n (n + 1) (by omega)]
      rw [h3, add_zero] at h2
      rw [← h2, h1]
    rw [hg]
    simp only [g, serreCoeff, add_smul, Finset.sum_add_distrib, serreCoeff_zero_right]
    simp only [pow_zero, mul_one]
    abel

theorem adIter_add_eq (hba : b * a = r • (a * b)) (hbc : b * c = s • (c * b))
    (hda : d * a = s • (a * d)) (N : ℕ) (hN : N ≠ 0 → s ^ 2 * r ^ (N - 1) = 1) :
    adIter (a + b) r (-s) N (c + d) = adIter a r (-s) N c + adIter b r (-s) N d := by
  rw [adIter_add hba hbc hda, Finset.sum_range_succ']
  have hz : ∀ k ∈ Finset.range N,
      serreCoeff r s N (k + 1) • (a ^ (k + 1) * adIter b r (-s) (N - (k + 1)) d) = 0 := by
    intro k hk
    rw [serreCoeff_eq N (k + 1) (by simpa using hk), Finset.prod_range_succ', Nat.sub_zero,
      hN (by simp at hk; omega),
      sub_self, mul_zero, mul_zero, zero_smul]
  rw [Finset.sum_eq_zero hz, zero_add, serreCoeff_zero_right, pow_zero, one_mul, one_smul,
    Nat.sub_zero]

end Serre

end QuantumGroup.PrepWitness

namespace QuantumGroup.PrepWitness

open DrinfeldJimbo
open TensorProduct
open scoped Matrix

variable {k : Type*} [Field k]

section SerreLink

theorem gaussBinom_val {R : Type*} [CommRing R] (q : Rˣ) :
    ∀ m n : ℕ, gaussBinom (q : R) m n = qBinomialNat q m n
  | m, 0 => by cases m <;> rfl
  | 0, _ + 1 => rfl
  | m + 1, n + 1 => by
    rw [gaussBinom_succ_succ, gaussBinom_val q m n, gaussBinom_val q m (n + 1), qBinomialNat,
      Units.val_pow_eq_pow_val]

theorem choose_two_mul_two : ∀ j : ℕ, ((j.choose 2 : ℕ) : ℤ) * 2 = j * (j - 1)
  | 0 => by simp
  | j + 1 => by
    rw [choose_two_succ]
    have := choose_two_mul_two j
    push_cast
    linear_combination this

theorem balanced_coeff {R : Type*} [CommRing R] (p : Rˣ) (N j : ℕ) :
    (-((p ^ (1 - (N : ℤ)) : Rˣ) : R)) ^ j * ((p ^ 2 : Rˣ) : R) ^ (j.choose 2) *
        gaussBinom ((p ^ 2 : Rˣ) : R) N j =
      (-1) ^ j * balancedBinomial p N j := by
  rw [balancedBinomial, gaussBinom_val, neg_pow,
    show qBinomial (p ^ 2) (N : ℤ) j = qBinomialNat (p ^ 2) N j from rfl]
  have h : ((p ^ (1 - (N : ℤ)) : Rˣ) : R) ^ j * ((p ^ 2 : Rˣ) : R) ^ (j.choose 2) =
      ((p ^ (-((j : ℤ) * (N - j))) : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast (p ^ (1 - (N : ℤ))) j, ← zpow_mul,
      ← zpow_natCast (p ^ 2) (j.choose 2),
      ← zpow_natCast p 2, ← zpow_mul, ← zpow_add]
    congr 1
    have := choose_two_mul_two j
    push_cast
    linear_combination this
  rw [mul_assoc ((-1) ^ j), h]
  ring

/-- The number `N_ij = 1 - a_ij` of `X_i` in the quantum Serre element. -/
abbrev serreDeg {ι : Type*} (A : Matrix ι ι ℤ) (i j : ι) : ℕ :=
  (1 - 2 * A i j / A i i).toNat

/-- The quantum Serre element is the iterate `ad_{N-1} ⋯ ad_0 (X_j)`,
`ad_m y = X_i y - v_i^{1-N+2m} y X_i`. -/
theorem serre_eq_adIter {ι : Type*} {B : Type*} [Ring B] [Algebra (RatFunc k) B]
    (A : Matrix ι ι ℤ) (X : ι → B) (i j : ι) :
    serre k A X i j = adIter (X i) (((((ratParam k) ^ (A i i / 2)) ^ 2 : (RatFunc k)ˣ)) : RatFunc k)
      (-(((((ratParam k) ^ (A i i / 2)) ^ (1 - (serreDeg A i j : ℤ)) : (RatFunc k)ˣ)) : RatFunc k))
      (serreDeg A i j) (X j) := by
  rw [adIter_eq_sum]
  simp only [serre]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [balanced_coeff]

theorem map_adIter {R B B' : Type*} [CommRing R] [Semiring B] [Algebra R B] [Semiring B']
    [Algebra R B'] (f : B →ₐ[R] B') (x : B) (r z : R) :
    ∀ (n : ℕ) (y : B), f (adIter x r z n y) = adIter (f x) r z n (f y)
  | 0, y => rfl
  | n + 1, y => by simp only [adIter, map_add, map_mul, map_smul, map_adIter f x r z n y]

end SerreLink

section HopfGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

variable (A P C) in
/-- The conditions on `(A, P, C)` under which `Δ`, `ε`, `S` respect the relations:
`K_{α_i} E_j = v^{m_ij} E_j K_{α_i}` with `m_ij = (C i ᵥ* P) j` symmetric, and, for `i ≠ j`,
`m_ii = 2 d_i` and `m_ij = d_i (1 - N_ij)` (`d_i = A i i / 2`, `N_ij = serreDeg A i j`). -/
structure HopfDatum : Prop where
  symm : ∀ i j, (C i ᵥ* P) j = (C j ᵥ* P) i
  diag : ∀ i j, i ≠ j → (C i ᵥ* P) i = 2 * (A i i / 2)
  off : ∀ i j, i ≠ j → (C i ᵥ* P) j = A i i / 2 * (1 - (serreDeg A i j : ℤ))

theorem serre_E_eq_zero (i j : ι) (h : i ≠ j) :
    serre k A (fun i => (E i : DrinfeldJimbo k A P C)) i j = 0 := by
  have h1 := RingQuot.mkAlgHom_rel (RatFunc k)
    (Rel.serre_E (k := k) (A := A) (P := P) (C := C) i j h)
  simpa only [serre, map_sum, map_smul, map_mul, map_pow, map_zero] using h1

theorem serre_F_eq_zero (i j : ι) (h : i ≠ j) :
    serre k A (fun i => (F i : DrinfeldJimbo k A P C)) i j = 0 := by
  have h1 := RingQuot.mkAlgHom_rel (RatFunc k)
    (Rel.serre_F (k := k) (A := A) (P := P) (C := C) i j h)
  simpa only [serre, map_sum, map_smul, map_mul, map_pow, map_zero] using h1

theorem adIter_K_tmul (μ ν : ι → ℤ) (x y : DrinfeldJimbo k A P C) (r z : RatFunc k) :
    ∀ m : ℕ, adIter ((K μ : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] x) r z m ((K ν : (DrinfeldJimbo k A P C)) ⊗ₜ y) =
      (K ((m : ℤ) • μ + ν) : DrinfeldJimbo k A P C) ⊗ₜ adIter x r z m y
  | 0 => by simp [adIter]
  | m + 1 => by
    rw [adIter, adIter_K_tmul μ ν x y r z m, adIter, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, K_mul_K, K_mul_K, TensorProduct.tmul_add,
      TensorProduct.tmul_smul]
    have e1 : μ + ((m : ℤ) • μ + ν) = ((m + 1 : ℕ) : ℤ) • μ + ν := by
      push_cast; rw [add_smul, one_smul]; abel
    have e2 : (m : ℤ) • μ + ν + μ = ((m + 1 : ℕ) : ℤ) • μ + ν := by
      push_cast; rw [add_smul, one_smul]; abel
    rw [e1, e2]

theorem adIter_tmul_K (μ ν : ι → ℤ) (x y : DrinfeldJimbo k A P C) (r z : RatFunc k) :
    ∀ m : ℕ, adIter (x ⊗ₜ[RatFunc k] (K μ : (DrinfeldJimbo k A P C))) r z m (y ⊗ₜ (K ν : (DrinfeldJimbo k A P C))) =
      adIter x r z m y ⊗ₜ (K ((m : ℤ) • μ + ν) : DrinfeldJimbo k A P C)
  | 0 => by simp [adIter]
  | m + 1 => by
    rw [adIter, adIter_tmul_K μ ν x y r z m, adIter, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, K_mul_K, K_mul_K, TensorProduct.add_tmul,
      ← TensorProduct.smul_tmul']
    have e1 : μ + ((m : ℤ) • μ + ν) = ((m + 1 : ℕ) : ℤ) • μ + ν := by
      push_cast; rw [add_smul, one_smul]; abel
    have e2 : (m : ℤ) • μ + ν + μ = ((m + 1 : ℕ) : ℤ) • μ + ν := by
      push_cast; rw [add_smul, one_smul]; abel
    rw [e1, e2]

theorem adIter_tmul_one (x y : DrinfeldJimbo k A P C) (r z : RatFunc k) (m : ℕ) :
    adIter (x ⊗ₜ[RatFunc k] (1 : (DrinfeldJimbo k A P C))) r z m (y ⊗ₜ 1) = adIter x r z m y ⊗ₜ 1 := by
  have h := map_adIter (Algebra.TensorProduct.includeLeft (R := RatFunc k) (S := RatFunc k)
    (A := DrinfeldJimbo k A P C) (B := DrinfeldJimbo k A P C)) x r z m y
  simpa only [Algebra.TensorProduct.includeLeft_apply] using h.symm

theorem adIter_one_tmul (x y : DrinfeldJimbo k A P C) (r z : RatFunc k) (m : ℕ) :
    adIter ((1 : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] x) r z m (1 ⊗ₜ y) = 1 ⊗ₜ adIter x r z m y := by
  have h := map_adIter (Algebra.TensorProduct.includeRight (R := RatFunc k)
    (A := DrinfeldJimbo k A P C) (B := DrinfeldJimbo k A P C)) x r z m y
  simpa only [Algebra.TensorProduct.includeRight_apply] using h.symm

theorem val_zpow_two_mul (d : ℤ) :
    (↑((ratParam k) ^ (2 * d)) : RatFunc k) = ↑(((ratParam k) ^ d) ^ 2) := by
  congr 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm]
  norm_num

theorem val_zpow_mul' (d e : ℤ) : (↑((ratParam k) ^ (d * e)) : RatFunc k) = ↑(((ratParam k) ^ d) ^ e) := by
  rw [zpow_mul]

theorem serre_scalar (d : ℤ) (N : ℕ) (hN : N ≠ 0) :
    (↑(((ratParam k) ^ d) ^ (1 - (N : ℤ))) : RatFunc k) ^ 2 *
      (↑(((ratParam k) ^ d) ^ 2) : RatFunc k) ^ (N - 1) =
      1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hu : (((ratParam k) ^ d) ^ (1 - ((M + 1 : ℕ) : ℤ))) ^ 2 * (((ratParam k) ^ d) ^ 2) ^ M = 1 := by
    push_cast
    group
  rw [Nat.add_sub_cancel, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, hu, Units.val_one]

theorem comul_serre_E (hD : HopfDatum A P C) (i j : ι) (h : i ≠ j) :
    adIter ((E i : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (1 : (DrinfeldJimbo k A P C)) + (K (C i) : (DrinfeldJimbo k A P C)) ⊗ₜ (E i : (DrinfeldJimbo k A P C)))
      (((((ratParam k) ^ (A i i / 2)) ^ 2 : (RatFunc k)ˣ)) : RatFunc k)
      (-(((((ratParam k) ^ (A i i / 2)) ^ (1 - (serreDeg A i j : ℤ)) : (RatFunc k)ˣ)) : RatFunc k))
      (serreDeg A i j) ((E j : (DrinfeldJimbo k A P C)) ⊗ₜ 1 + (K (C j) : (DrinfeldJimbo k A P C)) ⊗ₜ (E j : (DrinfeldJimbo k A P C))) = 0 := by
  have hr := val_zpow_two_mul (k := k) (A i i / 2)
  have hs := val_zpow_mul' (k := k) (A i i / 2) (1 - (serreDeg A i j : ℤ))
  rw [← hD.diag i j h] at hr
  rw [← hD.off i j h] at hs
  have hs' := hs
  rw [hD.symm] at hs'
  set r : RatFunc k := ↑(((ratParam k) ^ (A i i / 2)) ^ 2)
  set t : RatFunc k := ↑(((ratParam k) ^ (A i i / 2)) ^ (1 - (serreDeg A i j : ℤ)))
  have hba : ((K (C i) : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (E i : (DrinfeldJimbo k A P C))) * ((E i : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (1 : (DrinfeldJimbo k A P C))) =
      r • (((E i : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (1 : (DrinfeldJimbo k A P C))) * ((K (C i) : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (E i : (DrinfeldJimbo k A P C)))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      mul_one, one_mul, hr, TensorProduct.smul_tmul']
  have hbc : ((K (C i) : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (E i : (DrinfeldJimbo k A P C))) * ((E j : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (1 : (DrinfeldJimbo k A P C))) =
      t • (((E j : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (1 : (DrinfeldJimbo k A P C))) * ((K (C i) : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (E i : (DrinfeldJimbo k A P C)))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      mul_one, one_mul, hs, TensorProduct.smul_tmul']
  have hda : ((K (C j) : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (E j : (DrinfeldJimbo k A P C))) * ((E i : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (1 : (DrinfeldJimbo k A P C))) =
      t • (((E i : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (1 : (DrinfeldJimbo k A P C))) * ((K (C j) : (DrinfeldJimbo k A P C)) ⊗ₜ[RatFunc k] (E j : (DrinfeldJimbo k A P C)))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      mul_one, one_mul, hs', TensorProduct.smul_tmul']
  refine (adIter_add_eq (S := DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C)
    (r := r) (s := t) hba hbc hda (serreDeg A i j) (serre_scalar _ _)).trans ?_
  have h0 := serre_E_eq_zero (k := k) (A := A) (P := P) (C := C) i j h
  rw [serre_eq_adIter] at h0
  erw [adIter_tmul_one, adIter_K_tmul, h0, TensorProduct.zero_tmul, zero_add,
    TensorProduct.tmul_zero]

theorem comul_serre_F (hD : HopfDatum A P C) (i j : ι) (h : i ≠ j) :
    adIter ((F i : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (K (-C i) : DrinfeldJimbo k A P C) +
        (1 : DrinfeldJimbo k A P C) ⊗ₜ (F i : DrinfeldJimbo k A P C))
      (((((ratParam k) ^ (A i i / 2)) ^ 2 : (RatFunc k)ˣ)) : RatFunc k)
      (-(((((ratParam k) ^ (A i i / 2)) ^ (1 - (serreDeg A i j : ℤ)) : (RatFunc k)ˣ)) : RatFunc k))
      (serreDeg A i j) ((F j : DrinfeldJimbo k A P C) ⊗ₜ (K (-C j) : DrinfeldJimbo k A P C) +
        (1 : DrinfeldJimbo k A P C) ⊗ₜ (F j : DrinfeldJimbo k A P C)) = 0 := by
  have hr := val_zpow_two_mul (k := k) (A i i / 2)
  have hs := val_zpow_mul' (k := k) (A i i / 2) (1 - (serreDeg A i j : ℤ))
  rw [← hD.diag i j h] at hr
  rw [← hD.off i j h] at hs
  have hs' := hs
  rw [hD.symm] at hs'
  set r : RatFunc k := ↑(((ratParam k) ^ (A i i / 2)) ^ 2)
  set t : RatFunc k := ↑(((ratParam k) ^ (A i i / 2)) ^ (1 - (serreDeg A i j : ℤ)))
  have hba : ((F i : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (K (-C i) : DrinfeldJimbo k A P C)) *
      ((1 : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (F i : DrinfeldJimbo k A P C)) =
      r • (((1 : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (F i : DrinfeldJimbo k A P C)) *
        ((F i : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (K (-C i) : DrinfeldJimbo k A P C))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_neg_mul_F,
      mul_one, one_mul, hr, TensorProduct.tmul_smul]
  have hbc : ((F i : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (K (-C i) : DrinfeldJimbo k A P C)) *
      ((1 : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (F j : DrinfeldJimbo k A P C)) =
      t • (((1 : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (F j : DrinfeldJimbo k A P C)) *
        ((F i : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (K (-C i) : DrinfeldJimbo k A P C))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_neg_mul_F,
      mul_one, one_mul, hs, TensorProduct.tmul_smul]
  have hda : ((F j : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (K (-C j) : DrinfeldJimbo k A P C)) *
      ((1 : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (F i : DrinfeldJimbo k A P C)) =
      t • (((1 : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (F i : DrinfeldJimbo k A P C)) *
        ((F j : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] (K (-C j) : DrinfeldJimbo k A P C))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_neg_mul_F,
      mul_one, one_mul, hs', TensorProduct.tmul_smul]
  rw [add_comm ((F i : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] _),
    add_comm ((F j : DrinfeldJimbo k A P C) ⊗ₜ[RatFunc k] _)]
  refine (adIter_add_eq (S := DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C)
    (r := r) (s := t) hba hbc hda (serreDeg A i j) (serre_scalar _ _)).trans ?_
  have h0 := serre_F_eq_zero (k := k) (A := A) (P := P) (C := C) i j h
  rw [serre_eq_adIter] at h0
  erw [adIter_one_tmul, adIter_tmul_K, h0, TensorProduct.tmul_zero, zero_add,
    TensorProduct.zero_tmul]

theorem comul_E_F_ne (hD : HopfDatum A P C) (i j : ι) (h : i ≠ j) :
    (((E i : DrinfeldJimbo k A P C) ⊗ₜ 1 + K (C i) ⊗ₜ E i) *
      (F j ⊗ₜ K (-C j) + 1 ⊗ₜ F j) -
      (F j ⊗ₜ K (-C j) + 1 ⊗ₜ F j) * (E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) = 0 := by
  have hc : ((K (C i) * F j) ⊗ₜ (E i * K (-C j)) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
      (F j * K (C i)) ⊗ₜ (K (-C j) * E i) := by
    rw [K_mul_F, E_mul_K_neg, TensorProduct.smul_tmul_smul, hD.symm j i,
      val_zpow_neg_mul_val_zpow, one_smul]
  have h2 : (((E i : DrinfeldJimbo k A P C) ⊗ₜ 1 + K (C i) ⊗ₜ E i) *
      (F j ⊗ₜ K (-C j) + 1 ⊗ₜ F j) -
        (F j ⊗ₜ K (-C j) + 1 ⊗ₜ F j) * (E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
      (E i * F j - F j * E i) ⊗ₜ K (-C j) + K (C i) ⊗ₜ (E i * F j - F j * E i) := by
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, hc]
    abel
  rw [h2, E_mul_F_sub_of_ne i j h, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

end HopfGeneral

theorem pow_mul_of_comm' {S : Type*} [Ring S] [Algebra (RatFunc k) S] {x g : S} {c : RatFunc k}
    (h : x * g = c • (g * x)) : ∀ n : ℕ, x ^ n * g = c ^ n • (g * x ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, pow_mul_of_comm' h n, smul_mul_assoc,
      smul_smul, mul_assoc, ← pow_succ, ← pow_succ']

theorem choose_two_add (a : ℕ) : ∀ b : ℕ, (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b
  | 0 => by simp
  | b + 1 => by
    rw [← add_assoc, choose_two_succ, choose_two_add a b, choose_two_succ]
    ring

theorem gaussBinom_symm {R : Type*} [CommRing R] (r : R) :
    ∀ j k : ℕ, gaussBinom r (j + k) k = gaussBinom r (j + k) j
  | 0, k => by rw [Nat.zero_add, gaussBinom_self, gaussBinom_zero_right]
  | j + 1, 0 => by rw [Nat.add_zero, gaussBinom_self, gaussBinom_zero_right]
  | j + 1, k + 1 => by
    have h1 := gaussBinom_symm r (j + 1) k
    have h2 := gaussBinom_symm r j (k + 1)
    have hP := gaussBinom_succ_succ' r (k + 1) j
    rw [show j + 1 + (k + 1) = j + k + 1 + 1 by omega, gaussBinom_succ_succ]
    rw [show j + 1 + k = j + k + 1 by omega] at h1
    rw [show j + (k + 1) = j + k + 1 by omega] at h2
    rw [show k + 1 + j + 1 = j + k + 1 + 1 by omega, show k + 1 + j = j + k + 1 by omega] at hP
    rw [h1, h2, hP]
    ring

theorem balancedBinomial_symm {R : Type*} [CommRing R] (p : Rˣ) (N r : ℕ) (h : r ≤ N) :
    balancedBinomial p N (N - r) = balancedBinomial p N r := by
  rw [balancedBinomial, balancedBinomial, show qBinomial (p ^ 2) (N : ℤ) (N - r) =
    qBinomialNat (p ^ 2) N (N - r) from rfl, show qBinomial (p ^ 2) (N : ℤ) r =
    qBinomialNat (p ^ 2) N r from rfl, ← gaussBinom_val, ← gaussBinom_val]
  obtain ⟨j, rfl⟩ : ∃ j, N = j + r := ⟨N - r, by omega⟩
  rw [Nat.add_sub_cancel, gaussBinom_symm]
  congr 3
  push_cast
  ring

section AntipodeSerre

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

theorem w_pow (i : ι) : ∀ a : ℕ, ((K (-C i) * E i : DrinfeldJimbo k A P C)) ^ a =
    ((↑((ratParam k) ^ (C i ᵥ* P) i) : RatFunc k) ^ (a.choose 2)) • (K (-C i) ^ a * E i ^ a)
  | 0 => by simp
  | a + 1 => by
    rw [pow_succ, w_pow i a, smul_mul_assoc, mul_assoc, ← mul_assoc (E i ^ a),
      pow_mul_of_comm' (E_mul_K_neg (C i) i) a, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← mul_assoc, ← mul_assoc, ← pow_succ, mul_assoc, ← pow_succ, choose_two_succ,
      pow_add (↑((ratParam k) ^ (C i ᵥ* P) i) : RatFunc k)]

theorem w_word (hD : HopfDatum A P C) (i j : ι) (a b : ℕ) :
    ((K (-C i) * E i : DrinfeldJimbo k A P C)) ^ a * (K (-C j) * E j) *
        (K (-C i) * E i) ^ b =
      ((↑((ratParam k) ^ (C i ᵥ* P) i) : RatFunc k) ^ ((a + b).choose 2) *
        (↑((ratParam k) ^ (C i ᵥ* P) j) : RatFunc k) ^ (a + b)) •
        (K (-C i) ^ (a + b) * (K (-C j) * (E i ^ a * (E j * E i ^ b)))) := by
  have hEH : ∀ Y : DrinfeldJimbo k A P C, E i ^ a * (K (-C j) * Y) =
      ((↑((ratParam k) ^ (C i ᵥ* P) j) : RatFunc k) ^ a) • (K (-C j) * (E i ^ a * Y)) := by
    intro Y
    rw [← mul_assoc, pow_mul_of_comm' (E_mul_K_neg (C j) i) a, hD.symm j i, smul_mul_assoc,
      mul_assoc]
  have hEjG : ∀ Y : DrinfeldJimbo k A P C, E j * (K (-C i) ^ b * Y) =
      ((↑((ratParam k) ^ (C i ᵥ* P) j) : RatFunc k) ^ b) • (K (-C i) ^ b * (E j * Y)) := by
    intro Y
    rw [← mul_assoc, mul_pow_of_comm (E_mul_K_neg (C i) j) b, smul_mul_assoc, mul_assoc]
  have hEG : ∀ Y : DrinfeldJimbo k A P C, E i ^ a * (K (-C i) ^ b * Y) =
      (((↑((ratParam k) ^ (C i ᵥ* P) i) : RatFunc k) ^ a) ^ b) • (K (-C i) ^ b * (E i ^ a * Y)) := by
    intro Y
    rw [← mul_assoc, mul_pow_of_comm (pow_mul_of_comm' (E_mul_K_neg (C i) i) a) b,
      smul_mul_assoc, mul_assoc]
  have hHG : ∀ Y : DrinfeldJimbo k A P C, K (-C j) * (K (-C i) ^ b * Y) =
      K (-C i) ^ b * (K (-C j) * Y) := by
    intro Y
    rw [← mul_assoc, ← mul_assoc, ((Commute.pow_right (K_mul_K_comm (-C j) (-C i)) b)).eq]
  rw [w_pow, w_pow]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, hEH, hEjG, hEG, hHG, smul_smul]
  rw [← mul_assoc (K (-C i) ^ a), ← pow_add, choose_two_add]
  congr 1
  ring

theorem neg_one_pow_sub' (N r : ℕ) (h : r ≤ N) :
    ((-1 : RatFunc k)) ^ (N - r) = (-1) ^ N * (-1) ^ r := by
  conv_rhs => rw [← Nat.sub_add_cancel h]
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

theorem serre_E_reflect (i j : ι) (h : i ≠ j) :
    ∑ r ∈ Finset.range (serreDeg A i j + 1),
      ((-1) ^ r * balancedBinomial ((ratParam k) ^ (A i i / 2)) (serreDeg A i j) r) •
        ((E i : DrinfeldJimbo k A P C) ^ r * (E j * E i ^ (serreDeg A i j - r))) = 0 := by
  have h0 := serre_E_eq_zero (k := k) (A := A) (P := P) (C := C) i j h
  simp only [serre] at h0
  rw [← Finset.sum_range_reflect]
  refine Eq.trans (Finset.sum_congr rfl fun r hr => ?_) (Eq.trans (Finset.smul_sum (r :=
    ((-1 : RatFunc k)) ^ serreDeg A i j)).symm (by rw [h0, smul_zero]))
  have hr' : r ≤ serreDeg A i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.add_sub_cancel, neg_one_pow_sub' _ _ hr', balancedBinomial_symm _ _ _ hr',
    Nat.sub_sub_self hr', smul_smul, mul_assoc, mul_assoc]

theorem antipode_serre_sum (hD : HopfDatum A P C) (γ : ι → RatFunc k) (i j : ι) (h : i ≠ j) :
    ∑ r ∈ Finset.range (serreDeg A i j + 1),
      ((-1) ^ r * balancedBinomial ((ratParam k) ^ (A i i / 2)) (serreDeg A i j) r) •
        ((γ i • (K (-C i) * E i : DrinfeldJimbo k A P C)) ^ r * (γ j • (K (-C j) * E j)) *
          (γ i • (K (-C i) * E i)) ^ (serreDeg A i j - r)) = 0 := by
  set N := serreDeg A i j
  have hw : ∀ r ∈ Finset.range (N + 1),
      ((-1) ^ r * balancedBinomial ((ratParam k) ^ (A i i / 2)) N r) •
        ((γ i • (K (-C i) * E i : DrinfeldJimbo k A P C)) ^ r * (γ j • (K (-C j) * E j)) *
          (γ i • (K (-C i) * E i)) ^ (N - r)) =
      (γ i ^ N * γ j * ((↑((ratParam k) ^ (C i ᵥ* P) i) : RatFunc k) ^ (N.choose 2) *
        (↑((ratParam k) ^ (C i ᵥ* P) j) : RatFunc k) ^ N)) •
        (K (-C i) ^ N * (K (-C j) * (((-1) ^ r * balancedBinomial ((ratParam k) ^ (A i i / 2)) N r) •
          (E i ^ r * (E j * E i ^ (N - r)))))) := by
    intro r hr
    have hr' : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [w_word hD, Nat.add_sub_cancel' hr']
    simp only [mul_smul_comm, smul_smul]
    congr 1
    rw [show γ i ^ N = γ i ^ r * γ i ^ (N - r) by rw [← pow_add, Nat.add_sub_cancel' hr']]
    ring
  rw [Finset.sum_congr rfl hw, ← Finset.smul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    serre_E_reflect i j h, mul_zero, mul_zero, smul_zero]

end AntipodeSerre

section HopfAll

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

/-- `Δ` respects the quantum Serre relations in the `E_i`. -/
theorem comulGen_serre_E (hD : HopfDatum A P C) (i j : ι) (h : i ≠ j) :
    FreeAlgebra.lift (RatFunc k) (comulGen k A P C)
      (serre k A (fun i => FreeAlgebra.ι (RatFunc k) (Generator.E i)) i j) = 0 := by
  rw [serre_eq_adIter, map_adIter]
  simp only [FreeAlgebra.lift_ι_apply, comulGen]
  exact comul_serre_E hD i j h

/-- `Δ` respects the quantum Serre relations in the `F_i`. -/
theorem comulGen_serre_F (hD : HopfDatum A P C) (i j : ι) (h : i ≠ j) :
    FreeAlgebra.lift (RatFunc k) (comulGen k A P C)
      (serre k A (fun i => FreeAlgebra.ι (RatFunc k) (Generator.F i)) i j) = 0 := by
  rw [serre_eq_adIter, map_adIter]
  simp only [FreeAlgebra.lift_ι_apply, comulGen]
  exact comul_serre_F hD i j h

variable (k) in
/-- `Δ` as an algebra map `U → U ⊗ U`, for every datum satisfying `HopfDatum`. -/
def comulAlgG (hD : HopfDatum A P C) : DrinfeldJimbo k A P C →ₐ[RatFunc k]
    DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (comulGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, comulGen, K_zero_eq_one,
        Algebra.TensorProduct.one_def]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGen,
        Algebra.TensorProduct.tmul_mul_tmul, K_mul_K]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen]
      exact comul_K_E μ i
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen]
      exact comul_K_F μ i
    | E_F i j =>
      by_cases hij : i = j
      · subst hij
        simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen]
        exact comul_E_F i
      · simp only [if_neg hij, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply, comulGen]
        exact comul_E_F_ne hD i j hij
    | serre_E i j h => rw [map_zero]; exact comulGen_serre_E hD i j h
    | serre_F i j h => rw [map_zero]; exact comulGen_serre_F hD i j h⟩

theorem comulAlgG_E (hD : HopfDatum A P C) (i : ι) :
    comulAlgG k hD (E i) = E i ⊗ₜ 1 + K (C i) ⊗ₜ E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem comulAlgG_F (hD : HopfDatum A P C) (i : ι) :
    comulAlgG k hD (F i) = F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem comulAlgG_K (hD : HopfDatum A P C) (μ : ι → ℤ) :
    comulAlgG k hD (K μ) = K μ ⊗ₜ K μ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `S` respects `[E_i, F_j] = 0` for `i ≠ j`, read in `U` with products reversed. -/
theorem antipode_E_F_ne (hD : HopfDatum A P C) (i j : ι) (h : i ≠ j) :
    (-(F j * K (C j)) * -(K (-C i) * E i) - -(K (-C i) * E i) * -(F j * K (C j)) :
      DrinfeldJimbo k A P C) = 0 := by
  refine (neg_mul_neg_sub_neg_mul_neg _ _).trans (sub_eq_zero.mpr ?_)
  have hEF : (E i * F j : DrinfeldJimbo k A P C) = F j * E i :=
    sub_eq_zero.mp (E_mul_F_sub_of_ne i j h)
  have e1 : (F j * K (C j) * (K (-C i) * E i) : DrinfeldJimbo k A P C) =
      (↑((ratParam k) ^ (C j ᵥ* P) i) : RatFunc k) • (F j * (K (-C i) * (E i * K (C j)))) := by
    rw [mul_assoc, ← mul_assoc (K (C j)), K_mul_K_comm (C j) (-C i), mul_assoc, K_mul_E,
      mul_smul_comm, mul_smul_comm]
  have e2 : (K (-C i) * E i * (F j * K (C j)) : DrinfeldJimbo k A P C) =
      (↑((ratParam k) ^ (C i ᵥ* P) j) : RatFunc k) • (F j * (K (-C i) * (E i * K (C j)))) := by
    rw [mul_assoc, ← mul_assoc (E i), hEF, mul_assoc, ← mul_assoc (K (-C i)), K_neg_mul_F,
      smul_mul_assoc, mul_assoc]
  rw [e1, e2, hD.symm]

theorem antipode_serre_E_U (hD : HopfDatum A P C) (i j : ι) (h : i ≠ j) :
    ∑ r ∈ Finset.range (serreDeg A i j + 1),
      ((-1) ^ r * balancedBinomial ((ratParam k) ^ (A i i / 2)) (serreDeg A i j) r) •
        ((-(K (-C i) * E i) : DrinfeldJimbo k A P C) ^ r * (-(K (-C j) * E j)) *
          (-(K (-C i) * E i)) ^ (serreDeg A i j - r)) = 0 := by
  have e : ∀ l, (-(K (-C l) * E l) : DrinfeldJimbo k A P C) =
      (-1 : RatFunc k) • (K (-C l) * E l) := fun l => (neg_one_smul _ _).symm
  simp only [e]
  exact antipode_serre_sum (k := k) hD (fun _ => (-1 : RatFunc k)) i j h

theorem antipode_F_eq_chevalley (l : ι) :
    (-(F l * K (C l)) : DrinfeldJimbo k A P C) =
      chevalleyHom k A P C ((-(↑((ratParam k) ^ (C l ᵥ* P) l) : RatFunc k)) • (K (-C l) * E l)) := by
  rw [map_smul, map_mul, chevalleyHom_K, chevalleyHom_E, neg_neg, K_mul_F, smul_smul, neg_mul,
    val_zpow_mul_val_zpow_neg, neg_smul, one_smul]

theorem antipode_serre_F_U (hD : HopfDatum A P C) (i j : ι) (h : i ≠ j) :
    ∑ r ∈ Finset.range (serreDeg A i j + 1),
      ((-1) ^ r * balancedBinomial ((ratParam k) ^ (A i i / 2)) (serreDeg A i j) r) •
        ((-(F i * K (C i)) : DrinfeldJimbo k A P C) ^ r * (-(F j * K (C j))) *
          (-(F i * K (C i))) ^ (serreDeg A i j - r)) = 0 := by
  have := congrArg (chevalleyHom k A P C)
    (antipode_serre_sum hD (fun l => -(↑((ratParam k) ^ (C l ᵥ* P) l) : RatFunc k)) i j h)
  rw [map_zero, map_sum] at this
  rw [← this]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, map_mul, map_mul, map_pow, map_pow, ← antipode_F_eq_chevalley,
    ← antipode_F_eq_chevalley]

end HopfAll

section HopfAll2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

/-- `S` respects `K_μ E_i = v^{(μ,α_i)} E_i K_μ`, read in `U` with products reversed
(stated for any `ν` in place of `α_i`). -/
theorem antipode_K_E_auxG (μ ν : ι → ℤ) (i : ι) :
    (-(K (-ν) * E i) * K (-μ) : DrinfeldJimbo k A P C) =
      (↑((ratParam k) ^ (μ ᵥ* P) i) : RatFunc k) • (K (-μ) * -(K (-ν) * E i)) := by
  apply neg_mul_eq_smul_mul_neg
  rw [mul_assoc, E_mul_K_neg, mul_smul_comm, ← mul_assoc, K_mul_K_comm (-ν) (-μ), mul_assoc]

/-- `S` respects `K_μ F_i = v^{-(μ,α_i)} F_i K_μ`, read in `U` with products reversed. -/
theorem antipode_K_F_auxG (μ ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * K (-μ) : DrinfeldJimbo k A P C) =
      (↑((ratParam k) ^ (-(μ ᵥ* P) i)) : RatFunc k) • (K (-μ) * -(F i * K ν)) := by
  apply neg_mul_eq_smul_mul_neg
  rw [← mul_assoc (K (-μ)), K_neg_mul_F, smul_mul_assoc, smul_smul, val_zpow_neg_mul_val_zpow,
    one_smul, mul_assoc, mul_assoc, K_mul_K_comm ν (-μ)]

theorem antipode_E_F_auxG (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * -(K (-ν) * E i) - -(K (-ν) * E i) * -(F i * K ν) :
      DrinfeldJimbo k A P C) = F i * E i - E i * F i :=
  (neg_mul_neg_sub_neg_mul_neg _ _).trans (by
    rw [F_mul_K_mul_K_neg_mul_E, K_neg_mul_E_mul_F_mul_K])

variable (k) in
/-- `S` as an algebra map `U → Uᵐᵒᵖ`, for every datum satisfying `HopfDatum`. -/
def antipodeAlgG (hD : HopfDatum A P C) :
    DrinfeldJimbo k A P C →ₐ[RatFunc k] (DrinfeldJimbo k A P C)ᵐᵒᵖ :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (antipodeGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, antipodeGen, neg_zero, K_zero_eq_one,
        MulOpposite.op_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, antipodeGen]
      rw [← MulOpposite.op_mul, K_mul_K, neg_add, add_comm]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      exact congrArg MulOpposite.op (antipode_K_E_auxG μ (C i) i)
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      exact congrArg MulOpposite.op (antipode_K_F_auxG μ (C i) i)
    | E_F i j =>
      by_cases hij : i = j
      · subst hij
        simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen,
          neg_neg]
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub,
          ← MulOpposite.op_sub, ← MulOpposite.op_smul]
        exact congrArg MulOpposite.op ((antipode_E_F_auxG (C i) i).trans (F_mul_E_sub_E_mul_F i))
      · simp only [if_neg hij, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply,
          antipodeGen]
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub,
          ← MulOpposite.op_zero]
        exact congrArg MulOpposite.op (antipode_E_F_ne hD i j hij)
    | serre_E i j h =>
      simp only [serre, map_sum, map_smul, map_mul, map_pow, FreeAlgebra.lift_ι_apply,
        antipodeGen, map_zero]
      apply MulOpposite.unop_injective
      have h1 := antipode_serre_E_U (k := k) hD i j h
      simp only [Finset.unop_sum, MulOpposite.unop_smul, MulOpposite.unop_mul,
        MulOpposite.unop_pow, MulOpposite.unop_op, MulOpposite.unop_zero, mul_assoc] at h1 ⊢
      exact h1
    | serre_F i j h =>
      simp only [serre, map_sum, map_smul, map_mul, map_pow, FreeAlgebra.lift_ι_apply,
        antipodeGen, map_zero]
      apply MulOpposite.unop_injective
      have h1 := antipode_serre_F_U (k := k) hD i j h
      simp only [Finset.unop_sum, MulOpposite.unop_smul, MulOpposite.unop_mul,
        MulOpposite.unop_pow, MulOpposite.unop_op, MulOpposite.unop_zero, mul_assoc] at h1 ⊢
      exact h1⟩

variable (k) in
/-- The antipode `S : U → U`, `k(v)`-linear and anti-multiplicative. -/
def antipodeLinG (hD : HopfDatum A P C) : (DrinfeldJimbo k A P C) →ₗ[RatFunc k] (DrinfeldJimbo k A P C) where
  toFun x := (antipodeAlgG k hD x).unop
  map_add' x y := by rw [map_add, MulOpposite.unop_add]
  map_smul' c x := by rw [map_smul, MulOpposite.unop_smul, RingHom.id_apply]

theorem antipodeLinG_mul (hD : HopfDatum A P C) (x y : DrinfeldJimbo k A P C) :
    antipodeLinG k hD (x * y) = antipodeLinG k hD y * antipodeLinG k hD x :=
  congrArg MulOpposite.unop (map_mul (antipodeAlgG k hD) x y)

theorem antipodeLinG_one (hD : HopfDatum A P C) : antipodeLinG k hD 1 = 1 :=
  congrArg MulOpposite.unop (map_one (antipodeAlgG k hD))

theorem antipodeLinG_E (hD : HopfDatum A P C) (i : ι) :
    antipodeLinG k hD (E i) = -(K (-C i) * E i) :=
  congrArg MulOpposite.unop
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem antipodeLinG_F (hD : HopfDatum A P C) (i : ι) :
    antipodeLinG k hD (F i) = -(F i * K (C i)) :=
  congrArg MulOpposite.unop
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem antipodeLinG_K (hD : HopfDatum A P C) (μ : ι → ℤ) :
    antipodeLinG k hD (K μ) = K (-μ) :=
  congrArg MulOpposite.unop
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

variable {hD : HopfDatum A P C}

theorem coassoc_algHomG :
    (Algebra.TensorProduct.assoc (RatFunc k) (RatFunc k) (RatFunc k) (DrinfeldJimbo k A P C)
        (DrinfeldJimbo k A P C) (DrinfeldJimbo k A P C)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulAlgG k hD) (AlgHom.id _ _)).comp (comulAlgG k hD)) =
    (Algebra.TensorProduct.map (AlgHom.id _ _) (comulAlgG k hD)).comp (comulAlgG k hD) := by
  apply algHom_ext
  · intro i
    simp only [AlgHom.comp_apply, comulAlgG_E, map_add, Algebra.TensorProduct.map_tmul,
      comulAlgG_K, AlgHom.id_apply, map_one, AlgHom.coe_coe,
      Algebra.TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.one_def]
    abel
  · intro i
    simp only [AlgHom.comp_apply, comulAlgG_F, map_add, Algebra.TensorProduct.map_tmul,
      comulAlgG_K, AlgHom.id_apply, map_one, AlgHom.coe_coe,
      Algebra.TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.one_def]
    abel
  · intro μ
    simp only [AlgHom.comp_apply, comulAlgG_K, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgHom.coe_coe, Algebra.TensorProduct.assoc_tmul]
    rfl

theorem rTensor_counit_algHomG :
    (Algebra.TensorProduct.map (counitAlg k A P C) (AlgHom.id _ _)).comp (comulAlgG k hD) =
      Algebra.TensorProduct.includeRight := by
  apply algHom_ext
  · intro i
    simp [comulAlgG_E, counitAlg_E, counitAlg_K]
  · intro i
    simp [comulAlgG_F, counitAlg_F]
  · intro μ
    simp [comulAlgG_K, counitAlg_K]

theorem lTensor_counit_algHomG :
    (Algebra.TensorProduct.map (AlgHom.id _ _) (counitAlg k A P C)).comp (comulAlgG k hD) =
      Algebra.TensorProduct.includeLeft := by
  apply algHom_ext
  · intro i
    simp [comulAlgG_E, counitAlg_E]
  · intro i
    simp [comulAlgG_F, counitAlg_F, counitAlg_K]
  · intro μ
    simp [comulAlgG_K, counitAlg_K]

/-- `m ∘ (S ⊗ id)` on a product with a pure tensor:
`(S ⊗ id)(t (c ⊗ d)) ↦ S(c) m(S ⊗ id)(t) d`.
-/
theorem mul'_rTensor_mul_tmulG (t : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C)
    (c d : DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).rTensor _ (t * (c ⊗ₜ d))) =
      antipodeLinG k hD c *
        LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).rTensor _ t) * d := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLinG_mul]
    simp only [mul_assoc]
  | add t u ht hu => simp only [add_mul, mul_add, map_add, ht, hu]

theorem mul'_rTensor_mul_of_eqG
    (t u : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) (r : RatFunc k)
    (ht : LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).rTensor _ t) = algebraMap _ _ r) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).rTensor _ (t * u)) =
      r • LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).rTensor _ u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    rw [mul'_rTensor_mul_tmulG, ht, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  | add u w hu hw => simp only [mul_add, map_add, smul_add, hu, hw]

/-- `m ∘ (id ⊗ S)` on a product with a pure tensor: `(a ⊗ b) u ↦ a m(id ⊗ S)(u) S(b)`. -/
theorem mul'_lTensor_tmul_mulG (a b : DrinfeldJimbo k A P C)
    (u : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).lTensor _ ((a ⊗ₜ b) * u)) =
      a * LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).lTensor _ u) *
        antipodeLinG k hD b := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLinG_mul]
    simp only [mul_assoc]
  | add u w hu hw => simp only [add_mul, mul_add, map_add, hu, hw]

theorem mul'_lTensor_mul_of_eqG
    (t u : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) (r : RatFunc k)
    (hu : LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).lTensor _ u) = algebraMap _ _ r) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).lTensor _ (t * u)) =
      r • LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).lTensor _ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [mul'_lTensor_tmul_mulG, hu, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  | add t w ht hw => simp only [add_mul, map_add, smul_add, ht, hw]

theorem antipode_E_leftG (ν : ι → ℤ) (i : ι) :
    (-(K (-ν) * E i) * 1 + K (-ν) * E i : DrinfeldJimbo k A P C) = 0 := by
  rw [mul_one, neg_add_cancel]

theorem antipode_F_leftG (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * K (-ν) + 1 * F i : DrinfeldJimbo k A P C) = 0 :=
  neg_mul_mul_add_one_mul _ _ _ (K_mul_K_neg ν)

theorem antipode_E_rightG (ν : ι → ℤ) (i : ι) :
    (E i * 1 + K ν * -(K (-ν) * E i) : DrinfeldJimbo k A P C) = 0 :=
  mul_one_add_mul_neg _ _ _ (K_mul_K_neg ν)

theorem antipode_F_rightG (ν : ι → ℤ) (i : ι) :
    (F i * K (-(-ν)) + 1 * -(F i * K ν) : DrinfeldJimbo k A P C) = 0 := by
  rw [neg_neg, one_mul, add_neg_cancel]

theorem mul_antipode_rTensor_applyG (x : DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).rTensor _ (comulAlgG k hD x)) =
      algebraMap _ _ (counitAlg k A P C x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) (Rel k A P C) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, antipodeLinG_one]
  | grade1 g =>
    cases g with
    | E i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).rTensor _ (comulAlgG k hD (E i)))
        = algebraMap _ _ (counitAlg k A P C (E i))
      rw [comulAlgG_E, counitAlg_E, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLinG_E, antipodeLinG_K,
        map_zero]
      exact antipode_E_leftG (C i) i
    | F i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).rTensor _ (comulAlgG k hD (F i)))
        = algebraMap _ _ (counitAlg k A P C (F i))
      rw [comulAlgG_F, counitAlg_F, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLinG_F, antipodeLinG_one,
        map_zero]
      exact antipode_F_leftG (C i) i
    | K μ =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).rTensor _ (comulAlgG k hD (K μ)))
        = algebraMap _ _ (counitAlg k A P C (K μ))
      rw [comulAlgG_K, counitAlg_K, LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipodeLinG_K,
        K_neg_mul_K, map_one]
  | mul a b ha hb =>
    rw [map_mul, map_mul (comulAlgG k hD), mul'_rTensor_mul_of_eqG _ _ _ ha, hb,
      map_mul (counitAlg k A P C), map_mul, Algebra.smul_def]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb, map_add]

theorem mul_antipode_lTensor_applyG (x : DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).lTensor _ (comulAlgG k hD x)) =
      algebraMap _ _ (counitAlg k A P C x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) (Rel k A P C) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, antipodeLinG_one]
  | grade1 g =>
    cases g with
    | E i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).lTensor _ (comulAlgG k hD (E i)))
        = algebraMap _ _ (counitAlg k A P C (E i))
      rw [comulAlgG_E, counitAlg_E, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLinG_E, antipodeLinG_one,
        map_zero]
      exact antipode_E_rightG (C i) i
    | F i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).lTensor _ (comulAlgG k hD (F i)))
        = algebraMap _ _ (counitAlg k A P C (F i))
      rw [comulAlgG_F, counitAlg_F, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLinG_F, antipodeLinG_K,
        map_zero]
      exact antipode_F_rightG (C i) i
    | K μ =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLinG k hD).lTensor _ (comulAlgG k hD (K μ)))
        = algebraMap _ _ (counitAlg k A P C (K μ))
      rw [comulAlgG_K, counitAlg_K, LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodeLinG_K,
        K_mul_K_neg, map_one]
  | mul a b ha hb =>
    rw [map_mul, map_mul (comulAlgG k hD), mul'_lTensor_mul_of_eqG _ _ _ hb, ha,
      map_mul (counitAlg k A P C), map_mul, Algebra.smul_def]
    exact Algebra.commutes _ _
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb, map_add]

end HopfAll2

section HopfAll3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

variable (k) in
/-- The Hopf structure of `U_q(𝔤)` for every datum `(A, P, C)` satisfying `HopfDatum`:
`Δ(K_μ) = K_μ ⊗ K_μ`, `Δ(E_i) = E_i ⊗ 1 + K_{α_i} ⊗ E_i`,
`Δ(F_i) = F_i ⊗ K_{α_i}⁻¹ + 1 ⊗ F_i`,
`ε(E_i, F_i, K_μ) = 0, 0, 1`, `S(E_i) = -K_{α_i}⁻¹ E_i`, `S(F_i) = -F_i K_{α_i}`,
`S(K_μ) = K_{-μ}`. -/
def hopfStructure (hD : HopfDatum A P C) : HopfStructure k A P C where
  comul := comulAlgG k hD
  counit := counitAlg k A P C
  antipode := antipodeLinG k hD
  coassoc := LinearMap.ext fun x => DFunLike.congr_fun coassoc_algHomG x
  rTensor_counit := LinearMap.ext fun x => DFunLike.congr_fun rTensor_counit_algHomG x
  lTensor_counit := LinearMap.ext fun x => DFunLike.congr_fun lTensor_counit_algHomG x
  mul_antipode_rTensor := LinearMap.ext mul_antipode_rTensor_applyG
  mul_antipode_lTensor := LinearMap.ext mul_antipode_lTensor_applyG
  comul_K := comulAlgG_K hD
  comul_E := comulAlgG_E hD
  comul_F := comulAlgG_F hD
  counit_K := counitAlg_K
  counit_E := counitAlg_E
  counit_F := counitAlg_F

end HopfAll3

/-- A symmetric Gram matrix with even positive diagonal, non-positive off-diagonal entries and
`A i i ∣ 2 A i j`, paired with the torus by `(C i ᵥ* P) j = A i j`, is a `HopfDatum`. -/
theorem HopfDatum.of_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}
    (hP : ∀ i j, (C i ᵥ* P) j = A i j) (hA : ∀ i j, A i j = A j i) (heven : ∀ i, 2 ∣ A i i)
    (hpos : ∀ i, 0 < A i i) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
    (hdvd : ∀ i j, A i i ∣ 2 * A i j) : HopfDatum A P C := by
  refine ⟨fun i j => by rw [hP, hP, hA], fun i j _ => ?_, fun i j h => ?_⟩
  · rw [hP]
    obtain ⟨d, hd⟩ := heven i
    rw [hd]
    omega
  · rw [hP]
    obtain ⟨d, hd⟩ := heven i
    obtain ⟨m, hm⟩ := hdvd i j
    have hA0 : A i i ≠ 0 := (hpos i).ne'
    have hq : 2 * A i j / A i i = m := by rw [hm, Int.mul_ediv_cancel_left _ hA0]
    have hm0 : m ≤ 0 := by nlinarith [hneg i j h, hpos i]
    have hN : ((serreDeg A i j : ℕ) : ℤ) = 1 - m := by
      simp only [serreDeg, hq]
      exact Int.toNat_of_nonneg (by omega)
    rw [hN, hd, show 2 * d / 2 = d by omega]
    rw [hd] at hm
    linarith

/-- The Gram matrix of `A₂`: `(α_i, α_i) = 2`, `(α_1, α_2) = -1`. -/
def gramA2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -1], ![-1, 2]]

theorem hopfDatum_A2 : HopfDatum gramA2 gramA2 (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem hopfDatum_B2 : HopfDatum gramB2 gramB2 (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The Hopf algebra `U_q(A₂) = U_q(sl₃)` (Gram matrix `((2, -1), (-1, 2))`, torus on the root
lattice): quantum Serre relations of degree `1 - a_ij = 2`.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def hopfA2_prepWitness : HopfStructure ℚ gramA2 gramA2 1 := hopfStructure ℚ hopfDatum_A2

/-- The Hopf algebra `U_q(B₂)` (Gram matrix `((4, -2), (-2, 2))`, torus on the root lattice):
quantum Serre relations of degrees `2` and `3`.
Catalogue: qt-def-hopf-algebra-structure-of-the-quantized-enveloping-algebra. -/
def hopfB2_prepWitness : HopfStructure ℚ gramB2 gramB2 1 := hopfStructure ℚ hopfDatum_B2

end QuantumGroup.PrepWitness

namespace QuantumGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)

/-- Row `i` of the Cartan matrix `a_ij = 2(α_i,α_j)/(α_j,α_j)` times the torus pairing
`diag(d_l)`, `d_l = (α_l,α_l)/2`, of `UqSimplyConnected` is row `i` of the Gram matrix, where
`(α_j,α_j)` is even, non-zero and divides `2(α_i,α_j)`: `K_{α_i} = K̆_{C i}` pairs with `E_j`
by `(α_i, α_j)`.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem cartanOfGram_vecMul_diagonal (i j : ι) (h0 : A j j ≠ 0) (h2 : 2 ∣ A j j)
    (hd : A j j ∣ 2 * A i j) :
    (cartanOfGram A i ᵥ* Matrix.diagonal fun l => A l l / 2) j = A i j := by
  rw [Matrix.vecMul_diagonal]
  obtain ⟨m, hm⟩ := hd
  obtain ⟨e, he⟩ := h2
  have hc : cartanOfGram A i j = m := by
    rw [cartanOfGram, Matrix.of_apply, hm, Int.mul_ediv_cancel_left _ h0]
  rw [hc, he, Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [he] at hm
  linarith

namespace DrinfeldJimbo

variable (k : Type*) [Field k]

/-- In `UqSimplyConnected k A`: `K̆_{ϖ_j} E_i = v^{δ_ij d_i} E_i K̆_{ϖ_j}`, `d_i = A i i / 2`,
the source's `(ᾰ_j, α_i) = δ_ij d_{α_i}`, for every integer matrix `A`.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem uqSimplyConnected_K_single_mul_E (i j : ι) :
    (K (Pi.single j 1) * E i : UqSimplyConnected k A) =
      (↑(ratParam k ^ (if j = i then A i i / 2 else 0)) : RatFunc k) •
        (E i * K (Pi.single j 1)) := by
  rw [K_mul_E, Matrix.vecMul_diagonal]
  by_cases h : j = i
  · subst h
    simp
  · simp [h, Ne.symm h]

end DrinfeldJimbo

end QuantumGroup

namespace QuantumGroup.DrinfeldJimbo

section SimplyConnected

open PrepWitness

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)

/-- The root lattice as a subgroup of the weight lattice, in fundamental weights. -/
def rootSubgroup : AddSubgroup (ι → ℤ) :=
  (Matrix.vecMulLinear (cartanOfGram A)).toAddMonoidHom.range

/-- Coset representatives of the root lattice in the weight lattice, `0` for the root lattice. -/
def cosetRep (c : (ι → ℤ) ⧸ rootSubgroup A) : ι → ℤ :=
  letI := Classical.dec (c = 0)
  if c = 0 then 0 else c.out

theorem mk_cosetRep (c : (ι → ℤ) ⧸ rootSubgroup A) : (cosetRep A c : (ι → ℤ) ⧸ rootSubgroup A) = c := by
  unfold cosetRep
  split_ifs with h
  · exact h ▸ rfl
  · exact Quotient.out_eq _

theorem exists_rootCoord (l : ι → ℤ) : ∃ m : ι → ℤ,
    cosetRep A l + m ᵥ* cartanOfGram A = l := by
  have h : l - cosetRep A (l : (ι → ℤ) ⧸ rootSubgroup A) ∈ rootSubgroup A := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, mk_cosetRep, sub_self]
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by
    rw [show m ᵥ* cartanOfGram A = l - cosetRep A l from hm, add_sub_cancel]⟩

/-- The coordinates of a weight minus the representative of its coset in the simple roots. -/
def rootCoord (l : ι → ℤ) : ι → ℤ := (exists_rootCoord A l).choose

theorem cosetRep_add_rootCoord (l : ι → ℤ) :
    cosetRep A l + rootCoord A l ᵥ* cartanOfGram A = l :=
  (exists_rootCoord A l).choose_spec

theorem mk_add_vecMul (l m : ι → ℤ) :
    ((l + m ᵥ* cartanOfGram A : ι → ℤ) : (ι → ℤ) ⧸ rootSubgroup A) = l := by
  have h : ((m ᵥ* cartanOfGram A : ι → ℤ) : (ι → ℤ) ⧸ rootSubgroup A) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 ⟨m, rfl⟩
  rw [QuotientAddGroup.mk_add, h, add_zero]

variable {A} (hinj : Function.Injective fun m : ι → ℤ => m ᵥ* cartanOfGram A)
include hinj

theorem rootCoord_add_vecMul (l m : ι → ℤ) :
    rootCoord A (l + m ᵥ* cartanOfGram A) = rootCoord A l + m := by
  apply hinj
  have h := cosetRep_add_rootCoord A (l + m ᵥ* cartanOfGram A)
  rw [mk_add_vecMul] at h
  show rootCoord A (l + m ᵥ* cartanOfGram A) ᵥ* cartanOfGram A =
    (rootCoord A l + m) ᵥ* cartanOfGram A
  rw [Matrix.add_vecMul, ← add_right_inj (cosetRep A l), h, ← add_assoc, cosetRep_add_rootCoord]

theorem rootCoord_cosetRep (c : (ι → ℤ) ⧸ rootSubgroup A) : rootCoord A (cosetRep A c) = 0 := by
  apply hinj
  have h := cosetRep_add_rootCoord A (cosetRep A c)
  rw [mk_cosetRep] at h
  show rootCoord A (cosetRep A c) ᵥ* cartanOfGram A = 0 ᵥ* cartanOfGram A
  rw [Matrix.zero_vecMul]
  exact add_eq_left.1 h

omit hinj

variable (A)

/-- The direct sum of the cosets of `U_q`. -/
abbrev CosetModule : Type _ := ((ι → ℤ) ⧸ rootSubgroup A) →₀ UqRoot k A

noncomputable instance : Ring (Module.End (RatFunc k) (CosetModule k A)) :=
  @Module.End.instRing (RatFunc k) (CosetModule k A) _ Finsupp.instAddCommGroup
    (Finsupp.module _ _)

/-- A family of left multiplications, one on each coset. -/
def cosetDiag : (((ι → ℤ) ⧸ rootSubgroup A) → UqRoot k A) →ₐ[RatFunc k]
    Module.End (RatFunc k) (CosetModule k A) :=
  AlgHom.ofLinearMap
    { toFun f := Finsupp.lsum (RatFunc k) fun c =>
        (Finsupp.lsingle c).comp (LinearMap.mulLeft (RatFunc k) (f c))
      map_add' f g := Finsupp.lhom_ext fun c x => by
        simp [add_mul, Finsupp.single_add]
      map_smul' r f := Finsupp.lhom_ext fun c x => by
        simp [Finsupp.smul_single] }
    (Finsupp.lhom_ext fun c x => by simp)
    fun f g => Finsupp.lhom_ext fun c x => by simp [mul_assoc]

theorem cosetDiag_single (f : ((ι → ℤ) ⧸ rootSubgroup A) → UqRoot k A)
    (c : (ι → ℤ) ⧸ rootSubgroup A) (x : UqRoot k A) :
    cosetDiag k A f (Finsupp.single c x) = Finsupp.single c (f c * x) := by
  simp [cosetDiag]

theorem end_sub_apply (f g : Module.End (RatFunc k) (CosetModule k A)) (v : CosetModule k A) :
    (f - g) v = f v - g v := rfl

theorem end_mul_apply (f g : Module.End (RatFunc k) (CosetModule k A)) (v : CosetModule k A) :
    (f * g) v = f (g v) := rfl

/-- The torus element of a weight permutes the cosets. -/
def cosetTorus (l : ι → ℤ) : Module.End (RatFunc k) (CosetModule k A) :=
  Finsupp.lsum (RatFunc k) fun c => (Finsupp.lsingle (c + l)).comp
    (LinearMap.mulLeft (RatFunc k) (K (rootCoord A (cosetRep A c + l))))

theorem cosetTorus_single (l : ι → ℤ) (c : (ι → ℤ) ⧸ rootSubgroup A) (x : UqRoot k A) :
    cosetTorus k A l (Finsupp.single c x) =
      Finsupp.single (c + l) (K (rootCoord A (cosetRep A c + l)) * x) := by
  simp [cosetTorus]

/-- The power of `v` by which the representative of a coset scales `E i`. -/
def cosetWeight (c : (ι → ℤ) ⧸ rootSubgroup A) (i : ι) : ℤ :=
  (cosetRep A c ᵥ* fundamentalPairing A) i

/-- The generators of the simply connected algebra on the cosets. -/
def cosetGen : Generator ι ι → Module.End (RatFunc k) (CosetModule k A)
  | .E i => cosetDiag k A fun c => (↑(ratParam k ^ (-cosetWeight A c i)) : RatFunc k) • E i
  | .F i => cosetDiag k A fun c => (↑(ratParam k ^ cosetWeight A c i) : RatFunc k) • F i
  | .K l => cosetTorus k A l

omit [Fintype ι] [DecidableEq ι] in
theorem serre_map {B B' : Type*} [Ring B] [Algebra (RatFunc k) B] [Ring B']
    [Algebra (RatFunc k) B'] (f : B →ₐ[RatFunc k] B') (X : ι → B) (i j : ι) :
    f (serre k A X i j) = serre k A (fun l => f (X l)) i j := by
  simp only [serre, map_sum, map_smul, map_mul, map_pow]

omit [Fintype ι] [DecidableEq ι] in
theorem serre_smul {B : Type*} [Ring B] [Algebra (RatFunc k) B] (t : ι → RatFunc k) (X : ι → B)
    (i j : ι) : serre k A (fun l => t l • X l) i j =
      (t i ^ (1 - 2 * A i j / A i i).toNat * t j) • serre k A X i j := by
  simp only [serre, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  have h : t i ^ (1 - 2 * A i j / A i i).toNat =
      t i ^ ((1 - 2 * A i j / A i i).toNat - r) * t i ^ r := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hr)]
  rw [h]
  ring

theorem serre_cosetDiag (X : ι → UqRoot k A)
    (t : ((ι → ℤ) ⧸ rootSubgroup A) → ι → RatFunc k) (i j : ι) (h : serre k A X i j = 0) :
    serre k A (fun l => cosetDiag k A fun c => t c l • X l) i j = 0 := by
  rw [← serre_map]
  convert map_zero (cosetDiag k A)
  funext c
  show Pi.evalAlgHom (RatFunc k) (fun _ => UqRoot k A) c
    (serre k A (fun l c => t c l • X l) i j) = 0
  rw [serre_map]
  show serre k A (fun l => t c l • X l) i j = 0
  rw [serre_smul, h, smul_zero]

variable {A} (hgram : ∀ i j, (cartanOfGram A i ᵥ* fundamentalPairing A) j = A i j)

include hgram in
theorem cosetWeight_add (c : (ι → ℤ) ⧸ rootSubgroup A) (l : ι → ℤ) (i : ι) :
    cosetWeight A (c + l) i + (rootCoord A (cosetRep A c + l) ᵥ* A) i =
      cosetWeight A c i + (l ᵥ* fundamentalPairing A) i := by
  have h := congrArg (fun v => (v ᵥ* fundamentalPairing A) i)
    (cosetRep_add_rootCoord A (cosetRep A c + l))
  simp only [QuotientAddGroup.mk_add, mk_cosetRep, Matrix.add_vecMul, Pi.add_apply,
    Matrix.vecMul_vecMul] at h
  have hCP : cartanOfGram A * fundamentalPairing A = A := by
    ext a b
    exact (congrFun (Matrix.mul_apply_eq_vecMul _ _ a) b).trans (hgram a b)
  rw [hCP] at h
  exact h

/-- The simply connected algebra acts on the cosets of `U_q`. -/
def cosetHom (hgram : ∀ i j, (cartanOfGram A i ᵥ* fundamentalPairing A) j = A i j)
    (hinj : Function.Injective fun m : ι → ℤ => m ᵥ* cartanOfGram A) :
    UqSimplyConnected k A →ₐ[RatFunc k] Module.End (RatFunc k) (CosetModule k A) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (cosetGen k A), by
    intro x y h
    cases h with
    | K_zero =>
      refine Finsupp.lhom_ext fun c x => ?_
      simp [cosetGen, cosetTorus_single, rootCoord_cosetRep hinj, K_zero_eq_one]
    | K_add l m =>
      refine Finsupp.lhom_ext fun c x => ?_
      simp only [map_mul, FreeAlgebra.lift_ι_apply, cosetGen, end_mul_apply,
        cosetTorus_single, ← mul_assoc, K_mul_K, add_assoc, ← QuotientAddGroup.mk_add,
        add_comm m l]
      congr 3
      have h := cosetRep_add_rootCoord A (cosetRep A c + m)
      rw [QuotientAddGroup.mk_add, mk_cosetRep] at h
      conv_rhs => rw [← add_assoc, add_right_comm, ← h, add_right_comm]
      rw [rootCoord_add_vecMul hinj]
    | K_E l i =>
      refine Finsupp.lhom_ext fun c x => ?_
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, cosetGen, end_mul_apply,
        LinearMap.smul_apply, cosetDiag_single, cosetTorus_single, Finsupp.smul_single,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, smul_smul]
      congr 2
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      congr 2
      linarith [cosetWeight_add hgram c l i]
    | K_F l i =>
      refine Finsupp.lhom_ext fun c x => ?_
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, cosetGen, end_mul_apply,
        LinearMap.smul_apply, cosetDiag_single, cosetTorus_single, Finsupp.smul_single,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, smul_smul]
      congr 2
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      congr 2
      linarith [cosetWeight_add hgram c l i]
    | E_F i j =>
      refine Finsupp.lhom_ext fun c x => ?_
      by_cases hij : i = j
      · subst hij
        have hc : cosetRep A c + cartanOfGram A i =
            cosetRep A c + Pi.single i 1 ᵥ* cartanOfGram A := by
          rw [Matrix.single_one_vecMul]; rfl
        have hc' : cosetRep A c + -cartanOfGram A i =
            cosetRep A c + (-Pi.single i 1) ᵥ* cartanOfGram A := by
          rw [Matrix.neg_vecMul, Matrix.single_one_vecMul]; rfl
        have hm : (cartanOfGram A i : (ι → ℤ) ⧸ rootSubgroup A) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2 ⟨Pi.single i 1, Matrix.single_one_vecMul i _⟩
        simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, cosetGen,
          end_sub_apply, end_mul_apply, LinearMap.smul_apply, cosetDiag_single,
          cosetTorus_single, hm, QuotientAddGroup.mk_neg, neg_zero, add_zero, hc, hc',
          rootCoord_add_vecMul hinj, rootCoord_cosetRep hinj, zero_add, smul_mul_assoc,
          mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, add_neg_cancel,
          zpow_zero, Units.val_one, one_smul, ← Finsupp.single_sub, Finsupp.smul_single,
          ← mul_assoc, ← sub_mul]
        rw [E_mul_F_sub_F_mul_E, smul_mul_assoc]
        have h1 : (1 : Matrix ι ι ℤ) i = Pi.single i 1 :=
          funext fun j => by simp [Matrix.one_apply, Pi.single_apply, eq_comm]
        simp only [h1]
      · simp only [if_neg hij, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply, cosetGen,
          end_sub_apply, LinearMap.zero_apply, end_mul_apply, cosetDiag_single,
          smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc]
        have h : (E i * F j * x : UqRoot k A) = F j * E i * x := by
          rw [← sub_eq_zero, ← sub_mul, E_mul_F_sub_of_ne i j hij, zero_mul]
        rw [mul_comm (↑(ratParam k ^ cosetWeight A c j) : RatFunc k), h]
        exact Finsupp.ext fun _ => sub_self _
    | serre_E i j h =>
      simp only [serre_map, FreeAlgebra.lift_ι_apply, cosetGen, map_zero]
      exact serre_cosetDiag k A _ _ i j (serre_E_eq_zero i j h)
    | serre_F i j h =>
      simp only [serre_map, FreeAlgebra.lift_ι_apply, cosetGen, map_zero]
      exact serre_cosetDiag k A _ _ i j (serre_F_eq_zero i j h)⟩

theorem cosetHom_mk (hgram : ∀ i j, (cartanOfGram A i ᵥ* fundamentalPairing A) j = A i j)
    (hinj : Function.Injective fun m : ι → ℤ => m ᵥ* cartanOfGram A) (g : Generator ι ι) :
    cosetHom k hgram hinj (RingQuot.mkAlgHom (RatFunc k) _ (FreeAlgebra.ι (RatFunc k) g)) =
      cosetGen k A g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

variable (A)

/-- The map `U_q → Ŭ_q` on the generators: `K` of a root is `K` of its coordinates in the
fundamental weights. -/
def rootEmbeddingGen : Generator ι ι → UqSimplyConnected k A
  | .E i => E i
  | .F i => F i
  | .K m => K (m ᵥ* cartanOfGram A)

variable {A}

/-- The map `U_q → Ŭ_q`. -/
def rootEmbedding (hgram : ∀ i j, (cartanOfGram A i ᵥ* fundamentalPairing A) j = A i j) :
    UqRoot k A →ₐ[RatFunc k] UqSimplyConnected k A :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (rootEmbeddingGen k A), by
    intro x y h
    have hCP : cartanOfGram A * fundamentalPairing A = A := by
      ext a b
      exact (congrFun (Matrix.mul_apply_eq_vecMul _ _ a) b).trans (hgram a b)
    cases h with
    | K_zero => simp [rootEmbeddingGen, K_zero_eq_one]
    | K_add m n =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, rootEmbeddingGen, K_mul_K, Matrix.add_vecMul]
    | K_E m i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, rootEmbeddingGen, K_mul_E,
        Matrix.vecMul_vecMul, hCP]
    | K_F m i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, rootEmbeddingGen, K_mul_F,
        Matrix.vecMul_vecMul, hCP]
    | E_F i j =>
      by_cases hij : i = j
      · subst hij
        have h1 : (1 : Matrix ι ι ℤ) i = Pi.single i 1 :=
          funext fun j => by simp [Matrix.one_apply, Pi.single_apply, eq_comm]
        have h2 : (1 : Matrix ι ι ℤ) i ᵥ* cartanOfGram A = cartanOfGram A i := by
          rw [h1, Matrix.single_one_vecMul]; rfl
        simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          rootEmbeddingGen, E_mul_F_sub_F_mul_E, Matrix.neg_vecMul, h2]
      · simp only [if_neg hij, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply,
          rootEmbeddingGen]
        exact E_mul_F_sub_of_ne i j hij
    | serre_E i j h =>
      simp only [serre_map, FreeAlgebra.lift_ι_apply, rootEmbeddingGen, map_zero]
      exact serre_E_eq_zero i j h
    | serre_F i j h =>
      simp only [serre_map, FreeAlgebra.lift_ι_apply, rootEmbeddingGen, map_zero]
      exact serre_F_eq_zero i j h⟩

theorem rootEmbedding_mk (hgram : ∀ i j, (cartanOfGram A i ᵥ* fundamentalPairing A) j = A i j)
    (g : Generator ι ι) :
    rootEmbedding k hgram (RingQuot.mkAlgHom (RatFunc k) _ (FreeAlgebra.ι (RatFunc k) g)) =
      rootEmbeddingGen k A g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem cosetHom_comp_rootEmbedding
    (hgram : ∀ i j, (cartanOfGram A i ᵥ* fundamentalPairing A) j = A i j)
    (hinj : Function.Injective fun m : ι → ℤ => m ᵥ* cartanOfGram A) (y x : UqRoot k A) :
    cosetHom k hgram hinj (rootEmbedding k hgram y)
      (Finsupp.single (0 : (ι → ℤ) ⧸ rootSubgroup A) x) = Finsupp.single 0 (y * x) := by
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) _ y
  have h0 : cosetRep A (0 : (ι → ℤ) ⧸ rootSubgroup A) = 0 := by simp [cosetRep]
  induction z using FreeAlgebra.induction generalizing x with
  | grade0 r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, Finsupp.smul_single,
      ← Algebra.smul_def]
  | grade1 g =>
    rw [rootEmbedding_mk]
    cases g with
    | E i =>
      rw [rootEmbeddingGen]
      show cosetHom k hgram hinj (RingQuot.mkAlgHom _ _ (FreeAlgebra.ι _ (Generator.E i))) _ = _
      rw [cosetHom_mk, cosetGen, cosetDiag_single]
      simp [cosetWeight, h0]
    | F i =>
      rw [rootEmbeddingGen]
      show cosetHom k hgram hinj (RingQuot.mkAlgHom _ _ (FreeAlgebra.ι _ (Generator.F i))) _ = _
      rw [cosetHom_mk, cosetGen, cosetDiag_single]
      simp [cosetWeight, h0]
    | K m =>
      rw [rootEmbeddingGen]
      show cosetHom k hgram hinj (RingQuot.mkAlgHom _ _ (FreeAlgebra.ι _ (Generator.K _))) _ = _
      rw [cosetHom_mk, cosetGen, cosetTorus_single, h0, rootCoord_add_vecMul hinj,
        show rootCoord A (0 : ι → ℤ) = 0 from h0 ▸ rootCoord_cosetRep hinj 0, zero_add]
      congr 1
      · exact (QuotientAddGroup.eq_zero_iff _).2 ⟨m, rfl⟩
      · rw [zero_add]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, end_mul_apply, hb, ha, mul_assoc]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, add_mul, Finsupp.single_add]

variable (A) in
/-- `U_q` embeds in `Ŭ_q` by `E i ↦ E i`, `F i ↦ F i` and `K` of a root `↦ K` of its coordinates in
the fundamental weights, and `Ŭ_q` is spanned by the products of its torus with the image, when
each diagonal entry is even, non-zero and divides twice its column and the determinant is not
zero, as for the Gram matrix of a simple Lie algebra.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem uqSimplyConnected_embedding (hA : ∀ i j, A j j ≠ 0 ∧ 2 ∣ A j j ∧ A j j ∣ 2 * A i j)
    (hdet : A.det ≠ 0) :
    ∃ f : UqRoot k A →ₐ[RatFunc k] UqSimplyConnected k A, Function.Injective f ∧
      (∀ i, f (E i) = E i) ∧ (∀ i, f (F i) = F i) ∧
      (∀ m, f (K m) = K (m ᵥ* cartanOfGram A)) ∧
      Submodule.span (RatFunc k) (Set.range fun p : (ι → ℤ) × UqRoot k A => K p.1 * f p.2) = ⊤ := by
  have hgram : ∀ i j, (cartanOfGram A i ᵥ* fundamentalPairing A) j = A i j := fun i j =>
    cartanOfGram_vecMul_diagonal A i j (hA i j).1 (hA i j).2.1 (hA i j).2.2
  have hinj : Function.Injective fun m : ι → ℤ => m ᵥ* cartanOfGram A := by
    intro m n h
    have hCP : cartanOfGram A * fundamentalPairing A = A := by
      ext a b
      exact (congrFun (Matrix.mul_apply_eq_vecMul _ _ a) b).trans (hgram a b)
    have h' : m ᵥ* A = n ᵥ* A := by
      simpa only [Matrix.vecMul_vecMul, hCP] using congrArg (· ᵥ* fundamentalPairing A) h
    by_contra hne
    exact hdet (Matrix.exists_vecMul_eq_zero_iff.1
      ⟨m - n, sub_ne_zero.2 hne, by rw [Matrix.sub_vecMul, h', sub_self]⟩)
  refine ⟨rootEmbedding k hgram, fun a b hab => ?_, fun i => rootEmbedding_mk k hgram (.E i),
    fun i => rootEmbedding_mk k hgram (.F i), fun m => rootEmbedding_mk k hgram (.K m), ?_⟩
  · have h := congrArg
      (fun u => cosetHom k hgram hinj u (Finsupp.single (0 : (ι → ℤ) ⧸ rootSubgroup A) 1)) hab
    simpa [cosetHom_comp_rootEmbedding, Finsupp.single_eq_single_iff] using
      congrArg (fun v : CosetModule k A => v 0) h
  set S := Submodule.span (RatFunc k)
    (Set.range fun p : (ι → ℤ) × UqRoot k A => K p.1 * rootEmbedding k hgram p.2)
  suffices h : ∀ z : UqSimplyConnected k A, ∀ s ∈ S, z * s ∈ S by
    refine eq_top_iff.2 fun z _ => ?_
    simpa using h z 1 (Submodule.subset_span ⟨(0, 1), by simp [K_zero_eq_one]⟩)
  intro z
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) _ z
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    intro s hs
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact S.smul_mem r hs
  | grade1 g =>
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨⟨l, y⟩, rfl⟩ := hs
      cases g with
      | E i =>
        have h : (E i * K l : UqSimplyConnected k A) =
            (↑(ratParam k ^ (-(l ᵥ* fundamentalPairing A) i)) : RatFunc k) • (K l * E i) := by
          rw [K_mul_E, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
            Units.val_one, one_smul]
        show E i * (K l * _) ∈ S
        rw [← mul_assoc, h, smul_mul_assoc, mul_assoc, ← (show rootEmbedding k hgram (E i) = E i from
            rootEmbedding_mk k hgram (.E i)),
          ← map_mul]
        exact S.smul_mem _ (Submodule.subset_span ⟨(l, E i * y), rfl⟩)
      | F i =>
        have h : (F i * K l : UqSimplyConnected k A) =
            (↑(ratParam k ^ (l ᵥ* fundamentalPairing A) i) : RatFunc k) • (K l * F i) := by
          rw [K_mul_F, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
            Units.val_one, one_smul]
        show F i * (K l * _) ∈ S
        rw [← mul_assoc, h, smul_mul_assoc, mul_assoc, ← (show rootEmbedding k hgram (F i) = F i from
            rootEmbedding_mk k hgram (.F i)),
          ← map_mul]
        exact S.smul_mem _ (Submodule.subset_span ⟨(l, F i * y), rfl⟩)
      | K m =>
        show K m * (K l * _) ∈ S
        rw [← mul_assoc, K_mul_K]
        exact Submodule.subset_span ⟨(m + l, y), rfl⟩
    | zero => rw [mul_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact S.smul_mem r ha
  | mul a b ha hb =>
    intro s hs
    rw [map_mul, mul_assoc]
    exact ha _ (hb s hs)
  | add a b ha hb =>
    intro s hs
    rw [map_add, add_mul]
    exact S.add_mem (ha s hs) (hb s hs)

end SimplyConnected

section Examples

variable (k : Type*) [Field k]

/-- The roots of `GL₂` on a basis of its coweight lattice. -/
def pairingGl2 : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of ![![1], ![-1]]

/-- The coroot of `GL₂` in that basis. -/
def corootGl2 : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of ![![1, -1]]

/-- The natural representation of the quantum group of `GL₂` on generators. -/
def natGenGl2 : Generator (Fin 1) (Fin 2) → Matrix (Fin 2) (Fin 2) (RatFunc k)
  | .E _ => !![0, 1; 0, 0]
  | .F _ => !![0, 0; 1, 0]
  | .K m => !![RatFunc.X ^ m 0, 0; 0, RatFunc.X ^ m 1]

private theorem X_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (RatFunc.X : RatFunc k) ^ n ≠ 1 := by
  intro h
  have h2 : (Polynomial.X ^ n : Polynomial k) = 1 := by
    apply RatFunc.algebraMap_injective (K := k)
    simpa [RatFunc.algebraMap_X] using h
  simpa [Polynomial.coeff_X_pow, hn.symm] using congrArg (fun p : Polynomial k => p.coeff 0) h2

private theorem X_sub_inv_ne_zero : (RatFunc.X : RatFunc k) - RatFunc.X⁻¹ ≠ 0 := by
  intro h
  refine X_pow_ne_one k two_ne_zero ?_
  rw [sub_eq_zero] at h
  rw [pow_two]
  nth_rewrite 2 [h]
  exact mul_inv_cancel₀ RatFunc.X_ne_zero

/-- The quantum group of `GL₂`, with torus the rank two coweight lattice over one simple root, acts
on `k(v)²` by `E ↦ e₁₂`, `F ↦ e₂₁`, `K μ ↦ diag (v ^ μ₀, v ^ μ₁)`.
Checks: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem uq_gl2_naturalRep :
    ∃ ρ : DrinfeldJimbo k gramSl2 pairingGl2 corootGl2 →ₐ[RatFunc k]
        Matrix (Fin 2) (Fin 2) (RatFunc k),
      ρ (E 0) = natGenGl2 k (.E 0) ∧ ρ (F 0) = natGenGl2 k (.F 0) ∧
        ∀ m, ρ (K m) = natGenGl2 k (.K m) := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (natGenGl2 k), ?_⟩,
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    fun m => (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩
  intro x y h
  cases h with
  | K_zero =>
    simp only [map_one, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;> simp [natGenGl2]
  | K_add m n =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGenGl2, Matrix.mul_apply, Fin.sum_univ_two, zpow_add₀ hX]
  | K_E m i =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGenGl2, Matrix.mul_apply, Fin.sum_univ_two, ratParam, Units.val_zpow_eq_zpow_val,
        Matrix.vecMul, dotProduct, pairingGl2]
    simp only [← zpow_neg, ← zpow_add₀ hX]
    congr 1
    ring
  | K_F m i =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGenGl2, Matrix.mul_apply, Fin.sum_univ_two, ratParam, Units.val_zpow_eq_zpow_val,
        Matrix.vecMul, dotProduct, pairingGl2]
    simp only [← zpow_neg, ← zpow_add₀ hX]
    congr 1
    ring
  | E_F i j =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, if_true]
    have hd : natGenGl2 k (.K (corootGl2 0)) - natGenGl2 k (.K (-corootGl2 0)) =
        ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹) •
          (natGenGl2 k (.E 0) * natGenGl2 k (.F 0) - natGenGl2 k (.F 0) * natGenGl2 k (.E 0)) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [natGenGl2, corootGl2]
    have hc : (((ratParam k ^ (gramSl2 0 0 / 2) : (RatFunc k)ˣ) : RatFunc k) -
        ((ratParam k ^ (-(gramSl2 0 0 / 2)) : (RatFunc k)ˣ) : RatFunc k)) =
          RatFunc.X - RatFunc.X⁻¹ := by
      simp [ratParam, gramSl2]
    rw [hd, hc, smul_smul, inv_mul_cancel₀ (X_sub_inv_ne_zero k), one_smul]
  | serre_E i j h => exact absurd (Subsingleton.elim i j) h
  | serre_F i j h => exact absurd (Subsingleton.elim i j) h

/-- In the quantum group of `GL₂` the coweight `(1, 1)` gives a central torus element which is no
power of the `K` of the coroot: the torus has larger rank than the root system.
Checks: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem uq_gl2_central :
    (K ![1, 1] * E 0 : DrinfeldJimbo k gramSl2 pairingGl2 corootGl2) = E 0 * K ![1, 1] ∧
      (K ![1, 1] * F 0 : DrinfeldJimbo k gramSl2 pairingGl2 corootGl2) = F 0 * K ![1, 1] ∧
      ∀ n : ℤ, (K ![1, 1] : DrinfeldJimbo k gramSl2 pairingGl2 corootGl2) ≠
        K (n • corootGl2 0) := by
  refine ⟨?_, ?_, fun n h => ?_⟩
  · have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_E (k := k) (A := gramSl2)
      (P := pairingGl2) (C := corootGl2) ![1, 1] 0)
    simp only [map_mul, map_smul] at h
    refine h.trans ?_
    simp only [show (![1, 1] ᵥ* pairingGl2) 0 = 0 by decide, neg_zero, zpow_zero, Units.val_one,
      one_smul]
  · have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_F (k := k) (A := gramSl2)
      (P := pairingGl2) (C := corootGl2) ![1, 1] 0)
    simp only [map_mul, map_smul] at h
    refine h.trans ?_
    simp only [show (![1, 1] ᵥ* pairingGl2) 0 = 0 by decide, neg_zero, zpow_zero, Units.val_one,
      one_smul]
  · obtain ⟨ρ, -, -, hK⟩ := uq_gl2_naturalRep k
    have hM := (hK _).symm.trans ((congrArg ρ h).trans (hK _))
    have h0 := congrFun (congrFun hM 0) 0
    have h1 := congrFun (congrFun hM 1) 1
    simp [natGenGl2, corootGl2] at h0 h1
    refine X_pow_ne_one k two_ne_zero ?_
    calc (RatFunc.X : RatFunc k) ^ 2 = RatFunc.X ^ n * (RatFunc.X ^ n)⁻¹ :=
          (pow_two _).trans (congrArg₂ (· * ·) h0 h1)
      _ = 1 := mul_inv_cancel₀ (zpow_ne_zero n RatFunc.X_ne_zero)

/-- The adjoint representation of `Ŭ_q(sl₂)` on generators. -/
def adjointGen : Generator (Fin 1) (Fin 1) → Matrix (Fin 3) (Fin 3) (RatFunc k)
  | .E _ => !![0, RatFunc.X + RatFunc.X⁻¹, 0; 0, 0, RatFunc.X + RatFunc.X⁻¹; 0, 0, 0]
  | .F _ => !![0, 0, 0; 1, 0, 0; 0, 1, 0]
  | .K m => Matrix.diagonal ![RatFunc.X ^ m 0, 1, RatFunc.X ^ (-m 0)]

/-- `Ŭ_q(sl₂)` has the three-dimensional representation on which `K` of the fundamental weight has
the eigenvalues `v, 1, v⁻¹`.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem uqSimplyConnected_sl2_adjointRep :
    ∃ ρ : UqSimplyConnected k gramSl2 →ₐ[RatFunc k] Matrix (Fin 3) (Fin 3) (RatFunc k),
      ρ (E 0) = adjointGen k (.E 0) ∧ ρ (F 0) = adjointGen k (.F 0) ∧
        ∀ m, ρ (K m) = adjointGen k (.K m) := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (adjointGen k), ?_⟩,
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    fun m => (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩
  intro x y h
  cases h with
  | K_zero =>
    simp only [map_one, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;> simp [adjointGen]
  | K_add m n =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, adjointGen, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a; fin_cases a <;> simp [zpow_add₀ hX, mul_comm]
  | K_E m i =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [adjointGen, Matrix.mul_apply, Fin.sum_univ_three, ratParam,
        Units.val_zpow_eq_zpow_val, Matrix.vecMul, dotProduct, gramSl2, fundamentalPairing]
    all_goals field_simp
  | K_F m i =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [adjointGen, Matrix.mul_apply, Fin.sum_univ_three, ratParam,
        Units.val_zpow_eq_zpow_val, Matrix.vecMul, dotProduct, gramSl2, fundamentalPairing]
    all_goals field_simp
  | E_F i j =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, if_true]
    have hd : adjointGen k (.K (cartanOfGram gramSl2 0)) -
        adjointGen k (.K (-cartanOfGram gramSl2 0)) =
        ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹) •
          (adjointGen k (.E 0) * adjointGen k (.F 0) -
            adjointGen k (.F 0) * adjointGen k (.E 0)) := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [adjointGen, Matrix.mul_apply, Fin.sum_univ_three, cartanOfGram, gramSl2]
      all_goals field_simp
      all_goals ring
    have hc : (((ratParam k ^ (gramSl2 0 0 / 2) : (RatFunc k)ˣ) : RatFunc k) -
        ((ratParam k ^ (-(gramSl2 0 0 / 2)) : (RatFunc k)ˣ) : RatFunc k)) =
          RatFunc.X - RatFunc.X⁻¹ := by
      simp [ratParam, gramSl2]
    rw [hd, hc, smul_smul, inv_mul_cancel₀ (X_sub_inv_ne_zero k), one_smul]
  | serre_E i j h => exact absurd (Subsingleton.elim i j) h
  | serre_F i j h => exact absurd (Subsingleton.elim i j) h

/-- `Ŭ_q(sl₂)` is not trivial: `E ≠ 0`, `F ≠ 0`, and `K` of the fundamental weight is no power of
`K` of the root, twice that weight.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem uqSimplyConnected_sl2_ne :
    (E 0 : UqSimplyConnected k gramSl2) ≠ 0 ∧ (F 0 : UqSimplyConnected k gramSl2) ≠ 0 ∧
      ∀ n : ℤ, (K (fun _ => 1) : UqSimplyConnected k gramSl2) ≠ K (fun _ => 2 * n) := by
  obtain ⟨ρ, hE, hF, hK⟩ := uqSimplyConnected_sl2_adjointRep k
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨fun h => ?_, fun h => ?_, fun n h => ?_⟩
  · have h1 := congrFun (congrFun (hE.symm.trans ((congrArg ρ h).trans (map_zero ρ))) 0) 1
    simp [adjointGen] at h1
    refine X_pow_ne_one k (n := 4) (by norm_num) ?_
    field_simp at h1
    linear_combination (RatFunc.X ^ 2 - 1) * h1
  · have h1 := congrFun (congrFun (hF.symm.trans ((congrArg ρ h).trans (map_zero ρ))) 1) 0
    simp [adjointGen] at h1
  · have h1 := congrFun (congrFun ((hK _).symm.trans ((congrArg ρ h).trans (hK _))) 0) 0
    simp [adjointGen] at h1
    have hd : (2 * n - 1).natAbs ≠ 0 := by omega
    refine X_pow_ne_one k hd ?_
    have h2 : (RatFunc.X : RatFunc k) ^ (2 * n - 1) = 1 := by
      rw [zpow_sub₀ hX, ← h1, zpow_one, div_self hX]
    rcases Int.natAbs_eq (2 * n - 1) with h3 | h3 <;> rw [h3] at h2
    · exact_mod_cast h2
    · rw [zpow_neg, inv_eq_one] at h2
      exact_mod_cast h2

/-- In `Ŭ_q(sl₂)` the fundamental weight scales `E` by `v`, half as much as the root does.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem uqSimplyConnected_sl2_K_mul_E :
    (K (fun _ => 1) * E 0 : UqSimplyConnected k gramSl2) =
      (RatFunc.X : RatFunc k) • (E 0 * K (fun _ => 1)) := by
  rw [PrepWitness.K_mul_E]
  congr 1
  simp [ratParam, Matrix.vecMul, dotProduct, gramSl2]

/-- The Gram matrix of `sl₂` with the form scaled so that the root has square length `4`. -/
def gramSl2Long : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 4

/-- For a root of square length `4`, the long root of `B₂`, the fundamental weight scales `E` by
`v²`.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem uqSimplyConnected_long_K_mul_E :
    (K (fun _ => 1) * E 0 : UqSimplyConnected k gramSl2Long) =
      (RatFunc.X : RatFunc k) ^ 2 • (E 0 * K (fun _ => 1)) := by
  rw [PrepWitness.K_mul_E]
  congr 1

/-- Where `-1` has a square root `i`, `Ŭ_q(sl₂)` has the one-dimensional representation
`K ϖ ↦ i`: the fundamental weight is a square root of the root.
Catalogue: qt-def-simply-connected-quantum-group. -/
theorem uqSimplyConnected_sl2_character (i : k) (hi : i * i = -1) :
    ∃ χ : UqSimplyConnected k gramSl2 →ₐ[RatFunc k] RatFunc k,
      χ (E 0) = 0 ∧ χ (F 0) = 0 ∧ χ (K (fun _ => 1)) = RatFunc.C i := by
  have hi0 : RatFunc.C i ≠ 0 := fun h => by
    have h' : i = 0 := RatFunc.C.injective (h.trans (map_zero RatFunc.C).symm)
    simp [h'] at hi
  have h4 : RatFunc.C i * RatFunc.C i = (-1 : RatFunc k) := by rw [← map_mul, hi, map_neg, map_one]
  refine ⟨RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) fun g => match g with
      | .E _ => 0
      | .F _ => 0
      | .K m => RatFunc.C i ^ m 0, ?_⟩,
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)).trans
      (zpow_one _)⟩
  intro x y h
  cases h with
  | K_zero => simp
  | K_add m n => simp [zpow_add₀ hi0]
  | K_E m j => simp
  | K_F m j => simp
  | E_F a b =>
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, if_true, mul_zero, sub_self]
    simp [cartanOfGram, gramSl2, zpow_ofNat, pow_two, h4]
  | serre_E a b h => exact absurd (Subsingleton.elim a b) h
  | serre_F a b h => exact absurd (Subsingleton.elim a b) h

/-- Every Drinfeld–Jimbo quantum group has a Chevalley involution.
Checks: qt-def-chevalley-cartan-involution-of-a-quantum-group. -/
theorem nonempty_chevalleyInvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A P C : Matrix ι ι ℤ) : Nonempty (ChevalleyInvolution k A P C) :=
  ⟨PrepWitness.chevalley k A P C⟩

/-- In the natural representation of `U_q(sl₂)` the Chevalley involution is conjugation by the
antidiagonal permutation matrix.
Checks: qt-def-chevalley-cartan-involution-of-a-quantum-group. -/
theorem ChevalleyInvolution.natRep_conj (ω : ChevalleyInvolution k gramSl2 gramSl2 1)
    (ρ : UqRoot k gramSl2 →ₐ[RatFunc k] Matrix (Fin 2) (Fin 2) (RatFunc k))
    (hE : ρ (E 0) = natGen k (.E 0)) (hF : ρ (F 0) = natGen k (.F 0))
    (hK : ∀ m, ρ (K m) = natGen k (.K m)) (x : UqRoot k gramSl2) :
    ρ (ω.toAlgEquiv x) = !![0, 1; 1, 0] * ρ x * !![0, 1; 1, 0] := by
  have hS : (!![0, 1; 1, 0] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (RatFunc k)) = 1 := by
    simp [Matrix.one_fin_two]
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) _ x
  induction z using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, Matrix.one_fin_two]
  | grade1 g =>
    cases g with
    | E i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (congrArg ρ (ω.map_E 0)).trans (hF.trans (by
        rw [show ρ (RingQuot.mkAlgHom _ _ _) = _ from hE]
        simp [natGen]))
    | F i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (congrArg ρ (ω.map_F 0)).trans (hE.trans (by
        rw [show ρ (RingQuot.mkAlgHom _ _ _) = _ from hF]
        simp [natGen]))
    | K m =>
      exact (congrArg ρ (ω.map_K m)).trans ((hK _).trans (by
        rw [show ρ (RingQuot.mkAlgHom _ _ _) = _ from hK m]
        simp [natGen]))
  | mul a b ha hb =>
    simp only [map_mul, ha, hb, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc !![0, 1; 1, 0] !![0, 1; 1, 0], hS, Matrix.one_mul]
  | add a b ha hb => simp only [map_add, ha, hb, Matrix.mul_add, Matrix.add_mul]

/-- The root vectors and the torus generate the quantum group as an algebra: besides the elements
`E i`, `F i` and `K μ` no further generator is adjoined. -/
theorem adjoin_E_F_K_eq_top {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℤ) (P : Matrix κ ι ℤ) (C : Matrix ι κ ℤ) :
    Algebra.adjoin (RatFunc k)
      (Set.range (E : ι → DrinfeldJimbo k A P C) ∪ Set.range F ∪ Set.range K) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) _ x
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 g =>
    cases g with
    | E i => exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
    | F i => exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    | K m => exact Algebra.subset_adjoin (Or.inr ⟨m, rfl⟩)
  | mul a b ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb

end Examples

end QuantumGroup.DrinfeldJimbo
