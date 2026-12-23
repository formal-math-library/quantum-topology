/-
Tests for the bar involutions of Lusztig's algebras `'f` and `f`.
-/
import Canon.QuantumGroup.BarInvolution
import Canon.QuantumGroup.LusztigAlgebra.Sanity
import Canon.KLR.GraphCartanDatum
import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Basic
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.RatFuncInv

/-!
# Tests for the bar involutions of `'f` and `f`

* On the free algebra `'f`: the map is `Σ c_m m ↦ Σ c̄_m m` on linear combinations of monomials,
  it sends `q ^ n` to `q ^ (-n)`, fixes the generators and the monomials, is antilinear and is its
  own inverse; it is the ring homomorphism `QuantumGroup.LusztigFree.bar`.
* On `f`: the map is induced by the one of `'f`, it sends `q ^ n` to `q ^ (-n)`, fixes the images
  of the monomials, is antilinear, is its own inverse, and is the only antilinear additive map
  fixing the images of the monomials; it is the ring homomorphism
  `QuantumGroup.LusztigAlgebraB.bar`.
* It is not linear over `ℚ(q)` and is not the identity: `q θ_i ↦ q⁻¹ θ_i ≠ q θ_i`.
* For the Cartan datum of a graph, the setting of the source, `q θ_i θ_j ↦ q⁻¹ θ_i θ_j`; for the
  graph with one vertex, `q ↦ q⁻¹` and `q⁻³ θ² ↦ q³ θ²`.
* The declaration `QuantumGroup.barInvolution` of the free algebra over a commutative ring with an
  involution gives the bar involution of `'f` back over `ℚ(q)`.
-/

namespace QuantumGroup.BarInvolutionSanity

open LusztigAlgebraB FreeAlgebra

variable {I : Type*}

/-! ### The bar involution of the free algebra `'f` -/

section Free

/-- **Link**: the ring automorphism of `'f` is the ring homomorphism `LusztigFree.bar`. -/
theorem free_barInvolution_apply (x : FreeAlgebra (RatFunc ℚ) I) :
    LusztigFree.barInvolution x = LusztigFree.bar x :=
  rfl

/-- The generators `θ_i` are fixed. -/
theorem free_barInvolution_ι (i : I) :
    LusztigFree.barInvolution (ι (RatFunc ℚ) i) = ι (RatFunc ℚ) i :=
  LusztigFree.bar_ι i

/-- Every monomial `θ_{i₁} ⋯ θ_{iₖ}` is fixed. -/
theorem free_barInvolution_word (w : List I) :
    LusztigFree.barInvolution (LusztigFree.word w) = LusztigFree.word w :=
  LusztigFree.bar_word w

/-- The map is antilinear: `(a x)‾ = ā x̄`, where `ā(q) = a(q⁻¹)`. -/
theorem free_barInvolution_smul (a : RatFunc ℚ) (x : FreeAlgebra (RatFunc ℚ) I) :
    LusztigFree.barInvolution (a • x) = ratFuncBar a • LusztigFree.barInvolution x :=
  LusztigFree.bar_smul a x

/-- **The formula of the source**: `Σ c_m m ↦ Σ c̄_m m` for a linear combination of monomials. -/
theorem free_barInvolution_sum (s : Finset (List I)) (c : List I → RatFunc ℚ) :
    LusztigFree.barInvolution (∑ w ∈ s, c w • LusztigFree.word w) =
      ∑ w ∈ s, ratFuncBar (c w) • LusztigFree.word w := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [free_barInvolution_smul, free_barInvolution_word]

/-- **Value**: `q ^ n ↦ q ^ (-n)` for every integer `n`. -/
theorem free_barInvolution_X_zpow (n : ℤ) :
    LusztigFree.barInvolution
        (algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) ((RatFunc.X : RatFunc ℚ) ^ n)) =
      algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) ((RatFunc.X : RatFunc ℚ) ^ (-n)) := by
  rw [free_barInvolution_apply, LusztigFree.bar_algebraMap, ratFuncBar_X_zpow]

/-- Applying the map twice gives the identity. -/
theorem free_barInvolution_barInvolution (x : FreeAlgebra (RatFunc ℚ) I) :
    LusztigFree.barInvolution (LusztigFree.barInvolution x) = x :=
  LusztigFree.bar_bar x

/-- The map is its own inverse. -/
theorem free_barInvolution_symm :
    (LusztigFree.barInvolution (I := I)).symm = LusztigFree.barInvolution :=
  rfl

/-- The map preserves the radical of Lusztig's form, in both directions. -/
theorem free_barInvolution_mem_formRadical_iff (C : CartanDatum I)
    (x : FreeAlgebra (RatFunc ℚ) I) :
    LusztigFree.barInvolution x ∈ LusztigFree.formRadical C ↔ x ∈ LusztigFree.formRadical C := by
  refine ⟨fun h => ?_, LusztigFree.bar_mem_radical C⟩
  have h2 := LusztigFree.bar_mem_radical C h
  rwa [free_barInvolution_apply, LusztigFree.bar_bar] at h2

end Free

/-! ### The bar involution of `f` -/

section Quotient

variable (C : CartanDatum I)

/-- **The induced map**: the class of `x` goes to the class of `x̄`. -/
theorem barInvolution_mk (x : FreeAlgebra (RatFunc ℚ) I) :
    LusztigAlgebraB.barInvolution C (mk C x) = mk C (LusztigFree.barInvolution x) :=
  rfl

/-- **Link**: the ring automorphism of `f` is the ring homomorphism `LusztigAlgebraB.bar`. -/
theorem barInvolution_apply (x : LusztigAlgebraB C) :
    LusztigAlgebraB.barInvolution C x = LusztigAlgebraB.bar C x := by
  induction x using LusztigAlgebraB.induction_on with
  | h a => rw [barInvolution_mk, bar_mk, free_barInvolution_apply]

/-- The generators `θ_i` of `f` are fixed. -/
theorem barInvolution_theta (i : I) : LusztigAlgebraB.barInvolution C (theta C i) = theta C i := by
  rw [barInvolution_apply, bar_theta]

/-- The image in `f` of every monomial `θ_{i₁} ⋯ θ_{iₖ}` is fixed. -/
theorem barInvolution_mk_word (w : List I) :
    LusztigAlgebraB.barInvolution C (mk C (LusztigFree.word w)) = mk C (LusztigFree.word w) := by
  rw [barInvolution_mk, free_barInvolution_word]

/-- The map is antilinear: `(a x)‾ = ā x̄`, where `ā(q) = a(q⁻¹)`. -/
theorem barInvolution_smul (a : RatFunc ℚ) (x : LusztigAlgebraB C) :
    LusztigAlgebraB.barInvolution C (a • x) = ratFuncBar a • LusztigAlgebraB.barInvolution C x := by
  rw [barInvolution_apply, barInvolution_apply, bar_smul]

/-- **Value**: `q ^ n ↦ q ^ (-n)` for every integer `n`. -/
theorem barInvolution_X_zpow (n : ℤ) :
    LusztigAlgebraB.barInvolution C
        (algebraMap (RatFunc ℚ) (LusztigAlgebraB C) ((RatFunc.X : RatFunc ℚ) ^ n)) =
      algebraMap (RatFunc ℚ) (LusztigAlgebraB C) ((RatFunc.X : RatFunc ℚ) ^ (-n)) := by
  rw [barInvolution_apply, bar_algebraMap, ratFuncBar_X_zpow]

/-- `Σ c_m m ↦ Σ c̄_m m` for a linear combination of images of monomials. -/
theorem barInvolution_sum (s : Finset (List I)) (c : List I → RatFunc ℚ) :
    LusztigAlgebraB.barInvolution C (∑ w ∈ s, c w • mk C (LusztigFree.word w)) =
      ∑ w ∈ s, ratFuncBar (c w) • mk C (LusztigFree.word w) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [barInvolution_smul, barInvolution_mk_word]

/-- Applying the map twice gives the identity. -/
theorem barInvolution_barInvolution (x : LusztigAlgebraB C) :
    LusztigAlgebraB.barInvolution C (LusztigAlgebraB.barInvolution C x) = x := by
  rw [barInvolution_apply, barInvolution_apply, bar_bar]

/-- The map is its own inverse. -/
theorem barInvolution_symm :
    (LusztigAlgebraB.barInvolution C).symm = LusztigAlgebraB.barInvolution C :=
  RingEquiv.ext fun x =>
    (LusztigAlgebraB.barInvolution C).symm_apply_eq.2 (barInvolution_barInvolution C x).symm

/-- **Uniqueness**: an additive map of `f` that is antilinear and fixes the image of every
monomial is the bar involution. -/
theorem eq_barInvolution_of_antilinear (ψ : LusztigAlgebraB C →+ LusztigAlgebraB C)
    (hψ : ∀ (a : RatFunc ℚ) (x : LusztigAlgebraB C), ψ (a • x) = ratFuncBar a • ψ x)
    (hw : ∀ w : List I, ψ (mk C (LusztigFree.word w)) = mk C (LusztigFree.word w))
    (x : LusztigAlgebraB C) : ψ x = LusztigAlgebraB.barInvolution C x := by
  induction x using LusztigAlgebraB.induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w => rw [hw, barInvolution_mk_word]
    | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | hsmul a x hx => rw [map_smul, hψ, barInvolution_smul, hx]

/-- **Value**: `q θ_i ↦ q⁻¹ θ_i`. -/
theorem barInvolution_X_smul_theta (i : I) :
    LusztigAlgebraB.barInvolution C ((RatFunc.X : RatFunc ℚ) • theta C i) =
      (RatFunc.X : RatFunc ℚ)⁻¹ • theta C i := by
  rw [barInvolution_smul, barInvolution_theta, ratFuncBar_X]

/-- **Not linear**: `q θ_i` does not go to `q θ̄_i`. -/
theorem barInvolution_X_smul_theta_ne (i : I) :
    LusztigAlgebraB.barInvolution C ((RatFunc.X : RatFunc ℚ) • theta C i) ≠
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.barInvolution C (theta C i) := by
  rw [barInvolution_X_smul_theta, barInvolution_theta]
  intro h
  have h2 : ((RatFunc.X : RatFunc ℚ)⁻¹ - RatFunc.X) • theta C i = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · refine ratFunc_X_pow_ne_one (n := 2) two_ne_zero ?_
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h4 : (RatFunc.X : RatFunc ℚ)⁻¹ = RatFunc.X := sub_eq_zero.1 h3
    rw [sq]
    nth_rewrite 1 [← h4]
    exact inv_mul_cancel₀ hX
  · exact LusztigAlgebraSanity.theta_ne_zero C i h3

/-- **Not the identity**: the bar involution moves `q θ_i`. -/
theorem barInvolution_ne_refl [Nonempty I] :
    LusztigAlgebraB.barInvolution C ≠ RingEquiv.refl (LusztigAlgebraB C) := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  refine barInvolution_X_smul_theta_ne C i ?_
  rw [h, RingEquiv.refl_apply, RingEquiv.refl_apply]

end Quotient

/-! ### The setting of the source: the Cartan datum of a graph -/

section Graph

open KLRAlgebra

variable (G : SimpleGraph I)

/-- **Example**: in Lusztig's algebra `f` of a graph, `q θ_i θ_j ↦ q⁻¹ θ_i θ_j`. -/
theorem graph_barInvolution_X_smul_theta_mul_theta (i j : I) :
    LusztigAlgebraB.barInvolution (graphCartanDatum G)
        ((RatFunc.X : RatFunc ℚ) • (theta (graphCartanDatum G) i *
          theta (graphCartanDatum G) j)) =
      (RatFunc.X : RatFunc ℚ)⁻¹ • (theta (graphCartanDatum G) i *
        theta (graphCartanDatum G) j) := by
  rw [barInvolution_smul, map_mul, barInvolution_theta, barInvolution_theta, ratFuncBar_X]

/-- **Example**: in Lusztig's algebra `f` of a graph the element
`θ_i² θ_j - (q + q⁻¹) θ_i θ_j θ_i + θ_j θ_i²` is fixed, since `q + q⁻¹` is fixed. -/
theorem graph_barInvolution_serre (i j : I) :
    LusztigAlgebraB.barInvolution (graphCartanDatum G)
        (theta (graphCartanDatum G) i ^ 2 * theta (graphCartanDatum G) j -
          ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
            (theta (graphCartanDatum G) i * theta (graphCartanDatum G) j *
              theta (graphCartanDatum G) i) +
          theta (graphCartanDatum G) j * theta (graphCartanDatum G) i ^ 2) =
      theta (graphCartanDatum G) i ^ 2 * theta (graphCartanDatum G) j -
        ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
          (theta (graphCartanDatum G) i * theta (graphCartanDatum G) j *
            theta (graphCartanDatum G) i) +
        theta (graphCartanDatum G) j * theta (graphCartanDatum G) i ^ 2 := by
  rw [map_add, map_sub, barInvolution_smul, map_mul, map_mul, map_mul, map_mul, map_pow,
    barInvolution_theta, barInvolution_theta, map_add, map_inv₀, ratFuncBar_X, inv_inv,
    add_comm (RatFunc.X : RatFunc ℚ)⁻¹]

/-- **Value** in Lusztig's algebra `f` of the graph with one vertex: `q ↦ q⁻¹`. -/
theorem graph_unit_barInvolution_X :
    LusztigAlgebraB.barInvolution (graphCartanDatum (⊥ : SimpleGraph Unit))
        (algebraMap (RatFunc ℚ) (LusztigAlgebraB (graphCartanDatum ⊥)) RatFunc.X) =
      algebraMap (RatFunc ℚ) (LusztigAlgebraB (graphCartanDatum ⊥)) RatFunc.X⁻¹ := by
  have h := barInvolution_X_zpow (graphCartanDatum (⊥ : SimpleGraph Unit)) 1
  rwa [zpow_one, zpow_neg, zpow_one] at h

/-- **Value** in Lusztig's algebra `f` of the graph with one vertex: `q⁻³ θ² ↦ q³ θ²`. -/
theorem graph_unit_barInvolution_X_zpow_smul_theta_sq :
    LusztigAlgebraB.barInvolution (graphCartanDatum (⊥ : SimpleGraph Unit))
        ((RatFunc.X : RatFunc ℚ) ^ (-3 : ℤ) • theta (graphCartanDatum ⊥) () ^ 2) =
      (RatFunc.X : RatFunc ℚ) ^ (3 : ℤ) • theta (graphCartanDatum ⊥) () ^ 2 := by
  rw [barInvolution_smul, map_pow, barInvolution_theta, ratFuncBar_X_zpow, neg_neg]

end Graph

end QuantumGroup.BarInvolutionSanity
