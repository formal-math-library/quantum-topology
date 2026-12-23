import Canon.QuantumGroup.AntipodeCop
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.WeightLattice
import Canon.Lemmas.QuantumGroup.WeightRootDatum
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.Hopf.AntipodeUnique

/-!
# Tests for the antipode of Berenstein–Zelevinsky

The linear map `Uq.antipodeCop` is tested.

* Values and laws, for every lattice datum: it reverses products and fixes `1`; its values on
  the generators, on `K_λ E_i`, and of its square on the generators (`S² E_i = q_i⁻² E_i`, so
  that it is not an involution); it is the only linear map that reverses products with these
  values on the generators.
* The Hopf algebra: it satisfies the two antipode identities for the comultiplication and the
  counit of `Uq.bialgebraCop`, it is the only linear map that does, and it is the antipode of a
  Hopf algebra structure with that bialgebra structure.
* The relation to the instance of the library: it is the inverse of the antipode of
  `Uq.hopfAlgebra`, and hence a bijection.
* The example of quantum `𝔰𝔩₂`: its values in the two-dimensional representation; it differs
  from the antipode of `Uq.hopfAlgebra`, which fails the antipode identity for the
  comultiplication of Berenstein–Zelevinsky.
* The setting of the source: the same over `ℚ(q)`, with `q` the indeterminate and the `K_λ`
  indexed by the weight lattice of a realization.
-/

namespace QuantumGroup.UqAntipodeCopSanity

open scoped TensorProduct

open Uq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The antipode reverses products: `S (x * y) = S y * S x`. -/
theorem antipodeCop_mul (x y : Uq k q R) :
    antipodeCop k q R (x * y) = antipodeCop k q R y * antipodeCop k q R x :=
  (uniqueAntipodeCop k q R).default.2.1 x y

/-- `S 1 = 1`. -/
theorem antipodeCop_one : antipodeCop k q R (1 : Uq k q R) = 1 :=
  (uniqueAntipodeCop k q R).default.2.2.1

/-- `S E_i = -K_{-α_i} E_i`. -/
theorem antipodeCop_E (i : I) :
    antipodeCop k q R (E k q R i) = -(K k q R (-R.root i) * E k q R i) :=
  (uniqueAntipodeCop k q R).default.2.2.2.1 i

/-- `S F_i = -F_i K_{α_i}`. -/
theorem antipodeCop_F (i : I) :
    antipodeCop k q R (F k q R i) = -(F k q R i * K k q R (R.root i)) :=
  (uniqueAntipodeCop k q R).default.2.2.2.2.1 i

/-- `S K_λ = K_{-λ}`. -/
theorem antipodeCop_K (μ : Λ) : antipodeCop k q R (K k q R μ) = K k q R (-μ) :=
  (uniqueAntipodeCop k q R).default.2.2.2.2.2.1 μ

/-- The antipode fixes the scalars. -/
theorem antipodeCop_algebraMap (r : k) :
    antipodeCop k q R (algebraMap k (Uq k q R) r) = algebraMap k (Uq k q R) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, antipodeCop_one]

/-- Uniqueness: a linear map that reverses products, fixes `1` and has the values
`-K_{-α_i} E_i`, `-F_i K_{α_i}`, `K_{-λ}` on the generators is the antipode. -/
theorem eq_antipodeCop (T : Uq k q R →ₗ[k] Uq k q R) (hmul : ∀ x y, T (x * y) = T y * T x)
    (hone : T 1 = 1) (hE : ∀ i, T (E k q R i) = -(K k q R (-R.root i) * E k q R i))
    (hF : ∀ i, T (F k q R i) = -(F k q R i * K k q R (R.root i)))
    (hK : ∀ μ, T (K k q R μ) = K k q R (-μ)) : T = antipodeCop k q R := by
  refine LinearMap.ext fun x => ?_
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [antipodeCop_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, hone]
  | E i => rw [hE, antipodeCop_E]
  | F i => rw [hF, antipodeCop_F]
  | K μ => rw [hK, antipodeCop_K]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [hmul, antipodeCop_mul, hx, hy]

/-- The value on `K_λ E_i`: `S (K_λ E_i) = -K_{-α_i} E_i K_{-λ}`. -/
theorem antipodeCop_K_mul_E (μ : Λ) (i : I) :
    antipodeCop k q R (K k q R μ * E k q R i) =
      -(K k q R (-R.root i) * E k q R i * K k q R (-μ)) := by
  rw [antipodeCop_mul, antipodeCop_E, antipodeCop_K, neg_mul]

/-- The square of the antipode on `E_i`: `S (S E_i) = q_i⁻² E_i`. -/
theorem antipodeCop_antipodeCop_E (i : I) :
    antipodeCop k q R (antipodeCop k q R (E k q R i)) =
      ((q ^ (-(2 * (C.d i : ℤ))) : kˣ) : k) • E k q R i := by
  rw [antipodeCop_E, map_neg, antipodeCop_mul, antipodeCop_E, antipodeCop_K, neg_neg, neg_mul,
    neg_neg, K_mul_E, map_neg, pairing_root_self, smul_mul_assoc, mul_assoc, K_neg_mul_K,
    mul_one]

/-- The square of the antipode on `F_i`: `S (S F_i) = q_i² F_i`. -/
theorem antipodeCop_antipodeCop_F (i : I) :
    antipodeCop k q R (antipodeCop k q R (F k q R i)) =
      ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k) • F k q R i := by
  rw [antipodeCop_F, map_neg, antipodeCop_mul, antipodeCop_F, antipodeCop_K, mul_neg, neg_neg,
    ← mul_assoc, K_mul_F, map_neg, pairing_root_self, neg_neg, smul_mul_assoc, mul_assoc,
    K_neg_mul_K, mul_one]

/-- The square of the antipode fixes the `K_λ`. -/
theorem antipodeCop_antipodeCop_K (μ : Λ) :
    antipodeCop k q R (antipodeCop k q R (K k q R μ)) = K k q R μ := by
  rw [antipodeCop_K, antipodeCop_K, neg_neg]

/-- The antipode identity `∑ S(a₁) a₂ = ε(a) 1` for the comultiplication and the counit of
`Uq.bialgebraCop`. -/
theorem mul'_rTensor_comul (a : Uq k q R) :
    LinearMap.mul' k (Uq k q R)
        ((antipodeCop k q R).rTensor (Uq k q R) ((bialgebraCop k q R).comul a)) =
      algebraMap k (Uq k q R) ((bialgebraCop k q R).counit a) :=
  ((uniqueAntipodeCop k q R).default.2.2.2.2.2.2 a).1

/-- The antipode identity `∑ a₁ S(a₂) = ε(a) 1` for the comultiplication and the counit of
`Uq.bialgebraCop`. -/
theorem mul'_lTensor_comul (a : Uq k q R) :
    LinearMap.mul' k (Uq k q R)
        ((antipodeCop k q R).lTensor (Uq k q R) ((bialgebraCop k q R).comul a)) =
      algebraMap k (Uq k q R) ((bialgebraCop k q R).counit a) :=
  ((uniqueAntipodeCop k q R).default.2.2.2.2.2.2 a).2

/-- The bialgebra `Uq.bialgebraCop` is a Hopf algebra with antipode `Uq.antipodeCop`. -/
theorem exists_hopfAlgebra :
    ∃ H : HopfAlgebra k (Uq k q R),
      H.toBialgebra = bialgebraCop k q R ∧ ∀ x, H.antipode x = antipodeCop k q R x :=
  ⟨{ bialgebraCop k q R with
      antipode := antipodeCop k q R
      mul_antipode_rTensor_comul := LinearMap.ext mul'_rTensor_comul
      mul_antipode_lTensor_comul := LinearMap.ext mul'_lTensor_comul }, rfl, fun _ => rfl⟩

/-- Uniqueness of the antipode: a linear map `T` with `∑ T(a₁) a₂ = ε(a) 1` for the
comultiplication and the counit of `Uq.bialgebraCop` is `Uq.antipodeCop`; no multiplicativity
and no value on a generator is asked. -/
theorem eq_antipodeCop_of_mul'_rTensor (T : Uq k q R →ₗ[k] Uq k q R)
    (hT : ∀ a, LinearMap.mul' k (Uq k q R)
        (T.rTensor (Uq k q R) ((bialgebraCop k q R).comul a)) =
      algebraMap k (Uq k q R) ((bialgebraCop k q R).counit a)) : T = antipodeCop k q R :=
  @Hopf.antipode_unique k (Uq k q R) _ _ (bialgebraCop k q R) T (antipodeCop k q R)
    (LinearMap.ext hT) (LinearMap.ext mul'_lTensor_comul)

/-- The antipode is a left inverse of the antipode of the instance `Uq.hopfAlgebra`. -/
theorem antipodeCop_antipode (x : Uq k q R) :
    antipodeCop k q R ((hopfAlgebra k q R).antipode x) = x := by
  change antipodeCop k q R (Uq.antipode k q R x).unop = x
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      antipodeCop_algebraMap]
  | E i =>
    rw [Uq.antipode_E, MulOpposite.unop_op, map_neg, antipodeCop_mul, antipodeCop_E,
      antipodeCop_K, neg_neg, mul_neg, neg_neg, ← mul_assoc, K_mul_K_neg, one_mul]
  | F i =>
    rw [Uq.antipode_F, MulOpposite.unop_op, map_neg, antipodeCop_mul, antipodeCop_F,
      antipodeCop_K, neg_mul, neg_neg, mul_assoc, K_mul_K_neg, mul_one]
  | K μ => rw [Uq.antipode_K, MulOpposite.unop_op, antipodeCop_K, neg_neg]
  | add x y hx hy => rw [map_add, MulOpposite.unop_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, MulOpposite.unop_mul, antipodeCop_mul, hx, hy]

/-- The antipode is a right inverse of the antipode of the instance `Uq.hopfAlgebra`. -/
theorem antipode_antipodeCop (x : Uq k q R) :
    (hopfAlgebra k q R).antipode (antipodeCop k q R x) = x := by
  have key : ∀ y : Uq k q R, (hopfAlgebra k q R).antipode y = (Uq.antipode k q R y).unop :=
    fun _ => rfl
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [antipodeCop_algebraMap, key, AlgHom.commutes, MulOpposite.algebraMap_apply,
      MulOpposite.unop_op]
  | E i =>
    rw [antipodeCop_E, key, map_neg, map_mul, Uq.antipode_E, Uq.antipode_K, neg_neg,
      MulOpposite.unop_neg, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
      neg_mul, neg_neg, mul_assoc, K_neg_mul_K, mul_one]
  | F i =>
    rw [antipodeCop_F, key, map_neg, map_mul, Uq.antipode_F, Uq.antipode_K,
      MulOpposite.unop_neg, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
      mul_neg, neg_neg, ← mul_assoc, K_neg_mul_K, one_mul]
  | K μ => rw [antipodeCop_K, key, Uq.antipode_K, MulOpposite.unop_op, neg_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy =>
    rw [antipodeCop_mul, key, map_mul, MulOpposite.unop_mul, ← key, ← key, hx, hy]

/-- The antipode is a bijection of `U_q(𝔤)`. -/
theorem bijective_antipodeCop : Function.Bijective (antipodeCop k q R) :=
  ⟨Function.LeftInverse.injective antipode_antipodeCop,
    Function.RightInverse.surjective antipodeCop_antipode⟩

end General

section RankOne

variable {I : Type*} [Unique I] {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I}
variable (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)

/-- In the two-dimensional representation of quantum `𝔰𝔩₂`, with basis the highest weight
vector `e_0` and `e_1 = F e_0`, the element `S E` acts by `-q_i⁻¹` times the matrix of `E`. -/
theorem rootLatticeRep_antipodeCop_E :
    Sl2Weyl.rootLatticeRep q 1 hv
        (antipodeCop k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) default)) =
      -((((q ^ C.d default)⁻¹ : kˣ) : k) • Sl2Weyl.E (q ^ C.d default) 1) := by
  rw [antipodeCop_E, map_neg, map_mul, Sl2Weyl.rootLatticeRep_K_neg_root,
    Sl2Weyl.rootLatticeRep_E]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Sl2Weyl.E_apply, Sl2Weyl.Kinv, Matrix.diagonal_mul]

/-- In the two-dimensional representation of quantum `𝔰𝔩₂` the element `S F` acts by `-q_i`
times the matrix of `F`. -/
theorem rootLatticeRep_antipodeCop_F :
    Sl2Weyl.rootLatticeRep q 1 hv
        (antipodeCop k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) default)) =
      -(((q ^ C.d default : kˣ) : k) • Sl2Weyl.F (q ^ C.d default) 1) := by
  rw [antipodeCop_F, map_neg, map_mul, Sl2Weyl.rootLatticeRep_K_root,
    Sl2Weyl.rootLatticeRep_F]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Sl2Weyl.F_apply, Sl2Weyl.K, Matrix.mul_diagonal]

include hv in
/-- In quantum `𝔰𝔩₂` the antipode of Berenstein–Zelevinsky differs from the antipode of the
instance `Uq.hopfAlgebra` on `E`: the first is `-K⁻¹ E`, the second `-E K⁻¹`. -/
theorem antipodeCop_E_ne_antipode_E :
    antipodeCop k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) default) ≠
      (hopfAlgebra k q (RootDatum.rootLattice C)).antipode
        (E k q (RootDatum.rootLattice C) default) := by
  intro h
  have h1 := congrArg (fun x => Sl2Weyl.rootLatticeRep q 1 hv x 0 1) h
  change _ = Sl2Weyl.rootLatticeRep q 1 hv
    (Uq.antipode k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) default)).unop
      0 1 at h1
  simp only [rootLatticeRep_antipodeCop_E, Uq.antipode_E, MulOpposite.unop_op, map_neg, map_mul,
    Sl2Weyl.rootLatticeRep_E, Sl2Weyl.rootLatticeRep_K_neg_root] at h1
  simp [Sl2Weyl.E_apply, Sl2Weyl.Kinv, Matrix.mul_diagonal] at h1
  exact hv (by simp [Units.val_pow_eq_pow_val, h1])

include hv in
/-- The antipode of the instance `Uq.hopfAlgebra` is not an antipode for the comultiplication
of Berenstein–Zelevinsky: in quantum `𝔰𝔩₂` it fails `∑ S(a₁) a₂ = ε(a) 1` at `a = E`. -/
theorem mul'_rTensor_antipode_comul_E_ne :
    LinearMap.mul' k (Uq k q (RootDatum.rootLattice C))
        (((hopfAlgebra k q (RootDatum.rootLattice C)).antipode).rTensor
          (Uq k q (RootDatum.rootLattice C))
          ((bialgebraCop k q (RootDatum.rootLattice C)).comul
            (E k q (RootDatum.rootLattice C) default))) ≠
      algebraMap k (Uq k q (RootDatum.rootLattice C))
        ((bialgebraCop k q (RootDatum.rootLattice C)).counit
          (E k q (RootDatum.rootLattice C) default)) := by
  intro h
  have key : ∀ y : Uq k q (RootDatum.rootLattice C),
      (hopfAlgebra k q (RootDatum.rootLattice C)).antipode y =
        (Uq.antipode k q (RootDatum.rootLattice C) y).unop := fun _ => rfl
  have hΔ : (bialgebraCop k q (RootDatum.rootLattice C)).comul
      (E k q (RootDatum.rootLattice C) default) = _ := Uq.comulOp_E default
  have hε : (bialgebraCop k q (RootDatum.rootLattice C)).counit
      (E k q (RootDatum.rootLattice C) default) = 0 := Uq.counit_E default
  rw [hΔ, hε, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add,
    LinearMap.mul'_apply, LinearMap.mul'_apply, key, key, Uq.antipode_E, Uq.antipode_K,
    MulOpposite.unop_op, MulOpposite.unop_op, mul_one, map_zero] at h
  have h1 := congrArg (fun x => Sl2Weyl.rootLatticeRep q 1 hv x 0 1) h
  simp only [map_add, map_neg, map_mul, Sl2Weyl.rootLatticeRep_E,
    Sl2Weyl.rootLatticeRep_K_neg_root, map_zero] at h1
  simp [Sl2Weyl.E_apply, Sl2Weyl.Kinv, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  exact hv (by simp [Units.val_pow_eq_pow_val]; linear_combination -h1)

end RankOne

section Generic

/-- The indeterminate `q` of the field `ℚ(q)` of rational functions, as a unit. -/
noncomputable def qX : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- `q - q⁻¹ ≠ 0` in `ℚ(q)`, in type `A₁`. -/
theorem qX_sub_inv_ne_zero :
    ((qX ^ (CartanDatum.typeA 1).d default : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((qX ^ (CartanDatum.typeA 1).d default)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := by
  have h : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [h, pow_one]
  exact val_sub_val_inv_ne_zero qX fun n hn => ratFuncX_zpow_eq_one n hn

/-- The setting of the source: a realization of the Cartan matrix with weight lattice `P`, the
quantized enveloping algebra over `ℚ(q)` with generators `E_i`, `F_i` and `K_λ` for `λ` in `P`.
The antipode has the values `S E_i = -K_{-α_i} E_i`, `S F_i = -F_i K_{α_i}`, `S K_λ = K_{-λ}`,
where `α_i` is the `i`-th simple root of the realization, an element of `P`. -/
theorem antipodeCop_ratFunc {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*}
    [AddCommGroup h] [Module ℂ h] (Rz : Realization C h) :
    (∀ i, ((Rz.rootDatum.root i : Rz.weightLattice) : Module.Dual ℂ h) = Rz.root i) ∧
    (∀ i, antipodeCop (RatFunc ℚ) qX Rz.rootDatum (E (RatFunc ℚ) qX Rz.rootDatum i) =
      -(K (RatFunc ℚ) qX Rz.rootDatum (-Rz.rootDatum.root i) *
        E (RatFunc ℚ) qX Rz.rootDatum i)) ∧
    (∀ i, antipodeCop (RatFunc ℚ) qX Rz.rootDatum (F (RatFunc ℚ) qX Rz.rootDatum i) =
      -(F (RatFunc ℚ) qX Rz.rootDatum i *
        K (RatFunc ℚ) qX Rz.rootDatum (Rz.rootDatum.root i))) ∧
    ∀ γ : Rz.weightLattice,
      antipodeCop (RatFunc ℚ) qX Rz.rootDatum (K (RatFunc ℚ) qX Rz.rootDatum γ) =
        K (RatFunc ℚ) qX Rz.rootDatum (-γ) :=
  ⟨fun i => Rz.coe_rootDatum_root i, antipodeCop_E, antipodeCop_F, antipodeCop_K⟩

/-- Quantum `𝔰𝔩₂` over `ℚ(q)`: the antipode of Berenstein–Zelevinsky is not an involution,
since `S (S E) = q⁻² E ≠ E`, and it is not the antipode of the instance `Uq.hopfAlgebra`. -/
theorem antipodeCop_antipodeCop_E_ratFunc :
    antipodeCop (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))
        (antipodeCop (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))
          (E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0)) ≠
      E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ∧
    antipodeCop (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))
        (E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) ≠
      (hopfAlgebra (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1))).antipode
        (E (RatFunc ℚ) qX (RootDatum.rootLattice (CartanDatum.typeA 1)) 0) := by
  refine ⟨fun h => ?_, antipodeCop_E_ne_antipode_E qX qX_sub_inv_ne_zero⟩
  rw [antipodeCop_antipodeCop_E] at h
  have h1 := congrArg (fun x => Sl2Weyl.rootLatticeRep qX 1 qX_sub_inv_ne_zero x 0 1) h
  simp only [map_smul, Sl2Weyl.rootLatticeRep_E, Matrix.smul_apply] at h1
  have hd : (CartanDatum.typeA 1).d (0 : Fin 1) = 1 := rfl
  simp [Sl2Weyl.E_apply, hd] at h1
  have h2 : qX ^ (-2 : ℤ) = 1 := Units.ext (by simpa using h1)
  exact absurd (ratFuncX_zpow_eq_one (-2) h2) (by norm_num)

end Generic

end QuantumGroup.UqAntipodeCopSanity
