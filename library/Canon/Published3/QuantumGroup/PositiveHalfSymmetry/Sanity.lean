/-
Tests for the symmetries of the positive half of a quantum group.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Action.ConjAct
import Canon.Published3.QuantumGroup.PositiveHalfSymmetry
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.PBW.AntiInvolution

/-!
# Tests for the symmetries of the positive half

* The adjoint action of `K_μ` multiplies `θ_i` by `q ^ (μ, α_i)`, is additive in `μ`, is
  conjugation by `K_μ` in the quantum group, and is not trivial in type `A₁`.
* The antiautomorphism `σ` fixes the generators, is the only such antihomomorphism, reverses words
  and is an involution.  It is the restriction of the antiinvolution `σ` of the quantum group.  In
  type `A₂` it sends `θ_0 θ_1` to the different element `θ_1 θ_0`.
-/

noncomputable section

namespace Published3.QuantumGroup.PositiveHalfSymmetrySanity

open _root_.QuantumGroup PositiveHalf

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I}

/-! ### The adjoint action of the torus -/

/-- Value: the adjoint action of `K_μ` multiplies `θ_i` by `q ^ (μ, α_i)`. -/
theorem torusAct_theta (R : LatticeDatum C Λ) (μ : Λ) (i : I) :
    torusAct k q R μ (theta k q C i) = ((q ^ R.pairing i μ : kˣ) : k) • theta k q C i :=
  lift_theta ..

/-- Property: the adjoint action is additive in `μ`. -/
theorem torusAct_add (R : LatticeDatum C Λ) (μ ν : Λ) (x : PositiveHalf k q C) :
    torusAct k q R (μ + ν) x = torusAct k q R μ (torusAct k q R ν x) := by
  have h : (torusAct k q R (μ + ν)).toAlgHom =
      (torusAct k q R μ).toAlgHom.comp (torusAct k q R ν).toAlgHom := hom_ext fun i => by
    change torusAct k q R (μ + ν) _ = torusAct k q R μ (torusAct k q R ν _)
    rw [torusAct_theta, torusAct_theta, map_smul, torusAct_theta, smul_smul, ← Units.val_mul,
      ← zpow_add, map_add, add_comm]
  exact DFunLike.congr_fun h x

/-- Link: under the embedding `θ_i ↦ E_i` into the quantum group with generators `E_i`, `F_i` and
`K_μ`, the action is conjugation by `K_μ`. -/
theorem serreToE_torusAct (R : LatticeDatum C Λ) (μ : Λ) (x : PositiveHalf k q C) :
    Uq.serreToE k q R (torusAct k q R μ x) =
      Uq.K k q R μ * Uq.serreToE k q R x * Uq.K k q R (-μ) := by
  let c : (Uq k q R)ˣ := ⟨Uq.K k q R μ, Uq.K k q R (-μ), Uq.K_mul_K_neg μ, Uq.K_neg_mul_K μ⟩
  let f : PositiveHalf k q C →ₐ[k] Uq k q R := Uq.serreToE k q R
  have h : f.comp (torusAct k q R μ).toAlgHom =
      ((MulSemiringAction.toAlgEquiv k (Uq k q R) (ConjAct.toConjAct c)).toAlgHom).comp f :=
    hom_ext fun i => by
      change f (torusAct k q R μ (theta k q C i)) = Uq.K k q R μ * f _ * Uq.K k q R (-μ)
      have hi : f (theta k q C i) = Uq.E k q R i := Uq.serreToE_serreGen k q R i
      rw [torusAct_theta, map_smul, hi, Uq.K_mul_E, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg,
        mul_one]
  exact DFunLike.congr_fun h x

/-- In type `A₁` the powers of the generator `θ` are linearly independent, over every field and at
every parameter: in particular `θ ≠ 0`. -/
theorem typeA_one_theta_ne_zero : theta k q (CartanDatum.typeA 1) 0 ≠ 0 := fun h => by
  have h1 := congrArg (lift k q (CartanDatum.typeA 1) (fun _ => (Polynomial.X : Polynomial k))
    fun i j hij => (hij (Subsingleton.elim i j)).elim) h
  rw [lift_theta, map_zero] at h1
  exact Polynomial.X_ne_zero h1

/-- Non-example: over `ℚ` at `q = 2`, in type `A₁` on the root lattice, the adjoint action of
`K_α` multiplies `θ` by `4`, and so is not the identity. -/
theorem typeA_one_torusAct_ne :
    torusAct ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1))
        (Finsupp.single 0 1) (theta _ _ _ 0) = (4 : ℚ) • theta _ _ _ 0 ∧
      torusAct ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1))
        (Finsupp.single 0 1) (theta _ _ _ 0) ≠ theta _ _ _ 0 := by
  have hp : (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 (Finsupp.single 0 1) = 2 :=
    Uq.pairing_root_self 0
  have h : torusAct ℚ (Units.mk0 2 two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1))
      (Finsupp.single 0 1) (theta _ _ _ 0) = (4 : ℚ) • theta _ _ _ 0 := by
    rw [torusAct_theta, hp]
    norm_num
  refine ⟨h, fun h' => typeA_one_theta_ne_zero (Units.mk0 (2 : ℚ) two_ne_zero) ?_⟩
  have h1 : (3 : ℚ) • theta ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 1) 0 = 0 := by
    rw [show (3 : ℚ) = 4 - 1 by norm_num, sub_smul, one_smul, ← h, h', sub_self]
  exact (smul_eq_zero.mp h1).resolve_left three_ne_zero

/-! ### The antiautomorphism `σ` -/

/-- Value: `σ` fixes the generators. -/
theorem unop_sigma_theta (i : I) : (sigma k q C (theta k q C i)).unop = theta k q C i :=
  congrArg MulOpposite.unop (lift_theta ..)

/-- Property: `σ` reverses products. -/
theorem unop_sigma_mul (x y : PositiveHalf k q C) :
    (sigma k q C (x * y)).unop = (sigma k q C y).unop * (sigma k q C x).unop := by
  rw [map_mul, MulOpposite.unop_mul]

/-- Property: `σ` is an involution. -/
theorem unop_sigma_unop_sigma (x : PositiveHalf k q C) :
    (sigma k q C (sigma k q C x).unop).unop = x :=
  DFunLike.congr_fun (opComm_sigmaHom_comp k q C) x

/-- Property: `σ` is the only antihomomorphism that fixes the generators. -/
theorem eq_sigma (f : PositiveHalf k q C →ₐ[k] (PositiveHalf k q C)ᵐᵒᵖ)
    (hf : ∀ i, f (theta k q C i) = MulOpposite.op (theta k q C i)) (x : PositiveHalf k q C) :
    f x = sigma k q C x :=
  DFunLike.congr_fun (hom_ext (g := (sigma k q C).toAlgHom) fun i =>
    (hf i).trans (MulOpposite.unop_injective (unop_sigma_theta q i)).symm) x

/-- Link: the embedding `θ_i ↦ E_i` into the quantum group takes `σ` to the antiinvolution `σ` of
the quantum group, which is `Published3.QuantumGroup.sigma`. -/
theorem serreToE_unop_sigma (R : LatticeDatum C Λ) (x : PositiveHalf k q C) :
    Uq.serreToE k q R (sigma k q C x).unop = Uq.sigma k q R (Uq.serreToE k q R x) := by
  let f : PositiveHalf k q C →ₐ[k] Uq k q R := Uq.serreToE k q R
  have h : (AlgHom.op f).comp (sigma k q C).toAlgHom = (Uq.sigmaHom k q R).comp f :=
    hom_ext fun i => MulOpposite.unop_injective <| by
      have hi : f (theta k q C i) = Uq.E k q R i := Uq.serreToE_serreGen k q R i
      change f (sigma k q C (theta k q C i)).unop = Uq.sigma k q R (f (theta k q C i))
      rw [unop_sigma_theta, hi, Uq.sigma_E]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun h x)

/-- Value: `σ` reverses every word in the generators. -/
theorem unop_sigma_word (w : List I) :
    (sigma k q C (w.map (theta k q C)).prod).unop = (w.reverse.map (theta k q C)).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, unop_sigma_mul, ih, unop_sigma_theta,
      List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]

/-- In type `A₂` the generators `θ_0` and `θ_1` do not commute, over every field and at every
parameter: the matrix units `e₀₁` and `e₁₂` satisfy the quantum Serre relations. -/
theorem typeA_two_mul_ne :
    theta k q (CartanDatum.typeA 2) 0 * theta k q (CartanDatum.typeA 2) 1 ≠
      theta k q (CartanDatum.typeA 2) 1 * theta k q (CartanDatum.typeA 2) 0 := by
  intro h
  let m : Fin 2 → Matrix (Fin 3) (Fin 3) k := ![Matrix.single 0 1 1, Matrix.single 1 2 1]
  have hm : ∀ i j, i ≠ j → qSerre k (q ^ (CartanDatum.typeA 2).d i)
      ((CartanDatum.typeA 2).serreExp i j) (m i) (m j) = 0 := fun i j hij => by
    have he : (CartanDatum.typeA 2).serreExp i j = 2 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    rw [he, qSerre, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [m, pow_two]
  have h1 := congrArg (lift k q (CartanDatum.typeA 2) m hm) h
  rw [map_mul, map_mul, lift_theta, lift_theta] at h1
  have h2 := congrFun (congrFun h1 0) 2
  simp [m] at h2

/-- Non-example: in type `A₂` the antiautomorphism `σ` sends `θ_0 θ_1` to `θ_1 θ_0`; so it is not
the identity, and it does not preserve products. -/
theorem typeA_two_sigma_ne :
    (sigma k q (CartanDatum.typeA 2) (theta k q _ 0 * theta k q _ 1)).unop =
        theta k q _ 1 * theta k q _ 0 ∧
      (sigma k q (CartanDatum.typeA 2) (theta k q _ 0 * theta k q _ 1)).unop ≠
        theta k q _ 0 * theta k q _ 1 := by
  have h : (sigma k q (CartanDatum.typeA 2) (theta k q _ 0 * theta k q _ 1)).unop =
      theta k q _ 1 * theta k q _ 0 := by
    rw [unop_sigma_mul, unop_sigma_theta, unop_sigma_theta]
  exact ⟨h, fun h' => typeA_two_mul_ne q (h'.symm.trans h)⟩

end Published3.QuantumGroup.PositiveHalfSymmetrySanity

end
