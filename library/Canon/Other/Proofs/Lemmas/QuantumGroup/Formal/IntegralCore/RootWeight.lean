import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.LegAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Ext

/-!
# Weights in `U_√ℏ` and exponentials of Cartan elements

An element of `U_√ℏ` has weight `γ` in the root lattice when the bracket with each `H i` multiplies
it by the value of the `i`-th coroot on `γ`. An exponential of Cartan elements acts, under any
continuous action of a tensor power, by the exponential of the action of its exponent; in
particular `K γ` moves past an element of weight `δ` at the cost of `v ^ (γ, δ)`.

## Main definitions

* `Canon.FormalQuantumGroup.IsRootWeight`: the weight of an element.

## Main statements

* `Canon.FormalQuantumGroup.apply_rootMk_expSeries`: actions of exponentials.
* `Canon.FormalQuantumGroup.IsRootWeight.K_mul`: moving a `K γ` past a weight element.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

section Exp

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a a' : I → I → ℤ} {d d' : I → kˣ}
  {N M : ℕ}

/-- An exponential in `√ℏ` is the sum of the powers of its exponent over their factorials. -/
theorem hasAdicSum_rootMk_expSeries (y : ⨂[k] _ : Fin N, Free I k) :
    HasAdicSum (X : PowerSeries k)
      (fun n : ℕ ↦ ((X : PowerSeries k) ^ (2 * n) *
        PowerSeries.C (algebraMap ℚ k ((n.factorial : ℚ)⁻¹))) • rootMk a d N (C y) ^ n)
      (rootMk a d N (HAdic.squareParameter (k := k) (expSeries (k := k) y))) := by
  classical
  intro P
  refine ⟨Finset.range P, fun s hs ↦ ?_⟩
  have hdvd : (X : PowerSeries (⨂[k] _ : Fin N, Free I k)) ^ P ∣
      HAdic.squareParameter (k := k) (expSeries (k := k) y) -
        ∑ n ∈ s, X ^ (2 * n) * C (algebraMap ℚ k ((n.factorial : ℚ)⁻¹) • y ^ n) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum, HAdic.coeff_squareParameter, sub_eq_zero]
    rcases m.even_or_odd' with ⟨j, rfl | rfl⟩
    · rw [if_pos (even_two_mul j), Nat.mul_div_cancel_left j two_pos,
        Finset.sum_eq_single_of_mem j (hs (Finset.mem_range.2 (by omega)))]
      · simp [expSeries]
      · intro n _ hne
        rw [coeff_X_pow_mul', coeff_C]
        split_ifs <;> first | rfl | omega
    · rw [if_neg (by simp), Finset.sum_eq_zero]
      intro n _
      rw [coeff_X_pow_mul', coeff_C]
      split_ifs <;> first | rfl | omega
  obtain ⟨v, hv⟩ := hdvd
  refine ⟨rootMk a d N v, ?_⟩
  rw [X_pow_smul_rootMk, ← hv, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [Algebra.smul_def, algebraMap_rootPower, ← map_pow (rootMk a d N), ← map_mul]
  congr 1
  rw [map_mul, map_pow, ← map_pow C, mul_assoc]
  congr 1
  · simp [scalarSeries]
  · rw [scalarSeries, PowerSeries.map_C, ← map_mul]
    exact congrArg _ (Algebra.smul_def _ _).symm

/-- An action takes an exponential to the exponential of the action of its exponent: if the
exponent turns `x * z` into `x * (y' * z)` on a set `S` closed under multiplying by `y'` then its
exponential multiplies behind `x` by that of `y'` there. -/
theorem apply_rootMk_expSeries
    (Ψ : RootPower a d N →ₐ[PowerSeries k] Module.End (PowerSeries k) (RootPower a' d' M))
    {y : ⨂[k] _ : Fin N, Free I k} {y' : ⨂[k] _ : Fin M, Free I k} {x : RootPower a' d' M}
    (S : Set (RootPower a' d' M)) (hS : ∀ z ∈ S, rootMk a' d' M (C y') * z ∈ S)
    (h : ∀ z ∈ S, Ψ (rootMk a d N (C y)) (x * z) = x * (rootMk a' d' M (C y') * z))
    {z : RootPower a' d' M} (hz : z ∈ S) :
    Ψ (rootMk a d N (HAdic.squareParameter (k := k) (expSeries (k := k) y))) (x * z) =
      x * (rootMk a' d' M (HAdic.squareParameter (k := k) (expSeries (k := k) y')) * z) := by
  have hp : ∀ (n : ℕ), ∀ z ∈ S,
      (Ψ (rootMk a d N (C y)) ^ n) (x * z) = x * (rootMk a' d' M (C y') ^ n * z) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz
      rw [pow_succ, Module.End.mul_apply, h z hz, ih _ (hS z hz), pow_succ, mul_assoc]
  refine hasAdicSum_rootPower_unique
    (HasAdicSum.map (hasAdicSum_rootMk_expSeries (a := a) (d := d) y)
      (Ψ.toLinearMap.flip (x * z))) ?_
  have h2 := HasAdicSum.map (hasAdicSum_rootMk_expSeries (a := a') (d := d') y')
    ((LinearMap.mulLeft (PowerSeries k) x).comp (LinearMap.mulRight (PowerSeries k) z))
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    smul_mul_assoc, mul_smul_comm] at h2
  simpa [map_pow, hp _ _ hz] using h2

/-- The exponential of a scalar multiple of one is a scalar. -/
theorem rootMk_expSeries_smul_one (c : k) :
    rootMk a d N (HAdic.squareParameter (k := k)
        (expSeries (k := k) (c • (1 : ⨂[k] _ : Fin N, Free I k)))) =
      algebraMap (PowerSeries k) (RootPower a d N) (HAdic.squareParameter (k := k)
        ((QuantumGroup.formalExp c : (PowerSeries k)ˣ) : PowerSeries k)) := by
  rw [expSeries_smul_one, algebraMap_rootPower]
  congr 1
  ext m : 1
  by_cases hm : Even m <;> simp [HAdic.coeff_squareParameter, scalarSeries, hm]

end Exp

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {D : CartanDatum I} {d : I → kˣ}

variable (D d) in
/-- The element `x` of `U_√ℏ` has weight `γ`. -/
def IsRootWeight (γ : I →₀ ℤ) (x : RootPower D.a d 1) : Prop :=
  ∀ i, rootLeg D.a d 0 (H D.a d i) * x - x * rootLeg D.a d 0 (H D.a d i) =
    ((D.rootLattice.coroot i γ : ℤ) : k) • x

namespace IsRootWeight

variable {γ δ : I →₀ ℤ} {x y : RootPower D.a d 1}

/-- Scalars have weight zero. -/
theorem algebraMap (r : PowerSeries k) :
    IsRootWeight D d 0 (algebraMap (PowerSeries k) (RootPower D.a d 1) r) := fun i ↦ by
  simp [Algebra.commutes]

/-- One has weight zero. -/
theorem one : IsRootWeight D d 0 (1 : RootPower D.a d 1) := fun i ↦ by simp

/-- Weights add along products. -/
theorem mul (hx : IsRootWeight D d γ x) (hy : IsRootWeight D d δ y) :
    IsRootWeight D d (γ + δ) (x * y) := fun i ↦ by
  rw [map_add, Int.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← hx i, ← hy i,
    sub_mul, mul_sub]
  simp only [mul_assoc]
  abel

/-- Weight spaces are closed under sums. -/
theorem add (hx : IsRootWeight D d γ x) (hy : IsRootWeight D d γ y) :
    IsRootWeight D d γ (x + y) := fun i ↦ by
  rw [smul_add, ← hx i, ← hy i, mul_add, add_mul]
  abel

/-- Weight spaces are closed under scalars. -/
theorem smul (hx : IsRootWeight D d γ x) (r : PowerSeries k) : IsRootWeight D d γ (r • x) :=
  fun i ↦ by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hx i, smul_comm]

variable [Fintype I]

/-- The class of the exponent of `K γ` in the one leg. -/
theorem rootMk_C_cartanSymbol (γ : I →₀ ℤ) :
    rootMk D.a d 1 (C (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ Free I k) 0
        (cartanSymbol d γ))) =
      ∑ i, ((γ i : k) * half d i) • rootLeg D.a d 0 (H D.a d i) := by
  let φ : Free I k →ₐ[k] RootPower D.a d 1 :=
    (rootMk D.a d 1).comp ((constSeries k (⨂[k] _ : Fin 1, Free I k)).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ Free I k) 0))
  have e : ∀ x, φ x = rootMk D.a d 1 (C (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 1 ↦ Free I k) 0 x)) := fun _ ↦ rfl
  rw [← e, cartanSymbol, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, e, H, rootLeg_mk, legSeries_C_apply, HAdic.squareParameter_C]

/-- `K γ` placed in the one leg is the exponential of its exponent. -/
theorem rootLeg_K_eq (γ : I →₀ ℤ) :
    rootLeg D.a d 0 (K D.a d γ) = rootMk D.a d 1 (HAdic.squareParameter (k := k)
      (expSeries (k := k) (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ Free I k) 0
        (cartanSymbol d γ)))) := by
  rw [K_eq_mk, rootLeg_mk, legSeries, mapAlgHom_expSeries_apply]

variable [DecidableEq I]

omit [Algebra ℚ k] in
/-- The form on two elements of the root lattice through the coroots of the second. -/
theorem form_eq_sum (γ δ : I →₀ ℤ) :
    D.form γ δ = ∑ i, γ i * ((D.d i : ℤ) * D.rootLattice.coroot i δ) := by
  induction δ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
  | single j m =>
    rw [show Finsupp.single j m = m • Finsupp.single j (1 : ℤ) by simp, map_smul,
      form_single_eq_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul,
      show D.rootLattice.coroot i (Finsupp.single j 1) = D.a i j from D.rootLattice.coroot_root i j]
    ring

/-- At the symmetrisers `K γ` moves past an element of weight `δ` at the cost of `v ^ (γ, δ)`. -/
theorem K_mul (hd : ∀ i, (d i : k) = D.d i) (hx : IsRootWeight D d δ x) (γ : I →₀ ℤ) :
    rootLeg D.a d 0 (K D.a d γ) * x =
      HAdic.squareParameter (k := k)
        ((QuantumGroup.formalExp ((D.form γ δ : k) * Algebra.algebraMap ℚ k (1 / 2)) :
          (PowerSeries k)ˣ) : PowerSeries k) • (x * rootLeg D.a d 0 (K D.a d γ)) := by
  set c : k := (D.form γ δ : k) * Algebra.algebraMap ℚ k (1 / 2) with hc
  set e : ⨂[k] _ : Fin 1, Free I k :=
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ Free I k) 0 (cartanSymbol d γ)
  set h₀ : RootPower D.a d 1 := rootMk D.a d 1 (C e) with hh₀
  have hh : h₀ * x = x * (h₀ + c • 1) := by
    have hcs : c = ∑ i, (γ i : k) * half d i * ((D.rootLattice.coroot i δ : ℤ) : k) := by
      rw [hc, form_eq_sum, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [half, hd]
      push_cast
      ring
    rw [mul_add, mul_smul_comm, mul_one, ← sub_eq_iff_eq_add', hh₀,
      rootMk_C_cartanSymbol, hcs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hx i, smul_smul]
  have he : rootMk D.a d 1 (C (e + c • 1)) = h₀ + c • 1 := by
    rw [map_add, map_add, ← hh₀]
    congr 1
    rw [show (C (c • (1 : ⨂[k] _ : Fin 1, Free I k)) : PowerSeries _) = c • 1 by
      ext m; rcases m with _ | m <;> simp, map_smul, map_one]
  have key := apply_rootMk_expSeries (Algebra.lmul (PowerSeries k) (RootPower D.a d 1))
    (x := x) (y := e) (y' := e + c • 1) Set.univ (fun _ _ ↦ trivial) (fun z _ ↦ by
      change h₀ * (x * z) = _
      rw [he, ← mul_assoc, hh, mul_assoc]) (Set.mem_univ 1)
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one] at key
  rw [rootLeg_K_eq, key, expSeries_add_of_commute (x := e) (y := c • 1)
      (Algebra.algebraMap_eq_smul_one (R := k) (A := ⨂[k] _ : Fin 1, Free I k) c ▸
        Algebra.commute_algebraMap_right (R := k) (A := ⨂[k] _ : Fin 1, Free I k) c e),
    map_mul, map_mul, rootMk_expSeries_smul_one, ← Algebra.commutes, ← Algebra.smul_def,
    mul_smul_comm]

end IsRootWeight

end Canon.FormalQuantumGroup

end
