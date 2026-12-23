import Mathlib.Algebra.Lie.Sl2
import Canon.Lemmas.Links3.LinearAlgebraicGroup.GLTwo
import Canon.Published3.LinearAlgebraicGroup.HighestWeight
import Canon.Published3.LinearAlgebraicGroup.Integrable.Sanity

/-!
# Tests for highest weights of a reductive group

Zero is a highest weight, and highest weights may be added.  For the group `GL 2 ℂ` with its torus
of diagonal matrices, and for the positive root `h ↦ h₀₀ - h₁₁`, the highest weights are the forms
`h ↦ p h₀₀ + q h₁₁` for integers `p ≥ q`.
-/

namespace Published3.LinearAlgebraicGroup.HighestWeightSanity

open scoped Matrix.Norms.L2Operator TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

open _root_.LinearAlgebraicGroup _root_.LinearAlgebraicGroup.RepresentationSanity
open IntegrableSanity GLTwo

section General

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)} {x : lieSubalgebra G T}

/-- Zero is a highest weight, that of the trivial representation. -/
theorem isHighestWeight_zero : IsHighestWeight G T x 0 :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, 0, 1, isIntegrable_zero G, one_ne_zero,
    fun _ => (zero_smul _ _).symm, fun _ _ _ _ _ => rfl⟩

/-- The sum of two highest weights is one, that of the tensor product. -/
theorem isHighestWeight_add {l m : Module.Dual ℂ (lieSubalgebra G T)}
    (hl : IsHighestWeight G T x l) (hm : IsHighestWeight G T x m) :
    IsHighestWeight G T x (l + m) := by
  obtain ⟨V, _, _, _, r, v, ⟨R, hR, hr⟩, hv, hlv, hev⟩ := hl
  obtain ⟨W, _, _, _, s, w, ⟨S, hS, hs⟩, hw, hmw, hew⟩ := hm
  refine ⟨V ⊗[ℂ] W, inferInstance, inferInstance, inferInstance, tensorHom r s, v ⊗ₜ w,
    ⟨R.tprod S, isRational_tprod G hR hS, isDifferential_tprod G hr hs⟩, fun h => ?_, fun h => ?_,
    fun α e hα hx he => ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v ≠ 0 := by
      by_contra! h0
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h0)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ W, ψ w ≠ 0 := by
      by_contra! h0
      exact hw ((Module.forall_dual_apply_eq_zero_iff ℂ w).1 h0)
    have h1 := TensorProduct.dualDistrib_apply φ ψ v w
    rw [h, map_zero] at h1
    exact mul_ne_zero hφ hψ h1.symm
  · rw [tensorHom_tmul, hlv, hmw, LinearMap.add_apply, add_smul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul']
  · rw [tensorHom_tmul, hev α e hα hx he, hew α e hα hx he, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]

/-- The multiples of a highest weight by natural numbers are highest weights. -/
theorem isHighestWeight_nsmul {l : Module.Dual ℂ (lieSubalgebra G T)}
    (hl : IsHighestWeight G T x l) (k : ℕ) : IsHighestWeight G T x (k • l) := by
  induction k with
  | zero => rw [zero_smul]; exact isHighestWeight_zero
  | succ k ih => rw [succ_nsmul]; exact isHighestWeight_add ih hl

end General

section GLTwo

variable {x : lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ)}

/-- The first entry is a highest weight, that of the action on column vectors. -/
theorem isHighestWeight_entry (hx : (x.1.1 1 1).re < (x.1.1 0 0).re)
    {l : Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ))}
    (hl : ∀ h, l h = h.1.1 0 0) : IsHighestWeight ⊤ (diagonalTorus (Fin 2) ℂ) x l := by
  refine ⟨Fin 2 → ℂ, inferInstance, inferInstance, inferInstance, definingHom ⊤, Pi.single 0 1,
    isIntegrable_definingHom ⊤, by simp, fun h => ?_,
    fun α e _ h0 he => ?_⟩
  · rw [definingHom_apply, Matrix.toLin'_apply, ← (GLTwo.isDiag h).diagonal_diag, hl]
    ext i
    fin_cases i <;> simp
  · rw [definingHom_apply, Matrix.toLin'_apply]
    ext i
    have h1 := apply_eq_zero hx h0 he i 0 (by simp)
    simpa using h1

/-- The trace and its negative are highest weights, those of the determinant and its inverse. -/
theorem isHighestWeight_trace (hx : (x.1.1 1 1).re < (x.1.1 0 0).re) {c : ℂ} (hc : c = 1 ∨ c = -1)
    {l : Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ))}
    (hl : ∀ h, l h = c * (h.1.1 0 0 + h.1.1 1 1)) :
    IsHighestWeight ⊤ (diagonalTorus (Fin 2) ℂ) x l := by
  let r : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) →ₗ⁅ℂ⁆ Module.End ℂ ℂ :=
    { toFun := fun A => (c * A.1.trace) • LinearMap.id
      map_add' := fun A B => by
        ext
        simp [mul_add]
      map_smul' := fun a A => by
        ext
        simp [mul_left_comm]
      map_lie' := fun {A B} => by
        ext
        simp [LieRing.of_associative_ring_bracket, Matrix.trace_mul_comm A.1 B.1, mul_comm] }
  have hr : IsIntegrable ⊤ r := by
    rcases hc with rfl | rfl
    · refine ⟨detRep ⊤, isRational_detRep ⊤, ?_⟩
      simpa [r] using isDifferential_detRep (n := Fin 2) ⊤
    · refine ⟨detInvRep ⊤, isRational_detInvRep ⊤, ?_⟩
      simpa [r] using isDifferential_detInvRep (n := Fin 2) ⊤
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, r, 1, hr, one_ne_zero, fun h => ?_,
    fun α e _ h0 he => ?_⟩
  · simp [r, hl, Matrix.trace_fin_two]
  · have h1 := apply_eq_zero hx h0 he
    simp [r, Matrix.trace_fin_two, h1 0 0 (by simp), h1 1 1 (by simp)]

/-- In an integrable representation the diagonal matrices with one entry `1` have integers as
eigenvalues. -/
theorem exists_int_of_apply {V : Type} [AddCommGroup V] [Module ℂ V]
    {r : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) →ₗ⁅ℂ⁆ Module.End ℂ V} (hr : IsIntegrable ⊤ r)
    {v : V} (hv : v ≠ 0) (i : Fin 2) {c : ℂ} (h : r (diagonalSingle i) v = c • v) :
    ∃ k : ℤ, c = k := by
  let A : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
    (2 * Real.pi * Complex.I) • (diagonalSingle i).1
  have hA : A.1 = Matrix.diagonal (Pi.single i (2 * Real.pi * Complex.I)) := by
    change (2 * Real.pi * Complex.I) • Matrix.diagonal (Pi.single i (1 : ℂ)) = _
    rw [← Matrix.diagonal_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  obtain ⟨γ, hγ⟩ := exists_oneParameter_top A.1
  have hγ1 : γ 1 = 1 := Subtype.ext <| Units.ext <| by
    have h1 : NormedSpace.exp (Pi.single i (2 * Real.pi * Complex.I) : Fin 2 → ℂ) = 1 :=
      funext fun j => by
        rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.one_apply]
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same, Complex.exp_two_pi_mul_I]
        · rw [Pi.single_eq_of_ne hj, Complex.exp_zero]
    rw [hγ, one_smul, hA, Matrix.exp_diagonal, h1]
    exact Matrix.diagonal_one
  obtain ⟨k, hk⟩ := exists_int_of_oneParameter_eq_one hr (A := A) hγ hγ1 hv
    (c := 2 * Real.pi * Complex.I * c) (by rw [map_smul, LinearMap.smul_apply, h, smul_smul])
  exact ⟨k, mul_left_cancel₀ Complex.two_pi_I_ne_zero (hk.trans (mul_comm _ _))⟩

/-- **The highest weights of `GL 2 ℂ`.**  For the torus of diagonal matrices and the positive root
`h ↦ h₀₀ - h₁₁` they are the forms `h ↦ p h₀₀ + q h₁₁` for integers `p ≥ q`. -/
theorem isHighestWeight_glTwo_iff (hx : (x.1.1 1 1).re < (x.1.1 0 0).re)
    (l : Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ))) :
    IsHighestWeight ⊤ (diagonalTorus (Fin 2) ℂ) x l ↔
      ∃ p q : ℤ, q ≤ p ∧ ∀ h, l h = p * h.1.1 0 0 + q * h.1.1 1 1 := by
  constructor
  · rintro ⟨V, _, _, _, r, v, hr, hv, hl, he⟩
    obtain ⟨p, hp⟩ := exists_int_of_apply hr hv 0 (hl (diagonalSingle 0))
    obtain ⟨q, hq⟩ := exists_int_of_apply hr hv 1 (hl (diagonalSingle 1))
    refine ⟨p, q, ?_, fun h => ?_⟩
    · let f : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) := ⟨Matrix.single 1 0 1, mem_lieAlgebra _⟩
      let d : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
        (diagonalSingle 0).1 - (diagonalSingle 1).1
      have hd : r d v = ((p - q : ℤ) : ℂ) • v := by
        rw [map_sub, LinearMap.sub_apply, hl, hl, hp, hq, ← sub_smul, Int.cast_sub]
      by_cases h0 : r d = 0
      · rw [h0, LinearMap.zero_apply] at hd
        have h1 := Int.cast_eq_zero.1 ((smul_eq_zero.1 hd.symm).resolve_right hv)
        omega
      · have t : IsSl2Triple (r d) (r upperVector) (r f) := by
          refine ⟨h0, ?_, ?_, ?_⟩
          · rw [← LieHom.map_lie]
            congr 1
            ext i j
            fin_cases i <;> fin_cases j <;> simp [upperVector, f, d, diagonalSingle, Ring.lie_def]
          · rw [← LieHom.map_lie, ← map_nsmul]
            congr 1
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [upperVector, d, diagonalSingle, Ring.lie_def, one_add_one_eq_two]
          · rw [← LieHom.map_lie, ← map_nsmul, ← map_neg]
            congr 1
            ext i j
            fin_cases i <;> fin_cases j <;> norm_num [f, d, diagonalSingle, Ring.lie_def]
        have hev : r upperVector v = 0 := by
          refine he upperRoot _ isRootOf_upperRoot ?_ lie_upperVector
          rw [upperRoot_apply, Complex.sub_re]
          linarith
        obtain ⟨k, hk⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (R := ℂ) (M := V)
          (t := t) (m := v) (μ := ((p - q : ℤ) : ℂ)) ⟨hv, hd, hev⟩
        have h1 : p - q = k := by exact_mod_cast hk
        omega
    · have h1 : h = h.1.1 0 0 • diagonalSingle 0 + h.1.1 1 1 • diagonalSingle 1 := by
        refine Subtype.ext (Subtype.ext ?_)
        conv_lhs => rw [← (GLTwo.isDiag h).diagonal_diag]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [diagonalSingle]
      conv_lhs => rw [h1]
      rw [map_add, map_smul, map_smul, hp, hq, smul_eq_mul, smul_eq_mul, mul_comm,
        mul_comm (h.1.1 1 1)]
  · rintro ⟨p, q, hqp, hl⟩
    obtain ⟨k, hk⟩ := Int.le.dest hqp
    let ε : Fin 2 → Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ))
      (diagonalTorus (Fin 2) ℂ)) := fun i => Matrix.entryLinearMap ℂ ℂ i i ∘ₗ
        (lieAlgebra ⊤).toSubmodule.subtype ∘ₗ (lieSubalgebra ⊤ _).toSubmodule.subtype
    have hε : ∀ i h, ε i h = h.1.1 i i := fun _ _ => rfl
    have h0 := isHighestWeight_nsmul (isHighestWeight_entry hx (l := ε 0) fun _ => rfl) k
    obtain ⟨m, rfl | rfl⟩ := q.eq_nat_or_neg
    · have h1 := isHighestWeight_nsmul (isHighestWeight_trace hx (l := ε 0 + ε 1) (Or.inl rfl)
        fun h => (one_mul _).symm) m
      convert isHighestWeight_add h0 h1
      ext h
      rw [hl, ← hk]
      simp [hε]
      ring
    · have h1 := isHighestWeight_nsmul (isHighestWeight_trace hx (l := -(ε 0 + ε 1)) (Or.inr rfl)
        fun h => (neg_one_mul _).symm) m
      convert isHighestWeight_add h0 h1
      ext h
      rw [hl, ← hk]
      simp [hε]
      ring

end GLTwo

end Published3.LinearAlgebraicGroup.HighestWeightSanity
