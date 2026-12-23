/-
Tests for the quantum representation of the mapping class group of the four-punctured sphere at
the colour 1.
-/
import Canon.QuantumRep.SphereFour
import Canon.Lemmas.QuantumRep.SphereFour
import Canon.Lemmas.QuantumRep.SphereFourSkein
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tests for the quantum representation of the four-punctured sphere

* The matrices of the half-twists: the pairing capped by a half-twist is an eigenvector with
  the eigenvalue `-A⁻³`, the inverse of the twist of the colour 1, and the complementary
  eigenvalue is `A`; the relation of the sphere holds up to the scalar `A⁻⁶`.
* The state space has dimension two when the value `δ` of a closed curve is neither `0` nor a
  square root of `1`, dimension one when `δ ^ 2 = 1`, and is zero when `δ = 0`; at the levels
  `p ≥ 7`, `p = 6` and `p = 4` this gives the dimensions `2`, `1` and `0` of the theory.
* The representation: its value on a half-twist; the class `σ₁ σ₃⁻¹` acts trivially; the order
  of the image of a half-twist is the order of `-A ^ 4`, finite at every root of unity, in
  contrast with the pseudo-Anosov classes; every automorphism representing the image of a
  half-twist has the eigenvalues `-A⁻³` and `A` up to a common scalar, on the capped pairing and
  on the vector that the cap kills, which tells the representation at `A` from its mirror image
  at `A⁻¹`.
* The Kauffman bracket: the state space is the quotient of the space of combinations of the
  Temperley–Lieb diagrams with four top points by the radical of the bracket form, and a
  half-twist acts on it by `A • 1 + A⁻¹ • e`, with `e` a generator of the Temperley–Lieb algebra.
-/

namespace QuantumRep.SphereFour.Sanity

variable {K : Type*} [Field K]

/-! ### The matrices of the half-twists -/

/-- The pairing `u`, which the first half-twist caps, is an eigenvector of this half-twist; the
eigenvalue `-A⁻³` is the inverse of the twist of the colour 1, the value of a kink. -/
theorem halfTwistMatrix_mulVec_cap {A : K} (hA : A ≠ 0) :
    (halfTwistMatrix A 0).mulVec ![1, 0] = (twistValue A 1)⁻¹ • ![1, 0] := by
  ext a
  fin_cases a <;>
    simp [halfTwistMatrix, cupCap, peripheralValue, twistValue, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply]
  field_simp
  ring

/-- The vector `v - δ⁻¹ • u`, the image of `v` under the idempotent that kills the cap, is an
eigenvector of the first half-twist with the eigenvalue `A`. -/
theorem halfTwistMatrix_mulVec_projector {A : K} (hA : A ≠ 0) (hδ : peripheralValue A 0 ≠ 0) :
    (halfTwistMatrix A 0).mulVec ![-(peripheralValue A 0)⁻¹, 1] =
      A • ![-(peripheralValue A 0)⁻¹, 1] := by
  ext a
  fin_cases a <;>
    simp [halfTwistMatrix, cupCap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  field_simp
  ring

/-- The matrices of the half-twists satisfy the relation of the sphere up to the scalar `A⁻⁶`:
the representation is only projective. -/
theorem halfTwistMatrix_sphere {A : K} (hA : A ≠ 0) :
    halfTwistMatrix A 0 * halfTwistMatrix A 1 * halfTwistMatrix A 2 * halfTwistMatrix A 2 *
      halfTwistMatrix A 1 * halfTwistMatrix A 0 = A⁻¹ ^ 6 • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [halfTwistMatrix, cupCap, peripheralValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply] <;> field_simp <;> first | ring1 | simp

/-! ### The dimension of the state space -/

/-- When the value `δ` of a closed curve is neither `0` nor a square root of `1`, the state
space has dimension two: both pairings survive. -/
theorem finrank_stateSpace {A : Kˣ} (h0 : peripheralValue (A : K) 0 ≠ 0)
    (h1 : peripheralValue (A : K) 0 ^ 2 ≠ 1) : Module.finrank K (StateSpace A) = 2 := by
  have h := Submodule.finrank_quotient_add_finrank (radical (A : K))
  have hr : Module.finrank K (radical (A : K)) = 0 := by
    rw [radical_eq_bot h0 h1]
    simp
  rw [hr, add_zero, Module.finrank_fin_fun] at h
  exact h

/-- When `δ ^ 2 = 1` the state space has dimension one: the two pairings become proportional. -/
theorem finrank_stateSpace_of_sq_eq_one {A : Kˣ} (h1 : peripheralValue (A : K) 0 ^ 2 = 1) :
    Module.finrank K (StateSpace A) = 1 := by
  set δ := peripheralValue (A : K) 0 with hδ
  let f : (Fin 2 → K) →ₗ[K] K :=
    { toFun := fun x => x 0 + δ * x 1
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hf : Function.Surjective f := fun c => ⟨![c, 0], by simp [f]⟩
  have hker : radical (A : K) = LinearMap.ker f := by
    ext x
    simp only [radical, LinearMap.mem_ker, Matrix.toLin'_apply, f, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · intro h
      have h0 := congrFun h 0
      simp only [gram, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, ← hδ, h1] at h0
      linear_combination h0
    · intro h
      ext a
      fin_cases a
      · simp only [gram, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, ← hδ, h1, Fin.zero_eta]
        linear_combination h
      · simp only [gram, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, ← hδ, h1, Fin.mk_one]
        linear_combination δ * h - x 1 * h1
  have e : StateSpace A ≃ₗ[K] K :=
    (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hf)
  rw [e.finrank_eq, Module.finrank_self]

/-- When `δ = 0` the state space is zero. -/
theorem subsingleton_stateSpace {A : Kˣ} (h0 : peripheralValue (A : K) 0 = 0) :
    Subsingleton (StateSpace A) := by
  have hx : ∀ x : Fin 2 → K, StateSpace.mk A x = 0 := by
    intro x
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    simp only [radical, LinearMap.mem_ker, Matrix.toLin'_apply]
    ext a
    fin_cases a <;> simp [gram, h0, Matrix.mulVec, dotProduct]
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := StateSpace.mk_surjective A a
  obtain ⟨y, rfl⟩ := StateSpace.mk_surjective A b
  rw [hx, hx]

/-- At level `p ≥ 7`, that is at a primitive `2p`-th root of unity, the state space has
dimension two, the number of colours `0, 2` through which two points of colour 1 fuse. -/
theorem finrank_stateSpace_of_isPrimitiveRoot {A : Kˣ} {p : ℕ} (hp : 7 ≤ p)
    (hA : IsPrimitiveRoot A (2 * p)) : Module.finrank K (StateSpace A) = 2 := by
  have h := Submodule.finrank_quotient_add_finrank (radical (A : K))
  have hr : Module.finrank K (radical (A : K)) = 0 := by
    rw [radical_eq_bot_of_isPrimitiveRoot hp (IsPrimitiveRoot.coe_units_iff.mpr hA)]
    simp
  rw [hr, add_zero, Module.finrank_fin_fun] at h
  exact h

/-- At level `6`, that is at a primitive twelfth root of unity, the state space has dimension
one: the colour `2` is no longer admissible. -/
theorem finrank_stateSpace_of_isPrimitiveRoot_twelve {A : Kˣ} (hA : IsPrimitiveRoot A 12) :
    Module.finrank K (StateSpace A) = 1 := by
  apply finrank_stateSpace_of_sq_eq_one
  replace hA : IsPrimitiveRoot (A : K) 12 := IsPrimitiveRoot.coe_units_iff.mpr hA
  generalize (A : K) = A at hA ⊢
  have hA0 : A ≠ 0 := hA.ne_zero (by norm_num)
  have h12 : A ^ 12 = 1 := hA.pow_eq_one
  have h4 : A ^ 4 - 1 ≠ 0 := by
    intro h
    have := hA.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by norm_num)
    exact this (sub_eq_zero.mp h)
  have h8 : A ^ 8 + A ^ 4 + 1 = 0 := by
    apply mul_left_cancel₀ h4
    linear_combination h12
  have hval : peripheralValue A 0 = -(A ^ 2 + A⁻¹ ^ 2) := by simp [peripheralValue]
  rw [hval]
  field_simp
  linear_combination h8

/-- At level `4`, that is at a primitive eighth root of unity, the state space is zero: the
colour 1 itself is not admissible. -/
theorem subsingleton_stateSpace_of_isPrimitiveRoot_eight {A : Kˣ} (hA : IsPrimitiveRoot A 8) :
    Subsingleton (StateSpace A) := by
  apply subsingleton_stateSpace
  replace hA : IsPrimitiveRoot (A : K) 8 := IsPrimitiveRoot.coe_units_iff.mpr hA
  generalize (A : K) = A at hA ⊢
  have hA0 : A ≠ 0 := hA.ne_zero (by norm_num)
  have h4 : A ^ 4 = -1 := by
    have h8 : A ^ 8 = 1 := hA.pow_eq_one
    have hne := hA.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by norm_num)
    have h : (A ^ 4 - 1) * (A ^ 4 + 1) = 0 := by linear_combination h8
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact eq_neg_of_add_eq_zero_left h
  have hval : peripheralValue A 0 = -(A ^ 2 + A⁻¹ ^ 2) := by simp [peripheralValue]
  rw [hval]
  field_simp
  linear_combination -h4

/-! ### The representation -/

/-- The representation sends the half-twist `σ_{i+1}` to the class of an automorphism of the
state space that acts on the classes of vectors by the matrix `A • 1 + A⁻¹ • e_{i+1}`. -/
theorem rep_halfTwist_eq (A : Kˣ) (i : Fin 3) :
    ∃ T : StateSpace A ≃ₗ[K] StateSpace A,
      rep A (Surface.SphereFour.halfTwist i) = QuotientGroup.mk T ∧
        ∀ x : Fin 2 → K, T (StateSpace.mk A x) =
          StateSpace.mk A ((halfTwistMatrix (A : K) i).mulVec x) :=
  ⟨halfTwistAut A i, rep_halfTwist A i, halfTwistAut_mk A i⟩

/-- The first and the third half-twist have the same image: the class `σ₁ σ₃⁻¹`, which lifts to
the hyperelliptic involution of the double cover torus, acts trivially. -/
theorem rep_halfTwist_zero_mul_inv_two (A : Kˣ) :
    rep A (Surface.SphereFour.halfTwist 0 * (Surface.SphereFour.halfTwist 2)⁻¹) = 1 := by
  have h20 : halfTwistAut A 2 = halfTwistAut A 0 := by
    ext v
    obtain ⟨x, rfl⟩ := StateSpace.mk_surjective A v
    rw [halfTwistAut_mk, halfTwistAut_mk, halfTwistMatrix_two]
  rw [map_mul, map_inv, rep_halfTwist, rep_halfTwist, h20, mul_inv_cancel]

/-- The order of the image of a half-twist: when the bracket form is non-degenerate, the `n`-th
power of the image of `σ₁` is trivial exactly when `(-A ^ 4) ^ n = 1`, the quotient of the two
eigenvalues `-A⁻³` and `A` being `-A⁻⁴`.  In particular the half-twists have finite order at
every root of unity. -/
theorem rep_halfTwist_pow_eq_one_iff (A : Kˣ) (hrad : radical (A : K) = ⊥) (n : ℕ) :
    rep A (Surface.SphereFour.halfTwist 0) ^ n = 1 ↔ (-(A : K) ^ 4) ^ n = 1 := by
  have hA : (A : K) ≠ 0 := A.ne_zero
  have h0 : peripheralValue (A : K) 0 ≠ 0 := by
    intro h
    have hmem : (![1, 0] : Fin 2 → K) ∈ radical (A : K) := by
      simp only [radical, LinearMap.mem_ker, Matrix.toLin'_apply]
      ext i
      fin_cases i <;> simp [gram, h, Matrix.mulVec, dotProduct]
    rw [hrad, Submodule.mem_bot] at hmem
    have := congrFun hmem 0
    simp at this
  set M := halfTwistMatrix (A : K) 0 with hM
  set a : K := -(A : K)⁻¹ ^ 3 with ha
  have ha0 : a ≠ 0 := by simp [ha, hA]
  set δ := peripheralValue (A : K) 0 with hδ
  -- the two eigenvectors
  have he1 : M.mulVec ![1, 0] = a • ![1, 0] := by
    ext i
    fin_cases i <;>
      simp [hM, ha, halfTwistMatrix, cupCap, peripheralValue, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.one_apply]
    field_simp
    ring
  have he2 : M.mulVec ![-δ⁻¹, 1] = (A : K) • ![-δ⁻¹, 1] := by
    ext i
    fin_cases i <;>
      simp [hM, ← hδ, halfTwistMatrix, cupCap, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.one_apply]
    field_simp
    ring
  have hp1 : ∀ m : ℕ, (M ^ m).mulVec ![1, 0] = a ^ m • ![1, 0] := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mulVec_mulVec, he1, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have hp2 : ∀ m : ℕ, (M ^ m).mulVec ![-δ⁻¹, 1] = (A : K) ^ m • ![-δ⁻¹, 1] := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mulVec_mulVec, he2, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have hT : ∀ (m : ℕ) (x : Fin 2 → K), (halfTwistAut A 0 ^ m) (StateSpace.mk A x) =
      StateSpace.mk A ((M ^ m).mulVec x) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ, LinearEquiv.mul_apply, halfTwistAut_mk, ih, Matrix.mulVec_mulVec, pow_succ]
  have hab : -(A : K) ^ 4 = a⁻¹ * (A : K) := by
    rw [ha]
    field_simp
  rw [rep_halfTwist, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hab, mul_pow, inv_pow,
    inv_mul_eq_one₀ (pow_ne_zero n ha0)]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := LinearEquiv.mem_center_iff.mp h
    have hinj := StateSpace.mk_injective hrad
    have e1 := hc (StateSpace.mk A ![1, 0])
    have e2 := hc (StateSpace.mk A ![-δ⁻¹, 1])
    rw [hT, hp1, ← map_smul] at e1
    rw [hT, hp2, ← map_smul] at e2
    have f1 := congrFun (hinj e1) 0
    have f2 := congrFun (hinj e2) 1
    simp at f1 f2
    rw [f1, f2]
  · intro h
    refine mem_center_of_forall_eq_smul _ (a ^ n) fun v => ?_
    obtain ⟨x, rfl⟩ := StateSpace.mk_surjective A v
    have hx : x = (x 0 + δ⁻¹ * x 1) • ![1, 0] + x 1 • ![-δ⁻¹, 1] := by
      ext i
      fin_cases i <;> simp
      ring
    rw [hT, ← map_smul]
    congr 1
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp1, hp2, ← h]
    conv_rhs => rw [hx]
    rw [smul_add, smul_comm, smul_comm (a ^ n) (x 1)]

/-- At level `p ≥ 7` the image of a half-twist has finite order: its `2p`-th power is trivial. -/
theorem rep_halfTwist_pow_two_mul {A : Kˣ} {p : ℕ} (hp : 7 ≤ p)
    (hA : IsPrimitiveRoot (A : K) (2 * p)) :
    rep A (Surface.SphereFour.halfTwist 0) ^ (2 * p) = 1 := by
  rw [rep_halfTwist_pow_eq_one_iff A (radical_eq_bot_of_isPrimitiveRoot hp hA),
    (even_two_mul p).neg_pow, ← pow_mul, mul_comm, pow_mul, hA.pow_eq_one, one_pow]

/-- At level `p ≥ 7` the image of a half-twist is not trivial. -/
theorem rep_halfTwist_ne_one {A : Kˣ} {p : ℕ} (hp : 7 ≤ p)
    (hA : IsPrimitiveRoot (A : K) (2 * p)) : rep A (Surface.SphereFour.halfTwist 0) ≠ 1 := by
  intro h
  have h1 : rep A (Surface.SphereFour.halfTwist 0) ^ 1 = 1 := by rw [pow_one, h]
  rw [rep_halfTwist_pow_eq_one_iff A (radical_eq_bot_of_isPrimitiveRoot hp hA), pow_one] at h1
  have h8 : (A : K) ^ 8 = 1 := by linear_combination (1 - (A : K) ^ 4) * h1
  have := Nat.le_of_dvd (by norm_num) ((hA.pow_eq_one_iff_dvd 8).mp h8)
  omega

/-- The image of the first half-twist tells `A` from `A⁻¹`.  Every automorphism of the state
space that represents it scales the class of the pairing `u`, which the half-twist caps, by some
`a`, and the class of `u - δ • v`, which the cap kills, by `-A ^ 4 * a`: the two eigenvalues are
`-A⁻³`, the inverse of the twist of the colour 1, and `A`, up to a common scalar. -/
theorem rep_halfTwist_zero_apply (A : Kˣ) (T : StateSpace A ≃ₗ[K] StateSpace A)
    (hT : QuotientGroup.mk T = rep A (Surface.SphereFour.halfTwist 0)) :
    ∃ a : K, T (StateSpace.mk A ![1, 0]) = a • StateSpace.mk A ![1, 0] ∧
      T (StateSpace.mk A ![1, -peripheralValue (A : K) 0]) =
        (-(A : K) ^ 4 * a) • StateSpace.mk A ![1, -peripheralValue (A : K) 0] := by
  have hA : (A : K) ≠ 0 := A.ne_zero
  rw [rep_halfTwist] at hT
  obtain ⟨c, hc⟩ := LinearEquiv.mem_center_iff.mp (QuotientGroup.eq.mp hT.symm)
  have hTv : ∀ v, T v = c • halfTwistAut A 0 v := by
    intro v
    have h := congrArg (halfTwistAut A 0) (hc v)
    rw [LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel, map_smul] at h
    exact h
  have he1 : (halfTwistMatrix (A : K) 0).mulVec ![1, 0] = (-(A : K)⁻¹ ^ 3) • ![1, 0] := by
    ext i
    fin_cases i <;>
      simp [halfTwistMatrix, cupCap, peripheralValue, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.one_apply]
    field_simp
    ring
  have he2 : (halfTwistMatrix (A : K) 0).mulVec ![1, -peripheralValue (A : K) 0] =
      (A : K) • ![1, -peripheralValue (A : K) 0] := by
    ext i
    fin_cases i <;>
      simp [halfTwistMatrix, cupCap, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.one_apply]
  refine ⟨c * (-(A : K)⁻¹ ^ 3), ?_, ?_⟩
  · rw [hTv, halfTwistAut_mk, he1, map_smul, smul_smul]
  · rw [hTv, halfTwistAut_mk, he2, map_smul, smul_smul]
    congr 1
    field_simp

/-- The image of the middle half-twist, in the same way: every automorphism that represents it
scales the class of the pairing `v`, which this half-twist caps, by some `a`, and the class of
`v - δ • u` by `-A ^ 4 * a`. -/
theorem rep_halfTwist_one_apply (A : Kˣ) (T : StateSpace A ≃ₗ[K] StateSpace A)
    (hT : QuotientGroup.mk T = rep A (Surface.SphereFour.halfTwist 1)) :
    ∃ a : K, T (StateSpace.mk A ![0, 1]) = a • StateSpace.mk A ![0, 1] ∧
      T (StateSpace.mk A ![-peripheralValue (A : K) 0, 1]) =
        (-(A : K) ^ 4 * a) • StateSpace.mk A ![-peripheralValue (A : K) 0, 1] := by
  have hA : (A : K) ≠ 0 := A.ne_zero
  rw [rep_halfTwist] at hT
  obtain ⟨c, hc⟩ := LinearEquiv.mem_center_iff.mp (QuotientGroup.eq.mp hT.symm)
  have hTv : ∀ v, T v = c • halfTwistAut A 1 v := by
    intro v
    have h := congrArg (halfTwistAut A 1) (hc v)
    rw [LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel, map_smul] at h
    exact h
  have he1 : (halfTwistMatrix (A : K) 1).mulVec ![0, 1] = (-(A : K)⁻¹ ^ 3) • ![0, 1] := by
    ext i
    fin_cases i <;>
      simp [halfTwistMatrix, cupCap, peripheralValue, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.one_apply]
    field_simp
    ring
  have he2 : (halfTwistMatrix (A : K) 1).mulVec ![-peripheralValue (A : K) 0, 1] =
      (A : K) • ![-peripheralValue (A : K) 0, 1] := by
    ext i
    fin_cases i <;>
      simp [halfTwistMatrix, cupCap, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.one_apply]
  refine ⟨c * (-(A : K)⁻¹ ^ 3), ?_, ?_⟩
  · rw [hTv, halfTwistAut_mk, he1, map_smul, smul_smul]
  · rw [hTv, halfTwistAut_mk, he2, map_smul, smul_smul]
    congr 1
    field_simp

/-- At level `p ≥ 7` the representation at `A` is not its mirror image: no automorphism that
represents the image of the first half-twist has the two eigenvalues in the quotient `-A⁻⁴`,
which is the quotient for the inverse half-twist and for the parameter `A⁻¹`. -/
theorem rep_halfTwist_zero_apply_ne {A : Kˣ} {p : ℕ} (hp : 7 ≤ p)
    (hA : IsPrimitiveRoot (A : K) (2 * p)) (T : StateSpace A ≃ₗ[K] StateSpace A)
    (hT : QuotientGroup.mk T = rep A (Surface.SphereFour.halfTwist 0)) (a : K)
    (ha : T (StateSpace.mk A ![1, 0]) = a • StateSpace.mk A ![1, 0]) :
    T (StateSpace.mk A ![1, -peripheralValue (A : K) 0]) ≠
      (-(A : K)⁻¹ ^ 4 * a) • StateSpace.mk A ![1, -peripheralValue (A : K) 0] := by
  have hA0 : (A : K) ≠ 0 := A.ne_zero
  have hinj := StateSpace.mk_injective (radical_eq_bot_of_isPrimitiveRoot hp hA)
  obtain ⟨a', h1, h2⟩ := rep_halfTwist_zero_apply A T hT
  have haa : a = a' := by
    rw [h1, ← map_smul, ← map_smul] at ha
    simpa using (congrFun (hinj ha) 0).symm
  subst haa
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, ← map_zero T] at h1
    have := congrFun (hinj (T.injective h1)) 0
    simp at this
  intro h
  rw [h2, ← map_smul, ← map_smul] at h
  have h0 := congrFun (hinj h) 0
  simp only [Matrix.smul_cons, smul_eq_mul, mul_one, Matrix.cons_val_zero] at h0
  have h8 : (A : K) ^ 8 = 1 := by
    have h4 : (A : K) ^ 4 = (A : K)⁻¹ ^ 4 := by
      have := mul_right_cancel₀ ha0 h0
      linear_combination -this
    field_simp at h4
    linear_combination h4
  have := Nat.le_of_dvd (by norm_num) ((hA.pow_eq_one_iff_dvd 8).mp h8)
  omega

/-! ### The Kauffman bracket -/

/-- The state space and the representation are those of the Kauffman bracket.  The state space
is the quotient of the space of combinations of the Temperley–Lieb diagrams with no bottom point
and four top points, the pairings of the four points without crossings, by the radical of the
bracket form, which glues two combinations along the sphere and gives each closed curve the
value `δ`.  The half-twist `σ_{i+1}` sends the class of a combination `z` to the class of
`A • z + A⁻¹ • e_{i+1} z`, the bracket of the crossing that it adds, where `e_{i+1}` is the
generator of the Temperley–Lieb algebra on four strands, stacked on `z`. -/
theorem exists_skein_quotient (A : Kˣ) :
    ∃ π : (TemperleyLiebB.Diagram 0 4 →₀ K) →ₗ[K] StateSpace A,
      Function.Surjective π ∧
      (∀ z, π z = 0 ↔ ∀ w, TemperleyLiebB.compose (peripheralValue (A : K) 0) w
        (TemperleyLiebB.flipLin z) (TemperleyLiebB.Diagram.id 0) = 0) ∧
      ∀ i : Fin 3, ∃ T : StateSpace A ≃ₗ[K] StateSpace A,
        rep A (Surface.SphereFour.halfTwist i) = QuotientGroup.mk T ∧
        ∀ z, T (π z) = π ((A : K) • z + (A : K)⁻¹ •
          TemperleyLiebB.compose (peripheralValue (A : K) 0) z (Finsupp.single
            (TemperleyLiebB.Diagram.cupCap (i : ℕ) (Nat.add_lt_add_right i.isLt 1)) 1)) := by
  have hπ : ∀ x : Fin 2 → K,
      (StateSpace.mk A).comp (toSkein (K := K)).symm.toLinearMap (toSkein x) =
        StateSpace.mk A x := by
    intro x
    simp
  refine ⟨(StateSpace.mk A).comp (toSkein (K := K)).symm.toLinearMap,
    (StateSpace.mk_surjective A).comp (toSkein (K := K)).symm.surjective, fun z => ?_,
    fun i => ⟨halfTwistAut A i, rep_halfTwist A i, fun z => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (toSkein (K := K)).surjective z
    rw [hπ]
    have hmem : StateSpace.mk A x = 0 ↔ (gram (A : K)).mulVec x = 0 := by
      refine (Submodule.Quotient.mk_eq_zero (radical (A : K))).trans ?_
      rw [radical, LinearMap.mem_ker, Matrix.toLin'_apply]
    rw [hmem]
    constructor
    · intro h w
      obtain ⟨y, rfl⟩ := (toSkein (K := K)).surjective w
      rw [compose_toSkein_flipLin, h, dotProduct_zero]
    · intro h
      funext j
      have hj := h (toSkein (Pi.single j 1))
      rw [compose_toSkein_flipLin, single_dotProduct, one_mul] at hj
      exact hj
  · obtain ⟨x, rfl⟩ := (toSkein (K := K)).surjective z
    rw [compose_toSkein_cupCap, ← map_smul, ← map_smul, ← map_add, hπ, hπ, halfTwistAut_mk,
      halfTwistMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]

end QuantumRep.SphereFour.Sanity
