import Canon.Topology.VectorBundle.StringStructure
import Canon.Topology.VectorBundle.StringStructure.Widening.PinSpinMathlib
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.VectorBundle.StableFrames
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.FiberBundle.Basic

/-!
# Tests for the spin group of a real inner product space

`Spin(V)` is tested against the page's own form (the even elements of `Pin(V)`), against
Mathlib's spin group, and by its values: `{±1}` for `V = 0` and for `V = ℝ`, and the circle
`{a + b e₁e₂ : a² + b² = 1}` for `V = ℂ`. The induced maps `Spin(φ)` are the restrictions of
`Cl(φ)` and of `Pin(φ)`, functorial in `φ`; complex conjugation of `ℂ` inverts the circle.

The covering map `spinAd` is characterised by `x v x⁻¹`; it is multiplicative, isometric, of
determinant `1` and onto the isometries of determinant `1` (Cartan–Dieudonné), sends `u w` to the
product of the reflections in `u^⊥` and `w^⊥`, and is the squaring map on the circle `Spin(ℂ)`,
with kernel `{±1}`.
-/

namespace InnerProductSpace

open CliffordAlgebra

section SpinGroup

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The quadratic form under `Spin(V)` is `v ↦ -‖v‖²`. -/
theorem negNormSq_eq_neg_norm_sq (v : V) : negNormSq V v = -‖v‖ ^ 2 :=
  negNormSq_value v

/-- A vector squares to `-‖v‖²` in the Clifford algebra that holds `Spin(V)`. -/
theorem ι_negNormSq_mul_self (v : V) :
    ι (negNormSq V) v * ι (negNormSq V) v =
      algebraMap ℝ (CliffordAlgebra (negNormSq V)) (-‖v‖ ^ 2) := by
  rw [ι_sq_scalar, negNormSq_value]

/-- The Clifford algebra of the line is `ℂ`, not `ℝ × ℝ`: it has no real character. -/
theorem isEmpty_algHom_cliffordAlgebra_line :
    IsEmpty (CliffordAlgebra (negNormSq ℝ) →ₐ[ℝ] ℝ) := by
  refine ⟨fun χ => ?_⟩
  have h := congrArg χ (ι_negNormSq_mul_self (1 : ℝ))
  rw [map_mul, AlgHom.commutes] at h
  have h0 := mul_self_nonneg (χ (ι (negNormSq ℝ) 1))
  simp only [norm_one, one_pow, Algebra.algebraMap_self, RingHom.id_apply] at h
  linarith

/-- `-1` lies in `Spin(V)`, for every `V`. -/
theorem neg_one_mem_spin : (-1 : (CliffordAlgebra (negNormSq V))ˣ) ∈ spin V :=
  CheckSpinPinEven.neg_one_mem_spin

/-- `-1 ≠ 1` in the units of the Clifford algebra: `Spin(V)` is never trivial. -/
theorem neg_one_ne_one_cliffordUnits : (-1 : (CliffordAlgebra (negNormSq V))ˣ) ≠ 1 := fun h => by
  have h1 : algebraMap ℝ (CliffordAlgebra (negNormSq V)) (-1) = algebraMap ℝ _ 1 := by
    rw [map_neg, map_one]
    exact congrArg Units.val h
  have h2 : (-1 : ℝ) = 1 := algebraMap_negNormSq_injective h1
  norm_num at h2

/-- A product of two unit vectors lies in `Spin(V)`. -/
theorem ι_mul_ι_mem_spin (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (x : (CliffordAlgebra (negNormSq V))ˣ)
    (hx : (x : CliffordAlgebra (negNormSq V)) = ι (negNormSq V) u * ι (negNormSq V) v) :
    x ∈ spin V :=
  Subgroup.subset_closure (Or.inr ⟨u, v, hu, hv, hx⟩)

/-- The page's form: `Spin(V)` is the group of the even elements of `Pin(V)`, the kernel of the
degree homomorphism `Pin(V) → ℤ/2`. -/
theorem mem_spin_iff_mem_pin_even (x : (CliffordAlgebra (negNormSq V))ˣ) :
    x ∈ spin V ↔ x ∈ pin V ∧ (x : CliffordAlgebra (negNormSq V)) ∈ evenOdd (negNormSq V) 0 :=
  mem_spin_iff_mem_pin_and_even x

/-- No vector lies in `Spin(V)`: a unit vector is an odd element of `Pin(V)`. -/
theorem ι_notMem_spin (u : V) (x : (CliffordAlgebra (negNormSq V))ˣ)
    (hx : (x : CliffordAlgebra (negNormSq V)) = ι (negNormSq V) u) : x ∉ spin V := fun h => by
  have := nontrivial_cliffordAlgebra_negNormSq (V := V)
  have h0 : (x : CliffordAlgebra (negNormSq V)) ∈ evenOdd (negNormSq V) 0 :=
    ((mem_spin_iff_mem_pin_and_even x).1 h).2
  have h1 : (x : CliffordAlgebra (negNormSq V)) ∈ evenOdd (negNormSq V) 1 :=
    hx ▸ ι_mem_evenOdd_one (negNormSq V) u
  exact x.ne_zero (Submodule.disjoint_def.mp (evenOdd_isCompl (negNormSq V)).disjoint _ h0 h1)

/-- Every element of `Spin(V)` is unitary for the Clifford conjugation. -/
theorem star_mul_self_of_mem_spin (x : (CliffordAlgebra (negNormSq V))ˣ) (hx : x ∈ spin V) :
    star (x : CliffordAlgebra (negNormSq V)) * x = 1 :=
  star_mul_self_of_mem_pin x (CheckSpinPinEven.spin_le_pin hx)

/-- The only scalars in `Spin(V)` are `1` and `-1`. -/
theorem eq_one_or_neg_one_of_algebraMap_mem_spin (x : (CliffordAlgebra (negNormSq V))ˣ)
    (hx : x ∈ spin V) (c : ℝ)
    (hc : (x : CliffordAlgebra (negNormSq V)) = algebraMap ℝ _ c) : c = 1 ∨ c = -1 := by
  have h := star_mul_self_of_mem_spin x hx
  rw [hc, star_def, AlgHom.commutes, reverse.commutes, ← map_mul] at h
  have h2 : c * c = 1 := algebraMap_negNormSq_injective (by rw [h, map_one])
  exact mul_self_eq_one_iff.1 h2

/-- For `V = 0` the group `Spin(V)` is `{1, -1}`. -/
theorem mem_spin_iff_of_subsingleton [Subsingleton V] (x : (CliffordAlgebra (negNormSq V))ˣ) :
    x ∈ spin V ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem s hs =>
      obtain hs | ⟨u, v, hu, -, -⟩ := hs
      · exact Or.inr (Units.ext (by rw [hs, Units.val_neg, Units.val_one]))
      · rw [Subsingleton.elim u 0, norm_zero] at hu
        exact absurd hu zero_ne_one
    | one => exact Or.inl rfl
    | mul a b _ _ ha hb =>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl (by rw [neg_mul_neg, one_mul])
    | inv a _ ha =>
      rcases ha with rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr (by rw [inv_neg, inv_one])
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact neg_one_mem_spin

/-- For `V ≠ 0` the group `Spin(V)` is Mathlib's spin group of the form `-‖·‖²`. -/
theorem mem_spin_iff_mem_mathlib_spinGroup [Nontrivial V]
    (x : (CliffordAlgebra (negNormSq V))ˣ) :
    x ∈ spin V ↔ (x : CliffordAlgebra (negNormSq V)) ∈ spinGroup (negNormSq V) :=
  mem_spin_iff_mem_spinGroup x

/-- For `V = 0` Mathlib's spin group is trivial and misses `-1`, which the page puts into
`Spin(V)` by hand. -/
theorem neg_one_notMem_mathlib_spinGroup [Subsingleton V] :
    (-1 : CliffordAlgebra (negNormSq V)) ∉ spinGroup (negNormSq V) := fun h => by
  have h1 : ((-1 : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) ∈
      spinGroup (negNormSq V) := by rwa [Units.val_neg, Units.val_one]
  have h2 := spinGroup.units_mem_lipschitzGroup h1
  have h3 : lipschitzGroup (negNormSq V) = ⊥ := by
    refine Subgroup.closure_eq_bot_iff.2 ?_
    rintro s ⟨m, hm⟩
    have := nontrivial_cliffordAlgebra_negNormSq (V := V)
    rw [Subsingleton.elim m 0, map_zero] at hm
    exact absurd hm.symm s.ne_zero
  rw [h3, Subgroup.mem_bot] at h2
  exact neg_one_ne_one_cliffordUnits h2

end SpinGroup

section Line

/-- For `V = ℝ` the group `Spin(V)` is `{1, -1}`: the two unit vectors `±1` only have the products
`±1`. -/
theorem mem_spin_real_iff (x : (CliffordAlgebra (negNormSq ℝ))ˣ) :
    x ∈ spin ℝ ↔ x = 1 ∨ x = -1 := by
  have h11 : ι (negNormSq ℝ) (1 : ℝ) * ι (negNormSq ℝ) (1 : ℝ) = -1 :=
    CheckSpinPinEven.ι_mul_self 1 norm_one
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem s hs =>
      obtain hs | ⟨u, v, hu, hv, hs⟩ := hs
      · exact Or.inr (Units.ext (by rw [hs, Units.val_neg, Units.val_one]))
      · rw [Real.norm_eq_abs] at hu hv
        rcases (abs_eq zero_le_one).mp hu with rfl | rfl <;>
          rcases (abs_eq zero_le_one).mp hv with rfl | rfl
        · exact Or.inr (Units.ext (by rw [hs, h11, Units.val_neg, Units.val_one]))
        · exact Or.inl (Units.ext (by rw [hs, map_neg, mul_neg, h11, neg_neg, Units.val_one]))
        · exact Or.inl (Units.ext (by rw [hs, map_neg, neg_mul, h11, neg_neg, Units.val_one]))
        · exact Or.inr (Units.ext (by
            rw [hs, map_neg, neg_mul_neg, h11, Units.val_neg, Units.val_one]))
    | one => exact Or.inl rfl
    | mul a b _ _ ha hb =>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl (by rw [neg_mul_neg, one_mul])
    | inv a _ ha =>
      rcases ha with rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr (by rw [inv_neg, inv_one])
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact neg_one_mem_spin

end Line

section Circle

/-- In `Cl(ℂ)` the vectors `1` and `i` anticommute. -/
theorem ι_I_mul_ι_one :
    ι (negNormSq ℂ) Complex.I * ι (negNormSq ℂ) 1 =
      -(ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I) := by
  have h := ι_mul_ι_add_swap (Q := negNormSq ℂ) 1 Complex.I
  have hp : QuadraticMap.polar (negNormSq ℂ) 1 Complex.I = 0 := by
    simp only [QuadraticMap.polar, negNormSq_value, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  rw [hp, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The element `e₁e₂ = 1 · i` of `Cl(ℂ)` squares to `-1`. -/
theorem ι_one_mul_ι_I_mul_self :
    ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I *
      (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I) = -1 := by
  have h1 : ι (negNormSq ℂ) (1 : ℂ) * ι (negNormSq ℂ) (1 : ℂ) = -1 :=
    CheckSpinPinEven.ι_mul_self 1 norm_one
  have h2 : ι (negNormSq ℂ) Complex.I * ι (negNormSq ℂ) Complex.I = -1 :=
    CheckSpinPinEven.ι_mul_self Complex.I Complex.norm_I
  calc ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I *
        (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)
      = ι (negNormSq ℂ) 1 * (ι (negNormSq ℂ) Complex.I * ι (negNormSq ℂ) 1) *
          ι (negNormSq ℂ) Complex.I := by simp only [mul_assoc]
    _ = -(ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) 1 *
          (ι (negNormSq ℂ) Complex.I * ι (negNormSq ℂ) Complex.I)) := by
        rw [ι_I_mul_ι_one]
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [h1, h2, neg_mul_neg, one_mul]

/-- A vector of `ℂ` in the Clifford algebra, in terms of the basis vectors `1` and `i`. -/
theorem ι_complex_eq (u : ℂ) :
    ι (negNormSq ℂ) u = u.re • ι (negNormSq ℂ) 1 + u.im • ι (negNormSq ℂ) Complex.I := by
  have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul]

/-- The product of two vectors of `ℂ` in the Clifford algebra. -/
theorem ι_mul_ι_complex (u v : ℂ) :
    ι (negNormSq ℂ) u * ι (negNormSq ℂ) v =
      algebraMap ℝ _ (-(u.re * v.re + u.im * v.im)) +
        (u.re * v.im - u.im * v.re) • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I) := by
  have h1 : ι (negNormSq ℂ) (1 : ℂ) * ι (negNormSq ℂ) (1 : ℂ) = -1 :=
    CheckSpinPinEven.ι_mul_self 1 norm_one
  have h2 : ι (negNormSq ℂ) Complex.I * ι (negNormSq ℂ) Complex.I = -1 :=
    CheckSpinPinEven.ι_mul_self Complex.I Complex.norm_I
  rw [ι_complex_eq u, ι_complex_eq v]
  simp only [add_mul, mul_add, smul_mul_smul_comm, h1, h2, ι_I_mul_ι_one,
    Algebra.algebraMap_eq_smul_one]
  module

/-- `1` and `e₁e₂` are linearly independent in `Cl(ℂ)`. -/
theorem eq_zero_of_algebraMap_add_smul_eq_zero (a b : ℝ)
    (h : algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) a +
      b • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I) = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero] at h
    exact ⟨algebraMap_negNormSq_injective (by rw [h, map_zero]), hb⟩
  · exfalso
    have hJ : ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I =
        algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) (-(a / b)) := by
      have h' := congrArg (fun y => b⁻¹ • y) h
      simp only [smul_add, smul_zero, inv_smul_smul₀ hb, Algebra.algebraMap_eq_smul_one,
        smul_smul] at h'
      rw [Algebra.algebraMap_eq_smul_one, neg_smul, div_eq_inv_mul]
      exact eq_neg_of_add_eq_zero_right h'
    have hsq := ι_one_mul_ι_I_mul_self
    rw [hJ, ← map_mul] at hsq
    have h3 : -(a / b) * -(a / b) = -1 := algebraMap_negNormSq_injective (by
      rw [hsq, map_neg, map_one])
    nlinarith [mul_self_nonneg (a / b)]

/-- For `V = ℂ`, the plane, `Spin(V)` is the circle of the elements `a + b e₁e₂` with
`a² + b² = 1`, where `e₁e₂ = 1 · i` squares to `-1`. -/
theorem mem_spin_complex_iff (x : (CliffordAlgebra (negNormSq ℂ))ˣ) :
    x ∈ spin ℂ ↔ ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ (x : CliffordAlgebra (negNormSq ℂ)) =
      algebraMap ℝ _ a + b • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I) := by
  have hJ := ι_one_mul_ι_I_mul_self
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem s hs =>
      obtain hs | ⟨u, v, hu, hv, hs⟩ := hs
      · exact ⟨-1, 0, by norm_num, by rw [hs, zero_smul, add_zero, map_neg, map_one]⟩
      · have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
          have := Complex.sq_norm u
          rw [hu, Complex.normSq_apply] at this
          nlinarith
        have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
          have := Complex.sq_norm v
          rw [hv, Complex.normSq_apply] at this
          nlinarith
        refine ⟨-(u.re * v.re + u.im * v.im), u.re * v.im - u.im * v.re, ?_, by
          rw [hs, ι_mul_ι_complex]⟩
        have : (-(u.re * v.re + u.im * v.im)) ^ 2 + (u.re * v.im - u.im * v.re) ^ 2 =
            (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by ring
        rw [this, hu2, hv2, one_mul]
    | one => exact ⟨1, 0, by norm_num, by rw [Units.val_one, zero_smul, add_zero, map_one]⟩
    | mul y z _ _ hy hz =>
      obtain ⟨a, b, hab, hy⟩ := hy
      obtain ⟨c, d, hcd, hz⟩ := hz
      refine ⟨a * c - b * d, a * d + b * c, ?_, ?_⟩
      · have : (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 =
            (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
        rw [this, hab, hcd, one_mul]
      · rw [Units.val_mul, hy, hz]
        simp only [add_mul, mul_add, hJ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
    | inv y _ hy =>
      obtain ⟨a, b, hab, hy⟩ := hy
      refine ⟨a, -b, by rw [neg_sq, hab], Units.inv_eq_of_mul_eq_one_right ?_⟩
      have key : (algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) a +
          b • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)) *
          (algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) a +
          -b • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)) =
          (a ^ 2 + b ^ 2) • (1 : CliffordAlgebra (negNormSq ℂ)) := by
        simp only [add_mul, mul_add, hJ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rw [hy, key, hab, one_smul]
  · rintro ⟨a, b, hab, hx⟩
    refine ι_mul_ι_mem_spin 1 (⟨-a, b⟩ : ℂ) norm_one ?_ x ?_
    · have := Complex.sq_norm (⟨-a, b⟩ : ℂ)
      rw [Complex.normSq_apply] at this
      have h2 : ‖(⟨-a, b⟩ : ℂ)‖ ^ 2 = 1 := by rw [this]; nlinarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    · rw [hx, ι_mul_ι_complex 1 ⟨-a, b⟩]
      simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero, sub_zero, neg_neg]

end Circle

section SpinMap

variable {V W U : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- `Spin(φ)` is the restriction to `Spin(V)` of the algebra map `Cl(φ) : Cl(V) → Cl(W)` that
extends `φ`. -/
theorem exists_algHom_spinMap (φ : V →ₗᵢ[ℝ] W) :
    ∃ F : CliffordAlgebra (negNormSq V) →ₐ[ℝ] CliffordAlgebra (negNormSq W),
      (∀ v, F (ι (negNormSq V) v) = ι (negNormSq W) (φ v)) ∧
      ∀ x : spin V, ((spinMap φ x : (CliffordAlgebra (negNormSq W))ˣ) :
        CliffordAlgebra (negNormSq W)) = F (x : (CliffordAlgebra (negNormSq V))ˣ) := by
  refine ⟨CliffordAlgebra.map { φ.toLinearMap with map_app' := fun v => ?_ }, fun v => ?_,
    fun x => rfl⟩
  · simp only [negNormSq_value, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map]
  · rw [map_apply_ι]
    rfl

/-- `Spin(φ)` sends the product of two vectors `u v` to `φ(u) φ(v)`. -/
theorem spinMap_val_ι_mul_ι (φ : V →ₗᵢ[ℝ] W) (x : spin V) (u v : V)
    (hx : ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) =
      ι (negNormSq V) u * ι (negNormSq V) v) :
    ((spinMap φ x : (CliffordAlgebra (negNormSq W))ˣ) : CliffordAlgebra (negNormSq W)) =
      ι (negNormSq W) (φ u) * ι (negNormSq W) (φ v) := by
  obtain ⟨F, hF, hx'⟩ := exists_algHom_spinMap φ
  rw [hx', hx, map_mul, hF, hF]

/-- `Spin(φ)` sends `-1` to `-1`. -/
theorem spinMap_val_neg_one (φ : V →ₗᵢ[ℝ] W) (x : spin V)
    (hx : ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) = -1) :
    ((spinMap φ x : (CliffordAlgebra (negNormSq W))ˣ) : CliffordAlgebra (negNormSq W)) = -1 := by
  obtain ⟨F, -, hx'⟩ := exists_algHom_spinMap φ
  rw [hx', hx, map_neg, map_one]

/-- `Spin` of the identity is the identity. -/
theorem spinMap_id (x : spin V) : spinMap (LinearIsometry.id : V →ₗᵢ[ℝ] V) x = x := by
  obtain ⟨F, hF, hx'⟩ := exists_algHom_spinMap (LinearIsometry.id : V →ₗᵢ[ℝ] V)
  have hid : F = AlgHom.id ℝ _ := CliffordAlgebra.hom_ext (LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, hF, AlgHom.id_apply, LinearIsometry.id_apply])
  exact Subtype.ext (Units.ext (by rw [hx', hid, AlgHom.id_apply]))

/-- `Spin` respects composition: `Spin(ψ ∘ φ) = Spin(ψ) ∘ Spin(φ)`. -/
theorem spinMap_comp (ψ : W →ₗᵢ[ℝ] U) (φ : V →ₗᵢ[ℝ] W) (x : spin V) :
    spinMap (ψ.comp φ) x = spinMap ψ (spinMap φ x) := by
  obtain ⟨F, hF, hx'⟩ := exists_algHom_spinMap (ψ.comp φ)
  obtain ⟨G, hG, hy⟩ := exists_algHom_spinMap ψ
  obtain ⟨H, hH, hz⟩ := exists_algHom_spinMap φ
  have hcomp : F = G.comp H := CliffordAlgebra.hom_ext (LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, hF, AlgHom.comp_apply, hH, hG]
    rfl)
  exact Subtype.ext (Units.ext (by rw [hx', hy, hz, hcomp, AlgHom.comp_apply]))

/-- The page's form of `Spin(φ)`: it is the restriction of `Pin(φ)` to `Spin(V) ⊆ Pin(V)`. -/
theorem spinMap_eq_pinMap (φ : V →ₗᵢ[ℝ] W) (x : spin V)
    (hx : (x : (CliffordAlgebra (negNormSq V))ˣ) ∈ pin V) :
    (spinMap φ x : (CliffordAlgebra (negNormSq W))ˣ) = pinMap V φ ⟨x, hx⟩ :=
  rfl

/-- The isometry `-1` of `V` induces the identity of `Spin(V)`: the elements of `Spin(V)` are
even. -/
theorem spinMap_neg (x : spin V) :
    spinMap (LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V).toLinearIsometry x = x := by
  obtain ⟨F, hF, hx'⟩ := exists_algHom_spinMap
    (LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V).toLinearIsometry
  have hinv : F = involute := CliffordAlgebra.hom_ext (LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, hF, involute_ι, ← map_neg]
    rfl)
  exact Subtype.ext (Units.ext (by
    rw [hx', hinv, CheckSpinPinEven.involute_val_of_mem_spin _ x.2]))

/-- Complex conjugation, a reflection of the plane `ℂ`, induces the inversion of the circle
`Spin(ℂ)`. -/
theorem spinMap_conj (x : spin ℂ) : spinMap Complex.conjLIE.toLinearIsometry x = x⁻¹ := by
  obtain ⟨F, hF, hx'⟩ := exists_algHom_spinMap Complex.conjLIE.toLinearIsometry
  obtain ⟨a, b, hab, hx⟩ := (mem_spin_complex_iff x).1 x.2
  refine Subtype.ext (Units.ext ?_)
  rw [hx', Subgroup.coe_inv]
  refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
  have h1 : F (ι (negNormSq ℂ) 1) = ι (negNormSq ℂ) 1 := by
    rw [hF]
    exact congrArg _ (map_one (starRingEnd ℂ))
  have h2 : F (ι (negNormSq ℂ) Complex.I) = -ι (negNormSq ℂ) Complex.I := by
    rw [hF, ← map_neg]
    exact congrArg _ Complex.conj_I
  rw [hx, map_add, AlgHom.commutes, map_smul, map_mul, h1, h2]
  simp only [add_mul, mul_add, mul_neg, smul_neg, ι_one_mul_ι_I_mul_self,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have h3 : (1 : CliffordAlgebra (negNormSq ℂ)) = (a ^ 2 + b ^ 2) • 1 := by rw [hab, one_smul]
  conv_rhs => rw [h3]
  module

end SpinMap

section SpinAd

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The vectors embed into `Cl(V)`. -/
theorem ι_negNormSq_injective : Function.Injective (ι (negNormSq V)) :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  ι_injective_of_invertible_two (negNormSq V)

/-- Conjugation by an element of `Spin(V)` carries vectors to vectors. -/
theorem exists_ι_eq_conj (x : (CliffordAlgebra (negNormSq V))ˣ) (hx : x ∈ spin V) (v : V) :
    ∃ w : V, ι (negNormSq V) w = x * ι (negNormSq V) v * (x⁻¹ : (CliffordAlgebra (negNormSq V))ˣ) := by
  have gen : ∀ s : (CliffordAlgebra (negNormSq V))ˣ,
      ((s : CliffordAlgebra (negNormSq V)) = -1 ∨ ∃ u w : V, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧
        (s : CliffordAlgebra (negNormSq V)) = ι _ u * ι _ w) → ∀ v : V, ∃ w : V,
      ι (negNormSq V) w = s * ι (negNormSq V) v * (s⁻¹ : (CliffordAlgebra (negNormSq V))ˣ) := by
    rintro s (hs | ⟨a, b, ha, hb, hs⟩) v
    · have hinv : ((s⁻¹ : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) = -1 :=
        Units.inv_eq_of_mul_eq_one_right (by rw [hs, neg_mul_neg, one_mul])
      exact ⟨v, by rw [hs, hinv, neg_mul, one_mul, mul_neg, mul_one, neg_neg]⟩
    · have hinv : ((s⁻¹ : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) =
          ι _ b * ι _ a := Units.inv_eq_of_mul_eq_one_right (by
        rw [hs, mul_assoc, ← mul_assoc (ι _ b), CheckSpinPinEven.ι_mul_self b hb, neg_one_mul,
          mul_neg, CheckSpinPinEven.ι_mul_self a ha, neg_neg])
      rw [hs, hinv, show ι (negNormSq V) a * ι _ b * ι _ v * (ι _ b * ι _ a) =
        ι _ a * (ι _ b * ι _ v * ι _ b) * ι _ a by simp only [mul_assoc], ι_mul_ι_mul_ι,
        ι_mul_ι_mul_ι]
      exact ⟨_, rfl⟩
  induction hx using Subgroup.closure_induction'' generalizing v with
  | mem s hs => exact gen s hs v
  | inv_mem s hs =>
    refine gen s⁻¹ ?_ v
    rcases hs with hs | ⟨a, b, ha, hb, hs⟩
    · exact Or.inl (Units.inv_eq_of_mul_eq_one_right (by rw [hs, neg_mul_neg, one_mul]))
    · exact Or.inr ⟨b, a, hb, ha, Units.inv_eq_of_mul_eq_one_right (by
        rw [hs, mul_assoc, ← mul_assoc (ι _ b), CheckSpinPinEven.ι_mul_self b hb, neg_one_mul,
          mul_neg, CheckSpinPinEven.ι_mul_self a ha, neg_neg])⟩
  | one => exact ⟨v, by rw [inv_one, Units.val_one, one_mul, mul_one]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨w, hw⟩ := hz v
    obtain ⟨w', hw'⟩ := hy w
    exact ⟨w', by rw [hw', hw, mul_inv_rev, Units.val_mul, Units.val_mul]; simp only [mul_assoc]⟩

/-- The defining property of the covering map: `spinAd x v` is the vector `x v x⁻¹`. -/
theorem ι_spinAd (x : spin V) (v : V) :
    ι (negNormSq V) (spinAd x v) = (x : (CliffordAlgebra (negNormSq V))ˣ) * ι (negNormSq V) v *
      ((x : (CliffordAlgebra (negNormSq V))ˣ)⁻¹ : (CliffordAlgebra (negNormSq V))ˣ) := by
  obtain ⟨w, hw⟩ := exists_ι_eq_conj x.1 x.2 v
  have h : spinAd x v = w := by
    simp only [spinAd, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← mul_assoc, ← hw, equivExterior,
      changeFormEquiv_apply, changeForm_ι]
    exact ExteriorAlgebra.ι_leftInverse w
  rw [h, hw]

/-- The covering map sends `1` to the identity. -/
theorem spinAd_one : spinAd (1 : spin V) = LinearMap.id :=
  LinearMap.ext fun v => ι_negNormSq_injective (by
    rw [ι_spinAd, OneMemClass.coe_one, inv_one, Units.val_one, one_mul, mul_one,
      LinearMap.id_apply])

/-- The covering map is multiplicative. -/
theorem spinAd_mul (x y : spin V) : spinAd (x * y) = spinAd x ∘ₗ spinAd y :=
  LinearMap.ext fun v => ι_negNormSq_injective (by
    rw [LinearMap.comp_apply, ι_spinAd, ι_spinAd, ι_spinAd, Subgroup.coe_mul, mul_inv_rev,
      Units.val_mul, Units.val_mul]
    simp only [mul_assoc])

/-- `spinAd x⁻¹` is the inverse of `spinAd x`: the covering map takes values in the linear
automorphisms of `V`. -/
theorem spinAd_inv_comp (x : spin V) : spinAd x⁻¹ ∘ₗ spinAd x = LinearMap.id := by
  rw [← spinAd_mul, inv_mul_cancel, spinAd_one]

/-- An element of `Spin(V)` that commutes with every vector lies in the kernel of the covering
map. -/
theorem spinAd_eq_id_of_commute (x : spin V)
    (hx : ∀ v : V, ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) *
      ι (negNormSq V) v = ι (negNormSq V) v * (x : (CliffordAlgebra (negNormSq V))ˣ)) :
    spinAd x = LinearMap.id :=
  LinearMap.ext fun v => ι_negNormSq_injective (by
    rw [ι_spinAd, hx, mul_assoc, Units.mul_inv, mul_one, LinearMap.id_apply])

/-- The covering map takes values in the isometries of `V`. -/
theorem norm_spinAd (x : spin V) (v : V) : ‖spinAd x v‖ = ‖v‖ := by
  have h1 := ι_negNormSq_mul_self (spinAd x v)
  rw [ι_spinAd, show ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) *
      ι (negNormSq V) v * ((x : (CliffordAlgebra (negNormSq V))ˣ)⁻¹ :
        (CliffordAlgebra (negNormSq V))ˣ) * ((x : (CliffordAlgebra (negNormSq V))ˣ) *
      ι (negNormSq V) v * ((x : (CliffordAlgebra (negNormSq V))ˣ)⁻¹ :
        (CliffordAlgebra (negNormSq V))ˣ)) =
      (x : (CliffordAlgebra (negNormSq V))ˣ) * (ι (negNormSq V) v * ι (negNormSq V) v) *
      ((x : (CliffordAlgebra (negNormSq V))ˣ)⁻¹ : (CliffordAlgebra (negNormSq V))ˣ) by
    simp only [mul_assoc, Units.inv_mul_cancel_left], ι_negNormSq_mul_self, ← Algebra.commutes,
    mul_assoc, Units.mul_inv, mul_one] at h1
  have h2 : -‖v‖ ^ 2 = -‖spinAd x v‖ ^ 2 := algebraMap_negNormSq_injective h1
  have h3 : ‖spinAd x v‖ ^ 2 = ‖v‖ ^ 2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- The covering map sends `-1` to the identity: its kernel contains `±1`. -/
theorem spinAd_of_val_eq_neg_one (x : spin V)
    (hx : ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) = -1) :
    spinAd x = LinearMap.id :=
  LinearMap.ext fun v => ι_negNormSq_injective (by
    have hinv : (((x : (CliffordAlgebra (negNormSq V))ˣ)⁻¹ : (CliffordAlgebra (negNormSq V))ˣ) :
        CliffordAlgebra (negNormSq V)) = -1 :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hx, neg_mul_neg, one_mul])
    rw [ι_spinAd, hx, hinv, neg_mul, one_mul, mul_neg, mul_one, neg_neg, LinearMap.id_apply])

/-- Conjugation by a unit vector `u` is minus the reflection in the hyperplane `u^⊥`. -/
theorem ι_mul_ι_mul_ι_eq_reflection (u v : V) (hu : ‖u‖ = 1) :
    ι (negNormSq V) u * ι (negNormSq V) v * ι (negNormSq V) u =
      ι (negNormSq V) ((ℝ ∙ u)ᗮ.reflection v) := by
  have hpol : QuadraticMap.polar (negNormSq V) u v = -(2 * inner ℝ u v) := by
    simp only [negNormSq, QuadraticMap.polar, neg_apply,
      LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply, inner_add_left,
      inner_add_right, real_inner_comm v u]
    ring
  have hr : (ℝ ∙ u)ᗮ.reflection v = v - (2 * inner ℝ u v) • u := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu]
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
    module
  rw [ι_mul_ι_mul_ι, hpol, negNormSq_value, hu, hr]
  congr 1
  module

/-- The value of the covering map on a generator: the product `u w` of two unit vectors goes to
the rotation `R_u ∘ R_w`, the composite of the reflections in the hyperplanes `u^⊥` and `w^⊥`. -/
theorem spinAd_of_val_eq_ι_mul_ι (x : spin V) (u w : V) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hx : ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) =
      ι (negNormSq V) u * ι (negNormSq V) w) (v : V) :
    spinAd x v = (ℝ ∙ u)ᗮ.reflection ((ℝ ∙ w)ᗮ.reflection v) :=
  ι_negNormSq_injective (by
    have hinv : (((x : (CliffordAlgebra (negNormSq V))ˣ)⁻¹ : (CliffordAlgebra (negNormSq V))ˣ) :
        CliffordAlgebra (negNormSq V)) = ι _ w * ι _ u :=
      Units.inv_eq_of_mul_eq_one_right (by
        rw [hx, mul_assoc, ← mul_assoc (ι _ w), CheckSpinPinEven.ι_mul_self w hw, neg_one_mul,
          mul_neg, CheckSpinPinEven.ι_mul_self u hu, neg_neg])
    rw [ι_spinAd, hx, hinv, show ι (negNormSq V) u * ι _ w * ι _ v * (ι _ w * ι _ u) =
      ι _ u * (ι _ w * ι _ v * ι _ w) * ι _ u by simp only [mul_assoc],
      ι_mul_ι_mul_ι_eq_reflection w v hw, ι_mul_ι_mul_ι_eq_reflection u _ hu])


/-- A product of reflections in hyperplanes is `spinAd x`, or `spinAd x` followed by one more
reflection. -/
theorem exists_spinAd_of_reflections (l : List V) :
    (∃ x : spin V, ∀ v, (l.map fun a => (ℝ ∙ a)ᗮ.reflection).prod v = spinAd x v) ∨
      ∃ (x : spin V) (u : V), u ≠ 0 ∧
        ∀ v, (l.map fun a => (ℝ ∙ a)ᗮ.reflection).prod v = (ℝ ∙ u)ᗮ.reflection (spinAd x v) := by
  induction l with
  | nil => exact Or.inl ⟨1, fun v => by rw [spinAd_one]; rfl⟩
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases ha : a = 0
    · have hid : ∀ v : V, (ℝ ∙ a)ᗮ.reflection v = v := fun v =>
        Submodule.reflection_mem_subspace_eq_self (by
          rw [ha, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_zero_right])
      rcases ih with ⟨x, hx⟩ | ⟨x, u, hu, hx⟩
      · exact Or.inl ⟨x, fun v => by rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hid, hx]⟩
      · exact Or.inr ⟨x, u, hu, fun v => by rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hid, hx]⟩
    · rcases ih with ⟨x, hx⟩ | ⟨x, u, hu, hx⟩
      · exact Or.inr ⟨x, a, ha, fun v => by rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hx]⟩
      · have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
        have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
        have hspan : ∀ c : V, c ≠ 0 → (ℝ ∙ (‖c‖⁻¹ • c)) = (ℝ ∙ c) := fun c hc =>
          Submodule.span_singleton_smul_eq
            (IsUnit.mk0 _ (inv_ne_zero (norm_pos_iff.2 hc).ne')) c
        have ha1 : ‖(‖a‖⁻¹ • a)‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
        have hu1 : ‖(‖u‖⁻¹ • u)‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
        obtain ⟨y, hy, hyv⟩ := CheckSpinPinEven.exists_spin_eq_mul (‖a‖⁻¹ • a) (‖u‖⁻¹ • u) ha1 hu1
        refine Or.inl ⟨⟨y, hy⟩ * x, fun v => ?_⟩
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hx, spinAd_mul, LinearMap.comp_apply,
          spinAd_of_val_eq_ι_mul_ι ⟨y, hy⟩ _ _ ha1 hu1 hyv]
        simp only [hspan a ha, hspan u hu]

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- The reflection in the hyperplane orthogonal to a non-zero vector has determinant `-1`. -/
theorem det_reflection_orthogonal_singleton (u : V) (hu : u ≠ 0) :
    LinearMap.det ((ℝ ∙ u)ᗮ.reflection.toLinearEquiv : V →ₗ[ℝ] V) = -1 := by
  have h := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ u)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hu, pow_one] at h
  exact h

/-- The covering map lands in the special orthogonal group: `spinAd x` has determinant `1`. -/
theorem det_spinAd (x : spin V) : LinearMap.det (spinAd x) = 1 := by
  obtain ⟨x, hx⟩ := x
  induction hx using Subgroup.closure_induction with
  | mem s hs =>
    rcases hs with hs | ⟨u, w, hu, hw, hs⟩
    · rw [spinAd_of_val_eq_neg_one _ hs, LinearMap.det_id]
    · have h : spinAd ⟨s, Subgroup.subset_closure (Or.inr ⟨u, w, hu, hw, hs⟩)⟩ =
          ((ℝ ∙ u)ᗮ.reflection.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ
            ((ℝ ∙ w)ᗮ.reflection.toLinearEquiv : V →ₗ[ℝ] V) :=
        LinearMap.ext fun v => spinAd_of_val_eq_ι_mul_ι _ u w hu hw hs v
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; exact zero_ne_one hu
      have hw0 : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; exact zero_ne_one hw
      rw [h, LinearMap.det_comp, det_reflection_orthogonal_singleton u hu0,
        det_reflection_orthogonal_singleton w hw0, neg_mul_neg, one_mul]
  | one => exact (congrArg LinearMap.det spinAd_one).trans LinearMap.det_id
  | mul a b ha hb iha ihb =>
    have h := spinAd_mul (⟨a, ha⟩ : spin V) ⟨b, hb⟩
    exact (congrArg LinearMap.det h).trans (by rw [LinearMap.det_comp, iha, ihb, one_mul])
  | inv a ha iha =>
    have h := spinAd_mul (⟨a⁻¹, inv_mem ha⟩ : spin V) ⟨a, ha⟩
    have h1 : (⟨a⁻¹, inv_mem ha⟩ : spin V) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel a)
    rw [h1, spinAd_one] at h
    have h2 := congrArg LinearMap.det h
    rw [LinearMap.det_id, LinearMap.det_comp, iha, mul_one] at h2
    exact h2.symm

/-- The covering map is onto the special orthogonal group: every linear isometry of `V` of
determinant `1` is `spinAd x` for some `x` in `Spin(V)` (by the Cartan–Dieudonné theorem). -/
theorem exists_spinAd_eq (g : V ≃ₗᵢ[ℝ] V)
    (hg : LinearMap.det (g.toLinearEquiv : V →ₗ[ℝ] V) = 1) :
    ∃ x : spin V, spinAd x = (g.toLinearEquiv : V →ₗ[ℝ] V) := by
  obtain ⟨l, -, hl⟩ := g.reflections_generate_dim
  rcases exists_spinAd_of_reflections l with ⟨x, hx⟩ | ⟨x, u, hu, hx⟩
  · exact ⟨x, LinearMap.ext fun v => by
      change spinAd x v = g v
      rw [hl, hx]⟩
  · exfalso
    have h : (g.toLinearEquiv : V →ₗ[ℝ] V) =
        ((ℝ ∙ u)ᗮ.reflection.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ spinAd x :=
      LinearMap.ext fun v => by
        change g v = (ℝ ∙ u)ᗮ.reflection (spinAd x v)
        rw [hl, hx]
    rw [h, LinearMap.det_comp, det_reflection_orthogonal_singleton u hu, det_spinAd,
      mul_one] at hg
    norm_num at hg

end FiniteDimensional

end SpinAd

section CircleCover

/-- On the circle `Spin(ℂ)` the covering map is the squaring map: the element `a + b e₁e₂` acts
on the plane `ℂ` as the multiplication by `(a + b i)²`, the rotation by twice its angle. -/
theorem spinAd_complex (x : spin ℂ) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (hx : ((x : (CliffordAlgebra (negNormSq ℂ))ˣ) : CliffordAlgebra (negNormSq ℂ)) =
      algebraMap ℝ _ a + b • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)) (z : ℂ) :
    spinAd x z = ((a : ℂ) + b * Complex.I) ^ 2 * z := by
  have h1 : ι (negNormSq ℂ) (1 : ℂ) * ι (negNormSq ℂ) (1 : ℂ) = -1 :=
    CheckSpinPinEven.ι_mul_self 1 norm_one
  have h2 : ι (negNormSq ℂ) Complex.I * ι (negNormSq ℂ) Complex.I = -1 :=
    CheckSpinPinEven.ι_mul_self Complex.I Complex.norm_I
  have hJ := ι_one_mul_ι_I_mul_self
  have hJ1 : ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I * ι (negNormSq ℂ) 1 =
      ι (negNormSq ℂ) Complex.I := by
    rw [mul_assoc, ι_I_mul_ι_one, mul_neg, ← mul_assoc, h1, neg_mul, one_mul, neg_neg]
  have h1J : ι (negNormSq ℂ) 1 * (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I) =
      -ι (negNormSq ℂ) Complex.I := by
    rw [← mul_assoc, h1, neg_mul, one_mul]
  have hJI : ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I * ι (negNormSq ℂ) Complex.I =
      -ι (negNormSq ℂ) 1 := by
    rw [mul_assoc, h2, mul_neg, mul_one]
  have hIJ : ι (negNormSq ℂ) Complex.I * (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I) =
      ι (negNormSq ℂ) 1 := by
    rw [← mul_assoc, ι_I_mul_ι_one, neg_mul, mul_assoc, h2, mul_neg, mul_one, neg_neg]
  have hinv : (((x : (CliffordAlgebra (negNormSq ℂ))ˣ)⁻¹ : (CliffordAlgebra (negNormSq ℂ))ˣ) :
      CliffordAlgebra (negNormSq ℂ)) =
      algebraMap ℝ _ a + -b • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    have key : (algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) a +
        b • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)) *
        (algebraMap ℝ (CliffordAlgebra (negNormSq ℂ)) a +
        -b • (ι (negNormSq ℂ) 1 * ι (negNormSq ℂ) Complex.I)) =
        (a ^ 2 + b ^ 2) • (1 : CliffordAlgebra (negNormSq ℂ)) := by
      simp only [add_mul, mul_add, hJ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one]
      module
    rw [hx, key, hab, one_smul]
  refine ι_negNormSq_injective ?_
  rw [ι_spinAd, hx, hinv, ι_complex_eq z, ι_complex_eq (((a : ℂ) + b * Complex.I) ^ 2 * z)]
  simp only [add_mul, mul_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, hJ1, h1J, hJI, hIJ, smul_neg, smul_add, neg_mul, neg_neg]
  simp only [Complex.mul_re, Complex.mul_im, pow_two, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  module

/-- On the circle `Spin(ℂ)` the kernel of the covering map is exactly `{1, -1}`: the map is a
double cover of the rotation group of the plane. -/
theorem spinAd_complex_eq_id_iff (x : spin ℂ) :
    spinAd x = LinearMap.id ↔
      (x : (CliffordAlgebra (negNormSq ℂ))ˣ) = 1 ∨ (x : (CliffordAlgebra (negNormSq ℂ))ˣ) = -1 := by
  constructor
  · intro h
    obtain ⟨a, b, hab, hx⟩ := (mem_spin_complex_iff x).1 x.2
    have h1 := spinAd_complex x a b hab hx 1
    rw [h, LinearMap.id_apply, mul_one] at h1
    have h2 : ((a : ℂ) + b * Complex.I) * ((a : ℂ) + b * Complex.I) = 1 := by rw [← sq, ← h1]
    rcases mul_self_eq_one_iff.1 h2 with h3 | h3
    · have ha : a = 1 := by simpa using congrArg Complex.re h3
      have hb : b = 0 := by simpa using congrArg Complex.im h3
      exact Or.inl (Units.ext (by rw [hx, ha, hb, zero_smul, add_zero, map_one, Units.val_one]))
    · have ha : a = -1 := by simpa using congrArg Complex.re h3
      have hb : b = 0 := by simpa using congrArg Complex.im h3
      exact Or.inr (Units.ext (by
        rw [hx, ha, hb, zero_smul, add_zero, map_neg, map_one, Units.val_neg, Units.val_one]))
  · rintro (h | h)
    · rw [show x = 1 from Subtype.ext h, spinAd_one]
    · exact spinAd_of_val_eq_neg_one x (by rw [h, Units.val_neg, Units.val_one])

end CircleCover

end InnerProductSpace

namespace Bundle.GCocycle

/-!
# Tests for Čech cocycles

A cocycle with values in `G` presents a principal `G`-bundle. The tests give the frame bundle
of a manifold (transition functions: the derivatives of the coordinate changes), the trivial
bundle in arbitrary frames, the principal bundle as a fibre bundle core of Mathlib, and the
Möbius double cover of the pseudocircle, which is isomorphic to no cocycle with trivial
transition functions; with values in a discrete group a transition function is constant on a
connected overlap. Isomorphism of cocycles is reflexive, symmetric and transitive; pullbacks are
functorial, trivial along constant maps, and keep isomorphisms. The source's notion comes back
from cocycles: a reduction of the stabilised tangent bundle is a cocycle with charts and frames
comparing its transition functions with the stabilised tangent coordinate changes; such a
reduction to matrices of determinant `1` makes the Jacobian determinants a coboundary, and the
trivial cocycle on `ℝⁿ` carries a `G`-structure for every `G → O`.
-/

section Cocycle

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [TopologicalSpace X]

/-- The opens of a cocycle cover the space. -/
theorem iUnion_U (c : GCocycle G X) : ⋃ a, c.U a = Set.univ :=
  Set.eq_univ_of_forall fun a => Set.mem_iUnion.2 ⟨a, c.mem_U a⟩

/-- On the overlaps the transition functions in the two directions are inverse to each other. -/
theorem transition_inv (c : GCocycle G X) (a b y : X) (ha : y ∈ c.U a) (hb : y ∈ c.U b) :
    c.transition b a y = (c.transition a b y)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((c.transition_comp a b a y ha hb ha).trans (c.transition_self a y ha))

/-- A constant function with a value other than `1` is not a transition function. -/
theorem not_exists_transition_eq_const [Nonempty X] (g : G) (hg : g ≠ 1) :
    ¬ ∃ c : GCocycle G X, ∀ a b y, c.transition a b y = g := fun ⟨c, hc⟩ =>
  hg ((hc _ _ _).symm.trans
    (c.transition_self (Classical.arbitrary X) _ (c.mem_U (Classical.arbitrary X))))

/-- Frames over the whole space: any family of continuous maps `h a : X → G` gives the cocycle
with transition functions `h b · (h a)⁻¹` (the trivial bundle, seen in the frames `h`). -/
theorem exists_transition_eq_mul_inv [IsTopologicalGroup G] (h : X → C(X, G)) :
    ∃ c : GCocycle G X, (∀ a, c.U a = Set.univ) ∧
      ∀ a b y, c.transition a b y = h b y * (h a y)⁻¹ :=
  ⟨{ U := fun _ => Set.univ
     isOpen_U := fun _ => isOpen_univ
     mem_U := fun _ => Set.mem_univ _
     transition := fun a b y => h b y * (h a y)⁻¹
     continuousOn_transition := fun a b =>
       ((h b).continuous.mul (h a).continuous.inv).continuousOn
     transition_self := fun a y _ => mul_inv_cancel _
     transition_comp := fun a b c y _ _ _ => by group }, fun _ => rfl, fun _ _ _ => rfl⟩

/-- With values in a discrete group, a transition function is constant on a connected overlap. -/
theorem transition_eq_of_isPreconnected [DiscreteTopology G] (c : GCocycle G X) (a b : X)
    (h : IsPreconnected (c.U a ∩ c.U b)) (y y' : X) (hy : y ∈ c.U a ∩ c.U b)
    (hy' : y' ∈ c.U a ∩ c.U b) : c.transition a b y = c.transition a b y' :=
  h.constant (c.continuousOn_transition a b) hy hy'

/-- The principal bundle of a cocycle, as a fibre bundle core of Mathlib with fibre `G`: its
charts are indexed by the points, over the opens of the cocycle, and its coordinate changes are
the left translations by the transition functions. -/
theorem exists_fiberBundleCore [IsTopologicalGroup G] (c : GCocycle G X) :
    ∃ Z : FiberBundleCore X X G, (∀ a, Z.baseSet a = c.U a) ∧ (∀ a, Z.indexAt a = a) ∧
      ∀ a b y g, Z.coordChange a b y g = c.transition a b y * g :=
  ⟨{ baseSet := c.U
     isOpen_baseSet := c.isOpen_U
     indexAt := id
     mem_baseSet_at := c.mem_U
     coordChange := fun a b y g => c.transition a b y * g
     coordChange_self := fun a y hy g => by rw [c.transition_self a y hy, one_mul]
     continuousOn_coordChange := fun a b =>
       ((c.continuousOn_transition a b).comp continuousOn_fst fun _ hp => hp.1).mul
         continuousOn_snd
     coordChange_comp := fun a b d y hy g => by
       rw [← mul_assoc, c.transition_comp a b d y hy.1.1 hy.1.2 hy.2] },
    fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

end Cocycle

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The frame bundle of a manifold: a cocycle on the chart domains with values in the invertible
continuous linear maps of the model space, whose transition functions are the derivatives of the
coordinate changes. -/
theorem exists_transition_eq_tangentCoordChange :
    ∃ c : GCocycle (E →L[ℝ] E)ˣ M, (∀ a, c.U a = (chartAt H a).source) ∧
      ∀ a b y, y ∈ c.U a → y ∈ c.U b →
        ((c.transition a b y : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) =
          (tangentBundleCore I M).coordChange (achart H a) (achart H b) y := by
  classical
  have hself : ∀ a y, y ∈ (chartAt H a).source →
      (tangentBundleCore I M).coordChange (achart H a) (achart H a) y = 1 := fun a y hy =>
    ContinuousLinearMap.ext ((tangentBundleCore I M).coordChange_self (achart H a) y hy)
  have hcomp : ∀ a b d y, y ∈ (chartAt H a).source → y ∈ (chartAt H b).source →
      y ∈ (chartAt H d).source →
      (tangentBundleCore I M).coordChange (achart H b) (achart H d) y *
        (tangentBundleCore I M).coordChange (achart H a) (achart H b) y =
      (tangentBundleCore I M).coordChange (achart H a) (achart H d) y := fun a b d y ha hb hd =>
    ContinuousLinearMap.ext
      ((tangentBundleCore I M).coordChange_comp (achart H a) (achart H b) (achart H d) y
        ⟨⟨ha, hb⟩, hd⟩)
  let u : ∀ a b y, y ∈ (chartAt H a).source ∩ (chartAt H b).source → (E →L[ℝ] E)ˣ :=
    fun a b y hy =>
      ⟨(tangentBundleCore I M).coordChange (achart H a) (achart H b) y,
        (tangentBundleCore I M).coordChange (achart H b) (achart H a) y,
        (hcomp b a b y hy.2 hy.1 hy.2).trans (hself b y hy.2),
        (hcomp a b a y hy.1 hy.2 hy.1).trans (hself a y hy.1)⟩
  refine ⟨{ U := fun a => (chartAt H a).source
            isOpen_U := fun a => (chartAt H a).open_source
            mem_U := fun a => mem_chart_source H a
            transition := fun a b y =>
              if hy : y ∈ (chartAt H a).source ∩ (chartAt H b).source then u a b y hy else 1
            continuousOn_transition := fun a b => ?_
            transition_self := fun a y hy => ?_
            transition_comp := fun a b d y ha hb hd => ?_ }, fun _ => rfl, fun a b y ha hb => ?_⟩
  · refine Units.isEmbedding_embedProduct.continuousOn_iff.mpr ?_
    refine ContinuousOn.congr
      (f := fun y => ((tangentBundleCore I M).coordChange (achart H a) (achart H b) y,
        MulOpposite.op ((tangentBundleCore I M).coordChange (achart H b) (achart H a) y))) ?_ ?_
    · exact ((tangentBundleCore I M).continuousOn_coordChange _ _).prodMk
        (MulOpposite.continuous_op.comp_continuousOn
          (((tangentBundleCore I M).continuousOn_coordChange _ _).mono fun _ h => ⟨h.2, h.1⟩))
    · intro y hy
      simp only [Function.comp_apply, dif_pos hy]
      rfl
  · rw [dif_pos ⟨hy, hy⟩]
    exact Units.ext (hself a y hy)
  · rw [dif_pos ⟨hb, hd⟩, dif_pos ⟨ha, hb⟩, dif_pos ⟨ha, hd⟩]
    exact Units.ext (hcomp a b d y ha hb hd)
  · change ((dite _ _ _ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = _
    rw [dif_pos ⟨ha, hb⟩]

end Frames

section Iso

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [TopologicalSpace X]

/-- The pullback along the identity is the cocycle itself. -/
theorem pullback_id (c : GCocycle G X) : c.pullback (ContinuousMap.id X) = c :=
  rfl

/-- Pulling back along a composite is pulling back twice. -/
theorem pullback_comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (c : GCocycle G X)
    (f : C(Y, X)) (g : C(Z, Y)) : c.pullback (f.comp g) = (c.pullback f).pullback g :=
  rfl

/-- The pullback along a constant map has trivial transition functions. -/
theorem pullback_const_transition {Y : Type*} [TopologicalSpace Y] (c : GCocycle G X) (x : X)
    (a b y : Y) : (c.pullback (ContinuousMap.const Y x)).transition a b y = 1 :=
  c.transition_self x x (c.mem_U x)

/-- Every cocycle is isomorphic to itself. -/
theorem nonempty_iso_self (c : GCocycle G X) : Nonempty (c.Iso c) :=
  ⟨{ gauge := fun _ _ => 1
     continuousOn_gauge := fun _ => continuousOn_const
     transition_eq := fun _ _ _ _ _ _ _ => by rw [one_mul, inv_one, mul_one] }⟩

/-- Isomorphism of cocycles is symmetric: the inverse gauge changes. -/
theorem nonempty_iso_symm [IsTopologicalGroup G] (c c' : GCocycle G X) (e : c.Iso c') :
    Nonempty (c'.Iso c) :=
  ⟨{ gauge := fun a y => (e.gauge a y)⁻¹
     continuousOn_gauge := fun a => (e.continuousOn_gauge a).inv.mono fun _ hy => ⟨hy.2, hy.1⟩
     transition_eq := fun a b y ha' ha hb' hb => by
       rw [e.transition_eq a b y ha ha' hb hb']
       group }⟩

/-- The cocycle of the frames `h` is isomorphic to any cocycle with trivial transition functions:
`h` is the gauge change. -/
theorem nonempty_iso_of_transition_eq_mul_inv (h : X → C(X, G)) (c c' : GCocycle G X)
    (hc : ∀ a b y, c.transition a b y = 1)
    (hc' : ∀ a b y, c'.transition a b y = h b y * (h a y)⁻¹) : Nonempty (c.Iso c') :=
  ⟨{ gauge := fun a y => h a y
     continuousOn_gauge := fun a => (h a).continuous.continuousOn
     transition_eq := fun a b y _ _ _ _ => by rw [hc, hc', mul_one] }⟩

/-- Isomorphic cocycles have isomorphic pullbacks. -/
theorem nonempty_iso_pullback {Y : Type*} [TopologicalSpace Y] (c c' : GCocycle G X)
    (e : c.Iso c') (f : C(Y, X)) : Nonempty ((c.pullback f).Iso (c'.pullback f)) :=
  ⟨{ gauge := fun a y => e.gauge (f a) (f y)
     continuousOn_gauge := fun a =>
       (e.continuousOn_gauge (f a)).comp f.continuous.continuousOn fun _ hy => hy
     transition_eq := fun a b y ha ha' hb hb' => e.transition_eq (f a) (f b) (f y) ha ha' hb hb' }⟩

/-- For a discrete structure group the gauge change of an isomorphism is constant on every
preconnected part of `U a ∩ U' a`. -/
theorem gauge_eq_of_isPreconnected [DiscreteTopology G] (c c' : GCocycle G X) (e : c.Iso c')
    (a : X) {s : Set X} (hs : IsPreconnected s) (hsub : s ⊆ c.U a ∩ c'.U a) {y z : X}
    (hy : y ∈ s) (hz : z ∈ s) : e.gauge a y = e.gauge a z :=
  hs.constant ((e.continuousOn_gauge a).mono hsub) hy hz

/-- Isomorphism of cocycles is transitive, with the composite gauge change given: at a point `y`
it is read in the frames at `y` of the middle cocycle, and near any point it is a product of
continuous functions. -/
theorem exists_iso_trans_gauge [IsTopologicalGroup G] (c c' c'' : GCocycle G X) (e : c.Iso c')
    (e' : c'.Iso c'') : ∃ e'' : c.Iso c'', ∀ a y,
      e''.gauge a y = c''.transition y a y * e'.gauge y y * e.gauge y y * c.transition a y y := by
  have key : ∀ a y₀ y, y ∈ c.U a → y ∈ c''.U a → y ∈ c.U y₀ → y ∈ c'.U y₀ → y ∈ c''.U y₀ →
      c''.transition y a y * e'.gauge y y * e.gauge y y * c.transition a y y =
        c''.transition y₀ a y * e'.gauge y₀ y * e.gauge y₀ y * c.transition a y₀ y := by
    intro a y₀ y ha ha'' h0 h0' h0''
    have h1 := e.transition_eq y₀ y y h0 h0' (c.mem_U y) (c'.mem_U y)
    have h2 := e'.transition_eq y₀ y y h0' h0'' (c'.mem_U y) (c''.mem_U y)
    have h3 := c.transition_comp a y₀ y y ha h0 (c.mem_U y)
    have h4 := c''.transition_comp y y₀ a y (c''.mem_U y) h0'' ha''
    have h5 := transition_inv c'' y₀ y y h0'' (c''.mem_U y)
    rw [← h3, ← h4, h5, h2, h1]
    group
  refine ⟨{ gauge := fun a y => c''.transition y a y * e'.gauge y y * e.gauge y y *
              c.transition a y y
            continuousOn_gauge := fun a y₀ hy₀ => ?_
            transition_eq := fun a b y ha ha'' hb hb'' => ?_ }, fun _ _ => rfl⟩
  · have hN : c.U y₀ ∩ c'.U y₀ ∩ c''.U y₀ ∈ nhds y₀ :=
      Filter.inter_mem (Filter.inter_mem ((c.isOpen_U y₀).mem_nhds (c.mem_U y₀))
        ((c'.isOpen_U y₀).mem_nhds (c'.mem_U y₀))) ((c''.isOpen_U y₀).mem_nhds (c''.mem_U y₀))
    have hcont : ContinuousWithinAt (fun y => c''.transition y₀ a y * e'.gauge y₀ y *
        e.gauge y₀ y * c.transition a y₀ y) (c.U a ∩ c''.U a ∩ (c.U y₀ ∩ c'.U y₀ ∩ c''.U y₀))
        y₀ := by
      have m0 : y₀ ∈ c.U a ∩ c''.U a ∩ (c.U y₀ ∩ c'.U y₀ ∩ c''.U y₀) :=
        ⟨hy₀, ⟨c.mem_U y₀, c'.mem_U y₀⟩, c''.mem_U y₀⟩
      refine ContinuousWithinAt.mul (ContinuousWithinAt.mul (ContinuousWithinAt.mul ?_ ?_) ?_) ?_
      · exact ((c''.continuousOn_transition y₀ a).mono fun y hy => ⟨hy.2.2, hy.1.2⟩) y₀ m0
      · exact ((e'.continuousOn_gauge y₀).mono fun y hy => ⟨hy.2.1.2, hy.2.2⟩) y₀ m0
      · exact ((e.continuousOn_gauge y₀).mono fun y hy => ⟨hy.2.1.1, hy.2.1.2⟩) y₀ m0
      · exact ((c.continuousOn_transition a y₀).mono fun y hy => ⟨hy.1.1, hy.2.1.1⟩) y₀ m0
    refine ((continuousWithinAt_inter hN).1 hcont).congr_of_eventuallyEq ?_
      (key a y₀ y₀ hy₀.1 hy₀.2 (c.mem_U y₀) (c'.mem_U y₀) (c''.mem_U y₀))
    filter_upwards [inter_mem_nhdsWithin _ hN] with y hy
    exact key a y₀ y hy.1.1 hy.1.2 hy.2.1.1 hy.2.1.2 hy.2.2
  · have h3 := c.transition_comp a b y y ha hb (c.mem_U y)
    have h4 := c''.transition_comp a y b y ha'' (c''.mem_U y) hb''
    have h5 := transition_inv c'' a y y ha'' (c''.mem_U y)
    rw [← h4, ← h3, h5]
    group

/-- Isomorphism of cocycles is transitive. -/
theorem nonempty_iso_trans [IsTopologicalGroup G] (c c' c'' : GCocycle G X) (e : c.Iso c')
    (e' : c'.Iso c'') : Nonempty (c.Iso c'') :=
  let ⟨e'', _⟩ := exists_iso_trans_gauge c c' c'' e e'
  ⟨e''⟩

end Iso

section Pseudocircle

/-- The pseudocircle: two closed points `(true, i)` and two open points `(false, j)`; a set is
open when it contains both open points as soon as it contains a closed one. -/
def Pseudocircle : Type := Bool × Bool

instance : TopologicalSpace Pseudocircle where
  IsOpen s := ∀ i, ((true, i) : Pseudocircle) ∈ s → ∀ j, ((false, j) : Pseudocircle) ∈ s
  isOpen_univ := fun _ _ _ => trivial
  isOpen_inter := fun _ _ hs ht i hi j => ⟨hs i hi.1 j, ht i hi.2 j⟩
  isOpen_sUnion := fun _ hS i ⟨t, htS, hit⟩ j => ⟨t, htS, hS t htS i hit j⟩

/-- The sign of the point `y` in the frame at `a`: `-1` in the frame at the closed point
`(true, true)` at the open point `(false, true)`, and `1` otherwise. -/
def mobiusSign : Pseudocircle → Pseudocircle → ℤˣ
  | (true, true), (false, true) => -1
  | _, _ => 1

/-- The Möbius double cover of the pseudocircle, over the smallest neighbourhoods of the points:
the frames at the two closed points agree at one open point and differ by `-1` at the other. -/
def mobius : GCocycle ℤˣ Pseudocircle where
  U a := {y | y = a ∨ (a.1 = true ∧ y.1 = false)}
  isOpen_U a := fun i hi j => by
    rcases hi with hi | hi
    · exact Or.inr ⟨by rw [← hi], rfl⟩
    · exact absurd hi.2 Bool.noConfusion
  mem_U a := Or.inl rfl
  transition a b y := mobiusSign b y * (mobiusSign a y)⁻¹
  continuousOn_transition a b := by
    intro y hy
    rcases y with ⟨_ | _, j⟩
    · have hopen : IsOpen ({((false, j) : Pseudocircle)} : Set Pseudocircle) := fun i hi _ =>
        absurd (congrArg Prod.fst (Set.mem_singleton_iff.1 hi)) Bool.noConfusion
      refine ContinuousAt.continuousWithinAt ?_
      have h := (isOpen_singleton_iff_nhds_eq_pure _).1 hopen
      unfold ContinuousAt
      rw [h]
      exact tendsto_pure_nhds _ _
    · have ha : a = ((true, j) : Pseudocircle) := by
        rcases hy.1 with h | h
        · exact h.symm
        · exact absurd h.2 Bool.noConfusion
      have hb : b = ((true, j) : Pseudocircle) := by
        rcases hy.2 with h | h
        · exact h.symm
        · exact absurd h.2 Bool.noConfusion
      rw [ha, hb]
      simp only [mul_inv_cancel]
      exact continuousWithinAt_const
  transition_self a y _ := mul_inv_cancel _
  transition_comp a b c y _ _ _ := by group

/-- The Möbius double cover of the pseudocircle is not trivial: it is isomorphic to no cocycle with
trivial transition functions. -/
theorem isEmpty_iso_mobius (c : GCocycle ℤˣ Pseudocircle) (hc : ∀ a b y, c.transition a b y = 1) :
    IsEmpty (mobius.Iso c) := by
  refine ⟨fun e => ?_⟩
  have hconst : ∀ i j, e.gauge ((true, i) : Pseudocircle) ((false, j) : Pseudocircle) =
      e.gauge ((true, i) : Pseudocircle) ((true, i) : Pseudocircle) := fun i j => by
    have hmem : ((true, i) : Pseudocircle) ∈ mobius.U ((true, i) : Pseudocircle) ∩
        c.U ((true, i) : Pseudocircle) := ⟨mobius.mem_U _, c.mem_U _⟩
    have h := e.continuousOn_gauge ((true, i) : Pseudocircle) _ hmem
    obtain ⟨O, hO, hiO, hsub⟩ := mem_nhdsWithin.1
      (h ((isOpen_discrete {e.gauge ((true, i) : Pseudocircle) ((true, i) : Pseudocircle)}).mem_nhds
        rfl))
    exact hsub ⟨hO i hiO j, Or.inr ⟨rfl, rfl⟩, c.isOpen_U _ i (c.mem_U _) j⟩
  have key : ∀ j, (1 : ℤˣ) = e.gauge ((true, true) : Pseudocircle) ((true, true) : Pseudocircle) *
      mobius.transition ((true, false) : Pseudocircle) ((true, true) : Pseudocircle)
        ((false, j) : Pseudocircle) *
      (e.gauge ((true, false) : Pseudocircle) ((true, false) : Pseudocircle))⁻¹ := fun j => by
    rw [← hconst true j, ← hconst false j, ← hc ((true, false) : Pseudocircle)
      ((true, true) : Pseudocircle) ((false, j) : Pseudocircle)]
    exact e.transition_eq _ _ _ (Or.inr ⟨rfl, rfl⟩) (c.isOpen_U _ false (c.mem_U _) j)
      (Or.inr ⟨rfl, rfl⟩) (c.isOpen_U _ true (c.mem_U _) j)
  have h0 := key false
  have h1 := key true
  have t0 : mobius.transition ((true, false) : Pseudocircle) ((true, true) : Pseudocircle)
      ((false, false) : Pseudocircle) = 1 := rfl
  have t1 : mobius.transition ((true, false) : Pseudocircle) ((true, true) : Pseudocircle)
      ((false, true) : Pseudocircle) = -1 := rfl
  rw [t0, mul_one] at h0
  rw [t1, mul_neg, mul_one, neg_mul, ← h0] at h1
  exact absurd h1 (by decide)

end Pseudocircle

/-- The determinant of a stabilised matrix `diag(A, 1ₖ)` is the determinant of `A`. -/
theorem det_stabilize {m : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.stabilize k A).det = A.det := by
  simp [Matrix.stabilize]

end Bundle.GCocycle

namespace StableOrthogonalGroup

open Matrix (StableGeneralLinearGroup)

/-- The inclusion `O → GL_∞(ℝ)` on the image of `O(d)` is the inclusion `O(d) ⊆ GL(d, ℝ)`. -/
theorem toGL_mk (d : ℕ) (A : Matrix.orthogonalGroup (Fin d) ℝ) :
    toGL (Quotient.mk _ ⟨d, A⟩) = StableGeneralLinearGroup.of ℝ d (Unitary.toUnits A) :=
  rfl

/-- The inclusion `O → GL_∞(ℝ)` maps `1` to `1`. -/
theorem toGL_one : toGL 1 = 1 := by
  rw [DirectLimit.one_def 0, toGL_mk, map_one, map_one]

/-- The inclusion `O → GL_∞(ℝ)` respects products. -/
theorem toGL_mul (x y : StableOrthogonalGroup) : toGL (x * y) = toGL x * toGL y :=
  DirectLimit.induction₂ _ (fun i a b => by
    rw [DirectLimit.mul_def, toGL_mk, toGL_mk, toGL_mk, map_mul, map_mul]) x y

/-- The inclusion `O → GL_∞(ℝ)` respects inverses: `toGL x⁻¹` is inverse to `toGL x`. -/
theorem toGL_mul_toGL_inv (x : StableOrthogonalGroup) : toGL x * toGL x⁻¹ = 1 := by
  rw [← toGL_mul, mul_inv_cancel, toGL_one]

/-- The inclusion `O → GL_∞(ℝ)` respects inverses on the other side. -/
theorem toGL_inv_mul_toGL (x : StableOrthogonalGroup) : toGL x⁻¹ * toGL x = 1 := by
  rw [← toGL_mul, inv_mul_cancel, toGL_one]

end StableOrthogonalGroup

namespace Matrix.StableGeneralLinearGroup

/-- The map `GL(d, ℝ) → GL_∞(ℝ)` is continuous. -/
theorem continuous_of_real (d : ℕ) : Continuous (of ℝ d) :=
  continuous_quot_mk.comp continuous_sigmaMk

/-- A stabilised matrix has the same class in `GL_∞(R)`. -/
theorem of_stabilize {R : Type*} [Ring R] {d e : ℕ} (h : d ≤ e) (A : GL (Fin d) R) :
    of R e (GeneralLinearGroup.stabilize R d e h A) = of R d A :=
  Quotient.sound ⟨e, le_rfl, h, by
    simp only [GeneralLinearGroup.stabilize, MonoidHom.coe_mk, OneHom.coe_mk, Nat.leRecOn_self]⟩

/-- The determinant on `GL_∞(ℝ)`: it is the determinant at every finite stage. -/
theorem exists_det : ∃ D : StableGeneralLinearGroup ℝ → ℝ, Continuous D ∧ (∀ x, D x ≠ 0) ∧
    (∀ x y, D (x * y) = D x * D y) ∧ D 1 = 1 ∧
    ∀ d (A : GL (Fin d) ℝ), D (of ℝ d A) = (A : Matrix (Fin d) (Fin d) ℝ).det :=
  ⟨det, continuous_det, det_ne_zero, map_mul det, map_one det, det_of⟩

end Matrix.StableGeneralLinearGroup

namespace Manifold

open scoped Manifold
open Matrix (StableGeneralLinearGroup)
open StableOrthogonalGroup (toGL)

section Frames

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- The matrix of a tangent coordinate change is that of the linear map in the standard basis. -/
theorem tangentCoordMatrix_eq_linearMap_toMatrix (i j : atlas H M) (y : M) :
    tangentCoordMatrix I M i j y =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ((tangentBundleCore I M).coordChange i j y :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  ext r s
  simp [tangentCoordMatrix, LinearMap.toMatrix_apply]

/-- The tangent coordinate matrices compose. -/
theorem tangentCoordMatrix_comp {i j k : atlas H M} {y : M} (hi : y ∈ i.1.source)
    (hj : y ∈ j.1.source) (hk : y ∈ k.1.source) :
    tangentCoordMatrix I M j k y * tangentCoordMatrix I M i j y =
      tangentCoordMatrix I M i k y :=
  StableFrames.tangentCoordMatrix_mul hi hj hk

/-- The tangent coordinate matrix from a chart to itself is `1`. -/
theorem tangentCoordMatrix_refl {i : atlas H M} {y : M} (hi : y ∈ i.1.source) :
    tangentCoordMatrix I M i i y = 1 :=
  StableFrames.tangentCoordMatrix_self hi

/-- On the common domain of two charts `tangentCoordGL` is the tangent coordinate change. -/
theorem coe_tangentCoordGL {i j : atlas H M} {y : M} (hi : y ∈ i.1.source)
    (hj : y ∈ j.1.source) :
    (tangentCoordGL I M i j y : Matrix (Fin n) (Fin n) ℝ) = tangentCoordMatrix I M i j y :=
  StableFrames.tangentCoordGL_coe hi hj

/-- The stable tangent coordinate changes compose. -/
theorem of_tangentCoordGL_comp {i j k : atlas H M} {y : M} (hi : y ∈ i.1.source)
    (hj : y ∈ j.1.source) (hk : y ∈ k.1.source) :
    StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M j k y) *
        StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M i j y) =
      StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M i k y) := by
  rw [← map_mul]
  congr 1
  ext1
  rw [Units.val_mul, coe_tangentCoordGL hj hk, coe_tangentCoordGL hi hj, coe_tangentCoordGL hi hk,
    tangentCoordMatrix_comp hi hj hk]

/-- The stable tangent coordinate change from a chart to itself is `1`. -/
theorem of_tangentCoordGL_self {i : atlas H M} {y : M} (hi : y ∈ i.1.source) :
    StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M i i y) = 1 := by
  have : tangentCoordGL I M i i y = 1 := by
    ext1
    rw [coe_tangentCoordGL hi hi, tangentCoordMatrix_refl hi, Units.val_one]
  rw [this, map_one]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →ₜ* StableOrthogonalGroup}

/-- Having the same reduction is an equivalence relation on presentations, so a `G`-structure is
exactly a class of presentations joined by one isomorphism that respects the frames. -/
theorem equivalence_tangentReductionEquiv :
    Equivalence (TangentReduction.Equiv I M (ρ := ρ)) := by
  refine ⟨fun r => ?_, ?_, ?_⟩
  · refine ⟨{ gauge := fun _ _ => 1
              continuousOn_gauge := fun _ => continuousOn_const
              transition_eq := fun _ _ _ _ _ _ _ => by rw [one_mul, inv_one, mul_one] },
      fun a y ha _ => ?_⟩
    simp only [map_one, StableOrthogonalGroup.toGL_one, mul_one,
      of_tangentCoordGL_self (r.U_subset a ha), one_mul]
  · rintro r r' ⟨e, he⟩
    refine ⟨{ gauge := fun a y => (e.gauge a y)⁻¹
              continuousOn_gauge := fun a => (e.continuousOn_gauge a).inv.mono fun _ h => h.symm
              transition_eq := fun a b y ha ha' hb hb' => by
                rw [e.transition_eq a b y ha' ha hb' hb]; group }, fun a y ha ha' => ?_⟩
    have hs := r.U_subset a ha'
    have hs' := r'.U_subset a ha
    calc r.frame a y * toGL (ρ (e.gauge a y)⁻¹)
        = StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (r'.chart a) (r.chart a) y) *
            (StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (r.chart a) (r'.chart a) y) *
              r.frame a y) * toGL (ρ (e.gauge a y)⁻¹) := by
          rw [← mul_assoc (StableGeneralLinearGroup.of ℝ n _) _ (r.frame a y),
            of_tangentCoordGL_comp hs hs' hs, of_tangentCoordGL_self hs, one_mul]
      _ = _ := by
          rw [← he a y ha' ha, map_inv, mul_assoc, mul_assoc,
            StableOrthogonalGroup.toGL_mul_toGL_inv, mul_one]
  · rintro r r' r'' ⟨e, he⟩ ⟨e', he'⟩
    obtain ⟨e'', hg⟩ :=
      Bundle.GCocycle.exists_iso_trans_gauge r.toGCocycle r'.toGCocycle r''.toGCocycle e e'
    refine ⟨e'', fun a y ha ha'' => ?_⟩
    have hy := r.mem_U y
    have hy' := r'.mem_U y
    have hy'' := r''.mem_U y
    have sa := r.U_subset a ha
    have sa'' := r''.U_subset a ha''
    have sy := r.U_subset y hy
    have sy' := r'.U_subset y hy'
    have sy'' := r''.U_subset y hy''
    rw [hg, map_mul, map_mul, map_mul, StableOrthogonalGroup.toGL_mul,
      StableOrthogonalGroup.toGL_mul, StableOrthogonalGroup.toGL_mul, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, r''.spec y a y hy'' ha'', mul_assoc _ _ (toGL (ρ (e'.gauge y y))),
      he' y y hy' hy'', ← mul_assoc, of_tangentCoordGL_comp sy' sy'' sa'',
      mul_assoc _ _ (toGL (ρ (e.gauge y y))), he y y hy hy', ← mul_assoc,
      of_tangentCoordGL_comp sy sy' sa'', mul_assoc, r.spec a y y ha hy, ← mul_assoc,
      of_tangentCoordGL_comp sa sy sa'']

omit [IsTopologicalGroup G] in
/-- The chart at `a` of a presentation is a chart around `a`, so the stable frame at `a` is a
frame of `TM ⊕ ℝ^∞` at the point itself. -/
theorem mem_chart_source_of_tangentReduction (r : TangentReduction I M ρ) (a : M) :
    a ∈ (r.chart a).1.source :=
  r.U_subset a (r.mem_U a)

omit [IsTopologicalGroup G] in
/-- A presentation of a reduction of `TM ⊕ ℝᵏ` at one finite stage gives a reduction of the
stable tangent bundle, with the same cocycle and the same frames: this is the passage from
`O(n + k)` to `O`. -/
theorem exists_tangentReduction_of_stage (k : ℕ) (c : Bundle.GCocycle G M)
    (chart : M → atlas H M) (hU : ∀ a, c.U a ⊆ (chart a).1.source)
    (φ : G → Matrix.orthogonalGroup (Fin (n + k)) ℝ)
    (hρ : ∀ g, ρ g = Quotient.mk _ ⟨n + k, φ g⟩)
    (frame : M → M → GL (Fin (n + k)) ℝ) (hframe : ∀ a, ContinuousOn (frame a) (c.U a))
    (hspec : ∀ a b y, y ∈ c.U a → y ∈ c.U b →
      frame b y * Unitary.toUnits (φ (c.transition a b y)) =
        Matrix.GeneralLinearGroup.stabilize ℝ n (n + k) (Nat.le_add_right n k)
          (tangentCoordGL I M (chart a) (chart b) y) * frame a y) :
    ∃ r : TangentReduction I M ρ, r.toGCocycle = c ∧ r.chart = chart ∧
      ∀ a y, r.frame a y = StableGeneralLinearGroup.of ℝ (n + k) (frame a y) := by
  refine ⟨{ c with
    chart := chart
    U_subset := hU
    frame := fun a y => StableGeneralLinearGroup.of ℝ (n + k) (frame a y)
    continuousOn_frame := fun a =>
      (StableGeneralLinearGroup.continuous_of_real _).comp_continuousOn (hframe a)
    spec := fun a b y ha hb => ?_ }, rfl, rfl, fun _ _ => rfl⟩
  rw [hρ, StableOrthogonalGroup.toGL_mk, ← map_mul, hspec a b y ha hb, map_mul,
    StableGeneralLinearGroup.of_stabilize]

/-- Functoriality: a homomorphism `φ : G → K` over `O` turns a `G`-structure into a
`K`-structure with transition functions `φ ∘ g` and the same frames. With `φ = ρ` every
`G`-manifold is an `O`-manifold. -/
theorem exists_pushforward {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (σ : K →ₜ* StableOrthogonalGroup) (φ : G →ₜ* K) (hφ : ∀ g, σ (φ g) = ρ g) :
    ∃ f : StableTangentGStructure I M ρ → StableTangentGStructure I M σ,
      ∀ r : TangentReduction I M ρ, ∃ r' : TangentReduction I M σ, f (Quot.mk _ r) = Quot.mk _ r' ∧
        r'.U = r.U ∧ r'.chart = r.chart ∧ r'.frame = r.frame ∧
        ∀ a b y, r'.transition a b y = φ (r.transition a b y) := by
  let p : TangentReduction I M ρ → TangentReduction I M σ := fun r =>
    { U := r.U
      isOpen_U := r.isOpen_U
      mem_U := r.mem_U
      transition := fun a b y => φ (r.transition a b y)
      continuousOn_transition := fun a b =>
        φ.continuous.comp_continuousOn (r.continuousOn_transition a b)
      transition_self := fun a y hy => by rw [r.transition_self a y hy, map_one]
      transition_comp := fun a b c y ha hb hc => by
        rw [← map_mul, r.transition_comp a b c y ha hb hc]
      chart := r.chart
      U_subset := r.U_subset
      frame := r.frame
      continuousOn_frame := r.continuousOn_frame
      spec := fun a b y ha hb => by rw [hφ, r.spec a b y ha hb] }
  refine ⟨Quot.map p ?_, fun r => ⟨p r, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩⟩
  rintro r r' ⟨e, he⟩
  refine ⟨{ gauge := fun a y => φ (e.gauge a y)
            continuousOn_gauge := fun a => φ.continuous.comp_continuousOn (e.continuousOn_gauge a)
            transition_eq := fun a b y ha ha' hb hb' => ?_ }, fun a y ha ha' => ?_⟩
  · show φ _ = φ _ * φ _ * (φ _)⁻¹
    rw [e.transition_eq a b y ha ha' hb hb', map_mul, map_mul, map_inv]
  · show _ * toGL (σ (φ _)) = _
    rw [hφ]
    exact he a y ha ha'

omit [IsTopologicalGroup G] in
/-- If `ρ` has all its values of determinant `1` (as for `SO → O`, `Spin → O` and the trivial
group), a `G`-structure orients the manifold: there is a nowhere-zero function `s` whose sign,
carried by the Jacobians of the coordinate changes, is locally constant. -/
theorem exists_sign_of_det_eq_one (D : StableGeneralLinearGroup ℝ → ℝ) (hD : Continuous D)
    (hD0 : ∀ x, D x ≠ 0) (hDmul : ∀ x y, D (x * y) = D x * D y)
    (hDof : ∀ A : GL (Fin n) ℝ,
      D (StableGeneralLinearGroup.of ℝ n A) = (A : Matrix (Fin n) (Fin n) ℝ).det)
    (hρ : ∀ g, D (toGL (ρ g)) = 1) (r : TangentReduction I M ρ) :
    ∃ s : M → ℝ, ∀ x₀, ∀ᶠ x in nhds x₀,
      0 < (tangentCoordMatrix I M (achart H x) (achart H x₀) x).det * s x * s x₀ :=
  StableFrames.exists_sign hD hD0 hDmul hDof hρ r

omit [IsTopologicalGroup G] in
/-- For a subgroup `G` of `O` the frames at the points determine the structure: two presentations
give the same `G`-structure as soon as their frames at every point differ by an element of `G`. -/
theorem tangentReductionEquiv_iff (hρ : Topology.IsEmbedding ρ) (r r' : TangentReduction I M ρ) :
    TangentReduction.Equiv I M r r' ↔ ∀ y, ∃ g, r'.frame y y * toGL (ρ g) =
      StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (r.chart y) (r'.chart y) y) *
        r.frame y y :=
  StableFrames.equiv_iff hρ r r'

omit [IsTopologicalGroup G] in
/-- The metric that the frames of a `G`-structure contain is no restriction. An `O`-structure `s` is
a metric, and with each of them there is a `G`-structure on the principal `G`-bundle of `r`: its
frames are orthonormal for `s`. -/
theorem exists_tangentReduction_of_metric (r : TangentReduction I M ρ)
    (s : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup)) :
    ∃ r' : TangentReduction I M ρ, Nonempty (r.toGCocycle.Iso r'.toGCocycle) ∧
      ∀ y, ∃ k, r'.frame y y * toGL k =
        StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (s.chart y) (r'.chart y) y) *
          s.frame y y :=
  StableFrames.exists_of_metric r s

omit [IsTopologicalGroup G] in
/-- The principal bundles of any two `O`-structures are isomorphic: up to the metric there is one
`O`-structure. -/
theorem nonempty_iso_of_orthogonal
    (r s : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup)) :
    Nonempty (r.toGCocycle.Iso s.toGCocycle) :=
  StableFrames.nonempty_iso r s

/-- The metric is immaterial: the `G`-structures with frames orthonormal for a metric `s` correspond
one to one to those with frames orthonormal for any other metric `s'`, on the same principal
`G`-bundles. -/
theorem exists_equiv_of_metric
    (s s' : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup)) :
    ∃ e : StableTangentGStructure I M ρ ≃ StableTangentGStructure I M ρ,
      ∀ r : TangentReduction I M ρ, ∃ r' : TangentReduction I M ρ,
        e (Quot.mk _ r) = Quot.mk _ r' ∧ r'.toGCocycle = r.toGCocycle ∧
          ((∀ y, ∃ k, r.frame y y * toGL k =
              StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (s.chart y) (r.chart y) y) *
                s.frame y y) ↔
            ∀ y, ∃ k, r'.frame y y * toGL k =
              StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (s'.chart y) (r'.chart y) y) *
                s'.frame y y) :=
  StableFrames.exists_equiv_of_metric ρ s s'

attribute [local instance] StableOrthogonalGroup.isTopologicalGroup in
omit [IsTopologicalGroup G] in
/-- With a given metric `s` there is exactly one `O`-structure: the structure group `O` of the
stable tangent bundle is then no choice. -/
theorem existsUnique_orthogonal_of_metric
    (s : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup)) :
    ∃! q : StableTangentGStructure I M (ContinuousMonoidHom.id StableOrthogonalGroup),
      ∃ r, q = Quot.mk _ r ∧ ∀ y, ∃ k, r.frame y y * toGL k =
        StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (s.chart y) (r.chart y) y) *
          s.frame y y := by
  refine ⟨Quot.mk _ s, ⟨s, rfl, fun y => ⟨1, ?_⟩⟩, ?_⟩
  · rw [StableOrthogonalGroup.toGL_one, mul_one, of_tangentCoordGL_self (s.U_subset y (s.mem_U y)),
      one_mul]
  · rintro _ ⟨r, rfl, hr⟩
    exact (Quot.sound ((tangentReductionEquiv_iff Topology.IsEmbedding.id s r).2 hr)).symm

attribute [local instance] StableSpecialOrthogonalGroup.isTopologicalGroup in
omit [IsTopologicalGroup G] in
/-- Orientations, both ways: a manifold with a metric has an `SO`-structure if and only if there is
a nowhere-zero function `s` whose sign, carried by the Jacobians of the coordinate changes, is
locally constant. -/
theorem nonempty_specialOrthogonal_iff
    (r : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup)) :
    Nonempty (StableTangentGStructure I M StableSpecialOrthogonalGroup.inclusion) ↔
      ∃ s : M → ℝ, ∀ x₀, ∀ᶠ x in nhds x₀,
        0 < (tangentCoordMatrix I M (achart H x) (achart H x₀) x).det * s x * s x₀ :=
  .trans ⟨fun ⟨q⟩ => q.exists_rep.nonempty, fun ⟨r'⟩ => ⟨Quot.mk _ r'⟩⟩
    (StableFrames.nonempty_special_iff r)

end Frames

section Euclidean

variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The identity chart is the only chart of `ℝⁿ`, so all coordinate changes are `1`. -/
theorem of_tangentCoordGL_euclideanSpace
    (i j : atlas (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    StableGeneralLinearGroup.of ℝ n (tangentCoordGL 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) i j y) = 1 := by
  have hi : i.1 = OpenPartialHomeomorph.refl _ := i.2
  obtain rfl : i = j := Subtype.ext (hi.trans (j.2 : j.1 = OpenPartialHomeomorph.refl _).symm)
  exact of_tangentCoordGL_self (by rw [hi]; trivial)

omit [IsTopologicalGroup G] in
/-- An existence case: for every topological group `G`, every `ρ : G → O` and every stable
framing `f` of `ℝⁿ` there is a `G`-structure with trivial cocycle and frame `f`. -/
theorem exists_tangentReduction_euclideanSpace (ρ : G →ₜ* StableOrthogonalGroup)
    (f : C(EuclideanSpace ℝ (Fin n), StableGeneralLinearGroup ℝ)) :
    ∃ r : TangentReduction 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ρ,
      (∀ a, r.U a = Set.univ) ∧ (∀ a b y, r.transition a b y = 1) ∧
        ∀ a y, r.frame a y = f y :=
  ⟨{ U := fun _ => Set.univ
     isOpen_U := fun _ => isOpen_univ
     mem_U := fun _ => trivial
     transition := fun _ _ _ => 1
     continuousOn_transition := fun _ _ => continuousOn_const
     transition_self := fun _ _ _ => rfl
     transition_comp := fun _ _ _ _ _ _ _ => mul_one 1
     chart := fun a => achart _ a
     U_subset := fun _ _ _ => by simp [chartAt_self_eq]
     frame := fun _ y => f y
     continuousOn_frame := fun _ => f.continuous.continuousOn
     spec := fun _ _ _ _ _ => by
       rw [map_one, StableOrthogonalGroup.toGL_one, mul_one, of_tangentCoordGL_euclideanSpace,
         one_mul] },
    fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The structures of the trivial group on `ℝⁿ` are exactly its stable framings, the continuous
maps `ℝⁿ → GL_∞(ℝ)`: different framings are different structures, and covers and charts leave no
trace. -/
theorem exists_equiv_stableFraming [Subsingleton G] (ρ : G →ₜ* StableOrthogonalGroup) :
    ∃ e : StableTangentGStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ρ ≃
        C(EuclideanSpace ℝ (Fin n), StableGeneralLinearGroup ℝ),
      ∀ r y, e (Quot.mk _ r) y = r.frame y y := by
  have h1 : ∀ g : G, toGL (ρ g) = 1 := fun g => by
    rw [Subsingleton.elim g 1, map_one, StableOrthogonalGroup.toGL_one]
  have hloc : ∀ (r : TangentReduction 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ρ)
      (a y : EuclideanSpace ℝ (Fin n)), y ∈ r.U a → r.frame y y = r.frame a y := fun r a y ha => by
    have h := r.spec a y y ha (r.mem_U y)
    rwa [h1, mul_one, of_tangentCoordGL_euclideanSpace, one_mul] at h
  let F : TangentReduction 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ρ →
      C(EuclideanSpace ℝ (Fin n), StableGeneralLinearGroup ℝ) := fun r =>
    ⟨fun y => r.frame y y, continuous_iff_continuousAt.2 fun a =>
      ((r.continuousOn_frame a).continuousAt ((r.isOpen_U a).mem_nhds (r.mem_U a))).congr
        (Filter.eventually_of_mem ((r.isOpen_U a).mem_nhds (r.mem_U a))
          fun y hy => (hloc r a y hy).symm)⟩
  have hF : ∀ r r', TangentReduction.Equiv _ _ r r' → F r = F r' := fun r r' ⟨e, he⟩ => by
    ext y
    have h := he y y (r.mem_U y) (r'.mem_U y)
    rw [h1, mul_one, of_tangentCoordGL_euclideanSpace, one_mul] at h
    exact h.symm
  choose r hrU hrg hrf using fun f => exists_tangentReduction_euclideanSpace (n := n) ρ f
  refine ⟨⟨Quot.lift F hF, fun f => Quot.mk _ (r f), ?_, fun f => ?_⟩, fun _ _ => rfl⟩
  · refine fun q => Quot.inductionOn q fun s => Quot.sound ⟨
      { gauge := fun _ _ => 1
        continuousOn_gauge := fun _ => continuousOn_const
        transition_eq := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _ }, fun a y _ ha => ?_⟩
    rw [h1, mul_one, of_tangentCoordGL_euclideanSpace, one_mul, hrf]
    exact (hloc s a y ha).symm
  · ext y
    exact hrf f y y

omit [IsTopologicalGroup G] in
/-- Frames that differ by a transformation in the image of `ρ` give the same structure: on `ℝⁿ`
the constant framings `1` and `ρ g` are one `G`-structure. -/
theorem equiv_of_frame_eq_rho (ρ : G →ₜ* StableOrthogonalGroup) (g : G)
    (r r' : TangentReduction 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ρ)
    (ht : ∀ a b y, r.transition a b y = 1) (ht' : ∀ a b y, r'.transition a b y = 1)
    (hf : ∀ a y, r.frame a y = toGL (ρ g)) (hf' : ∀ a y, r'.frame a y = 1) :
    TangentReduction.Equiv _ _ r r' :=
  ⟨{ gauge := fun _ _ => g
     continuousOn_gauge := fun _ => continuousOn_const
     transition_eq := fun _ _ _ _ _ _ _ => by rw [ht, ht', mul_one, mul_inv_cancel] },
    fun a y _ _ => by rw [hf, hf', one_mul, of_tangentCoordGL_euclideanSpace, one_mul]⟩

/-- Stable framings of a point by `1` and by a reflection are different structures of the trivial
group: isomorphic principal bundles do not make equal structures. -/
theorem not_subsingleton_stableFraming :
    ¬ Subsingleton (StableTangentGStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) (1 : PUnit.{1} →ₜ* StableOrthogonalGroup)) := by
  intro hs
  obtain ⟨e, -⟩ := exists_equiv_stableFraming (n := n) (1 : PUnit.{1} →ₜ* StableOrthogonalGroup)
  obtain ⟨D, -, -, -, hD1, hDof⟩ := StableGeneralLinearGroup.exists_det
  have := e.symm.injective (Subsingleton.elim
    (e.symm (ContinuousMap.const _ (StableGeneralLinearGroup.of ℝ 1 (-1))))
    (e.symm (ContinuousMap.const _ 1)))
  have h := congrArg D (DFunLike.congr_fun this (0 : EuclideanSpace ℝ (Fin n)))
  rw [ContinuousMap.const_apply, ContinuousMap.const_apply, hDof, hD1] at h
  norm_num at h

end Euclidean

section Moebius

/-- The coordinates `ℝ × ℝ ≅ ℝ²`. -/
noncomputable def planeModelEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The model of the Möbius strip with `ℝ²` as vector space. -/
noncomputable abbrev moebiusModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ) :=
  (𝓘(ℝ, ℝ × ℝ)).transContinuousLinearEquiv planeModelEquiv

/-- Changing the coordinates of the model leaves the Jacobian determinants as they are. -/
theorem det_tangentCoordMatrix_moebiusStrip (x x₀ : MoebiusStrip) :
    (tangentCoordMatrix moebiusModel MoebiusStrip (achart (ℝ × ℝ) x) (achart (ℝ × ℝ) x₀) x).det =
      LinearMap.det (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x x₀ x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  rw [tangentCoordMatrix_eq_linearMap_toMatrix, LinearMap.det_toMatrix,
    tangentBundleCore_coordChange_achart, tangentCoordChange_def]
  have h1 : ((extChartAt moebiusModel x₀ : MoebiusStrip → EuclideanSpace ℝ (Fin 2)) ∘
      (extChartAt moebiusModel x).symm) =
      planeModelEquiv ∘ (((extChartAt 𝓘(ℝ, ℝ × ℝ) x₀ : MoebiusStrip → ℝ × ℝ) ∘
        (extChartAt 𝓘(ℝ, ℝ × ℝ) x).symm) ∘ planeModelEquiv.symm) := by
    ext z
    simp
  have h2 : Set.range (moebiusModel : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = Set.univ :=
    planeModelEquiv.surjective.range_eq
  have h3 : (extChartAt moebiusModel x x : EuclideanSpace ℝ (Fin 2)) =
      planeModelEquiv (extChartAt 𝓘(ℝ, ℝ × ℝ) x x) := by simp
  rw [h2, h3, h1, fderivWithin_univ, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearEquiv.symm_apply_apply]
  exact LinearMap.det_conj _ planeModelEquiv.toLinearEquiv

/-- A manifold that fails: the open Möbius strip has no `G`-structure for a `ρ` with values of
determinant `1`, in particular no stable framing. -/
theorem isEmpty_stableFraming_moebiusStrip :
    IsEmpty (StableTangentGStructure moebiusModel MoebiusStrip
      (1 : PUnit.{1} →ₜ* StableOrthogonalGroup)) := by
  refine ⟨fun q => ?_⟩
  induction q using Quot.ind with
  | mk r => ?_
  obtain ⟨D, hD, hD0, hDmul, hD1, hDof⟩ := StableGeneralLinearGroup.exists_det
  obtain ⟨s, hs⟩ := exists_sign_of_det_eq_one D hD hD0 hDmul (hDof 2)
    (fun g => by rw [show (1 : PUnit.{1} →ₜ* StableOrthogonalGroup) g = 1 from rfl,
      StableOrthogonalGroup.toGL_one, hD1]) r
  have o : _root_.Orientation ℝ (ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ))) :=
    (Module.finBasis ℝ (ℝ × ℝ)).orientation
  classical
  refine MoebiusStrip.not_exists_coherent_orientation
    ⟨fun x => if 0 < s x then o else -o, fun x₀ => ?_⟩
  filter_upwards [hs x₀] with x hx
  rw [det_tangentCoordMatrix_moebiusStrip] at hx
  have hd : LinearMap.det (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x x₀ x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ≠ 0 :=
    fun h0 => by rw [h0, zero_mul, zero_mul] at hx; exact lt_irrefl _ hx
  refine ⟨LinearMap.equivOfIsUnitDet (f := (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x x₀ x :
    ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) (isUnit_iff_ne_zero.2 hd),
    fun v => LinearMap.equivOfIsUnitDet_apply _ v, ?_⟩
  have hcard : Fintype.card (Fin (Module.finrank ℝ (ℝ × ℝ))) = Module.finrank ℝ (ℝ × ℝ) :=
    Fintype.card_fin _
  have hco : (LinearMap.equivOfIsUnitDet (f := (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x x₀ x :
      ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) (isUnit_iff_ne_zero.2 hd) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x x₀ x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
    LinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply _ v
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hss : s x * s x₀ < 0 := by nlinarith
    rw [(_root_.Orientation.map_eq_neg_iff_det_neg _ _ hcard).2 (by rw [hco]; exact hneg)]
    rcases mul_neg_iff.1 hss with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, if_neg h2.not_gt]
    · rw [if_neg h1.not_gt, if_pos h2]
      exact neg_neg o
  · have hss : 0 < s x * s x₀ := by nlinarith
    rw [(_root_.Orientation.map_eq_iff_det_pos _ _ hcard).2 (by rw [hco]; exact hpos)]
    rcases mul_pos_iff.1 hss with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, h1.not_gt, h2.not_gt]

end Moebius

end Manifold

namespace Matrix

section Stabilize

variable {R : Type} [CommRing R] {n : ℕ}

/-- The stabilised matrix `diag(A, 1ₖ)` acts by `A` on the first `n` coordinates and fixes the
`k` new coordinates, which come last: `diag(A, 1ₖ) (v, w) = (A v, w)`. -/
theorem stabilize_mulVec_append (k : ℕ) (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R)
    (w : Fin k → R) : Matrix.stabilize k A *ᵥ Fin.append v w = Fin.append (A *ᵥ v) w := by
  have h : Fin.append v w ∘ finSumFinEquiv = Sum.elim v w := by
    funext i
    cases i with
    | inl i => simp only [Function.comp_apply, finSumFinEquiv_apply_left, Fin.append_left,
        Sum.elim_inl]
    | inr i => simp only [Function.comp_apply, finSumFinEquiv_apply_right, Fin.append_right,
        Sum.elim_inr]
  funext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  simp only [Matrix.stabilize, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply]
  rw [submatrix_mulVec_equiv, Equiv.symm_symm, h, fromBlocks_mulVec]
  cases i with
  | inl i => simp only [Function.comp_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Sum.elim_comp_inl, zero_mulVec, add_zero,
      Fin.append_left]
  | inr i => simp only [Function.comp_apply, finSumFinEquiv_apply_right,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Sum.elim_comp_inr, zero_mulVec, zero_add,
      one_mulVec, Fin.append_right]

/-- The entries of `diag(A, 1ₖ)` in the two diagonal blocks: the entries of `A` in the first `n`
rows and columns, the identity matrix in the last `k`. -/
theorem stabilize_apply_diagonal_blocks (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    (∀ i j : Fin n, Matrix.stabilize k A (Fin.castAdd k i) (Fin.castAdd k j) = A i j) ∧
      ∀ i j : Fin k, Matrix.stabilize k A (Fin.natAdd n i) (Fin.natAdd n j) =
        if i = j then 1 else 0 := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simp only [Matrix.stabilize, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply,
      submatrix_apply, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁]
  · simp only [Matrix.stabilize, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply,
      submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂, one_apply]

/-- The stabilisation of a `1 × 1` matrix: `(a) ↦ diag(a, 1)`, the old entry first and the new
diagonal entry `1` last. -/
theorem stabilize_one_of_fin_one (a : R) : Matrix.stabilize 1 !![a] = !![a, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Non-example: the matrix with the new coordinate first, `diag(1, a)`, is not the
stabilisation of `(a)`; nor is `diag(a, -1)`. -/
theorem stabilize_one_ne :
    Matrix.stabilize 1 !![(2 : ℤ)] ≠ !![1, 0; 0, 2] ∧
      Matrix.stabilize 1 !![(2 : ℤ)] ≠ !![2, 0; 0, -1] := by
  rw [stabilize_one_of_fin_one]
  constructor <;> intro h
  · exact absurd (congrFun (congrFun h 0) 0) (by decide)
  · exact absurd (congrFun (congrFun h 1) 1) (by decide)

/-- Stabilisation loses nothing: `A` is the upper left block of `diag(A, 1ₖ)`. -/
theorem stabilize_injective (k : ℕ) :
    Function.Injective (Matrix.stabilize (R := R) (n := n) k) := fun A B h => by
  ext i j
  rw [← (stabilize_apply_diagonal_blocks k A).1 i j, h, (stabilize_apply_diagonal_blocks k B).1]

end Stabilize

namespace orthogonalGroup

/-- The inclusion `O(d) → O(d + 1)` is the block stabilisation `A ↦ diag(A, 1)` of the
underlying matrix: the source's map, restricted to orthogonal matrices and one new coordinate. -/
theorem coe_stabilize (d : ℕ) (A : Matrix.orthogonalGroup (Fin d) ℝ) :
    (Matrix.orthogonalGroup.stabilize d A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      Matrix.stabilize 1 (A : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

/-- The image of `A` under `O(d) → O(d + 1)` acts by `A` on `ℝᵈ`, the first `d` coordinates of
`ℝᵈ⁺¹`, and fixes the new last coordinate: it is compatible with the inclusion of `ℝᵈ` and is
the identity on the new basis vector. -/
theorem stabilize_mulVec_append (d : ℕ) (A : Matrix.orthogonalGroup (Fin d) ℝ) (v : Fin d → ℝ)
    (w : Fin 1 → ℝ) :
    (Matrix.orthogonalGroup.stabilize d A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *ᵥ
        Fin.append v w = Fin.append ((A : Matrix (Fin d) (Fin d) ℝ) *ᵥ v) w :=
  Matrix.stabilize_mulVec_append 1 (A : Matrix (Fin d) (Fin d) ℝ) v w

/-- The inclusion `O(1) → O(2)` sends `(a)`, with `a = ±1`, to `diag(a, 1)`: a reflection of the
line goes to the reflection of the plane in the new axis, of determinant `-1`. -/
theorem stabilize_one_eq (A : Matrix.orthogonalGroup (Fin 1) ℝ) :
    (Matrix.orthogonalGroup.stabilize 1 A : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(A : Matrix (Fin 1) (Fin 1) ℝ) 0 0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Non-example: the reflection `diag(1, -1)` of the plane, which fixes the old axis and
reverses the new one, is not in the image of `O(1) → O(2)`: the new coordinate is fixed. -/
theorem stabilize_one_ne (A : Matrix.orthogonalGroup (Fin 1) ℝ) :
    (Matrix.orthogonalGroup.stabilize 1 A : Matrix (Fin 2) (Fin 2) ℝ) ≠ !![1, 0; 0, -1] := by
  rw [stabilize_one_eq]
  intro h
  have h2 := congrFun (congrFun h 1) 1
  norm_num at h2

end orthogonalGroup

end Matrix

namespace MonoidHom

section NatLERec

variable {G : ℕ → Type} [∀ n, Monoid (G n)] (φ : ∀ n, G n →* G (n + 1))

/-- The composite of no maps is the identity. -/
theorem natLERec_self (n : ℕ) : natLERec φ n n le_rfl = MonoidHom.id (G n) := by
  ext x
  rw [natLERec_apply, Nat.leRecOn_self, MonoidHom.id_apply]

/-- One step of the composite is the given map `φ n : G n → G (n + 1)`. -/
theorem natLERec_succ_self (n : ℕ) : natLERec φ n (n + 1) (Nat.le_succ n) = φ n := by
  ext x
  rw [natLERec_apply, Nat.leRecOn_succ le_rfl, Nat.leRecOn_self]

/-- The composites compose: going from `G m` to `G n` and on to `G k` is going from `G m` to
`G k`. -/
theorem natLERec_comp_natLERec (m n k : ℕ) (hmn : m ≤ n) (hnk : n ≤ k) :
    (natLERec φ n k hnk).comp (natLERec φ m n hmn) = natLERec φ m k (hmn.trans hnk) := by
  ext x
  simp only [MonoidHom.comp_apply, natLERec_apply, Nat.leRecOn_trans hmn hnk]

/-- Example: for the squaring maps of the multiplicative monoid `ℕ`, the composite of the first
`n` maps is `x ↦ x ^ 2 ^ n`: every one of the `n` maps is applied, once. -/
theorem natLERec_powMonoidHom (n x : ℕ) :
    natLERec (G := fun _ => ℕ) (fun _ => powMonoidHom 2) 0 n (Nat.zero_le n) x = x ^ 2 ^ n := by
  induction n with
  | zero => rw [natLERec_apply, Nat.leRecOn_self, pow_zero, pow_one]
  | succ n ih =>
    rw [natLERec_apply, Nat.leRecOn_succ (Nat.zero_le n), ← natLERec_apply, ih,
      powMonoidHom_apply, ← pow_mul, pow_succ]

/-- The composite of two structure maps of the orthogonal groups: `O(d) → O(d + 2)` sends `A` to
`diag(A, 1, 1)`. -/
theorem natLERec_orthogonalGroup_stabilize (d : ℕ) (A : Matrix.orthogonalGroup (Fin d) ℝ) :
    (natLERec (G := fun d => Matrix.orthogonalGroup (Fin d) ℝ) Matrix.orthogonalGroup.stabilize
        d (d + 2) (Nat.le_add_right d 2) A : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) =
      Matrix.stabilize 1 (Matrix.stabilize 1 (A : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [natLERec_apply, Nat.leRecOn_succ (Nat.le_succ d), Nat.leRecOn_succ le_rfl,
    Nat.leRecOn_self]
  rfl

end NatLERec

end MonoidHom

namespace MonoidHom

section NatLERecColimit

variable {G : ℕ → Type} [∀ n, Monoid (G n)] (φ : ∀ n, G n →* G (n + 1))

/-- A composite of injective maps is injective. -/
theorem natLERec_injective (hφ : ∀ n, Function.Injective (φ n)) (m n : ℕ) (h : m ≤ n) :
    Function.Injective (natLERec φ m n h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero =>
    intro x y hxy
    simpa only [natLERec_apply, Nat.add_zero, Nat.leRecOn_self] using hxy
  | succ k ih =>
    intro x y hxy
    rw [natLERec_apply, natLERec_apply, Nat.leRecOn_succ le_self_add,
      Nat.leRecOn_succ le_self_add, ← natLERec_apply, ← natLERec_apply] at hxy
    exact ih le_self_add (hφ _ hxy)

/-- A family of maps out of the `G n` that is compatible with the single steps `φ n` is
compatible with their composites. -/
theorem comp_natLERec {H : Type} [Monoid H] (g : ∀ n, G n →* H)
    (hg : ∀ n x, g (n + 1) (φ n x) = g n x) (m n : ℕ) (h : m ≤ n) (x : G m) :
    g n (natLERec φ m n h x) = g m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp only [natLERec_apply, Nat.add_zero, Nat.leRecOn_self]
  | succ k ih =>
    rw [natLERec_apply, Nat.leRecOn_succ le_self_add, ← natLERec_apply]
    exact (hg _ _).trans (ih le_self_add)

end NatLERecColimit

end MonoidHom

namespace StableOrthogonalGroup

/-- **The stable orthogonal group as a set**: it is the union of the groups `O(d)` in which a
matrix of `O(d)` and a matrix of `O(e)` are the same element exactly when they become equal in
some `O(k)` after the inclusions `A ↦ diag(A, 1)`. -/
theorem exists_surjective_sigma :
    ∃ f : (Σ d : ℕ, Matrix.orthogonalGroup (Fin d) ℝ) → StableOrthogonalGroup,
      Function.Surjective f ∧ ∀ x y, f x = f y ↔ ∃ (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k),
        MonoidHom.natLERec Matrix.orthogonalGroup.stabilize x.1 k hx x.2 =
          MonoidHom.natLERec Matrix.orthogonalGroup.stabilize y.1 k hy y.2 :=
  ⟨fun x => ⟦x⟧, Quotient.mk_surjective, fun _ _ => Quotient.eq⟩

/-- The canonical homomorphism `O(d) → O`: a matrix goes to its class in the colimit. -/
noncomputable def of (d : ℕ) : Matrix.orthogonalGroup (Fin d) ℝ →* StableOrthogonalGroup where
  toFun A := ⟦⟨d, A⟩⟧
  map_one' :=
    (DirectLimit.one_def (f := MonoidHom.natLERec Matrix.orthogonalGroup.stabilize) d).symm
  map_mul' A B :=
    (DirectLimit.mul_def (f := MonoidHom.natLERec Matrix.orthogonalGroup.stabilize) d A B).symm

/-- A matrix and its stabilisation `diag(A, 1)` are the same element of the stable group. -/
theorem of_stabilize (d : ℕ) (A : Matrix.orthogonalGroup (Fin d) ℝ) :
    of (d + 1) (Matrix.orthogonalGroup.stabilize d A) = of d A := by
  have h := DirectLimit.eq_of_le
    (f := fun i j h => MonoidHom.natLERec Matrix.orthogonalGroup.stabilize i j h)
    ⟨d, A⟩ (d + 1) (Nat.le_succ d)
  rw [MonoidHom.natLERec_succ_self] at h
  exact h.symm

/-- Every element of the stable group comes from some `O(d)`. -/
theorem exists_of_eq (x : StableOrthogonalGroup) :
    ∃ (d : ℕ) (A : Matrix.orthogonalGroup (Fin d) ℝ), of d A = x := by
  obtain ⟨d, A, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨d, A, rfl⟩

/-- The inclusion `O(d) → O(d + 1)` is injective. -/
theorem stabilize_injective (d : ℕ) :
    Function.Injective (Matrix.orthogonalGroup.stabilize d) := fun _ _ h =>
  Subtype.ext (Matrix.stabilize_injective 1 (congrArg Subtype.val h))

/-- **Every `O(d)` is a subgroup of the stable group**: no two matrices of `O(d)` are identified
in the colimit. -/
theorem of_injective (d : ℕ) : Function.Injective (of d) :=
  DirectLimit.mk_injective (MonoidHom.natLERec Matrix.orthogonalGroup.stabilize)
    (fun i j hij => MonoidHom.natLERec_injective _ stabilize_injective i j hij) d

/-- **Identification across levels.**  A matrix `(a)` of `O(1)` and a matrix `B` of `O(2)` are
the same element of the stable group exactly when `B = diag(a, 1)`: the new coordinate is the
last one, and it is fixed. -/
theorem of_one_eq_of_two_iff (A : Matrix.orthogonalGroup (Fin 1) ℝ)
    (B : Matrix.orthogonalGroup (Fin 2) ℝ) :
    of 1 A = of 2 B ↔
      (B : Matrix (Fin 2) (Fin 2) ℝ) = !![(A : Matrix (Fin 1) (Fin 1) ℝ) 0 0, 0; 0, 1] := by
  rw [← of_stabilize 1 A, (of_injective 2).eq_iff, ← Matrix.orthogonalGroup.stabilize_one_eq]
  exact ⟨fun h => h ▸ rfl, fun h => Subtype.ext h.symm⟩

/-- The reflection `diag(1, -1)` of the plane, which reverses the new coordinate. -/
noncomputable def reflectionLast : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Non-example: the reflection `diag(1, -1)` of the plane is not the class of any matrix of
`O(1)`. -/
theorem of_two_reflectionLast_notMem_range :
    of 2 reflectionLast ∉ Set.range (of 1) := by
  rintro ⟨A, hA⟩
  have h := (of_one_eq_of_two_iff A reflectionLast).1 hA
  have h2 := congrFun (congrFun h 1) 1
  norm_num [reflectionLast] at h2

/-- **The stable group is not trivial**: the reflection `-1` of the line is not the unit. -/
theorem of_neg_one_ne_one : of 1 (-1) ≠ 1 := by
  intro h
  have h1 := congrArg (fun A : Matrix.orthogonalGroup (Fin 1) ℝ =>
    (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0) (of_injective 1 (h.trans (map_one (of 1)).symm))
  rw [Unitary.coe_neg] at h1
  norm_num at h1

/-- **The stable orthogonal group is the increasing union of the groups `O(d)`**: there are
injective maps of the `O(d)` into it that agree along the inclusions `A ↦ diag(A, 1)` and
together cover it. -/
theorem exists_injective_exhaustion :
    ∃ ι : ∀ d : ℕ, Matrix.orthogonalGroup (Fin d) ℝ → StableOrthogonalGroup,
      (∀ d A, ι (d + 1) (Matrix.orthogonalGroup.stabilize d A) = ι d A) ∧
        (∀ d, Function.Injective (ι d)) ∧ ∀ x, ∃ d A, ι d A = x :=
  ⟨fun d => of d, of_stabilize, of_injective, exists_of_eq⟩

/-- **The stable group is the colimit of the groups `O(d)`.**  A family of homomorphisms out of
the groups `O(d)` that is compatible with the inclusions `A ↦ diag(A, 1)` comes from exactly one
homomorphism out of the stable group. -/
theorem existsUnique_monoidHom {H : Type} [Group H]
    (g : ∀ d, Matrix.orthogonalGroup (Fin d) ℝ →* H)
    (hg : ∀ d A, g (d + 1) (Matrix.orthogonalGroup.stabilize d A) = g d A) :
    ∃! F : StableOrthogonalGroup →* H, ∀ d, F.comp (of d) = g d := by
  have compat : ∀ (i j : ℕ) (h : i ≤ j) (x : Matrix.orthogonalGroup (Fin i) ℝ),
      g i x = g j (MonoidHom.natLERec Matrix.orthogonalGroup.stabilize i j h x) :=
    fun i j h x => (MonoidHom.comp_natLERec _ g hg i j h x).symm
  refine ⟨
    { toFun := DirectLimit.lift (MonoidHom.natLERec Matrix.orthogonalGroup.stabilize)
        (fun i x => g i x) compat
      map_one' := DirectLimit.lift_one _ _
      map_mul' := DirectLimit.lift_mul _ _ }, fun d => rfl, fun F hF => ?_⟩
  ext x
  obtain ⟨d, A, rfl⟩ := exists_of_eq x
  exact DFunLike.congr_fun (hF d) A

/-- **The determinant passes to the stable group**: exactly one homomorphism from the stable
group to the units of `ℝ` restricts to the determinant on every `O(d)`. -/
theorem existsUnique_det :
    ∃! δ : StableOrthogonalGroup →* ℝˣ,
      ∀ (d : ℕ) (A : Matrix.orthogonalGroup (Fin d) ℝ),
        (δ (of d A) : ℝ) = (A : Matrix (Fin d) (Fin d) ℝ).det := by
  obtain ⟨δ, hδ, huniq⟩ := existsUnique_monoidHom
    (fun d => (Units.map (Matrix.detMonoidHom (n := Fin d) (R := ℝ))).comp
      (Matrix.orthogonalGroup (Fin d) ℝ).subtype.toHomUnits) fun d A => by
    refine Units.ext ?_
    show (Matrix.orthogonalGroup.stabilize d A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).det =
      (A : Matrix (Fin d) (Fin d) ℝ).det
    rw [Matrix.orthogonalGroup.coe_stabilize]
    exact Bundle.GCocycle.det_stabilize 1 _
  refine ⟨δ, fun d A => congrArg Units.val (DFunLike.congr_fun (hδ d) A), fun δ' hδ' =>
    huniq δ' fun d => ?_⟩
  ext A
  exact hδ' d A

/-- The maps of the groups `O(d)` to the stable group are continuous. -/
theorem continuous_of (d : ℕ) : Continuous (of d) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

/-- **The topology of the stable group is the colimit topology**: a map out of the stable group
is continuous exactly when it is continuous on every `O(d)`. -/
theorem continuous_iff {X : Type} [TopologicalSpace X] (g : StableOrthogonalGroup → X) :
    Continuous g ↔ ∀ d, Continuous fun A : Matrix.orthogonalGroup (Fin d) ℝ => g (of d A) := by
  refine ⟨fun h d => h.comp (continuous_of d), fun h => ?_⟩
  refine isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_sigma fun d => ?_)
  exact h d

/-- The rotation of the plane by the angle `θ`, an orthogonal matrix. -/
noncomputable def rotation (θ : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]⟩

/-- The rotations of the plane depend continuously on the angle. -/
theorem continuous_rotation : Continuous rotation := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- **The topology is not discrete.**  Every rotation of the plane is joined to the unit by a
path in the stable group: the path of the rotations by the smaller angles. -/
theorem joined_one_of_rotation (θ : ℝ) :
    Joined (1 : StableOrthogonalGroup) (of 2 (rotation θ)) := by
  refine ⟨
    { toFun := fun t => of 2 (rotation (t * θ))
      continuous_toFun := (continuous_of 2).comp (continuous_rotation.comp (by fun_prop))
      source' := ?_
      target' := ?_ }⟩
  · rw [← map_one (of 2)]
    refine congrArg (of 2) (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation]
  · simp

/-- **The stable group is not connected.**  No path joins the unit to the reflection of the
line: the determinant is continuous on the stable group and has no zero. -/
theorem not_joined_one_of_neg_one :
    ¬ Joined (1 : StableOrthogonalGroup) (of 1 (-1)) := by
  obtain ⟨δ, hδ, -⟩ := existsUnique_det
  have hc : Continuous fun x : StableOrthogonalGroup => (δ x : ℝ) :=
    (continuous_iff _).2 fun d => by
      simp_rw [hδ]
      exact Continuous.matrix_det continuous_subtype_val
  rintro ⟨γ⟩
  have h0 : (δ (γ 0) : ℝ) = 1 := by rw [γ.source, map_one, Units.val_one]
  have h1 : (δ (γ 1) : ℝ) = -1 := by
    rw [γ.target, hδ, Unitary.coe_neg]
    simp
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 (hc.comp γ.continuous)
    (show (0 : ℝ) ∈ Set.Icc (δ (γ 1) : ℝ) (δ (γ 0) : ℝ) by rw [h0, h1]; norm_num)
  exact (δ (γ t)).ne_zero ht

end StableOrthogonalGroup

namespace Matrix.specialOrthogonalGroup

/-- The inclusion `SO(d) → SO(d + 1)` is the block stabilisation `A ↦ diag(A, 1)` of the
underlying matrix. -/
theorem coe_stabilize (d : ℕ) (A : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (Matrix.specialOrthogonalGroup.stabilize d A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      Matrix.stabilize 1 (A : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

/-- The image of `A` under `SO(d) → SO(d + 1)` acts by `A` on `ℝᵈ`, the first `d` coordinates
of `ℝᵈ⁺¹`, and fixes the new last coordinate. -/
theorem stabilize_mulVec_append (d : ℕ) (A : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (v : Fin d → ℝ) (w : Fin 1 → ℝ) :
    (Matrix.specialOrthogonalGroup.stabilize d A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *ᵥ
        Fin.append v w = Fin.append ((A : Matrix (Fin d) (Fin d) ℝ) *ᵥ v) w :=
  Matrix.stabilize_mulVec_append 1 (A : Matrix (Fin d) (Fin d) ℝ) v w

/-- The inclusion `SO(d) → SO(d + 1)` is injective. -/
theorem stabilize_injective (d : ℕ) :
    Function.Injective (Matrix.specialOrthogonalGroup.stabilize d) := fun _ _ h =>
  Subtype.ext (Matrix.stabilize_injective 1 (congrArg Subtype.val h))

/-- The inclusions `SO(d) → SO(d + 1)` and `O(d) → O(d + 1)` agree on `SO(d)`. -/
theorem inclusion_stabilize (d : ℕ) (A : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup
        (Matrix.specialOrthogonalGroup.stabilize d A) =
      Matrix.orthogonalGroup.stabilize d
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup A) :=
  rfl

/-- The rotation by a half turn, `-1`, is a matrix of `SO(2)`. -/
theorem neg_one_mem_two :
    (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    simp
  · simp [Matrix.det_fin_two]

end Matrix.specialOrthogonalGroup

namespace StableSpecialOrthogonalGroup

/-- **The stable special orthogonal group as a set**: it is the union of the groups `SO(d)` in
which a matrix of `SO(d)` and a matrix of `SO(e)` are the same element exactly when they become
equal in some `SO(k)` after the inclusions `A ↦ diag(A, 1)`. -/
theorem exists_surjective_sigma :
    ∃ f : (Σ d : ℕ, Matrix.specialOrthogonalGroup (Fin d) ℝ) → StableSpecialOrthogonalGroup,
      Function.Surjective f ∧ ∀ x y, f x = f y ↔ ∃ (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k),
        MonoidHom.natLERec Matrix.specialOrthogonalGroup.stabilize x.1 k hx x.2 =
          MonoidHom.natLERec Matrix.specialOrthogonalGroup.stabilize y.1 k hy y.2 :=
  ⟨fun x => ⟦x⟧, Quotient.mk_surjective, fun _ _ => Quotient.eq⟩

/-- The canonical homomorphism `SO(d) → SO`: a matrix goes to its class in the colimit. -/
noncomputable def of (d : ℕ) :
    Matrix.specialOrthogonalGroup (Fin d) ℝ →* StableSpecialOrthogonalGroup where
  toFun A := ⟦⟨d, A⟩⟧
  map_one' :=
    (DirectLimit.one_def (f := MonoidHom.natLERec Matrix.specialOrthogonalGroup.stabilize) d).symm
  map_mul' A B :=
    (DirectLimit.mul_def (f := MonoidHom.natLERec Matrix.specialOrthogonalGroup.stabilize)
      d A B).symm

/-- A matrix and its stabilisation `diag(A, 1)` are the same element of the stable group. -/
theorem of_stabilize (d : ℕ) (A : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    of (d + 1) (Matrix.specialOrthogonalGroup.stabilize d A) = of d A := by
  have h := DirectLimit.eq_of_le
    (f := fun i j h => MonoidHom.natLERec Matrix.specialOrthogonalGroup.stabilize i j h)
    ⟨d, A⟩ (d + 1) (Nat.le_succ d)
  rw [MonoidHom.natLERec_succ_self] at h
  exact h.symm

/-- Every element of the stable group comes from some `SO(d)`. -/
theorem exists_of_eq (x : StableSpecialOrthogonalGroup) :
    ∃ (d : ℕ) (A : Matrix.specialOrthogonalGroup (Fin d) ℝ), of d A = x := by
  obtain ⟨d, A, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨d, A, rfl⟩

/-- Any two elements of the stable group come from one `SO(k)`. -/
theorem exists_of_eq_of_eq (x y : StableSpecialOrthogonalGroup) :
    ∃ (k : ℕ) (A B : Matrix.specialOrthogonalGroup (Fin k) ℝ), of k A = x ∧ of k B = y := by
  obtain ⟨d, A, rfl⟩ := exists_of_eq x
  obtain ⟨e, B, rfl⟩ := exists_of_eq y
  exact ⟨max d e, _, _,
    (DirectLimit.eq_of_le
      (f := fun i j h => MonoidHom.natLERec Matrix.specialOrthogonalGroup.stabilize i j h)
      ⟨d, A⟩ (max d e) (le_max_left d e)).symm,
    (DirectLimit.eq_of_le
      (f := fun i j h => MonoidHom.natLERec Matrix.specialOrthogonalGroup.stabilize i j h)
      ⟨e, B⟩ (max d e) (le_max_right d e)).symm⟩

/-- **Every `SO(d)` is a subgroup of the stable group**: no two matrices of `SO(d)` are
identified in the colimit. -/
theorem of_injective (d : ℕ) : Function.Injective (of d) :=
  DirectLimit.mk_injective (MonoidHom.natLERec Matrix.specialOrthogonalGroup.stabilize)
    (fun i j hij => MonoidHom.natLERec_injective _
      Matrix.specialOrthogonalGroup.stabilize_injective i j hij) d

/-- **The stable special orthogonal group is the increasing union of the groups `SO(d)`**: there
are injective maps of the `SO(d)` into it that agree along the inclusions `A ↦ diag(A, 1)` and
together cover it. -/
theorem exists_injective_exhaustion :
    ∃ ι : ∀ d : ℕ, Matrix.specialOrthogonalGroup (Fin d) ℝ → StableSpecialOrthogonalGroup,
      (∀ d A, ι (d + 1) (Matrix.specialOrthogonalGroup.stabilize d A) = ι d A) ∧
        (∀ d, Function.Injective (ι d)) ∧ ∀ x, ∃ d A, ι d A = x :=
  ⟨fun d => of d, of_stabilize, of_injective, exists_of_eq⟩

/-- **The stable group is not trivial**: the half turn `-1` of the plane is not the unit. -/
theorem of_neg_one_ne_one :
    of 2 ⟨-1, Matrix.specialOrthogonalGroup.neg_one_mem_two⟩ ≠ 1 := by
  intro h
  have h1 := congrArg (fun A : Matrix.specialOrthogonalGroup (Fin 2) ℝ =>
    (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0) (of_injective 2 (h.trans (map_one (of 2)).symm))
  norm_num at h1

/-- **The stable group is the colimit of the groups `SO(d)`.**  A family of homomorphisms out of
the groups `SO(d)` that is compatible with the inclusions `A ↦ diag(A, 1)` comes from exactly
one homomorphism out of the stable group. -/
theorem existsUnique_monoidHom {H : Type} [Monoid H]
    (g : ∀ d, Matrix.specialOrthogonalGroup (Fin d) ℝ →* H)
    (hg : ∀ d A, g (d + 1) (Matrix.specialOrthogonalGroup.stabilize d A) = g d A) :
    ∃! F : StableSpecialOrthogonalGroup →* H, ∀ d, F.comp (of d) = g d := by
  have compat : ∀ (i j : ℕ) (h : i ≤ j) (x : Matrix.specialOrthogonalGroup (Fin i) ℝ),
      g i x = g j (MonoidHom.natLERec Matrix.specialOrthogonalGroup.stabilize i j h x) :=
    fun i j h x => (MonoidHom.comp_natLERec _ g hg i j h x).symm
  refine ⟨
    { toFun := DirectLimit.lift (MonoidHom.natLERec Matrix.specialOrthogonalGroup.stabilize)
        (fun i x => g i x) compat
      map_one' := DirectLimit.lift_one _ _
      map_mul' := DirectLimit.lift_mul _ _ }, fun d => rfl, fun F hF => ?_⟩
  ext x
  obtain ⟨d, A, rfl⟩ := exists_of_eq x
  exact DFunLike.congr_fun (hF d) A

/-- The maps of the groups `SO(d)` to the stable group are continuous. -/
theorem continuous_of (d : ℕ) : Continuous (of d) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

/-- **The topology of the stable group is the colimit topology**: a map out of the stable group
is continuous exactly when it is continuous on every `SO(d)`. -/
theorem continuous_iff {X : Type} [TopologicalSpace X] (g : StableSpecialOrthogonalGroup → X) :
    Continuous g ↔
      ∀ d, Continuous fun A : Matrix.specialOrthogonalGroup (Fin d) ℝ => g (of d A) := by
  refine ⟨fun h d => h.comp (continuous_of d), fun h => ?_⟩
  refine isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_sigma fun d => ?_)
  exact h d

/-- Exactly one homomorphism `SO → O` takes the class of a matrix of `SO(d)` to the class of
the same matrix in `O(d)`. -/
theorem existsUnique_toStableOrthogonalGroup :
    ∃! ι : StableSpecialOrthogonalGroup →* StableOrthogonalGroup,
      ∀ d, ι.comp (of d) = (StableOrthogonalGroup.of d).comp
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup) :=
  existsUnique_monoidHom _ fun d A => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
      Matrix.specialOrthogonalGroup.inclusion_stabilize]
    exact StableOrthogonalGroup.of_stabilize d _

/-- **The stable special orthogonal group is the subgroup of determinant `1` of the stable
orthogonal group.**  The homomorphism `SO → O` is injective and continuous, and the class of a
matrix `A` of `O(d)` lies in its image exactly when `det A = 1`. -/
theorem toStableOrthogonalGroup_injective_continuous_range
    (ι : StableSpecialOrthogonalGroup →* StableOrthogonalGroup)
    (hι : ∀ d, ι.comp (of d) = (StableOrthogonalGroup.of d).comp
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)) :
    Function.Injective ι ∧ Continuous ι ∧
      ∀ (d : ℕ) (A : Matrix.orthogonalGroup (Fin d) ℝ),
        StableOrthogonalGroup.of d A ∈ Set.range ι ↔
          (A : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
  have hι' : ∀ (d : ℕ) (A : Matrix.specialOrthogonalGroup (Fin d) ℝ), ι (of d A) =
      StableOrthogonalGroup.of d
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup A) :=
    fun d A => DFunLike.congr_fun (hι d) A
  refine ⟨?_, ?_, fun d A => ⟨?_, fun h => ?_⟩⟩
  · intro x y hxy
    obtain ⟨k, A, B, rfl, rfl⟩ := exists_of_eq_of_eq x y
    rw [hι', hι'] at hxy
    exact congrArg (of k) (Subtype.ext (congrArg
      (fun C : Matrix.orthogonalGroup (Fin k) ℝ => (C : Matrix (Fin k) (Fin k) ℝ))
      (StableOrthogonalGroup.of_injective k hxy)))
  · refine (continuous_iff _).2 fun d => ?_
    simp_rw [hι']
    exact (StableOrthogonalGroup.continuous_of d).comp
      (continuous_inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)
  · rintro ⟨x, hx⟩
    obtain ⟨e, B, rfl⟩ := exists_of_eq x
    obtain ⟨δ, hδ, -⟩ := StableOrthogonalGroup.existsUnique_det
    rw [hι'] at hx
    have h := congrArg (fun y => (δ y : ℝ)) hx
    simp only [hδ] at h
    rw [← h]
    exact (Matrix.mem_specialUnitaryGroup_iff.mp B.2).2
  · exact ⟨of d ⟨A, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨A.2, h⟩⟩, hι' d _⟩

/-- The rotation of the plane by the angle `θ`, a matrix of `SO(2)`. -/
noncomputable def rotation (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨(StableOrthogonalGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ),
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨(StableOrthogonalGroup.rotation θ).2, by
      simp only [StableOrthogonalGroup.rotation, Matrix.det_fin_two_of]
      nlinarith [Real.sin_sq_add_cos_sq θ]⟩⟩

/-- **The topology is not discrete, and the half turn is joined to the unit**: the path of the
rotations by the angles `tπ` runs in the stable group from `1` to the class of `-1` of `SO(2)`.
In the stable orthogonal group the reflection `-1` of the line is not joined to `1`. -/
theorem joined_one_of_neg_one :
    Joined (1 : StableSpecialOrthogonalGroup)
      (of 2 ⟨-1, Matrix.specialOrthogonalGroup.neg_one_mem_two⟩) := by
  refine ⟨
    { toFun := fun t => of 2 (rotation (t * Real.pi))
      continuous_toFun := (continuous_of 2).comp
        ((Continuous.subtype_mk (continuous_subtype_val.comp
          StableOrthogonalGroup.continuous_rotation) _).comp (by fun_prop))
      source' := ?_
      target' := ?_ }⟩
  · rw [← map_one (of 2)]
    refine congrArg (of 2) (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation, StableOrthogonalGroup.rotation]
  · refine congrArg (of 2) (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation, StableOrthogonalGroup.rotation]

end StableSpecialOrthogonalGroup

namespace EuclideanSpace

/-- The inclusion `ℝᵈ → ℝᵈ⁺¹` sends the `i`-th basis vector to the `i`-th basis vector. -/
theorem inclusionSucc_single (d : ℕ) (i : Fin d) :
    inclusionSucc d (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single i.castSucc (1 : ℝ) := by
  have h : (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i = EuclideanSpace.single i (1 : ℝ) := by
    simp
  rw [← h]
  simp only [inclusionSucc, LinearMap.coe_isometryOfOrthonormal, Module.Basis.constr_basis]

/-- A vector of `ℝᵈ` is the combination of the basis vectors with its coordinates. -/
theorem eq_sum_smul_single (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [Pi.single_apply]

/-- **The inclusion `ℝᵈ → ℝᵈ⁺¹` is the inclusion onto the first `d` coordinates**: it keeps the
coordinates of a vector, and the new last coordinate is `0`. -/
theorem inclusionSucc_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (∀ i : Fin d, inclusionSucc d v i.castSucc = v i) ∧ inclusionSucc d v (Fin.last d) = 0 := by
  constructor
  · intro i
    conv_lhs => rw [eq_sum_smul_single d v, map_sum]
    simp only [map_smul, inclusionSucc_single]
    simp [Pi.single_apply, Fin.castSucc_inj]
  · conv_lhs => rw [eq_sum_smul_single d v, map_sum]
    simp only [map_smul, inclusionSucc_single]
    simp [(Fin.castSucc_lt_last _).ne']

/-- The image of a vector under the inclusion `ℝᵈ → ℝᵈ⁺¹` is the vector followed by `0`. -/
theorem inclusionSucc_eq_append (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (inclusionSucc d v).ofLp = Fin.append v.ofLp ![0] := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [(inclusionSucc_apply d v).2]
    exact (Fin.append_right v.ofLp ![0] 0).symm
  · rw [(inclusionSucc_apply d v).1 i]
    exact (Fin.append_left v.ofLp ![0] i).symm

/-- **The inclusion `ℝᵈ → ℝᵈ⁺¹` is compatible with the stabilisation of matrices**: the matrix
`diag(A, 1)` acts on the image of `ℝᵈ` by `A`.  So the maps `Spin(ℝᵈ) → Spin(ℝᵈ⁺¹)` of the
stable spin group are induced by the inclusion under the maps `A ↦ diag(A, 1)` of the stable
orthogonal group. -/
theorem stabilize_mulVec_inclusionSucc (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.stabilize 1 A).mulVec (inclusionSucc d v).ofLp =
      (inclusionSucc d (WithLp.toLp 2 (A.mulVec v.ofLp))).ofLp := by
  rw [inclusionSucc_eq_append, inclusionSucc_eq_append, Matrix.stabilize_mulVec_append]

end EuclideanSpace

namespace InnerProductSpace

open CliffordAlgebra

section SpinPath

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The square of a unit vector is `-1` in the Clifford algebra. -/
theorem ι_mul_ι_self_of_norm_eq_one (u : V) (hu : ‖u‖ = 1) :
    ι (negNormSq V) u * ι (negNormSq V) u = -1 := by
  rw [ι_negNormSq_mul_self, hu]
  simp

/-- A combination `-cos θ · u + sin θ · w` of orthonormal vectors is a unit vector. -/
theorem norm_neg_cos_smul_add_sin_smul (u w : V) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : inner ℝ u w = 0) (θ : ℝ) : ‖(-Real.cos θ) • u + Real.sin θ • w‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, huw,
    real_inner_comm u w, real_inner_self_eq_norm_sq, hu, hw]
  simp only [RCLike.conj_to_real]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The element `cos θ + sin θ · u w` of `Spin(V)`, for orthonormal vectors `u` and `w`: it is
the product of the unit vectors `u` and `-cos θ · u + sin θ · w`. -/
noncomputable def rotor (u w : V) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0)
    (θ : ℝ) : spin V :=
  have hv := norm_neg_cos_smul_add_sin_smul u w hu hw huw θ
  have key : ∀ a b : CliffordAlgebra (negNormSq V), a * a = -1 → b * b = -1 →
      a * b * (b * a) = 1 := fun a b ha hb => by
    rw [mul_assoc, ← mul_assoc b b a, hb, neg_one_mul, mul_neg, ha, neg_neg]
  ⟨⟨ι (negNormSq V) u * ι (negNormSq V) ((-Real.cos θ) • u + Real.sin θ • w),
      ι (negNormSq V) ((-Real.cos θ) • u + Real.sin θ • w) * ι (negNormSq V) u,
      key _ _ (ι_mul_ι_self_of_norm_eq_one u hu) (ι_mul_ι_self_of_norm_eq_one _ hv),
      key _ _ (ι_mul_ι_self_of_norm_eq_one _ hv) (ι_mul_ι_self_of_norm_eq_one u hu)⟩,
    ι_mul_ι_mem_spin u _ hu hv _ rfl⟩

variable (u w : V) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0)

/-- The rotor of angle `0` is the unit. -/
theorem rotor_zero : rotor u w hu hw huw 0 = 1 := by
  refine Subtype.ext (Units.ext ?_)
  show ι (negNormSq V) u * ι (negNormSq V) ((-Real.cos 0) • u + Real.sin 0 • w) = 1
  rw [Real.cos_zero, Real.sin_zero, zero_smul, add_zero, neg_smul, one_smul, map_neg, mul_neg,
    ι_mul_ι_self_of_norm_eq_one u hu, neg_neg]

/-- The rotor of angle `π` is `-1`. -/
theorem rotor_pi : rotor u w hu hw huw Real.pi = ⟨-1, neg_one_mem_spin⟩ := by
  refine Subtype.ext (Units.ext ?_)
  show ι (negNormSq V) u * ι (negNormSq V) ((-Real.cos Real.pi) • u + Real.sin Real.pi • w) = -1
  rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_neg, one_smul,
    ι_mul_ι_self_of_norm_eq_one u hu]

/-- The rotors depend continuously on the angle, for the topology of `Spin(V)` as a group of
units of the Clifford algebra. -/
theorem continuous_rotor [FiniteDimensional ℝ V] : Continuous (rotor u w hu hw huw) := by
  have hV : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
  have hC : IsModuleTopology ℝ (CliffordAlgebra (negNormSq V)) := ⟨rfl⟩
  have hι : Continuous fun θ : ℝ =>
      ι (negNormSq V) ((-Real.cos θ) • u + Real.sin θ • w) :=
    (IsModuleTopology.continuous_of_linearMap (ι (negNormSq V))).comp (by fun_prop)
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact (IsModuleTopology.continuous_of_linearMap
      (LinearMap.mulLeft ℝ (ι (negNormSq V) u))).comp hι
  · show Continuous fun θ : ℝ =>
      ι (negNormSq V) ((-Real.cos θ) • u + Real.sin θ • w) * ι (negNormSq V) u
    exact (IsModuleTopology.continuous_of_linearMap
      (LinearMap.mulRight ℝ (ι (negNormSq V) u))).comp hι

/-- **In `Spin(V)` the element `-1` is joined to `1` as soon as `V` has two orthonormal
vectors**: the path is `t ↦ cos πt + sin πt · u w`. -/
theorem joined_one_neg_one_spin [FiniteDimensional ℝ V] (u w : V) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : inner ℝ u w = 0) : Joined (1 : spin V) ⟨-1, neg_one_mem_spin⟩ :=
  ⟨{ toFun := fun t => rotor u w hu hw huw (t * Real.pi)
     continuous_toFun := (continuous_rotor u w hu hw huw).comp (by fun_prop)
     source' := by simp [rotor_zero]
     target' := by simp [rotor_pi] }⟩

end SpinPath

end InnerProductSpace

namespace StableSpinGroup

open InnerProductSpace CliffordAlgebra

/-- **The stable spin group as a set**: it is the union of the groups `Spin(ℝᵈ)` in which an
element of `Spin(ℝᵈ)` and an element of `Spin(ℝᵉ)` are the same exactly when they become equal
in some `Spin(ℝᵏ)` under the maps induced by the inclusions onto the first coordinates. -/
theorem exists_surjective_sigma :
    ∃ f : (Σ d : ℕ, spin (EuclideanSpace ℝ (Fin d))) → StableSpinGroup,
      Function.Surjective f ∧ ∀ x y, f x = f y ↔ ∃ (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k),
        MonoidHom.natLERec (fun d => spinMap (EuclideanSpace.inclusionSucc d)) x.1 k hx x.2 =
          MonoidHom.natLERec (fun d => spinMap (EuclideanSpace.inclusionSucc d)) y.1 k hy y.2 :=
  ⟨fun x => ⟦x⟧, Quotient.mk_surjective, fun _ _ => Quotient.eq⟩

/-- The canonical homomorphism `Spin(ℝᵈ) → Spin`: an element goes to its class in the
colimit. -/
noncomputable def of (d : ℕ) : spin (EuclideanSpace ℝ (Fin d)) →* StableSpinGroup where
  toFun x := ⟦⟨d, x⟩⟧
  map_one' := (DirectLimit.one_def
    (f := MonoidHom.natLERec fun d => spinMap (EuclideanSpace.inclusionSucc d)) d).symm
  map_mul' x y := (DirectLimit.mul_def
    (f := MonoidHom.natLERec fun d => spinMap (EuclideanSpace.inclusionSucc d)) d x y).symm

/-- An element of `Spin(ℝᵈ)` and its image in `Spin(ℝᵈ⁺¹)` are the same element of the stable
group. -/
theorem of_spinMap (d : ℕ) (x : spin (EuclideanSpace ℝ (Fin d))) :
    of (d + 1) (spinMap (EuclideanSpace.inclusionSucc d) x) = of d x := by
  have h := DirectLimit.eq_of_le
    (f := fun i j h => MonoidHom.natLERec
      (fun d => spinMap (EuclideanSpace.inclusionSucc d)) i j h)
    ⟨d, x⟩ (d + 1) (Nat.le_succ d)
  have e : MonoidHom.natLERec (fun d => spinMap (EuclideanSpace.inclusionSucc d)) d (d + 1)
      (Nat.le_succ d) x = spinMap (EuclideanSpace.inclusionSucc d) x :=
    DFunLike.congr_fun (MonoidHom.natLERec_succ_self
      (fun d => spinMap (EuclideanSpace.inclusionSucc d)) d) x
  exact (h.trans (congrArg (fun y => (⟦⟨d + 1, y⟩⟧ : StableSpinGroup)) e)).symm

/-- Every element of the stable group comes from some `Spin(ℝᵈ)`. -/
theorem exists_of_eq (x : StableSpinGroup) :
    ∃ (d : ℕ) (y : spin (EuclideanSpace ℝ (Fin d))), of d y = x := by
  obtain ⟨d, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨d, y, rfl⟩

/-- The composite of the transition maps sends `-1` to `-1`. -/
theorem natLERec_spinMap_val_neg_one (d k : ℕ) (h : d ≤ k)
    (x : spin (EuclideanSpace ℝ (Fin d)))
    (hx : ((x : (CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin d))))ˣ) :
      CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin d)))) = -1) :
    ((MonoidHom.natLERec (fun d => spinMap (EuclideanSpace.inclusionSucc d)) d k h x :
      (CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin k))))ˣ) :
        CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin k)))) = -1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  induction j with
  | zero => simpa only [MonoidHom.natLERec_apply, Nat.add_zero, Nat.leRecOn_self] using hx
  | succ j ih =>
    rw [MonoidHom.natLERec_apply, Nat.leRecOn_succ le_self_add, ← MonoidHom.natLERec_apply]
    exact spinMap_val_neg_one _ _ (ih le_self_add)

/-- **The stable spin group is not trivial**: the element `-1` of `Spin(ℝᵈ)` is not the unit of
the stable group. -/
theorem of_neg_one_ne_one (d : ℕ) : of d ⟨-1, neg_one_mem_spin⟩ ≠ 1 := by
  intro h
  obtain ⟨k, hk, hk', e⟩ := Quotient.exact (h.trans (map_one (of d)).symm)
  have h1 := natLERec_spinMap_val_neg_one d k hk ⟨-1, neg_one_mem_spin⟩ rfl
  have e' : (MonoidHom.natLERec (fun d => spinMap (EuclideanSpace.inclusionSucc d)) d k hk
      ⟨-1, neg_one_mem_spin⟩) = 1 := e.trans (map_one _)
  rw [e'] at h1
  exact neg_one_ne_one_cliffordUnits (V := EuclideanSpace ℝ (Fin k))
    (Units.ext (by simpa using h1.symm))

/-- **Identification across levels**: the elements `-1` of the groups `Spin(ℝᵈ)` are one
element of the stable group. -/
theorem of_neg_one_eq (d e : ℕ) :
    of d ⟨-1, neg_one_mem_spin⟩ = of e ⟨-1, neg_one_mem_spin⟩ := by
  refine Quotient.sound ⟨max d e, le_max_left d e, le_max_right d e, ?_⟩
  refine Subtype.ext (Units.ext ?_)
  rw [natLERec_spinMap_val_neg_one d _ _ _ rfl, natLERec_spinMap_val_neg_one e _ _ _ rfl]

/-- `Spin(ℝ⁰) = {1, -1}` is a subgroup of the stable group: its two elements stay distinct. -/
theorem of_zero_injective : Function.Injective (of 0) := by
  intro x y hxy
  have hx := (mem_spin_iff_of_subsingleton (V := EuclideanSpace ℝ (Fin 0)) x.1).1 x.2
  have hy := (mem_spin_iff_of_subsingleton (V := EuclideanSpace ℝ (Fin 0)) y.1).1 y.2
  have key : ∀ a b : spin (EuclideanSpace ℝ (Fin 0)),
      (a : (CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin 0))))ˣ) = 1 →
      (b : (CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin 0))))ˣ) = -1 → of 0 a ≠ of 0 b := by
    intro a b ha hb hab
    have ha' : a = 1 := Subtype.ext ha
    have hb' : b = ⟨-1, neg_one_mem_spin⟩ := Subtype.ext hb
    rw [ha', hb', map_one] at hab
    exact of_neg_one_ne_one 0 hab.symm
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Subtype.ext (hx.trans hy.symm)
  · exact (key x y hx hy hxy).elim
  · exact (key y x hy hx hxy.symm).elim
  · exact Subtype.ext (hx.trans hy.symm)

/-- **The stable spin group is the union of the groups `Spin(ℝᵈ)`**: there are maps of the
`Spin(ℝᵈ)` into it that agree along the maps induced by the inclusions and together cover it,
and the map of `Spin(ℝ⁰) = {1, -1}` is injective. -/
theorem exists_exhaustion :
    ∃ ι : ∀ d : ℕ, spin (EuclideanSpace ℝ (Fin d)) → StableSpinGroup,
      (∀ d x, ι (d + 1) (spinMap (EuclideanSpace.inclusionSucc d) x) = ι d x) ∧
        Function.Injective (ι 0) ∧ ∀ y, ∃ d x, ι d x = y :=
  ⟨fun d => of d, of_spinMap, of_zero_injective, exists_of_eq⟩

/-- **The stable group is the colimit of the groups `Spin(ℝᵈ)`.**  A family of homomorphisms out
of the groups `Spin(ℝᵈ)` that is compatible with the maps induced by the inclusions comes from
exactly one homomorphism out of the stable group. -/
theorem existsUnique_monoidHom {H : Type} [Monoid H]
    (g : ∀ d, spin (EuclideanSpace ℝ (Fin d)) →* H)
    (hg : ∀ d x, g (d + 1) (spinMap (EuclideanSpace.inclusionSucc d) x) = g d x) :
    ∃! F : StableSpinGroup →* H, ∀ d, F.comp (of d) = g d := by
  have compat : ∀ (i j : ℕ) (h : i ≤ j) (x : spin (EuclideanSpace ℝ (Fin i))),
      g i x = g j (MonoidHom.natLERec
        (fun d => spinMap (EuclideanSpace.inclusionSucc d)) i j h x) :=
    fun i j h x => (MonoidHom.comp_natLERec _ g hg i j h x).symm
  refine ⟨
    { toFun := DirectLimit.lift
        (MonoidHom.natLERec fun d => spinMap (EuclideanSpace.inclusionSucc d))
        (fun i x => g i x) compat
      map_one' := DirectLimit.lift_one _ _
      map_mul' := DirectLimit.lift_mul _ _ }, fun d => rfl, fun F hF => ?_⟩
  ext x
  obtain ⟨d, y, rfl⟩ := exists_of_eq x
  exact DFunLike.congr_fun (hF d) y

/-- The maps of the groups `Spin(ℝᵈ)` to the stable group are continuous. -/
theorem continuous_of (d : ℕ) : Continuous (of d) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

/-- **The topology of the stable group is the colimit topology**: a map out of the stable group
is continuous exactly when it is continuous on every `Spin(ℝᵈ)`. -/
theorem continuous_iff {X : Type} [TopologicalSpace X] (g : StableSpinGroup → X) :
    Continuous g ↔
      ∀ d, Continuous fun x : spin (EuclideanSpace ℝ (Fin d)) => g (of d x) := by
  refine ⟨fun h d => h.comp (continuous_of d), fun h => ?_⟩
  refine isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_sigma fun d => ?_)
  exact h d

/-- **In the stable spin group `-1` is joined to `1`**, through the path
`t ↦ cos πt + sin πt · e₁e₂` of `Spin(ℝ²)`; in the stable orthogonal group the reflection `-1`
of the line is not joined to `1`. -/
theorem joined_one_of_neg_one (d : ℕ) :
    Joined (1 : StableSpinGroup) (of d ⟨-1, neg_one_mem_spin⟩) := by
  have h2 : Joined (1 : spin (EuclideanSpace ℝ (Fin 2))) ⟨-1, neg_one_mem_spin⟩ :=
    joined_one_neg_one_spin (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 (1 : ℝ))
      (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left])
  obtain ⟨γ⟩ := h2
  rw [of_neg_one_eq d 2]
  exact ⟨{ toFun := fun t => of 2 (γ t)
           continuous_toFun := (continuous_of 2).comp γ.continuous
           source' := by simp
           target' := by simp }⟩

end StableSpinGroup
