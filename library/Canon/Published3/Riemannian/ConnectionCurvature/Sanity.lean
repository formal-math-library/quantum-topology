/-
Tests for the curvature tensor of a connection in coordinates.
-/
import Canon.Published3.Riemannian.ConnectionCurvature
import Canon.Riemannian.Curvature
import Canon.Riemannian.Witnesses
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Quaternion

/-!
# Tests for the curvature tensor of a connection

* For the Christoffel symbols of a metric the curvature tensor is that of the metric; hyperbolic
  space has the values of constant curvature `-1` and a parallel curvature tensor.
* `R(u, v)` measures how far the covariant derivatives of a vector field fail to commute.
* The formula for the components `R^l_{ijk}` on `ℝⁿ`.
* The Leibniz rule for `∇R`, and the two Bianchi identities for symmetric symbols.
* Connections that come from no metric: constant symbols given by the product of an algebra, and a
  connection on the plane.
-/

namespace Published3.Riemannian.ConnectionCurvatureSanity

open ContinuousLinearMap Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Symbols that form a family of bilinear maps -/

section Jet

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {y : E}

/-- The derivative of the values of a family of bilinear maps on vector fields. -/
theorem fderiv_apply_apply (h : DifferentiableAt ℝ Γ y) {V W : E → E} {V' W' : E →L[ℝ] E}
    (hV : HasFDerivAt V V' y) (hW : HasFDerivAt W W' y) (u : E) :
    fderiv ℝ (fun z => Γ z (V z) (W z)) y u =
      fderiv ℝ Γ y u (V y) (W y) + Γ y (V' u) (W y) + Γ y (V y) (W' u) := by
  rw [((h.hasFDerivAt.clm_apply hV).clm_apply hW).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, flip_apply]
  abel

/-- The curvature tensor in terms of the symbols and their first derivatives. -/
theorem connectionCurvature_eq (h : DifferentiableAt ℝ Γ y) (u v w : E) :
    connectionCurvature (fun z a b => Γ z a b) y u v w =
      fderiv ℝ Γ y u v w - fderiv ℝ Γ y v u w + Γ y u (Γ y v w) - Γ y v (Γ y u w) := by
  have h1 : ∀ a b c, fderiv ℝ (fun z => Γ z a b) y c = fderiv ℝ Γ y c a b := fun a b c => by
    simpa using fderiv_apply_apply h (hasFDerivAt_const a y) (hasFDerivAt_const b y) c
  simp [connectionCurvature, h1]

/-- **The curvature tensor is the commutator of covariant derivatives**: for a vector field `W`
and constant vectors `u`, `v`, with `∇_a X = D_a X + Γ(a, X)`, the field `∇_u ∇_v W − ∇_v ∇_u W` is
`R(u, v) W`. -/
theorem connectionCurvature_eq_commutator (h : DifferentiableAt ℝ Γ y) {W : E → E}
    (hW : ContDiffAt ℝ 2 W y) (u v : E) :
    let D : E → (E → E) → E → E := fun a X z => fderiv ℝ X z a + Γ z a (X z)
    D u (D v W) y - D v (D u W) y = connectionCurvature (fun z a b => Γ z a b) y u v (W y) := by
  intro D
  have hd : DifferentiableAt ℝ (fderiv ℝ W) y :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hW1 : HasFDerivAt W (fderiv ℝ W y) y := (hW.differentiableAt (by norm_num)).hasFDerivAt
  have key : ∀ a b, fderiv ℝ (D b W) y a = fderiv ℝ (fderiv ℝ W) y a b +
      (fderiv ℝ Γ y a b (W y) + Γ y b (fderiv ℝ W y a)) := fun a b => by
    have h1 : HasFDerivAt (fun z => fderiv ℝ W z b) ((fderiv ℝ (fderiv ℝ W) y).flip b) y := by
      refine (hd.hasFDerivAt.clm_apply (hasFDerivAt_const b y)).congr_fderiv ?_
      ext c
      simp
    have h2 := (h.hasFDerivAt.clm_apply (hasFDerivAt_const b y)).clm_apply hW1
    refine (congrArg (fun L : E →L[ℝ] E => L a) (h1.add h2).fderiv).trans ?_
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, flip_apply, zero_apply,
      map_zero]
    abel
  have hs := hW.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (D v W) y u + Γ y u (fderiv ℝ W y v + Γ y v (W y)) -
    (fderiv ℝ (D u W) y v + Γ y v (fderiv ℝ W y u + Γ y u (W y))) = _
  rw [key, key, connectionCurvature_eq h, hs.eq u v, map_add, map_add]
  abel

/-- The first Bianchi identity for a connection without torsion. -/
theorem connectionCurvature_cyclic (h : DifferentiableAt ℝ Γ y) (hs : ∀ z a b, Γ z a b = Γ z b a)
    (u v w : E) :
    connectionCurvature (fun z a b => Γ z a b) y u v w +
      connectionCurvature (fun z a b => Γ z a b) y v w u +
      connectionCurvature (fun z a b => Γ z a b) y w u v = 0 := by
  have hs' : ∀ a b c, fderiv ℝ Γ y a b c = fderiv ℝ Γ y a c b := fun a b c => by
    have h1 : ∀ b c, fderiv ℝ (fun z => Γ z b c) y a = fderiv ℝ Γ y a b c := fun b c => by
      simpa using fderiv_apply_apply h (hasFDerivAt_const b y) (hasFDerivAt_const c y) a
    rw [← h1, ← h1]
    simp_rw [hs _ b c]
  rw [connectionCurvature_eq h, connectionCurvature_eq h, connectionCurvature_eq h, hs' u w v,
    hs' v w u, hs' w u v, hs y w v, hs y u w, hs y v u]
  abel

end Jet

/-! ### The covariant derivative of the curvature tensor -/

section Derivative

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {y : E}

/-- The derivative of the curvature tensor on three vector fields, in terms of the symbols and
their first two derivatives. -/
theorem fderiv_connectionCurvature (h : ContDiffAt ℝ 2 Γ y) {U V W : E → E}
    {U' V' W' : E →L[ℝ] E} (hU : HasFDerivAt U U' y) (hV : HasFDerivAt V V' y)
    (hW : HasFDerivAt W W' y) (a : E) :
    fderiv ℝ (fun z => connectionCurvature (fun z a b => Γ z a b) z (U z) (V z) (W z)) y a =
      fderiv ℝ (fderiv ℝ Γ) y a (U y) (V y) (W y) - fderiv ℝ (fderiv ℝ Γ) y a (V y) (U y) (W y)
        + fderiv ℝ Γ y a (U y) (Γ y (V y) (W y)) + Γ y (U y) (fderiv ℝ Γ y a (V y) (W y))
        - fderiv ℝ Γ y a (V y) (Γ y (U y) (W y)) - Γ y (V y) (fderiv ℝ Γ y a (U y) (W y))
        + connectionCurvature (fun z a b => Γ z a b) y (U' a) (V y) (W y)
        + connectionCurvature (fun z a b => Γ z a b) y (U y) (V' a) (W y)
        + connectionCurvature (fun z a b => Γ z a b) y (U y) (V y) (W' a) := by
  have hΓ : HasFDerivAt Γ (fderiv ℝ Γ y) y := (h.differentiableAt (by norm_num)).hasFDerivAt
  have hΓ' : HasFDerivAt (fderiv ℝ Γ) (fderiv ℝ (fderiv ℝ Γ) y) y :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have he : (fun z => connectionCurvature (fun z a b => Γ z a b) z (U z) (V z) (W z)) =ᶠ[𝓝 y]
      fun z => fderiv ℝ Γ z (U z) (V z) (W z) - fderiv ℝ Γ z (V z) (U z) (W z)
        + Γ z (U z) (Γ z (V z) (W z)) - Γ z (V z) (Γ z (U z) (W z)) := by
    filter_upwards [h.eventually (by simp)] with z hz
    exact connectionCurvature_eq (hz.differentiableAt (by norm_num)) _ _ _
  have h1 := ((((hΓ'.clm_apply hU).clm_apply hV).clm_apply hW).sub
    (((hΓ'.clm_apply hV).clm_apply hU).clm_apply hW)).add
      ((hΓ.clm_apply hU).clm_apply ((hΓ.clm_apply hV).clm_apply hW))
  have h2 := h1.sub ((hΓ.clm_apply hV).clm_apply ((hΓ.clm_apply hU).clm_apply hW))
  have hd := h.differentiableAt (n := 2) (by norm_num)
  rw [he.fderiv_eq, connectionCurvature_eq hd, connectionCurvature_eq hd,
    connectionCurvature_eq hd]
  refine (congrArg (fun L : E →L[ℝ] E => L a) h2.fderiv).trans ?_
  simp only [add_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, flip_apply,
    map_add]
  abel

/-- The **Leibniz rule** `∇_a (R(U, V) W) = (∇_a R)(U, V) W + R(∇_a U, V) W + R(U, ∇_a V) W +
R(U, V) ∇_a W` for vector fields `U`, `V`, `W`, which defines `∇R`. -/
theorem leibniz (h : ContDiffAt ℝ 2 Γ y) {U V W : E → E} (hU : DifferentiableAt ℝ U y)
    (hV : DifferentiableAt ℝ V y) (hW : DifferentiableAt ℝ W y) (a : E) :
    let R := connectionCurvature fun z a b => Γ z a b
    let D : (E → E) → E := fun X => fderiv ℝ X y a + Γ y a (X y)
    D (fun z => R z (U z) (V z) (W z)) =
      connectionCurvatureDeriv (fun z a b => Γ z a b) y a (U y) (V y) (W y) +
        R y (D U) (V y) (W y) + R y (U y) (D V) (W y) + R y (U y) (V y) (D W) := by
  intro R D
  have hd := h.differentiableAt (n := 2) (by norm_num)
  have h1 := fderiv_connectionCurvature h hU.hasFDerivAt hV.hasFDerivAt hW.hasFDerivAt a
  have h2 := fderiv_connectionCurvature h (hasFDerivAt_const (U y) y) (hasFDerivAt_const (V y) y)
    (hasFDerivAt_const (W y) y) a
  simp only [D, R, connectionCurvatureDeriv]
  rw [h1, h2]
  simp only [connectionCurvature_eq hd, zero_apply, map_zero, map_add, add_apply]
  abel

/-- The **second Bianchi identity** for a connection without torsion. -/
theorem connectionCurvatureDeriv_cyclic (h : ContDiffAt ℝ 2 Γ y)
    (hs : ∀ z a b, Γ z a b = Γ z b a) (a u v w : E) :
    connectionCurvatureDeriv (fun z a b => Γ z a b) y a u v w +
      connectionCurvatureDeriv (fun z a b => Γ z a b) y u v a w +
      connectionCurvatureDeriv (fun z a b => Γ z a b) y v a u w = 0 := by
  have hd := h.differentiableAt (n := 2) (by norm_num)
  have h2 : ∀ a u v w, _ := fun a u v w => fderiv_connectionCurvature h (hasFDerivAt_const u y)
    (hasFDerivAt_const v y) (hasFDerivAt_const w y) a
  have hsy := h.isSymmSndFDerivAt (by simp)
  simp only [connectionCurvatureDeriv]
  rw [h2, h2, h2, hsy.eq u a, hsy.eq v a, hsy.eq v u]
  simp only [connectionCurvature_eq hd, zero_apply, map_zero, map_add, map_sub, hs y u a, hs y v a,
    hs y v u]
  abel

end Derivative

/-! ### Components -/

section Components

variable {n : ℕ}

/-- The components of the curvature tensor on `ℝⁿ`: with `Γ^l_{jk}` the `l`-th coordinate of
`Γ(e_j, e_k)`, the `l`-th coordinate of `R(e_i, e_j) e_k` is
`∂_i Γ^l_{jk} − ∂_j Γ^l_{ik} + ∑_m (Γ^l_{im} Γ^m_{jk} − Γ^l_{jm} Γ^m_{ik})`. -/
theorem connectionCurvature_components
    {Γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} (h : DifferentiableAt ℝ Γ y) (i j k l : Fin n) :
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
    let G : Fin n → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun l j k z => Γ z (e j) (e k) l
    connectionCurvature (fun z a b => Γ z a b) y (e i) (e j) (e k) l =
      fderiv ℝ (G l j k) y (e i) - fderiv ℝ (G l i k) y (e j) +
        ∑ m, (G l i m y * G m j k y - G l j m y * G m i k y) := by
  intro e G
  have h1 : ∀ j k i, fderiv ℝ (G l j k) y (e i) = fderiv ℝ Γ y (e i) (e j) (e k) l :=
    fun j k i => by
      have h2 := (h.hasFDerivAt.clm_apply (hasFDerivAt_const (e j) y)).clm_apply
        (hasFDerivAt_const (e k) y)
      have h3 := (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp y h2
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (e i)) h3.fderiv).trans ?_
      simp
  have h4 : ∀ i x, Γ y (e i) x l = ∑ m, G l i m y * x m := fun i x => by
    conv_lhs => rw [← _root_.Riemannian.LeviCivita.sum_smul_single x]
    simp [G, e, mul_comm]
  rw [h1, h1, connectionCurvature_eq h, Finset.sum_sub_distrib, ← h4, ← h4]
  simp only [PiLp.add_apply, PiLp.sub_apply]
  ring

end Components

/-! ### The connection of a metric -/

section Metric

open _root_.Riemannian

/-- For the Christoffel symbols of a metric the curvature tensor is that of the metric. -/
theorem connectionCurvature_christoffel (g : E → E →L[ℝ] E →L[ℝ] ℝ) :
    connectionCurvature (christoffel g) = curvature g := rfl

/-- Hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` has constant curvature `-1`:
`R(u, v) w = g(u, w) v − g(v, w) u`. -/
theorem connectionCurvature_hyperbolic (y u v w : E3) :
    connectionCurvature (christoffel (warpedMetric Real.exp Real.exp)) y u v w =
      warpedMetric Real.exp Real.exp y u w • v - warpedMetric Real.exp Real.exp y v w • u := by
  have hg : Function.Injective (warpedMetric Real.exp Real.exp y) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    by_contra h0
    have := warpedMetric_exp_pos y a h0
    rw [ha] at this
    simp at this
  refine hg (ContinuousLinearMap.ext fun t => ?_)
  have h := Warped.curvature_apply (f := Real.exp) (h := Real.exp) (y := y)
    Real.contDiff_exp.contDiffAt Real.contDiff_exp.contDiffAt (Real.exp_ne_zero _)
    (Real.exp_ne_zero _) u v w t
  rw [connectionCurvature_christoffel, h]
  simp only [Real.deriv_exp, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    warpedMetric_apply]
  ring

/-- The curvature tensor of hyperbolic space is parallel. -/
theorem connectionCurvatureDeriv_hyperbolic (y a u v w : E3) :
    connectionCurvatureDeriv (christoffel (warpedMetric Real.exp Real.exp)) y a u v w = 0 := by
  have hg := (hasFDerivAt_warpedMetric (Real.hasDerivAt_exp (y 0)) (Real.hasDerivAt_exp (y 0)))
  have hd : ∀ b c, HasFDerivAt (fun z => warpedMetric Real.exp Real.exp z b c)
      (((fderiv ℝ (warpedMetric Real.exp Real.exp) y).flip b).flip c) y := fun b c => by
    refine ((hg.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_const b y)).clm_apply
      (hasFDerivAt_const c y)).congr_fderiv ?_
    ext x
    simp
  have h1 := ((hd u w).smul_const v).sub ((hd v w).smul_const u)
  simp only [connectionCurvatureDeriv, connectionCurvature_hyperbolic]
  have h2 := congrArg (fun L : E3 →L[ℝ] E3 => L a) h1.fderiv
  refine (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ h2 rfl) rfl) rfl) rfl).trans ?_
  have h3 := fun b c => Warped.christoffel_eq (f := Real.exp) (h := Real.exp) (y := y)
    Real.differentiableAt_exp Real.differentiableAt_exp (Real.exp_ne_zero _) (Real.exp_ne_zero _) b
    c
  have h4 := fun b c => fderiv_warpedMetric_apply (f := Real.exp) (h := Real.exp) (y := y)
    Real.differentiableAt_exp Real.differentiableAt_exp a b c
  ext i
  fin_cases i <;>
  · simp [h3, h4, warpedChristoffel, warpedMetric_apply]
    ring

end Metric

/-! ### Connections that come from no metric -/

section Products

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The connection `∇_u W = D_u W + u W` on an algebra has the curvature tensor
`R(u, v) w = (u v − v u) w`. -/
theorem connectionCurvature_mul (y u v w : A) :
    connectionCurvature (fun _ a b : A => a * b) y u v w = (u * v - v * u) * w := by
  simp [connectionCurvature, mul_assoc, sub_mul]

/-- For two anticommuting elements `i`, `j` with `i² = -1`, such as those of the quaternions, this
connection has `R(i, j) 1 = 2 i j` and `(∇_i R)(i, j) 1 = -2 j`. -/
theorem connectionCurvature_anticommute {i j : A} (hi : i * i = -1) (hij : j * i = -(i * j))
    (y : A) :
    connectionCurvature (fun _ a b : A => a * b) y i j 1 = 2 * (i * j) ∧
      connectionCurvatureDeriv (fun _ a b : A => a * b) y i i j 1 = -(2 * j) := by
  have h1 : i * (i * j) = -j := by rw [← mul_assoc, hi, neg_one_mul]
  have h2 : i * j * i = j := by rw [mul_assoc, hij, mul_neg, h1, neg_neg]
  constructor
  · rw [connectionCurvature_mul, hij]
    noncomm_ring
  · simp only [connectionCurvatureDeriv, connectionCurvature_mul, mul_one, hi, hij, h2]
    rw [fderiv_const_apply]
    simp only [zero_apply, sub_neg_eq_add, mul_add, add_mul, h1, h2]
    noncomm_ring

/-- The quaternions have such elements: there the connection is not flat. -/
theorem exists_connectionCurvature_quaternion : ∃ i j : Quaternion ℝ,
    i * i = -1 ∧ j * i = -(i * j) ∧
      connectionCurvature (fun _ a b : Quaternion ℝ => a * b) 0 i j 1 ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Quaternion ℝ, i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Quaternion ℝ, j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨i, j, ?_, ?_, fun h => ?_⟩
  · ext <;> simp [hi, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
      Quaternion.imK_one]
  · ext <;> simp [hi, hj]
  · have h2 := congrArg QuaternionAlgebra.imK ((connectionCurvature_mul 0 i j 1).symm.trans h)
    rw [mul_one, Quaternion.imK_sub, Quaternion.imK_mul, Quaternion.imK_mul,
      Quaternion.imK_zero] at h2
    norm_num [hi, hj] at h2

end Products

section Plane

/-- The derivative of symbols on the plane that are linear in the first coordinate. -/
theorem hasFDerivAt_shear (y : ℝ × ℝ) (c : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => (z.1 * c, (0 : ℝ))) ((fst ℝ ℝ ℝ).smulRight (c, (0 : ℝ))) y := by
  refine ((fst ℝ ℝ ℝ).smulRight (c, (0 : ℝ))).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  simp

/-- The curvature tensor of the connection on the plane with the coordinates `x`, `t` whose only
symbol is `∇_t ∂_x = x ∂_x`. -/
theorem connectionCurvature_shear (y u v w : ℝ × ℝ) :
    connectionCurvature (fun z a b : ℝ × ℝ => (z.1 * (a.2 * b.1), 0)) y u v w =
      ((u.1 * v.2 - v.1 * u.2) * w.1, 0) := by
  simp only [connectionCurvature, (hasFDerivAt_shear _ _).fderiv]
  ext
  · simp
    ring
  · simp

/-- This connection has `R(∂_x, ∂_t) ∂_x = ∂_x`. -/
theorem connectionCurvature_shear_value (x t : ℝ) :
    connectionCurvature (fun z a b : ℝ × ℝ => (z.1 * (a.2 * b.1), 0)) (x, t) (1, 0) (0, 1) (1, 0) =
      (1, 0) := by
  rw [connectionCurvature_shear]
  simp

/-- Its curvature tensor is not parallel: `(∇_t R)(∂_x, ∂_t) ∂_x = -x ∂_x`. -/
theorem connectionCurvatureDeriv_shear (x t : ℝ) :
    connectionCurvatureDeriv (fun z a b : ℝ × ℝ => (z.1 * (a.2 * b.1), 0)) (x, t) (0, 1) (1, 0)
      (0, 1) (1, 0) = (-x, 0) := by
  simp only [connectionCurvatureDeriv, connectionCurvature_shear]
  rw [fderiv_const_apply]
  simp

/-- Constant symbols: the connection on the plane with `∇_x ∂_t = ∂_x`, `∇_t ∂_t = ∂_t` and no other
symbols has `R(∂_x, ∂_t) ∂_t = ∂_x`. -/
theorem connectionCurvature_constant (y : ℝ × ℝ) :
    connectionCurvature (fun _ a b : ℝ × ℝ => (a.1 * b.2, a.2 * b.2)) y (1, 0) (0, 1) (0, 1) =
      (1, 0) := by
  simp [connectionCurvature]

end Plane

end Published3.Riemannian.ConnectionCurvatureSanity
