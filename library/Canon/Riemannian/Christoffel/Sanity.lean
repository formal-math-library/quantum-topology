/-
Tests for Christoffel symbols in coordinates.
-/
import Canon.Riemannian.Christoffel
import Canon.Riemannian.Witnesses

/-!
# Tests for Christoffel symbols

General properties, on any real normed space:

* the Christoffel symbols of a symmetric invertible metric are symmetric and compatible with the
  metric, and are the only such symbols; lowering their index gives the Koszul combination of
  the derivatives of the metric; on `ℝⁿ` they are given by the index formula with the inverse
  matrix;
* a constant metric has vanishing symbols; multiplying the metric by a constant `c ≠ 0` keeps
  the symbols; the symbols are `0` where the metric is not invertible.

The metrics `dr² + f(r)² dμ² + h(r)² dλ²` of Purcell, Lemma 13.8 (`Riemannian.IsWarped`):

* their Christoffel symbols of both kinds, with the six non-zero symbols of the first kind and
  the table of the connection;
* in hyperbolic space (`f = h = eʳ`), at the origin, `∇_μ ∂_μ = -∂_r`.

Two explicit metrics, `Riemannian.warpedMetric f h`: hyperbolic space `dr² + e^{2r} (dμ² + dλ²)`,
with six values of its symbols at the origin, and flat space in cylindrical coordinates
`dr² + r² dμ² + dλ²`, where `∇_μ ∂_μ = -2 ∂_r` and `∇_r ∂_μ = ½ ∂_μ` at `r = 2`.
-/

namespace Riemannian

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}

/-- A constant metric has vanishing Christoffel symbols. -/
theorem christoffel_const (B : E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) :
    christoffel (fun _ => B) y u v = 0 :=
  Constant.christoffel_eq_zero B y u v

/-- The Christoffel symbols of a family of symmetric bilinear forms are symmetric: the
connection has no torsion. -/
theorem christoffel_symm (hg : ∀ z u v, g z u v = g z v u) (y u v : E) :
    christoffel g y u v = christoffel g y v u :=
  LeviCivita.christoffel_symm hg y u v

/-- Lowering the index of the Christoffel symbols, where the metric is invertible, gives the
Koszul combination `½ (∂_u g(v, w) + ∂_v g(u, w) − ∂_w g(u, v))`. -/
theorem apply_christoffel (hy : (g y).IsInvertible) (u v w : E) :
    g y (christoffel g y u v) w =
      (fderiv ℝ g y u v w + fderiv ℝ g y v u w - fderiv ℝ g y w u v) / 2 :=
  LeviCivita.apply_christoffel hy u v w

/-- The Christoffel symbols are compatible with a symmetric metric, where it is invertible:
`∂_w g(u, v) = g(Γ(w, u), v) + g(u, Γ(w, v))`. -/
theorem christoffel_compatible (hg : ∀ z u v, g z u v = g z v u) (hy : (g y).IsInvertible)
    (w u v : E) :
    fderiv ℝ g y w u v = g y (christoffel g y w u) v + g y u (christoffel g y w v) :=
  LeviCivita.christoffel_compatible hg hy w u v

/-- The Christoffel symbols are the only symmetric symbols that are compatible with a symmetric
invertible metric. -/
theorem christoffel_unique (hg : ∀ z u v, g z u v = g z v u) (hy : (g y).IsInvertible)
    {Γ : E → E → E} (hΓ : ∀ u v, Γ u v = Γ v u)
    (hc : ∀ w u v, fderiv ℝ g y w u v = g y (Γ w u) v + g y u (Γ w v)) (u v : E) :
    Γ u v = christoffel g y u v :=
  LeviCivita.christoffel_unique hg hy hΓ hc u v

/-- Where the metric is not invertible the Christoffel symbols take the value `0`. -/
theorem christoffel_of_not_isInvertible (hy : ¬ (g y).IsInvertible) (u v : E) :
    christoffel g y u v = 0 :=
  LeviCivita.christoffel_of_not_isInvertible hy u v

/-- Multiplying the metric by a non-zero constant does not change the Christoffel symbols. -/
theorem christoffel_const_smul {c : ℝ} (hc : c ≠ 0) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) :
    christoffel (fun z => c • g z) y u v = christoffel g y u v :=
  LeviCivita.christoffel_const_smul hc g y u v

/-- The Christoffel symbols on `ℝⁿ` in indices: with `G z` the matrix of the metric at `z` in the
standard basis, `Γ^k_{ij} = ∑_l Γ_{ijl} g^{lk}` where
`Γ_{ijl} = ½ (∂_i g_{jl} + ∂_j g_{il} − ∂_l g_{ij})` and `g^{lk}` is the inverse matrix. -/
theorem christoffel_coordinates {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hd : DifferentiableAt ℝ g y)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ z i j, G z i j = g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hy : (G y).det ≠ 0) (i j k : Fin n) :
    christoffel g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) k =
      ∑ l, 1 / 2 * (fderiv ℝ (fun z => G z j l) y (EuclideanSpace.single i 1)
          + fderiv ℝ (fun z => G z i l) y (EuclideanSpace.single j 1)
          - fderiv ℝ (fun z => G z i j) y (EuclideanSpace.single l 1)) * (G y)⁻¹ l k := by
  have hG' : G = fun z => Matrix.of fun i j =>
      g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    funext z
    ext i j
    exact hG z i j
  subst hG'
  exact LeviCivita.christoffel_single_apply hd hy i j k

end General

section Warped

variable {f h : ℝ → ℝ}
  {g : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}

/-- The Christoffel symbols of the metric `dr² + f(r)² dμ² + h(r)² dλ²` at the point `(r, s, t)`,
where `f` and `h` are differentiable and do not vanish: `Γ((a, b, c), (a', b', c'))` is the
vector `(-(f f' b b' + h h' c c'), (f'/f) (a b' + b a'), (h'/h) (a c' + c a'))`. -/
theorem christoffel_warped (hg : IsWarped f h g) {r : ℝ} (hf : DifferentiableAt ℝ f r)
    (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0) (s t a b c a' b' c' : ℝ) :
    christoffel g !₂[r, s, t] !₂[a, b, c] !₂[a', b', c'] =
      !₂[-(f r * deriv f r * (b * b') + h r * deriv h r * (c * c')),
        deriv f r / f r * (a * b' + b * a'), deriv h r / h r * (a * c' + c * a')] := by
  rw [hg.eq, Warped.christoffel_eq (y := !₂[r, s, t]) hf hh hf0 hh0, warpedChristoffel]
  simp

/-- The Christoffel symbols of the first kind of the metric `dr² + f(r)² dμ² + h(r)² dλ²`: all of
the 27 numbers `Γ_{ijk} = g(Γ(∂_i, ∂_j), ∂_k)` at once. -/
theorem christoffel_warped_lower (hg : IsWarped f h g) {r : ℝ} (hf : DifferentiableAt ℝ f r)
    (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t a b c a' b' c' a'' b'' c'' : ℝ) :
    g !₂[r, s, t] (christoffel g !₂[r, s, t] !₂[a, b, c] !₂[a', b', c']) !₂[a'', b'', c''] =
      f r * deriv f r * (a * b' * b'' + b * a' * b'' - b * b' * a'')
        + h r * deriv h r * (a * c' * c'' + c * a' * c'' - c * c' * a'') := by
  rw [hg.eq, Warped.christoffel_lower (y := !₂[r, s, t]) hf hh hf0 hh0]
  simp

/-- The symbol `Γ_{122} = f f'` of the source, the coordinates `(r, μ, λ)` being numbered
`1, 2, 3` there. -/
theorem christoffel_warped_lower_dr_dmu_dmu (hg : IsWarped f h g) {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    g !₂[r, s, t] (christoffel g !₂[r, s, t] !₂[1, 0, 0] !₂[0, 1, 0]) !₂[0, 1, 0] =
      f r * deriv f r := by
  simpa using christoffel_warped_lower hg hf hh hf0 hh0 s t 1 0 0 0 1 0 0 1 0

/-- The symbol `Γ_{133} = h h'` of the source. -/
theorem christoffel_warped_lower_dr_dlambda_dlambda (hg : IsWarped f h g) {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    g !₂[r, s, t] (christoffel g !₂[r, s, t] !₂[1, 0, 0] !₂[0, 0, 1]) !₂[0, 0, 1] =
      h r * deriv h r := by
  simpa using christoffel_warped_lower hg hf hh hf0 hh0 s t 1 0 0 0 0 1 0 0 1

/-- The symbol `Γ_{212} = f f'` of the source. -/
theorem christoffel_warped_lower_dmu_dr_dmu (hg : IsWarped f h g) {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    g !₂[r, s, t] (christoffel g !₂[r, s, t] !₂[0, 1, 0] !₂[1, 0, 0]) !₂[0, 1, 0] =
      f r * deriv f r := by
  simpa using christoffel_warped_lower hg hf hh hf0 hh0 s t 0 1 0 1 0 0 0 1 0

/-- The symbol `Γ_{221} = -f f'` of the source. -/
theorem christoffel_warped_lower_dmu_dmu_dr (hg : IsWarped f h g) {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    g !₂[r, s, t] (christoffel g !₂[r, s, t] !₂[0, 1, 0] !₂[0, 1, 0]) !₂[1, 0, 0] =
      -(f r * deriv f r) := by
  simpa using christoffel_warped_lower hg hf hh hf0 hh0 s t 0 1 0 0 1 0 1 0 0

/-- The symbol `Γ_{313} = h h'` of the source. -/
theorem christoffel_warped_lower_dlambda_dr_dlambda (hg : IsWarped f h g) {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    g !₂[r, s, t] (christoffel g !₂[r, s, t] !₂[0, 0, 1] !₂[1, 0, 0]) !₂[0, 0, 1] =
      h r * deriv h r := by
  simpa using christoffel_warped_lower hg hf hh hf0 hh0 s t 0 0 1 1 0 0 0 0 1

/-- The symbol `Γ_{331} = -h h'` of the source. -/
theorem christoffel_warped_lower_dlambda_dlambda_dr (hg : IsWarped f h g) {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    g !₂[r, s, t] (christoffel g !₂[r, s, t] !₂[0, 0, 1] !₂[0, 0, 1]) !₂[1, 0, 0] =
      -(h r * deriv h r) := by
  simpa using christoffel_warped_lower hg hf hh hf0 hh0 s t 0 0 1 0 0 1 1 0 0

/-- The table of the connection, first entry: `∇_r ∂_r = 0`. -/
theorem christoffel_warped_dr_dr (hg : IsWarped f h g) {r : ℝ} (hf : DifferentiableAt ℝ f r)
    (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0) (s t : ℝ) :
    christoffel g !₂[r, s, t] !₂[1, 0, 0] !₂[1, 0, 0] = 0 := by
  rw [christoffel_warped hg hf hh hf0 hh0]
  ext i
  fin_cases i <;> simp

/-- The table of the connection: `∇_r ∂_μ = (f'/f) ∂_μ`. -/
theorem christoffel_warped_dr_dmu (hg : IsWarped f h g) {r : ℝ} (hf : DifferentiableAt ℝ f r)
    (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0) (s t : ℝ) :
    christoffel g !₂[r, s, t] !₂[1, 0, 0] !₂[0, 1, 0] = (deriv f r / f r) • !₂[0, 1, 0] := by
  rw [christoffel_warped hg hf hh hf0 hh0]
  ext i
  fin_cases i <;> simp

/-- The table of the connection: `∇_r ∂_λ = (h'/h) ∂_λ`. -/
theorem christoffel_warped_dr_dlambda (hg : IsWarped f h g) {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    christoffel g !₂[r, s, t] !₂[1, 0, 0] !₂[0, 0, 1] = (deriv h r / h r) • !₂[0, 0, 1] := by
  rw [christoffel_warped hg hf hh hf0 hh0]
  ext i
  fin_cases i <;> simp

/-- The table of the connection: `∇_μ ∂_μ = -f f' ∂_r`. -/
theorem christoffel_warped_dmu_dmu (hg : IsWarped f h g) {r : ℝ} (hf : DifferentiableAt ℝ f r)
    (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0) (s t : ℝ) :
    christoffel g !₂[r, s, t] !₂[0, 1, 0] !₂[0, 1, 0] = (-(f r * deriv f r)) • !₂[1, 0, 0] := by
  rw [christoffel_warped hg hf hh hf0 hh0]
  ext i
  fin_cases i <;> simp

/-- The table of the connection: `∇_μ ∂_λ = 0`. -/
theorem christoffel_warped_dmu_dlambda (hg : IsWarped f h g) {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    christoffel g !₂[r, s, t] !₂[0, 1, 0] !₂[0, 0, 1] = 0 := by
  rw [christoffel_warped hg hf hh hf0 hh0]
  ext i
  fin_cases i <;> simp

/-- The table of the connection: `∇_λ ∂_λ = -h h' ∂_r`. -/
theorem christoffel_warped_dlambda_dlambda (hg : IsWarped f h g) {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hh : DifferentiableAt ℝ h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    christoffel g !₂[r, s, t] !₂[0, 0, 1] !₂[0, 0, 1] = (-(h r * deriv h r)) • !₂[1, 0, 0] := by
  rw [christoffel_warped hg hf hh hf0 hh0]
  ext i
  fin_cases i <;> simp

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)`, at the origin, `∇_μ ∂_μ = -∂_r`. -/
theorem christoffel_hyperbolic_origin (hg : IsWarped Real.exp Real.exp g) :
    christoffel g 0 !₂[0, 1, 0] !₂[0, 1, 0] = !₂[-1, 0, 0] := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] := by
    ext i
    fin_cases i <;> rfl
  rw [h0, christoffel_warped hg Real.differentiableAt_exp Real.differentiableAt_exp
    (Real.exp_ne_zero _) (Real.exp_ne_zero _)]
  ext i
  fin_cases i <;> simp

end Warped

section Explicit

/-- The explicit metric `dr² + e^{2r} (dμ² + dλ²)` of hyperbolic space: at the origin
`∇_r ∂_r = 0`, `∇_r ∂_μ = ∂_μ`, `∇_r ∂_λ = ∂_λ`, `∇_μ ∂_μ = -∂_r`, `∇_μ ∂_λ = 0` and
`∇_λ ∂_λ = -∂_r`. -/
theorem christoffel_warpedMetric_exp :
    let g := warpedMetric Real.exp Real.exp
    christoffel g !₂[0, 0, 0] !₂[1, 0, 0] !₂[1, 0, 0] = !₂[0, 0, 0] ∧
      christoffel g !₂[0, 0, 0] !₂[1, 0, 0] !₂[0, 1, 0] = !₂[0, 1, 0] ∧
      christoffel g !₂[0, 0, 0] !₂[1, 0, 0] !₂[0, 0, 1] = !₂[0, 0, 1] ∧
      christoffel g !₂[0, 0, 0] !₂[0, 1, 0] !₂[0, 1, 0] = !₂[-1, 0, 0] ∧
      christoffel g !₂[0, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] = !₂[0, 0, 0] ∧
      christoffel g !₂[0, 0, 0] !₂[0, 0, 1] !₂[0, 0, 1] = !₂[-1, 0, 0] := by
  intro g
  have h := fun a b c a' b' c' => christoffel_warped (isWarped_warpedMetric Real.exp Real.exp)
    (r := 0) Real.differentiableAt_exp Real.differentiableAt_exp (Real.exp_ne_zero _)
    (Real.exp_ne_zero _) 0 0 a b c a' b' c'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h] <;> simp

/-- The flat metric in cylindrical coordinates `dr² + r² dμ² + dλ²`: at `r = 2`,
`∇_μ ∂_μ = -2 ∂_r` and `∇_r ∂_μ = ½ ∂_μ`. -/
theorem christoffel_warpedMetric_cylindrical :
    let g := warpedMetric (fun r => r) (fun _ => 1)
    christoffel g !₂[2, 0, 0] !₂[0, 1, 0] !₂[0, 1, 0] = !₂[-2, 0, 0] ∧
      christoffel g !₂[2, 0, 0] !₂[1, 0, 0] !₂[0, 1, 0] = !₂[0, 1 / 2, 0] := by
  intro g
  have h := fun a b c a' b' c' => christoffel_warped
    (isWarped_warpedMetric (fun r : ℝ => r) fun _ => (1 : ℝ)) (r := 2) differentiableAt_id
    (differentiableAt_const _) (by norm_num) (by norm_num) 0 0 a b c a' b' c'
  refine ⟨?_, ?_⟩ <;> rw [h] <;> simp

end Explicit

end Riemannian
