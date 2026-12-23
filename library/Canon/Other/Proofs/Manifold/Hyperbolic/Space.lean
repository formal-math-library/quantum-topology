import Canon.Other.Proofs.Manifold.Hyperbolic.Space.Coordinates
import Canon.Other.Proofs.Manifold.Hyperbolic.Space.Model
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Hyperbolic three-space

The upper half-space model `{(z, t) : z ∈ ℂ, 0 < t}` of hyperbolic three-space, with its distance,
and the action of `SL(2, ℂ)` on it by Poincaré extensions of Möbius transformations.

The point `(z, t)` corresponds to the positive definite Hermitian matrix
`t⁻¹ • !![|z|² + t², z; conj z, 1]` of determinant one, and the action of `g` becomes `P ↦ g P gᴴ`.
-/

noncomputable section

open Filter Metric Real Set Topology
open scoped ComplexConjugate MatrixGroups Matrix

namespace Canon

namespace UpperHalfSpace3

variable (p q r : UpperHalfSpace3)

/-- The mirror image `(Re z, Im z, -t)` of a point in the boundary plane. -/
def reflected : EuclideanSpace ℝ (Fin 3) := !₂[p.base.re, p.base.im, -p.height]

theorem toEuclidean_injective : Function.Injective toEuclidean := fun p q h => by
  ext1
  · exact Complex.ext (congrArg (fun v => v 0) h :) (congrArg (fun v => v 1) h :)
  · exact (congrArg (fun v => v 2) h :)

theorem range_toEuclidean : range toEuclidean = {v | 0 < v 2} := by
  ext v
  refine ⟨fun ⟨p, hp⟩ => hp ▸ p.height_pos, fun hv => ⟨⟨⟨v 0, v 1⟩, v 2, hv⟩, ?_⟩⟩
  ext i
  fin_cases i <;> rfl

theorem sq_dist_toEuclidean : dist p.toEuclidean q.toEuclidean ^ 2 =
    (p.base.re - q.base.re) ^ 2 + (p.base.im - q.base.im) ^ 2 + (p.height - q.height) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, toEuclidean, Real.dist_eq, sq_abs]

theorem sq_dist_reflected : dist p.toEuclidean q.reflected ^ 2 =
    (p.base.re - q.base.re) ^ 2 + (p.base.im - q.base.im) ^ 2 + (p.height + q.height) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, toEuclidean, reflected, Real.dist_eq,
    sq_abs]

theorem dist_reflected_comm : dist p.toEuclidean q.reflected = dist q.toEuclidean p.reflected := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, sq_dist_reflected, sq_dist_reflected]
  ring

theorem dist_self_reflected : dist p.toEuclidean p.reflected = 2 * p.height := by
  rw [← sq_eq_sq₀ dist_nonneg (by linarith [p.height_pos]), sq_dist_reflected]
  ring

/-- The hyperbolic distance. -/
instance : Dist UpperHalfSpace3 := ⟨hyperbolicDist⟩

theorem dist_def : dist p q =
    2 * arsinh (dist p.toEuclidean q.toEuclidean / (2 * √(p.height * q.height))) := rfl

theorem sinh_half_dist : sinh (dist p q / 2) =
    dist p.toEuclidean q.toEuclidean / (2 * √(p.height * q.height)) := by
  rw [dist_def, mul_div_cancel_left₀ (arsinh _) two_ne_zero, sinh_arsinh]

theorem cosh_half_dist : cosh (dist p q / 2) =
    dist p.toEuclidean q.reflected / (2 * √(p.height * q.height)) := by
  have hp := p.height_pos
  have hq := q.height_pos
  rw [← sq_eq_sq₀ (cosh_pos _).le (by positivity), cosh_sq', sinh_half_dist, div_pow, div_pow,
    one_add_div (by positivity), sq_dist_toEuclidean, sq_dist_reflected, mul_pow,
    sq_sqrt (by positivity)]
  ring

theorem cosh_dist : cosh (dist p q) =
    1 + dist p.toEuclidean q.toEuclidean ^ 2 / (2 * p.height * q.height) := by
  have hp := p.height_pos
  have hq := q.height_pos
  rw [dist_def, cosh_two_mul, cosh_sq', add_assoc, ← two_mul, sinh_arsinh, div_pow, mul_pow,
    sq_sqrt (by positivity)]
  field_simp

theorem sinh_half_dist_add_dist : sinh ((dist p q + dist q r) / 2) =
    (dist p.toEuclidean q.toEuclidean * dist r.toEuclidean q.reflected +
        dist q.toEuclidean r.toEuclidean * dist p.toEuclidean q.reflected) /
      (2 * √(p.height * r.height) * dist q.toEuclidean q.reflected) := by
  have hp := p.height_pos
  have hq := q.height_pos
  have hr := r.height_pos
  simp only [add_div _ _ (2 : ℝ), sinh_add, sinh_half_dist, cosh_half_dist,
    dist_self_reflected, dist_reflected_comm q r, sqrt_mul hp.le, sqrt_mul hq.le]
  have hq' : √q.height * √q.height = q.height := mul_self_sqrt hq.le
  field_simp
  rw [sq_sqrt hq.le]
  ring

theorem dist_triangle' : dist p r ≤ dist p q + dist q r := by
  have hp := p.height_pos
  have hq := q.height_pos
  have hr := r.height_pos
  rw [← div_le_div_iff_of_pos_right (zero_lt_two' ℝ), ← sinh_le_sinh, sinh_half_dist,
    sinh_half_dist_add_dist, dist_self_reflected, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist p.toEuclidean q.toEuclidean
    r.toEuclidean q.reflected
  rw [dist_self_reflected] at h
  calc dist p.toEuclidean r.toEuclidean * (2 * √(p.height * r.height) * (2 * q.height))
      = (dist p.toEuclidean r.toEuclidean * (2 * q.height)) * (2 * √(p.height * r.height)) := by
        ring
    _ ≤ _ := by gcongr

/-- An auxiliary metric; its topology is replaced below by the Euclidean one. -/
@[instance_reducible]
def metricSpaceAux : MetricSpace UpperHalfSpace3 where
  dist_self p := by simp [dist_def]
  dist_comm p q := by simp only [dist_def, dist_comm p.toEuclidean, mul_comm p.height]
  dist_triangle := dist_triangle'
  eq_of_dist_eq_zero {p q} h := by
    have hp := p.height_pos
    have hq := q.height_pos
    refine toEuclidean_injective (dist_eq_zero.1 ?_)
    have h' := sinh_half_dist p q
    rw [h, zero_div, sinh_zero, eq_comm, div_eq_zero_iff] at h'
    exact h'.resolve_right (by positivity)

theorem isInducing_toEuclidean : IsInducing toEuclidean := ⟨rfl⟩

theorem continuous_toEuclidean : Continuous toEuclidean := isInducing_toEuclidean.continuous

theorem continuous_height : Continuous height :=
  (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_toEuclidean

theorem sq_dist_toEuclidean_eq : dist p.toEuclidean q.toEuclidean ^ 2 =
    2 * p.height * q.height * (cosh (dist p q) - 1) := by
  have hp := p.height_pos
  have hq := q.height_pos
  rw [cosh_dist]
  field_simp
  ring

theorem height_le : q.height ≤ 2 * p.height * cosh (dist p q) := by
  have hp := p.height_pos
  have hq := q.height_pos
  have h := sq_dist_toEuclidean_eq p q
  rw [sq_dist_toEuclidean] at h
  nlinarith [sq_nonneg (p.base.re - q.base.re), sq_nonneg (p.base.im - q.base.im)]

theorem sq_dist_toEuclidean_le : dist p.toEuclidean q.toEuclidean ^ 2 ≤
    4 * p.height ^ 2 * cosh (dist p q) * (cosh (dist p q) - 1) := by
  rw [sq_dist_toEuclidean_eq]
  have := mul_le_mul_of_nonneg_left (height_le p q)
    (mul_nonneg (mul_nonneg two_pos.le p.height_pos.le) (sub_nonneg.2 (one_le_cosh (dist p q))))
  nlinarith

/-- The hyperbolic metric. Its topology is that of the Euclidean upper half-space. -/
instance : MetricSpace UpperHalfSpace3 :=
  metricSpaceAux.replaceTopology <| by
    refine le_antisymm (continuous_id_iff_le.1 ?_) ?_
    · refine (@continuous_iff_continuous_dist _ _ metricSpaceAux.toPseudoMetricSpace _ _).2 ?_
      have h0 : ∀ x : UpperHalfSpace3 × UpperHalfSpace3, 2 * √(x.1.height * x.2.height) ≠ 0 :=
        fun x => by
          have := x.1.height_pos
          have := x.2.height_pos
          positivity
      apply_rules [Continuous.div, Continuous.mul, continuous_const, Continuous.arsinh,
        Continuous.dist, continuous_toEuclidean.comp, continuous_fst, continuous_snd,
        Real.continuous_sqrt.comp, continuous_height.comp]
    · let := metricSpaceAux
      refine le_of_nhds_le_nhds fun p => ?_
      rw [nhds_induced]
      refine (nhds_basis_ball.le_basis_iff (nhds_basis_ball.comap _)).2 fun R hR => ?_
      have hcont : ContinuousAt (fun d => 4 * p.height ^ 2 * cosh d * (cosh d - 1)) 0 := by
        fun_prop
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont (R ^ 2) (by positivity)
      refine ⟨δ, hδ, fun q hq => ?_⟩
      rw [Metric.mem_ball] at hq
      have hlt : 4 * p.height ^ 2 * cosh (dist p q) * (cosh (dist p q) - 1) < R ^ 2 := by
        have h := hball (x := dist p q) (by simpa [Real.dist_eq, dist_comm p q] using hq)
        simp only [Real.dist_eq, cosh_zero, sub_self, mul_zero, sub_zero] at h
        exact (le_abs_self _).trans_lt h
      have h2 := (sq_dist_toEuclidean_le p q).trans_lt hlt
      rw [mem_preimage, Metric.mem_ball, dist_comm]
      nlinarith [dist_nonneg (x := p.toEuclidean) (y := q.toEuclidean)]

/-- The Hermitian matrix `t⁻¹ • !![|z|² + t², z; conj z, 1]` of the point `(z, t)`. -/
def toHermitian : Matrix (Fin 2) (Fin 2) ℂ :=
  (p.height : ℂ)⁻¹ • !![p.base * conj p.base + (p.height : ℂ) ^ 2, p.base; conj p.base, 1]

theorem toHermitian_injective : Function.Injective toHermitian := fun p q h => by
  have h11 := congrFun₂ h 1 1
  have h01 := congrFun₂ h 0 1
  simp [toHermitian] at h11 h01
  ext1
  · rw [h11] at h01
    simpa [q.height_pos.ne'] using h01
  · exact_mod_cast h11

theorem trace_toHermitian_mul_adjugate :
    (p.toHermitian * q.toHermitian.adjugate).trace = (2 * cosh (dist p q) : ℝ) := by
  have hp : (p.height : ℂ) ≠ 0 := by exact_mod_cast p.height_pos.ne'
  have hq : (q.height : ℂ) ≠ 0 := by exact_mod_cast q.height_pos.ne'
  rw [cosh_dist, sq_dist_toEuclidean]
  simp [toHermitian, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  field_simp
  apply Complex.ext <;> simp [pow_two] <;> ring

theorem toHermitian_poincareExtension (g : SL(2, ℂ)) :
    (p.poincareExtension g).toHermitian =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * p.toHermitian * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have hN : (p.heightFactor g : ℂ) ≠ 0 := by exact_mod_cast (p.heightFactor_pos g).ne'
  have hp : (p.height : ℂ) ≠ 0 := by exact_mod_cast p.height_pos.ne'
  have hN' : (p.heightFactor g : ℂ) = (g 1 0 * p.base + g 1 1) * conj (g 1 0 * p.base + g 1 1) +
      g 1 0 * conj (g 1 0) * (p.height : ℂ) ^ 2 := by
    simp [heightFactor, ← Complex.mul_conj]
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hdet' : conj (g 0 0) * conj (g 1 1) - conj (g 0 1) * conj (g 1 0) = 1 := by
    simpa using congrArg conj hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toHermitian, poincareExtension, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    field_simp <;> (try simp only [hN', map_add, map_mul]) <;>
    grind

instance : MulAction SL(2, ℂ) UpperHalfSpace3 where
  smul g p := p.poincareExtension g
  one_smul p := toHermitian_injective <| by
    show (p.poincareExtension 1).toHermitian = _
    simp [toHermitian_poincareExtension]
  mul_smul g h p := toHermitian_injective <| by
    show (p.poincareExtension (g * h)).toHermitian =
      ((p.poincareExtension h).poincareExtension g).toHermitian
    simp [toHermitian_poincareExtension, Matrix.mul_assoc]

theorem smul_def (g : SL(2, ℂ)) : g • p = p.poincareExtension g := rfl

theorem toHermitian_smul (g : SL(2, ℂ)) : (g • p).toHermitian =
    (g : Matrix (Fin 2) (Fin 2) ℂ) * p.toHermitian * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  p.toHermitian_poincareExtension g

/-- Poincaré extensions are isometries. -/
instance : IsIsometricSMul SL(2, ℂ) UpperHalfSpace3 :=
  ⟨fun g => Isometry.of_dist_eq fun p q => by
    refine cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
    have h := trace_toHermitian_mul_adjugate (g • p) (g • q)
    rw [toHermitian_smul, toHermitian_smul] at h
    set G : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) with hG
    have h1 : Gᴴ * Gᴴ.adjugate = 1 := by
      rw [Matrix.mul_adjugate, Matrix.det_conjTranspose, g.det_coe, star_one, one_smul]
    have h2 : G.adjugate * G = 1 := by
      rw [Matrix.adjugate_mul, g.det_coe, one_smul]
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib] at h
    have h3 : (G * p.toHermitian * Gᴴ * (Gᴴ.adjugate * (q.toHermitian.adjugate * G.adjugate))).trace
        = (p.toHermitian * q.toHermitian.adjugate).trace := by
      calc _ = (G * (p.toHermitian * (Gᴴ * Gᴴ.adjugate) * q.toHermitian.adjugate *
            G.adjugate)).trace := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [h1, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [h3, trace_toHermitian_mul_adjugate, Complex.ofReal_inj] at h
    linarith⟩

/-- The group of isometries acts on hyperbolic space by evaluation. -/
instance : MulAction (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) UpperHalfSpace3 where
  smul e p := e p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : IsIsometricSMul (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) UpperHalfSpace3 :=
  ⟨fun e => e.isometry⟩

end UpperHalfSpace3

end Canon
