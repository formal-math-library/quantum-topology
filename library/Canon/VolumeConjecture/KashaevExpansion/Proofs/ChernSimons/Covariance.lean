/-
Covariance of densities under Möbius transformations of hyperbolic space.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Lemmas.Hyperbolic.MoebiusDerivative
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.InvariantIntegral
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Covariance of densities

The differential of a Möbius transformation has determinant `(t' / t)³`, so the function of the
density of a 3-form against the hyperbolic volume is moved by the transformation as a function.
The Chern–Simons density is moved in the same way and does not see a constant matrix on the left,
so for a gauge it is a function invariant under the group.

## Main results

* `VolumeConjecture.Expansion.det_fderiv_moebius`
* `VolumeConjecture.Expansion.apply_fderiv_moebius`
* `VolumeConjecture.Expansion.hyperbolicDensity_chernSimonsDensity_moebius`
* `VolumeConjecture.Expansion.hyperbolicDensity_chernSimonsDensity_smul`
-/

noncomputable section

open Filter Topology Matrix
open scoped MatrixGroups

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (tangentBasis)

/-- The basis of the coordinates `(x, y, t)`. -/
def coordinateBasis : Module.Basis (Fin 3) ℝ (ℂ × ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun v => ![v.1.re, v.1.im, v.2]
      invFun := fun f => (⟨f 0, f 1⟩, f 2)
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp
      left_inv := fun v => by simp
      right_inv := fun f => by ext i; fin_cases i <;> rfl }

/-- The coordinates of a tangent vector. -/
theorem coordinateBasis_repr (v : ℂ × ℝ) (i : Fin 3) :
    coordinateBasis.repr v i = ![v.1.re, v.1.im, v.2] i := by
  simp [coordinateBasis]

/-- The basis consists of the coordinate vectors. -/
theorem coe_coordinateBasis : ⇑coordinateBasis = tangentBasis := by
  funext i
  refine coordinateBasis.repr.injective (Finsupp.ext fun j => ?_)
  rw [Module.Basis.repr_self, coordinateBasis_repr]
  fin_cases i <;> fin_cases j <;> simp [tangentBasis]

/-- The differential of a Möbius transformation has determinant `(t' / t)³`. -/
theorem det_fderiv_moebius (a : SL(2, ℂ)) (p : UpperHalfSpace) :
    (fderiv ℝ (coordinateMap (moebius a)) (coords p)).det = ((moebius a p).t / p.t) ^ 3 := by
  set D := fderiv ℝ (coordinateMap (moebius a)) (coords p) with hD
  set M := LinearMap.toMatrix coordinateBasis coordinateBasis (D : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) with hM
  set s := (moebius a p).t / p.t with hs
  have hs0 : 0 < s := div_pos (moebius a p).t_pos p.t_pos
  have hdet : D.det = M.det := by rw [hM, LinearMap.det_toMatrix]
  have hgram : Mᵀ * M = s ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    have h := inner_fderiv_coordinateMap (moebius a) p (tangentBasis i) (tangentBasis j)
    rw [← hD] at h
    have ht : p.t ≠ 0 := p.t_pos.ne'
    simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      coordinateBasis_repr, coe_coordinateBasis, ContinuousLinearMap.coe_coe,
      Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, hs, div_pow]
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 ht)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at h ⊢
    rw [show (tangentBasis i).1.re * (tangentBasis j).1.re +
        (tangentBasis i).1.im * (tangentBasis j).1.im + (tangentBasis i).2 * (tangentBasis j).2 =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j by
      fin_cases i <;> fin_cases j <;> simp [tangentBasis]] at h
    linear_combination h
  have hsq : D.det ^ 2 = (s ^ 3) ^ 2 := by
    have := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one] at this
    rw [hdet, sq, this]
    simp only [Fintype.card_fin, mul_one]
    ring
  exact (pow_left_inj₀ (det_fderiv_moebius_pos a p).le (by positivity) two_ne_zero).1 hsq

/-- A 3-form on the images of the coordinate vectors under the differential of a Möbius
transformation. -/
theorem apply_fderiv_moebius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : (ℂ × ℝ) [⋀^Fin 3]→L[ℝ] E) (a : SL(2, ℂ)) (p : UpperHalfSpace) :
    ω (fun i => fderiv ℝ (coordinateMap (moebius a)) (coords p) (tangentBasis i)) =
      ((moebius a p).t / p.t) ^ 3 • ω tangentBasis := by
  set D := fderiv ℝ (coordinateMap (moebius a)) (coords p) with hD
  have htop : ω.toAlternatingMap = coordinateBasis.det.smulRight (ω coordinateBasis) := by
    refine coordinateBasis.ext_alternating fun v hv => ?_
    set σ := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    show ω.toAlternatingMap (coordinateBasis ∘ σ) =
      coordinateBasis.det.smulRight (ω coordinateBasis) (coordinateBasis ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [Module.Basis.det_self]
  have h := congrArg (fun f : (ℂ × ℝ) [⋀^Fin 3]→ₗ[ℝ] E => f fun i => D (coordinateBasis i)) htop
  simp only [AlternatingMap.smulRight_apply, coe_coordinateBasis] at h
  refine h.trans ?_
  congr 1
  rw [← coe_coordinateBasis,
    show (fun i => D (coordinateBasis i)) = (D : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) ∘ coordinateBasis from rfl,
    Module.Basis.det_comp, Module.Basis.det_self, mul_one, ← det_fderiv_moebius a p, hD]

/-- The trace of `A₀ (A₁ A₂ - A₂ A₁)` is alternating: linear combinations multiply it by the
determinant. -/
theorem trace_mul_commutator_linearCombination (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (c : Matrix (Fin 3) (Fin 3) ℂ) :
    ((∑ i, c i 0 • A i) * ((∑ i, c i 1 • A i) * (∑ i, c i 2 • A i) -
        (∑ i, c i 2 • A i) * (∑ i, c i 1 • A i))).trace =
      c.det * (A 0 * (A 1 * A 2 - A 2 * A 1)).trace := by
  simp only [Fin.sum_univ_three, Matrix.det_fin_three, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Multiplication by a matrix on the left, on the entries of gauges. -/
def mulLeftEntries (A : SL(2, ℂ)) : (Fin 2 → Fin 2 → ℂ) ≃L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X => Matrix.of.symm ((A : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.of X)
      map_add' := fun X Y => mul_add _ (Matrix.of X) (Matrix.of Y)
      map_smul' := fun r X => mul_smul_comm r (A : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.of X)
      invFun := fun X =>
        Matrix.of.symm (((A⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.of X)
      left_inv := fun X => by
        simp only [Equiv.apply_symm_apply, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
          inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul, Equiv.symm_apply_apply]
      right_inv := fun X => by
        simp only [Equiv.apply_symm_apply, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
          mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul, Equiv.symm_apply_apply] }

/-- The entries at the coordinates of a point are those of the value at it. -/
theorem gaugeEntries_coords (g : UpperHalfSpace → SL(2, ℂ)) (q : UpperHalfSpace) :
    gaugeEntries g (coords q) = fun i j => g q i j :=
  dif_pos q.t_pos

/-- Multiplication on the left, on entries, is multiplication of matrices. -/
theorem of_mulLeftEntries (c : SL(2, ℂ)) (m : Fin 2 → Fin 2 → ℂ) :
    Matrix.of (mulLeftEntries c m) = (c : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.of m :=
  rfl

/-- The entries and their derivative for a map that is moved by an isometry, up to a constant
matrix on the left. -/
theorem gaugeEntries_mul_comp {g h : UpperHalfSpace → SL(2, ℂ)}
    (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (c : SL(2, ℂ)) {p : UpperHalfSpace}
    (hg : DifferentiableAt ℝ (gaugeEntries g) (coords (f p)))
    (heq : ∀ᶠ q in 𝓝 p, h q = c * g (f q)) :
    gaugeEntries h (coords p) = mulLeftEntries c (gaugeEntries g (coords (f p))) ∧
      ∀ v, fderiv ℝ (gaugeEntries h) (coords p) v = mulLeftEntries c
        (fderiv ℝ (gaugeEntries g) (coords (f p)) (fderiv ℝ (coordinateMap f) (coords p) v)) := by
  have hev : gaugeEntries h =ᶠ[𝓝 (coords p)]
      fun y => mulLeftEntries c (gaugeEntries g (coordinateMap f y)) := by
    rw [EventuallyEq, ← isOpenEmbedding_coords.map_nhds_eq p, eventually_map]
    filter_upwards [heq] with q hq'
    funext i j
    rw [coordinateMap_coords, gaugeEntries_coords, gaugeEntries_coords, hq',
      ← Matrix.of_apply (mulLeftEntries c _), of_mulLeftEntries]
    simp [Matrix.mul_apply]
  have hd : HasFDerivAt (gaugeEntries g ∘ coordinateMap f)
      ((fderiv ℝ (gaugeEntries g) (coords (f p))).comp
        (fderiv ℝ (coordinateMap f) (coords p))) (coords p) := by
    refine HasFDerivAt.comp (coords p) ?_ (differentiableAt_coordinateMap f p).hasFDerivAt
    rw [coordinateMap_coords]
    exact hg.hasFDerivAt
  have hd' := (mulLeftEntries c).hasFDerivAt.comp (coords p) hd
  refine ⟨?_, fun v => ?_⟩
  · rw [hev.self_of_nhds]
    simp only [coordinateMap_coords]
  · rw [(hd'.congr_of_eventuallyEq hev).fderiv]
    rfl

/-- Entries that are, with their derivative along a linear map, those of another map up to a
constant matrix on the left give the density times the determinant of the linear map. -/
theorem chernSimonsDensity_eq_det_mul {g h : UpperHalfSpace → SL(2, ℂ)} (c : SL(2, ℂ))
    {x x' : ℂ × ℝ} (Q : ℂ × ℝ →L[ℝ] ℂ × ℝ)
    (hval : gaugeEntries h x = mulLeftEntries c (gaugeEntries g x'))
    (hder : ∀ v, fderiv ℝ (gaugeEntries h) x v =
      mulLeftEntries c (fderiv ℝ (gaugeEntries g) x' (Q v))) :
    chernSimonsDensity h x = Q.det * chernSimonsDensity g x' := by
  set G := gaugeEntries g x'
  set G' := fderiv ℝ (gaugeEntries g) x'
  set A : ℂ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun v => (Matrix.of G)⁻¹ * Matrix.of (G' v)
  have hA : ∀ v, (Matrix.of (gaugeEntries h x))⁻¹ *
      Matrix.of (fderiv ℝ (gaugeEntries h) x v) = A (Q v) := by
    intro v
    rw [hder v, hval, of_mulLeftEntries, of_mulLeftEntries, Matrix.mul_inv_rev, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left]
    rw [Matrix.SpecialLinearGroup.det_coe]
    exact isUnit_one
  set m := LinearMap.toMatrix coordinateBasis coordinateBasis (Q : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) with hm
  have hlin : ∀ j, A (Q (tangentBasis j)) = ∑ i, (m i j : ℂ) • A (tangentBasis i) := by
    intro j
    conv_lhs => rw [← coordinateBasis.sum_repr (Q (tangentBasis j))]
    simp only [A, map_sum, map_smul, coe_coordinateBasis]
    rw [show Matrix.of (∑ i, coordinateBasis.repr (Q (tangentBasis j)) i • G' (tangentBasis i)) =
        ∑ i, (m i j : ℂ) • Matrix.of (G' (tangentBasis i)) by
      ext k l
      simp [Matrix.sum_apply, hm, LinearMap.toMatrix_apply, coe_coordinateBasis,
        Complex.real_smul]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext k l
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    ring
  have hdet : (Matrix.det fun i j => (m i j : ℂ)) = (Q.det : ℝ) := by
    rw [show Q.det = m.det by rw [hm, LinearMap.det_toMatrix]]
    exact (RingHom.map_det Complex.ofRealHom m).symm
  rw [chernSimonsDensity, chernSimonsDensity, ← hdet]
  simp only [hA]
  show -(1 / 2) * (A (Q (tangentBasis 0)) * (A (Q (tangentBasis 1)) * A (Q (tangentBasis 2)) -
      A (Q (tangentBasis 2)) * A (Q (tangentBasis 1)))).trace =
    _ * (-(1 / 2) * (A (tangentBasis 0) * (A (tangentBasis 1) * A (tangentBasis 2) -
      A (tangentBasis 2) * A (tangentBasis 1))).trace)
  rw [hlin, hlin, hlin, trace_mul_commutator_linearCombination (fun i => A (tangentBasis i))
    fun i j => (m i j : ℂ)]
  ring

/-- The Chern–Simons density is moved by Möbius transformations as a function and does not see a
constant matrix on the left. -/
theorem hyperbolicDensity_chernSimonsDensity_moebius {g h : UpperHalfSpace → SL(2, ℂ)}
    (a c : SL(2, ℂ)) {p : UpperHalfSpace}
    (hg : DifferentiableAt ℝ (gaugeEntries g) (coords (moebius a p)))
    (heq : ∀ᶠ q in 𝓝 p, h q = c * g (moebius a q)) :
    hyperbolicDensity (chernSimonsDensity h) p =
      hyperbolicDensity (chernSimonsDensity g) (moebius a p) := by
  obtain ⟨hval, hder⟩ := gaugeEntries_mul_comp (moebius a) c hg heq
  have key := chernSimonsDensity_eq_det_mul c _ hval hder
  rw [det_fderiv_moebius] at key
  have ht : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
  rw [hyperbolicDensity, hyperbolicDensity, key, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp

/-- A map whose entries are continuous on the half-space is continuous. -/
theorem continuous_of_gaugeEntries {g : UpperHalfSpace → SL(2, ℂ)}
    (hg : ContinuousOn (gaugeEntries g) {x | 0 < x.2}) : Continuous g := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) fun q => (g q).2
  have := ((continuousOn_pi.1 (continuousOn_pi.1 hg i) j).comp_continuous
    continuous_coords fun q => q.t_pos)
  refine this.congr fun q => ?_
  simp [gaugeEntries_coords]

/-- Near every point an element of the group of a gauge is given by one matrix, on the gauge
itself. -/
theorem exists_moebius_eventually_eq {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g) (γ : S.Γ) (p : UpperHalfSpace) :
    ∃ a : SL(2, ℂ), moebius a = γ ∧ ∀ᶠ q in 𝓝 p, g q = a⁻¹ * g (moebius a q) := by
  obtain ⟨hsm, heq, -⟩ := hg
  set a := g (γ • p) * (g p)⁻¹ with ha
  have hγ : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) = moebius a := by
    rw [ha, map_mul, map_inv]
    show _ = moebius (g ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) * _
    rw [heq γ γ.2 p, mul_inv_cancel_right]
  refine ⟨a, hγ.symm, ?_⟩
  have hc := continuous_of_gaugeEntries hsm.continuousOn
  have hcγ : Continuous fun q => g (moebius a q) := hc.comp (moebius a).continuous
  have hp : g (moebius a p) = a * g p := by
    rw [ha, inv_mul_cancel_right, ← ha, ← hγ]
    rfl
  have hne : ∀ᶠ q in 𝓝 p, g (moebius a q) ≠ -(a * g q) := by
    refine (isOpen_ne_fun hcγ ((continuous_specialLinearGroup_neg).comp
      (continuous_const.mul hc))).mem_nhds ?_
    show g (moebius a p) ≠ -(a * g p)
    rw [hp]
    exact ne_neg_self _
  filter_upwards [hne] with q hq
  have h1 := heq γ γ.2 q
  rw [hγ, ← map_mul] at h1
  rw [(eq_or_eq_neg_of_moebius_eq h1).resolve_right hq, inv_mul_cancel_left]

/-- The Chern–Simons density of a gauge is invariant under the group of the structure. -/
theorem hyperbolicDensity_chernSimonsDensity_smul {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g) (γ : S.Γ)
    (p : UpperHalfSpace) :
    hyperbolicDensity (chernSimonsDensity g) (γ • p) =
      hyperbolicDensity (chernSimonsDensity g) p := by
  obtain ⟨a, hγ, hev⟩ := exists_moebius_eventually_eq hg γ p
  rw [show γ • p = moebius a p by rw [hγ]; rfl]
  exact (hyperbolicDensity_chernSimonsDensity_moebius a a⁻¹
    ((hg.1.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds
      (show 0 < (coords (moebius a p)).2 from (moebius a p).t_pos))).differentiableAt (by simp))
    hev).symm

end VolumeConjecture.Expansion

end
