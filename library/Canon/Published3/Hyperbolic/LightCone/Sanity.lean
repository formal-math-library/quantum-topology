/-
Tests for the light cone, the vectors of horoballs and the invariant sets of the convex hull
construction.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.HoroballLightCone
import Canon.Published3.Hyperbolic.HyperboloidModel.Sanity
import Canon.Published3.Hyperbolic.LorentzAction.Sanity
import Canon.Published3.Hyperbolic.LightCone

/-!
# Tests for `Canon.Published3.Hyperbolic.LightCone`

* Rays of the light cone and points at infinity determine each other, on the unit sphere and on the
  Riemann sphere; the ray of a point of the upper half-space that sinks to the boundary tends to
  that of its limit.
* The vector of a horoball lies over its centre and describes the horoball and the horosphere; every
  vector of the light cone belongs to a horoball, isometries carry vectors to vectors, and the
  vectors of disjoint horoballs have product at most `-2`.
* The vectors of a system of horoballs at the cusps are a discrete invariant set, and the cells of
  the canonical decomposition are the faces of its convex hull.
* The vectors of the orbit of a point are a discrete invariant set on the hyperboloid, and describe
  the Dirichlet domain of the point.
-/

namespace Published3.LightConeSanity

open Complex ComplexConjugate Matrix Hyperboloid HyperboloidModel Filter
open HyperboloidModelSanity LorentzActionSanity
open scoped MatrixGroups OnePoint Topology

/-- Example. The vector `(5, 3, 4)` lies on the light cone of `ℝ³`. -/
theorem mem_lightCone_two : ![5, 3, 4] ∈ lightCone 2 := by
  refine ⟨?_, by simp⟩
  simp [minkowskiForm, Fin.sum_univ_two]
  norm_num

/-- Non-example. Neither the zero vector, nor a vector of hyperbolic space, nor a null vector that
points to the past lies on the light cone. -/
theorem notMem_lightCone :
    (0 : Fin 4 → ℝ) ∉ lightCone 3 ∧ ![1, 0, 0, 0] ∉ lightCone 3 ∧ ![-1, 0, 0, 1] ∉ lightCone 3 := by
  simp [lightCone, minkowskiForm_four]

/-- Property. The point of the sphere below `(1, ξ)` is `ξ`. -/
theorem spherePoint_sphereVector {n : ℕ} (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    spherePoint (sphereVector ξ) = ξ := by
  ext i
  simp [spherePoint, sphereVector]

/-- Property. A null vector is the multiple by its first coordinate of the vector over its point of
the sphere, so points of the sphere are rays of the light cone. -/
theorem smul_sphereVector_spherePoint {n : ℕ} (v : lightCone n) :
    v.1 0 • (sphereVector (spherePoint v)).1 = v.1 := by
  have h : v.1 0 ≠ 0 := v.2.2.ne'
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [sphereVector]
  · simp [sphereVector, spherePoint, mul_div_cancel₀ _ h]

/-- Value. The null vector `(5, 3, 4)` lies over the point `(3/5, 4/5)` of the circle. -/
theorem spherePoint_two :
    (spherePoint ⟨![5, 3, 4], mem_lightCone_two⟩).1 = !₂[3 / 5, 4 / 5] := by
  ext i
  fin_cases i <;> simp [spherePoint]

/-- Property. The Hermitian matrix of the vector over a point of the Riemann sphere is the null
matrix that the library attaches to the point elsewhere. -/
theorem hermitian_idealVector (p : OnePoint ℂ) :
    (hermitian (idealVector p).1).1 = Hyperbolic.idealPointMatrix p := by
  induction p using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [hermitian, idealVector, Hyperbolic.idealPointMatrix] <;> ring

/-- Property. The point of the Riemann sphere on the ray of the vector over `p` is `p`. -/
theorem idealPoint_idealVector (p : OnePoint ℂ) : idealPoint (idealVector p) = p := by
  induction p using OnePoint.rec with
  | infty => simp [idealPoint, idealVector]
  | coe z =>
    have h : (normSq z + 1) / 2 - (normSq z - 1) / 2 = 1 := by ring
    have h' : (normSq z + 1) / 2 ≠ (normSq z - 1) / 2 := fun e => by simp [e] at h
    simp [idealPoint, idealVector, h, h']

/-- Value. The null vector `(3, 2, 1, 2)` lies over the complex number `2 + i`. -/
theorem idealPoint_value (h : ![3, 2, 1, 2] ∈ lightCone 3) :
    idealPoint ⟨![3, 2, 1, 2], h⟩ = ((⟨2, 1⟩ : ℂ) : OnePoint ℂ) := by
  simp [idealPoint]
  norm_num

/-- Property. Every null vector is a positive multiple of the vector over its point of the Riemann
sphere. -/
theorem exists_smul_idealVector (v : lightCone 3) :
    ∃ c : ℝ, 0 < c ∧ c • (idealVector (idealPoint v)).1 = v.1 := by
  obtain ⟨v, hv, h0⟩ := v
  rw [minkowskiForm_four] at hv
  by_cases h : v 0 = v 3
  · have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    refine ⟨2 * v 0, by positivity, ?_⟩
    rw [idealPoint, if_pos h]
    ext i
    fin_cases i <;> simp [idealVector, h1, h2, ← h] <;> ring
  · have hd : 0 < v 0 - v 3 := by
      refine lt_of_le_of_ne ?_ (sub_ne_zero.2 h).symm
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    refine ⟨v 0 - v 3, hd, ?_⟩
    rw [idealPoint, if_neg h]
    ext i
    fin_cases i <;> simp [idealVector, normSq_apply] <;> field_simp <;> nlinarith

/-- Property. On the unit sphere the point `p` of the Riemann sphere is the one by which the library
places it in the projective model elsewhere. -/
theorem spherePoint_idealVector (p : OnePoint ℂ) :
    (spherePoint (idealVector p)).1 = WithLp.toLp 2 (Hyperbolic.kleinPoint p) := by
  induction p using OnePoint.rec with
  | infty =>
    ext i
    fin_cases i <;>
      simp [spherePoint, idealVector, Hyperbolic.kleinPoint, Hyperbolic.idealPointMatrix]
  | coe z =>
    have h : normSq z + 1 ≠ 0 := by nlinarith [normSq_nonneg z]
    ext i
    fin_cases i <;>
      simp [spherePoint, idealVector, Hyperbolic.kleinPoint, Hyperbolic.idealPointMatrix] <;>
      field_simp

/-- Property. When a point of the upper half-space over `z` sinks to the plane at infinity, the ray
of its vector tends to the ray of the vector over `z`. -/
theorem tendsto_smul_ofHalfSpace (z : ℂ) :
    Tendsto (fun t : {t : ℝ // 0 < t} => t.1 • (ofHalfSpace (.mk z t.1 t.2)).1)
      (comap Subtype.val (𝓝 0)) (𝓝 (idealVector (z : OnePoint ℂ)).1) := by
  have h : (fun t : {t : ℝ // 0 < t} => t.1 • (ofHalfSpace (.mk z t.1 t.2)).1) =
      (fun t : ℝ => ![(normSq z + t ^ 2 + 1) / 2, z.re, z.im, (normSq z + t ^ 2 - 1) / 2]) ∘
        Subtype.val := by
    ext t i
    have ht : t.1 ≠ 0 := t.2.ne'
    fin_cases i <;> simp [ofHalfSpace] <;> field_simp
  rw [h]
  refine Tendsto.comp ?_ tendsto_comap
  have hc : Continuous fun t : ℝ =>
      ![(normSq z + t ^ 2 + 1) / 2, z.re, z.im, (normSq z + t ^ 2 - 1) / 2] := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  simpa [idealVector] using hc.tendsto 0

/-- Value. The horosphere of height one about `∞` has the vector `(1, 0, 0, 1)`, and those of
diameter one at `0` and at `1` have the vectors `(1, 0, 0, -1)` and `(2, 2, 0, 0)`. -/
theorem horoballVector_values :
    horoballVector 1 = ![1, 0, 0, 1] ∧
      horoballVector Hyperbolic.invertCoordinate = ![1, 0, 0, -1] ∧
      horoballVector ⟨!![1, 0; 1, 1], by simp⟩ = ![2, 2, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [horoballVector, Hyperbolic.invertCoordinate]

/-- Value. The horosphere of diameter one at `2 + i` has the vector `(6, 4, 2, 4)`. -/
theorem horoballVector_coordinates :
    horoballVector ⟨!![2 + I, -1; 1, 0], by simp⟩ 0 = 6 ∧
      horoballVector ⟨!![2 + I, -1; 1, 0], by simp⟩ 1 = 4 ∧
      horoballVector ⟨!![2 + I, -1; 1, 0], by simp⟩ 2 = 2 ∧
      horoballVector ⟨!![2 + I, -1; 1, 0], by simp⟩ 3 = 4 := by
  simp [horoballVector, normSq_apply]
  norm_num

/-- Property. The Hermitian matrix of the vector of a horoball is twice the matrix that the library
attaches to the horoball in the canonical decomposition. -/
theorem hermitian_horoballVector (g : SL(2, ℂ)) :
    (hermitian (horoballVector g)).1 = (2 : ℝ) • Hyperbolic.lightConePoint g := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hermitian, horoballVector, Hyperbolic.lightConePoint, Matrix.mul_apply, normSq_apply] <;>
    ring

/-- Property. The isometry of a matrix `g` of `SL(2, ℂ)` carries the vector of a horoball to the
vector of its image. -/
theorem lorentzAction_horoballVector (g h : SL(2, ℂ)) :
    (lorentzAction (Hyperbolic.moebius g)).1.1 *ᵥ horoballVector h = horoballVector (g * h) := by
  refine hermitian.injective (Subtype.ext ?_)
  rw [hermitian_lorentzAction_moebius, hermitian_horoballVector, hermitian_horoballVector]
  simp [Hyperbolic.lightConePoint, Matrix.mul_assoc]

/-- Property. In its coordinate the points of a horoball have with its vector the product minus the
reciprocal of their height. -/
theorem minkowskiForm_horoballVector (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    minkowskiForm (ofHalfSpace (g • p)).1 (horoballVector g) = -(1 / p.t) := by
  have h : horoballVector g = (lorentzAction (Hyperbolic.moebius g)).1.1 *ᵥ ![1, 0, 0, 1] := by
    rw [← horoballVector_values.1, lorentzAction_horoballVector, mul_one]
  have h' : (ofHalfSpace (g • p)).1 =
      (lorentzAction (Hyperbolic.moebius g)).1.1 *ᵥ (ofHalfSpace p).1 :=
    (lorentzAction_mulVec (Hyperbolic.moebius g) p).symm
  have ht := p.t_pos.ne'
  rw [h, h', (lorentzAction (Hyperbolic.moebius g)).2.1, minkowskiForm_four]
  simp [ofHalfSpace]
  field_simp
  ring

/-- Property. The horosphere that bounds a horoball consists of the points `w` with `⟨w, u⟩ = -1`
for its vector `u`, and the open horoball of those with `⟨w, u⟩ > -1`. -/
theorem mem_horosphere_iff (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    (p ∈ Hyperbolic.horosphere g ↔ minkowskiForm (ofHalfSpace p).1 (horoballVector g) = -1) ∧
      (p ∈ Hyperbolic.horoball g ↔ -1 < minkowskiForm (ofHalfSpace p).1 (horoballVector g)) := by
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨g⁻¹ • p, smul_inv_smul g p⟩
  have hq := q.t_pos
  rw [minkowskiForm_horoballVector, neg_inj, neg_lt_neg_iff, div_eq_one_iff_eq hq.ne',
    div_lt_one hq]
  constructor
  · exact ⟨fun ⟨r, h, e⟩ => smul_left_cancel g e ▸ h.symm, fun h => ⟨q, h.symm, rfl⟩⟩
  · exact ⟨fun ⟨r, h, e⟩ => smul_left_cancel g e ▸ h, fun h => ⟨q, h, rfl⟩⟩

/-- Property. The vectors of horoballs lie on the light cone, over the centres of the horoballs. -/
theorem idealPoint_horoballVector (g : SL(2, ℂ)) :
    ∃ h : horoballVector g ∈ lightCone 3,
      idealPoint ⟨horoballVector g, h⟩ = Hyperbolic.moebiusAtInfinity g ∞ := by
  have hd := Hyperbolic.HalfSpaceAux.det_entries g
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [minkowskiForm_four]
    simp [horoballVector, normSq_apply]
    ring
  · have h : g 0 0 ≠ 0 ∨ g 1 0 ≠ 0 := by
      by_contra! h
      simp [h] at hd
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (normSq_pos.2 h) (normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.2 h)
  · by_cases h : g 1 0 = 0
    · simp [idealPoint, horoballVector, Hyperbolic.moebiusAtInfinity, OnePoint.smul_infty_eq_ite, h]
    · have hn := (normSq_pos.2 h).ne'
      have e : normSq (g 0 0) + normSq (g 1 0) ≠ normSq (g 0 0) - normSq (g 1 0) := fun e => hn
        (by linarith)
      have hn' : normSq (g 1 0) + normSq (g 1 0) ≠ 0 := fun e => hn (by linarith)
      simp [idealPoint, horoballVector, Hyperbolic.moebiusAtInfinity, OnePoint.smul_infty_eq_ite, h,
        e]
      apply Complex.ext <;> simp only [div_re, div_im] <;> field_simp <;> ring

/-- Property. Every vector of the light cone is the vector of a horoball. -/
theorem exists_horoballVector_eq (v : lightCone 3) : ∃ g, horoballVector g = v.1 := by
  obtain ⟨v, hv, h0⟩ := v
  rw [minkowskiForm_four] at hv
  by_cases h : v 0 + v 3 = 0
  · have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have hs : (√(v 0) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h0).ne'
    refine ⟨⟨!![0, -(√(v 0) : ℂ)⁻¹; √(v 0), 0], by simp [hs]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [horoballVector, h1, h2, Real.mul_self_sqrt h0.le]
    linarith
  · have hd : 0 < v 0 + v 3 := by
      refine lt_of_le_of_ne ?_ (Ne.symm h)
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    obtain ⟨s, hs, hq⟩ : ∃ s : ℝ, s ≠ 0 ∧ s * s = (v 0 + v 3) / 2 :=
      ⟨_, (Real.sqrt_pos.2 (half_pos hd)).ne', Real.mul_self_sqrt (half_pos hd).le⟩
    refine ⟨⟨!![(s : ℂ), 0; ⟨v 1 / (2 * s), -(v 2 / (2 * s))⟩, (s : ℂ)⁻¹], by
      rw [det_fin_two_of, zero_mul, sub_zero, mul_inv_cancel₀ (by exact_mod_cast hs)]⟩, ?_⟩
    have h3 : v 3 = 2 * (s * s) - v 0 := by linarith
    rw [h3] at hv
    ext i
    fin_cases i <;> simp [horoballVector, normSq_apply, h3] <;> field_simp <;> nlinarith

/-- Property. The isometry `f` carries the vector of a horoball to the vector of its image, also if
`f` reverses the orientation. -/
theorem lorentzAction_horoballVector_of_image
    {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {g h : SL(2, ℂ)}
    (e : f '' Hyperbolic.horoball g = Hyperbolic.horoball h) :
    (lorentzAction f).1.1 *ᵥ horoballVector g = horoballVector h := by
  have hf : ∀ p, minkowskiForm (ofHalfSpace (f p)).1 ((lorentzAction f).1.1 *ᵥ horoballVector g) =
      minkowskiForm (ofHalfSpace p).1 (horoballVector g) := fun p => by
    rw [← lorentzAction_mulVec, (lorentzAction f).2.1]
  have hneg : ∀ p, minkowskiForm (ofHalfSpace p).1 (horoballVector g) < 0 := fun p => by
    rw [← smul_inv_smul g p, minkowskiForm_horoballVector]
    have := (g⁻¹ • p).t_pos
    exact neg_neg_of_pos (by positivity)
  have hmem : (lorentzAction f).1.1 *ᵥ horoballVector g ∈ lightCone 3 := by
    refine ⟨((lorentzAction f).2.1 _ _).trans (idealPoint_horoballVector g).1.1, ?_⟩
    have h1 := hf (f.symm (.mk 0 1 one_pos))
    have h2 := hneg (f.symm (.mk 0 1 one_pos))
    rw [f.apply_symm_apply, ofHalfSpace_base, minkowskiForm_four] at h1
    rw [← h1] at h2
    simpa using h2
  obtain ⟨k, hk⟩ := exists_horoballVector_eq ⟨_, hmem⟩
  have e' : Hyperbolic.horoball k = Hyperbolic.horoball h := by
    rw [← e]
    ext p
    rw [(mem_horosphere_iff k p).2, hk, ← f.apply_symm_apply p, hf, ← (mem_horosphere_iff g _).2]
    exact ⟨fun hp => ⟨_, hp, rfl⟩, fun ⟨q, hq, hqp⟩ => f.injective hqp ▸ hq⟩
  refine hk.symm.trans (hermitian.injective (Subtype.ext ?_))
  rw [hermitian_horoballVector, hermitian_horoballVector,
    Hyperbolic.lightConePoint_eq_of_horoball_eq e']

/-- The product of the vector of a point with that of a horoball. -/
theorem minkowskiForm_ofHalfSpace_horoballVector (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    minkowskiForm (ofHalfSpace p).1 (horoballVector g) =
      -((normSq (g 0 0 - g 1 0 * p.z) + normSq (g 1 0) * p.t ^ 2) / p.t) := by
  have ht := p.t_pos.ne'
  rw [minkowskiForm_four]
  simp [ofHalfSpace, horoballVector, normSq_apply]
  field_simp
  ring

/-- Property. The vectors `u` and `v` of disjoint horoballs have `⟨u, v⟩ ≤ -2`. -/
theorem minkowskiForm_horoballVector_le {g h : SL(2, ℂ)}
    (hd : Disjoint (Hyperbolic.horoball g) (Hyperbolic.horoball h)) :
    minkowskiForm (horoballVector g) (horoballVector h) ≤ -2 := by
  obtain ⟨k, rfl⟩ : ∃ k, h = g * k := ⟨g⁻¹ * h, (mul_inv_cancel_left g h).symm⟩
  have e : minkowskiForm (horoballVector g) (horoballVector (g * k)) = -(2 * normSq (k 1 0)) := by
    rw [← lorentzAction_horoballVector, ← mul_one g, ← lorentzAction_horoballVector, mul_one,
      (lorentzAction (Hyperbolic.moebius g)).2.1, horoballVector_values.1, minkowskiForm_four]
    simp [horoballVector]
    ring
  have hk : ∀ p : Hyperbolic.UpperHalfSpace, 1 < p.t →
      p.t ≤ normSq (k 0 0 - k 1 0 * p.z) + normSq (k 1 0) * p.t ^ 2 := fun p ht => by
    have h1 : p ∉ Hyperbolic.horoball k := fun ⟨q, hq, hp⟩ =>
      Set.disjoint_left.1 hd (⟨p, ht, rfl⟩ : g • p ∈ Hyperbolic.horoball g)
        ⟨q, hq, by rw [← hp]; exact mul_smul g k q⟩
    rwa [(mem_horosphere_iff k p).2, minkowskiForm_ofHalfSpace_horoballVector, neg_lt_neg_iff,
      div_lt_one p.t_pos, not_lt] at h1
  rw [e]
  by_contra! hlt
  by_cases h0 : k 1 0 = 0
  · have hn := normSq_nonneg (k 0 0)
    have h1 := hk (.mk 0 (2 + normSq (k 0 0)) (by positivity)) (by simp; linarith)
    norm_num [h0] at h1
  · have hn := normSq_pos.2 h0
    have hlt' : 1 < (normSq (k 1 0))⁻¹ := (one_lt_inv₀ hn).2 (by linarith)
    obtain ⟨t, ht, ht'⟩ := exists_between hlt'
    have h1 := hk (.mk (k 0 0 / k 1 0) t (one_pos.trans ht)) (by simpa using ht)
    rw [Hyperbolic.UpperHalfSpace.mk_z, Hyperbolic.UpperHalfSpace.mk_t, mul_div_cancel₀ _ h0,
      sub_self, map_zero, zero_add, sq, ← mul_assoc,
      le_mul_iff_one_le_left (one_pos.trans ht)] at h1
    exact absurd (mul_lt_mul_of_pos_left ht' hn) (by rw [mul_inv_cancel₀ hn.ne']; exact h1.not_gt)

variable {X : Type*} [TopologicalSpace X] {S : Hyperbolic.CompleteStructure X} {k : ℕ}

/-- Property. The group of the manifold preserves the set of the vectors of the horoballs. -/
theorem lorentzAction_mem_cuspVectors {g : Fin k → SL(2, ℂ)}
    {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hγ : γ ∈ S.Γ) {v : Fin 4 → ℝ}
    (hv : v ∈ cuspVectors S g) : (lorentzAction γ).1.1 *ᵥ v ∈ cuspVectors S g := by
  obtain ⟨h, ⟨i, δ, hδ, e⟩, rfl⟩ := hv
  obtain ⟨h', e'⟩ := Hyperbolic.exists_image_horoball γ h
  refine ⟨h', ⟨i, γ * δ, mul_mem hγ hδ, ?_⟩, (lorentzAction_horoballVector_of_image e').symm⟩
  rw [← e', ← e, Set.image_image]
  rfl

/-- Property. Two different vectors `u` and `v` of the set of a system of disjoint horoballs have
`⟨u, v⟩ ≤ -2`. -/
theorem minkowskiForm_cuspVectors_le {B : S.CuspBasis k} {g : Fin k → SL(2, ℂ)}
    (hg : B.IsHoroballSystem g) {u v : Fin 4 → ℝ} (hu : u ∈ cuspVectors S g)
    (hv : v ∈ cuspVectors S g) (huv : u ≠ v) : minkowskiForm u v ≤ -2 := by
  obtain ⟨a, ⟨i, γ, hγ, ha⟩, rfl⟩ := hu
  obtain ⟨b, ⟨j, δ, hδ, hb⟩, rfl⟩ := hv
  refine minkowskiForm_horoballVector_le (Set.disjoint_left.2 fun p hpa hpb => huv ?_)
  rw [← ha] at hpa
  rw [← hb] at hpb
  obtain ⟨p, hp, rfl⟩ := hpa
  obtain ⟨q, hq, hqp⟩ := hpb
  have hpq : (δ⁻¹ * γ) p = q := δ.injective ((δ.apply_symm_apply _).trans hqp.symm)
  have hle : ∀ i, Hyperbolic.horoball (g i) ⊆ Hyperbolic.closedHoroball (g i) := fun i =>
    Set.image_mono fun (r : Hyperbolic.UpperHalfSpace) (hr : 1 < r.t) => hr.le
  obtain ⟨rfl, hcl⟩ := hg.2.1 i j _ (mul_mem (inv_mem hδ) hγ) ⟨q, ⟨p, hle i hp, hpq⟩, hle j hq⟩
  obtain ⟨w, w', -, hm, hl⟩ := hg.1 i
  have h := Hyperbolic.image_horoball_of_mem_closure hm hl hcl
  have e : γ '' Hyperbolic.horoball (g i) = δ '' Hyperbolic.horoball (g i) := by
    conv_rhs => rw [← h, Set.image_image]
    exact Set.image_congr fun r _ => (δ.apply_symm_apply _).symm
  exact (lorentzAction_horoballVector_of_image (e.symm.trans ha)).symm.trans
    (lorentzAction_horoballVector_of_image hb)

/-- Property. The set of the vectors of a system of disjoint horoballs is discrete: only finitely
many of them have a first coordinate below a given bound. -/
theorem finite_cuspVectors {B : S.CuspBasis k} {g : Fin k → SL(2, ℂ)} (hg : B.IsHoroballSystem g)
    (r : ℝ) : {v | v ∈ cuspVectors S g ∧ v 0 ≤ r}.Finite := by
  by_contra hinf
  have hle : ∀ v ∈ cuspVectors S g, ∀ i, |v i| ≤ v 0 := fun v ⟨h, _, e⟩ => by
    obtain ⟨h1, h0⟩ := (idealPoint_horoballVector h).1
    rw [e, minkowskiForm_four] at h1
    rw [e] at h0
    intro i
    refine abs_le_of_sq_le_sq ?_ h0.le
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  obtain ⟨x, -, hx⟩ := (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact
    (isCompact_closedBall (0 : Fin 4 → ℝ) r) fun v hv => by
      rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans ((hle v hv.1 0).trans hv.2))).2
        fun i => (hle v hv.1 i).trans hv.2
  rw [accPt_iff_nhds] at hx
  obtain ⟨u, ⟨hu, huS, -⟩, hux⟩ := hx _ (Metric.ball_mem_nhds x one_half_pos)
  obtain ⟨v, ⟨hv, hvS, -⟩, -⟩ :=
    hx _ (Metric.ball_mem_nhds x (lt_min one_half_pos (dist_pos.2 hux)))
  rw [Metric.mem_ball] at hu hv
  have h := minkowskiForm_cuspVectors_le hg huS hvS fun e => (hv.trans_le (min_le_right _ _)).ne
    (by rw [e])
  have hd : dist u v < 1 := (dist_triangle_right u v x).trans_lt
    (by linarith [hv.trans_le (min_le_left _ _)])
  have hi : ∀ i, (u i - v i) ^ 2 < 1 := fun i => by
    rw [sq_lt_one_iff_abs_lt_one, ← Real.dist_eq]
    exact (dist_le_pi_dist u v i).trans_lt hd
  obtain ⟨a, -, rfl⟩ := huS
  obtain ⟨b, -, rfl⟩ := hvS
  have ha := (idealPoint_horoballVector a).1.1
  have hb := (idealPoint_horoballVector b).1.1
  rw [minkowskiForm_four] at h ha hb
  nlinarith [hi 1, hi 2, hi 3, sq_nonneg (horoballVector a 0 - horoballVector b 0)]

/-- Example. For the six cusps of a congruence subgroup of the Picard group, with horoballs of
height two, the set contains the vector `(2, 0, 0, 2)` of the horoball at `∞`, and not the vector
`(1, 0, 0, 1)` of the same ray. -/
theorem cuspVectors_picard :
    ![2, 0, 0, 2] ∈ cuspVectors Hyperbolic.picardModel
        (fun i => Hyperbolic.Picard.cuspCoord i * Hyperbolic.dilationMatrix 2 two_pos) ∧
      ![1, 0, 0, 1] ∉ cuspVectors Hyperbolic.picardModel
        (fun i => Hyperbolic.Picard.cuspCoord i * Hyperbolic.dilationMatrix 2 two_pos) := by
  have h : ![2, 0, 0, 2] ∈ cuspVectors Hyperbolic.picardModel
      (fun i => Hyperbolic.Picard.cuspCoord i * Hyperbolic.dilationMatrix 2 two_pos) := by
    refine ⟨Hyperbolic.dilationMatrix 2 two_pos, ⟨0, 1, one_mem _, ?_⟩, ?_⟩
    · rw [show (fun i => Hyperbolic.Picard.cuspCoord i * Hyperbolic.dilationMatrix 2 two_pos) 0 =
        Hyperbolic.dilationMatrix 2 two_pos by
          simp [Hyperbolic.Picard.cuspCoord, Hyperbolic.Picard.cuspRep]]
      exact Set.image_id _
    · ext i
      fin_cases i <;> simp [horoballVector, Hyperbolic.dilationMatrix]
  refine ⟨h, fun h' => ?_⟩
  let B : Hyperbolic.picardModel.CuspBasis 6 := ⟨Hyperbolic.Picard.isomMeridian,
    Hyperbolic.Picard.isomLongitude, Hyperbolic.Picard.exists_cusp_data⟩
  have hle := minkowskiForm_cuspVectors_le (B := B) Hyperbolic.Picard.closed_cusp_data h h'
    fun e => by simpa using congrFun e 0
  rw [minkowskiForm_four] at hle
  simp at hle
  norm_num at hle

/-- Value. For the group generated by the translation `(z, t) ↦ (z + 1, t)` and the horoball of
diameter one at `0` the vectors are those of the horoballs of diameter one at the integers. -/
theorem cuspVectors_rankOneModel (v : Fin 4 → ℝ) :
    v ∈ cuspVectors Hyperbolic.rankOneModel ![Hyperbolic.invertCoordinate] ↔
      ∃ n : ℤ, v = ![(n : ℝ) ^ 2 + 1, 2 * (n : ℝ), 0, (n : ℝ) ^ 2 - 1] := by
  have h : ∀ n : ℤ, (lorentzAction (Hyperbolic.translation 1 ^ n)).1.1 *ᵥ
      horoballVector Hyperbolic.invertCoordinate =
        ![(n : ℝ) ^ 2 + 1, 2 * (n : ℝ), 0, (n : ℝ) ^ 2 - 1] := fun n => by
    have e := lorentzAction_translation n
    rw [Hyperbolic.translation_zpow, mul_one, horoballVector_values.2.1]
    push_cast at e
    rw [e]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  constructor
  · rintro ⟨g, ⟨i, _, ⟨n, rfl⟩, e⟩, rfl⟩
    rw [Subsingleton.elim i 0] at e
    exact ⟨n, (lorentzAction_horoballVector_of_image e).symm.trans (h n)⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨g, e⟩ := Hyperbolic.exists_image_horoball (Hyperbolic.translation 1 ^ n)
      Hyperbolic.invertCoordinate
    exact ⟨g, ⟨0, _, ⟨n, rfl⟩, e⟩, (lorentzAction_horoballVector_of_image e).symm.trans (h n)⟩

/-- Every real linear form on the complex matrices is, on Hermitian ones, the product with a vector
of Minkowski space, and every such product is the restriction of a form. -/
theorem exists_minkowskiForm_eq :
    (∀ L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ, ∃ n : Fin 4 → ℝ,
      ∀ u, minkowskiForm n u = L (hermitian u).1) ∧
    ∀ n : Fin 4 → ℝ, ∃ L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ,
      ∀ u, L (hermitian u).1 = minkowskiForm n u := by
  constructor
  · intro L
    let l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u => L (hermitian u).1
        map_add' := by simp
        map_smul' := by simp }
    refine ⟨fun i => (if i = 0 then -1 else 1) * l fun j => if i = j then 1 else 0, fun u => ?_⟩
    refine Eq.trans ?_ (l.pi_apply_eq_sum_univ u).symm
    rw [minkowskiForm_four, Fin.sum_univ_four]
    simp
    ring
  · intro n
    let l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u => minkowskiForm n u
        map_add' := fun u v => by
          rw [minkowskiForm_comm, minkowskiForm_add, minkowskiForm_comm u, minkowskiForm_comm v]
        map_smul' := fun c u => by
          rw [minkowskiForm_comm, minkowskiForm_smul, minkowskiForm_comm u]
          rfl }
    refine ⟨l ∘ₗ hermitian.symm.toLinearMap ∘ₗ selfAdjointPart ℝ, fun u => ?_⟩
    simp [IsSelfAdjoint.selfAdjointPart_apply ℝ (hermitian u).2, l]

/-- Property. The cells of the canonical decomposition of Epstein and Penner are the faces of the
convex hull of the set of vectors: the centres of the horoballs whose vectors lie on a supporting
hyperplane `{u | ⟨n, u⟩ = -1}`. -/
theorem isCanonicalCell_iff (g : Fin k → SL(2, ℂ)) (P : Set (OnePoint ℂ)) :
    S.IsCanonicalCell g P ↔ S.IsEqualVolumeSystem g ∧ ∃ n : Fin 4 → ℝ,
      (∀ u ∈ cuspVectors S g, minkowskiForm n u ≤ -1) ∧
        P = {p | ∃ u : lightCone 3, u.1 ∈ cuspVectors S g ∧ minkowskiForm n u = -1 ∧
          idealPoint u = p} ∧
        affineSpan ℝ (Hyperbolic.kleinPoint '' P) = ⊤ := by
  have key : ∀ (L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ) (n : Fin 4 → ℝ),
      (∀ h, L (Hyperbolic.lightConePoint h) = -minkowskiForm n (horoballVector h)) →
      (((∀ h ∈ S.horoballOrbit g, 1 ≤ L (Hyperbolic.lightConePoint h)) ↔
        ∀ u ∈ cuspVectors S g, minkowskiForm n u ≤ -1) ∧
      {p | ∃ h ∈ S.horoballOrbit g, Hyperbolic.moebiusAtInfinity h ∞ = p ∧
        L (Hyperbolic.lightConePoint h) = 1} = {p | ∃ u : lightCone 3, u.1 ∈ cuspVectors S g ∧
          minkowskiForm n u = -1 ∧ idealPoint u = p}) := fun L n hL => by
    refine ⟨?_, ?_⟩
    · simp only [cuspVectors, Set.forall_mem_image, hL, le_neg (a := (1 : ℝ))]
    · ext p
      constructor
      · rintro ⟨h, hh, hp, h1⟩
        obtain ⟨hm, hi⟩ := idealPoint_horoballVector h
        exact ⟨⟨_, hm⟩, ⟨h, hh, rfl⟩, by rw [← neg_neg (minkowskiForm _ _), ← hL, h1], hi.trans hp⟩
      · rintro ⟨⟨_, hm⟩, ⟨h, hh, rfl⟩, h1, hp⟩
        exact ⟨h, hh, (idealPoint_horoballVector h).2.symm.trans hp, by rw [hL, h1, neg_neg]⟩
  have hlc : ∀ h, Hyperbolic.lightConePoint h = (1 / 2 : ℝ) • (hermitian (horoballVector h)).1 :=
    fun h => by rw [hermitian_horoballVector, smul_smul]; norm_num
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨L, h1, h2, h3⟩
    obtain ⟨n, hn⟩ := exists_minkowskiForm_eq.1 L
    have hL : ∀ h, L (Hyperbolic.lightConePoint h) =
        -minkowskiForm ((-1 / 2 : ℝ) • n) (horoballVector h) := fun h => by
      rw [minkowskiForm_smul, hn, hlc, map_smul, smul_eq_mul]
      ring
    exact ⟨_, (key L _ hL).1.1 h1, h2.trans (key L _ hL).2, h3⟩
  · rintro ⟨n, h1, h2, h3⟩
    obtain ⟨L, hn⟩ := exists_minkowskiForm_eq.2 n
    have hL : ∀ h, ((-2 : ℝ) • L) (Hyperbolic.lightConePoint h) =
        -minkowskiForm n (horoballVector h) := fun h => by
      rw [hlc, map_smul, LinearMap.smul_apply, hn, smul_eq_mul, smul_eq_mul]
      ring
    exact ⟨_, (key _ n hL).1.2 h1, h2.trans (key _ n hL).2.symm, h3⟩

/-- Property. The group of the manifold preserves the set of the vectors of the orbit of a point,
which lies on the hyperboloid. -/
theorem lorentzAction_mem_pointVectors {p : Hyperbolic.UpperHalfSpace}
    {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hγ : γ ∈ S.Γ) {v : Fin 4 → ℝ}
    (hv : v ∈ pointVectors S p) :
    v ∈ upperSheet 3 ∧ (lorentzAction γ).1.1 *ᵥ v ∈ pointVectors S p := by
  obtain ⟨δ, hδ, rfl⟩ := hv
  exact ⟨(ofHalfSpace _).2, γ * δ, mul_mem hγ hδ, (lorentzAction_mulVec γ (δ p)).symm⟩

/-- Property. The set of the vectors of the orbit of a point is discrete: only finitely many of them
have a first coordinate below a given bound. -/
theorem finite_pointVectors (p : Hyperbolic.UpperHalfSpace) (r : ℝ) :
    {v | v ∈ pointVectors S p ∧ v 0 ≤ r}.Finite := by
  set o : Hyperbolic.UpperHalfSpace := .mk 0 1 one_pos
  set R := Real.arcosh (max 1 r)
  have hR : 0 ≤ R := Real.arcosh_nonneg (le_max_left _ _)
  refine ((S.properlyDiscontinuous p (R + dist o p)).image
    fun γ => (ofHalfSpace (γ p)).1).subset ?_
  rintro _ ⟨⟨γ, hγ, rfl⟩, hr⟩
  have h := minkowskiForm_ofHalfSpace o (γ p)
  rw [ofHalfSpace_base, minkowskiForm_four] at h
  have h0 : (ofHalfSpace (γ p)).1 0 = Real.cosh (dist o (γ p)) := by simpa using h
  have h1 : dist o (γ p) ≤ R := by
    rw [← Real.cosh_strictMonoOn.le_iff_le dist_nonneg hR, Real.cosh_arcosh (le_max_left _ _), ← h0]
    exact hr.trans (le_max_right _ _)
  refine ⟨γ, ⟨hγ, γ p, ⟨p, Metric.mem_closedBall_self (by positivity), rfl⟩, ?_⟩, rfl⟩
  rw [Metric.mem_closedBall]
  exact (dist_triangle_left _ _ o).trans (by linarith)

/-- Property. A point `q` is at least as close to `p` as to the other points of the orbit of `p`,
that is in the Dirichlet domain of `p`, if and only if the vector of `p` has the greatest product
with that of `q` among the vectors of the orbit. -/
theorem forall_dist_le_iff (p q : Hyperbolic.UpperHalfSpace) :
    (∀ γ ∈ S.Γ, dist q p ≤ dist q (γ p)) ↔ ∀ v ∈ pointVectors S p,
      minkowskiForm (ofHalfSpace q).1 v ≤ minkowskiForm (ofHalfSpace q).1 (ofHalfSpace p).1 := by
  have h : ∀ γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      dist q p ≤ dist q (γ p) ↔ minkowskiForm (ofHalfSpace q).1 (ofHalfSpace (γ p)).1 ≤
        minkowskiForm (ofHalfSpace q).1 (ofHalfSpace p).1 := fun γ => by
    rw [minkowskiForm_ofHalfSpace, minkowskiForm_ofHalfSpace, neg_le_neg_iff,
      Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg]
  exact ⟨fun H _ ⟨γ, hγ, e⟩ => e ▸ (h γ).1 (H γ hγ), fun H γ hγ => (h γ).2 (H _ ⟨γ, hγ, rfl⟩)⟩

/-- Value. For the group generated by the translation `(z, t) ↦ (z + 1, t)` the vectors of the orbit
of `(0, 1)` are those of the points `(n, 1)`. -/
theorem pointVectors_rankOneModel (v : Fin 4 → ℝ) :
    v ∈ pointVectors Hyperbolic.rankOneModel (.mk 0 1 one_pos) ↔
      ∃ n : ℤ, v = ![1 + (n : ℝ) ^ 2 / 2, (n : ℝ), 0, (n : ℝ) ^ 2 / 2] := by
  have h : ∀ n : ℤ, (ofHalfSpace ((Hyperbolic.translation 1 ^ n) (.mk 0 1 one_pos))).1 =
      ![1 + (n : ℝ) ^ 2 / 2, (n : ℝ), 0, (n : ℝ) ^ 2 / 2] := fun n => by
    rw [Hyperbolic.translation_zpow]
    ext i
    fin_cases i <;> simp [ofHalfSpace, normSq_apply] <;> ring
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, h n⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, h n⟩

end Published3.LightConeSanity
