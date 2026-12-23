import Canon.Published3.Hyperbolic.HyperboloidHoroball
import Canon.Published3.Hyperbolic.LightCone.Sanity

/-!
# Tests for horospheres and horoballs in the hyperboloid model

* Value: the point `(1, 0, …, 0)` lies on the horosphere of `v` exactly when `v₀ = 1`, and in the
  horoball of `v` exactly when `v₀ < 1`.
* Identification: in dimension three the horospheres of the null vectors are those of the upper
  half-space, one for each vector; in dimension two different vectors have different horocycles.
* Example: the horoball of `(1, 0, 0, 1)` is the part of the upper half-space above height one.
* Link: in dimension three the horoball of the vector of a horoball of the upper half-space is that
  horoball.
* Properties: isometries carry the horoball of `v` to that of the image of `v`; a larger multiple of
  a vector has a smaller horoball.
-/

namespace Published3.HyperboloidHoroballSanity

open Hyperboloid HyperboloidModel LorentzActionSanity Matrix
open scoped MatrixGroups

/-- Value. The point `(1, 0, …, 0)` of hyperbolic space lies on the horosphere of `v` exactly when
the first coordinate of `v` is one. -/
theorem single_mem_horosphere_iff (n : ℕ) : ∃ h : Pi.single 0 1 ∈ upperSheet n,
    ∀ v : lightCone n, ⟨Pi.single 0 1, h⟩ ∈ horosphere v ↔ v.1 0 = 1 :=
  ⟨by simp [upperSheet, minkowskiForm], fun v => by simp [horosphere, minkowskiForm]⟩

/-- Link. The horosphere of the vector of a horoball of the upper half-space bounds the horoball. -/
theorem preimage_horosphere (g : SL(2, ℂ)) (h : horoballVector g ∈ lightCone 3) :
    ofHalfSpace ⁻¹' horosphere ⟨horoballVector g, h⟩ = Hyperbolic.horosphere g := by
  ext p
  exact (LightConeSanity.mem_horosphere_iff g p).1.symm

/-- Property. Null vectors are identified with horospheres: in dimension three every horosphere of
the upper half-space is that of exactly one null vector. -/
theorem bijOn_horosphere : Set.BijOn (fun v : lightCone 3 => ofHalfSpace ⁻¹' horosphere v) Set.univ
    (Set.range Hyperbolic.horosphere) := by
  refine ⟨fun v _ => ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := LightConeSanity.exists_horoballVector_eq v
    obtain ⟨v, hv⟩ := v
    obtain rfl : horoballVector g = v := hg
    exact ⟨g, (preimage_horosphere g hv).symm⟩
  · rintro ⟨v, hv⟩ - ⟨w, hw⟩ - h
    obtain ⟨g, rfl⟩ := LightConeSanity.exists_horoballVector_eq ⟨v, hv⟩
    let B := lorentzAction (Hyperbolic.moebius g)
    have hB (y : Fin 4 → ℝ) : B.1.1 *ᵥ B.1⁻¹.1 *ᵥ y = y := by
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    -- the vector `w`, seen from `g`, has the product `-1` with all points of height one
    have hz (z : ℂ) : minkowskiForm (ofHalfSpace (.mk z 1 one_pos)).1 (B.1⁻¹.1 *ᵥ w) = -1 := by
      have h1 : Hyperbolic.moebius g (.mk z 1 one_pos) ∈ Hyperbolic.horosphere g := ⟨_, rfl, rfl⟩
      rw [← preimage_horosphere g hv] at h1
      have h2 := h.le h1
      rw [← B.2.1, hB, lorentzAction_mulVec]
      exact h2
    have hy : B.1⁻¹.1 *ᵥ w = ![1, 0, 0, 1] := by
      generalize B.1⁻¹.1 *ᵥ w = y at hz
      have h0 := hz 0
      have h1 := hz 1
      have h2 := hz (-1)
      have h3 := hz Complex.I
      simp only [minkowskiForm_four, ofHalfSpace] at h0 h1 h2 h3
      simp at h0 h1 h2 h3
      ext i
      fin_cases i <;> simp <;> linarith
    refine Subtype.ext ?_
    change horoballVector g = w
    rw [← hB w, hy, ← LightConeSanity.horoballVector_values.1,
      LightConeSanity.lorentzAction_horoballVector, mul_one]
  · rintro _ ⟨g, rfl⟩
    exact ⟨⟨_, (LightConeSanity.idealPoint_horoballVector g).choose⟩, trivial,
      preimage_horosphere g _⟩

/-- Property. Different null vectors of `ℝ³` have different horocycles. -/
theorem horosphere_injective : Function.Injective (horosphere (n := 2)) := by
  have hf (v w : Fin 3 → ℝ) : minkowskiForm v w = -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2) := by
    simp [minkowskiForm, Fin.sum_univ_two]
  rintro ⟨v, hv, h0⟩ ⟨w, hw, hw0⟩ h
  have hne := h0.ne'
  have h2 : v 1 ^ 2 + v 2 ^ 2 = v 0 ^ 2 := by linarith [(hf v v).symm.trans hv]
  -- the points of the horocycle of `v`, with a parameter `l`
  have key (l : ℝ) : -(((1 + l ^ 2 * v 0 ^ 2) / 2 * v 0 + 1 / (2 * v 0)) * w 0) +
      (((1 + l ^ 2 * v 0 ^ 2) / 2 * v 1 - v 1 / (2 * v 0 ^ 2) - l * v 2) * w 1 +
        ((1 + l ^ 2 * v 0 ^ 2) / 2 * v 2 - v 2 / (2 * v 0 ^ 2) + l * v 1) * w 2) = -1 := by
    let x : Fin 3 → ℝ := ![(1 + l ^ 2 * v 0 ^ 2) / 2 * v 0 + 1 / (2 * v 0),
      (1 + l ^ 2 * v 0 ^ 2) / 2 * v 1 - v 1 / (2 * v 0 ^ 2) - l * v 2,
      (1 + l ^ 2 * v 0 ^ 2) / 2 * v 2 - v 2 / (2 * v 0 ^ 2) + l * v 1]
    have hx : x ∈ upperSheet 2 := by
      refine ⟨(hf x x).trans ?_, ?_⟩
      · simp only [x, cons_val_zero, cons_val_one, cons_val]
        field_simp
        linear_combination ((v 0 ^ 2 * (1 + l ^ 2 * v 0 ^ 2) - 1) ^ 2 + 4 * v 0 ^ 4 * l ^ 2) * h2
      · change 0 < (1 + l ^ 2 * v 0 ^ 2) / 2 * v 0 + 1 / (2 * v 0)
        positivity
    have hxv : minkowskiForm x v = -1 := by
      refine (hf x v).trans ?_
      simp only [x, cons_val_zero, cons_val_one, cons_val]
      field_simp
      linear_combination (v 0 ^ 2 * (1 + l ^ 2 * v 0 ^ 2) - 1) * h2
    exact (hf x w).symm.trans ((Set.ext_iff.1 h ⟨x, hx⟩).1 hxv)
  have e1 : -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2) = 0 := by
    have : v 0 ^ 2 * (-(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2)) = 0 := by
      linear_combination key 1 + key (-1) - 2 * key 0
    simpa [hne] using this
  have e2 : v 1 * w 2 - v 2 * w 1 = 0 := by linear_combination (key 1 - key (-1)) / 2
  have e3 : v 0 * w 0 + (v 1 * w 1 + v 2 * w 2) = 2 * v 0 ^ 2 := by
    have k0 := key 0
    field_simp at k0
    linear_combination -k0 + v 0 ^ 2 * e1
  have hv0 : v 0 ^ 2 ≠ 0 := pow_ne_zero 2 hne
  refine Subtype.ext (funext fun i : Fin 3 => ?_)
  fin_cases i
  · exact mul_left_cancel₀ hne (by
      change v 0 * v 0 = v 0 * w 0
      linear_combination (e1 - e3) / 2)
  · exact mul_left_cancel₀ hv0 (by
      change v 0 ^ 2 * v 1 = v 0 ^ 2 * w 1
      linear_combination v 2 * e2 - v 1 * (e1 + e3) / 2 + w 1 * h2)
  · exact mul_left_cancel₀ hv0 (by
      change v 0 ^ 2 * v 2 = v 0 ^ 2 * w 2
      linear_combination -v 1 * e2 - v 2 * (e1 + e3) / 2 + w 2 * h2)

/-- Value. The point `(1, 0, …, 0)` of hyperbolic space lies in the horoball of `v` exactly when the
first coordinate of `v` is less than one. -/
theorem single_mem_horoball_iff (n : ℕ) : ∃ h : Pi.single 0 1 ∈ upperSheet n,
    ∀ v : lightCone n, ⟨Pi.single 0 1, h⟩ ∈ horoball v ↔ v.1 0 < 1 :=
  ⟨by simp [upperSheet, minkowskiForm], fun v => by simp [horoball, minkowskiForm]⟩

/-- Example. The horoball of the vector `(1, 0, 0, 1)` is the part of the upper half-space above
height one. -/
theorem ofHalfSpace_mem_horoball_iff : ∃ h : ![1, 0, 0, 1] ∈ lightCone 3,
    ∀ p : Hyperbolic.UpperHalfSpace, ofHalfSpace p ∈ horoball ⟨![1, 0, 0, 1], h⟩ ↔ 1 < p.t := by
  refine ⟨by simp [lightCone, minkowskiForm_four], fun p => ?_⟩
  have ht := p.t_pos
  have h1 : minkowskiForm (ofHalfSpace p).1 ![1, 0, 0, 1] = -(1 / p.t) := by
    rw [minkowskiForm_four]
    simp [ofHalfSpace]
    field_simp
    ring
  change -minkowskiForm (ofHalfSpace p).1 ![1, 0, 0, 1] < 1 ↔ _
  rw [h1, neg_neg, div_lt_one ht]

/-- Link. In the upper half-space the horoball of the vector of a horoball is that horoball. -/
theorem preimage_horoball (g : SL(2, ℂ)) (h : horoballVector g ∈ lightCone 3) :
    ofHalfSpace ⁻¹' horoball ⟨horoballVector g, h⟩ = Hyperbolic.horoball g := by
  ext p
  rw [(LightConeSanity.mem_horosphere_iff g p).2, neg_lt]
  rfl

/-- Property. An isometry of hyperbolic space carries the horoball of a null vector to the horoball
of its image. -/
theorem mulVec_mem_horoball_iff {n : ℕ} {A : GL (Fin (n + 1)) ℝ} (hA : A ∈ lorentzGroup n)
    (x : upperSheet n) (v : lightCone n) (hx : A.1 *ᵥ x.1 ∈ upperSheet n)
    (hv : A.1 *ᵥ v.1 ∈ lightCone n) :
    ⟨A.1 *ᵥ x.1, hx⟩ ∈ horoball ⟨A.1 *ᵥ v.1, hv⟩ ↔ x ∈ horoball v := by
  change -minkowskiForm (A.1 *ᵥ x.1) (A.1 *ᵥ v.1) < 1 ↔ _
  rw [hA.1]
  rfl

/-- Property. A larger multiple of a null vector has a smaller horoball. -/
theorem horoball_smul_subset {n : ℕ} (v : lightCone n) {c : ℝ} (hc : 1 ≤ c)
    (h : c • v.1 ∈ lightCone n) : horoball ⟨c • v.1, h⟩ ⊆ horoball v := by
  intro x hx
  change -minkowskiForm x.1 (c • v.1) < 1 at hx
  change -minkowskiForm x.1 v.1 < 1
  rw [minkowskiForm_comm, minkowskiForm_smul, minkowskiForm_comm] at hx
  by_contra! h1
  nlinarith

end Published3.HyperboloidHoroballSanity
