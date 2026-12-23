import Canon.Lemmas.KZAssociator.Solutions
import Canon.Lemmas.StrandChord.ChordIndependence
import Canon.Lemmas.StrandChord.KZ
import Canon.StrandChord.KZAssociator
import Canon.StrandChord.KZConnection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the Knizhnik–Zamolodchikov connection form

The value of the form on a tangent vector, and its values at the points `2`, `-1` and `1 / 2`;
the form is homogeneous of degree one and it is the image of the coefficient of the reduced
Knizhnik–Zamolodchikov equation under the substitution of the two scaled chords; it does not
vanish on a nonzero vector, its values at two different points do not commute, and the exchange
of the first and the last strand is the pull-back under `z ↦ 1 - z`.  The equation `dG = ω G`
has two solutions on the domain between the singular points whose ratio is the
Knizhnik–Zamolodchikov associator, and the integrals of the two scalar forms over the segment
from `ε` to `1 - ε` are `log ((1 - ε) / ε)` and its opposite.
-/

namespace StrandChord

open CompletedChordAlgebra Diagram

section Values

/-- The value of the form at the point `z` on the tangent vector `v` is
`(v / z) A + (v / (z - 1)) B`, with the factor `1 / (2 π i)` of `A` and `B` written out. -/
theorem kzConnectionForm_apply (z v : ℂ) :
    kzConnectionForm z v =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (v / z)) • ofDiagram ℂ (chord (0 : Fin 3) 1) +
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (v / (z - 1))) •
          ofDiagram ℂ (chord (1 : Fin 3) 2) := by
  unfold kzConnectionForm
  rw [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, smul_smul,
    smul_eq_mul, smul_eq_mul]
  congr 2 <;> ring

/-- At the point `2`, on the tangent vector `2 π i`, the form takes the value `a / 2 + b`: the
chord of the first two strands comes with `1 / z` and the chord of the last two strands with
`1 / (z - 1)`. -/
theorem kzConnectionForm_two :
    kzConnectionForm 2 (2 * (Real.pi : ℂ) * Complex.I) =
      (2⁻¹ : ℂ) • ofDiagram ℂ (chord (0 : Fin 3) 1) + ofDiagram ℂ (chord (1 : Fin 3) 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [kzConnectionForm_apply]
  congr 1
  · congr 1
    field_simp [Complex.I_ne_zero]
  · rw [show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I / (2 - 1)) = 1 by
      field_simp [Complex.I_ne_zero]
      ring, one_smul]

/-- At the point `-1`, on the tangent vector `2 π i`, the form takes the value `-a - b / 2`. -/
theorem kzConnectionForm_neg_one :
    kzConnectionForm (-1) (2 * (Real.pi : ℂ) * Complex.I) =
      -ofDiagram ℂ (chord (0 : Fin 3) 1) - (2⁻¹ : ℂ) • ofDiagram ℂ (chord (1 : Fin 3) 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I / -1) = -1 := by
    field_simp [Complex.I_ne_zero]
  have h2 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I / (-1 - 1)) =
      -2⁻¹ := by
    field_simp [Complex.I_ne_zero]
    ring
  rw [kzConnectionForm_apply, h1, h2, neg_one_smul, neg_smul, sub_eq_add_neg]

/-- At the middle point `1 / 2`, on the tangent vector `2 π i`, the form takes the value
`2 a - 2 b`: the two scalar forms `dz / z` and `dz / (z - 1)` are opposite there. -/
theorem kzConnectionForm_half :
    kzConnectionForm 2⁻¹ (2 * (Real.pi : ℂ) * Complex.I) =
      (2 : ℂ) • ofDiagram ℂ (chord (0 : Fin 3) 1) -
        (2 : ℂ) • ofDiagram ℂ (chord (1 : Fin 3) 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I / 2⁻¹) = 2 := by
    field_simp [Complex.I_ne_zero]
  have h2 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I / (2⁻¹ - 1)) =
      -2 := by
    field_simp [Complex.I_ne_zero]
    ring
  rw [kzConnectionForm_apply, h1, h2, neg_smul, sub_eq_add_neg]

end Values

section Degree

/-- A scaled chord, as an element of the completed algebra, is the element of degree one given by
the scaled chord of the algebra of chord diagrams. -/
theorem smul_ofDiagram_chord (c : ℂ) (i j : Fin 3) :
    c • ofDiagram ℂ (chord i j) =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℂ (Fin 3)) 1
        (ChordAlgebra.chordPart ℂ c i j) := by
  refine GradedCompletion.ext fun d => ?_
  rw [map_smul, component_ofDiagram, degree_chord, GradedCompletion.component_ofHomogeneous,
    ChordAlgebra.coe_chordPart]
  split_ifs
  · rfl
  · rw [smul_zero]

/-- The values of the form are homogeneous of degree one: the term of degree one is the
combination of the classes of the two chords, and all other terms vanish. -/
theorem component_kzConnectionForm (z v : ℂ) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d (kzConnectionForm z v) =
      if d = 1 then
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (v / z)) • ChordAlgebra.of ℂ (Fin 3) (chord 0 1) +
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (v / (z - 1))) •
            ChordAlgebra.of ℂ (Fin 3) (chord 1 2)
      else 0 := by
  rw [kzConnectionForm_apply, map_add, map_smul, map_smul, component_ofDiagram,
    component_ofDiagram, degree_chord, degree_chord]
  split_ifs
  · rfl
  · rw [smul_zero, smul_zero, add_zero]

/-- The values of the form at two points on two tangent vectors agree exactly when the two
scalar forms `dz / z` and `dz / (z - 1)` take the same values on them: the two chords are
linearly independent. -/
theorem kzConnectionForm_eq_iff (z v w u : ℂ) :
    kzConnectionForm z v = kzConnectionForm w u ↔ v / z = u / w ∧ v / (z - 1) = u / (w - 1) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
  rw [kzConnectionForm_apply, kzConnectionForm_apply]
  constructor
  · intro h
    have h' : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (v / z)) • ofDiagram ℂ (chord (0 : Fin 3) 1) +
          (0 : ℂ) • ofDiagram ℂ (chord (0 : Fin 3) 2) +
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (v / (z - 1))) • ofDiagram ℂ (chord (1 : Fin 3) 2) =
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (u / w)) • ofDiagram ℂ (chord (0 : Fin 3) 1) +
          (0 : ℂ) • ofDiagram ℂ (chord (0 : Fin 3) 2) +
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (u / (w - 1))) •
            ofDiagram ℂ (chord (1 : Fin 3) 2) := by
      rw [zero_smul, add_zero, add_zero]
      exact h
    obtain ⟨h1, -, h3⟩ := smul_chord_add_inj h'
    exact ⟨mul_left_cancel₀ hc h1, mul_left_cancel₀ hc h3⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- Away from the point `0` the form vanishes on no tangent vector but zero. -/
theorem kzConnectionForm_eq_zero_iff {z : ℂ} (h0 : z ≠ 0) (v : ℂ) :
    kzConnectionForm z v = 0 ↔ v = 0 := by
  rw [← map_zero (kzConnectionForm z), kzConnectionForm_eq_iff, zero_div, zero_div]
  constructor
  · rintro ⟨h1, -⟩
    exact (div_eq_zero_iff.mp h1).resolve_right h0
  · rintro rfl
    rw [zero_div, zero_div]
    exact ⟨rfl, rfl⟩

/-- The values of the form at two different points do not commute: for the points `2` and `-1`
the commutator is `3 / 4` of the commutator of `A` and `B`. -/
theorem kzConnectionForm_mul_ne :
    kzConnectionForm 2 1 * kzConnectionForm (-1) 1 ≠
      kzConnectionForm (-1) 1 * kzConnectionForm 2 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
  intro h
  rw [kzConnectionForm_apply, kzConnectionForm_apply] at h
  generalize (2 * (Real.pi : ℂ) * Complex.I)⁻¹ = c at h hc
  generalize ha : ofDiagram ℂ (chord (0 : Fin 3) 1) = a at h
  generalize hb : ofDiagram ℂ (chord (1 : Fin 3) 2) = b at h
  have e : ((3 / 4 : ℂ) * c ^ 2) • (a * b - b * a) = 0 := by
    have e1 : (c * (1 / 2)) • a + (c * (1 / (2 - 1))) • b = (c / 2) • a + c • b := by
      congr 2 <;> ring
    have e2 : (c * (1 / -1)) • a + (c * (1 / (-1 - 1))) • b = (-c) • a + (-c / 2) • b := by
      congr 2 <;> ring
    rw [e1, e2] at h
    have h' := sub_eq_zero.mpr h
    rw [← h']
    simp only [mul_add, add_mul, smul_mul_smul_comm, smul_sub]
    module
  rcases smul_eq_zero.mp e with h1 | h1
  · exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) h1
  · subst ha hb
    exact ofDiagram_chord_mul_ne (sub_eq_zero.mp h1)

end Degree

section Equation

open Filter Topology

/-- The form on the unit tangent vector is the image of the coefficient `A / z + B / (z - 1)` of
the reduced Knizhnik–Zamolodchikov equation under the substitution of `u₁₂ / (2 π i)` and
`u₂₃ / (2 π i)` for the two variables. -/
theorem evalChords_coefficient (z : ℂ) :
    evalChords ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (z⁻¹ • KZ.gen 0 + (z - 1)⁻¹ • KZ.gen 1) =
      kzConnectionForm z 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_kzConnectionForm]
  unfold evalChords KZ.gen
  rw [GradedCompletion.component_map, map_add, map_smul, map_smul,
    GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
  split_ifs
  · rw [map_add, map_smul, map_smul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    show z⁻¹ • (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ChordAlgebra.of ℂ (Fin 3) (chord 0 1) +
      (z - 1)⁻¹ • (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ChordAlgebra.of ℂ (Fin 3) (chord 1 2) = _
    rw [smul_smul, smul_smul, one_div, one_div, mul_comm z⁻¹, mul_comm (z - 1)⁻¹]
  · rw [smul_zero, smul_zero, add_zero, map_zero]

/-- The form on the unit tangent vector, in terms of the two scaled chords as elements of degree
one. -/
theorem kzConnectionForm_one (z : ℂ) :
    kzConnectionForm z 1 =
      z⁻¹ • GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℂ (Fin 3)) 1
          (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1) +
        (z - 1)⁻¹ • GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℂ (Fin 3)) 1
          (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (1 : Fin 3) 2) := by
  rw [kzConnectionForm_apply, ← smul_ofDiagram_chord, ← smul_ofDiagram_chord, smul_smul,
    smul_smul, one_div, one_div, mul_comm z⁻¹, mul_comm (z - 1)⁻¹]

/-- The Knizhnik–Zamolodchikov associator is the ratio of the two normalised solutions of the
equation `dG = ω G` of the connection form.  Let `G₀` and `G₁` solve the equation on the domain
`|z| < 1`, `|z - 1| < 1`, with `G₀(z) = P(z) z ^ A` and `G₁(z) = Q(1 - z) (1 - z) ^ B`, where
`P(z)` and `Q(z)` tend to `1` as `z` tends to `0`; derivatives and limits are taken on every
linear functional of every term.  Then `G₀(z) = G₁(z) Φ_KZ` on the domain. -/
theorem eq_mul_kzAssociator_of_solutions {G₀ G₁ P Q : ℂ → CompletedChordAlgebra ℂ (Fin 3)}
    (h₀ : ∀ z ∈ KZ.lens, ∀ (d : ℕ) (ℓ : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ),
      HasDerivAt
        (fun t => ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d (G₀ t)))
        (ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d
          (kzConnectionForm z 1 * G₀ z))) z)
    (h₁ : ∀ z ∈ KZ.lens, ∀ (d : ℕ) (ℓ : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ),
      HasDerivAt
        (fun t => ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d (G₁ t)))
        (ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d
          (kzConnectionForm z 1 * G₁ z))) z)
    (hP : ∀ (d : ℕ) (ℓ : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ),
      Tendsto
        (fun t => ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d (P t)))
        (𝓝[KZ.lens] 0)
        (𝓝 (ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d 1))))
    (hQ : ∀ (d : ℕ) (ℓ : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ),
      Tendsto
        (fun t => ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d (Q t)))
        (𝓝[KZ.lens] 0)
        (𝓝 (ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d 1))))
    (hG₀ : ∀ z ∈ KZ.lens, G₀ z = P z * GradedCompletion.exp
      (Complex.log z • (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ofDiagram ℂ (chord (0 : Fin 3) 1)))
    (hG₁ : ∀ z ∈ KZ.lens, G₁ z = Q (1 - z) * GradedCompletion.exp
      (Complex.log (1 - z) •
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ofDiagram ℂ (chord (1 : Fin 3) 2)))
    {z : ℂ} (hz : z ∈ KZ.lens) : G₀ z = G₁ z * kzAssociator := by
  have e : kzAssociator =
      KZAssociator.kzPhi (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
        (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) := by
    unfold kzAssociator evalChords
    exact KZAssociator.map_lift_phi
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) _
  have e₀ := KZAssociator.eq_kzG0_of_asymptotics
    (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
    (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) (G := G₀) (F := P)
    (fun w hw d ℓ => by
      have h := h₀ w hw d ℓ
      rwa [kzConnectionForm_one] at h)
    hP
    (fun w hw => by rw [hG₀ w hw, KZAssociator.expS_eq_exp, ← smul_ofDiagram_chord]) z hz
  have e₁ := KZAssociator.eq_kzG1_of_asymptotics
    (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
    (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) (G := G₁) (F := Q)
    (fun w hw d ℓ => by
      have h := h₁ w hw d ℓ
      rwa [kzConnectionForm_one] at h)
    hQ
    (fun w hw => by rw [hG₁ w hw, KZAssociator.expS_eq_exp, ← smul_ofDiagram_chord]) z hz
  rw [e₀, e₁, e]
  exact KZAssociator.kzG0_eq_kzG1_mul_kzPhi _ _ hz

/-- Solutions as in `eq_mul_kzAssociator_of_solutions` exist: the equation `dG = ω G` has on the
domain `|z| < 1`, `|z - 1| < 1` a solution `G₀(z) = P(z) z ^ A` and a solution
`G₁(z) = Q(1 - z) (1 - z) ^ B` with `P(z)` and `Q(z)` tending to `1` as `z` tends to `0`, and
both have the term `1` in degree zero. -/
theorem exists_solutions_kzConnectionForm :
    ∃ G₀ G₁ P Q : ℂ → CompletedChordAlgebra ℂ (Fin 3),
      (∀ z ∈ KZ.lens, ∀ (d : ℕ) (ℓ : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ),
        HasDerivAt
          (fun t => ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d (G₀ t)))
          (ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d
            (kzConnectionForm z 1 * G₀ z))) z) ∧
      (∀ z ∈ KZ.lens, ∀ (d : ℕ) (ℓ : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ),
        HasDerivAt
          (fun t => ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d (G₁ t)))
          (ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d
            (kzConnectionForm z 1 * G₁ z))) z) ∧
      (∀ (d : ℕ) (ℓ : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ),
        Tendsto
          (fun t => ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d (P t)))
          (𝓝[KZ.lens] 0)
          (𝓝 (ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d 1)))) ∧
      (∀ (d : ℕ) (ℓ : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ),
        Tendsto
          (fun t => ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d (Q t)))
          (𝓝[KZ.lens] 0)
          (𝓝 (ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d 1)))) ∧
      (∀ z ∈ KZ.lens, G₀ z = P z * GradedCompletion.exp
        (Complex.log z • (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ofDiagram ℂ (chord (0 : Fin 3) 1))) ∧
      (∀ z ∈ KZ.lens, G₁ z = Q (1 - z) * GradedCompletion.exp
        (Complex.log (1 - z) •
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ofDiagram ℂ (chord (1 : Fin 3) 2))) ∧
      ∀ z, GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 0 (G₀ z) = 1 ∧
        GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 0 (G₁ z) = 1 := by
  refine ⟨KZAssociator.kzG0
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2),
    KZAssociator.kzG1
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2),
    KZAssociator.solP
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (fun _ => -ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2),
    KZAssociator.solP
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (1 : Fin 3) 2)
      (fun _ => -ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 0 1),
    fun z hz d ℓ => ?_, fun z hz d ℓ => ?_, fun d ℓ => ?_, fun d ℓ => ?_, fun z _ => ?_,
    fun z _ => ?_, fun z => ⟨KZAssociator.component_zero_kzG0 _ _ z,
      KZAssociator.component_zero_kzG1 _ _ z⟩⟩
  · rw [kzConnectionForm_one]
    exact KZAssociator.dHasDerivAt_kzG0_of_mem_lens _ _ hz d ℓ
  · rw [kzConnectionForm_one]
    exact KZAssociator.dHasDerivAt_kzG1_of_mem_lens _ _ hz d ℓ
  · exact ((KZAssociator.dTendsto_solP_zero _ (KZAssociator.wConv_const_neg _)).mono_left
      nhdsWithin_le_nhds) d ℓ
  · exact ((KZAssociator.dTendsto_solP_zero _ (KZAssociator.wConv_const_neg _)).mono_left
      nhdsWithin_le_nhds) d ℓ
  · rw [smul_ofDiagram_chord, ← KZAssociator.expS_eq_exp]
    rfl
  · rw [smul_ofDiagram_chord, ← KZAssociator.expS_eq_exp]
    rfl

end Equation

section Symmetry

/-- The exchange of the first and the last strand turns the form into its pull-back under the
reflection `z ↦ 1 - z`, which exchanges the points `0` and `1`: the chords `A` and `B` change
places, and so do the forms `dz / z` and `dz / (z - 1)`. -/
theorem permute_kzConnectionForm (z v : ℂ) :
    permute ℂ (Equiv.swap 0 2) (kzConnectionForm z v) = kzConnectionForm (1 - z) (-v) := by
  refine GradedCompletion.ext fun d => ?_
  unfold permute
  rw [component_pull, component_kzConnectionForm, component_kzConnectionForm]
  split_ifs
  · have e1 := congrArg Subtype.val (mapPart_pull_chordPart
      (fun a : Fin 3 => some ((Equiv.swap (0 : Fin 3) 2).symm a))
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (v / z)) (i := 0) (j := 1) (by decide)
      (s := {2}) (t := {1}) (by decide) (by decide))
    have e2 := congrArg Subtype.val (mapPart_pull_chordPart
      (fun a : Fin 3 => some ((Equiv.swap (0 : Fin 3) 2).symm a))
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (v / (z - 1))) (i := 1) (j := 2) (by decide)
      (s := {1}) (t := {0}) (by decide) (by decide))
    simp only [Finset.sum_singleton] at e1 e2
    rw [KZAssociator.coe_mapPart, ChordAlgebra.coe_chordPart, ChordAlgebra.coe_chordPart,
      chord_comm (by decide : (2 : Fin 3) ≠ 1)] at e1
    rw [KZAssociator.coe_mapPart, ChordAlgebra.coe_chordPart, ChordAlgebra.coe_chordPart,
      chord_comm (by decide : (1 : Fin 3) ≠ 0)] at e2
    rw [map_add, e1, e2, add_comm]
    congr 2
    · rw [neg_div, ← div_neg, neg_sub]
    · rw [neg_div, ← div_neg, sub_sub_cancel_left, neg_neg]
  · rw [map_zero]

end Symmetry

section Integral

open MeasureTheory

/-- The integral of the form over the segment from `ε` to `1 - ε`, taken on a linear functional
of its term of degree one, is `log ((1 - ε) / ε) (A - B)`: the form `dz / z` has the integral
`log ((1 - ε) / ε)` and the form `dz / (z - 1)` the opposite one.  These are the coefficients of
the monomials `A` and `B` of degree one in the Kontsevich integral of the associator tangle. -/
theorem integral_kzConnectionForm {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
    (ℓ : ChordAlgebra ℂ (Fin 3) →ₗ[ℂ] ℂ) :
    ∫ t in ε..(1 - ε), ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1
        (kzConnectionForm (t : ℂ) 1)) =
      (Real.log ((1 - ε) / ε) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (ℓ (ChordAlgebra.of ℂ (Fin 3) (chord 0 1)) - ℓ (ChordAlgebra.of ℂ (Fin 3) (chord 1 2)))) := by
  have e1 : ∫ t in ε..(1 - ε), (t⁻¹ : ℝ) = Real.log ((1 - ε) / ε) :=
    integral_inv_of_pos h0 (by linarith)
  have e2 : ∫ t in ε..(1 - ε), ((t - 1)⁻¹ : ℝ) = -Real.log ((1 - ε) / ε) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x⁻¹) 1,
      integral_inv_of_neg (by linarith) (by linarith), ← Real.log_inv, inv_div,
      sub_sub_cancel_left, neg_div, ← div_neg, neg_sub]
  have i1 : IntervalIntegrable (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) volume ε (1 - ε) := by
    refine ContinuousOn.intervalIntegrable
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_inv₀.mono ?_))
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact (lt_of_lt_of_le h0 ht.1).ne'
  have i2 : IntervalIntegrable (fun t : ℝ => (((t - 1)⁻¹ : ℝ) : ℂ)) volume ε (1 - ε) := by
    refine ContinuousOn.intervalIntegrable (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_))
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have := ht.2
    show t - 1 ≠ 0
    linarith
  have e : ∀ t : ℝ, ℓ (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1
        (kzConnectionForm (t : ℂ) 1)) =
      ((t⁻¹ : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ℓ (ChordAlgebra.of ℂ (Fin 3) (chord 0 1))) +
        (((t - 1)⁻¹ : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ℓ (ChordAlgebra.of ℂ (Fin 3) (chord 1 2))) := by
    intro t
    rw [component_kzConnectionForm, if_pos rfl, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  simp only [e]
  rw [intervalIntegral.integral_add (i1.mul_const _) (i2.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, e1, e2]
  push_cast
  ring

end Integral

end StrandChord
