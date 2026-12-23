import Canon.Skein.Teichmuller.Penner
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section

open Hyperboloid Hyperboloid.FuchsianAction
open scoped Matrix

namespace SkeinTeichmullerPennerSanity

/-- The hyperboloid model `SpaceForm.quadricSheet (-1) 2` is `{⟨ξ, ξ⟩ = 1, ξ₀ > 0}` for FG's form.
Catalogue: qt-def-horocycle-hyperboloid-model. -/
theorem mem_quadricSheet_iff (ξ : Fin 3 → ℝ) :
    ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2 ↔ mostlyMinusPairing ξ ξ = 1 ∧ 0 < ξ 0 := by
  have hne : (-1 : SignType) ≠ 1 := by decide
  change (ξ 0 ^ 2 + ((-1 : SignType) : ℝ) * ∑ i : Fin 2, ξ i.succ ^ 2 = 1 ∧
    ((-1 : SignType) ≠ 1 → 0 < ξ 0)) ↔ _
  rw [SignType.coe_neg_one, Fin.sum_univ_two, mostlyMinusPairing_apply]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨by linear_combination h, h' hne⟩
  · rintro ⟨h, h'⟩
    exact ⟨by linear_combination h, fun _ => h'⟩

/-- The module docstring's identification: on the diagonal, FG's form is minus the library's
Lorentzian quadratic form `SpaceForm.metricForm (-1) 2 = -x₀² + x₁² + x₂²`.
Catalogue: qt-def-horocycle-hyperboloid-model. -/
theorem mostlyMinusPairing_self (x : Fin 3 → ℝ) :
    mostlyMinusPairing x x = -SpaceForm.metricForm (-1) 2 x := by
  simp [SpaceForm.metricForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  ring

/-- The form is symmetric. -/
theorem pairing_comm (x y : Fin 3 → ℝ) : mostlyMinusPairing x y = mostlyMinusPairing y x := by
  simp only [mostlyMinusPairing_apply]; ring

/-- The form on multiples. -/
theorem pairing_smul_smul (u v : ℝ) (x y : Fin 3 → ℝ) :
    mostlyMinusPairing (u • x) (v • y) = u * v * mostlyMinusPairing x y := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Outside the disc of `h_x`. -/
theorem notMem_horoball_iff {x q : Fin 3 → ℝ} (hq : q ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    q ∉ horoball x ↔ 1 ≤ mostlyMinusPairing q x := by
  simp only [horoball, Set.mem_ofPred_eq, not_and, not_lt]
  exact ⟨fun h => h hq, fun h _ => h⟩

/-- The signed distance of two horocycles is `log(⟨x, x'⟩ / 2)`, as a relation. -/
theorem isHorocycleSignedDist_iff {x x' : Fin 3 → ℝ} (hx : x ∈ futureNullCone)
    (hx' : x' ∈ futureNullCone) (ha : 0 < mostlyMinusPairing x x') (r : ℝ) :
    IsHorocycleSignedDist x x' r ↔ r = Real.log (mostlyMinusPairing x x' / 2) := by
  have hxx : mostlyMinusPairing x x = 0 := hx.1
  have hx'x' : mostlyMinusPairing x' x' = 0 := hx'.1
  have hx'x : mostlyMinusPairing x' x = mostlyMinusPairing x x' := pairing_comm x' x
  have expand : ∀ (α β : ℝ) (z : Fin 3 → ℝ), mostlyMinusPairing (α • x + β • x') z =
      α * mostlyMinusPairing x z + β * mostlyMinusPairing x' z := by
    intro α β z
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have expand' : ∀ (α β : ℝ) (z : Fin 3 → ℝ), mostlyMinusPairing z (α • x + β • x') =
      α * mostlyMinusPairing z x + β * mostlyMinusPairing z x' := by
    intro α β z; simp only [map_add, map_smul, smul_eq_mul]
  set a := mostlyMinusPairing x x' with ha_def
  have hL : Real.cosh (Real.log (a / 2)) = a / 4 + 1 / a := by
    rw [Real.cosh_log (by positivity)]; field_simp; ring
  have hsignL : 0 ≤ Real.log (a / 2) ↔ 1 ≤ a / 2 := Real.log_nonneg_iff (by positivity)
  constructor
  · rintro ⟨p, ⟨⟨hpH, hpx⟩, -, hpspan⟩, q, ⟨⟨hqH, hqx'⟩, -, hqspan⟩, hcosh, hsign⟩
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hpspan
    obtain ⟨γ, δ, rfl⟩ := Submodule.mem_span_pair.mp hqspan
    rw [notMem_horoball_iff hqH] at hsign
    rw [mem_quadricSheet_iff] at hpH hqH
    simp only [expand, expand', hxx, hx'x', hx'x] at hpH hqH hpx hqx' hcosh hsign
    have hβ : β = 1 / a := by rw [eq_div_iff ha.ne']; linear_combination hpx
    have hγ : γ = 1 / a := by rw [eq_div_iff ha.ne']; linear_combination hqx'
    have hα : α = 1 / 2 := by linear_combination (hpH.1 - 2 * α * hpx) / 2
    have hδ : δ = 1 / 2 := by linear_combination (hqH.1 - 2 * δ * hqx') / 2
    subst hα hβ hγ hδ
    have hc : Real.cosh r = Real.cosh (Real.log (a / 2)) := by
      rw [hL, hcosh]; field_simp; ring
    have habs : |r| = |Real.log (a / 2)| :=
      le_antisymm (Real.cosh_le_cosh.mp hc.le) (Real.cosh_le_cosh.mp hc.ge)
    have hs : 0 ≤ r ↔ 0 ≤ Real.log (a / 2) := by
      rw [hsign, hsignL]; constructor <;> intro h <;> linarith
    rcases abs_eq_abs.mp habs with h | h
    · exact h
    · rcases le_or_gt 0 r with hr | hr
      · have := hs.mp hr; linarith
      · have : ¬ 0 ≤ Real.log (a / 2) := fun h' => (not_le.mpr hr) (hs.mpr h'); linarith
  · rintro rfl
    have hpH : (1 / 2 : ℝ) • x + (1 / a) • x' ∈ SpaceForm.quadricSheet (-1 : SignType) 2 := by
      rw [mem_quadricSheet_iff]
      refine ⟨?_, ?_⟩
      · simp only [expand, expand', hxx, hx'x', hx'x]; field_simp; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_pos (mul_pos (by norm_num) hx.2) (mul_pos (by positivity) hx'.2)
    have hqH : (1 / a) • x + (1 / 2 : ℝ) • x' ∈ SpaceForm.quadricSheet (-1 : SignType) 2 := by
      rw [mem_quadricSheet_iff]
      refine ⟨?_, ?_⟩
      · simp only [expand, expand', hxx, hx'x', hx'x]; field_simp; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_pos (mul_pos (by positivity) hx.2) (mul_pos (by norm_num) hx'.2)
    refine ⟨_, ⟨⟨hpH, ?_⟩, hpH, Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩⟩,
      _, ⟨⟨hqH, ?_⟩, hqH, Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩⟩, ?_, ?_⟩
    · simp only [expand, hxx, hx'x, mul_zero, zero_add]; field_simp
    · simp only [expand, hx'x', ← ha_def, mul_zero, add_zero]; field_simp
    · rw [hL]; simp only [expand, expand', hxx, hx'x', hx'x, ← ha_def]; field_simp; ring
    · rw [notMem_horoball_iff hqH, hsignL]; simp only [expand, hxx, hx'x]
      constructor <;> intro h <;> linarith

/-- The signed distance between the horocycles of future null vectors `x`, `x'` on distinct rays is
`log(⟨x, x'⟩ / 2)`: positive exactly when the discs are disjoint, decreasing by `log t` when `x` is
replaced by `x / t`.
Catalogue: qt-def-horocycle-hyperboloid-model. -/
theorem horocycleSignedDist_eq_log {x x' : Fin 3 → ℝ} (hx : x ∈ futureNullCone)
    (hx' : x' ∈ futureNullCone) (ha : 0 < mostlyMinusPairing x x') :
    horocycleSignedDist x x' = Real.log (mostlyMinusPairing x x' / 2) := by
  have hu : ∃! r, IsHorocycleSignedDist x x' r :=
    ⟨_, (isHorocycleSignedDist_iff hx hx' ha _).2 rfl,
      fun r hr => (isHorocycleSignedDist_iff hx hx' ha r).1 hr⟩
  rw [horocycleSignedDist, dif_pos hu]
  exact (isHorocycleSignedDist_iff hx hx' ha _).1 hu.exists.choose_spec

/-- Degenerate case: a horocycle and itself (concentric horocycles) have infinitely many common
perpendiculars, none in `idealGeodesic x x = ∅`, so the signed distance takes the decided junk
value `0`.
Catalogue: qt-def-horocycle-hyperboloid-model. -/
theorem horocycleSignedDist_self {x : Fin 3 → ℝ} (hx : x ∈ futureNullCone) :
    idealGeodesic x x = ∅ ∧ horocycleSignedDist x x = 0 := by
  have hgeo : idealGeodesic x x = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ξ hξ => ?_
    obtain ⟨hH, hspan⟩ := hξ
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hspan
    rw [mem_quadricSheet_iff, ← add_smul, pairing_smul_smul, hx.1, mul_zero] at hH
    exact zero_ne_one hH.1
  refine ⟨hgeo, ?_⟩
  have hno : ¬ ∃! r, IsHorocycleSignedDist x x r := by
    rintro ⟨r, ⟨p, hp, -⟩, -⟩
    rw [hgeo, Set.inter_empty] at hp
    exact hp
  rw [horocycleSignedDist, dif_neg hno]

/-- The signed distance takes every real value, and is invariant under the linear
isometries of `⟨·,·⟩` preserving the future cone (so independent of the chosen lift).
Catalogue: qt-def-horocycle-hyperboloid-model. -/
theorem horocycleSignedDist_test :
    (∀ r : ℝ, ∃ x ∈ futureNullCone, ∃ x' ∈ futureNullCone, horocycleSignedDist x x' = r) ∧
    ∀ (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (x x' : Fin 3 → ℝ),
      (∀ u v, mostlyMinusPairing (A u) (A v) = mostlyMinusPairing u v) →
      x ∈ futureNullCone → x' ∈ futureNullCone → 0 < mostlyMinusPairing x x' →
      0 < A x 0 → 0 < A x' 0 → horocycleSignedDist (A x) (A x') = horocycleSignedDist x x' := by
  refine ⟨fun r => ?_, fun A x x' hA hx hx' ha hAx hAx' => ?_⟩
  · have he := Real.exp_pos r
    have hx : (![1, 1, 0] : Fin 3 → ℝ) ∈ futureNullCone := ⟨by simp, by simp⟩
    have hx' : (![Real.exp r, -Real.exp r, 0] : Fin 3 → ℝ) ∈ futureNullCone :=
      ⟨by simp, by simpa using he⟩
    refine ⟨_, hx, _, hx', ?_⟩
    rw [horocycleSignedDist_eq_log hx hx' (by simp; linarith)]
    simp
  · rw [horocycleSignedDist_eq_log ⟨by rw [hA]; exact hx.1, hAx⟩ ⟨by rw [hA]; exact hx'.1, hAx'⟩
      (by rw [hA]; exact ha), hA, horocycleSignedDist_eq_log hx hx' ha]

/-- The horocycle of `(1, 1, 0)` is the orbit `{(1 + s²/2, s²/2, s)}` of the parabolics fixing its
centre: it passes through `(1, 0, 0)`, and it is a full curve (not a point, not empty).
Catalogue: qt-def-horocycle-hyperboloid-model. -/
theorem horocycle_eq_range :
    horocycle ![1, 1, 0] = Set.range fun s : ℝ => ![1 + s ^ 2 / 2, s ^ 2 / 2, s] := by
  ext ξ
  simp only [horocycle, Set.mem_ofPred_eq, mem_quadricSheet_iff, mostlyMinusPairing_apply,
    Set.mem_range]
  constructor
  · rintro ⟨⟨h1, -⟩, h⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, mul_zero, sub_zero] at h
    have e0 : ξ 0 = 1 + ξ 2 ^ 2 / 2 := by linear_combination (h1 - (ξ 0 + ξ 1) * h + h) / 2
    have e1 : ξ 1 = ξ 2 ^ 2 / 2 := by linear_combination (h1 - (ξ 0 + ξ 1) * h - h) / 2
    refine ⟨ξ 2, ?_⟩
    ext i; fin_cases i <;> simp [e0, e1]
  · rintro ⟨s, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact ⟨⟨by ring, by positivity⟩, by ring⟩

/-- Inside the printed domain and at its edge: the tangent horocycles of `(1, 1, 0)` and
`(1, −1, 0)` (`⟨x, x'⟩ = 2`) are at signed distance `0`, and so, by the junk value, is a horocycle
and itself: the value `0` alone does not tell the two apart.
Catalogue: qt-def-horocycle-hyperboloid-model. -/
theorem horocycleSignedDist_tangent_eq_self :
    horocycleSignedDist ![1, 1, 0] ![1, -1, 0] = 0 ∧
      horocycleSignedDist ![1, 1, 0] ![1, 1, 0] = 0 := by
  have hx : (![1, 1, 0] : Fin 3 → ℝ) ∈ futureNullCone := ⟨by simp only [mostlyMinusPairing_apply,
      Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, sub_self, Matrix.cons_val,
          mul_zero], by simp only [Fin.isValue, Matrix.cons_val_zero, zero_lt_one]⟩
  have hx' : (![1, -1,
      0] : Fin 3 → ℝ) ∈ futureNullCone := ⟨by simp only [mostlyMinusPairing_apply, Fin.isValue,
          Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, mul_neg, neg_neg, sub_self,
              Matrix.cons_val, mul_zero], by simp only [Fin.isValue, Matrix.cons_val_zero,
                  zero_lt_one]⟩
  refine ⟨?_, (horocycleSignedDist_self hx).2⟩
  rw [horocycleSignedDist_eq_log hx hx' (by simp only [mostlyMinusPairing_apply, Fin.isValue,
      Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, mul_neg, sub_neg_eq_add, Matrix.cons_val, mul_zero, sub_zero, pos_add_self_iff, zero_lt_one])]
  simp only [mostlyMinusPairing_apply, Fin.isValue, Matrix.cons_val_zero, mul_one,
      Matrix.cons_val_one, mul_neg, sub_neg_eq_add, Matrix.cons_val, mul_zero, sub_zero, add_self_div_two, Real.log_one]

/-- Dictionary for FG's (11.3): moving `h_x` towards its centre (`x ↦ t x`, `t > 0`) shifts the
signed distance by `log t`; so it is not `½ log ⟨x, x'⟩` (which shifts by `½ log t`). At the
tangent pair `(1, 1, 0)`, `(1, −1, 0)` the printed (11.3) gives `½ log 2 ≠ 0`.
Catalogue: qt-def-horocycle-hyperboloid-model. -/
theorem horocycleSignedDist_smul_left {x x' : Fin 3 → ℝ} (hx : x ∈ futureNullCone)
    (hx' : x' ∈ futureNullCone) (ha : 0 < mostlyMinusPairing x x') {t : ℝ} (ht : 0 < t) :
    horocycleSignedDist (t • x) x' = horocycleSignedDist x x' + Real.log t ∧
      horocycleSignedDist ![1, 1, 0] ![1, -1, 0] ≠
        1 / 2 * Real.log (mostlyMinusPairing ![1, 1, 0] ![1, -1, 0]) := by
  refine ⟨?_, ?_⟩
  · have htx : t • x ∈ futureNullCone := ⟨by rw [pairing_smul_smul, hx.1, mul_zero],
      by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos ht hx.2⟩
    have hpair : mostlyMinusPairing (t • x) x' = t * mostlyMinusPairing x x' := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [horocycleSignedDist_eq_log htx hx' (by rw [hpair]; positivity),
      horocycleSignedDist_eq_log hx hx' ha, hpair, mul_div_assoc,
      Real.log_mul ht.ne' (by positivity), add_comm]
  · rw [horocycleSignedDist_tangent_eq_self.1]
    have h2 : mostlyMinusPairing ![1, 1, 0] ![1, -1,
        0] = (2 : ℝ) := by simp only [mostlyMinusPairing_apply, Fin.isValue, Matrix.cons_val_zero,
            mul_one, Matrix.cons_val_one, mul_neg, sub_neg_eq_add, Matrix.cons_val, mul_zero, sub_zero]; norm_num
    rw [h2]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    intro h; linarith

/-- The hyperbolic plane `𝐇/1` (no cusps). -/
def trivialAction : FuchsianAction Unit where
  toHom := 1
  det_eq_one _ := by simp
  pairing_apply _ _ _ := by simp
  apply_mem _ ξ hξ := by simpa using hξ
  eq_one_of_apply_eq _ _ _ _ := Subsingleton.elim _ _
  finite_setOf _ _ _ := Set.toFinite _

/-- Degenerate case: the hyperbolic plane, with no punctures, has exactly one decoration, the empty
one.
Catalogue: qt-def-penner-decoration-of-a-hyperbolic-surface. -/
theorem trivialAction_decoration :
    Nonempty trivialAction.Decoration ∧ ∀ d : trivialAction.Decoration, d.vectors = ∅ := by
  have hc : trivialAction.cuspVectors = ∅ := by
    ext x
    simp only [cuspVectors, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro - ⟨g, hg, -⟩
    exact hg (Subsingleton.elim _ _)
  refine ⟨⟨⟨∅, Set.empty_subset _, fun x hx => ?_, fun _ x hx => ?_⟩⟩,
    fun d => Set.eq_empty_of_subset_empty (by rw [← hc]; exact d.subset_cuspVectors)⟩
  · rw [hc] at hx; exact absurd hx (Set.notMem_empty x)
  · exact absurd hx (Set.notMem_empty x)

/-- The parabolic `P_k` fixing `(1, 1, 0)`: in the coordinates `u = ξ₀ − ξ₁`,
`w = ξ₀ + ξ₁`, `y = ξ₂` it is `u ↦ u`, `y ↦ y + k u`, `w ↦ w + 2k y + k² u`. -/
def parabolicMatrix (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + k ^ 2 / 2, -(k ^ 2 / 2), k; k ^ 2 / 2, 1 - k ^ 2 / 2, k; k, -k, 1]

theorem parabolicMatrix_mulVec (k : ℝ) (ξ : Fin 3 → ℝ) : parabolicMatrix k *ᵥ ξ =
    ![ξ 0 + k * ξ 2 + k ^ 2 / 2 * (ξ 0 - ξ 1), ξ 1 + k * ξ 2 + k ^ 2 / 2 * (ξ 0 - ξ 1),
      ξ 2 + k * (ξ 0 - ξ 1)] := by
  ext i; fin_cases i <;> simp [parabolicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

theorem parabolicMatrix_mul (k l : ℝ) :
    parabolicMatrix k * parabolicMatrix l = parabolicMatrix (k + l) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [parabolicMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem det_parabolicMatrix (k : ℝ) : (parabolicMatrix k).det = 1 := by
  simp [parabolicMatrix, Matrix.det_fin_three]; ring

/-- `k ↦ P_k`. -/
def parabolicHom : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℝ where
  toFun g := ⟨parabolicMatrix (Multiplicative.toAdd g : ℤ), det_parabolicMatrix _⟩
  map_one' := by
    apply Subtype.ext
    change parabolicMatrix ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = 1
    rw [toAdd_one, Int.cast_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [parabolicMatrix]
  map_mul' g h := by
    apply Subtype.ext
    change parabolicMatrix _ = parabolicMatrix _ * parabolicMatrix _
    rw [parabolicMatrix_mul, toAdd_mul, Int.cast_add]

theorem parabolic_apply (g : Multiplicative ℤ) (ξ : Fin 3 → ℝ) :
    (Matrix.SpecialLinearGroup.toLin'.comp parabolicHom) g ξ =
      parabolicMatrix (Multiplicative.toAdd g : ℤ) *ᵥ ξ := by
  rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply]; rfl

/-- `ξ₀ − ξ₁ > 0` on `𝐇`. -/
theorem sub_pos_of_mem {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    0 < ξ 0 - ξ 1 := by
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ
  nlinarith [hξ.1, hξ.2, sq_nonneg (ξ 2), sq_nonneg (ξ 0 + ξ 1)]

/-- The cusp cylinder `𝐇/⟨P⟩`, a complete hyperbolic surface with one cusp. -/
def parabolicAction : FuchsianAction (Multiplicative ℤ) where
  toHom := Matrix.SpecialLinearGroup.toLin'.comp parabolicHom
  det_eq_one g := by
    rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_to_linearMap, LinearMap.det_toLin']
    exact (parabolicHom g).2
  pairing_apply g x y := by
    rw [parabolic_apply, parabolic_apply, parabolicMatrix_mulVec, parabolicMatrix_mulVec]
    simp only [mostlyMinusPairing_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  apply_mem g ξ hξ := by
    have hu := sub_pos_of_mem hξ
    rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ ⊢
    rw [parabolic_apply, parabolicMatrix_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    set k : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ)
    refine ⟨by linear_combination hξ.1, ?_⟩
    have key : 2 * (ξ 0 - ξ 1) * (ξ 0 + k * ξ 2 + k ^ 2 / 2 * (ξ 0 - ξ 1)) =
        (ξ 0 - ξ 1) ^ 2 + 1 + (ξ 2 + k * (ξ 0 - ξ 1)) ^ 2 := by linear_combination hξ.1
    have hprod : 0 < 2 * (ξ 0 - ξ 1) * (ξ 0 + k * ξ 2 + k ^ 2 / 2 * (ξ 0 - ξ 1)) := by
      rw [key]; positivity
    exact pos_of_mul_pos_right hprod (by linarith)
  eq_one_of_apply_eq g ξ hξ h := by
    have hu := sub_pos_of_mem hξ
    have h2 := congrFun h 2
    rw [parabolic_apply, parabolicMatrix_mulVec] at h2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    have hk : ((Multiplicative.toAdd g : ℤ) : ℝ) = 0 := by
      have : ((Multiplicative.toAdd g : ℤ) : ℝ) * (ξ 0 - ξ 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hu.ne'
    exact toAdd_eq_zero.mp (Int.cast_eq_zero.mp hk)
  finite_setOf K hK hc := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨ξm, hξm, hmin⟩ := hc.exists_isMinOn hne
      (f := fun ξ : Fin 3 → ℝ => ξ 0 - ξ 1) (by fun_prop)
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := fun ξ : Fin 3 → ℝ => ξ 2) (by fun_prop)
    have hm : 0 < ξm 0 - ξm 1 := sub_pos_of_mem (hK hξm)
    set m := ξm 0 - ξm 1
    refine ((Set.finite_Icc (-⌈2 * C / m⌉) ⌈2 * C / m⌉).image Multiplicative.ofAdd).subset ?_
    rintro g ⟨_, ⟨ξ, hξK, rfl⟩, hK'⟩
    have h1 := hC ξ hξK
    have h2 := hC _ hK'
    simp only [Real.norm_eq_abs] at h1 h2
    rw [parabolic_apply, parabolicMatrix_mulVec] at h2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    have hu : m ≤ ξ 0 - ξ 1 := hmin hξK
    set k : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ) with hk_def
    have hk : |k| * (ξ 0 - ξ 1) ≤ 2 * C := by
      have h3 : |k * (ξ 0 - ξ 1)| ≤ 2 * C := by
        calc |k * (ξ 0 - ξ 1)| = |(ξ 2 + k * (ξ 0 - ξ 1)) - ξ 2| := by ring_nf
          _ ≤ |ξ 2 + k * (ξ 0 - ξ 1)| + |ξ 2| := abs_sub _ _
          _ ≤ 2 * C := by linarith
      rwa [abs_mul, abs_of_pos (hm.trans_le hu)] at h3
    have hk' : |k| ≤ 2 * C / m := by
      rw [le_div_iff₀ hm]; nlinarith [abs_nonneg k]
    have hceil := Int.le_ceil (2 * C / m)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hk'
    refine ⟨Multiplicative.toAdd g, ⟨?_, ?_⟩, rfl⟩
    · exact_mod_cast (show ((-⌈2 * C / m⌉ : ℤ) : ℝ) ≤ ((Multiplicative.toAdd g : ℤ) : ℝ) by
        push_cast; linarith [hk_def])
    · exact_mod_cast (show ((Multiplicative.toAdd g : ℤ) : ℝ) ≤ ((⌈2 * C / m⌉ : ℤ) : ℝ) by
        linarith [hk_def])

/-- The cusp vectors of the cusp cylinder are the positive multiples of `(1, 1, 0)`. -/
theorem mem_cuspVectors_parabolic {x : Fin 3 → ℝ} :
    x ∈ parabolicAction.cuspVectors ↔ 0 < x 0 ∧ x 1 = x 0 ∧ x 2 = 0 := by
  constructor
  · rintro ⟨⟨-, hpos⟩, g, hg, hfix⟩
    have hk : ((Multiplicative.toAdd g : ℤ) : ℝ) ≠ 0 := by
      rw [Int.cast_ne_zero]; exact fun h => hg (toAdd_eq_zero.mp h)
    change (Matrix.SpecialLinearGroup.toLin'.comp parabolicHom) g x = x at hfix
    rw [parabolic_apply, parabolicMatrix_mulVec] at hfix
    have h0 := congrFun hfix 0
    have h2 := congrFun hfix 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h2
    have e1 : x 0 - x 1 = 0 :=
      (mul_eq_zero.mp
        (by linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) * (x 0 - x 1) = 0)).resolve_left hk
    rw [e1, mul_zero, add_zero] at h0
    have e2 : x 2 = 0 :=
      (mul_eq_zero.mp (by linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) * x 2 = 0)).resolve_left hk
    exact ⟨hpos, by linarith, e2⟩
  · rintro ⟨hpos, h1, h2⟩
    refine ⟨⟨by simp [h1, h2], hpos⟩, Multiplicative.ofAdd 1, by decide, ?_⟩
    change (Matrix.SpecialLinearGroup.toLin'.comp parabolicHom) _ x = x
    rw [parabolic_apply, parabolicMatrix_mulVec]
    ext i; fin_cases i <;> simp [h1, h2]

/-- The cusp cylinder has a decoration with any prescribed horocycle `h_{(t, t, 0)}`, `t > 0`, at
its cusp (decorations of a once-cusped surface form a copy of `ℝ_{>0}`).
Catalogue: qt-def-penner-decoration-of-a-hyperbolic-surface. -/
theorem exists_decoration_parabolic (t : ℝ) (ht : 0 < t) :
    ∃ d : parabolicAction.Decoration, d.vectors = {![t, t, 0]} := by
  have hv : (![t, t, 0] : Fin 3 → ℝ) ∈ parabolicAction.cuspVectors :=
    mem_cuspVectors_parabolic.mpr ⟨by simpa using ht, by simp, by simp⟩
  refine ⟨⟨{![t, t, 0]}, ?_, fun x hx => ?_, fun g y hy => ?_⟩, rfl⟩
  · rintro y rfl; exact hv
  · obtain ⟨hpos, h1, h2⟩ := mem_cuspVectors_parabolic.mp hx
    have hx0 : x 0 ≠ 0 := hpos.ne'
    refine ⟨t / x 0, ⟨div_pos ht hpos, ?_⟩, fun s hs' => ?_⟩
    · rw [Set.mem_singleton_iff]
      ext i; fin_cases i <;> simp [h1, h2] <;> field_simp
    · obtain ⟨-, hs⟩ := hs'
      rw [Set.mem_singleton_iff] at hs
      have := congrFun hs 0
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this
      rw [eq_div_iff hpos.ne']; exact this
  · rw [Set.mem_singleton_iff] at hy ⊢
    subst hy
    change (Matrix.SpecialLinearGroup.toLin'.comp parabolicHom) _ _ = _
    rw [parabolic_apply, parabolicMatrix_mulVec]
    ext i; fin_cases i <;> simp

/-- Non-instance: two horocycles at the one cusp of the cusp cylinder (the lifts `h_{(1,1,0)}` and
`h_{(2,2,0)}`) do not form a decoration.
Catalogue: qt-def-penner-decoration-of-a-hyperbolic-surface. -/
theorem not_decoration_two_horocycles :
    ¬ ∃ d : parabolicAction.Decoration, d.vectors = {![1, 1, 0], ![2, 2, 0]} := by
  rintro ⟨d, hd⟩
  have hx : (![1, 1, 0] : Fin 3 → ℝ) ∈ parabolicAction.cuspVectors :=
    mem_cuspVectors_parabolic.mpr ⟨by simp, by simp, by simp⟩
  obtain ⟨t, -, ht⟩ := d.existsUnique_smul_mem _ hx
  have h1 := ht 1 ⟨one_pos, by rw [hd, one_smul]; exact Or.inl rfl⟩
  have h2 := ht 2 ⟨two_pos, by
    rw [hd]; right; rw [Set.mem_singleton_iff]; ext i; fin_cases i <;> simp⟩
  linarith

/-- Non-instance: the half-turn about `(1, 0, 0)` generating `ℤ/2` is not the deck group of a
hyperbolic surface (it fixes a point of `𝐇`).
Catalogue: qt-def-penner-decoration-of-a-hyperbolic-surface. -/
theorem not_fuchsian_halfTurn : ¬ ∃ ρ : FuchsianAction (Multiplicative (ZMod 2)),
    ∀ ξ, ρ.toHom (Multiplicative.ofAdd 1) ξ = ![ξ 0, -ξ 1, -ξ 2] := by
  rintro ⟨ρ, hρ⟩
  have h := ρ.eq_one_of_apply_eq (Multiplicative.ofAdd 1) ![1, 0, 0]
    (by rw [mem_quadricSheet_iff]; simp) (by rw [hρ]; ext i; fin_cases i <;> simp)
  exact absurd h (by decide)

/-- Non-instance: the cusp cylinder `𝐇/⟨P⟩` (`P` the parabolic fixing `(1, 1, 0)`, written out)
is no surface with punctures of finite area: all its cusp rays are the one ray of `(1, 1, 0)`, so
no ideal triangle has cusp corners (its funnel end has infinite area).
Catalogue: qt-def-penner-decoration-of-a-hyperbolic-surface. -/
theorem not_puncturedFuchsian_parabolic : ¬ ∃ ρ : PuncturedFuchsianAction (Multiplicative ℤ),
    ∀ g ξ, ρ.toHom g ξ = ![ξ 0 + (Multiplicative.toAdd g : ℤ) * ξ 2 +
      ((Multiplicative.toAdd g : ℤ) : ℝ) ^ 2 / 2 * (ξ 0 - ξ 1),
      ξ 1 + (Multiplicative.toAdd g : ℤ) * ξ 2 +
      ((Multiplicative.toAdd g : ℤ) : ℝ) ^ 2 / 2 * (ξ 0 - ξ 1),
      ξ 2 + (Multiplicative.toAdd g : ℤ) * (ξ 0 - ξ 1)] := by
  rintro ⟨ρ, hρ⟩
  obtain ⟨D, -, hD, hcov⟩ := ρ.isPuncturedFiniteArea.exists_idealCover
  obtain ⟨c, hc, -⟩ := hcov ![1, 0,
      0] (by rw [mem_quadricSheet_iff]; simp only [mostlyMinusPairing_apply, Fin.isValue,
          Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, mul_zero, sub_zero, Matrix.cons_val, zero_lt_one, and_self])
  have hcusp : ∀ x ∈ ρ.cuspVectors, x 1 = x 0 ∧ x 2 = 0 := by
    rintro x ⟨-, g, hg, hfix⟩
    have hk : ((Multiplicative.toAdd g : ℤ) : ℝ) ≠ 0 := by
      rw [Int.cast_ne_zero]; exact fun h => hg (toAdd_eq_zero.mp h)
    rw [hρ] at hfix
    have h0 := congrFun hfix 0
    have h2 := congrFun hfix 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h2
    have e1 : x 0 - x 1 = 0 :=
      (mul_eq_zero.mp
        (by linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) * (x 0 - x 1) = 0)).resolve_left hk
    rw [e1, mul_zero, add_zero] at h0
    have e2 : x 2 = 0 :=
      (mul_eq_zero.mp (by linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) * x 2 = 0)).resolve_left hk
    exact ⟨by linarith, e2⟩
  obtain ⟨h0c, hpos⟩ := hD c hc 0
  obtain ⟨a1, a2⟩ := hcusp _ h0c
  obtain ⟨b1, b2⟩ := hcusp _ (hD c hc 1).1
  rw [show (0 : Fin 3) + 1 = 1 from rfl, mostlyMinusPairing_apply, a1, a2, b1, b2] at hpos
  linarith

/-- Near miss: the cusp cylinder has all the other clauses of a punctured surface of finite area:
its deck group `ℤ` is finitely generated, and its cusp rays form one orbit.
Catalogue: qt-def-penner-decoration-of-a-hyperbolic-surface. -/
theorem parabolic_fg_cuspOrbits : Group.FG (Multiplicative ℤ) ∧
    ∃ F : Set (Fin 3 → ℝ), F.Finite ∧ F.Nonempty ∧ F ⊆ parabolicAction.cuspVectors ∧
      ∀ x ∈ parabolicAction.cuspVectors, ∃ g, ∃ y ∈ F, ∃ t : ℝ, 0 < t ∧
        parabolicAction.toHom g x = t • y := by
  refine ⟨inferInstance, {![1, 1, 0]}, Set.finite_singleton _, Set.singleton_nonempty _, ?_, ?_⟩
  · rintro y rfl; exact mem_cuspVectors_parabolic.mpr ⟨by simp only [Nat.succ_eq_add_one,
      Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, zero_lt_one],
          by simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
              Matrix.cons_val_zero], by simp only [Nat.succ_eq_add_one, Nat.reduceAdd,
                  Fin.isValue, Matrix.cons_val]⟩
  · intro x hx
    obtain ⟨hpos, h1, h2⟩ := mem_cuspVectors_parabolic.mp hx
    refine ⟨1, _, rfl, x 0, hpos, ?_⟩
    rw [map_one]
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, LinearEquiv.coe_one, id_eq,
        Nat.succ_eq_add_one, Nat.reduceAdd, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one, Fin.mk_one, h1, Matrix.cons_val_one, Fin.reduceFinMk, h2, Matrix.cons_val, mul_zero]

namespace Gamma2

open scoped MatrixGroups

/-- `Γ(2)/{±1}` inside `SL(2, ℤ)`: off-diagonal entries even, diagonal entries `≡ 1` mod `4`. -/
def level2 : Subgroup SL(2, ℤ) where
  carrier := {M | ∃ i j k l : ℤ, M 0 0 = 4 * i + 1 ∧ M 1 1 = 4 * j + 1 ∧ M 0 1 = 2 * k ∧
    M 1 0 = 2 * l}
  one_mem' := ⟨0, 0, 0, 0, by simp⟩
  mul_mem' := by
    rintro M N ⟨i, j, k, l, h00, h11, h01, h10⟩ ⟨i', j', k', l', h00', h11', h01', h10'⟩
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, h00, h11, h01, h10, h00', h11', h01', h10']
    exact ⟨4 * i * i' + i + i' + k * l', 4 * j * j' + j + j' + l * k',
      4 * i * k' + k' + k * (4 * j' + 1), l * (4 * i' + 1) + (4 * j + 1) * l',
      by ring, by ring, by ring, by ring⟩
  inv_mem' := by
    rintro M ⟨i, j, k, l, h00, h11, h01, h10⟩
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one,
      h00, h11, h01, h10]
    exact ⟨j, i, -k, -l, by ring, by ring, by ring, by ring⟩

theorem level2_entries (g : level2) : ∃ i j k l : ℤ, (g : SL(2, ℤ)) 0 0 = 4 * i + 1 ∧
    (g : SL(2, ℤ)) 1 1 = 4 * j + 1 ∧ (g : SL(2, ℤ)) 0 1 = 2 * k ∧ (g : SL(2, ℤ)) 1 0 = 2 * l :=
  g.2

theorem level2_det (g : level2) :
    (g : SL(2, ℤ)) 0 0 * (g : SL(2, ℤ)) 1 1 - (g : SL(2, ℤ)) 0 1 * (g : SL(2, ℤ)) 1 0 = 1 := by
  have := (g : SL(2, ℤ)).2
  rwa [Matrix.det_fin_two] at this

theorem level2_ext {g h : level2} (H : ∀ i j, (g : SL(2, ℤ)) i j = (h : SL(2, ℤ)) i j) :
    g = h :=
  Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ H)

/-- An element of `level2` with vanishing off-diagonal entries is `1`. -/
theorem level2_eq_one {g : level2} (hb : (g : SL(2, ℤ)) 0 1 = 0) (hc : (g : SL(2, ℤ)) 1 0 = 0) :
    g = 1 := by
  obtain ⟨i, j, -, -, h00, h11, -, -⟩ := level2_entries g
  have hd := level2_det g
  rw [hb, hc, mul_zero, sub_zero] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨ha, hd'⟩ | ⟨ha, -⟩
  · refine level2_ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [ha, hd', hb, hc]
  · omega

/-- `1 ≤ a²` for an odd integer `a`. -/
theorem one_le_sq_of_odd {a : ℤ} (k : ℤ) (h : a = 2 * k + 1) : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ a ^ 2 := by
    rcases le_or_gt k (-1) with hk | hk
    · nlinarith
    · nlinarith
  exact_mod_cast this

/-- The symmetric square of `M = [[a, b], [c, d]]` on forms `[[ξ₀ + ξ₁, ξ₂], [ξ₂, ξ₀ − ξ₁]]`. -/
def symSqMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a : ℝ := M 0 0; let b : ℝ := M 0 1; let c : ℝ := M 1 0; let d : ℝ := M 1 1
  !![(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2, (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2, a * b + c * d;
    (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2, (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2, a * b - c * d;
    a * c + b * d, a * c - b * d, a * d + b * c]

theorem symSqMatrix_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    symSqMatrix (M * N) = symSqMatrix M * symSqMatrix N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symSqMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

theorem symSqMatrix_one : symSqMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symSqMatrix]

theorem det_symSqMatrix (M : SL(2, ℤ)) : (symSqMatrix M).det = 1 := by
  have h := M.2
  rw [Matrix.det_fin_two] at h
  have h' : ((M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0) = 1 := by exact_mod_cast h
  simp only [symSqMatrix, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  set e := (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0
  linear_combination (e ^ 2 + e + 1) * h'

/-- The homomorphism `level2 → SL(3, ℝ)`. -/
def symSqHom : level2 →* Matrix.SpecialLinearGroup (Fin 3) ℝ where
  toFun g := ⟨symSqMatrix (g : SL(2, ℤ)), det_symSqMatrix _⟩
  map_one' := Subtype.ext (by simpa using symSqMatrix_one)
  map_mul' g h := Subtype.ext (by
    change symSqMatrix ((g : SL(2, ℤ)) * (h : SL(2, ℤ)) : SL(2, ℤ)) = _
    rw [Matrix.SpecialLinearGroup.coe_mul, symSqMatrix_mul]; rfl)

/-- The action in coordinates, `a, b, c, d` the entries of `g`. -/
theorem symSq_apply (g : level2) (ξ : Fin 3 → ℝ) :
    (Matrix.SpecialLinearGroup.toLin'.comp symSqHom) g ξ =
      let a : ℝ := (g : SL(2, ℤ)) 0 0; let b : ℝ := (g : SL(2, ℤ)) 0 1
      let c : ℝ := (g : SL(2, ℤ)) 1 0; let d : ℝ := (g : SL(2, ℤ)) 1 1
      ![(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 +
          (a * b + c * d) * ξ 2,
        (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * ξ 1 +
          (a * b - c * d) * ξ 2,
        (a * c + b * d) * ξ 0 + (a * c - b * d) * ξ 1 + (a * d + b * c) * ξ 2] := by
  rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply]
  change symSqMatrix (g : SL(2, ℤ)) *ᵥ ξ = _
  ext i
  fin_cases i <;> simp [symSqMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The coordinates of `symSqMatrix [[a, b], [c, d]] *ᵥ ξ`. -/
def sv (a b c d : ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 +
      (a * b + c * d) * ξ 2,
    (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * ξ 1 +
      (a * b - c * d) * ξ 2,
    (a * c + b * d) * ξ 0 + (a * c - b * d) * ξ 1 + (a * d + b * c) * ξ 2]

@[simp] theorem sv_zero (a b c d : ℝ) (ξ : Fin 3 → ℝ) : sv a b c d ξ 0 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 +
      (a * b + c * d) * ξ 2 := rfl

@[simp] theorem sv_one (a b c d : ℝ) (ξ : Fin 3 → ℝ) : sv a b c d ξ 1 =
    (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * ξ 0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * ξ 1 +
      (a * b - c * d) * ξ 2 := rfl

@[simp] theorem sv_two (a b c d : ℝ) (ξ : Fin 3 → ℝ) : sv a b c d ξ 2 =
    (a * c + b * d) * ξ 0 + (a * c - b * d) * ξ 1 + (a * d + b * c) * ξ 2 := rfl

/-- The entries of `g ∈ level2` as reals. -/
abbrev ent (g : level2) (i j : Fin 2) : ℝ := ((g : SL(2, ℤ)) i j : ℝ)

theorem ent_det (g : level2) : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
  exact_mod_cast level2_det g

theorem symSq_apply' (g : level2) (ξ : Fin 3 → ℝ) :
    (Matrix.SpecialLinearGroup.toLin'.comp symSqHom) g ξ =
      sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ := by
  rw [symSq_apply]; rfl

/-- On `𝐇`, `|ξ₁| < ξ₀`. -/
theorem lt_of_mem {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    ξ 1 < ξ 0 ∧ -ξ 0 < ξ 1 := by
  have h1 := sub_pos_of_mem hξ
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg (ξ 2)]

theorem pairing_sv (g : level2) (x y : Fin 3 → ℝ) :
    mostlyMinusPairing (sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) x)
      (sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) y) = mostlyMinusPairing x y := by
  have h := ent_det g
  simp only [mostlyMinusPairing_apply, sv_zero, sv_one, sv_two]
  set e := ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0
  linear_combination (e + 1) * (x 0 * y 0 - x 1 * y 1 - x 2 * y 2) * h

theorem sv_mem (g : level2) {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ ∈
      SpaceForm.quadricSheet (-1 : SignType) 2 := by
  have hp := lt_of_mem hξ
  have hdet := ent_det g
  rw [mem_quadricSheet_iff] at hξ ⊢
  refine ⟨by rw [pairing_sv]; exact hξ.1, ?_⟩
  have h1 := hξ.1
  rw [mostlyMinusPairing_apply] at h1
  simp only [sv_zero]
  set a := ent g 0 0; set b := ent g 0 1; set c := ent g 1 0; set d := ent g 1 1
  set p := ξ 0 + ξ 1; set r := ξ 2
  have hbd : 0 < b ^ 2 + d ^ 2 := by
    by_contra hle
    have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    rw [hb, hd] at hdet; linarith
  have key : p * (2 * ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * ξ 0 +
      (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * ξ 1 + (a * b + c * d) * ξ 2)) =
      (p * a + r * b) ^ 2 + (p * c + r * d) ^ 2 + (b ^ 2 + d ^ 2) := by
    simp only [p, r]; linear_combination (b ^ 2 + d ^ 2) * h1
  have hp0 : 0 < p := by simp only [p]; linarith
  by_contra hle; push Not at hle
  nlinarith [sq_nonneg (p * a + r * b), sq_nonneg (p * c + r * d)]

/-- The two rows of `g` against the form of `ξ`. -/
theorem row_bounds (a b p q r P : ℝ) (hpq : p * q - r ^ 2 = 1)
    (hP : P = a ^ 2 * p + 2 * a * b * r + b ^ 2 * q) : a ^ 2 ≤ q * P ∧ b ^ 2 ≤ p * P := by
  have e1 : q * P - a ^ 2 = (r * a + q * b) ^ 2 := by rw [hP]; linear_combination a ^ 2 * hpq
  have e2 : p * P - b ^ 2 = (p * a + r * b) ^ 2 := by rw [hP]; linear_combination b ^ 2 * hpq
  exact ⟨by nlinarith [sq_nonneg (r * a + q * b)], by nlinarith [sq_nonneg (p * a + r * b)]⟩

/-- `x y ≤ (2M)²` for `0 ≤ x, y < 2M`. -/
theorem mul_le_sq {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 2 * M) (hy' : y ≤ 2 * M) :
    x * y ≤ (2 * M) ^ 2 := by
  rw [sq]; exact mul_le_mul hx' hy' hy (hx.trans hx')

/-- The entries of `g` are bounded by `2M` if `ξ₀ ≤ M` and `(g ξ)₀ ≤ M`. -/
theorem abs_ent_le (g : level2) {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2)
    {M : ℝ} (h1 : ξ 0 ≤ M) (h2 : sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 0 ≤ M)
    (i j : Fin 2) : |ent g i j| ≤ 2 * M := by
  have hη := sv_mem g hξ
  have hp := lt_of_mem hξ
  have hq := lt_of_mem hη
  have hξ' := hξ
  rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ'
  have hpq : (ξ 0 + ξ 1) * (ξ 0 - ξ 1) - ξ 2 ^ 2 = 1 := by linear_combination hξ'.1
  have hP : sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 0 +
      sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 1 = ent g 0 0 ^ 2 * (ξ 0 + ξ 1) +
      2 * ent g 0 0 * ent g 0 1 * ξ 2 + ent g 0 1 ^ 2 * (ξ 0 - ξ 1) := by
    simp only [sv_zero, sv_one]; ring
  have hQ : sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 0 -
      sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ 1 = ent g 1 0 ^ 2 * (ξ 0 + ξ 1) +
      2 * ent g 1 0 * ent g 1 1 * ξ 2 + ent g 1 1 ^ 2 * (ξ 0 - ξ 1) := by
    simp only [sv_zero, sv_one]; ring
  generalize sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ = η at hη hq h2 hP hQ
  obtain ⟨ha, hb⟩ := row_bounds _ _ _ _ _ _ hpq hP
  obtain ⟨hc, hd⟩ := row_bounds _ _ _ _ _ _ hpq hQ
  have hM : 0 ≤ 2 * M := by linarith [hp.1, hp.2]
  have b1 := mul_le_sq (x := ξ 0 - ξ 1) (y := η 0 + η 1) (M := M) (by linarith [hp.1])
    (by linarith [hq.2]) (by linarith [hp.2]) (by linarith [hq.1])
  have b2 := mul_le_sq (x := ξ 0 + ξ 1) (y := η 0 + η 1) (M := M) (by linarith [hp.2])
    (by linarith [hq.2]) (by linarith [hp.1]) (by linarith [hq.1])
  have b3 := mul_le_sq (x := ξ 0 - ξ 1) (y := η 0 - η 1) (M := M) (by linarith [hp.1])
    (by linarith [hq.1]) (by linarith [hp.2]) (by linarith [hq.2])
  have b4 := mul_le_sq (x := ξ 0 + ξ 1) (y := η 0 - η 1) (M := M) (by linarith [hp.2])
    (by linarith [hq.1]) (by linarith [hp.1]) (by linarith [hq.2])
  fin_cases i <;> fin_cases j
  · exact abs_le_of_sq_le_sq (ha.trans b1) hM
  · exact abs_le_of_sq_le_sq (hb.trans b2) hM
  · exact abs_le_of_sq_le_sq (hc.trans b3) hM
  · exact abs_le_of_sq_le_sq (hd.trans b4) hM

/-- Finitely many elements of `level2` have entries bounded by `N`. -/
theorem finite_of_bound (N : ℝ) : {g : level2 | ∀ i j, |ent g i j| ≤ N}.Finite := by
  have hfin : (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Set.Icc (-⌈N⌉) ⌈N⌉ : Set (Fin 2 → Fin 2 → ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun g : level2 =>
    ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ?_).subset ?_
  · intro g _ h _ e; exact Subtype.ext (Subtype.ext e)
  · intro g hg
    refine Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => ?_
    have h : -N ≤ ((g : SL(2, ℤ)) i j : ℝ) ∧ ((g : SL(2, ℤ)) i j : ℝ) ≤ N := abs_le.mp (hg i j)
    have hN := Int.le_ceil N
    have h1 : (-(⌈N⌉ : ℝ)) ≤ ((g : SL(2, ℤ)) i j : ℝ) := by linarith [h.1]
    have h2 : ((g : SL(2, ℤ)) i j : ℝ) ≤ (⌈N⌉ : ℝ) := by linarith [h.2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The algebra of a fixed point: `(a + d)² ≤ 4`, with equality only if `b = c = 0`. -/
theorem fix_core (a b c d x0 x1 x2 : ℝ) (hdet : a * d - b * c = 1)
    (hx : x0 * x0 - x1 * x1 - x2 * x2 = 1) (hp0 : 0 < x0 + x1)
    (E0 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 * x0 + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2 * x1 +
      (a * b + c * d) * x2 = x0)
    (E1 : (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * x0 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2 * x1 +
      (a * b - c * d) * x2 = x1)
    (E2 : (a * c + b * d) * x0 + (a * c - b * d) * x1 + (a * d + b * c) * x2 = x2) :
    (a + d) ^ 2 ≤ 4 ∧ ((a + d) ^ 2 = 4 → b = 0 ∧ c = 0) := by
  set p := x0 + x1; set q := x0 - x1; set r := x2
  have hpq : p * q - r ^ 2 = 1 := by simp only [p, q, r]; linear_combination hx
  have F2 : p * c + q * b = 0 := by
    simp only [p, q]
    linear_combination (-c) * E0 + (-c) * E1 + a * E2 - (a * x2 + b * (x0 - x1)) * hdet
  have F1 : p * (a - d) + 2 * b * r = 0 := by
    simp only [p, r]
    linear_combination d * E0 + d * E1 - b * E2 - (a * (x0 + x1) + b * x2) * hdet
  have key : p ^ 2 * (a + d) ^ 2 - 4 * p ^ 2 + 4 * b ^ 2 = 0 := by
    linear_combination (p * (a - d) - 2 * b * r) * F1 + 4 * p ^ 2 * hdet + 4 * p * b * F2 -
      4 * b ^ 2 * hpq
  refine ⟨?_, fun h4 => ?_⟩
  · by_contra hlt
    push Not at hlt
    nlinarith [sq_nonneg b, mul_pos hp0 hp0]
  · have hb0 : b = 0 := by rw [h4] at key; nlinarith [sq_nonneg b]
    refine ⟨hb0, ?_⟩
    rw [hb0, mul_zero, add_zero] at F2
    exact (mul_eq_zero.mp F2).resolve_left hp0.ne'

/-- The thrice-punctured sphere `𝐇/Γ(2)`: `Γ(2)/{±1}` acting on `ℝ³` by the symmetric square,
the standard complete finite-area hyperbolic surface with cusps (the modular curve of level `2`). -/
def sphereAction : FuchsianAction level2 where
  toHom := Matrix.SpecialLinearGroup.toLin'.comp symSqHom
  det_eq_one g := by
    rw [MonoidHom.comp_apply, Matrix.SpecialLinearGroup.toLin'_to_linearMap, LinearMap.det_toLin']
    exact (symSqHom g).2
  pairing_apply g x y := by rw [symSq_apply', symSq_apply']; exact pairing_sv g x y
  apply_mem g ξ hξ := by rw [symSq_apply']; exact sv_mem g hξ
  eq_one_of_apply_eq g ξ hξ h := by
    rw [symSq_apply'] at h
    have hp := lt_of_mem hξ
    rw [mem_quadricSheet_iff, mostlyMinusPairing_apply] at hξ
    have E0 := congrFun h 0
    have E1 := congrFun h 1
    have E2 := congrFun h 2
    simp only [sv_zero, sv_one, sv_two] at E0 E1 E2
    obtain ⟨ht, heq⟩ := fix_core _ _ _ _ _ _ _ (ent_det g) hξ.1 (by linarith) E0 E1 E2
    obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
    have htz : ((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1) ^ 2 ≤ 4 := by
      have : (((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 : ℤ) : ℝ) ^ 2 ≤ 4 := by
        push_cast; exact ht
      exact_mod_cast this
    rw [h00, h11] at htz
    have hs1 : -1 ≤ i + j := by nlinarith
    have hs2 : i + j ≤ 0 := by nlinarith
    have htz' : ((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1) ^ 2 = 4 := by
      rw [h00, h11]
      rcases (by omega : i + j = -1 ∨ i + j = 0) with hs | hs
      · rw [show 4 * i + 1 + (4 * j + 1) = -2 by omega]; norm_num
      · rw [show 4 * i + 1 + (4 * j + 1) = 2 by omega]; norm_num
    have ht4 : (ent g 0 0 + ent g 1 1) ^ 2 = 4 := by
      have : (((g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 : ℤ) : ℝ) ^ 2 = 4 := by
        exact_mod_cast htz'
      push_cast at this; exact this
    obtain ⟨hb0, hc0⟩ := heq ht4
    exact level2_eq_one (Int.cast_eq_zero.mp hb0) (Int.cast_eq_zero.mp hc0)
  finite_setOf K hK hc := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := fun ξ : Fin 3 → ℝ => ξ 0)
      (by fun_prop)
    refine (finite_of_bound (2 * C)).subset ?_
    rintro g ⟨_, ⟨ξ, hξK, rfl⟩, hK'⟩
    have h1 := hC ξ hξK
    have h2 := hC _ hK'
    simp only [Real.norm_eq_abs] at h1 h2
    rw [symSq_apply'] at h2
    exact abs_ent_le g (hK hξK) (abs_le.mp h1).2 (abs_le.mp h2).2

theorem sphereAction_apply (g : level2) (ξ : Fin 3 → ℝ) :
    sphereAction.toHom g ξ = sv (ent g 0 0) (ent g 0 1) (ent g 1 0) (ent g 1 1) ξ :=
  symSq_apply' g ξ

/-- The theta graph: two trivalent vertices, the half-edge `(v, i)` paired with `(v + 1, −i)`. -/
def thetaGraph : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := (p.1 + 1, -p.2)
  pair_involutive p := by
    rcases p with ⟨v, i⟩; fin_cases v <;> fin_cases i <;> rfl

/-- The corners: face `0` is the Farey triangle `(∞, 0, 1)`, face `1` is `(0, ∞, −1)`; the cusp
`v ∈ ℙ¹(ℚ)` is the null vector `(v₀² + v₁², v₀² − v₁², 2v₀v₁)`. -/
def corner : Fin 2 → Fin 3 → Fin 3 → ℝ :=
  ![![![1, 1, 0], ![1, -1, 0], ![2, 0, 2]], ![![1, -1, 0], ![1, 1, 0], ![2, 0, -2]]]

/-- The element `[[4i + 1, 2k], [2l, 4j + 1]]` of `level2`. -/
def mk (i j k l : ℤ) (h : (4 * i + 1) * (4 * j + 1) - 2 * k * (2 * l) = 1) : level2 :=
  ⟨⟨!![4 * i + 1, 2 * k; 2 * l, 4 * j + 1], by rw [Matrix.det_fin_two_of]; exact h⟩,
    ⟨i, j, k, l, rfl, rfl, rfl, rfl⟩⟩

theorem apply_mk (i j k l : ℤ) (h) (ξ : Fin 3 → ℝ) : sphereAction.toHom (mk i j k l h) ξ =
    sv ((4 * i + 1 : ℤ) : ℝ) ((2 * k : ℤ) : ℝ) ((2 * l : ℤ) : ℝ) ((4 * j + 1 : ℤ) : ℝ) ξ :=
  sphereAction_apply _ _

theorem mk_ne_one_of_k {i j k l : ℤ} {h} (hk : k ≠ 0) : mk i j k l h ≠ 1 := by
  intro e
  have h1 : ((mk i j k l h : level2) : SL(2, ℤ)) 0 1 = 2 * k := rfl
  rw [e] at h1
  simp at h1
  omega

theorem mk_ne_one_of_l {i j k l : ℤ} {h} (hl : l ≠ 0) : mk i j k l h ≠ 1 := by
  intro e
  have h1 : ((mk i j k l h : level2) : SL(2, ℤ)) 1 0 = 2 * l := rfl
  rw [e] at h1
  simp at h1
  omega

/-- `T² = [[1, 2], [0, 1]]`. -/
def uP : level2 := mk 0 0 1 0 (by norm_num)
/-- `T⁻² = [[1, −2], [0, 1]]`. -/
def uM : level2 := mk 0 0 (-1) 0 (by norm_num)
/-- `[[1, 0], [2, 1]]`. -/
def lP : level2 := mk 0 0 0 1 (by norm_num)
/-- `[[1, 0], [−2, 1]]`. -/
def lM : level2 := mk 0 0 0 (-1) (by norm_num)
/-- `[[1, −2], [2, −3]]`, the parabolic fixing the cusp `1`. -/
def wA : level2 := mk 0 (-1) (-1) 1 (by norm_num)
/-- `[[1, 2], [−2, −3]]`, the parabolic fixing the cusp `−1`. -/
def wB : level2 := mk 0 (-1) 1 (-1) (by norm_num)

theorem corner_mem (v : Fin 2) (k : Fin 3) : corner v k ∈ sphereAction.cuspVectors := by
  fin_cases v <;> fin_cases k
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, uP, mk_ne_one_of_k (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, uP, apply_mk] <;> norm_num
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, lP, mk_ne_one_of_l (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, lP, apply_mk] <;> norm_num
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, wA, mk_ne_one_of_k (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, wA, apply_mk] <;> norm_num
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, lP, mk_ne_one_of_l (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, lP, apply_mk] <;> norm_num
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, uP, mk_ne_one_of_k (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, uP, apply_mk] <;> norm_num
  · refine ⟨⟨by simp [corner], by simp [corner]⟩, wB, mk_ne_one_of_k (by norm_num), ?_⟩
    ext m; fin_cases m <;> simp [corner, wB, apply_mk] <;> norm_num

/-- Every orbit meets the reduced forms `|ξ₂| ≤ ξ₀ ± ξ₁` (the ideal square
`∞, −1, 0, 1`), at a point of least `ξ₀` (half the trace of the form). -/
theorem exists_reduced {ξ : Fin 3 → ℝ} (hξ : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2) :
    ∃ g : level2, |sphereAction.toHom g ξ 2| ≤
        sphereAction.toHom g ξ 0 - sphereAction.toHom g ξ 1 ∧
      |sphereAction.toHom g ξ 2| ≤ sphereAction.toHom g ξ 0 + sphereAction.toHom g ξ 1 := by
  set S := {g : level2 | sphereAction.toHom g ξ 0 ≤ ξ 0}
  have hS : S.Finite := (finite_of_bound (2 * ξ 0)).subset fun g hg =>
    abs_ent_le g hξ le_rfl (by rw [← sphereAction_apply]; exact hg)
  have h1S : (1 : level2) ∈ S := by
    show sphereAction.toHom 1 ξ 0 ≤ ξ 0
    rw [map_one]; exact le_rfl
  obtain ⟨g, hgS, hmin⟩ := Set.exists_min_image S (fun g => sphereAction.toHom g ξ 0) hS ⟨1, h1S⟩
  have key : ∀ h : level2,
      sphereAction.toHom g ξ 0 ≤ sphereAction.toHom h (sphereAction.toHom g ξ) 0 := by
    intro h
    have e : sphereAction.toHom (h * g) ξ = sphereAction.toHom h (sphereAction.toHom g ξ) := by
      rw [map_mul]; rfl
    rw [← e]
    by_cases hh : h * g ∈ S
    · exact hmin _ hh
    · have hh' : ξ 0 < sphereAction.toHom (h * g) ξ 0 := not_le.mp hh
      exact (lt_of_le_of_lt hgS hh').le
  refine ⟨g, ?_⟩
  have k1 := key uP
  have k2 := key uM
  have k3 := key lP
  have k4 := key lM
  generalize sphereAction.toHom g ξ = η at k1 k2 k3 k4 ⊢
  simp only [uP, uM, lP, lM, apply_mk, sv_zero] at k1 k2 k3 k4
  push_cast at k1 k2 k3 k4
  norm_num at k1 k2 k3 k4
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- On the open cone over a face, `ξ₀` strictly increases under every `g ≠ 1`. -/
theorem trace_lt (v : Fin 2) (c : Fin 3 → ℝ) (hc : ∀ k, 0 < c k) (g : level2) (hg : g ≠ 1) :
    (∑ k, c k • corner v k) 0 < sphereAction.toHom g (∑ k, c k • corner v k) 0 := by
  obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
  have ha : 1 ≤ ent g 0 0 ^ 2 := one_le_sq_of_odd (2 * i) (by rw [h00]; ring)
  have hd : 1 ≤ ent g 1 1 ^ 2 := one_le_sq_of_odd (2 * j) (by rw [h11]; ring)
  have hab : 1 ≤ (ent g 0 0 + ent g 0 1) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 0 1) (2 * i + k)
      (by rw [h00, h01]; ring)
    push_cast at this; exact this
  have hcd : 1 ≤ (ent g 1 0 + ent g 1 1) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 1 0 + (g : SL(2, ℤ)) 1 1) (l + 2 * j)
      (by rw [h10, h11]; ring)
    push_cast at this; exact this
  have hba : 1 ≤ (ent g 0 1 - ent g 0 0) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 0 1 - (g : SL(2, ℤ)) 0 0) (k - 2 * i - 1)
      (by rw [h00, h01]; ring)
    push_cast at this; exact this
  have hdc : 1 ≤ (ent g 1 1 - ent g 1 0) ^ 2 := by
    have := one_le_sq_of_odd (a := (g : SL(2, ℤ)) 1 1 - (g : SL(2, ℤ)) 1 0) (2 * j - l)
      (by rw [h10, h11]; ring)
    push_cast at this; exact this
  have hb2 := sq_nonneg (ent g 0 1)
  have hc2 := sq_nonneg (ent g 1 0)
  rw [sphereAction_apply]
  by_contra hle
  push Not at hle
  apply hg
  have hX : ent g 0 0 ^ 2 - 1 + ent g 1 0 ^ 2 ≤ 0 ∧ ent g 0 1 ^ 2 + ent g 1 1 ^ 2 - 1 ≤ 0 := by
    fin_cases v
    · simp only [corner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        sv_zero] at hle
      simp at hle
      constructor
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 0) H, mul_nonneg (hc 1).le (by linarith :
          0 ≤ ent g 0 1 ^ 2 + ent g 1 1 ^ 2 - 1), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 0 + ent g 0 1) ^ 2 + (ent g 1 0 + ent g 1 1) ^ 2 - 2)]
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 1) H, mul_nonneg (hc 0).le (by linarith :
          0 ≤ ent g 0 0 ^ 2 - 1 + ent g 1 0 ^ 2), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 0 + ent g 0 1) ^ 2 + (ent g 1 0 + ent g 1 1) ^ 2 - 2)]
    · simp only [corner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        sv_zero] at hle
      simp at hle
      constructor
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 1) H, mul_nonneg (hc 0).le (by linarith :
          0 ≤ ent g 0 1 ^ 2 + ent g 1 1 ^ 2 - 1), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 1 - ent g 0 0) ^ 2 + (ent g 1 1 - ent g 1 0) ^ 2 - 2)]
      · by_contra H; push Not at H
        nlinarith [mul_pos (hc 0) H, mul_nonneg (hc 1).le (by linarith :
          0 ≤ ent g 0 0 ^ 2 - 1 + ent g 1 0 ^ 2), mul_nonneg (hc 2).le (by linarith :
          0 ≤ (ent g 0 1 - ent g 0 0) ^ 2 + (ent g 1 1 - ent g 1 0) ^ 2 - 2)]
  have hb0 : ent g 0 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (le_antisymm (by linarith [hX.2]) hb2)
  have hc0 : ent g 1 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (le_antisymm (by linarith [hX.1]) hc2)
  exact level2_eq_one (Int.cast_eq_zero.mp hb0) (Int.cast_eq_zero.mp hc0)

/-- A reduced vector lies in the closed cone over a face. -/
theorem cover_aux (η : Fin 3 → ℝ) (h1 : |η 2| ≤ η 0 - η 1) (h2 : |η 2| ≤ η 0 + η 1) :
    ∃ (v : Fin 2) (c : Fin 3 → ℝ), (∀ k, 0 ≤ c k) ∧ η = ∑ k, c k • corner v k := by
  rcases le_total 0 (η 2) with h | h
  · rw [abs_of_nonneg h] at h1 h2
    refine ⟨0, ![(η 0 + η 1 - η 2) / 2, (η 0 - η 1 - η 2) / 2, η 2 / 2], ?_, ?_⟩
    · intro k; fin_cases k <;> simp <;> linarith
    · ext m; fin_cases m <;> simp [corner, Fin.sum_univ_three] <;> ring
  · rw [abs_of_nonpos h] at h1 h2
    refine ⟨1, ![(η 0 - η 1 + η 2) / 2, (η 0 + η 1 + η 2) / 2, -η 2 / 2], ?_, ?_⟩
    · intro k; fin_cases k <;> simp <;> linarith
    · ext m; fin_cases m <;> simp [corner, Fin.sum_univ_three] <;> ring

theorem fin3_neg_two_add_one : (-2 + 1 : Fin 3) = 2 := rfl

/-- The Farey ideal triangulation of the thrice-punctured sphere `𝐇/Γ(2)` dual to the theta
graph: faces `(∞, 0, 1)` and `(0, ∞, −1)`, whose union, the ideal square `∞, −1, 0, 1`, is a
fundamental domain of `Γ(2)`; sides glued by `1`, `T^{±2}` and `[[1, 0], [±2, 1]]`. -/
def fareyLift : sphereAction.IdealTriangulationLift thetaGraph where
  corner := corner
  corner_mem := corner_mem
  pairing_pos v k := by
    fin_cases v <;> fin_cases k <;> simp [corner]
  pair_ne p := by
    rcases p with ⟨v, i⟩
    fin_cases v <;> fin_cases i <;> simp [thetaGraph]
  exists_glue p _ := by
    rcases p with ⟨v, i⟩
    fin_cases v <;> fin_cases i
    · refine ⟨1, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;> rw [map_one] <;>
        ext m <;> fin_cases m <;> simp [thetaGraph, corner]
    · refine ⟨lM, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;>
        ext m <;> fin_cases m <;> simp [thetaGraph, corner, lM, apply_mk] <;> norm_num
    · refine ⟨uM, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;>
        ext m <;> fin_cases m <;>
        simp [thetaGraph, corner, uM, apply_mk, fin3_neg_two_add_one] <;> norm_num
    · refine ⟨1, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;> rw [map_one] <;>
        ext m <;> fin_cases m <;> simp [thetaGraph, corner]
    · refine ⟨uP, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;>
        ext m <;> fin_cases m <;> simp [thetaGraph, corner, uP, apply_mk] <;> norm_num
    · refine ⟨lP, 1, 1, one_pos, one_pos, ?_, ?_⟩ <;>
        ext m <;> fin_cases m <;>
        simp [thetaGraph, corner, lP, apply_mk, fin3_neg_two_add_one] <;> norm_num
  cover ξ hξ := by
    obtain ⟨g, h1, h2⟩ := exists_reduced hξ
    obtain ⟨v, c, hc, e⟩ := cover_aux _ h1 h2
    exact ⟨v, g, c, hc, e⟩
  eq_of_interior v w g c c' hc hc' h := by
    by_cases hg : g = 1
    · subst hg
      have h' : (∑ k, c k • corner v k) = ∑ k, c' k • corner w k := by rw [map_one] at h; exact h
      refine ⟨?_, rfl⟩
      have h2 := congrFun h' 2
      have := hc 2
      have := hc' 2
      fin_cases v <;> fin_cases w <;>
        first | rfl | (exfalso; simp [corner, Fin.sum_univ_three] at h2; linarith)
    · exfalso
      have h1 := trace_lt v c hc g hg
      have h2 := trace_lt w c' hc' g⁻¹ (inv_ne_one.mpr hg)
      have hinv : sphereAction.toHom g⁻¹ (∑ k, c' k • corner w k) = ∑ k, c k • corner v k := by
        rw [← h]
        show (sphereAction.toHom g⁻¹ * sphereAction.toHom g) _ = _
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rw [h] at h1
      rw [hinv] at h2
      linarith

/-- The null vector `(p² + q², p² − q², 2pq)` of `(p, q) ∈ ℝ²` (FG's `v²`). -/
def sq (p q : ℝ) : Fin 3 → ℝ := ![p ^ 2 + q ^ 2, p ^ 2 - q ^ 2, 2 * p * q]

theorem sv_sq (a b c d p q : ℝ) : sv a b c d (sq p q) = sq (a * p + b * q) (c * p + d * q) := by
  ext m; fin_cases m <;> simp [sq] <;> ring

theorem exists_primitive (w0 w1 : ℤ) (hw : w0 ≠ 0 ∨ w1 ≠ 0) :
    ∃ u0 u1 k : ℤ, 0 < k ∧ IsCoprime u0 u1 ∧ w0 = k * u0 ∧ w1 = k * u1 := by
  have hg : 0 < Int.gcd w0 w1 := Int.gcd_pos_iff.mpr hw
  exact ⟨w0 / Int.gcd w0 w1, w1 / Int.gcd w0 w1, Int.gcd w0 w1, by exact_mod_cast hg,
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg),
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm,
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm⟩

theorem one_le_sq_of_ne {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ z ^ 2 := by nlinarith [Int.one_le_abs hz, sq_abs z]
  exact_mod_cast this

/-- A primitive vector is the only primitive vector on its null ray. -/
theorem eq_one_of_sq_eq_smul {u0 u1 v0 v1 : ℤ} (hu : IsCoprime u0 u1) (hv : IsCoprime v0 v1)
    {s : ℝ} (h : sq v0 v1 = s • sq u0 u1) : s = 1 := by
  have A := congrFun h 0
  have B := congrFun h 1
  have C := congrFun h 2
  simp only [sq, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at A B C
  obtain ⟨m, n, hmn⟩ := hu
  obtain ⟨m', n', hmn'⟩ := hv
  have hmnR : (m : ℝ) * u0 + n * u1 = 1 := by exact_mod_cast hmn
  have hmnR' : (m' : ℝ) * v0 + n' * v1 = 1 := by exact_mod_cast hmn'
  have hK : (((m * v0 + n * v1 : ℤ)) : ℝ) ^ 2 = s := by
    push_cast
    linear_combination (m ^ 2 / 2 : ℝ) * (A + B) + (n ^ 2 / 2 : ℝ) * (A - B) + (m * n : ℝ) * C +
      s * ((m : ℝ) * u0 + n * u1 + 1) * hmnR
  have hK' : s * (((m' * u0 + n' * u1 : ℤ)) : ℝ) ^ 2 = 1 := by
    push_cast
    linear_combination (-(m' : ℝ) ^ 2 / 2) * (A + B) + (-(n' : ℝ) ^ 2 / 2) * (A - B) -
      (m' * n' : ℝ) * C + ((m' : ℝ) * v0 + n' * v1 + 1) * hmnR'
  have h1 : m * v0 + n * v1 ≠ 0 := by
    intro h0; rw [h0] at hK; push_cast at hK; rw [← hK] at hK'; simp at hK'
  have h2 : m' * u0 + n' * u1 ≠ 0 := by
    intro h0; rw [h0] at hK'; simp at hK'
  have e1 := one_le_sq_of_ne h1
  have e2 := one_le_sq_of_ne h2
  rw [hK] at e1
  nlinarith

/-- Every cusp vector of `𝐇/Γ(2)` lies on a rational null ray. -/
theorem cusp_ray {x : Fin 3 → ℝ} (hx : x ∈ sphereAction.cuspVectors) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ w0 w1 : ℤ, (w0 ≠ 0 ∨ w1 ≠ 0) ∧ x = lam • sq w0 w1 := by
  obtain ⟨⟨hnull, hpos⟩, g, hg, hfix⟩ := hx
  rw [sphereAction_apply] at hfix
  have E0 := congrFun hfix 0
  have E1 := congrFun hfix 1
  have E2 := congrFun hfix 2
  simp only [sv_zero, sv_one, sv_two] at E0 E1 E2
  rw [mostlyMinusPairing_apply] at hnull
  have hdet := ent_det g
  obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
  have F2 : (x 0 + x 1) * ent g 1 0 + (x 0 - x 1) * ent g 0 1 = 0 := by
    linear_combination (-ent g 1 0) * E0 + (-ent g 1 0) * E1 + ent g 0 0 * E2 -
      (ent g 0 0 * x 2 + ent g 0 1 * (x 0 - x 1)) * hdet
  have F1 : (x 0 + x 1) * (ent g 0 0 - ent g 1 1) + 2 * ent g 0 1 * x 2 = 0 := by
    linear_combination ent g 1 1 * E0 + ent g 1 1 * E1 - ent g 0 1 * E2 -
      (ent g 0 0 * (x 0 + x 1) + ent g 0 1 * x 2) * hdet
  have hpq : (x 0 + x 1) * (x 0 - x 1) = x 2 ^ 2 := by linear_combination hnull
  have hp : 0 ≤ x 0 + x 1 := by
    by_contra hneg; push Not at hneg
    nlinarith [sq_nonneg (x 2)]
  rcases hp.lt_or_eq with hp | hp
  · have hb : ent g 0 1 ≠ 0 := by
      intro hb
      rw [hb, mul_zero, add_zero] at F2
      have hc : ent g 1 0 = 0 := (mul_eq_zero.mp F2).resolve_left hp.ne'
      exact hg (level2_eq_one (Int.cast_eq_zero.mp hb) (Int.cast_eq_zero.mp hc))
    have hβ : ((2 * (j - i) : ℤ) : ℝ) = (ent g 1 1 - ent g 0 0) / 2 := by
      simp only [ent, h00, h11]; push_cast; ring
    set B := ent g 0 1
    set β : ℝ := ((2 * (j - i) : ℤ) : ℝ)
    have hr : B * x 2 = (x 0 + x 1) * β := by rw [hβ]; linear_combination F1 / 2
    have hq0 : (x 0 + x 1) * (B ^ 2 * (x 0 - x 1) - (x 0 + x 1) * β ^ 2) = 0 := by
      linear_combination B ^ 2 * hpq + (B * x 2 + (x 0 + x 1) * β) * hr
    have hq : B ^ 2 * (x 0 - x 1) = (x 0 + x 1) * β ^ 2 := by
      have := (mul_eq_zero.mp hq0).resolve_left hp.ne'; linarith
    have hB2 : 0 < 2 * B ^ 2 := by positivity
    refine ⟨(x 0 + x 1) / (2 * B ^ 2), by positivity, (g : SL(2, ℤ)) 0 1, 2 * (j - i),
      Or.inl (fun h => hb (by simp only [B, ent, h, Int.cast_zero])), ?_⟩
    have e0 : x 0 = (x 0 + x 1) / (2 * B ^ 2) * (B ^ 2 + β ^ 2) := by
      rw [div_mul_eq_mul_div, eq_div_iff hB2.ne']; linear_combination hq
    have e1 : x 1 = (x 0 + x 1) / (2 * B ^ 2) * (B ^ 2 - β ^ 2) := by
      rw [div_mul_eq_mul_div, eq_div_iff hB2.ne']; linear_combination (-1 : ℝ) * hq
    have e2 : x 2 = (x 0 + x 1) / (2 * B ^ 2) * (2 * B * β) := by
      rw [div_mul_eq_mul_div, eq_div_iff hB2.ne']; linear_combination 2 * B * hr
    ext m; fin_cases m
    · exact e0
    · exact e1
    · exact e2
  · have hr : x 2 = 0 := by
      have : x 2 ^ 2 = 0 := by rw [← hpq, ← hp, zero_mul]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    refine ⟨x 0, hpos, 0, 1, Or.inr one_ne_zero, ?_⟩
    ext m; fin_cases m <;> simp [sq, hr]
    linarith

theorem sq_mem_cuspVectors {u0 u1 : ℤ} (h : IsCoprime u0 u1) :
    sq u0 u1 ∈ sphereAction.cuspVectors := by
  have hne : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra h'; push Not at h'
    rw [h'.1, h'.2] at h; exact not_isCoprime_zero_zero h
  have hpos : (0 : ℝ) < (u0 : ℝ) ^ 2 + (u1 : ℝ) ^ 2 := by
    rcases hne with h0 | h1
    · have := one_le_sq_of_ne h0; positivity
    · have := one_le_sq_of_ne h1; positivity
  refine ⟨⟨by simp [sq, mostlyMinusPairing_apply]; ring, by simpa [sq] using hpos⟩,
    mk (-(u0 * u1)) (u0 * u1) (2 * u0 ^ 2) (-(2 * u1 ^ 2)) (by ring), ?_, ?_⟩
  · rcases hne with h0 | h1
    · exact mk_ne_one_of_k (by positivity)
    · exact mk_ne_one_of_l (by simpa using h1)
  · rw [apply_mk, sv_sq]
    congr 1 <;> push_cast <;> ring

/-- The entries of a product in `level2`. -/
theorem mul_apply' (g h : level2) (i j : Fin 2) : ((g * h : level2) : SL(2, ℤ)) i j =
    (g : SL(2, ℤ)) i 0 * (h : SL(2, ℤ)) 0 j + (g : SL(2, ℤ)) i 1 * (h : SL(2, ℤ)) 1 j := by
  rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- `[[1, 2k], [0, 1]] = T^{2k}` lies in the group generated by `T²` and its transpose. -/
theorem mk_upper_mem (k : ℤ) :
    mk 0 0 k 0 (by ring) ∈ Subgroup.closure ({uP, lP} : Set level2) := by
  have hstep : ∀ m : ℤ, mk 0 0 (m + 1) 0 (by ring) = mk 0 0 m 0 (by ring) * uP := by
    intro m
    refine level2_ext fun i j => ?_
    rw [mul_apply']
    fin_cases i <;> fin_cases j <;> simp only [mk, mul_zero, zero_add, Fin.zero_eta, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, uP, mul_one, Matrix.cons_val_one, add_zero, Fin.mk_one, one_mul, zero_mul]
    ring
  induction k using Int.induction_on with
  | zero =>
    have e : mk 0 0 0 0 (by ring) = 1 := level2_eq_one (by simp only [mk, mul_zero, zero_add,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Matrix.cons_val_zero]) (by simp only [mk, mul_zero, zero_add,
                Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one])
    rw [e]
    exact Subgroup.one_mem _
  | succ m hm =>
    rw [hstep]
    exact Subgroup.mul_mem _ hm (Subgroup.subset_closure (Or.inl rfl))
  | pred m hm =>
    have e : mk 0 0 (-(m : ℤ) - 1) 0 (by ring) = mk 0 0 (-(m : ℤ)) 0 (by ring) * uP⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← hstep]
      congr 1; ring
    rw [e]
    exact Subgroup.mul_mem _ hm (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl rfl)))

/-- Euclid's descent on the first column: `Γ(2)/{±1}` is generated by `T²` and its
transpose. -/
theorem mem_closure_aux (n : ℕ) : ∀ g : level2,
    ((g : SL(2, ℤ)) 0 0).natAbs + ((g : SL(2, ℤ)) 1 0).natAbs ≤ n →
      g ∈ Subgroup.closure ({uP, lP} : Set level2) := by
  induction n with
  | zero =>
    intro g hn
    obtain ⟨i, j, k, l, h00, -, -, -⟩ := level2_entries g
    omega
  | succ n ih =>
    intro g hn
    obtain ⟨i, j, k, l, h00, h11, h01, h10⟩ := level2_entries g
    have hdet := level2_det g
    have hP : uP ∈ Subgroup.closure ({uP, lP} : Set level2) := Subgroup.subset_closure (Or.inl rfl)
    have hL : lP ∈ Subgroup.closure ({uP, lP} : Set level2) :=
      Subgroup.subset_closure (Or.inr rfl)
    by_cases hc : (g : SL(2, ℤ)) 1 0 = 0
    · rw [hc, mul_zero, sub_zero] at hdet
      have ha : (g : SL(2, ℤ)) 0 0 = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, -⟩ | ⟨ha, -⟩
        · exact ha
        · omega
      have hg : g * mk 0 0 (-k) 0 (by ring) = 1 := by
        refine level2_eq_one ?_ ?_
        · rw [mul_apply']; simp only [Fin.isValue, ha, mk, mul_zero, zero_add, mul_neg,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, one_mul, h01, mul_one, neg_add_cancel]
        · rw [mul_apply']; simp only [Fin.isValue, hc, mk, mul_zero, zero_add, mul_neg,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, mul_one, Matrix.cons_val_one, add_zero]
      rw [eq_inv_of_mul_eq_one_left hg]
      exact Subgroup.inv_mem _ (mk_upper_mem _)
    · have hlM : lM ∈ Subgroup.closure ({uP, lP} : Set level2) := by
        have e : lM * lP = 1 := level2_eq_one (by rw [mul_apply']; simp only [lM, mk, mul_zero,
            zero_add, Int.reduceNeg, mul_neg, mul_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, lP, Matrix.cons_val_one, add_zero])
          (by rw [mul_apply']; simp only [lM, mk, mul_zero, zero_add, Int.reduceNeg, mul_neg,
              mul_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, lP, one_mul, neg_add_cancel])
        rw [eq_inv_of_mul_eq_one_left e]; exact Subgroup.inv_mem _ hL
      have huM : uM ∈ Subgroup.closure ({uP, lP} : Set level2) := by
        have e : uM * uP = 1 := level2_eq_one (by rw [mul_apply']; simp only [uM, mk, mul_zero,
            zero_add, Int.reduceNeg, mul_neg, mul_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, uP, Matrix.cons_val_one, one_mul, add_neg_cancel])
          (by rw [mul_apply']; simp only [uM, mk, mul_zero, zero_add, Int.reduceNeg, mul_neg,
              mul_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, uP, add_zero])
        rw [eq_inv_of_mul_eq_one_left e]; exact Subgroup.inv_mem _ hP
      have hback : ∀ h : level2, h ∈ Subgroup.closure ({uP, lP} : Set level2) →
          h * g ∈ Subgroup.closure ({uP, lP} : Set level2) →
          g ∈ Subgroup.closure ({uP, lP} : Set level2) := by
        intro h hh hhg
        rw [show g = h⁻¹ * (h * g) by group]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hh) hhg
      have eLP0 : ((lP * g : level2) : SL(2, ℤ)) 0 0 = (g : SL(2, ℤ)) 0 0 := by
        rw [mul_apply']; simp only [lP, mk, mul_zero, zero_add, mul_one, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_mul, Matrix.cons_val_one, zero_mul, add_zero]
      have eLP1 : ((lP * g : level2) : SL(2, ℤ)) 1 0 =
          (g : SL(2, ℤ)) 1 0 + 2 * (g : SL(2, ℤ)) 0 0 := by
        rw [mul_apply']; simp only [lP, mk, mul_zero, zero_add, mul_one, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, one_mul]; ring
      have eLM0 : ((lM * g : level2) : SL(2, ℤ)) 0 0 = (g : SL(2, ℤ)) 0 0 := by
        rw [mul_apply']; simp only [lM, mk, mul_zero, zero_add, Int.reduceNeg, mul_neg, mul_one,
            Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_mul, Matrix.cons_val_one, zero_mul, add_zero]
      have eLM1 : ((lM * g : level2) : SL(2, ℤ)) 1 0 =
          (g : SL(2, ℤ)) 1 0 - 2 * (g : SL(2, ℤ)) 0 0 := by
        rw [mul_apply']; simp only [lM, mk, mul_zero, zero_add, Int.reduceNeg, mul_neg, mul_one,
            Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, neg_mul, one_mul]; ring
      have eUP0 : ((uP * g : level2) : SL(2, ℤ)) 0 0 =
          (g : SL(2, ℤ)) 0 0 + 2 * (g : SL(2, ℤ)) 1 0 := by
        rw [mul_apply']; simp only [uP, mk, mul_zero, zero_add, mul_one, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_mul, Matrix.cons_val_one]
      have eUP1 : ((uP * g : level2) : SL(2, ℤ)) 1 0 = (g : SL(2, ℤ)) 1 0 := by
        rw [mul_apply']; simp only [uP, mk, mul_zero, zero_add, mul_one, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_mul, one_mul]
      have eUM0 : ((uM * g : level2) : SL(2, ℤ)) 0 0 =
          (g : SL(2, ℤ)) 0 0 - 2 * (g : SL(2, ℤ)) 1 0 := by
        rw [mul_apply']; simp only [uM, mk, mul_zero, zero_add, Int.reduceNeg, mul_neg, mul_one,
            Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_mul, Matrix.cons_val_one, neg_mul]; ring
      have eUM1 : ((uM * g : level2) : SL(2, ℤ)) 1 0 = (g : SL(2, ℤ)) 1 0 := by
        rw [mul_apply']; simp only [uM, mk, mul_zero, zero_add, Int.reduceNeg, mul_neg, mul_one,
            Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_mul, one_mul]
      rcases le_or_gt 0 ((g : SL(2, ℤ)) 0 0) with h0 | h0 <;>
        rcases le_or_gt 0 ((g : SL(2, ℤ)) 1 0) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (show ((g : SL(2, ℤ)) 0 0).natAbs ≠
          ((g : SL(2, ℤ)) 1 0).natAbs by omega) with hlt | hgt
      · exact hback _ hlM (ih _ (by rw [eLM0, eLM1]; omega))
      · exact hback _ huM (ih _ (by rw [eUM0, eUM1]; omega))
      · exact hback _ hL (ih _ (by rw [eLP0, eLP1]; omega))
      · exact hback _ hP (ih _ (by rw [eUP0, eUP1]; omega))
      · exact hback _ hL (ih _ (by rw [eLP0, eLP1]; omega))
      · exact hback _ hP (ih _ (by rw [eUP0, eUP1]; omega))
      · exact hback _ hlM (ih _ (by rw [eLM0, eLM1]; omega))
      · exact hback _ huM (ih _ (by rw [eUM0, eUM1]; omega))

/-- `Γ(2)/{±1}` is finitely generated, by `T²` and its transpose. -/
theorem level2_fg : Group.FG level2 :=
  Group.fg_iff.mpr ⟨{uP, lP}, eq_top_iff.mpr fun g _ => mem_closure_aux _ g le_rfl,
    Set.toFinite _⟩

/-- `T^{2s} = [[1, 2s], [0, 1]]` and its transpose move `sq u` to `sq` of `u` reduced. -/
theorem apply_mk_sq (i j k l : ℤ) (h) (u0 u1 : ℤ) :
    sphereAction.toHom (mk i j k l h) (sq u0 u1) =
      sq (((4 * i + 1) * u0 + 2 * k * u1 : ℤ) : ℝ) ((2 * l * u0 + (4 * j + 1) * u1 : ℤ) : ℝ) := by
  rw [apply_mk, sv_sq]
  push_cast; ring_nf

/-- Euclid's descent in `Γ(2)/{±1}`: every primitive vector moves to one with entries of
absolute value at most `1`. -/
theorem exists_small (n : ℕ) : ∀ u0 u1 : ℤ, u0.natAbs + u1.natAbs ≤ n → IsCoprime u0 u1 →
    ∃ g : level2, ∃ v0 v1 : ℤ, v0.natAbs ≤ 1 ∧ v1.natAbs ≤ 1 ∧ IsCoprime v0 v1 ∧
      sphereAction.toHom g (sq u0 u1) = sq v0 v1 := by
  induction n with
  | zero =>
    intro u0 u1 hn hc
    exact ⟨1, u0, u1, by omega, by omega, hc, by rw [map_one]; rfl⟩
  | succ n ih =>
    intro u0 u1 hn hc
    by_cases hs : u0.natAbs ≤ 1 ∧ u1.natAbs ≤ 1
    · exact ⟨1, u0, u1, hs.1, hs.2, hc, by rw [map_one]; rfl⟩
    rcases lt_trichotomy u0.natAbs u1.natAbs with hlt | heq | hgt
    ·
      have hu0 : u0 ≠ 0 := by
        rintro rfl
        have := Int.isUnit_iff_natAbs_eq.mp ((isCoprime_zero_left).mp hc)
        omega
      obtain ⟨s, hs1, hsm⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          (u1 + 2 * s * u0).natAbs < u1.natAbs := by
        rcases le_or_gt 0 u0 with h0 | h0 <;> rcases le_or_gt 0 u1 with h1 | h1
        · exact ⟨-1, Or.inr rfl, by omega⟩
        · exact ⟨1, Or.inl rfl, by omega⟩
        · exact ⟨1, Or.inl rfl, by omega⟩
        · exact ⟨-1, Or.inr rfl, by omega⟩
      have hc' : IsCoprime u0 (u1 + 2 * s * u0) := by
        exact hc.add_mul_right_right (2 * s)
      obtain ⟨g, v0, v1, h0, h1, hv, he⟩ := ih u0 (u1 + 2 * s * u0) (by omega) hc'
      refine ⟨g * mk 0 0 0 s (by ring), v0, v1, h0, h1, hv, ?_⟩
      rw [map_mul, LinearEquiv.mul_apply, apply_mk_sq, ← he]
      congr 2 <;> push_cast <;> ring
    ·
      exfalso; apply hs
      rcases Int.natAbs_eq_natAbs_iff.mp heq with e | e
      · subst e
        have := Int.isUnit_iff_natAbs_eq.mp (isCoprime_self.mp hc)
        omega
      · subst e
        have := Int.isUnit_iff_natAbs_eq.mp (isCoprime_self.mp ((IsCoprime.neg_left_iff _ _).mp hc))
        omega
    ·
      have hu1 : u1 ≠ 0 := by
        rintro rfl
        have := Int.isUnit_iff_natAbs_eq.mp ((isCoprime_zero_right).mp hc)
        omega
      obtain ⟨s, hs1, hsm⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          (u0 + 2 * s * u1).natAbs < u0.natAbs := by
        rcases le_or_gt 0 u0 with h0 | h0 <;> rcases le_or_gt 0 u1 with h1 | h1
        · exact ⟨-1, Or.inr rfl, by omega⟩
        · exact ⟨1, Or.inl rfl, by omega⟩
        · exact ⟨1, Or.inl rfl, by omega⟩
        · exact ⟨-1, Or.inr rfl, by omega⟩
      have hc' : IsCoprime (u0 + 2 * s * u1) u1 := by
        exact hc.add_mul_right_left (2 * s)
      obtain ⟨g, v0, v1, h0, h1, hv, he⟩ := ih (u0 + 2 * s * u1) u1 (by omega) hc'
      refine ⟨g * mk 0 0 s 0 (by ring), v0, v1, h0, h1, hv, ?_⟩
      rw [map_mul, LinearEquiv.mul_apply, apply_mk_sq, ← he]
      congr 2 <;> push_cast <;> ring

/-- The four cusp vectors `(1, 1, 0)`, `(1, −1, 0)`, `(2, 0, 2)`, `(2, 0, −2)` (the cusps
`∞, 0, 1, −1`) meet every orbit of cusp rays of `𝐇/Γ(2)`. -/
theorem exists_cuspOrbits : ∃ F : Set (Fin 3 → ℝ), F.Finite ∧ F.Nonempty ∧
    F ⊆ sphereAction.cuspVectors ∧ ∀ x ∈ sphereAction.cuspVectors, ∃ g, ∃ y ∈ F, ∃ t : ℝ,
      0 < t ∧ sphereAction.toHom g x = t • y := by
  refine ⟨{sq 1 0, sq 0 1, sq 1 1, sq 1 (-1)}, Set.toFinite _, ⟨_, Or.inl rfl⟩, ?_, ?_⟩
  · have h10 := sq_mem_cuspVectors (u0 := 1) (u1 := 0) isCoprime_one_left
    have h01 := sq_mem_cuspVectors (u0 := 0) (u1 := 1) isCoprime_one_right
    have h11 := sq_mem_cuspVectors (u0 := 1) (u1 := 1) isCoprime_one_left
    have h1m := sq_mem_cuspVectors (u0 := 1) (u1 := -1) isCoprime_one_left
    push_cast at h10 h01 h11 h1m
    rintro y (rfl | rfl | rfl | rfl)
    · exact h10
    · exact h01
    · exact h11
    · exact h1m
  · intro x hx
    obtain ⟨lam, hlam, w0, w1, hw, rfl⟩ := cusp_ray hx
    obtain ⟨u0, u1, k, hk, hcop, rfl, rfl⟩ := exists_primitive w0 w1 hw
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hsq : sq ((k * u0 : ℤ) : ℝ) ((k * u1 : ℤ) : ℝ) = ((k : ℝ) ^ 2) • sq u0 u1 := by
      ext m; fin_cases m <;> simp only [sq, Int.cast_mul, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;> ring
    obtain ⟨g, v0, v1, h0, h1, hv, he⟩ := exists_small _ u0 u1 le_rfl hcop
    refine ⟨g, sq v0 v1, ?_, lam * k ^ 2, by positivity, ?_⟩
    · have hv0 : -1 ≤ v0 ∧ v0 ≤ 1 := by omega
      have hv1 : -1 ≤ v1 ∧ v1 ≤ 1 := by omega
      obtain ⟨a0, b0⟩ := hv0
      obtain ⟨a1, b1⟩ := hv1
      interval_cases v0 <;> interval_cases v1
      all_goals
        first
        | exact absurd hv not_isCoprime_zero_zero
        | (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
           norm_num [sq])
    · rw [hsq, smul_smul, map_smul, he]

/-- The Farey triangles cover `𝐇` up to `Γ(2)`. -/
theorem exists_idealCover : ∃ D : Set (Fin 3 → Fin 3 → ℝ), D.Finite ∧
    (∀ c ∈ D, ∀ k, c k ∈ sphereAction.cuspVectors ∧ 0 < mostlyMinusPairing (c k) (c (k + 1))) ∧
    ∀ ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2, ∃ c ∈ D, ∃ g, ∃ a : Fin 3 → ℝ,
      (∀ k, 0 ≤ a k) ∧ sphereAction.toHom g ξ = ∑ k, a k • c k := by
  refine ⟨Set.range corner, Set.finite_range _, ?_, fun ξ hξ => ?_⟩
  · rintro _ ⟨v, rfl⟩ k
    exact ⟨corner_mem v k, fareyLift.pairing_pos v k⟩
  · obtain ⟨v, g, a, ha, e⟩ := fareyLift.cover ξ hξ
    exact ⟨corner v, ⟨v, rfl⟩, g, a, ha, e⟩

/-- The thrice-punctured sphere `𝐇/Γ(2)` is a hyperbolic surface with punctures, of finite area:
`Γ(2)/{±1}` is finitely generated, its cusp rays fall into finitely many orbits, and the two
Farey triangles cover `𝐇` up to the group.
Catalogue: qt-def-penner-decoration-of-a-hyperbolic-surface. -/
theorem sphereAction_isPuncturedFiniteArea : sphereAction.IsPuncturedFiniteArea :=
  ⟨level2_fg, exists_cuspOrbits, exists_idealCover⟩

/-- The thrice-punctured sphere `𝐇/Γ(2)`, with its finite-area clauses. -/
def spherePuncturedAction : PuncturedFuchsianAction level2 :=
  { toFuchsianAction := sphereAction
    isPuncturedFiniteArea := sphereAction_isPuncturedFiniteArea }

end Gamma2

variable {π : Type*} [Group π] {ρ : FuchsianAction π}

/-- Cusp vectors are stable under positive scaling. -/
theorem smul_mem_cuspVectors {x : Fin 3 → ℝ} (hx : x ∈ ρ.cuspVectors) {t : ℝ} (ht : 0 < t) :
    t • x ∈ ρ.cuspVectors := by
  obtain ⟨⟨h0, h1⟩, g, hg, hgx⟩ := hx
  refine ⟨⟨?_, ?_⟩, g, hg, by rw [map_smul, hgx]⟩
  · rw [pairing_smul_smul, h0, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos ht h1

/-- The vector of a decoration on a cusp ray. -/
theorem vectorOn_spec (d : ρ.Decoration) {x : Fin 3 → ℝ} (hx : x ∈ ρ.cuspVectors) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ d.vectors ∧ d.vectorOn x = t • x := by
  have h : ∃ t : ℝ, 0 < t ∧ t • x ∈ d.vectors := (d.existsUnique_smul_mem x hx).exists
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by rw [Decoration.vectorOn, dif_pos h]⟩

/-- The decoration with every horocycle vector multiplied by `s > 0` (every horocycle
moved towards its centre by `log s`). -/
def scaleDecoration (d : ρ.Decoration) (s : ℝ) (hs : 0 < s) : ρ.Decoration where
  vectors := (s • ·) '' d.vectors
  subset_cuspVectors := by
    rintro _ ⟨y, hy, rfl⟩; exact smul_mem_cuspVectors (d.subset_cuspVectors hy) hs
  existsUnique_smul_mem x hx := by
    obtain ⟨t, ⟨ht, htx⟩, huniq⟩ := d.existsUnique_smul_mem x hx
    refine ⟨s * t, ⟨mul_pos hs ht, t • x, htx, by simp only [smul_smul]⟩, ?_⟩
    rintro u ⟨hu, y, hy, hyu⟩
    have hy' : y = (u / s) • x := by
      rw [div_eq_inv_mul, ← smul_smul, ← hyu, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have := huniq (u / s) ⟨div_pos hu hs, hy' ▸ hy⟩
    rw [div_eq_iff hs.ne'] at this
    rw [this]; ring
  apply_mem g := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨_, d.apply_mem g y hy, (map_smul _ _ _).symm⟩

theorem vectorOn_scaleDecoration (d : ρ.Decoration) (s : ℝ) (hs : 0 < s) {x : Fin 3 → ℝ}
    (hx : x ∈ ρ.cuspVectors) : (scaleDecoration d s hs).vectorOn x = s • d.vectorOn x := by
  obtain ⟨t, ht, htx, hv⟩ := vectorOn_spec d hx
  obtain ⟨u, hu, hux, hv'⟩ := vectorOn_spec (scaleDecoration d s hs) hx
  rw [hv, hv', smul_smul]
  exact congrArg (· • x) (((scaleDecoration d s hs).existsUnique_smul_mem x hx).unique ⟨hu, hux⟩
    ⟨mul_pos hs ht, t • x, htx, by simp only [smul_smul]⟩)

/-- FG's symmetric square `v ↦ v²` of `ℝ²` onto the future null cone,
`(v₀² + v₁², v₀² − v₁², 2v₀v₁)`, with `⟨v², w²⟩ = 2Δ(v, w)²`. -/
def symSq (v : Fin 2 → ℝ) : Fin 3 → ℝ := ![v 0 ^ 2 + v 1 ^ 2, v 0 ^ 2 - v 1 ^ 2, 2 * v 0 * v 1]

/-- The all-legs graph, two tripods with every half-edge a leg (no edges). -/
def legGraph : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair := id
  pair_involutive _ := rfl

/-- Degenerate case: a graph with legs (here the all-legs graph) is dual to no ideal
triangulation of any `𝐇/π`, so it carries no Penner coordinates.
Catalogue: qt-def-penner-coordinates-lambda-lengths. -/
theorem isEmpty_idealTriangulationLift_legGraph (ρ : FuchsianAction π) :
    IsEmpty (ρ.IdealTriangulationLift legGraph) :=
  ⟨fun T => T.pair_ne ((0 : Fin 2), 0) rfl⟩

end SkeinTeichmullerPennerSanity
