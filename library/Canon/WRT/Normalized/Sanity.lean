/-
Tests for the quantum invariant in Witten's normalisation.
-/
import Canon.WRT.Normalized
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.Kirby.SurgeryClosed
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryLensSpace
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Manifold.Orientation.CircleProdSphere
import Canon.Lemmas.WRT.WittenQuotient
import Canon.Manifold.OrientedDiffeomorphic.Sanity

/-!
# Tests for the quantum `SU(2)` invariant in Witten's normalisation

The quotient of relations, on the values that the surgery formula of Kirby and Melvin gives on
diagrams: the quotient of the value `1` of the empty diagram, a diagram of the 3-sphere, by the
value of the circle with framing `0`, a diagram of `S¹ × S²`, is `√(2/r) sin(π/r)` and nothing
else, so it is neither their product nor the inverse quotient; the quotient of the value of the
circle with framing `0` by itself is `1`; at the level `r = 3` the circle with framing `2`, a
diagram of real projective space, has the value `0`, and the quotient by this value has no value.
On numbers: the quotient of the single value `6` by the single value `3` is `2`; a denominator
`0` next to another denominator is skipped; the quotient of many-valued relations has all the
quotients as values; a relation without values, above or below, gives no value.

The normalisation: `S¹ × S²` has the value `1`, with any orientation, for every `r ≥ 3`; the
3-sphere has the value `√(2/r) sin(π/r)`, which is `1/√2` for `r = 3` and `1/2`
for `r = 4`.

The surgery formula: a surgery diagram `(D, f)` of a manifold, with `n` components and linking
matrix `B`, gives the value `b ^ (1 + n - rank B) * τ(D, f)` with `b = √(2/r) sin(π/r)`.  So a
manifold with the circle of framing `1` or `-1` as a surgery diagram has the value of the
3-sphere; at the level `r = 3` the circle with framing `3`, a diagram of a lens space, gives
`-i/√2`, and the circle with framing `2`, a diagram of real projective space, gives `0`; a knot
diagram with positive framing gives `b` times the quotient of sums displayed in the source.  Every
lens space `L(p, 1)` has the circle with framing `p` as a surgery diagram, so at the level `r = 3`
the lens space `L(3, 1)` has the value `-i/√2` and real projective space has the value `0`.

The relation with the normalisation of Kirby and Melvin: `Z_r` has the value `b * t` for every
value `t` of `τ_r`; if `τ_r(S¹ × S²)` has no other value than `1/b`, these are all the values, and
if moreover `τ_r(M)` has one value `t` only then `Z_r(M)` has the one value `b * t`.  That every
closed connected oriented 3-manifold has exactly one value is the theorem of Reshetikhin and Turaev,
which the library proves as `WRT.IsWittenValue.existsUnique`.

The choices: the values of `τ_r(S¹ × S²)` do not depend on the orientation of `S¹ × S²`, so one
orientation of it gives the same relation as all of them; a value passes to every oriented
manifold related by an orientation-preserving diffeomorphism, so the 3-sphere with the opposite
orientation has the same value.

What has no value: nothing for `r < 2`, and no manifold that is not compact, not connected,
empty or not of dimension `3`; a manifold has a value of `Z_r` exactly when it has one of `τ_r`.
-/

namespace WRT

open scoped Manifold ContDiff Real
open Metric Complex

/-! ### The quotient of two relations -/

/-- The quotient of the value of the empty diagram, a surgery diagram of the 3-sphere, by the
value of the circle with framing `0`, a surgery diagram of `S¹ × S²`, both in the normalisation
of Kirby and Melvin: its only value is `√(2/r) sin(π/r)`, for every `r ≥ 2`. -/
theorem isWittenValueOf_empty_circle_zero (r : ℕ) (hr : 2 ≤ r) (D D₀ : Diagram.PD)
    (o : D.Orientation) (o₀ : D₀.Orientation) (f : D.Component → ℤ) (f₀ : D₀.Component → ℤ)
    (h : D.numCrossings = 0) (hl : D.loops = 0) (h₀ : D₀.numCrossings = 0) (hl₀ : D₀.loops = 1)
    (hf₀ : ∀ c, f₀ c = 0) (z : ℂ) :
    IsWittenValue.Of (· = IsKirbyMelvinValue.diagramValue r D o f)
        (· = IsKirbyMelvinValue.diagramValue r D₀ o₀ f₀) z ↔
      z = ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) := by
  have hb : ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_mul_sin_pos hr).ne'
  rw [IsKirbyMelvinValue.diagramValue_of_loops_eq_zero r D o f h hl,
    IsKirbyMelvinValue.diagramValue_zero_of_loops_eq_one hr D₀ o₀ f₀ h₀ hl₀ hf₀,
    Complex.ofReal_inv]
  constructor
  · rintro ⟨t, t₀, rfl, rfl, -, rfl⟩
    rw [one_div, inv_inv]
  · rintro rfl
    exact ⟨1, _, rfl, rfl, inv_ne_zero hb, by rw [one_div, inv_inv]⟩

/-- The quotient of the value of the circle with framing `0` by itself has the single value `1`,
for every `r ≥ 2`. -/
theorem isWittenValueOf_circle_zero_circle_zero (r : ℕ) (hr : 2 ≤ r) (D₀ : Diagram.PD)
    (o₀ : D₀.Orientation) (f₀ : D₀.Component → ℤ) (h₀ : D₀.numCrossings = 0)
    (hl₀ : D₀.loops = 1) (hf₀ : ∀ c, f₀ c = 0) (z : ℂ) :
    IsWittenValue.Of (· = IsKirbyMelvinValue.diagramValue r D₀ o₀ f₀)
        (· = IsKirbyMelvinValue.diagramValue r D₀ o₀ f₀) z ↔ z = 1 := by
  have hb : ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_mul_sin_pos hr).ne'
  rw [IsKirbyMelvinValue.diagramValue_zero_of_loops_eq_one hr D₀ o₀ f₀ h₀ hl₀ hf₀,
    Complex.ofReal_inv]
  constructor
  · rintro ⟨t, t₀, rfl, rfl, h0, rfl⟩
    exact div_self h0
  · rintro rfl
    exact ⟨_, _, rfl, rfl, inv_ne_zero hb, (div_self (inv_ne_zero hb)).symm⟩

/-- At the level `r = 3` the circle with framing `2`, a surgery diagram of real projective
3-space, has the value `0` in the normalisation of Kirby and Melvin: the quotient by this value
has no value, whatever the numerators.  There is no division by zero. -/
theorem not_isWittenValueOf_three_circle_two (V : ℂ → Prop) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1)
    (hf : ∀ c, f c = 2) (z : ℂ) :
    ¬ IsWittenValue.Of V (· = IsKirbyMelvinValue.diagramValue 3 D o f) z := by
  have hv : IsKirbyMelvinValue.diagramValue 3 D o f = 0 := by
    unfold IsKirbyMelvinValue.diagramValue
    rw [diagramInvariant_three_circle_two _ (isPrimitiveRoot_neg_exp (r := 3) (by norm_num)) D o
      f h hl hf, mul_zero]
  rintro ⟨t, t₀, -, rfl, h0, -⟩
  exact h0 hv

/-- A relation whose only value is `0` gives no quotient at all: there is no division by zero,
whatever the numerators. -/
theorem not_isWittenValueOf_zero (V : ℂ → Prop) (z : ℂ) : ¬ IsWittenValue.Of V (· = 0) z := by
  rintro ⟨t, t₀, -, rfl, h, -⟩
  exact h rfl

/-- The quotient of the relation with the single value `6` by the relation with the single value
`3` has the single value `2`: not the product `18`, and not the inverse quotient `1/2`. -/
theorem isWittenValueOf_six_three (z : ℂ) : IsWittenValue.Of (· = 6) (· = 3) z ↔ z = 2 := by
  constructor
  · rintro ⟨t, t₀, rfl, rfl, -, rfl⟩
    norm_num
  · rintro rfl
    exact ⟨6, 3, rfl, rfl, by norm_num, by norm_num⟩

/-- Of the denominators `0` and `2` the first is skipped: the quotient of `4` by them has the
single value `2`, and `4 / 0`, which is `0` in Lean, is not a value. -/
theorem isWittenValueOf_four_zero_or_two (z : ℂ) :
    IsWittenValue.Of (· = 4) (fun t₀ => t₀ = 0 ∨ t₀ = 2) z ↔ z = 2 := by
  constructor
  · rintro ⟨t, t₀, rfl, rfl | rfl, h, rfl⟩
    · exact absurd rfl h
    · norm_num
  · rintro rfl
    exact ⟨4, 2, rfl, Or.inr rfl, by norm_num, by norm_num⟩

/-- The quotient of many-valued relations has every quotient as a value: the numerators `1`, `2`
and the denominators `1`, `2` give `1`, `2` and `1/2`, and nothing else. -/
theorem isWittenValueOf_one_or_two (z : ℂ) :
    IsWittenValue.Of (fun t => t = 1 ∨ t = 2) (fun t₀ => t₀ = 1 ∨ t₀ = 2) z ↔
      z = 1 ∨ z = 2 ∨ z = 1 / 2 := by
  constructor
  · rintro ⟨t, t₀, rfl | rfl, rfl | rfl, -, rfl⟩
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inl (by norm_num)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by norm_num, by norm_num⟩
    · exact ⟨2, 1, Or.inr rfl, Or.inl rfl, by norm_num, by norm_num⟩
    · exact ⟨1, 2, Or.inl rfl, Or.inr rfl, by norm_num, rfl⟩

/-- A relation without values gives no quotient, as numerator or as denominator. -/
theorem not_isWittenValueOf_false (V : ℂ → Prop) (z : ℂ) :
    ¬ IsWittenValue.Of (fun _ => False) V z ∧ ¬ IsWittenValue.Of V (fun _ => False) z :=
  ⟨fun ⟨_, _, h, _⟩ => h, fun ⟨_, _, _, h, _⟩ => h⟩

/-! ### The normalisation -/

/-- Witten's normalisation: the product `S¹ × S²`, with any orientation, has the value `1` for
every `r ≥ 3`. -/
theorem isWittenValue_circle_prod_sphere (r : ℕ) (hr : 3 ≤ r)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsWittenValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o 1 := by
  have hb : ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_mul_sin_pos (Nat.le_of_succ_le hr)).ne'
  have h := (isKirbyMelvinValue_inv_circle_prod_sphere hr o).isWittenValue
  rwa [Complex.ofReal_inv, mul_inv_cancel₀ hb] at h

/-- The 3-sphere with its standard orientation has the value `1` of the quantum invariant in the
normalisation of Kirby and Melvin, for every `r ≥ 3`: the empty diagram is a surgery diagram of
it. -/
theorem isKirbyMelvinValue_one_sphere (r : ℕ) (hr : 3 ≤ r) :
    IsKirbyMelvinValue r (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      1 := by
  obtain ⟨o'⟩ := Diagram.PD.nonempty_orientation
    (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, 0⟩ : Diagram.PD)
  obtain ⟨e, he⟩ := Diagram.PD.isFramedDiagramOfSphere_unlink 0 (fun i => i.elim0) o'
  exact ⟨hr, _, o', _, ⟨0, _, he, Kirby.isSurgery_sphere_of_fin_zero _⟩,
    (IsKirbyMelvinValue.diagramValue_of_loops_eq_zero r _ o' _ rfl rfl).symm⟩

/-- The 3-sphere with its standard orientation has the value `√(2/r) sin(π/r)` for every
`r ≥ 3`: in terms of the level `k = r - 2` this is `√(2/(k+2)) sin(π/(k+2))`. -/
theorem isWittenValue_sphere (r : ℕ) (hr : 3 ≤ r) :
    IsWittenValue r (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) := by
  have h := (isKirbyMelvinValue_one_sphere r hr).isWittenValue
  rwa [mul_one] at h

/-- For `r = 3`, Witten's level `1`, the 3-sphere has the value `1/√2`. -/
theorem isWittenValue_three_sphere :
    IsWittenValue 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (((√2)⁻¹ : ℝ) : ℂ) := by
  have h := isWittenValue_sphere 3 (by norm_num)
  rwa [sqrt_mul_sin_three] at h

/-- For `r = 4`, Witten's level `2`, the 3-sphere has the value `1/2`. -/
theorem isWittenValue_four_sphere :
    IsWittenValue 4 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (1 / 2) := by
  have h := isWittenValue_sphere 4 (by norm_num)
  have h4 : √(2 / ((4 : ℕ) : ℝ)) * Real.sin (π / ((4 : ℕ) : ℝ)) = 1 / 2 := by
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.sin_pi_div_four,
      show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hs2 : √2 ≠ 0 := by positivity
    field_simp
  rw [h4] at h
  convert h using 1
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J 1 M] {o : Manifold.Orientation J M}

/-! ### The surgery formula -/

/-- The surgery formula in Witten's normalisation: a surgery diagram `(D, f)` of `(M, o)` with `n`
components and linking matrix `B` gives the value `b ^ (1 + n - rank B) * τ(D, f)` of `Z_r(M)`,
where `b = √(2/r) sin(π/r)` and `τ(D, f)` is the number `WRT.diagramInvariant` of the diagram at
the Kauffman bracket variable `WRT.wittenRoot r`. -/
theorem isWittenValue_of_isSurgeryDiagram (r : ℕ) (hr : 3 ≤ r) (D : Diagram.PD)
    (o' : D.Orientation) (f : D.Component → ℤ) (hD : IsSurgeryDiagram D o' f M o) :
    IsWittenValue r M o
      (((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ^
          (1 + (Fintype.card D.Component -
            ((framedLinkingMatrix D o' f).map (Int.cast : ℤ → ℝ)).rank)) *
        diagramInvariant (wittenRoot r) r D o' f) := by
  have h : IsKirbyMelvinValue r M o (IsKirbyMelvinValue.diagramValue r D o' f) :=
    ⟨hr, D, o', f, hD, rfl⟩
  have h2 := h.isWittenValue
  unfold IsKirbyMelvinValue.diagramValue at h2
  rwa [← mul_assoc, ← pow_succ', Nat.add_comm] at h2

/-- A manifold with the circle of framing `1` or `-1` as a surgery diagram has the value
`√(2/r) sin(π/r)` of the 3-sphere, for every `r ≥ 3`. -/
theorem isWittenValue_of_circle_one (r : ℕ) (hr : 3 ≤ r) (D : Diagram.PD) (o' : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hf : ∀ c, f c = ε) (hD : IsSurgeryDiagram D o' f M o) :
    IsWittenValue r M o ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  have hv := isWittenValue_of_isSurgeryDiagram r hr D o' f hD
  have hA := isPrimitiveRoot_neg_exp (r := r) (by omega)
  rcases hε with rfl | rfl
  · rw [diagramInvariant_circle_one (wittenRoot r) (Nat.le_of_succ_le hr) hA D o' f h hl hf,
      rank_framedLinkingMatrix_of_loops_eq_one D o' f h hl 1 hf, hc] at hv
    simpa using hv
  · rw [diagramInvariant_circle_neg_one (wittenRoot r) (Nat.le_of_succ_le hr) hA D o' f h hl hf,
      rank_framedLinkingMatrix_of_loops_eq_one D o' f h hl (-1) hf, hc] at hv
    simpa using hv

/-- At the level `r = 3` a manifold with the circle of framing `3` as a surgery diagram, as the
lens space `L(3, 1)`, has the value `-i/√2`. -/
theorem isWittenValue_three_of_circle_three (D : Diagram.PD) (o' : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = 3)
    (hD : IsSurgeryDiagram D o' f M o) : IsWittenValue 3 M o (-I / (√2 : ℝ)) := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  have hv := isWittenValue_of_isSurgeryDiagram 3 (by norm_num) D o' f hD
  rw [diagramInvariant_three_circle_three _ (isPrimitiveRoot_neg_exp (r := 3) (by norm_num)) D
      o' f h hl hf,
    rank_framedLinkingMatrix_of_loops_eq_one D o' f h hl 3 hf, hc, sqrt_mul_sin_three,
    show ((wittenRoot 3 : ℂˣ) : ℂ) ^ 3 = -I from neg_exp_pi_div_six_pow_three] at hv
  convert hv using 1
  push_cast
  simp
  ring

/-- At the level `r = 3` a manifold with the circle of framing `2` as a surgery diagram, as real
projective 3-space, has the value `0`: the invariant can vanish. -/
theorem isWittenValue_three_of_circle_two (D : Diagram.PD) (o' : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = 2)
    (hD : IsSurgeryDiagram D o' f M o) : IsWittenValue 3 M o 0 := by
  have hv := isWittenValue_of_isSurgeryDiagram 3 (by norm_num) D o' f hD
  rwa [diagramInvariant_three_circle_two _ (isPrimitiveRoot_neg_exp (r := 3) (by norm_num)) D
    o' f h hl hf, mul_zero] at hv

/-- Every lens space `L(p, 1)`, `p ≥ 1`, with one of its orientations, has the circle with
framing `p` as a surgery diagram. -/
theorem exists_lensSpace_isSurgeryDiagram {p : ℕ} (hp : 0 < p) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (D : Diagram.PD) (o' : D.Orientation),
      Nonempty (Manifold3.LensSpace p 1 ≃ₜ M.carrier) ∧ D.numCrossings = 0 ∧ D.loops = 1 ∧
        IsSurgeryDiagram D o' (fun _ => p) M.carrier M.orientation := by
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery ⟨Knot.unlink 1, fun _ => p⟩
  obtain ⟨o'⟩ := Diagram.PD.nonempty_orientation
    (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, 1⟩ : Diagram.PD)
  refine ⟨M, _, o', Kirby.IsSurgery.nonempty_homeomorph_lensSpace hp (o := M.orientation) ?_, rfl,
    rfl, 1, _, Diagram.PD.isFramedDiagramOfSphere_unknot p o', hM⟩
  rw [Kirby.greatCircle_eq_unlink_one_toSphere]
  exact hM

/-- At the level `r = 3` the lens space `L(3, 1)`, with one of its orientations, has the value
`-i/√2`. -/
theorem exists_isWittenValue_three_lensSpace_three :
    ∃ M : BordismB.ClosedOrientedManifold 3, Nonempty (Manifold3.LensSpace 3 1 ≃ₜ M.carrier) ∧
      IsWittenValue 3 M.carrier M.orientation (-I / (√2 : ℝ)) := by
  obtain ⟨M, D, o', e, h, hl, hD⟩ := exists_lensSpace_isSurgeryDiagram (p := 3) (by norm_num)
  exact ⟨M, e, isWittenValue_three_of_circle_three D o' _ h hl (fun _ => rfl) hD⟩

/-- At the level `r = 3` real projective space, the lens space `L(2, 1)`, has the value `0`. -/
theorem exists_isWittenValue_three_lensSpace_two :
    ∃ M : BordismB.ClosedOrientedManifold 3, Nonempty (Manifold3.LensSpace 2 1 ≃ₜ M.carrier) ∧
      IsWittenValue 3 M.carrier M.orientation 0 := by
  obtain ⟨M, D, o', e, h, hl, hD⟩ := exists_lensSpace_isSurgeryDiagram (p := 2) (by norm_num)
  exact ⟨M, e, isWittenValue_three_of_circle_two D o' _ h hl (fun _ => rfl) hD⟩

/-- The surgery formula of the source for a knot with positive framing, in Witten's
normalisation: a manifold with a framed knot diagram with positive framing as a surgery diagram
has the value `√(2/r) sin(π/r)` times the quotient of the sum over the colours of the coloured
brackets of the diagram by the same sum for the unknot with framing `1`. -/
theorem isWittenValue_of_knot_of_pos (r : ℕ) (hr : 3 ≤ r) (D : Diagram.PD) (o' : D.Orientation)
    (f : D.Component → ℤ) (hc : Fintype.card D.Component = 1) (hf : ∀ c, 0 < f c)
    (hD : IsSurgeryDiagram D o' f M o) :
    IsWittenValue r M o (((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) *
      (colouredSum (wittenRoot r) (Finset.range (r - 1)) D o' f /
        colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1)) := by
  have hv := isWittenValue_of_isSurgeryDiagram r hr D o' f hD
  rw [diagramInvariant_knot_of_pos _ r D o' f hc hf (by omega),
    rank_framedLinkingMatrix_knot D o' f hc (fun c => (hf c).ne'), hc] at hv
  simpa using hv

/-! ### The normalisation of Kirby and Melvin -/

/-- If `1 / (√(2/r) sin(π/r))` is the only value of `τ_r(S¹ × S²)`, then Witten's normalisation
is `√(2/r) sin(π/r)` times the normalisation of Kirby and Melvin: the values of `Z_r(M)` are the
products of `√(2/r) sin(π/r)` with the values of `τ_r(M)`.  That these products are values needs
no hypothesis. -/
theorem isWittenValue_iff_exists_isKirbyMelvinValue (r : ℕ) (z : ℂ) :
    ((∃ t, IsKirbyMelvinValue r M o t ∧ z = ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * t) →
        IsWittenValue r M o z) ∧
      ((∀ (o₀ : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
            (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (t₀ : ℂ),
          IsKirbyMelvinValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o₀ t₀ →
            t₀ = (((√(2 / r) * Real.sin (π / r))⁻¹ : ℝ) : ℂ)) →
        (IsWittenValue r M o z ↔
          ∃ t, IsKirbyMelvinValue r M o t ∧
            z = ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * t)) := by
  have key : (∃ t, IsKirbyMelvinValue r M o t ∧
      z = ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * t) → IsWittenValue r M o z := by
    rintro ⟨t, ht, rfl⟩
    exact ht.isWittenValue
  refine ⟨key, fun h₀ => ⟨?_, key⟩⟩
  rintro ⟨t, t₀, ht, ⟨o₀, ht₀⟩, -, rfl⟩
  refine ⟨t, ht, ?_⟩
  rw [h₀ o₀ t₀ ht₀, Complex.ofReal_inv, div_inv_eq_mul, mul_comm]

/-- The invariant of the source back: if `1 / (√(2/r) sin(π/r))` is the only value of
`τ_r(S¹ × S²)` and `t` is the only value of `τ_r(M)`, then `Z_r(M)` has exactly one value, the
number `√(2/r) sin(π/r) * t`, which is `τ_r(M) / τ_r(S¹ × S²)`. -/
theorem isWittenValue_iff_of_unique (r : ℕ) (t z : ℂ)
    (h₀ : ∀ (o₀ : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (t₀ : ℂ),
      IsKirbyMelvinValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o₀ t₀ →
        t₀ = (((√(2 / r) * Real.sin (π / r))⁻¹ : ℝ) : ℂ))
    (ht : IsKirbyMelvinValue r M o t) (hM : ∀ t', IsKirbyMelvinValue r M o t' → t' = t) :
    IsWittenValue r M o z ↔ z = ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * t := by
  rw [(isWittenValue_iff_exists_isKirbyMelvinValue r z).2 h₀]
  constructor
  · rintro ⟨t', ht', rfl⟩
    rw [hM t' ht']
  · rintro rfl
    exact ⟨t, ht, rfl⟩

/-- At the level `r = 3` the quotient by the value `√2` of `S¹ × S²`: a value `t` of `τ_3(M)`
gives the value `t / √2` of `Z_3(M)`. -/
theorem IsKirbyMelvinValue.isWittenValue_three {t : ℂ} (h : IsKirbyMelvinValue 3 M o t) :
    IsWittenValue 3 M o (t / (√2 : ℝ)) := by
  have h2 := h.isWittenValue
  rw [sqrt_mul_sin_three] at h2
  convert h2 using 1
  push_cast
  ring

/-! ### The choices -/

/-- A value of the quantum invariant in the normalisation of Kirby and Melvin passes to every
oriented manifold related by an orientation-preserving diffeomorphism; hence the values of
`τ_r(S¹ × S²)` do not depend on the orientation of `S¹ × S²`, which a reflection of the sphere
reverses. -/
theorem isKirbyMelvinValue_circle_prod_sphere_iff (r : ℕ) (t : ℂ)
    (o₀ o₁ : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsKirbyMelvinValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o₀ t ↔
      IsKirbyMelvinValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o₁ t := by
  have key : ∀ o o' : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsKirbyMelvinValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o t →
        IsKirbyMelvinValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o' t := by
    rintro o o' ⟨hr, D, od, f, ⟨n, L, hD, hL⟩, rfl⟩
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
    have hd : o.Diffeomorphic o' := by
      rcases Manifold.Orientation.eq_or_eq_neg o' o with h | h
      · rw [h]
        exact Manifold.Orientation.Diffeomorphic.refl o
      · rw [h]
        exact Manifold.Orientation.diffeomorphic_neg_circle_prod_sphere (n := 2) (by norm_num) o
    exact ⟨hr, D, od, f, ⟨n, L, hD, hL.of_diffeomorphic hd⟩, rfl⟩
  exact ⟨key o₀ o₁, key o₁ o₀⟩

/-- The orientation of `S¹ × S²` does not matter: with any one orientation `o₀` of `S¹ × S²`, the
values of `Z_r(M)` are the numbers `z` with `z * t₀ = t` for a value `t` of `τ_r(M)` and a value
`t₀ ≠ 0` of `τ_r` of `S¹ × S²` with the orientation `o₀`. -/
theorem isWittenValue_iff_of_orientation (r : ℕ) (z : ℂ)
    (o₀ : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsWittenValue r M o z ↔ ∃ t t₀ : ℂ, z * t₀ = t ∧ t₀ ≠ 0 ∧ IsKirbyMelvinValue r M o t ∧
      IsKirbyMelvinValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o₀ t₀ := by
  constructor
  · rintro ⟨t, t₀, ht, ⟨o₁, ht₀⟩, h0, rfl⟩
    exact ⟨t, t₀, div_mul_cancel₀ t h0, h0, ht,
      (isKirbyMelvinValue_circle_prod_sphere_iff r t₀ o₁ o₀).1 ht₀⟩
  · rintro ⟨t, t₀, rfl, h0, ht, ht₀⟩
    exact ⟨_, t₀, ht, ⟨o₀, ht₀⟩, h0, (mul_div_cancel_right₀ z h0).symm⟩

/-- The invariance that makes `Z_r` an invariant of oriented manifolds: a value of an oriented
manifold is a value of every oriented manifold related to it by an orientation-preserving
diffeomorphism. -/
theorem IsWittenValue.of_diffeomorphic [IsManifold J ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold J' ∞ M']
    {o' : Manifold.Orientation J' M'} {r : ℕ} {z : ℂ} (h : IsWittenValue r M o z)
    (hd : o.Diffeomorphic o') : IsWittenValue r M' o' z := by
  obtain ⟨t, t₀, ⟨hr, D, od, f, ⟨n, L, hD, hL⟩, rfl⟩, ht₀, h0, rfl⟩ := h
  exact ⟨_, t₀, ⟨hr, D, od, f, ⟨n, L, hD, hL.of_diffeomorphic hd⟩, rfl⟩, ht₀, h0, rfl⟩

/-- The 3-sphere with the orientation opposite to the standard one has the same value
`√(2/r) sin(π/r)`: a reflection of the sphere reverses its orientation. -/
theorem isWittenValue_sphere_neg (r : ℕ) (hr : 3 ≤ r) :
    IsWittenValue r (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (-Manifold.sphereOrientation 3)
      ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) :=
  (isWittenValue_sphere r hr).of_diffeomorphic
    (Manifold.Orientation.diffeomorphic_neg_sphereOrientation 3)

/-! ### What has no value -/

/-- A manifold has a value of `Z_r` exactly when it has a value of `τ_r`: the quotient by the
value of `S¹ × S²` loses nothing and adds nothing. -/
theorem exists_isWittenValue_iff (r : ℕ) :
    (∃ z, IsWittenValue r M o z) ↔ ∃ t, IsKirbyMelvinValue r M o t := by
  constructor
  · rintro ⟨z, t, t₀, ht, -⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, ht.isWittenValue⟩

/-- There is a value only for `r ≥ 3`, that is for the levels `k = r - 2 ≥ 1`. -/
theorem IsWittenValue.three_le {r : ℕ} {z : ℂ} (h : IsWittenValue r M o z) : 3 ≤ r := by
  obtain ⟨t, t₀, ht, -⟩ := h
  exact ht.1

/-- There is no value for `r = 1`. -/
theorem not_isWittenValue_one (z : ℂ) : ¬ IsWittenValue 1 M o z := fun h => by
  have := h.three_le
  omega

/-- There is no value for `r = 2`, the level `0`, which the source leaves out. -/
theorem not_isWittenValue_two (z : ℂ) : ¬ IsWittenValue 2 M o z := fun h => by
  have := h.three_le
  omega

/-- A manifold with a value is compact: it is the result of surgery on a framed link. -/
theorem IsWittenValue.compactSpace {r : ℕ} {z : ℂ} (h : IsWittenValue r M o z) :
    CompactSpace M := by
  obtain ⟨t, t₀, ⟨-, D, o', f, ⟨n, L, -, hL⟩, -⟩, -⟩ := h
  exact hL.compactSpace

/-- A manifold with a value is connected. -/
theorem IsWittenValue.connectedSpace {r : ℕ} {z : ℂ} (h : IsWittenValue r M o z) :
    ConnectedSpace M := by
  obtain ⟨t, t₀, ⟨-, D, o', f, ⟨n, L, -, hL⟩, -⟩, -⟩ := h
  exact hL.connectedSpace

/-- A manifold with a value has dimension `3`. -/
theorem IsWittenValue.finrank_eq {r : ℕ} {z : ℂ} (h : IsWittenValue r M o z) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨t, t₀, ⟨-, D, o', f, ⟨n, L, -, hL⟩, -⟩, -⟩ := h
  exact hL.finrank_eq

/-- A manifold with a value is not empty. -/
theorem IsWittenValue.nonempty {r : ℕ} {z : ℂ} (h : IsWittenValue r M o z) : Nonempty M := by
  obtain ⟨t, t₀, ⟨-, D, o', f, ⟨n, L, -, hL⟩, -⟩, -⟩ := h
  exact hL.nonempty

/-- The 2-sphere has no value, whatever its orientation: it is not a 3-manifold. -/
theorem not_isWittenValue_sphere_two (r : ℕ) (z : ℂ)
    (o : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ IsWittenValue r (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o z := fun h => by
  have h3 := h.finrank_eq
  rw [finrank_euclideanSpace_fin] at h3
  norm_num at h3

/-- A manifold that is not compact has no value. -/
theorem not_isWittenValue_of_noncompactSpace [NoncompactSpace M] (r : ℕ) (z : ℂ) :
    ¬ IsWittenValue r M o z := fun h =>
  not_compactSpace_iff.2 ‹NoncompactSpace M› h.compactSpace

/-- Euclidean 3-space has no value, whatever its orientation. -/
theorem not_isWittenValue_euclideanSpace (r : ℕ) (z : ℂ)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsWittenValue r (EuclideanSpace ℝ (Fin 3)) o z :=
  not_isWittenValue_of_noncompactSpace r z

/-- The invariant is indexed by `r = k + 2` with levels `k ≥ 1`: there is no value for `r < 3`,
whatever the manifold. -/
theorem not_isWittenValue_of_lt_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) {r : ℕ} (hr : r < 3)
    (z : ℂ) : ¬ IsWittenValue r M o z := fun ⟨_, _, ht, _⟩ => by
  have h := ht.1
  omega

end WRT
