/-
Tests of the surgery formula for the quantum SU(2) and SO(3) invariants of surgery on a knot.
-/
import Canon.WRT.KnotSurgeryFormula
import Canon.WRT.KirbyMelvin.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.LinkPoly.ColoredJones.Sanity
import Canon.Lemmas.WRT.KnotSurgeryFive
import Canon.Lemmas.WRT.KnotSurgeryFormula

/-!
# Tests for `WRT.IsKnotSurgeryFormulaValue`, the surgery formula for a knot

The relation is tested for both invariants: `SU(2)` (the flag `false`) and `SO(3)` (the flag
`true`).

* The 3-sphere, obtained by surgery on the unknot with framing `1`, has the value `1` of both
  invariants at every level.
* The `SU(2)` values are exactly the numbers that the formula of Kirby and Melvin
  (`WRT.IsKirbyMelvinValue`) gives on the diagrams of knots with positive framing.
* On the unknot with framing `p`, whose surgery is the lens space `L(p, 1)`, the formula gives
  `(∑ [n]² q^((n²-1)/4))⁻¹ ∑ [n]² q^(p(n²-1)/4)`; at `r = 3` this is `(1 + iᵖ) / (1 + i)`, which is
  `0` for `p = 2`, and at `r = 4` and `p = 2` it is `2 cos(3π/8)`.
* At `r = 3` the `SO(3)` invariant is `1` on every manifold that has a value, and at every odd
  level the two invariants of the lens spaces `L(p, 1)` differ by the factor
  `(1 + (-iʳ)ᵖ) / (1 - iʳ)`, the `SU(2)` invariant of level `3` or its conjugate.
* On the right-handed trefoil with framing `1`, whose surgery is the Poincaré homology sphere
  with its orientation reversed, the `SO(3)` formula of level `5` gives
  `1 + q⁻¹ (1 + q⁻¹) (1 - q⁻³)`; on the left-handed trefoil it gives another number.
* There is no value for `r < 3`, for even `r` in the `SO(3)` case, or for a manifold that is not
  compact; the unknot with framing `0` or `-1` and the empty diagram are not diagrams of a knot
  with positive framing.
-/

namespace WRT.KnotSurgeryFormulaSanity

open scoped Manifold ContDiff Real
open Metric Complex

/-! ### The quantum integers and the numbers `Q_n` -/

/-- `[1] = 1` at every level `r ≥ 2`. -/
theorem surgeryQuantumInteger_one : ∀ r : ℕ, 2 ≤ r → surgeryQuantumInteger r 1 = 1 := by
  intro r hr
  unfold surgeryQuantumInteger
  rw [pow_one, pow_one]
  exact div_self (exp_sub_exp_neg_ne_zero hr)

/-- `[2] = q^(1/2) + q^(-1/2) = 2 cos(π/r)` at every level `r ≥ 2`. -/
theorem surgeryQuantumInteger_two :
    ∀ r : ℕ, 2 ≤ r → surgeryQuantumInteger r 2 = 2 * Real.cos (π / r) := by
  intro r hr
  unfold surgeryQuantumInteger
  rw [div_eq_iff (exp_sub_exp_neg_ne_zero hr)]
  have h1 : cexp (π * I / r) + cexp (-(π * I / r)) = 2 * Real.cos (π / r) := by
    have e1 : (π : ℂ) * I / r = ((π / r : ℝ) : ℂ) * I := by push_cast; ring
    rw [e1, show -(((π / r : ℝ) : ℂ) * I) = -((π / r : ℝ) : ℂ) * I by ring, Complex.ofReal_cos]
    have h2 := Complex.two_cos ((π / r : ℝ) : ℂ)
    linear_combination -h2
  rw [← h1]
  ring

/-- `[0] = 0` and `[r] = 0`: the colours `0` and `r` do not contribute. -/
theorem surgeryQuantumInteger_zero_and_self :
    ∀ r : ℕ, r ≠ 0 → surgeryQuantumInteger r 0 = 0 ∧ surgeryQuantumInteger r r = 0 := by
  intro r hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hxr : cexp (π * I / r) ^ r = -1 := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hr0, Complex.exp_pi_mul_I]
  have hyr : cexp (-(π * I / r)) ^ r = -1 := by
    rw [← Complex.exp_nat_mul, mul_neg, mul_div_cancel₀ _ hr0, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  unfold surgeryQuantumInteger
  constructor
  · simp
  · rw [hxr, hyr]
    simp

/-- At `r = 3` the quantum integer `[2]` is `1`, and at `r = 4` it is `√2`. -/
theorem surgeryQuantumInteger_three_two :
    surgeryQuantumInteger 3 2 = 1 ∧ surgeryQuantumInteger 4 2 = √2 := by
  constructor
  · rw [surgeryQuantumInteger_two 3 (by norm_num)]
    have h : Real.cos (π / ((3 : ℕ) : ℝ)) = 1 / 2 := by
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]
    rw [h]
    push_cast
    ring
  · rw [surgeryQuantumInteger_two 4 (by norm_num)]
    have h : Real.cos (π / ((4 : ℕ) : ℝ)) = √2 / 2 := by
      rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.cos_pi_div_four]
    rw [h]
    push_cast
    ring

/-- On the unknot with framing `p` the number `Q_n` is `q^(p(n²-1)/4) [n]`, for `n ≥ 1`. -/
theorem knotColoredJonesValue_roundCircle :
    ∀ (r : ℕ), 2 ≤ r → ∀ (p : ℤ) (n : ℕ),
      knotColoredJonesValue r LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => p)
          (n + 1)
        = cexp (π * I / (2 * r)) ^ (p * (((n + 1 : ℕ) : ℤ) ^ 2 - 1))
          * surgeryQuantumInteger r (n + 1) := by
  intro r hr p n
  have hc : Fintype.card LinkPoly.roundCircle.Component = 1 :=
    card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hc
  rw [surgeryQuantumInteger_succ hr]
  unfold knotColoredJonesValue
  rw [LinkPoly.eval₂_coloredJones, coloredJonesAt_roundCircle_succ, Fintype.prod_unique]

/-- The number `Q_1` is `1` on every framed diagram: the trivial representation. -/
theorem knotColoredJonesValue_one_eq :
    ∀ (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      knotColoredJonesValue r D o f 1 = 1 :=
  knotColoredJonesValue_one

/-- No default value is used in the formula: for `r ≥ 3` the number `q^(1/2) - q^(-1/2)`, by
which the quantum integers are divided, and the sum `∑_{n=1}^{r-1} [n] Q_n(U₊)`, by which the
formula for `SU(2)` is divided, are not zero; for odd `r` the sum over the odd `n`, by which the
formula for `SO(3)` is divided, is not zero either. -/
theorem sum_surgeryQuantumInteger_mul_knotColoredJonesValue_ne_zero :
    ∀ r : ℕ, 3 ≤ r →
      cexp (π * I / r) - cexp (-(π * I / r)) ≠ 0 ∧
        ∑ n ∈ Finset.Ioo 0 r, surgeryQuantumInteger r n *
          knotColoredJonesValue r LinkPoly.roundCircle LinkPoly.roundCircleOrientation
            (fun _ => 1) n ≠ 0 ∧
        (Odd r → ∑ n ∈ (Finset.Ioo 0 r).filter Odd, surgeryQuantumInteger r n *
          knotColoredJonesValue r LinkPoly.roundCircle LinkPoly.roundCircleOrientation
            (fun _ => 1) n ≠ 0) := by
  intro r hr
  have hc : Fintype.card LinkPoly.roundCircle.Component = 1 :=
    card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl
  refine ⟨exp_sub_exp_neg_ne_zero (by omega), ?_, fun ho => ?_⟩
  · rw [Ioo_zero_eq_map_succ, sum_map_succ_eq_colouredSum (by omega) _ _ _ hc,
      colouredSum_roundCircle]
    exact colouredStabilizer_one_ne_zero _ (by omega) (isPrimitiveRoot_neg_exp (by omega))
  · rw [filter_odd_Ioo_zero_eq_map_succ, sum_map_succ_eq_colouredSum (by omega) _ _ _ hc,
      colouredSum_roundCircle]
    exact colouredStabilizer_wittenRoot_even_one_ne_zero ho hr

/-! ### Diagrams of knots with positive framing -/

/-- The code without crossings with `k` circles. -/
def circles (k : ℕ) : Diagram.PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, k⟩

/-- The round circle with framing `1` is a diagram of a knot with positive framing on which
surgery gives the 3-sphere. -/
theorem isPositiveKnotSurgeryDiagram_roundCircle_sphere :
    ∀ o : LinkPoly.roundCircle.Orientation,
      IsPositiveKnotSurgeryDiagram LinkPoly.roundCircle o (fun _ => 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  fun o => ⟨card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl, fun _ => one_pos,
    isSurgeryDiagram_roundCircle_sphere (Or.inl rfl) o⟩

/-- The round circle with framing `0` is a surgery diagram of `S¹ × S²`, and with framing `-1`
of the 3-sphere, but neither is a diagram of a knot with positive framing; the same holds for
some oriented smooth 3-manifold in place of `S¹ × S²`. -/
theorem not_isPositiveKnotSurgeryDiagram_roundCircle :
    ∀ (o : LinkPoly.roundCircle.Orientation),
      (∀ oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
          (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        IsSurgeryDiagram LinkPoly.roundCircle o (fun _ => 0)
            (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∧
          ¬ IsPositiveKnotSurgeryDiagram LinkPoly.roundCircle o (fun _ => 0)
            (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM) ∧
      (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M),
        IsSurgeryDiagram LinkPoly.roundCircle o (fun _ => 0) M oM ∧
          ¬ IsPositiveKnotSurgeryDiagram LinkPoly.roundCircle o (fun _ => 0) M oM) ∧
      (IsSurgeryDiagram LinkPoly.roundCircle o (fun _ => -1)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
        ¬ IsPositiveKnotSurgeryDiagram LinkPoly.roundCircle o (fun _ => -1)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)) := by
  intro o
  have hc : Fintype.card LinkPoly.roundCircle.Component = 1 :=
    card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl
  obtain ⟨c, -⟩ := Fintype.card_eq_one_iff.1 hc
  refine ⟨fun oM => ⟨isSurgeryDiagram_roundCircle_circle_prod_sphere o oM, fun h => ?_⟩, ?_,
    isSurgeryDiagram_roundCircle_sphere (Or.inr rfl) o, fun h => ?_⟩
  · exact absurd (h.2.1 c) (by norm_num)
  · obtain ⟨M, _, _, _, oM, h⟩ := exists_isSurgeryDiagram_roundCircle 0 o
    exact ⟨M, inferInstance, inferInstance, inferInstance, oM, h,
      fun h' => absurd (h'.2.1 c) (by norm_num)⟩
  · exact absurd (h.2.1 c) (by norm_num)

/-- The empty diagram, and the diagram of two or more circles with the framings `1`, are surgery
diagrams of some oriented manifolds, but they are not diagrams of a knot. -/
theorem not_isPositiveKnotSurgeryDiagram_circles :
    ∀ (k : ℕ), k ≠ 1 → ∀ o : (circles k).Orientation,
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M),
        IsSurgeryDiagram (circles k) o (fun _ => 1) M oM ∧
          ¬ IsPositiveKnotSurgeryDiagram (circles k) o (fun _ => 1) M oM := by
  intro k hk o
  obtain ⟨M, _, _, _, oM, h⟩ := exists_isSurgeryDiagram_unlink k 1 o
  refine ⟨M, inferInstance, inferInstance, inferInstance, oM, h, fun h' => hk ?_⟩
  have hc := card_component_of_numCrossings_eq_zero (circles k) rfl
  exact hc.symm.trans h'.1

/-- The knots with positive framing among the framed unlinks.  Let the code of `k` circles
without crossings, with the framing `p` on every circle, be a surgery diagram of `(M, oM)`: the
manifold is obtained by surgery on the trivial link of `k` components framed by `p`.  This
diagram is a diagram of a knot with positive framing for `(M, oM)` exactly when `k = 1` and
`p > 0`, and then the number that the `SU(2)` formula gives on it is a value of the quantum
`SU(2)` invariant of `(M, oM)` at every level `r ≥ 3`.  So the unknot with framing `1` counts,
the unknot with framing `0` or `-1` does not, and neither does the empty diagram nor a diagram
of two circles. -/
theorem isPositiveKnotSurgeryDiagram_circles_iff :
    ∀ (k : ℕ) (p : ℤ) (o : (circles k).Orientation) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
      (oM : Manifold.Orientation (𝓡 3) M),
      IsSurgeryDiagram (circles k) o (fun _ => p) M oM →
        (IsPositiveKnotSurgeryDiagram (circles k) o (fun _ => p) M oM ↔ k = 1 ∧ 0 < p) ∧
          (k = 1 → 0 < p → ∀ r : ℕ, 3 ≤ r →
            IsKnotSurgeryFormulaValue false r M oM
              (su2SurgeryFormula r (circles k) o fun _ => p)) := by
  intro k p o M _ _ _ oM h
  have hc : Fintype.card (circles k).Component = k :=
    card_component_of_numCrossings_eq_zero (circles k) rfl
  refine ⟨⟨fun h' => ?_, fun h' => ⟨hc.trans h'.1, fun _ => h'.2, h⟩⟩,
    fun hk hp r hr => ⟨hr, _, _, _, ⟨hc.trans hk, fun _ => hp, h⟩, rfl⟩⟩
  obtain ⟨c, -⟩ := Fintype.card_eq_one_iff.1 h'.1
  exact ⟨hc.symm.trans h'.1, h'.2.1 c⟩

/-! ### The two invariants on any manifold -/

/-- Every value of the surgery formula for `SU(2)` is a value of the quantum `SU(2)` invariant in
the normalisation of Kirby and Melvin, `WRT.IsKirbyMelvinValue`. -/
theorem isKirbyMelvinValue_of_isSU2SurgeryFormulaValue :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I' : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I' 1 M] (oM : Manifold.Orientation I' M) (r : ℕ) (t : ℂ),
      IsKnotSurgeryFormulaValue false r M oM t → IsKirbyMelvinValue r M oM t := by
  intro E _ _ H _ I' M _ _ _ oM r t h
  obtain ⟨hr, D, o, f, ⟨hc, hf, hD⟩, rfl⟩ := h
  exact ⟨by omega, D, o, f, hD, su2SurgeryFormula_eq_diagramValue (by omega) D o hc hf⟩

/-- The values of the surgery formula for `SU(2)` are the numbers that the formula of Kirby and
Melvin, `b ^ (n - rank B) * τ(D, f)` with the Kauffman brackets of the Kirby colour, gives on the
diagrams of knots with positive framing on which surgery gives the manifold. -/
theorem isSU2SurgeryFormulaValue_iff :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I' : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I' 1 M] (oM : Manifold.Orientation I' M) (r : ℕ) (t : ℂ),
      IsKnotSurgeryFormulaValue false r M oM t ↔
        3 ≤ r ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
          Fintype.card D.Component = 1 ∧ (∀ c, 0 < f c) ∧ IsSurgeryDiagram D o f M oM ∧
            t = IsKirbyMelvinValue.diagramValue r D o f := by
  intro E _ _ H _ I' M _ _ _ oM r t
  constructor
  · rintro ⟨hr, D, o, f, ⟨hc, hf, hD⟩, rfl⟩
    exact ⟨hr, D, o, f, hc, hf, hD, su2SurgeryFormula_eq_diagramValue (by omega) D o hc hf⟩
  · rintro ⟨hr, D, o, f, hc, hf, hD, rfl⟩
    exact ⟨hr, D, o, f, ⟨hc, hf, hD⟩,
      (su2SurgeryFormula_eq_diagramValue (by omega) D o hc hf).symm⟩

/-- The surgery formula as a quotient of Kauffman brackets: on a diagram of a knot with positive
framing the value `(∑ [n] Q_n(U₊))⁻¹ ∑ [n] Q_n(K)` is the bracket of the framed knot coloured by
the Kirby colour `ω_r` divided by the bracket of the unknot with framing `1` coloured by
`ω_r`. -/
theorem isSU2SurgeryFormulaValue_of_colouredSum :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I' : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I' 1 M] (oM : Manifold.Orientation I' M) (r : ℕ), 3 ≤ r →
      ∀ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
        IsPositiveKnotSurgeryDiagram D o f M oM →
          IsKnotSurgeryFormulaValue false r M oM
            (colouredSum (wittenRoot r) (Finset.range (r - 1)) D o f
              / colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1) := by
  intro E _ _ H _ I' M _ _ _ oM r hr D o f hD
  exact ⟨hr, D, o, f, hD, (su2SurgeryFormula_eq_div (by omega) D o hD.1 f).symm⟩

/-- There is no value of the surgery formula for `SU(2)` for `r < 3`, and none of the surgery
formula for `SO(3)` for even `r` or for `r < 3`. -/
theorem not_isSurgeryFormulaValue :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I' : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I' 1 M] (oM : Manifold.Orientation I' M) (r : ℕ) (t : ℂ),
      (r < 3 → ¬ IsKnotSurgeryFormulaValue false r M oM t) ∧
        (¬ Odd r ∨ r < 3 → ¬ IsKnotSurgeryFormulaValue true r M oM t) := by
  intro E _ _ H _ I' M _ _ _ oM r t
  refine ⟨fun hr h => ?_, fun hr h => ?_⟩
  · have := h.1
    omega
  · rcases hr with hr | hr
    · exact hr h.1
    · have := h.2.1
      omega

/-- A manifold has a value of the surgery formula for `SU(2)` exactly when `r ≥ 3` and it is
obtained by surgery on a knot with positive framing; it has a value of the surgery formula for
`SO(3)` exactly when moreover `r` is odd. -/
theorem exists_isSurgeryFormulaValue_iff :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I' : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I' 1 M] (oM : Manifold.Orientation I' M) (r : ℕ),
      ((∃ t, IsKnotSurgeryFormulaValue false r M oM t) ↔
        3 ≤ r ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
          IsPositiveKnotSurgeryDiagram D o f M oM) ∧
      ((∃ t, IsKnotSurgeryFormulaValue true r M oM t) ↔
        Odd r ∧ ∃ t, IsKnotSurgeryFormulaValue false r M oM t) := by
  intro E _ _ H _ I' M _ _ _ oM r
  exact ⟨⟨fun ⟨_, hr, D, o, f, hD, _⟩ => ⟨hr, D, o, f, hD⟩,
      fun ⟨hr, D, o, f, hD⟩ => ⟨_, hr, D, o, f, hD, rfl⟩⟩,
    ⟨fun ⟨_, ho, hr, D, o, f, hD, _⟩ => ⟨ho, _, hr, D, o, f, hD, rfl⟩,
      fun ⟨ho, _, hr, D, o, f, hD, _⟩ => ⟨_, ho, hr, D, o, f, hD, rfl⟩⟩⟩

/-- At the level `r = 3` the only colour of the `SO(3)` formula is `n = 1`, the trivial
representation: a manifold obtained by surgery on a knot with positive framing has the value `1`
of the surgery formula for `SO(3)`, and no other. -/
theorem isSO3SurgeryFormulaValue_three_iff :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I' : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I' 1 M] (oM : Manifold.Orientation I' M) (t : ℂ),
      IsKnotSurgeryFormulaValue true 3 M oM t ↔
        t = 1 ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
          IsPositiveKnotSurgeryDiagram D o f M oM := by
  intro E _ _ H _ I' M _ _ _ oM t
  constructor
  · rintro ⟨-, -, D, o, f, hD, rfl⟩
    exact ⟨so3SurgeryFormula_three D o hD.1 f, D, o, f, hD⟩
  · rintro ⟨rfl, D, o, f, hD⟩
    exact ⟨by decide, le_rfl, D, o, f, hD, (so3SurgeryFormula_three D o hD.1 f).symm⟩

/-- Euclidean 3-space has no value of either surgery formula: a manifold with a value is
compact. -/
theorem not_isSurgeryFormulaValue_euclideanSpace :
    ∀ (r : ℕ) (t : ℂ) (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      ¬ IsKnotSurgeryFormulaValue false r (EuclideanSpace ℝ (Fin 3)) o t ∧
        ¬ IsKnotSurgeryFormulaValue true r (EuclideanSpace ℝ (Fin 3)) o t := by
  intro r t o
  refine ⟨fun h => not_isKirbyMelvinValue_euclideanSpace r t o
    (isKirbyMelvinValue_of_isSU2SurgeryFormulaValue _ _ _ _ _ _ _ h), fun h => ?_⟩
  obtain ⟨-, hr, D, o', f, hD, -⟩ := h
  exact not_isKirbyMelvinValue_euclideanSpace r _ o
    (isKirbyMelvinValue_of_isSU2SurgeryFormulaValue _ _ _ _ _ _ _ ⟨hr, D, o', f, hD, rfl⟩)

/-! ### The 3-sphere -/

/-- The 3-sphere, obtained by surgery on the unknot with framing `1`, has the value `1` of the
quantum `SU(2)` invariant at every level `r ≥ 3`: both sums of the formula are the sum for
`U₊`. -/
theorem isSU2SurgeryFormulaValue_sphere :
    ∀ r : ℕ, 3 ≤ r →
      su2SurgeryFormula r LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => 1) = 1 ∧
        IsKnotSurgeryFormulaValue false r (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) 1 := by
  intro r hr
  have h := su2SurgeryFormula_roundCircle_one (r := r) (by omega) LinkPoly.roundCircleOrientation
  exact ⟨h, hr, _, _, _, isPositiveKnotSurgeryDiagram_roundCircle_sphere _, h.symm⟩

/-- The 3-sphere has the value `1` of the quantum `SO(3)` invariant at every odd level
`r ≥ 3`. -/
theorem isSO3SurgeryFormulaValue_sphere :
    ∀ r : ℕ, Odd r → 3 ≤ r →
      so3SurgeryFormula r LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => 1) = 1 ∧
        IsKnotSurgeryFormulaValue true r (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) 1 := by
  intro r ho hr
  have h := so3SurgeryFormula_roundCircle_one ho hr LinkPoly.roundCircleOrientation
  exact ⟨h, ho, hr, _, _, _, isPositiveKnotSurgeryDiagram_roundCircle_sphere _, h.symm⟩

/-! ### Lens spaces: surgery on the unknot with framing `p` -/

/-- The `SU(2)` formula on the unknot with framing `p`, as a sum over the colours:
`(∑_{n=1}^{r-1} [n]² q^((n²-1)/4))⁻¹ ∑_{n=1}^{r-1} [n]² q^(p(n²-1)/4)` with
`q^(1/4) = exp(πi/(2r))`; every manifold obtained by surgery on the unknot with a framing `p > 0`,
a lens space `L(p, 1)`, has this value. -/
theorem isSU2SurgeryFormulaValue_of_roundCircle :
    ∀ (r : ℕ), 3 ≤ r → ∀ (p : ℤ), 0 < p →
      su2SurgeryFormula r LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => p)
          = (∑ n ∈ Finset.Ioo 0 r, surgeryQuantumInteger r n ^ 2
              * cexp (π * I / (2 * r)) ^ ((n : ℤ) ^ 2 - 1))⁻¹
            * ∑ n ∈ Finset.Ioo 0 r, surgeryQuantumInteger r n ^ 2
              * cexp (π * I / (2 * r)) ^ (p * ((n : ℤ) ^ 2 - 1)) ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M),
          IsSurgeryDiagram LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => p) M
              oM →
            IsKnotSurgeryFormulaValue false r M oM
              (su2SurgeryFormula r LinkPoly.roundCircle LinkPoly.roundCircleOrientation
                fun _ => p) := by
  intro r hr p hp
  refine ⟨?_, fun M _ _ _ oM h => ⟨hr, _, _, _,
    ⟨card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl, fun _ => hp, h⟩, rfl⟩⟩
  have key : ∀ q : ℤ, ∀ n ∈ Finset.Ioo 0 r,
      surgeryQuantumInteger r n * knotColoredJonesValue r LinkPoly.roundCircle
          LinkPoly.roundCircleOrientation (fun _ => q) n
        = surgeryQuantumInteger r n ^ 2 * cexp (π * I / (2 * r)) ^ (q * ((n : ℤ) ^ 2 - 1)) := by
    intro q n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (Finset.mem_Ioo.1 hn).1; omega⟩
    rw [knotColoredJonesValue_roundCircle r (by omega)]
    ring
  unfold su2SurgeryFormula knotSurgeryFormula
  rw [Finset.sum_congr rfl (key 1), Finset.sum_congr rfl (key p)]
  simp only [one_mul]

/-- At the level `r = 3` the unknot with framing `p > 0` gives `(1 + iᵖ) / (1 + i)`: the values
`1`, `0`, `-i`, `1 - i` for `p = 1, 2, 3, 4`. -/
theorem isSU2SurgeryFormulaValue_three_of_roundCircle :
    ∀ p : ℤ, 0 < p →
      su2SurgeryFormula 3 LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => p)
          = (1 + I ^ p) / (1 + I) ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M),
          IsSurgeryDiagram LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => p) M
              oM →
            IsKnotSurgeryFormulaValue false 3 M oM ((1 + I ^ p) / (1 + I)) := by
  intro p hp
  have h := su2SurgeryFormula_three_roundCircle LinkPoly.roundCircleOrientation p
  exact ⟨h, fun M _ _ _ oM hD => ⟨le_rfl, _, _, _,
    ⟨card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl, fun _ => hp, hD⟩, h.symm⟩⟩

/-- Real projective 3-space: there is an oriented manifold obtained by surgery on the unknot with
framing `2`, and it has the value `0` of the quantum `SU(2)` invariant of level `3`; one obtained
with the framing `3`, the lens space `L(3, 1)`, has the value `-i`. -/
theorem isSU2SurgeryFormulaValue_three_framing_two :
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M),
      IsSurgeryDiagram LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => 2) M oM ∧
        IsKnotSurgeryFormulaValue false 3 M oM 0) ∧
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M),
      IsSurgeryDiagram LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => 3) M oM ∧
        IsKnotSurgeryFormulaValue false 3 M oM (-I) := by
  have hI : (1 : ℂ) + I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h2 : (1 + I ^ (2 : ℤ)) / (1 + I) = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_sq]
    simp
  have h3 : (1 + I ^ (3 : ℤ)) / (1 + I) = -I := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, div_eq_iff hI]
    linear_combination (I + 1) * Complex.I_sq
  constructor
  · obtain ⟨M, _, _, _, oM, h⟩ :=
      exists_isSurgeryDiagram_roundCircle 2 LinkPoly.roundCircleOrientation
    refine ⟨M, inferInstance, inferInstance, inferInstance, oM, h, ?_⟩
    rw [← h2]
    exact (isSU2SurgeryFormulaValue_three_of_roundCircle 2 (by norm_num)).2 M oM h
  · obtain ⟨M, _, _, _, oM, h⟩ :=
      exists_isSurgeryDiagram_roundCircle 3 LinkPoly.roundCircleOrientation
    refine ⟨M, inferInstance, inferInstance, inferInstance, oM, h, ?_⟩
    rw [← h3]
    exact (isSU2SurgeryFormulaValue_three_of_roundCircle 3 (by norm_num)).2 M oM h

/-- At the level `r = 4` a manifold obtained by surgery on the unknot with framing `2`, real
projective 3-space, has the value `exp(-3πi/8) + exp(-3πi · 15/8) = 2 cos(3π/8)` of Kirby and
Melvin. -/
theorem isSU2SurgeryFormulaValue_four_framing_two :
    su2SurgeryFormula 4 LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => 2)
        = cexp (-(3 * π * I * 1) / 8) + cexp (-(3 * π * I * 15) / 8) ∧
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M),
        IsSurgeryDiagram LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => 2) M oM →
          IsKnotSurgeryFormulaValue false 4 M oM
            (cexp (-(3 * π * I * 1) / 8) + cexp (-(3 * π * I * 15) / 8)) := by
  have hc := card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl
  have h : su2SurgeryFormula 4 LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => 2)
      = cexp (-(3 * π * I * 1) / 8) + cexp (-(3 * π * I * 15) / 8) := by
    rw [su2SurgeryFormula_eq_diagramValue (by norm_num) _ _ hc (fun _ => by norm_num)]
    exact IsKirbyMelvinValue.diagramValue_four_circle_two _ _ _ rfl rfl fun _ => rfl
  exact ⟨h, fun M _ _ _ oM hD => ⟨by norm_num, _, _, _, ⟨hc, fun _ => by norm_num, hD⟩, h.symm⟩⟩

/-- The `SO(3)` formula on the unknot with framing `p`, as a sum over the odd colours:
`(∑_{n odd} [n]² q^((n²-1)/4))⁻¹ ∑_{n odd} [n]² q^(p(n²-1)/4)`; every manifold obtained by
surgery on the unknot with a framing `p > 0` has this value at the odd levels `r ≥ 3`. -/
theorem isSO3SurgeryFormulaValue_of_roundCircle :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (p : ℤ), 0 < p →
      so3SurgeryFormula r LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => p)
          = (∑ n ∈ (Finset.Ioo 0 r).filter Odd, surgeryQuantumInteger r n ^ 2
              * cexp (π * I / (2 * r)) ^ ((n : ℤ) ^ 2 - 1))⁻¹
            * ∑ n ∈ (Finset.Ioo 0 r).filter Odd, surgeryQuantumInteger r n ^ 2
              * cexp (π * I / (2 * r)) ^ (p * ((n : ℤ) ^ 2 - 1)) ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M),
          IsSurgeryDiagram LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => p) M
              oM →
            IsKnotSurgeryFormulaValue true r M oM
              (so3SurgeryFormula r LinkPoly.roundCircle LinkPoly.roundCircleOrientation
                fun _ => p) := by
  intro r ho hr p hp
  refine ⟨?_, fun M _ _ _ oM h => ⟨ho, hr, _, _, _,
    ⟨card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl, fun _ => hp, h⟩, rfl⟩⟩
  have key : ∀ q : ℤ, ∀ n ∈ (Finset.Ioo 0 r).filter Odd,
      surgeryQuantumInteger r n * knotColoredJonesValue r LinkPoly.roundCircle
          LinkPoly.roundCircleOrientation (fun _ => q) n
        = surgeryQuantumInteger r n ^ 2 * cexp (π * I / (2 * r)) ^ (q * ((n : ℤ) ^ 2 - 1)) := by
    intro q n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
      ⟨n - 1, by have := (Finset.mem_Ioo.1 (Finset.mem_filter.1 hn).1).1; omega⟩
    rw [knotColoredJonesValue_roundCircle r (by omega)]
    ring
  unfold so3SurgeryFormula knotSurgeryFormula
  rw [Finset.sum_congr rfl (key 1), Finset.sum_congr rfl (key p)]
  simp only [one_mul]

/-- At the level `r = 3` the `SO(3)` formula gives `1` on the unknot with every framing `p > 0`,
so the lens spaces `L(p, 1)` have the value `1`. -/
theorem isSO3SurgeryFormulaValue_three_of_roundCircle :
    ∀ p : ℤ, 0 < p →
      so3SurgeryFormula 3 LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => p) = 1 ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
          [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M),
          IsSurgeryDiagram LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => p) M
              oM →
            IsKnotSurgeryFormulaValue true 3 M oM 1 := by
  intro p hp
  have hc := card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl
  have h := so3SurgeryFormula_three LinkPoly.roundCircle LinkPoly.roundCircleOrientation hc
    fun _ => p
  exact ⟨h, fun M _ _ _ oM hD => ⟨by decide, le_rfl, _, _, _, ⟨hc, fun _ => hp, hD⟩, h.symm⟩⟩

/-- Value on a knot with crossings. On the standard diagram of the right-handed trefoil with
the framing `1` the `SO(3)` formula of level `5` gives `1 + q⁻¹ (1 + q⁻¹) (1 - q⁻³)`, where
`q = exp(2πi/5)`; a manifold obtained by surgery on the right-handed trefoil with framing `1`
exists, and every such manifold has this value.  The manifold is the Poincaré homology sphere
with its orientation reversed, and the number is the complex conjugate of
`1 + q (1 + q) (1 - q³)`, the value at `q` of the series
`(1 - q)⁻¹ ∑_k q^k (1 - q^(k+1)) ⋯ (1 - q^(2k+1))` of the Poincaré homology sphere. -/
theorem isSO3SurgeryFormulaValue_five_rightTrefoil :
    ∀ q : ℂ, q = cexp (2 * π * I / 5) →
      so3SurgeryFormula 5 Diagram.Example.trefoilRight Diagram.Example.trefoilRightOrientation
          (fun _ => 1) = 1 + q⁻¹ * (1 + q⁻¹) * (1 - q⁻¹ ^ 3) ∧
      (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M),
        Kirby.IsSurgery ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩ M oM) ∧
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M),
        Kirby.IsSurgery ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩ M oM →
          IsKnotSurgeryFormulaValue true 5 M oM (1 + q⁻¹ * (1 + q⁻¹) * (1 - q⁻¹ ^ 3)) := by
  rintro q rfl
  have hc : Fintype.card Diagram.Example.trefoilRight.Component = 1 :=
    LinkPoly.CableWitness.card_component_values.2.2.2.2
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hc
  obtain ⟨-, hΦ⟩ := exp_pi_div_ten_pow
  obtain ⟨hden, hnum, -⟩ := so3_five_trefoil_arith hΦ
  have h13 : (Finset.Ioo 0 5).filter Odd = {1, 3} := by decide
  have hval : so3SurgeryFormula 5 Diagram.Example.trefoilRight
      Diagram.Example.trefoilRightOrientation (fun _ => 1)
        = 1 + (cexp (2 * π * I / 5))⁻¹ * (1 + (cexp (2 * π * I / 5))⁻¹)
          * (1 - (cexp (2 * π * I / 5))⁻¹ ^ 3) := by
    unfold so3SurgeryFormula knotSurgeryFormula
    rw [h13, Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num),
      knotColoredJonesValue_one, knotColoredJonesValue_one,
      surgeryQuantumInteger_one 5 (by norm_num),
      knotColoredJonesValue_roundCircle 5 (by norm_num) 1 2]
    unfold knotColoredJonesValue surgeryQuantumInteger
    rw [LinkPoly.ColoredJonesSanity.coloredJones_trefoilRight_three,
      eval₂_wittenRoot_five_trefoil.1, Fintype.prod_unique, exp_pi_div_five_quantum_three,
      exp_two_pi_div_five_inv]
    have e1 : (1 : ℤ) * (((2 + 1 : ℕ) : ℤ) ^ 2 - 1) = ((8 : ℕ) : ℤ) := by norm_num
    rw [e1, zpow_natCast, one_mul, inv_mul_eq_iff_eq_mul₀ hden, hnum, mul_comm]
  have hD := Diagram.PD.PresentsSanity.isDiagramOfSphere_rightTrefoil.isFramedDiagramOfSphere_knot 1
  refine ⟨hval, ?_, fun M _ _ _ oM h => ⟨by decide, by norm_num, _, _, _, ⟨hc, fun _ => one_pos,
    1, _, hD, h⟩, hval.symm⟩⟩
  obtain ⟨M, _, _, _, oM, -, h⟩ :=
    Kirby.exists_isSurgery_of_intFramedLink ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩
  exact ⟨M, inferInstance, inferInstance, inferInstance, oM, h⟩

/-- Non-example. On the standard diagram of the left-handed trefoil with the framing `1` the
`SO(3)` formula of level `5` does not give the number `1 + q⁻¹ (1 + q⁻¹) (1 - q⁻³)` that it
gives on the right-handed trefoil: the formula tells a knot from its mirror image. -/
theorem so3SurgeryFormula_five_trefoilLeft_ne :
    so3SurgeryFormula 5 Diagram.Example.trefoilLeft Diagram.Example.trefoilLeftOrientation
        (fun _ => 1)
      ≠ 1 + (cexp (2 * π * I / 5))⁻¹ * (1 + (cexp (2 * π * I / 5))⁻¹)
        * (1 - (cexp (2 * π * I / 5))⁻¹ ^ 3) := by
  have hc : Fintype.card Diagram.Example.trefoilLeft.Component = 1 :=
    LinkPoly.CableWitness.card_component_values.2.2.2.1
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hc
  obtain ⟨-, hΦ⟩ := exp_pi_div_ten_pow
  obtain ⟨hden, -, hne⟩ := so3_five_trefoil_arith hΦ
  have h13 : (Finset.Ioo 0 5).filter Odd = {1, 3} := by decide
  have e1 : (1 : ℤ) * (((2 + 1 : ℕ) : ℤ) ^ 2 - 1) = ((8 : ℕ) : ℤ) := by norm_num
  unfold so3SurgeryFormula knotSurgeryFormula
  rw [h13, Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num),
    knotColoredJonesValue_one, knotColoredJonesValue_one,
    surgeryQuantumInteger_one 5 (by norm_num),
    knotColoredJonesValue_roundCircle 5 (by norm_num) 1 2]
  unfold knotColoredJonesValue surgeryQuantumInteger
  rw [LinkPoly.ColoredJonesSanity.coloredJones_trefoilLeft_three,
    eval₂_wittenRoot_five_trefoil.2, Fintype.prod_unique, exp_pi_div_five_quantum_three,
    exp_two_pi_div_five_inv, e1, zpow_natCast, one_mul]
  intro h
  rw [inv_mul_eq_iff_eq_mul₀ hden] at h
  apply hne
  linear_combination h

/-- The two invariants of the lens spaces `L(p, 1)` at an odd level `r ≥ 3`: on the unknot with
a framing `p > 0` the `SU(2)` formula is `(1 + (-iʳ)ᵖ) / (1 - iʳ)` times the `SO(3)` formula, and
a manifold obtained by surgery on this framed unknot has both values.  The factor is the `SU(2)`
value `(1 + iᵖ) / (1 + i)` of level `3` for `r ≡ 3` modulo `4`, and its conjugate otherwise. -/
theorem isSU2SurgeryFormulaValue_eq_mul_isSO3SurgeryFormulaValue :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (p : ℤ), 0 < p →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M),
        IsSurgeryDiagram LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => p) M oM →
          ∃ t s : ℂ, IsKnotSurgeryFormulaValue false r M oM t ∧ IsKnotSurgeryFormulaValue true r M oM s ∧
            t = (1 + (-I ^ r) ^ p) / (1 + -I ^ r) * s := by
  intro r ho hr p hp M _ _ _ oM h
  have hD : IsPositiveKnotSurgeryDiagram LinkPoly.roundCircle LinkPoly.roundCircleOrientation
      (fun _ => p) M oM :=
    ⟨card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl, fun _ => hp, h⟩
  exact ⟨_, _, ⟨hr, _, _, _, hD, rfl⟩, ⟨ho, hr, _, _, _, hD, rfl⟩,
    su2SurgeryFormula_roundCircle_eq_mul_so3 ho hr _ p⟩

end WRT.KnotSurgeryFormulaSanity
