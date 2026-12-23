/-
Tests for the closed curve along a component of a planar grid diagram.
-/
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Published5.GridComponentCurve
import Canon.Published5.GridComponentCurve

/-!
# Tests for `Published5.GridDiagram.componentCurve`

* Examples: for the grid diagram of grid number two the curve is an unknot, for one of grid number
  five it is a left-handed trefoil, and for one of grid number four the two curves form a Hopf
  link of linking number `-1`, the value forced by the rule that vertical segments are overpasses.
* Values: the curve passes through the centres of the decorated squares in the order `X`, `O`,
  `X`, `O`, …, at equal distances of time; in the picture of the unknot it is at the point
  `(1/2, 1, 1)` after an eighth of the period and at `(1, 1/2, -1)` after three eighths.
* Properties: the curve is smooth, closed with period one and embedded, and curves along different
  components are disjoint; it moves above the plane along the vertical segments, from the `X` to
  the `O`, and below it along the horizontal ones, from the `O` to the `X`; another column of the
  same component only changes the starting point; a link has a grid presentation exactly when it
  is isotopic to the link made of these curves.
* Orientation: exchanging the `X`s and the `O`s of the diagram reverses the curve.
-/

namespace Published5

namespace GridComponentCurveSanity

open GridDiagram

open scoped Manifold ContDiff

variable {n l : ℕ}

/-! ### The curve is a closed embedded curve -/

/-- The curve is closed: it has period one. -/
theorem componentCurve_periodic (G : Grid.Diagram n) (i : Fin n) :
    Function.Periodic (componentCurve G i) 1 := by
  intro t
  rw [componentCurve_eq_gridCurve, componentCurve_eq_gridCurve, mul_add, mul_one]
  exact G.periodic_gridCurve i _

/-- The curve is smooth. -/
theorem contDiff_componentCurve (G : Grid.Diagram n) (i : Fin n) :
    ContDiff ℝ ∞ (componentCurve G i) := by
  rw [funext (componentCurve_eq_gridCurve G i)]
  exact (G.contDiff_gridCurve i).comp (contDiff_const.mul contDiff_id)

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_componentCurve_ne_zero (G : Grid.Diagram n) (i : Fin n) (t : ℝ) :
    deriv (componentCurve G i) t ≠ 0 := by
  rw [funext (componentCurve_eq_gridCurve G i), deriv_comp_mul_left]
  exact smul_ne_zero Real.two_pi_pos.ne' (G.deriv_gridCurve_ne_zero i _)

/-- The curve runs once along its component, and curves along different components are disjoint:
two parameters of such curves have the same image only if they belong to the same curve and differ
by an integer. -/
theorem componentCurve_injective (G : Grid.Diagram n) {start : Fin l → Fin n}
    (hstart : Function.Injective (G.comp ∘ start)) {k k' : Fin l} {t t' : ℝ}
    (h : componentCurve G (start k) t = componentCurve G (start k') t') :
    k = k' ∧ ∃ j : ℤ, t - t' = j := by
  rw [componentCurve_eq_gridCurve, componentCurve_eq_gridCurve] at h
  obtain ⟨hk, j, hj⟩ := (G.gridLink start hstart).injective h
  refine ⟨hk, j, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  linarith

/-! ### Values -/

/-- Value: after `q` columns the curve is at the centre of the square that carries the `X` of the
`q`-th column after `i`, in the plane of the picture. -/
theorem componentCurve_apply_X (G : Grid.Diagram n) (i : Fin n) (q : ℤ) :
    componentCurve G i (q / Function.minimalPeriod G.next i) =
      !₂[(((G.next ^ q) i : ℕ) : ℝ) + 1 / 2, ((G.X ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2, 0] := by
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (Grid.Diagram.minimalPeriod_pos G.next i)).ne'
  have hs : 2 * (Function.minimalPeriod G.next i : ℝ) * (q / Function.minimalPeriod G.next i) =
      ((2 * q : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [componentCurve_of_even G i q (by rw [hs, Int.floor_intCast]), hs, mul_comm Real.pi,
    Real.sin_int_mul_pi]
  push_cast
  rw [sub_self, Real.smoothTransition.zero, AffineMap.lineMap_apply_zero]

/-- Value: half a step later the curve is at the centre of the square that carries the `O` of the
same column. -/
theorem componentCurve_apply_O (G : Grid.Diagram n) (i : Fin n) (q : ℤ) :
    componentCurve G i ((2 * q + 1) / (2 * Function.minimalPeriod G.next i)) =
      !₂[(((G.next ^ q) i : ℕ) : ℝ) + 1 / 2, ((G.O ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2, 0] := by
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (Grid.Diagram.minimalPeriod_pos G.next i)).ne'
  have hs : 2 * (Function.minimalPeriod G.next i : ℝ) *
      ((2 * q + 1) / (2 * Function.minimalPeriod G.next i)) = ((2 * q + 1 : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [componentCurve_of_odd G i q (by rw [hs, Int.floor_intCast]), hs, mul_comm Real.pi,
    Real.sin_int_mul_pi]
  push_cast
  rw [add_sub_cancel_left, sub_self, Real.smoothTransition.zero, AffineMap.lineMap_apply_zero]

/-- Value: in the picture of the unknot of grid number two, with its `O`s on the diagonal, the
curve is above the middle of the first vertical segment after an eighth of the period and below
the middle of the first horizontal segment after three eighths. -/
theorem componentCurve_unknot :
    componentCurve (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2) 0 (1 / 8) = !₂[1 / 2, 1, 1] ∧
      componentCurve (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2) 0 (3 / 8) =
        !₂[1, 1 / 2, -1] := by
  set G : Grid.Diagram 2 := ⟨1, Equiv.swap 0 1, by decide⟩ with hG
  have hp : Function.minimalPeriod G.next 0 = 2 := Grid.Diagram.unknotTwo_minimalPeriod 0
  have hX : ((G.X 0 : ℕ) : ℝ) = 1 := by
    rw [hG]
    norm_num
  have hO : ((G.O 0 : ℕ) : ℝ) = 0 := by
    rw [hG]
    norm_num
  have hN : ((G.next 0 : ℕ) : ℝ) = 1 := by
    rw [show G.next 0 = 1 from Grid.Diagram.unknotTwo_next_zero]
    norm_num
  have h0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  constructor
  · have hs : 2 * (Function.minimalPeriod G.next 0 : ℝ) * (1 / 8) = 1 / 2 := by
      rw [hp]
      norm_num
    rw [componentCurve_of_even G 0 0 (by rw [hs]; norm_num), hs]
    simp only [zpow_zero, Equiv.Perm.one_apply, hX, hO, h0, Int.cast_zero, mul_zero, sub_zero,
      Real.smoothTransition_half, AffineMap.lineMap_apply_ring', Nat.cast_zero]
    rw [mul_one_div, Real.sin_pi_div_two]
    norm_num
  · have hs : 2 * (Function.minimalPeriod G.next 0 : ℝ) * (3 / 8) = 3 / 2 := by
      rw [hp]
      norm_num
    have hf : ⌊(3 / 2 : ℝ)⌋ = 2 * 0 + 1 := by norm_num
    have hsin : Real.sin (Real.pi * (3 / 2)) = -1 := by
      rw [show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [componentCurve_of_odd G 0 0 (by rw [hs, hf]), hs, hsin]
    simp only [zpow_zero, zero_add, zpow_one, Equiv.Perm.one_apply, hN, hO, h0, Int.cast_zero,
      mul_zero, sub_zero, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, Real.smoothTransition_half,
      AffineMap.lineMap_apply_ring', Nat.cast_zero]
    norm_num

/-! ### Directions, overpasses and underpasses -/

/-- Along the vertical segments the curve stays over the line through the `X` and the `O` of the
column, runs in the direction from the `X` to the `O` and is above the plane of the picture. -/
theorem componentCurve_vertical (G : Grid.Diagram n) (i : Fin n) (q : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo (q / (Function.minimalPeriod G.next i : ℝ))
      ((2 * q + 1) / (2 * Function.minimalPeriod G.next i))) :
    componentCurve G i t 0 = ((G.next ^ q) i : ℕ) + 1 / 2 ∧
      0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
        deriv (fun t => componentCurve G i t 1) t ∧
      0 < componentCurve G i t 2 := by
  have hp : 0 < (Function.minimalPeriod G.next i : ℝ) :=
    Nat.cast_pos.2 (Grid.Diagram.minimalPeriod_pos G.next i)
  have hπ := Real.two_pi_pos
  have hs : 2 * Real.pi * t ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) := by
    have h1 := mul_lt_mul_of_pos_left ht.1 hπ
    have h2 := mul_lt_mul_of_pos_left ht.2 hπ
    constructor
    · convert h1 using 1
      ring
    · convert h2 using 1
      field_simp
  simp only [componentCurve_eq_gridCurve]
  refine ⟨G.gridCurve_apply_zero i q (Set.Ioo_subset_Icc_self hs), ?_,
    G.gridCurve_apply_two_pos i q hs⟩
  rw [deriv_comp_mul_left (2 * Real.pi) (fun s => G.gridCurve i s 1), smul_eq_mul, mul_left_comm]
  exact mul_pos hπ (G.gridCurve_deriv_one_pos i q hs)

/-- Along the horizontal segments the curve stays over the line through the `O` and the `X` of
the row, runs in the direction from the `O` to the `X` and is below the plane of the picture. -/
theorem componentCurve_horizontal (G : Grid.Diagram n) (i : Fin n) (q : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo ((2 * q + 1) / (2 * (Function.minimalPeriod G.next i : ℝ)))
      ((q + 1) / Function.minimalPeriod G.next i)) :
    componentCurve G i t 1 = (G.O ((G.next ^ q) i) : ℕ) + 1 / 2 ∧
      0 < ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
        deriv (fun t => componentCurve G i t 0) t ∧
      componentCurve G i t 2 < 0 := by
  have hp : 0 < (Function.minimalPeriod G.next i : ℝ) :=
    Nat.cast_pos.2 (Grid.Diagram.minimalPeriod_pos G.next i)
  have hπ := Real.two_pi_pos
  have hs : 2 * Real.pi * t ∈ Set.Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i)) := by
    have h1 := mul_lt_mul_of_pos_left ht.1 hπ
    have h2 := mul_lt_mul_of_pos_left ht.2 hπ
    constructor
    · convert h1 using 1
      field_simp
    · convert h2 using 1
      ring
  simp only [componentCurve_eq_gridCurve]
  refine ⟨G.gridCurve_apply_one i q (Set.Ioo_subset_Icc_self hs), ?_,
    G.gridCurve_apply_two_neg i q hs⟩
  rw [deriv_comp_mul_left (2 * Real.pi) (fun s => G.gridCurve i s 0), smul_eq_mul, mul_left_comm]
  exact mul_pos hπ (G.gridCurve_deriv_zero_pos i q hs)

/-- The curve through another column of the same component is the same closed curve, with another
starting point. -/
theorem componentCurve_zpow (G : Grid.Diagram n) (m : ℤ) (i : Fin n) (t : ℝ) :
    componentCurve G ((G.next ^ m) i) t =
      componentCurve G i (t + m / Function.minimalPeriod G.next i) := by
  rw [componentCurve_eq_gridCurve, componentCurve_eq_gridCurve, Grid.Diagram.gridCurve_zpow]
  congr 1
  ring

/-! ### The link made of the curves -/

/-- A link has a grid presentation if and only if it is isotopic to a link of `ℝ³` made of the
curves along the components of the diagram, their period stretched to `2π`. -/
theorem presentsAt_iff_componentCurve (G : Grid.Diagram n) {start : Fin l → Fin n}
    (hstart : Function.Bijective (G.comp ∘ start))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    G.PresentsAt start K ↔ ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      (∀ k t, L k (2 * Real.pi * t) = componentCurve G (start k) t) ∧
        L.toSphere.IsotopicB K := by
  rw [G.presentsAt_iff_isotopic_gridLink hstart]
  constructor
  · exact fun h => ⟨G.gridLink start hstart.1,
      fun k t => (componentCurve_eq_gridCurve G (start k) t).symm, h⟩
  · rintro ⟨L, hL, hK⟩
    have h : L = G.gridLink start hstart.1 := by
      ext1 k s
      have h1 := hL k (s / (2 * Real.pi))
      rwa [componentCurve_eq_gridCurve, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
    rwa [h] at hK

/-- Example: the curve of the grid diagram of grid number two is an unknot. -/
theorem exists_isotopic_unknot :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, L 0 (2 * Real.pi * t) =
        componentCurve (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2) 0 t) ∧
        L.IsotopicB Knot.unknot :=
  ⟨_, fun t => (componentCurve_eq_gridCurve _ 0 t).symm,
    Grid.Diagram.isotopic_gridLink_unknotTwo⟩

/-- Example: the curve of the grid diagram of grid number five with the `O` of column `i` in row
`i` and its `X` in row `i + 2` modulo `5` is a left-handed trefoil. -/
theorem exists_isotopic_leftTrefoil :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, L 0 (2 * Real.pi * t) = componentCurve
        (⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩ :
          Grid.Diagram 5) 0 t) ∧
        L.IsotopicB Knot.leftTrefoil :=
  ⟨_, fun t => (componentCurve_eq_gridCurve _ 0 t).symm,
    Grid.Diagram.isotopic_gridLink_trefoilFive⟩

/-- Value: the two curves of the grid diagram of grid number four with the `O` of column `i` in
row `i` and its `X` in row `i + 2` modulo `4` have linking number `-1`; with the vertical segments
as underpasses it would be `1`. -/
theorem linkingNumber_componentCurve_hopf (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (h : ∀ k t, L k (2 * Real.pi * t) = componentCurve
      (⟨1, finRotate 4 ^ 2, by decide⟩ : Grid.Diagram 4) ((![0, 1] : Fin 2 → Fin 4) k) t) :
    L.linkingNumber 0 1 = -1 := by
  have hL : L = Grid.Diagram.gridLink _ _ Grid.Diagram.hopfFour_injective := by
    ext1 k s
    have h1 := h k (s / (2 * Real.pi))
    rwa [componentCurve_eq_gridCurve, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
  rw [hL, Grid.Diagram.isotopic_gridLink_hopfFour.linkingNumber_eq,
    Knot.Link.linkingNumber_hopfLink (by decide)]

/-- Exchanging the two kinds of decorations reverses the orientation: the curve of the new diagram
starts at the old `O` of column `i` and is the old curve run backwards. -/
theorem componentCurve_exchange {G G' : Grid.Diagram n} (hO : G'.O = G.X) (hX : G'.X = G.O)
    (i : Fin n) (t : ℝ) :
    componentCurve G' i t =
      componentCurve G i (1 / (2 * Function.minimalPeriod G.next i) - t) :=
  GridDiagram.componentCurve_exchange hO hX i t

end GridComponentCurveSanity

end Published5
