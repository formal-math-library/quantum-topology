/-
Tests of the Turaev–Viro invariant at a level.
-/
import Canon.TuraevViro.Invariant
import Canon.TuraevViro.StateSum.Sanity
import Canon.TuraevViro.FaceWeight.Sanity
import Canon.Lemmas.TuraevViro.Values
import Canon.TuraevViro.Models.FigureEight
import Canon.TuraevViro.Models.HopfLinkComplement
import Canon.TuraevViro.Models.UnknotComplement

/-!
# Tests of the Turaev–Viro invariant at a level

The agreement of the invariant with the state sum `turaevViro`; the form with quantum
`6j`-symbols; that the side from which a face is read does not matter; its values at the levels `2` and `3` on every triangulation; its values on a
triangulation of the 3-sphere by two tetrahedra (`1/2` at the level `3`), on a partially ideal
triangulation of the closed 3-ball (`1` at the level `3`), on the ideal triangulation of the
complement of the figure-eight knot by two tetrahedra (`1` at the level `3`; at the level `5`,
`124130/66049` at `A = 2` in the rational numbers and `(5 + √5) / 2` at `A = e^(πi/5)`), on ideal
triangulations of the complement of the unknot (`1` at the levels `3` and `5`) and of the
complement of the Hopf link (`2` at the level `3` and `4` at the level `5`), on two tetrahedra
glued along their boundaries with any ideal vertices and on a tetrahedron glued to itself (at the
levels `3` and `5` at roots of unity, and at `A = 2` in the rational numbers); that it is not the
`SO(3)` invariant; and its factorisation `TV_r = TV_3 · TV'_r` for odd `r`.
-/

namespace TuraevViro.InvariantSanity

open GluedTetrahedra GluedTetrahedraSanity

variable {K : Type*} [Field K] {M : Type*} [TopologicalSpace M]

/-- The invariant is the state sum `turaevViro` of the triangulation, which the library writes
with the weight `kauffmanLinsWeight` of a colouring. -/
theorem invariant_eq_turaevViro (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ) :
    T.invariant r A = T.turaevViro r A :=
  rfl

/-- Where the quantum integers `[1], …, [r - 1]` do not vanish, the invariant is also the state
sum with quantum `6j`-symbols: the same power of `η_r` times the sum over the admissible
colourings of the products of the weights of the edges, of the face symbols of the faces and of
the `6j`-symbols of the tetrahedra. -/
theorem invariant_eq_sum_weights (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ)
    (hA : ∀ n : ℕ, 0 < n → n < r → QuantumGroup.qInt (A ^ 2) (n : ℤ) ≠ (0 : K)) :
    T.invariant r A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * r)) ^ Nat.card T.Vertex *
        ∑ c ∈ T.admissibleColourings r,
          (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
            (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t :=
  StateSumSanity.turaevViro_eq_sum_weights T r A hA

/-- The invariant does not depend on the side from which the three edges of a face are read.
For every choice `s` of one of the two sides of each face, the trihedral coefficients of the
colours read on the sides `s f` give the same number. -/
theorem invariant_eq_sum_of_sides (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ) (s : T.Face → Bool) :
    T.invariant r A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * r)) ^ Nat.card T.Vertex *
        ∑ c ∈ T.admissibleColourings r,
          (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
              (∏ t : T.Tet, tet A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
                (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
                (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide))) /
            ∏ f : T.Face, theta A (T.sideColours c (T.side (f, s f))).1
              (T.sideColours c (T.side (f, s f))).2.1 (T.sideColours c (T.side (f, s f))).2.2 := by
  rw [invariant]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  cases s f
  · rfl
  · exact FaceWeightSanity.trihedralFaceWeight_eq_side_true T A c f

/-- At the level `2` the only colour is `0`, and the invariant of any triangulation is
`η₂^(2|V|)`, with `η₂² = (A² - A⁻²)² / (-4)`. -/
theorem invariant_two (T : GluedTetrahedra M) (A : Kˣ) :
    T.invariant 2 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * 2)) ^ Nat.card T.Vertex :=
  StateSumSanity.turaevViro_two T A

/-- At the level `3`, at a primitive sixth root of unity, every admissible colouring has the
weight `1`: the invariant of any triangulation is the number of its admissible colourings divided
by `2^|V|`. -/
theorem invariant_level_three [CharZero K] {A : Kˣ} (hA : IsPrimitiveRoot A 6)
    (T : GluedTetrahedra M) :
    T.invariant 3 A = (T.admissibleColourings 3).card / 2 ^ Nat.card T.Vertex :=
  StateSumSanity.turaevViro_level_three hA T

/-- Example. The 3-sphere has a triangulation by two tetrahedra glued along their boundaries,
without ideal vertices, whose invariant at the level `3`, at a primitive sixth root of unity, is
`1/2`. -/
theorem exists_triangulation_sphere_invariant_three [CharZero K] {A : Kˣ}
    (hA : IsPrimitiveRoot A 6) :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      SameGluing (doubled fun _ => False) T ∧ T.invariant 3 A = 1 / 2 :=
  StateSumSanity.exists_triangulation_sphere_turaevViro_three hA

/-- Example with boundary. The closed 3-ball has a partially ideal triangulation by two
tetrahedra, with one ideal vertex, whose invariant at the level `3`, at a primitive sixth root of
unity, is `1`: the ideal vertex is not counted in the power of `η₃`. -/
theorem exists_triangulation_closedBall_invariant_three [CharZero K] {A : Kˣ}
    (hA : IsPrimitiveRoot A 6) :
    ∃ T : GluedTetrahedra (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      SameGluing (doubled fun a => a = 0) T ∧ T.invariant 3 A = 1 :=
  StateSumSanity.exists_triangulation_closedBall_turaevViro_three hA

/-- On the ideal triangulation of the complement of the figure-eight knot by two tetrahedra the
only admissible colouring at the level `3` is zero: its two edges carry colours `a` and `b` whose
triples on the faces are `(a, a, b)` and `(b, b, a)`, so that both are even. -/
theorem admissibleColourings_figureEight_three :
    figureEight.admissibleColourings 3 = {fun _ => 0} := by
  classical
  ext c
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hc, hadm⟩
    have e12 : figureEight.edge false (TetEdge.mk' 1 2 (by decide)) =
        figureEight.edge false ⟨{0, 2}, rfl⟩ := (edge_figureEight_eq_iff _ _ _ _).2 (by decide)
    have e13 : figureEight.edge false (TetEdge.mk' 1 3 (by decide)) =
        figureEight.edge false ⟨{0, 1}, rfl⟩ := (edge_figureEight_eq_iff _ _ _ _).2 (by decide)
    have e23 : figureEight.edge false (TetEdge.mk' 2 3 (by decide)) =
        figureEight.edge false ⟨{0, 1}, rfl⟩ := (edge_figureEight_eq_iff _ _ _ _).2 (by decide)
    have e02 : figureEight.edge false (TetEdge.mk' 0 2 (by decide)) =
        figureEight.edge false ⟨{0, 2}, rfl⟩ := (edge_figureEight_eq_iff _ _ _ _).2 (by decide)
    have e03 : figureEight.edge false (TetEdge.mk' 0 3 (by decide)) =
        figureEight.edge false ⟨{0, 2}, rfl⟩ := (edge_figureEight_eq_iff _ _ _ _).2 (by decide)
    have h0 := hadm (false, 0)
    have h1 := hadm (false, 1)
    rw [sideColours_zero] at h0
    rw [sideColours_one] at h1
    simp only [colour_eq, e12, e13, e23, e02, e03] at h0 h1
    have ha := hc (figureEight.edge false ⟨{0, 1}, rfl⟩)
    have hb := hc (figureEight.edge false ⟨{0, 2}, rfl⟩)
    obtain ⟨-, -, -, -, -, -, hev0, -⟩ := h0
    obtain ⟨-, -, -, -, -, -, hev1, -⟩ := h1
    rw [Nat.even_iff] at hev0 hev1
    funext e
    induction e using Quot.ind with
    | _ x =>
      by_cases hm : (x.1, x.2.1) ∈ ({(false, {0, 1}), (false, {1, 3}), (false, {2, 3}),
          (true, {0, 3}), (true, {1, 2}), (true, {2, 3})} : Finset (Bool × Finset (Fin 4)))
      · have hx : figureEight.edge x.1 x.2 = figureEight.edge false ⟨{0, 1}, rfl⟩ :=
          (edge_figureEight_eq_iff _ _ _ _).2 ⟨fun _ => by decide, fun _ => hm⟩
        show c (figureEight.edge x.1 x.2) = 0
        rw [hx]
        omega
      · have hx : figureEight.edge x.1 x.2 = figureEight.edge false ⟨{0, 2}, rfl⟩ :=
          (edge_figureEight_eq_iff _ _ _ _).2 ⟨fun h => absurd h hm, fun h => absurd h (by decide)⟩
        show c (figureEight.edge x.1 x.2) = 0
        rw [hx]
        omega
  · rintro rfl
    exact ⟨fun _ => Nat.zero_lt_two, fun x => by simp [sideColours, colour, Admissible]⟩

/-- Example of the source. On the ideal triangulation of the complement of the figure-eight knot
by two tetrahedra, which has no vertices, the invariant at the level `3` is `1` for every `A`:
only the colouring zero is admissible.  At the roots of unity of the source this is the value
`2^(b₂)` of a manifold with boundary, the second Betti number of a knot complement being zero. -/
theorem invariant_figureEight_three (A : Kˣ) : figureEight.invariant 3 A = 1 := by
  have hV : Nat.card figureEight.Vertex = 0 :=
    @Nat.card_of_isEmpty _ isEmpty_vertex_figureEight
  rw [invariant_eq_turaevViro, turaevViro, admissibleColourings_figureEight_three,
    Finset.sum_singleton, kauffmanLinsWeight_zero, mul_one, hV, pow_zero]

/-- Example of the source at the level `5`. On the ideal triangulation of the complement of the
figure-eight knot by two tetrahedra the admissible colourings of the level `5` are the constant
colourings `0` and `2`, of weights `1` and `([3] · Tet(2, 2, 2; 2, 2, 2) / Θ(2, 2, 2)²)²`: where
`[2]`, `[3]` and `[4]` do not vanish the invariant is `1 + (([5] - 1) / ([2] [4]))²`. -/
theorem invariant_figureEight_five (A : Kˣ) (h2 : QuantumGroup.qInt (A ^ 2) 2 ≠ (0 : K))
    (h3 : QuantumGroup.qInt (A ^ 2) 3 ≠ (0 : K)) (h4 : QuantumGroup.qInt (A ^ 2) 4 ≠ (0 : K)) :
    figureEight.invariant 5 A =
      1 + ((QuantumGroup.qInt (A ^ 2) 5 - 1) /
        (QuantumGroup.qInt (A ^ 2) 2 * QuantumGroup.qInt (A ^ 2) 4)) ^ 2 := by
  have hV : Nat.card figureEight.Vertex = 0 :=
    @Nat.card_of_isEmpty _ isEmpty_vertex_figureEight
  rw [invariant_eq_turaevViro, turaevViro, hV, pow_zero, one_mul,
    FigureEightModel.sum_kauffmanLinsWeight_figureEight_five_eq A h2 h3 h4]

/-- Value. At `A = 2` in the rational numbers, where `[2] = 17/4`, `[4] = 4369/64` and
`[5] = 69905/256`, the invariant of the figure-eight triangulation at the level `5` is
`1 + (16 · 69649 / (17 · 4369))² = 124130/66049`. -/
theorem invariant_figureEight_five_rat :
    figureEight.invariant 5 (Units.mk0 (2 : ℚ) two_ne_zero) = 124130 / 66049 := by
  have hV : Nat.card figureEight.Vertex = 0 :=
    @Nat.card_of_isEmpty _ isEmpty_vertex_figureEight
  rw [invariant_eq_turaevViro, turaevViro, hV, pow_zero, one_mul,
    FigureEightModel.sum_kauffmanLinsWeight_figureEight_five_rat]

/-- Value of the source. At the root of unity `A = e^(πi/5)` of the source for the level `5`,
where `[2] = (√5 - 1) / 2`, `[4] = -1` and `[5] = 0`, the invariant of the complement of the
figure-eight knot is `1 + (2 / (√5 - 1))² = (5 + √5) / 2`.  This is `4 sin² (2π/5)`, the number
`η'₅² (|J₁|² + |J₂|²)` that Theorem 1.1 of the source gives for a knot: here
`η'₅² = 4 sin² (2π/5) / 5`, `J₁ = 1`, and the second coloured Jones polynomial of the figure-eight
knot has the absolute value `2` at `t = e^(4πi/5)`. -/
theorem invariant_figureEight_five_root {A : ℂˣ}
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    figureEight.invariant 5 A = (((5 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  have hV : Nat.card figureEight.Vertex = 0 :=
    @Nat.card_of_isEmpty _ isEmpty_vertex_figureEight
  rw [invariant_eq_turaevViro, turaevViro, hV, pow_zero, one_mul,
    FigureEightModel.sum_kauffmanLinsWeight_figureEight_five_root
      (FigureEightModel.sq_eq_turaevViroRoot_five hA)]

/-- Example of the source: the complement of the unknot, an open solid torus.  On its ideal
triangulation `unknotComplement` by two tetrahedra, which has no vertices and two edges, the
invariant at the level `3` is `1` for every `A`: zero is the only admissible colouring. -/
theorem invariant_unknotComplement_three (A : Kˣ) : unknotComplement.invariant 3 A = 1 :=
  unknotComplement.turaevViro_level_three A

/-- Value of the source on the complement of the unknot at the level `5`: at a primitive tenth
root of unity the invariant is `1`.  The admissible colourings are `(0, 0)`, `(2, 0)` and
`(2, 2)`, of weights `1`, `-1/[2]²` and `1/[2]²`. -/
theorem invariant_unknotComplement_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    unknotComplement.invariant 5 A = 1 :=
  unknotComplement.turaevViro_level_five hA

/-- Example of the source: the complement of the Hopf link, the product of a torus and an open
interval.  On its ideal triangulation `hopfLinkComplement` by three tetrahedra, which has no
vertices and three edges, the invariant at the level `3` is `2` for every `A` with `[2] ≠ 0`: the
admissible colourings are zero and the colouring with the colour `1` on the edge that joins the
two ends, both of weight `1`. -/
theorem invariant_hopfLinkComplement_three (A : Kˣ)
    (h : QuantumGroup.qInt (A ^ 2) 2 ≠ (0 : K)) : hopfLinkComplement.invariant 3 A = 2 :=
  hopfLinkComplement.turaevViro_level_three A h

/-- Value of the source on the complement of the Hopf link at the level `5`: at a primitive tenth
root of unity the invariant is `4`, the number of colours.  Of the eight admissible colourings
four have the weight `1` and the weights of the four others cancel in pairs. -/
theorem invariant_hopfLinkComplement_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    hopfLinkComplement.invariant 5 A = 4 :=
  hopfLinkComplement.turaevViro_level_five hA

/-- Value. On the doubled tetrahedron `doubledTetrahedron I`, two tetrahedra glued along their
boundaries with the vertices `I` ideal, at the level `3` and a primitive sixth root of unity, the
invariant is `8 / 2^|V|`, with `|V|` the number of vertices that are not ideal: there are eight
admissible colourings. -/
theorem invariant_doubled_ideal_level_three [CharZero K] {A : Kˣ} (hA : IsPrimitiveRoot A 6)
    (I : Fin 4 → Prop) :
    (doubledTetrahedron I).invariant 3 A = 8 / 2 ^ Nat.card {a : Fin 4 // ¬ I a} :=
  StateSumSanity.turaevViro_doubled_ideal_level_three hA I

/-- Value. On the doubled tetrahedron with the vertices `I` ideal, at the level `3` and `A = 2`
in the rational numbers, the invariant is `(-75/32)^|V| · 2039/16`: here
`η₃² = (4 - 1/4)² / (-6) = -75/32`, the colouring zero has the weight `1` and the seven other
admissible colourings have the weight `[2]² = (17/4)²`. -/
theorem invariant_doubled_three_rat :
    ∀ I : Fin 4 → Prop, (doubledTetrahedron I).invariant 3 (Units.mk0 (2 : ℚ) two_ne_zero) =
      (-75 / 32) ^ Nat.card {a : Fin 4 // ¬ I a} * (2039 / 16) := by
  intro I
  have h2 : QuantumGroup.qInt (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) 2 = 17 / 4 :=
    FigureEightModel.qInt_rat.1
  rw [invariant_eq_turaevViro,
    doubledTetrahedron.turaevViro_level_three _ (by rw [h2]; norm_num) I, h2]
  norm_num

/-- Value. On the same gluings at the level `2` and `A = 2` in the rational numbers the invariant
is `(-225/64)^|V|`: the only colouring is zero, and `η₂² = (4 - 1/4)² / (-4)`. -/
theorem invariant_doubled_two_rat :
    ∀ I : Fin 4 → Prop, (doubledTetrahedron I).invariant 2 (Units.mk0 (2 : ℚ) two_ne_zero) =
      (-225 / 64) ^ Nat.card {a : Fin 4 // ¬ I a} := by
  intro I
  rw [invariant_eq_turaevViro, turaevViro_level_two,
    Nat.card_congr (doubledTetrahedron.vertexEquiv I)]
  norm_num

/-- Value. On the rotated tetrahedron `rotatedTetrahedron`, one tetrahedron glued to itself by a
rotation, with one vertex and two edges, the invariant at the level `3` is `2 η₃²` for every `A`
with `[2] ≠ 0`: the two admissible colourings have the weight `1`. -/
theorem invariant_rotated_three (A : Kˣ) (h : QuantumGroup.qInt (A ^ 2) 2 ≠ (0 : K)) :
    rotatedTetrahedron.invariant 3 A =
      2 * ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * 3)) :=
  rotatedTetrahedron.turaevViro_level_three A h

/-- Value. On the rotated tetrahedron at `A = 2` in the rational numbers the invariant is
`-75/16` at the level `3` and `-3515805/131584` at the level `5`. -/
theorem invariant_rotated_rat :
    rotatedTetrahedron.invariant 3 (Units.mk0 (2 : ℚ) two_ne_zero) = -75 / 16 ∧
      rotatedTetrahedron.invariant 5 (Units.mk0 (2 : ℚ) two_ne_zero) = -3515805 / 131584 := by
  refine ⟨?_, rotatedTetrahedron.turaevViro_level_five_rat⟩
  have h2 : QuantumGroup.qInt (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) 2 = 17 / 4 :=
    FigureEightModel.qInt_rat.1
  rw [invariant_rotated_three _ (by rw [h2]; norm_num)]
  norm_num

/-- Value at a root of unity. On the tetrahedron glued to itself by a rotation the invariant at
the level `3` at a primitive sixth root of unity is `1`. -/
theorem invariant_rotated_level_three [CharZero K] {A : Kˣ} (hA : IsPrimitiveRoot A 6) :
    rotatedTetrahedron.invariant 3 A = 1 :=
  StateSumSanity.turaevViro_rotated_level_three hA

/-- Value at the level `5`. On the tetrahedron glued to itself by a rotation the invariant at a
primitive tenth root of unity `A` is `(2 + A + A⁻¹) / 5`: the weights of the six admissible
colourings are `1, 1, -1, 1, -1, 1`. -/
theorem invariant_rotated_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    rotatedTetrahedron.invariant 5 A = (2 + (A : K) + ((A⁻¹ : Kˣ) : K)) / 5 :=
  StateSumSanity.turaevViro_rotated_level_five hA

/-- The invariant is not the `SO(3)` invariant, which sums over the even colours only and has
`η'_r` in place of `η_r`: on a triangulation of the 3-sphere, at the level `3` and a primitive
sixth root of unity in the complex numbers, the two differ. -/
theorem exists_invariant_ne_turaevViroSO3 {A : ℂˣ} (hA : IsPrimitiveRoot A 6) :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      T.invariant 3 A ≠ T.turaevViroSO3 3 A := by
  obtain ⟨T, -, hT⟩ := StateSumSanity.exists_triangulation_sphere_turaevViro_three hA
  refine ⟨T, ?_⟩
  rw [invariant_eq_turaevViro, hT, StateSumSanity.turaevViroSO3_level_three hA]
  norm_num

/-- Property. For odd `r ≥ 3`, with a primitive `2r`-th root of unity `A` and a primitive sixth
root of unity `B`, the invariant of level `r` of any triangulation is the product of its
invariant of level `3` at `B` and of its `SO(3)` state sum of level `r` at `A`. -/
theorem invariant_eq_three_mul_turaevViroSO3 [CharZero K] {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    {A B : Kˣ} (hA : IsPrimitiveRoot A (2 * r)) (hB : IsPrimitiveRoot B 6)
    (T : GluedTetrahedra M) :
    T.invariant r A = T.invariant 3 B * T.turaevViroSO3 r A :=
  StateSumSanity.turaevViro_eq_three_mul_turaevViroSO3 hr hr3 hA hB T

end TuraevViro.InvariantSanity
