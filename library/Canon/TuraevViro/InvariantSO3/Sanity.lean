/-
Tests of the SO(3) Turaev–Viro invariant at an odd level.
-/
import Canon.TuraevViro.InvariantSO3
import Canon.TuraevViro.StateSum.Sanity
import Canon.TuraevViro.FaceWeight.Sanity
import Canon.Lemmas.TuraevViro.Values
import Canon.TuraevViro.Models.BorromeanComplement
import Canon.TuraevViro.Models.FigureEight
import Canon.TuraevViro.Models.HopfLinkComplement
import Canon.TuraevViro.Models.UnknotComplement

/-!
# Tests of the SO(3) Turaev–Viro invariant at an odd level

The agreement of the invariant with the state sum `turaevViroSO3`; the colourings by the even
colours `I'_r = {0, 2, …, r - 3}` over which it sums; the form with quantum `6j`-symbols; that the
side from which a face is read does not matter; its value at the level `3` on every triangulation;
its values on a triangulation of the 3-sphere by two tetrahedra (`1` at the level `3`), on a
partially ideal triangulation of the closed 3-ball, on the ideal triangulation of the complement of
the figure-eight knot by two tetrahedra (`1` at the level `3`; at the level `5`, `124130/66049` at
`A = 2` in the rational numbers and `(5 + √5) / 2` at `A = e^(πi/5)`), on ideal triangulations of
the complement of the unknot (`1` at the levels `3` and `5`) and of the complement of the Hopf
link, a link of two components (`1` at the level `3` and `2` at the level `5`), on an ideal
triangulation of the complement of the Borromean rings (`18 + 6 [2]` at the level `5`), and on a
tetrahedron glued to itself (at the levels `3` and `5`, at a root of unity and at `A = 2` in the
rational numbers); that it is not the invariant over all colours; and the identity
`TV_r = TV_3 · TV'_r` for odd `r`.
-/

namespace TuraevViro.InvariantSO3Sanity

open GluedTetrahedra GluedTetrahedraSanity

variable {K : Type*} [Field K] {M : Type*} [TopologicalSpace M]

/-- The invariant is the state sum `turaevViroSO3` of the triangulation, which the library writes
with the weight `kauffmanLinsWeight` of a colouring. -/
theorem invariantSO3_eq_turaevViroSO3 (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ) :
    T.invariantSO3 r A = T.turaevViroSO3 r A :=
  rfl

/-- The colourings over which the invariant sums are the `SO(3)`-admissible colourings of the
source: for odd `r ≥ 3` a colouring `c` is one of them exactly when every colour `c e` lies in
`I'_r = {0, 2, …, r - 3}`, the even numbers up to `r - 3`, and the colours of the three edges of
every side of every tetrahedron form an admissible triple. -/
theorem mem_filter_even_admissibleColourings_iff (T : GluedTetrahedra M) {r : ℕ} (hr : Odd r)
    (hr3 : 3 ≤ r) (c : T.Edge → ℕ) :
    (c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e)) ↔
      (∀ e, Even (c e) ∧ c e ≤ r - 3) ∧
        ∀ x : T.Tet × Fin 4,
          Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2 := by
  classical
  obtain ⟨k, rfl⟩ := hr
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨⟨hc, hadm⟩, hev⟩
    refine ⟨fun e => ⟨hev e, ?_⟩, hadm⟩
    obtain ⟨m, hm⟩ := hev e
    have := hc e
    omega
  · rintro ⟨hc, hadm⟩
    exact ⟨⟨fun e => by have := (hc e).2; omega, hadm⟩, fun e => (hc e).1⟩

/-- Where the quantum integers `[1], …, [r - 1]` do not vanish, the invariant is also the state
sum with quantum `6j`-symbols: the same power of `η'_r` times the sum over the admissible
colourings with even colours of the products of the weights of the edges, of the face symbols of
the faces and of the `6j`-symbols of the tetrahedra. -/
theorem invariantSO3_eq_sum_weights (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ)
    (hA : ∀ n : ℕ, 0 < n → n < r → QuantumGroup.qInt (A ^ 2) (n : ℤ) ≠ (0 : K)) :
    T.invariantSO3 r A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex *
        ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e),
          (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
            (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t :=
  StateSumSanity.turaevViroSO3_eq_sum_weights T r A hA

/-- The invariant does not depend on the side from which the three edges of a face are read.
For every choice `s` of one of the two sides of each face, the trihedral coefficients of the
colours read on the sides `s f` give the same number. -/
theorem invariantSO3_eq_sum_of_sides (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ)
    (s : T.Face → Bool) :
    T.invariantSO3 r A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex *
        ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e),
          (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
              (∏ t : T.Tet, tet A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
                (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
                (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide))) /
            ∏ f : T.Face, theta A (T.sideColours c (T.side (f, s f))).1
              (T.sideColours c (T.side (f, s f))).2.1 (T.sideColours c (T.side (f, s f))).2.2 := by
  rw [invariantSO3]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  cases s f
  · rfl
  · exact FaceWeightSanity.trihedralFaceWeight_eq_side_true T A c f

/-- At the level `3` the only even colour is `0`, and the invariant of any triangulation is
`η'₃^(2|V|)`, with `η'₃² = (A² - A⁻²)² / (-3)`. -/
theorem invariantSO3_three (T : GluedTetrahedra M) (A : Kˣ) :
    T.invariantSO3 3 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-3)) ^ Nat.card T.Vertex :=
  turaevViroSO3_level_three_eq T A

/-- At the level `3`, at a primitive sixth root of unity, the invariant of any triangulation is
`1`: there `η'₃² = 1`. -/
theorem invariantSO3_level_three [CharZero K] {A : Kˣ} (hA : IsPrimitiveRoot A 6)
    (T : GluedTetrahedra M) : T.invariantSO3 3 A = 1 :=
  StateSumSanity.turaevViroSO3_level_three hA T

/-- Example. The 3-sphere has a triangulation by two tetrahedra glued along their boundaries,
without ideal vertices, whose invariant at the level `3`, at a primitive sixth root of unity, is
`1`. -/
theorem exists_triangulation_sphere_invariantSO3_three [CharZero K] {A : Kˣ}
    (hA : IsPrimitiveRoot A 6) :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      SameGluing (doubled fun _ => False) T ∧ T.invariantSO3 3 A = 1 :=
  StateSumSanity.exists_triangulation_sphere_turaevViroSO3_three hA

/-- Example with boundary. The closed 3-ball has a partially ideal triangulation by two
tetrahedra, with one ideal vertex, whose invariant at the level `3` at `A = 2` in the rational
numbers is `η'₃⁶ = (-75/16)³`: the three vertices that are not ideal are counted, the ideal vertex
is not. -/
theorem exists_triangulation_closedBall_invariantSO3_rat :
    ∃ T : GluedTetrahedra (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      SameGluing (doubled fun a => a = 0) T ∧
        T.invariantSO3 3 (Units.mk0 (2 : ℚ) two_ne_zero) = -421875 / 4096 :=
  StateSumSanity.exists_triangulation_closedBall_turaevViroSO3_rat

/-- Example of the source. On the ideal triangulation of the complement of the figure-eight knot
by two tetrahedra, which has no vertices, the invariant at the level `3` is `1` for every `A`. -/
theorem invariantSO3_figureEight_three (A : Kˣ) : figureEight.invariantSO3 3 A = 1 := by
  have hV : Nat.card figureEight.Vertex = 0 :=
    @Nat.card_of_isEmpty _ isEmpty_vertex_figureEight
  rw [invariantSO3_three, hV, pow_zero]

/-- Example of the source at the level `5 = 2 · 2 + 1`: the complement of a link of one
component.  On the ideal triangulation of the complement of the figure-eight knot by two
tetrahedra the `SO(3)`-admissible colourings of the level `5` are the constant colourings `0` and
`2`, of weights `1` and `([3] · Tet(2, 2, 2; 2, 2, 2) / Θ(2, 2, 2)²)²`: where `[2]`, `[3]` and
`[4]` do not vanish the invariant is `1 + (([5] - 1) / ([2] [4]))²`. -/
theorem invariantSO3_figureEight_five (A : Kˣ) (h2 : QuantumGroup.qInt (A ^ 2) 2 ≠ (0 : K))
    (h3 : QuantumGroup.qInt (A ^ 2) 3 ≠ (0 : K)) (h4 : QuantumGroup.qInt (A ^ 2) 4 ≠ (0 : K)) :
    figureEight.invariantSO3 5 A =
      1 + ((QuantumGroup.qInt (A ^ 2) 5 - 1) /
        (QuantumGroup.qInt (A ^ 2) 2 * QuantumGroup.qInt (A ^ 2) 4)) ^ 2 := by
  have hV : Nat.card figureEight.Vertex = 0 :=
    @Nat.card_of_isEmpty _ isEmpty_vertex_figureEight
  rw [invariantSO3_eq_turaevViroSO3, turaevViroSO3, hV, pow_zero, one_mul,
    FigureEightModel.filter_even_admissibleColourings_figureEight_five,
    FigureEightModel.sum_kauffmanLinsWeight_figureEight_five_eq A h2 h3 h4]

/-- Value. At `A = 2` in the rational numbers, where `[2] = 17/4`, `[4] = 4369/64` and
`[5] = 69905/256`, the invariant of the figure-eight triangulation at the level `5` is
`1 + (16 · 69649 / (17 · 4369))² = 124130/66049`. -/
theorem invariantSO3_figureEight_five_rat :
    figureEight.invariantSO3 5 (Units.mk0 (2 : ℚ) two_ne_zero) = 124130 / 66049 := by
  have hV : Nat.card figureEight.Vertex = 0 :=
    @Nat.card_of_isEmpty _ isEmpty_vertex_figureEight
  rw [invariantSO3_eq_turaevViroSO3, turaevViroSO3, hV, pow_zero, one_mul,
    FigureEightModel.filter_even_admissibleColourings_figureEight_five,
    FigureEightModel.sum_kauffmanLinsWeight_figureEight_five_rat]

/-- Value of the source. At the root of unity `A = e^(πi/5)` of the source for the level `5`,
where `[2] = (√5 - 1) / 2`, `[4] = -1` and `[5] = 0`, the invariant of the complement of the
figure-eight knot is `1 + (2 / (√5 - 1))² = (5 + √5) / 2`.  This is `4 sin² (2π/5)`, the number
`η'₅² (|J₁|² + |J₂|²)` that Theorem 1.1 of the source gives for a knot: here
`η'₅² = 4 sin² (2π/5) / 5`, `J₁ = 1`, and the second coloured Jones polynomial of the figure-eight
knot has the absolute value `2` at `t = e^(4πi/5)`. -/
theorem invariantSO3_figureEight_five_root {A : ℂˣ}
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    figureEight.invariantSO3 5 A = (((5 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  have hV : Nat.card figureEight.Vertex = 0 :=
    @Nat.card_of_isEmpty _ isEmpty_vertex_figureEight
  rw [invariantSO3_eq_turaevViroSO3, turaevViroSO3, hV, pow_zero, one_mul,
    FigureEightModel.filter_even_admissibleColourings_figureEight_five,
    FigureEightModel.sum_kauffmanLinsWeight_figureEight_five_root
      (FigureEightModel.sq_eq_turaevViroRoot_five hA)]

/-- Example of the source: the complement of a link of one component, the unknot.  On its ideal
triangulation `unknotComplement` by two tetrahedra, which has no vertices and two edges, the
invariant is `1` at the level `3` for every `A`, and `1` at the level `5 = 2 · 2 + 1` at a
primitive tenth root of unity: there the `SO(3)`-admissible colourings are `(0, 0)`, `(2, 0)` and
`(2, 2)`, of weights `1`, `-1/[2]²` and `1/[2]²`. -/
theorem invariantSO3_unknotComplement (A : Kˣ) :
    unknotComplement.invariantSO3 3 A = 1 ∧
      (IsPrimitiveRoot A 10 → unknotComplement.invariantSO3 5 A = 1) :=
  ⟨unknotComplement.turaevViroSO3_level_three A, unknotComplement.turaevViroSO3_level_five⟩

/-- Example of the source: the complement of a link of two components, the Hopf link.  On its
ideal triangulation `hopfLinkComplement` by three tetrahedra, which has no vertices and three
edges, the invariant is `1` at the level `3` for every `A`, and `2` at the level `5 = 2 · 2 + 1`
at a primitive tenth root of unity: there the `SO(3)`-admissible colourings are `(0, 0, 0)` and
`(0, 0, 2)`, of weight `1`, and `(2, 0, 2)` and `(2, 2, 2)`, whose weights cancel. -/
theorem invariantSO3_hopfLinkComplement (A : Kˣ) :
    hopfLinkComplement.invariantSO3 3 A = 1 ∧
      (IsPrimitiveRoot A 10 → hopfLinkComplement.invariantSO3 5 A = 2) :=
  ⟨hopfLinkComplement.turaevViroSO3_level_three A, hopfLinkComplement.turaevViroSO3_level_five⟩

/-- Example of the source: the complement of the Borromean rings.  On its ideal triangulation
`borromeanComplement` by eight tetrahedra, two ideal octahedra each cut into four tetrahedra
around an axis, which has no vertices, the invariant at the level `5 = 2 · 2 + 1` at a primitive
tenth root of unity `A` is `18 + 6 [2]`, with `[2] = A² + A⁻²`; at `A = e^(πi/5)`, where
`[2] = (√5 - 1) / 2`, this is `3 (5 + √5)`. -/
theorem invariantSO3_borromeanComplement_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    borromeanComplement.invariantSO3 5 A = 18 + 6 * QuantumGroup.qInt (A ^ 2) 2 :=
  borromeanComplement.turaevViroSO3_level_five hA

/-- Value. On the rotated tetrahedron `rotatedTetrahedron`, one tetrahedron glued to itself by a
rotation, with one vertex and two edges, at `A = 2` in the rational numbers the invariant is
`η'₃² = -75/16` at the level `3` and `-3330765/65792` at the level `5`, where the admissible
colourings with even colours are those with the colours `(0, 0)`, `(2, 0)` and `(2, 2)`. -/
theorem invariantSO3_rotated_rat :
    rotatedTetrahedron.invariantSO3 3 (Units.mk0 (2 : ℚ) two_ne_zero) = -75 / 16 ∧
      rotatedTetrahedron.invariantSO3 5 (Units.mk0 (2 : ℚ) two_ne_zero) = -3330765 / 65792 := by
  refine ⟨?_, rotatedTetrahedron.turaevViroSO3_level_five_rat⟩
  rw [invariantSO3_three, rotatedTetrahedron.card_vertex]
  norm_num [Units.val_zpow_eq_zpow_val]

/-- Value at a root of unity. On the rotated tetrahedron the invariant at the level `5` at a
primitive tenth root of unity `A` is `(2 + A + A⁻¹) / 5`: the three admissible colourings with
even colours have the weights `1`, `1` and `-1`, and `η'₅² = (2 + A + A⁻¹) / 5`. -/
theorem invariantSO3_rotated_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    rotatedTetrahedron.invariantSO3 5 A = (2 + (A : K) + ((A⁻¹ : Kˣ) : K)) / 5 :=
  StateSumSanity.turaevViroSO3_rotated_level_five hA

/-- The invariant is not the invariant over all colours, which also sums over the odd colours and
has `η_r` in place of `η'_r`: on a triangulation of the 3-sphere, at the level `3` and a primitive
sixth root of unity in the complex numbers, the two differ, and on the rotated tetrahedron at the
level `5` and `A = 2` they differ as well. -/
theorem exists_invariantSO3_ne_turaevViro {A : ℂˣ} (hA : IsPrimitiveRoot A 6) :
    (∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      T.invariantSO3 3 A ≠ T.turaevViro 3 A) ∧
      rotatedTetrahedron.invariantSO3 5 (Units.mk0 (2 : ℚ) two_ne_zero) ≠
        rotatedTetrahedron.turaevViro 5 (Units.mk0 (2 : ℚ) two_ne_zero) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨T, -, hT⟩ := StateSumSanity.exists_triangulation_sphere_turaevViro_three hA
    refine ⟨T, ?_⟩
    rw [hT, invariantSO3_level_three hA]
    norm_num
  · rw [invariantSO3_rotated_rat.2, rotatedTetrahedron.turaevViro_level_five_rat]
    norm_num

/-- Property (Theorem 2.9 (1) of the source). For odd `r ≥ 3`, with a primitive `2r`-th root of
unity `A` and a primitive sixth root of unity `B`, the state sum over all colours of level `r` of
any triangulation is the product of its state sum of level `3` at `B` and of its `SO(3)`
invariant of level `r` at `A`. -/
theorem turaevViro_eq_three_mul_invariantSO3 [CharZero K] {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    {A B : Kˣ} (hA : IsPrimitiveRoot A (2 * r)) (hB : IsPrimitiveRoot B 6)
    (T : GluedTetrahedra M) :
    T.turaevViro r A = T.turaevViro 3 B * T.invariantSO3 r A :=
  StateSumSanity.turaevViro_eq_three_mul_turaevViroSO3 hr hr3 hA hB T

end TuraevViro.InvariantSO3Sanity
