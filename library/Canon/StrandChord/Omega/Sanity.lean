/-
Tests for the chord diagrams `Ω_ij`.
-/
import Canon.StrandChord.Omega
import Canon.StrandChord.KZAssociator
import Canon.ChordDiagram.Horizontal
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.StrandChord.Lines
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.Chords

/-!
# Tests for the chord diagrams `Ω_ij`

* The diagram: on three lines and for `i ≠ j`, the element `Ω_ij` is the class of the diagram
  with exactly one chord, from the line `i` to the line `j`; `Ω_ij = Ω_ji`; it is homogeneous of
  degree one and of no other degree; it is not zero and not a scalar.
* The relations of the source's algebra: `Ω_ij` commutes with `Ω_ik + Ω_jk` (the four-term
  relation) and with `Ω_kl` for a disjoint pair of lines; on three lines `Ω_13` and `Ω_12` do
  not commute, so that they are different elements.
* The operations of the source on lines: removing the third line sends `Ω_12` to the `Ω_12` of
  two lines and `Ω_13` to zero; doubling the first of two lines sends `Ω_12` to
  `Ω_13 + Ω_23`.
* Links: the generators `u_ij` of the algebra of horizontal chord diagrams go to the `Ω_ij`
  under an algebra map, and the Knizhnik–Zamolodchikov associator is the series `φ` evaluated at
  `Ω_12 / (2 π i)` and `Ω_23 / (2 π i)`.
-/

namespace StrandChord

namespace OmegaSanity

open Diagram LinesAlgebra

/-! ### The diagram -/

/-- The source's case: on three lines and for `i ≠ j`, the element `Ω_ij` is the class of a
diagram with exactly one chord, whose end points are the lowest points of the lines `i` and
`j`. -/
theorem omega_eq_of_three :
    ∀ i j : Fin 3, i ≠ j → ∃ D : Diagram (Fin 3),
      D.chords = {s((i, 0), (j, 0))} ∧ omega ℚ i j = ChordAlgebra.of ℚ (Fin 3) D :=
  fun i j h => ⟨chord i j, chords_chord h, rfl⟩

section General

variable (R : Type*) [CommRing R] {p : ℕ}

/-- The same on any number of lines and over any ring, with the number of chords: the diagram
has one chord. -/
theorem omega_eq_of {i j : Fin p} (h : i ≠ j) :
    ∃ D : Diagram (Fin p), D.chords = {s((i, 0), (j, 0))} ∧ D.degree = 1 ∧
      omega R i j = ChordAlgebra.of R (Fin p) D :=
  ⟨chord i j, chords_chord h, degree_chord i j, rfl⟩

/-- `Ω_ij = Ω_ji`: the chord has no direction. -/
theorem omega_comm (i j : Fin p) : omega R i j = omega R j i := by
  by_cases h : i = j
  · rw [h]
  · exact congrArg _ (chord_comm h)

/-- `Ω_ij` is not zero. -/
theorem omega_ne_zero [Nontrivial R] (i j : Fin p) : omega R i j ≠ 0 :=
  ChordAlgebra.of_ne_zero R (Fin p) _

/-- `Ω_ij` is homogeneous of degree one, and of no other degree. -/
theorem omega_mem_degreePart_iff [Nontrivial R] (i j : Fin p) (n : ℕ) :
    omega R i j ∈ ChordAlgebra.degreePart R (Fin p) n ↔ n = 1 := by
  constructor
  · intro h
    exact (ChordAlgebra.degree_eq_of_of_mem R (Fin p) h).symm.trans (degree_chord i j)
  · rintro rfl
    exact ChordAlgebra.of_chord_mem_degreePart R i j

/-- `Ω_ij` is not a scalar; in particular it is not the unit, the empty diagram. -/
theorem omega_ne_algebraMap [Nontrivial R] (i j : Fin p) (r : R) :
    omega R i j ≠ algebraMap R (LinesAlgebra R p) r := by
  intro h
  have h1 := ChordAlgebra.degree_eq_zero_of_of_eq_algebraMap R h
  rw [degree_chord] at h1
  exact one_ne_zero h1

/-! ### The relations -/

/-- The four-term relation: `Ω_ij` commutes with `Ω_ik + Ω_jk`, for three different lines. -/
theorem omega_mul_add_comm {i j k : Fin p} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    omega R i j * (omega R i k + omega R j k) = (omega R i k + omega R j k) * omega R i j :=
  ChordAlgebra.of_chord_mul_add hij hik hjk

/-- On three lines: `[Ω_12, Ω_13 + Ω_23] = 0` and `[Ω_23, Ω_12 + Ω_13] = 0`. -/
theorem omega_mul_add_comm_three :
    omega R (0 : Fin 3) 1 * (omega R 0 2 + omega R 1 2) =
        (omega R 0 2 + omega R 1 2) * omega R (0 : Fin 3) 1 ∧
      omega R (1 : Fin 3) 2 * (omega R 0 1 + omega R 0 2) =
        (omega R 0 1 + omega R 0 2) * omega R (1 : Fin 3) 2 := by
  refine ⟨omega_mul_add_comm R (by decide) (by decide) (by decide), ?_⟩
  have h := omega_mul_add_comm R (i := (1 : Fin 3)) (j := 2) (k := 0) (by decide) (by decide)
    (by decide)
  rwa [omega_comm R 1 0, omega_comm R 2 0] at h

/-- Chords on two disjoint pairs of lines commute. -/
theorem omega_mul_comm {i j k l : Fin p} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    omega R i j * omega R k l = omega R k l * omega R i j :=
  ChordAlgebra.of_chord_mul_comm hij hkl hik hil hjk hjl

end General

/-- On three lines `Ω_13` and `Ω_12` do not commute. -/
theorem omega_mul_omega_ne :
    omega ℚ (0 : Fin 3) 2 * omega ℚ (0 : Fin 3) 1 ≠
      omega ℚ (0 : Fin 3) 1 * omega ℚ (0 : Fin 3) 2 :=
  ChordAlgebra.chord_mul_chord_ne ℚ

/-- So `Ω_12` and `Ω_13` are different elements: the element depends on the pair of lines. -/
theorem omega_ne_omega : omega ℚ (0 : Fin 3) 1 ≠ omega ℚ (0 : Fin 3) 2 := by
  intro h
  apply omega_mul_omega_ne
  rw [h]

/-! ### Removing and doubling lines -/

/-- Removing the third of three lines sends `Ω_12` to the `Ω_12` of two lines and kills
`Ω_13`, which has an end point on the removed line. -/
theorem pull_omega_delete :
    ChordAlgebra.pull ℚ (![some 0, some 1] : Fin 2 → Option (Fin 3)) (omega ℚ (0 : Fin 3) 1) =
        omega ℚ (0 : Fin 2) 1 ∧
      ChordAlgebra.pull ℚ (![some 0, some 1] : Fin 2 → Option (Fin 3)) (omega ℚ (0 : Fin 3) 2) =
        0 := by
  constructor
  · refine (ChordAlgebra.pull_of_chord ℚ _ (by decide)).trans ?_
    rw [show (Finset.univ.filter fun a : Fin 2 =>
        (![some 0, some 1] : Fin 2 → Option (Fin 3)) a = some 0) = {0} by decide,
      show (Finset.univ.filter fun b : Fin 2 =>
        (![some 0, some 1] : Fin 2 → Option (Fin 3)) b = some 1) = {1} by decide,
      Finset.sum_singleton, Finset.sum_singleton]
    rfl
  · refine (ChordAlgebra.pull_of_chord ℚ _ (by decide)).trans ?_
    rw [show (Finset.univ.filter fun b : Fin 2 =>
        (![some 0, some 1] : Fin 2 → Option (Fin 3)) b = some 2) = ∅ by decide]
    simp

/-- Doubling the first of two lines sends `Ω_12` to `Ω_13 + Ω_23`. -/
theorem pull_omega_double (R : Type*) [CommRing R] :
    ChordAlgebra.pull R (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))
        (omega R (0 : Fin 2) 1) =
      omega R (0 : Fin 3) 2 + omega R (1 : Fin 3) 2 := by
  refine (ChordAlgebra.pull_of_chord R _ (by decide)).trans ?_
  rw [show (Finset.univ.filter fun a : Fin 3 =>
      (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) a = some 0) = {0, 1} by decide,
    show (Finset.univ.filter fun b : Fin 3 =>
      (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) b = some 1) = {2} by decide,
    Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton]
  rfl

/-! ### Links -/

/-- Link with the algebra of horizontal chord diagrams: there is an algebra map from it to the
algebra of chord diagrams on `p` lines that sends every generator `u_ij` to `Ω_ij`. -/
theorem exists_algHom_chord (R : Type*) [CommRing R] (p : ℕ) :
    ∃ f : ChordDiagram.HorizontalAlgebra R p →ₐ[R] LinesAlgebra R p,
      ∀ (i j : Fin p) (h : i ≠ j),
        f (ChordDiagram.HorizontalAlgebra.chord R i j h) = omega R i j :=
  ⟨ChordDiagram.HorizontalAlgebra.liftFamily (fun i j => omega R i j) (omega_comm R)
      (fun _ _ _ hij hil hjl => omega_mul_add_comm R hij hil hjl)
      (fun _ _ _ _ hij hlm h1 h2 h3 h4 => omega_mul_comm R hij hlm h1 h2 h3 h4),
    fun i j h => ChordDiagram.HorizontalAlgebra.liftFamily_chord _ _ _ _ i j h⟩

/-- Link with the Knizhnik–Zamolodchikov associator, for which the source introduces these
elements: it is the series `φ(A, B)` at `A = Ω_12 / (2 π i)` and `B = Ω_23 / (2 π i)`. -/
theorem kzAssociator_eq :
    ∃ h, kzAssociator =
      GradedCompletion.map
        (FreeAlgebra.lift ℂ ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • omega ℂ (0 : Fin 3) 1,
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • omega ℂ (1 : Fin 3) 2]) h KZ.phi :=
  ⟨_, rfl⟩

end OmegaSanity

end StrandChord
