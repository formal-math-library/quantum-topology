import Canon.Jacobi.Wheeling
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Published2.WheelsLogarithm
import Canon.Published3.JacobiDiagram.WheelsSeries

/-!
# Tests of the wheels element with one of several colours

The series of wheels begins with `1 / 48` times the wheel with two spokes and has no terms of odd
degree. For one colour it is the logarithm of the wheels element of the library, and the wheels
element is that of the library.
-/

noncomputable section

namespace Published3

namespace WheelsSeriesSanity

open _root_.Jacobi TangleSpace TangleDiagram JacobiDiagram GradedCompletion

variable (k : Type*) [Field k] [CharZero k] {p : ℕ} (x : Colour p)

/-- The term of degree `m` is a multiple of the wheel with `m` spokes. -/
theorem component_wheelsSeries (m : ℕ) :
    component _ m (wheelsSeries k x) =
      algebraMap ℚ k (modifiedBernoulli m) • atChord k x (wheel k m) := by
  refine (PowerSeries.coeff_mk m fun m => algebraMap ℚ k (modifiedBernoulli m) •
    of k (colourKinds p) ((wheelDiagram m).colourLegs x)).trans ?_
  have h : atChord k x (wheel k m) = of k (colourKinds p) ((wheelDiagram m).colourLegs x) :=
    lift_of _ _ _ _ _ _ (wheelDiagram m)
  rw [h]

/-- There is no constant term. -/
theorem component_zero_wheelsSeries : component _ 0 (wheelsSeries k x) = 0 := by
  rw [component_wheelsSeries, modifiedBernoulli_zero, map_zero, zero_smul]

/-- There are no terms of odd degree. -/
theorem component_wheelsSeries_of_odd {m : ℕ} (hm : Odd m) :
    component _ m (wheelsSeries k x) = 0 := by
  rw [component_wheelsSeries, modifiedBernoulli_of_odd hm, map_zero, zero_smul]

/-- The first term is `ω₂ / 48`. -/
theorem component_two_wheelsSeries :
    component _ 2 (wheelsSeries k x) = (1 / 48 : k) • atChord k x (wheel k 2) := by
  rw [component_wheelsSeries, modifiedBernoulli_two]
  simp

/-- The wheels element begins with the empty diagram. -/
theorem component_zero_wheelsElement :
    component _ 0 (JacobiDiagram.wheelsElement k x) = 1 :=
  component_zero_exp _

/-- Its next term is `ω₂ / 48`. -/
theorem component_two_wheelsElement :
    component _ 2 (JacobiDiagram.wheelsElement k x) = (1 / 48 : k) • atChord k x (wheel k 2) := by
  rw [JacobiDiagram.wheelsElement, component_two_exp (component_zero_wheelsSeries k x),
    component_two_wheelsSeries, component_wheelsSeries_of_odd k x odd_one]
  simp

/-- The wheels element is invertible, and its inverse belongs to the opposite series. -/
theorem wheelsElement_mul_exp_neg :
    JacobiDiagram.wheelsElement k x * exp (-wheelsSeries k x) = 1 :=
  exp_mul_exp_neg (component_zero_wheelsSeries k x)

/-- Reading a one-coloured diagram as an open diagram keeps the degree. -/
theorem toOpen_mem_degreePart (d : ℕ) (y : colouredOpenAlgebra k 1)
    (hy : y ∈ degreePart k (colourKinds 1) d) :
    (colouredOpenAlgebra.toOpen k : colouredOpenAlgebra k 1 →ₐ[k] OpenSpace k) y ∈
      degreePart k (fun _ : Unit => SiteKind.asterisk) d := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨D, hD, rfl⟩
    refine Submodule.subset_span ⟨D.embedSites colouredOpenAlgebra.isPartialInv_unit, hD, ?_⟩
    exact colouredOpenAlgebra.toOpen_of k D
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- For one colour the series is the series of wheels of `Published2.WheelsLogarithm`. -/
theorem map_wheelsSeries :
    map (colouredOpenAlgebra.toOpen k : colouredOpenAlgebra k 1 →ₐ[k] OpenSpace k)
      (toOpen_mem_degreePart k) (wheelsSeries k (0 : Colour 1)) =
        Published2.WheelsLogarithm.series k := by
  refine GradedCompletion.ext fun m => ?_
  have h : colouredOpenAlgebra.toOpen k (atChord k (0 : Colour 1) (wheel k m)) = wheel k m := by
    have h1 : atChord k (0 : Colour 1) (wheel k m) =
        of k (colourKinds 1) ((wheelDiagram m).colourLegs 0) := lift_of _ _ _ _ _ _ (wheelDiagram m)
    rw [h1, colouredOpenAlgebra.toOpen_of]
    exact of_iso (Iso.of_same rfl (fun _ => rfl) ..)
  rw [component_map, component_wheelsSeries, map_smul, Published2.WheelsLogarithm.series,
    component_mk]
  exact congrArg _ h

/-- **For one colour** the wheels element is the wheels element `Ω` of the library. -/
theorem map_wheelsElement :
    map (colouredOpenAlgebra.toOpen k : colouredOpenAlgebra k 1 →ₐ[k] OpenSpace k)
      (toOpen_mem_degreePart k) (JacobiDiagram.wheelsElement k (0 : Colour 1)) =
        Jacobi.wheelsElement k := by
  rw [JacobiDiagram.wheelsElement, map_exp, map_wheelsSeries]
  refine congrArg exp (GradedCompletion.ext fun m => (component_mk ..).trans ?_)
  exact (PowerSeries.coeff_mk m fun m =>
    algebraMap ℚ k (modifiedBernoulli m) • wheel k m).symm

end WheelsSeriesSanity

end Published3

end
