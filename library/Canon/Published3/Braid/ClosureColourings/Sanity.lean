import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.QuandleStateSumCount
import Canon.Lemmas.Links3.Braid.QuandleClosure
import Canon.Published3.Braid.AlexanderQuandle
import Canon.Published3.Braid.ClosureColourings
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Tests for the number of colourings of a closed braid

* It is the number of colourings, in the sense of diagrams, of the closure diagram of a word for the
  braid, and of every other diagram of the closed braid; so braids with one closure have the same
  number.
* The trivial braid has one colouring for each tuple of colours, and the unknot, as the closure of
  `σ₀`, only the constant colourings.
* The closures of `σ₀³` and of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, the trefoil and the figure eight knot, have
  sixteen colourings by the Alexander quandle of the field with four elements.
-/

namespace Published3.ClosureColouringsTest

open Braid Diagram Quandles
open scoped Manifold

variable {n : ℕ} {X : Type*} [Quandle X]

/-- The number of colourings of the closure diagram of a word, with the strands directed from the
last letter to the first. -/
theorem eq_natCard_closureDiagram (w : List (Fin (n - 1) × Bool)) :
    numClosureColourings X (BraidGroup.mk n (FreeGroup.mk w)) =
      Nat.card ((closureDiagram w).QuandleColouring (upwardOrientation w) X) := by
  rw [Nat.card_congr (quandleColouringEquiv X w)]
  rfl

/-- Two diagrams of one oriented link have the same number of colourings. -/
theorem natCard_quandleColouring_eq [Finite X] {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} (h : P.IsDiagramOf o L) (h' : P'.IsDiagramOf o' L) :
    Nat.card (P.QuandleColouring o X) = Nat.card (P'.QuandleColouring o' X) := by
  have key (P : PD) (o : P.Orientation) :
      P.quandleStateSum (fun _ _ : X => (1 : Multiplicative ℤ)) o =
        MonoidAlgebra.single 1 (Nat.card (P.QuandleColouring o X) : ℤ) := by
    have := Fintype.ofFinite (P.QuandleColouring o X)
    simp [PD.quandleStateSum, PD.QuandleColouring.weight, MonoidAlgebra.smul_single,
      Nat.card_eq_fintype_card]
    exact @Fintype.card_congr _ _ (Fintype.ofFinite _) this (Equiv.refl _)
  have h1 := PD.quandleStateSum_eq_of_cocycleCount_eq (X := X) (PD.cocycleCount_eq_of_isDiagramOf
    (φ := fun _ _ : X => (1 : Multiplicative ℤ)) (fun _ => rfl) (fun _ _ _ => rfl) h h')
  rw [key, key] at h1
  have h2 := congrArg (fun f => f.coeff 1) h1
  simpa using h2

/-- **The number of colourings of the closed braid.**  For a link `L` that is a closure of `β` it is
the number of colourings of every diagram of `L`, directed against the braid. -/
theorem eq_natCard_quandleColouring [Finite X] {β : BraidGroup n} {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L.reverse) :
    numClosureColourings X β = Nat.card (P.QuandleColouring o X) := by
  obtain ⟨w, rfl, hw⟩ := h.exists_isDiagramOf
  rw [eq_natCard_closureDiagram]
  exact natCard_quandleColouring_eq (hw.reverse fun _ => rfl) hP

/-- Braids with one closure have the same number of colourings. -/
theorem eq_of_isClosure [Finite X] {m n' : ℕ} {β : BraidGroup n} {β' : BraidGroup n'}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) (h' : IsClosure β' L) :
    numClosureColourings X β = numClosureColourings X β' := by
  obtain ⟨w, rfl, hw⟩ := h'.exists_isDiagramOf
  rw [eq_natCard_closureDiagram,
    eq_natCard_quandleColouring h (o := upwardOrientation w) (hw.reverse fun _ => rfl)]

/-- The trivial braid. -/
theorem numClosureColourings_one (n : ℕ) :
    numClosureColourings X (1 : BraidGroup n) = Nat.card X ^ n := by
  rw [numClosureColourings, map_one, Equiv.Perm.coe_one, Function.fixedPoints_id, Set.ncard_univ,
    Nat.card_fun, Nat.card_fin]

/-- The closure of `σ₀` in the braid group on two strands is the unknot, which has only the constant
colourings. -/
theorem numClosureColourings_σ :
    numClosureColourings X (BraidGroup.σ 0 : BraidGroup 2) = Nat.card X := by
  have h : Function.fixedPoints (hurwitzAction 2 X (BraidGroup.σ 0)) =
      Set.range fun a (_ : Fin 2) => a := by
    ext x
    rw [Function.mem_fixedPoints, Function.IsFixedPt, hurwitzAction, BraidGroup.lift_σ]
    constructor
    · intro h
      have h1 : x 0 = x 1 := congrFun h 1
      refine ⟨x 0, funext fun i => ?_⟩
      fin_cases i
      exacts [rfl, h1]
    · rintro ⟨a, rfl⟩
      funext i
      fin_cases i
      exacts [Quandle.fix, rfl]
  rw [numClosureColourings, h, Set.ncard_range_of_injective fun a b hab => congrFun hab 0]

/-- Multiplication by an element `ω` with `ω² + ω + 1 = 0` on the field with four elements, whose
elements are written in the basis `1`, `ω`. -/
def omega : (Module.End (ZMod 2) (ZMod 2 × ZMod 2))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    { toFun := fun v => (v.2, v.1 + v.2)
      map_add' := by decide
      map_smul' := by decide
      invFun := fun v => (v.1 + v.2, v.1)
      left_inv := by decide
      right_inv := by decide }

theorem omega_sq : omega.val ^ 2 + omega.val + 1 = 0 := by
  refine LinearMap.ext fun v => ?_
  revert v
  decide

/-- The Alexander quandle of the field with four elements for `ω`. -/
@[implicit_reducible]
def fieldQuandle : Quandle (ZMod 2 × ZMod 2) := alexanderQuandle _ omega

theorem numClosureColourings_eq_card [Fintype X] [DecidableEq X] (w : List (Fin (n - 1) × Bool)) :
    numClosureColourings X (BraidGroup.mk n (FreeGroup.mk w)) =
      (Finset.univ.filter fun x : Fin n → X => levelTuple w x 0 = x).card := by
  rw [numClosureColourings, ← Set.ncard_coe_finset]
  congr 1
  ext x
  rw [Finset.coe_filter]
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, ← levelTuple_zero, Finset.mem_univ,
    true_and, Set.mem_ofPred_eq]

attribute [local instance] fieldQuandle in
/-- The trefoil and the figure eight knot, as closures of `σ₀³` and `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`. -/
theorem numClosureColourings_field :
    numClosureColourings (ZMod 2 × ZMod 2)
        (BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true), (0, true)])) = 16 ∧
      numClosureColourings (ZMod 2 × ZMod 2) (BraidGroup.mk 3
        (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)])) = 16 := by
  rw [numClosureColourings_eq_card, numClosureColourings_eq_card]
  decide +kernel

end Published3.ClosureColouringsTest
