/-
Tests for `Canon.Published2.Vassiliev.FiniteType`: link invariants of finite type.
-/
import Canon.Published2.Vassiliev.FiniteType
import Canon.Knot.FiniteType.Sanity

namespace Published2.Vassiliev

namespace IsFiniteType.Sanity

open scoped Manifold
open Knot Knot.Link.Sanity Knot.MarkedSingularLink.Sanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {A : Type*} [AddCommGroup A]

/-! ### The union of the groups `V_d` -/

/-- A Vassiliev invariant of order at most `d` is of finite type. -/
theorem of_orderLE {d : ℕ} {v : Link I M n → A} (h : Link.IsVassilievOfOrderLE d v) :
    IsFiniteType v := ⟨d, h⟩

/-- An invariant of finite type takes the same value on isotopic links. -/
theorem eq_of_isotopic {v : Link I M n → A} (h : IsFiniteType v) {L L' : Link I M n}
    (hL : L.IsotopicB L') : v L = v L' := by
  obtain ⟨d, hd⟩ := h
  exact hd.1 L L' hL

/-- Constant functions are of finite type. -/
theorem const (a : A) : IsFiniteType (fun _ : Link I M n => a) :=
  ⟨0, isVassilievOfOrderLE_const 0 a⟩

/-- The sum of two invariants of finite type is of finite type: its order is at most the larger of
the two orders. -/
theorem add {v w : Link I M n → A} (hv : IsFiniteType v) (hw : IsFiniteType w) :
    IsFiniteType fun L => v L + w L := by
  obtain ⟨d, hd⟩ := hv
  obtain ⟨e, he⟩ := hw
  exact ⟨max d e, isVassilievOfOrderLE_add (isVassilievOfOrderLE_mono hd (le_max_left d e))
    (isVassilievOfOrderLE_mono he (le_max_right d e))⟩

/-- The opposite of an invariant of finite type is of finite type. -/
theorem neg {v : Link I M n → A} (hv : IsFiniteType v) : IsFiniteType fun L => -v L := by
  obtain ⟨d, hd⟩ := hv
  exact ⟨d, isVassilievOfOrderLE_neg hd⟩

end General

/-! ### Knots and links in `ℝ³` -/

/-- The union of the modules `V_d` of the source: the knot invariants of finite type with values in
a commutative ring `R` are the elements of the union of the increasing sequence of the modules of
Vassiliev invariants of order at most `d`. -/
theorem iff_mem_iSup {R : Type*} [CommRing R]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R) :
    IsFiniteType v ↔ v ∈ ⨆ d : ℕ, Vassiliev.invariantsOfOrderLE R 1 d := by
  have hmono : Monotone fun d : ℕ => Vassiliev.invariantsOfOrderLE R 1 d :=
    fun d e h _ hv => isVassilievOfOrderLE_mono hv h
  rw [Submodule.mem_iSup_of_directed _ hmono.directed_le]
  rfl

/-- The coefficients of the Conway polynomial are invariants of finite type: there is a function `C`
of knots in `ℝ³` whose value on a knot is the Conway polynomial of its oriented diagrams, and each
coefficient of `C` is of finite type.  The coefficient of `z ^ 2` is `0` on the unknot and `1` on
the left-handed trefoil. -/
theorem exists_conway :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Polynomial ℤ,
      (∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → LinkPoly.conway D o = C K) ∧
      (∀ m : ℕ, IsFiniteType fun K => (C K).coeff m) ∧
      (C unknot).coeff 2 = 0 ∧ (C leftTrefoil).coeff 2 = 1 := by
  obtain ⟨C, h1, h2, h3, h4, -⟩ := exists_isVassilievOfOrderLE_conway
  refine ⟨C, h1, fun m => ⟨m, h2 m⟩, ?_, ?_⟩
  · rw [h3]
    simp [Polynomial.coeff_one]
  · rw [h4]
    simp [Polynomial.coeff_one]

/-- The linking number of two components is an invariant of finite type: so is its multiple by `4π`,
the Gauss linking integral, with values in the real numbers. -/
theorem linkingIntegral :
    IsFiniteType fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
      Knot.linkingIntegral (L 0) (L 1) := by
  have h := isVassilievOfOrderLE_one_gaussIntegral (n := 2) Fin.zero_ne_one
  simp only [gaussIntegral_eq_linkingIntegral] at h
  exact ⟨1, h⟩

/-- There is no common bound for the orders of the invariants of finite type: for each `d` some
polynomial in the linking number of two components is of finite type and not of order at most
`d`. -/
theorem exists_not_orderLE (d : ℕ) :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 → ℝ,
      IsFiniteType v ∧ ¬ Link.IsVassilievOfOrderLE d v := by
  obtain ⟨v, hv, hv'⟩ := exists_isVassilievOfOrderLE_succ_and_not d
  exact ⟨v, ⟨d + 1, hv⟩, hv'⟩

/-- An isotopy invariant of links with two components in `ℝ³` that is not of finite type: the
exponential of the Gauss linking integral of the two components. -/
theorem not_exp_linkingIntegral :
    (∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2, L.IsotopicB L' →
      Real.exp (Knot.linkingIntegral (L 0) (L 1)) =
        Real.exp (Knot.linkingIntegral (L' 0) (L' 1))) ∧
    ¬ IsFiniteType fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
      Real.exp (Knot.linkingIntegral (L 0) (L 1)) := by
  refine ⟨fun L L' h => ?_, fun ⟨d, hd⟩ => ?_⟩
  · have h1 := gaussIntegral_eq_of_isotopic h Fin.zero_ne_one
    simp only [gaussIntegral_eq_linkingIntegral] at h1
    rw [h1]
  · have h1 := not_isVassilievOfOrderLE_exp_gaussIntegral d
    simp only [gaussIntegral_eq_linkingIntegral] at h1
    exact h1 hd

end IsFiniteType.Sanity

end Published2.Vassiliev
