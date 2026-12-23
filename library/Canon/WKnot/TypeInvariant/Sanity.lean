import Canon.WKnot.TypeInvariant
import Canon.Lemmas.WKnot.TypeInvariant

/-!
# Tests for invariants of type `m` of long w-knots

Values of the extension of a map to singular diagrams: no semi-virtual crossing, one
semi-virtual crossing of either sign, a real crossing beside a semi-virtual one, and two
semi-virtual crossings of opposite signs. The extension is the value of the linear extension
of the map on the resolution `WKnot.SingularDiagram.resolution`, and the invariants of type
`m` are the maps whose linear extension kills the step `m + 1` of the Vassiliev filtration.
Invariants of type `0` are the constants; the types increase with `m`; sums, opposites and
composites with homomorphisms keep the type. The sum of the signs of the crossings is of type
`1` and not of type `0`, and its square is not of type `1`. The coefficients of an expansion
in degree `d` are of type `d`, and every weight system of degree `m` integrates to an
invariant of type `m`.
-/

namespace WKnot.TypeInvariant.Sanity

open Finset

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-! ### Values of the extension -/

/-- Without semi-virtual crossings the extension is the map itself. -/
theorem extension_of_no_semivirtual (V : LongWKnot → A) (G : LongGaussDiagram) :
    IsOfType.extension V ⟨G, ∅, empty_subset _⟩ = V (LongWKnot.mk G) :=
  SingularDiagram.extension_of_semivirtual_eq_empty V rfl

/-- One semi-virtual crossing `i`: the value on the diagram minus the value on the diagram in
which that crossing is virtual, times the sign of the crossing. -/
theorem extension_singleton (V : LongWKnot → A) (G : LongGaussDiagram) (i : ℕ)
    (h : {i} ⊆ range G.crossings) :
    IsOfType.extension V (⟨G, {i}, h⟩ : SingularDiagram) =
      G.sign i • (V (LongWKnot.mk G) - V (LongWKnot.mk (G.erase {i}))) :=
  SingularDiagram.extension_of_semivirtual_eq_singleton V rfl

/-- A positive semi-virtual kink: the positive kink minus the diagram without crossings. -/
theorem extension_posSemiKink (V : LongWKnot → A) :
    IsOfType.extension V ⟨⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩, {0}, by decide⟩ =
      V (LongWKnot.mk ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩) -
        V (LongWKnot.mk ⟨[], by decide⟩) := by
  have h1 : (⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩ : LongGaussDiagram).sign 0 = 1 := by
    decide
  have h2 : (⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩ : LongGaussDiagram).erase {0} =
      ⟨[], by decide⟩ := by decide
  rw [SingularDiagram.extension_of_semivirtual_eq_singleton V rfl, h1, h2, one_smul]

/-- A negative semi-virtual kink: the diagram without crossings minus the negative kink. -/
theorem extension_negSemiKink (V : LongWKnot → A) :
    IsOfType.extension V ⟨⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩, {0}, by decide⟩ =
      V (LongWKnot.mk ⟨[], by decide⟩) -
        V (LongWKnot.mk ⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩) := by
  have h1 : (⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩ : LongGaussDiagram).sign 0 = -1 := by
    decide
  have h2 : (⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩ : LongGaussDiagram).erase {0} =
      ⟨[], by decide⟩ := by decide
  rw [SingularDiagram.extension_of_semivirtual_eq_singleton V rfl, h1, h2, neg_smul, one_smul,
    neg_sub]

/-- A real crossing beside a semi-virtual one stays in both terms: the long trefoil with its
middle crossing semi-virtual is the trefoil minus the diagram of its two other crossings. -/
theorem extension_trefoil_middle (V : LongWKnot → A) :
    IsOfType.extension V ⟨⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1),
        Sum.inl (2, 1), Sum.inr (1, 1)], by decide⟩, {1}, by decide⟩ =
      V (LongWKnot.mk ⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1),
          Sum.inl (2, 1), Sum.inr (1, 1)], by decide⟩) -
        V (LongWKnot.mk ⟨[Sum.inl (0, 1), Sum.inr (1, 1), Sum.inr (0, 1), Sum.inl (1, 1)],
          by decide⟩) := by
  have h1 : (⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1),
      Sum.inr (1, 1)], by decide⟩ : LongGaussDiagram).sign 1 = 1 := by decide
  have h2 : (⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1),
      Sum.inr (1, 1)], by decide⟩ : LongGaussDiagram).erase {1} =
      ⟨[Sum.inl (0, 1), Sum.inr (1, 1), Sum.inr (0, 1), Sum.inl (1, 1)], by decide⟩ := by decide
  rw [SingularDiagram.extension_of_semivirtual_eq_singleton V rfl, h1, h2, one_smul]

/-- Two semi-virtual kinks, the first positive and the second negative: the product of
(positive kink minus nothing) and (nothing minus negative kink), four terms. -/
theorem extension_posNegSemiKinks (V : LongWKnot → A) :
    IsOfType.extension V ⟨⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)],
        by decide⟩, {0, 1}, by decide⟩ =
      V (LongWKnot.mk ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩) +
        V (LongWKnot.mk ⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩) -
        V (LongWKnot.mk ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)],
          by decide⟩) -
        V (LongWKnot.mk ⟨[], by decide⟩) := by
  have h0 : (⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩ :
      LongGaussDiagram).sign 0 = 1 := by decide
  have h1 : (⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩ :
      LongGaussDiagram).sign 1 = -1 := by decide
  have e0 : (⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩ :
      LongGaussDiagram).erase {0} = ⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩ := by decide
  have e1 : (⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩ :
      LongGaussDiagram).erase {1} = ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩ := by decide
  have e01 : (⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩ :
      LongGaussDiagram).erase {0, 1} = ⟨[], by decide⟩ := by decide
  have hp : ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have d1 : ({0, 1} : Finset ℕ) \ {0} = {1} := by decide
  have d2 : ({0, 1} : Finset ℕ) \ {1} = {0} := by decide
  simp only [IsOfType.extension]
  rw [hp, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [prod_empty, sdiff_empty, d1, d2, Finset.sdiff_self, prod_singleton,
    prod_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by decide), h0, h1, e0, e1, e01,
    LongGaussDiagram.erase_empty]
  simp only [mul_one, mul_neg, neg_neg, one_smul, neg_smul]
  abel

/-- The extension commutes with homomorphisms of the group of values. -/
theorem extension_comp (f : A →+ B) (V : LongWKnot → A) (K : SingularDiagram) :
    IsOfType.extension (fun L => f (V L)) K = f (IsOfType.extension V K) :=
  K.extension_comp f V

/-! ### The resolution and the Vassiliev filtration -/

/-- The extension of a map with values in a rational vector space is the value of its linear
extension on the resolution of the diagram. -/
theorem linearCombination_resolution [Module ℚ A] (V : LongWKnot → A) (K : SingularDiagram) :
    Finsupp.linearCombination ℚ V K.resolution = IsOfType.extension V K :=
  K.linearCombination_resolution V

/-- A map with values in a rational vector space is of type `m` exactly when its linear
extension vanishes on the step `m + 1` of the Vassiliev filtration. -/
theorem isOfType_iff_forall_mem_vassilievFiltration [Module ℚ A] (V : LongWKnot → A) (m : ℕ) :
    IsOfType V m ↔ ∀ x ∈ vassilievFiltration (m + 1), Finsupp.linearCombination ℚ V x = 0 :=
  WKnot.isOfType_iff_forall_mem_vassilievFiltration V m

/-! ### Invariants of type `m` -/

/-- Constant maps are of every type. -/
theorem isOfType_const (c : A) (m : ℕ) : IsOfType (fun _ : LongWKnot => c) m :=
  WKnot.isOfType_const c m

/-- The constant map `1` is of type `0`. -/
theorem isOfType_one_zero : IsOfType (fun _ : LongWKnot => (1 : ℤ)) 0 :=
  WKnot.isOfType_const 1 0

/-- The invariants of type `0` are exactly the constant maps. -/
theorem isOfType_zero_iff (V : LongWKnot → A) :
    IsOfType V 0 ↔ ∀ L, V L = V (LongWKnot.mk ⟨[], by decide⟩) :=
  WKnot.isOfType_zero_iff V

/-- An invariant of type `m` is of type `n` for every `n ≥ m`. -/
theorem isOfType_mono {V : LongWKnot → A} {m n : ℕ} (h : IsOfType V m) (hmn : m ≤ n) :
    IsOfType V n :=
  h.mono hmn

/-- The sum of two invariants of type `m` is of type `m`. -/
theorem isOfType_add {V V' : LongWKnot → A} {m : ℕ} (h : IsOfType V m) (h' : IsOfType V' m) :
    IsOfType (fun L => V L + V' L) m :=
  h.add h'

/-- The opposite of an invariant of type `m` is of type `m`. -/
theorem isOfType_neg {V : LongWKnot → A} {m : ℕ} (h : IsOfType V m) :
    IsOfType (fun L => -V L) m :=
  h.neg

/-- The composite of an invariant of type `m` with a homomorphism of abelian groups is of
type `m`. -/
theorem isOfType_comp {V : LongWKnot → A} {m : ℕ} (h : IsOfType V m) (f : A →+ B) :
    IsOfType (fun L => f (V L)) m :=
  h.comp f

/-! ### The sum of the signs of the crossings -/

/-- For a map on long w-knots whose value on the class of every diagram is the sum of the
signs of the crossings, the extension to a semi-virtual kink is `1` for either sign of the
kink: `1 - 0` for the positive kink and `0 - (-1)` for the negative one. -/
theorem extension_semiKink_of_signSum (V : LongWKnot → ℤ)
    (hV : ∀ G : LongGaussDiagram,
      V (LongWKnot.mk G) = ((tails G.word).map fun a => ((a.2 : ℤˣ) : ℤ)).sum) :
    IsOfType.extension V ⟨⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩, {0}, by decide⟩ = 1 ∧
      IsOfType.extension V ⟨⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩, {0}, by decide⟩ =
        1 := by
  rw [extension_posSemiKink, extension_negSemiKink, hV, hV, hV]
  decide

/-- A map on long w-knots whose value on the class of every diagram is the sum of the signs
of the crossings of the diagram is of type `1`. -/
theorem isOfType_one_of_signSum (V : LongWKnot → ℤ)
    (hV : ∀ G : LongGaussDiagram,
      V (LongWKnot.mk G) = ((tails G.word).map fun a => ((a.2 : ℤˣ) : ℤ)).sum) :
    IsOfType V 1 := by
  have e : V = LongWKnot.signSum := by
    funext L
    obtain ⟨G, rfl⟩ := LongWKnot.exists_mk_eq L
    exact hV G
  rw [e]
  exact isOfType_signSum_one

/-- Such a map is not of type `0`: it takes the value `1` on the positive kink and `0` on the
diagram without crossings. -/
theorem not_isOfType_zero_of_signSum (V : LongWKnot → ℤ)
    (hV : ∀ G : LongGaussDiagram,
      V (LongWKnot.mk G) = ((tails G.word).map fun a => ((a.2 : ℤˣ) : ℤ)).sum) :
    ¬ IsOfType V 0 := by
  intro h
  have h1 := (WKnot.isOfType_zero_iff V).1 h
    (LongWKnot.mk ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩)
  rw [hV, hV] at h1
  revert h1
  decide

/-- Its square is not of type `1`: on two positive semi-virtual kinks its extension is
`4 - 2 · 1 + 0 = 2`. -/
theorem not_isOfType_one_sq_of_signSum (V : LongWKnot → ℤ)
    (hV : ∀ G : LongGaussDiagram,
      V (LongWKnot.mk G) = ((tails G.word).map fun a => ((a.2 : ℤˣ) : ℤ)).sum) :
    ¬ IsOfType (fun L => V L ^ 2) 1 := by
  intro h
  have h0 : (⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, 1), Sum.inr (1, 1)], by decide⟩ :
      LongGaussDiagram).sign 0 = 1 := by decide
  have h1 : (⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, 1), Sum.inr (1, 1)], by decide⟩ :
      LongGaussDiagram).sign 1 = 1 := by decide
  have hp : ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have d1 : ({0, 1} : Finset ℕ) \ {0} = {1} := by decide
  have d2 : ({0, 1} : Finset ℕ) \ {1} = {0} := by decide
  have h2 := h ⟨⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, 1), Sum.inr (1, 1)], by decide⟩,
    {0, 1}, by decide⟩ (by decide)
  simp only [IsOfType.extension] at h2
  rw [hp, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton] at h2
  simp only [prod_empty, sdiff_empty, d1, d2, Finset.sdiff_self, prod_singleton,
    prod_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by decide), h0, h1, hV] at h2
  revert h2
  decide

/-- There is a map on long w-knots that is the sum of the signs on every diagram; it is of
type `1` and not of type `0`. -/
theorem exists_isOfType_one_not_zero :
    ∃ V : LongWKnot → ℤ,
      (∀ G : LongGaussDiagram,
        V (LongWKnot.mk G) = ((tails G.word).map fun a => ((a.2 : ℤˣ) : ℤ)).sum) ∧
      IsOfType V 1 ∧ ¬ IsOfType V 0 :=
  ⟨LongWKnot.signSum, fun _ => rfl, isOfType_one_of_signSum _ fun _ => rfl,
    not_isOfType_zero_of_signSum _ fun _ => rfl⟩

/-! ### Expansions -/

/-- The coefficients in degree `d` of an expansion are invariants of type `d`. -/
theorem isOfType_of_isExpansion {Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion}
    (hZ : IsExpansion Z) (d : ℕ) (W : ↥(ArrowSpace.degreePart d) →ₗ[ℚ] ℚ) :
    IsOfType (fun L => W (Z (Finsupp.single L 1) d)) d :=
  WKnot.isOfType_of_isExpansion hZ d W

/-- Every weight system integrates: for a linear functional `W` on the arrow diagrams of
degree `m` there is an invariant of type `m` whose extension to every diagram with exactly
`m` semi-virtual crossings is the value of `W` on the arrow diagram under it. -/
theorem exists_isOfType_of_weightSystem (m : ℕ) (W : ↥(ArrowSpace.degreePart m) →ₗ[ℚ] ℚ) :
    ∃ V : LongWKnot → ℚ, IsOfType V m ∧
      ∀ (K : SingularDiagram) (y : ArrowSpace.degreePart m),
        K.semivirtual.card = m → (y : ArrowSpace) = K.symbol → IsOfType.extension V K = W y :=
  WKnot.exists_isOfType_of_weightSystem m W

end WKnot.TypeInvariant.Sanity
