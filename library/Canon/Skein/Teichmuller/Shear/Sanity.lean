/-
Tests of `CombinatorialTriangulation.ShearParameters`, the systems of shear parameters of an
ideal triangulation.
-/
import Canon.Skein.Teichmuller.Shear

/-!
# Tests of the systems of shear parameters

A system of shear parameters of an ideal triangulation attaches a positive real number to every
interior edge, and nothing to the edges of the boundary.  The tests read a system through
`CombinatorialTriangulation.ShearParameters.weight`, its values on all the edges, a boundary edge
being given the value `1`.

## General facts

* `ShearParametersSanity.weight_pos`, `ShearParametersSanity.weight_eq_one`: the values are
  positive, and equal to `1` on the boundary.
* `ShearParametersSanity.weight_injective`, `ShearParametersSanity.range_weight`: a system is
  determined by its values, and the values that occur are all the positive functions that are `1`
  on the boundary.
* `ShearParametersSanity.existsUnique_weight_eq`: positive numbers chosen on the interior edges
  are the parameters of exactly one system.
* `ShearParametersSanity.bijective_log_weight`: the logarithms of the parameters are arbitrary
  real numbers on the interior edges.
* `ShearParametersSanity.subsingleton_of_forall_not_isInteriorEdge`: without interior edges there
  is only one system.
* `ShearParametersSanity.not_exists_weight_eq_zero`, `ShearParametersSanity.not_exists_weight_neg`,
  `ShearParametersSanity.not_exists_weight_eq_two`: no parameter vanishes or is negative, and no
  parameter other than `1` sits on the boundary.

## Examples

* `ShearParametersSanity.torus`: the once-punctured torus, with three interior edges; its systems
  are the triples of positive numbers (`ShearParametersSanity.range_weight_torus`).
* `ShearParametersSanity.square`: the ideal square cut by a diagonal, whose four sides lie on the
  boundary; its systems are the positive numbers (`ShearParametersSanity.bijOn_weight_square`).
* `ShearParametersSanity.triangle`: a single ideal triangle, without interior edges and with one
  system (`ShearParametersSanity.existsUnique_triangle`).
-/

namespace ShearParametersSanity

open CombinatorialTriangulation

section General

variable (Δ : CombinatorialTriangulation)

/-- On an interior edge the value of a system is its parameter. -/
theorem weight_apply (X : Δ.ShearParameters) (e : {e : Δ.Edge // Δ.IsInteriorEdge e}) :
    X.weight e = (X e : ℝ) :=
  Subtype.val_injective.extend_apply _ _ e

/-- On an edge of the boundary the value of a system is `1`. -/
theorem weight_eq_one (X : Δ.ShearParameters) {e : Δ.Edge} (he : ¬ Δ.IsInteriorEdge e) :
    X.weight e = 1 :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => he (ha ▸ a.2)

/-- Every value of a system is a positive number. -/
theorem weight_pos (X : Δ.ShearParameters) (e : Δ.Edge) : 0 < X.weight e := by
  by_cases he : Δ.IsInteriorEdge e
  · rw [weight_apply Δ X ⟨e, he⟩]
    exact (X ⟨e, he⟩).2
  · rw [weight_eq_one Δ X he]
    exact one_pos

/-- A system is determined by its values. -/
theorem weight_injective : Function.Injective (ShearParameters.weight (Δ := Δ)) := by
  intro X Y h
  funext e
  apply Subtype.ext
  rw [← weight_apply Δ X e, ← weight_apply Δ Y e, h]

/-- The values of the systems are the positive functions on the edges that are `1` on every edge
of the boundary. -/
theorem range_weight :
    Set.range (ShearParameters.weight (Δ := Δ)) =
      {v | (∀ e, 0 < v e) ∧ ∀ e, ¬ Δ.IsInteriorEdge e → v e = 1} := by
  ext v
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨weight_pos Δ X, fun e he => weight_eq_one Δ X he⟩
  · rintro ⟨hpos, hone⟩
    refine ⟨fun e => ⟨v e, hpos e⟩, ?_⟩
    funext e
    by_cases he : Δ.IsInteriorEdge e
    · exact weight_apply Δ _ ⟨e, he⟩
    · rw [weight_eq_one Δ _ he, hone e he]

/-- Positive numbers chosen on the interior edges are the parameters of exactly one system:
the edges of the boundary carry no choice. -/
theorem existsUnique_weight_eq (v : Δ.Edge → ℝ) (hv : ∀ e, Δ.IsInteriorEdge e → 0 < v e) :
    ∃! X : Δ.ShearParameters, ∀ e, Δ.IsInteriorEdge e → X.weight e = v e := by
  refine ⟨fun e => ⟨v e, hv e e.2⟩, fun e he => weight_apply Δ _ ⟨e, he⟩, fun Y hY => ?_⟩
  funext e
  apply Subtype.ext
  rw [← weight_apply Δ Y e]
  exact hY e e.2

/-- The logarithms of the parameters are arbitrary real numbers: taking logarithms is a bijection
from the systems onto the real functions on the interior edges. -/
theorem bijective_log_weight :
    Function.Bijective fun (X : Δ.ShearParameters) (e : {e : Δ.Edge // Δ.IsInteriorEdge e}) =>
      Real.log (X.weight e) := by
  constructor
  · intro X Y h
    apply weight_injective Δ
    funext e
    by_cases he : Δ.IsInteriorEdge e
    · exact Real.log_injOn_pos (weight_pos Δ X e) (weight_pos Δ Y e) (congrFun h ⟨e, he⟩)
    · rw [weight_eq_one Δ X he, weight_eq_one Δ Y he]
  · intro w
    refine ⟨fun e => ⟨Real.exp (w e), Real.exp_pos _⟩, ?_⟩
    funext e
    change Real.log (ShearParameters.weight _ (e : Δ.Edge)) = w e
    rw [weight_apply Δ _ e]
    exact Real.log_exp _

/-- When no edge is interior there is only one system, the empty choice. -/
theorem subsingleton_of_forall_not_isInteriorEdge (h : ∀ e, ¬ Δ.IsInteriorEdge e) :
    Subsingleton Δ.ShearParameters :=
  ⟨fun X Y => weight_injective Δ <| funext fun e => by
    rw [weight_eq_one Δ X (h e), weight_eq_one Δ Y (h e)]⟩

/-- No parameter vanishes. -/
theorem not_exists_weight_eq_zero (e : Δ.Edge) : ¬ ∃ X : Δ.ShearParameters, X.weight e = 0 :=
  fun ⟨X, hX⟩ => (weight_pos Δ X e).ne' hX

/-- No parameter is negative. -/
theorem not_exists_weight_neg (e : Δ.Edge) : ¬ ∃ X : Δ.ShearParameters, X.weight e < 0 :=
  fun ⟨X, hX⟩ => lt_asymm hX (weight_pos Δ X e)

/-- An edge of the boundary carries no parameter: no system has the value `2` there. -/
theorem not_exists_weight_eq_two {e : Δ.Edge} (he : ¬ Δ.IsInteriorEdge e) :
    ¬ ∃ X : Δ.ShearParameters, X.weight e = 2 := by
  rintro ⟨X, hX⟩
  rw [weight_eq_one Δ X he] at hX
  norm_num at hX

end General

section Examples

/-- The once-punctured torus: two triangles whose sides are glued in pairs, so that each of the
three edges is a side of both. -/
abbrev torus : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The ideal square: two triangles glued along the diagonal `4`; the sides `0`, `1` of the first
and `2`, `3` of the second triangle are the four sides of the square. -/
abbrev square : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 2
  side f i := if i = 2 then 4 else if f = 0 then Fin.castLE (by decide) i else
    Fin.castLE (by decide) i + 2
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- A single ideal triangle. -/
abbrev triangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- Every edge of the once-punctured torus is interior. -/
theorem isInteriorEdge_torus (e : torus.Edge) : torus.IsInteriorEdge e := by
  unfold CombinatorialTriangulation.IsInteriorEdge
  rw [Nat.card_eq_fintype_card]
  revert e
  decide

/-- The only interior edge of the ideal square is its diagonal. -/
theorem isInteriorEdge_square_iff (e : square.Edge) : square.IsInteriorEdge e ↔ e = 4 := by
  unfold CombinatorialTriangulation.IsInteriorEdge
  rw [Nat.card_eq_fintype_card]
  revert e
  decide

/-- A single triangle has no interior edge. -/
theorem not_isInteriorEdge_triangle (e : triangle.Edge) : ¬ triangle.IsInteriorEdge e := by
  unfold CombinatorialTriangulation.IsInteriorEdge
  rw [Nat.card_eq_fintype_card]
  revert e
  decide

/-- The systems of the once-punctured torus are the triples of positive numbers. -/
theorem range_weight_torus :
    Set.range (ShearParameters.weight (Δ := torus)) = {v | ∀ e, 0 < v e} := by
  rw [range_weight]
  ext v
  exact ⟨fun h => h.1, fun h => ⟨h, fun e he => absurd (isInteriorEdge_torus e) he⟩⟩

/-- A system of the once-punctured torus with three different parameters. -/
theorem exists_weight_torus :
    ∃ X : torus.ShearParameters, X.weight 0 = 1 ∧ X.weight 1 = 2 ∧ X.weight 2 = 3 := by
  have hv : (fun e : Fin 3 => ((e : ℕ) : ℝ) + 1) ∈ {v : Fin 3 → ℝ | ∀ e, 0 < v e} :=
    fun e => by positivity
  rw [← range_weight_torus] at hv
  obtain ⟨X, hX⟩ := hv
  refine ⟨X, ?_, ?_, ?_⟩
  · rw [hX]; norm_num
  · rw [hX]; norm_num
  · rw [hX]; norm_num

/-- The systems of the ideal square are the positive numbers: the parameter of the diagonal. -/
theorem bijOn_weight_square :
    Set.BijOn (fun X : square.ShearParameters => X.weight 4) Set.univ (Set.Ioi 0) := by
  refine ⟨fun X _ => weight_pos square X 4, fun X _ Y _ h => ?_, fun t ht => ?_⟩
  · apply weight_injective square
    funext e
    by_cases he : square.IsInteriorEdge e
    · rw [(isInteriorEdge_square_iff e).1 he]
      exact h
    · rw [weight_eq_one square X he, weight_eq_one square Y he]
  · obtain ⟨X, hX, -⟩ := existsUnique_weight_eq square (fun _ => t) fun _ _ => ht
    exact ⟨X, Set.mem_univ _, hX 4 ((isInteriorEdge_square_iff 4).2 rfl)⟩

/-- On the four sides of the ideal square every system has the value `1`. -/
theorem weight_square_side (X : square.ShearParameters) {e : square.Edge} (he : e ≠ 4) :
    X.weight e = 1 :=
  weight_eq_one square X fun h => he ((isInteriorEdge_square_iff e).1 h)

/-- A single triangle has exactly one system of shear parameters. -/
theorem existsUnique_triangle : ∃! X : triangle.ShearParameters, ∀ e, X.weight e = 1 := by
  have := subsingleton_of_forall_not_isInteriorEdge triangle not_isInteriorEdge_triangle
  obtain ⟨X, -⟩ := existsUnique_weight_eq triangle (fun _ => 1) fun _ _ => one_pos
  exact ⟨X, fun e => weight_eq_one triangle X (not_isInteriorEdge_triangle e),
    fun Y _ => Subsingleton.elim _ _⟩

end Examples

end ShearParametersSanity
