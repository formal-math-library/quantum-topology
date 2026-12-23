/-
Tests for normal arcs.
-/
import Canon.Lemmas.Links2.NormalArc.Arcs
import Canon.Published2.NormalArc

/-!
# Tests for normal arcs

* Examples: the zeros in the triangle of a linear form that is negative at one vertex and positive
  at the other two; planes of `ℝ³` that cut a vertex off.
* Non-examples: a parabola that returns to the side from which it came; a median, which ends at a
  vertex; a side; a point; infinitely many parallel planes.
* The condition of normal surface theory: a normal arc has at most one point on each side, and an
  arc that is properly embedded and misses the vertices is normal exactly when this holds.
-/

namespace Published2.NormalArc.Sanity

open Set Topology

/-- Example.  The zeros in the triangle of a linear form that is negative at the first vertex and
positive at the other two form a normal arc, which cuts off the first vertex. -/
theorem isNormalArc_section {c : Fin 3 → ℝ} (h0 : c 0 < 0) (h1 : 0 < c 1) (h2 : 0 < c 2) :
    IsNormalArc {x : stdSimplex ℝ (Fin 3) | ∑ k, c k * x k = 0} := by
  obtain ⟨γ, h, hr, hb, hi, hj⟩ := exists_section h0 h1 h2
  exact ⟨γ, h, hr, hb, 2, 1, by decide, hi, hj⟩

/-- A normal arc has at most one point on each side of the triangle. -/
theorem subsingleton_side {A : Set (stdSimplex ℝ (Fin 3))} (h : IsNormalArc A) (k : Fin 3) :
    {x ∈ A | x k = 0}.Subsingleton := by
  obtain ⟨γ, -, rfl, hb, i, j, hij, hi, hj⟩ := h
  rintro _ ⟨⟨s, rfl⟩, hs⟩ _ ⟨⟨t, rfl⟩, ht⟩
  rcases (hb s).1 ⟨k, hs⟩ with rfl | rfl <;> rcases (hb t).1 ⟨k, ht⟩ with rfl | rfl
  · rfl
  · exact absurd (((hi k).1 hs).symm.trans ((hj k).1 ht)) hij
  · exact absurd (((hi k).1 ht).symm.trans ((hj k).1 hs)) hij
  · rfl

/-- The condition of normal surface theory.  An arc that is properly embedded in the triangle and
misses the vertices is normal exactly when it meets no side twice. -/
theorem isNormalArc_iff {γ : unitInterval → stdSimplex ℝ (Fin 3)} (hγ : IsEmbedding γ)
    (hb : ∀ t, (∃ k, γ t k = 0) ↔ t = 0 ∨ t = 1) {i j : Fin 3} (hi : ∀ k, γ 0 k = 0 ↔ k = i)
    (hj : ∀ k, γ 1 k = 0 ↔ k = j) :
    IsNormalArc (range γ) ↔ ∀ k, {x ∈ range γ | x k = 0}.Subsingleton := by
  refine ⟨subsingleton_side, fun h => ⟨γ, hγ, rfl, hb, i, j, fun hij => ?_, hi, hj⟩⟩
  exact zero_ne_one (hγ.injective (h i ⟨mem_range_self 0, (hi i).2 rfl⟩
    ⟨mem_range_self 1, (hj i).2 hij⟩))

/-- A normal arc misses the vertices: no two coordinates vanish at a point of it. -/
theorem eq_of_vanish {A : Set (stdSimplex ℝ (Fin 3))} (h : IsNormalArc A)
    {x : stdSimplex ℝ (Fin 3)} (hx : x ∈ A) {k l : Fin 3} (hk : x k = 0) (hl : x l = 0) :
    k = l := by
  obtain ⟨γ, -, rfl, hb, i, j, -, hi, hj⟩ := h
  obtain ⟨t, rfl⟩ := hx
  rcases (hb t).1 ⟨k, hk⟩ with rfl | rfl
  · exact ((hi k).1 hk).trans ((hi l).1 hl).symm
  · exact ((hj k).1 hk).trans ((hj l).1 hl).symm

/-- A normal arc meets exactly two sides: it cuts off the vertex that they share. -/
theorem exists_unique_missed_side {A : Set (stdSimplex ℝ (Fin 3))} (h : IsNormalArc A) :
    ∃! k, ∀ x ∈ A, x k ≠ 0 := by
  obtain ⟨γ, -, rfl, hb, i, j, hij, hi, hj⟩ := h
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l ≠ i → l ≠ j → l = k := by
    decide
  obtain ⟨k, hki, hkj, hk⟩ := third i j hij
  refine ⟨k, ?_, fun l hl => hk l (fun hli => ?_) fun hlj => ?_⟩
  · rintro _ ⟨t, rfl⟩ ht
    rcases (hb t).1 ⟨k, ht⟩ with rfl | rfl
    · exact hki ((hi k).1 ht)
    · exact hkj ((hj k).1 ht)
  · exact hl _ (mem_range_self 0) ((hi l).2 hli)
  · exact hl _ (mem_range_self 1) ((hj l).2 hlj)

/-- Non-example.  A parabola that enters the triangle through a side and leaves it through the same
side is no normal arc. -/
theorem not_isNormalArc_return :
    ¬ IsNormalArc {x : stdSimplex ℝ (Fin 3) | x 2 + (x 0 - x 1) ^ 2 = 1 / 4} := fun h => by
  obtain ⟨γ, hγ, hr, -, h0, h1⟩ := exists_return
  rw [← hr] at h
  exact zero_ne_one (hγ.injective (subsingleton_side h 2 ⟨mem_range_self 0, (h0 2).2 rfl⟩
    ⟨mem_range_self 1, (h1 2).2 rfl⟩))

/-- Non-example.  A median of the triangle ends at a vertex, so it is no normal arc. -/
theorem not_isNormalArc_median : ¬ IsNormalArc {x : stdSimplex ℝ (Fin 3) | x 0 = x 1} := fun h =>
  absurd (eq_of_vanish h (x := point 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)) rfl
    (k := 0) (l := 1) rfl rfl) (by decide)

/-- Non-example.  A side of the triangle is no normal arc. -/
theorem not_isNormalArc_side : ¬ IsNormalArc {x : stdSimplex ℝ (Fin 3) | x 2 = 0} := fun h =>
  absurd (eq_of_vanish h (x := point 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)) rfl
    (k := 1) (l := 2) rfl rfl) (by decide)

/-- Non-example.  A point is no normal arc. -/
theorem not_isNormalArc_singleton (p : stdSimplex ℝ (Fin 3)) : ¬ IsNormalArc {p} := by
  rintro ⟨γ, hγ, hr, -⟩
  have h : ∀ t, γ t = p := fun t => by
    have := mem_range_self (f := γ) t
    rwa [hr] at this
  exact zero_ne_one (hγ.injective ((h 0).trans (h 1).symm))

/-! ### Surfaces that meet a triangle in normal arcs -/

/-- Example.  Finitely many parallel planes of `ℝ³` that cut a vertex off the standard triangle
meet the triangle in normal arcs. -/
theorem meetsInNormalArcs_planes {V : Set ℝ} (hV : V.Finite) (h01 : V ⊆ Ioo 0 1) :
    MeetsInNormalArcs (Subtype.val : stdSimplex ℝ (Fin 3) → Fin 3 → ℝ) {y | y 0 ∈ V} := by
  have h := @connectedComponentIn_levels V hV.countable h01
  refine ⟨(hV.image fun a => {y : stdSimplex ℝ (Fin 3) | y 0 = a}).subset ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x 0, hx, (h hx).symm⟩
  · change IsNormalArc (connectedComponentIn {y : stdSimplex ℝ (Fin 3) | y 0 ∈ V} x)
    obtain ⟨γ, hγ, hr, hb, hi, hj⟩ := exists_level (h01 hx).1 (h01 hx).2
    rw [h hx]
    exact ⟨γ, hγ, hr, hb, 2, 1, by decide, hi, hj⟩

/-- Degenerate case.  The empty surface meets the triangle in no arc at all, which is allowed. -/
theorem meetsInNormalArcs_empty :
    MeetsInNormalArcs (Subtype.val : stdSimplex ℝ (Fin 3) → Fin 3 → ℝ) ∅ :=
  meetsInNormalArcs_planes finite_empty (empty_subset _)

/-- Non-example.  Infinitely many parallel planes meet the triangle in infinitely many arcs. -/
theorem not_meetsInNormalArcs_planes :
    ¬ MeetsInNormalArcs (Subtype.val : stdSimplex ℝ (Fin 3) → Fin 3 → ℝ)
      {y | ∃ n : ℕ, 1 / (n + 2 : ℝ) = y 0} := by
  rintro ⟨h, -⟩
  have h01 : range (fun n : ℕ => 1 / (n + 2 : ℝ)) ⊆ Ioo 0 1 := by
    rintro _ ⟨n, rfl⟩
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hc := @connectedComponentIn_levels _ (countable_range fun n : ℕ => 1 / (n + 2 : ℝ)) h01
  let x : ℕ → stdSimplex ℝ (Fin 3) := fun n => point (1 / (n + 2 : ℝ)) (1 - 1 / (n + 2 : ℝ)) 0
    (h01 (mem_range_self n)).1.le (sub_nonneg.2 (h01 (mem_range_self n)).2.le) le_rfl (by ring)
  refine (?_ : Set.Infinite _) h
  refine infinite_of_injective_forall_mem (f := fun n => {y : stdSimplex ℝ (Fin 3) | y 0 = x n 0})
    (fun m n hmn => ?_) fun n => ⟨x n, ⟨n, rfl⟩, (hc (x := x n) ⟨n, rfl⟩).symm⟩
  have : x m 0 = x n 0 := (Set.ext_iff.1 hmn (x m)).1 rfl
  change 1 / (m + 2 : ℝ) = 1 / (n + 2 : ℝ) at this
  rw [one_div, one_div] at this
  exact_mod_cast add_right_cancel (inv_injective this)

/-- Non-example.  The surface `y₂ = 1/4 - (y₀ - y₁)²` meets the triangle in an arc that returns to
the side from which it came. -/
theorem not_meetsInNormalArcs_return :
    ¬ MeetsInNormalArcs (Subtype.val : stdSimplex ℝ (Fin 3) → Fin 3 → ℝ)
      {y | y 2 + (y 0 - y 1) ^ 2 = 1 / 4} := by
  rintro ⟨-, h⟩
  obtain ⟨γ, hγ, hr, -⟩ := exists_return
  have hp : IsPreconnected {x : stdSimplex ℝ (Fin 3) | x 2 + (x 0 - x 1) ^ 2 = 1 / 4} :=
    hr ▸ isPreconnected_range hγ.continuous
  have h0 : γ 0 ∈ {x : stdSimplex ℝ (Fin 3) | x 2 + (x 0 - x 1) ^ 2 = 1 / 4} := hr ▸ ⟨0, rfl⟩
  have := h (γ 0) h0
  exact not_isNormalArc_return (hp.connectedComponentIn h0 ▸ this)

/-- The normal-arc condition on a surface: no component of its trace in the triangle has two points
on the same side. -/
theorem subsingleton_component_side {X : Type*} {τ : stdSimplex ℝ (Fin 3) → X} {S : Set X}
    (h : MeetsInNormalArcs τ S) {x : stdSimplex ℝ (Fin 3)} (hx : τ x ∈ S) (k : Fin 3) :
    {y ∈ connectedComponentIn (τ ⁻¹' S) x | y k = 0}.Subsingleton :=
  subsingleton_side (h.2 x hx) k

end Published2.NormalArc.Sanity
