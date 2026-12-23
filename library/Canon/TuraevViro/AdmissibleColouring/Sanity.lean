/-
Tests of the admissible colourings of a triangulation by half-integer colours.
-/
import Canon.TuraevViro.AdmissibleColouring
import Canon.TuraevViro.TetColouring.Sanity
import Canon.Lemmas.TuraevViro.HalfInteger
import Canon.Lemmas.TuraevViro.Colouring

/-!
# Tests of the admissible colourings of a triangulation by half-integer colours

The passage to the integer colours of the state sums, the admissible colourings being the halves
of those of `TuraevViro.GluedTetrahedra.admissibleColourings`; the set `I_r` of colours; the faces
of the triangulation; admissible and non-admissible colourings of the doubled tetrahedron at the
levels `3`, `4` and `5`, its eight admissible colourings at the level `3`, and the admissible
colourings of the rotated tetrahedron, a triangulation with one tetrahedron and two edges.
-/

namespace TuraevViro.AdmissibleColouringSanity

open GluedTetrahedra

variable {M : Type*} [TopologicalSpace M]

/-- Link with the integer colours. The halves of a colouring by natural numbers form an
`r`-admissible colouring exactly when the colouring is one of the admissible colourings of the
state sums, whose colours are `0, …, r - 2`. -/
theorem isAdmissibleColouring_div_two_iff (T : GluedTetrahedra M) (r : ℕ) (c : T.Edge → ℕ) :
    T.IsAdmissibleColouring r (fun e => (c e : ℚ) / 2) ↔ c ∈ T.admissibleColourings r := by
  rw [TetColouringSanity.mem_admissibleColourings_iff]
  unfold IsAdmissibleColouring IsAdmissibleTetColouring
  simp only [HalfInteger.isAdmissibleTriple_natCast_div_two_iff]

/-- The colours. Every colour of an `r`-admissible colouring lies in
`I_r = {0, 1/2, 1, …, (r - 2)/2}`. -/
theorem exists_of_isAdmissibleColouring {T : GluedTetrahedra M} {r : ℕ} {c : T.Edge → ℚ}
    (h : T.IsAdmissibleColouring r c) (e : T.Edge) : ∃ a : ℕ, a + 2 ≤ r ∧ c e = a / 2 := by
  induction e using Quot.ind with
  | _ x =>
    obtain ⟨t, s⟩ := x
    have key : ∀ s : TetEdge, ∃ (a b d : Fin 4) (hab : a ≠ b) (_ : a ≠ d) (_ : b ≠ d),
        s = ⟨{a, b}, Finset.card_pair hab⟩ := by
      decide
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := key s
    obtain ⟨⟨a', b', c', ⟨ha, -, -⟩, hi, -, -⟩, -⟩ := h t a b d hab had hbd
    exact ⟨a', ha, hi⟩

/-- The `r`-admissible colourings are exactly the halves of the admissible colourings of the
state sums. -/
theorem isAdmissibleColouring_iff_exists (T : GluedTetrahedra M) (r : ℕ) (c : T.Edge → ℚ) :
    T.IsAdmissibleColouring r c ↔
      ∃ c' ∈ T.admissibleColourings r, ∀ e, c e = (c' e : ℚ) / 2 := by
  constructor
  · intro h
    choose c' hc' using exists_of_isAdmissibleColouring h
    have hc : c = fun e => (c' e : ℚ) / 2 := funext fun e => (hc' e).2
    refine ⟨c', ?_, fun e => (hc' e).2⟩
    rw [← isAdmissibleColouring_div_two_iff, ← hc]
    exact h
  · rintro ⟨c', hc', hc⟩
    have hc2 : c = fun e => (c' e : ℚ) / 2 := funext hc
    rw [hc2, isAdmissibleColouring_div_two_iff]
    exact hc'

/-- The faces. A colouring is `r`-admissible exactly when, for every face of the triangulation,
the colours of its three edges form an admissible triple; the three edges are read on the first
of the two sides of the face, the side opposite to the vertex `a` of a tetrahedron `t`, whose
vertices are the three vertices of `t` other than `a`. -/
theorem isAdmissibleColouring_iff_faces (T : GluedTetrahedra M) (r : ℕ) (c : T.Edge → ℚ) :
    T.IsAdmissibleColouring r c ↔ ∀ f : T.Face,
      HalfInteger.IsAdmissibleTriple r
        (c (T.edge (T.side (f, false)).1
          ⟨{(T.side (f, false)).2.succAbove 0, (T.side (f, false)).2.succAbove 1},
            Finset.card_pair (succAbove_ne _ (by decide))⟩))
        (c (T.edge (T.side (f, false)).1
          ⟨{(T.side (f, false)).2.succAbove 0, (T.side (f, false)).2.succAbove 2},
            Finset.card_pair (succAbove_ne _ (by decide))⟩))
        (c (T.edge (T.side (f, false)).1
          ⟨{(T.side (f, false)).2.succAbove 1, (T.side (f, false)).2.succAbove 2},
            Finset.card_pair (succAbove_ne _ (by decide))⟩)) := by
  constructor
  · intro h f
    exact h _ _ _ _ (succAbove_ne _ (by decide)) (succAbove_ne _ (by decide))
      (succAbove_ne _ (by decide))
  · intro h t a b d hab had hbd
    obtain ⟨x, hx⟩ := exists_sideEdges_eq a b d hab had hbd
    obtain ⟨⟨f, β⟩, hf⟩ := T.side.surjective (t, x)
    have h2 : T.sideEdgeClasses (t, x) = T.sideEdgeClasses (T.side (f, false)) := by
      rw [← hf]
      cases β
      · rfl
      · exact T.sideEdgeClasses_glue f
    have h1 : ({c (T.edge t ⟨{a, b}, Finset.card_pair hab⟩),
        c (T.edge t ⟨{a, d}, Finset.card_pair had⟩),
        c (T.edge t ⟨{b, d}, Finset.card_pair hbd⟩)} : Multiset ℚ) =
        (T.sideEdgeClasses (t, x)).map c := by
      unfold sideEdgeClasses
      rw [← hx]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      rfl
    have h3 : ∀ y : T.Tet × Fin 4, (T.sideEdgeClasses y).map c =
        {c (T.edge y.1 ⟨{y.2.succAbove 0, y.2.succAbove 1},
            Finset.card_pair (succAbove_ne _ (by decide))⟩),
          c (T.edge y.1 ⟨{y.2.succAbove 0, y.2.succAbove 2},
            Finset.card_pair (succAbove_ne _ (by decide))⟩),
          c (T.edge y.1 ⟨{y.2.succAbove 1, y.2.succAbove 2},
            Finset.card_pair (succAbove_ne _ (by decide))⟩)} := by
      intro y
      obtain ⟨n1, n2, n3⟩ := sideEdges_nodup y.2
      have hv : (sideEdges y.2).val =
          {TetEdge.mk' (y.2.succAbove 0) (y.2.succAbove 1) (succAbove_ne y.2 (by decide)),
            TetEdge.mk' (y.2.succAbove 0) (y.2.succAbove 2) (succAbove_ne y.2 (by decide)),
            TetEdge.mk' (y.2.succAbove 1) (y.2.succAbove 2) (succAbove_ne y.2 (by decide))} := by
        rw [sideEdges_eq]
        rw [Finset.insert_val_of_notMem (by simp [n1, n2]),
          Finset.insert_val_of_notMem (by simp [n3])]
        rfl
      rw [sideEdgeClasses, hv]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      rfl
    rw [HalfInteger.isAdmissibleTriple_congr (h1.trans ((congrArg (Multiset.map c) h2).trans
      (h3 _)))]
    exact h f

/-- Example. The colouring zero of any triangulation is `r`-admissible for `r ≥ 2`. -/
theorem isAdmissibleColouring_zero (T : GluedTetrahedra M) (r : ℕ) (hr : 2 ≤ r) :
    T.IsAdmissibleColouring r fun _ => 0 := by
  have h := (isAdmissibleColouring_div_two_iff T r fun _ => 0).2 (by
    rw [TetColouringSanity.mem_admissibleColourings_iff]
    intro t
    exact TetColouringSanity.isAdmissibleTetColouring_zero r hr)
  simpa using h

/-- Example. On the doubled tetrahedron, at the level `3`, the colouring with `1/2` on the three
edges at the vertex `0` and `0` on the three others is admissible: the triangles carry
`(1/2, 1/2, 0)` and `(0, 0, 0)`. -/
theorem isAdmissibleColouring_doubledTetrahedron_three (I : Fin 4 → Prop) :
    (doubledTetrahedron I).IsAdmissibleColouring 3 fun e =>
      (doubledTetrahedron.colouring I (fun s => if (0 : Fin 4) ∈ s.1 then 1 else 0) e : ℚ) / 2 := by
  have key : ∀ a b d : Fin 4, a ≠ b → a ≠ d → b ≠ d →
      Admissible 3 (if (0 : Fin 4) ∈ ({a, b} : Finset (Fin 4)) then 1 else 0)
        (if (0 : Fin 4) ∈ ({a, d} : Finset (Fin 4)) then 1 else 0)
        (if (0 : Fin 4) ∈ ({b, d} : Finset (Fin 4)) then 1 else 0) := by
    decide
  intro t a b d hab had hbd
  exact (HalfInteger.isAdmissibleTriple_natCast_div_two_iff 3 _ _ _).2 (key a b d hab had hbd)

/-- Non-example. On the doubled tetrahedron, at the level `4`, the colouring with `1/2` on the
three edges at the vertex `0` and `1` on the three others is not admissible, although the three
triangles at the vertex `0` carry the admissible triple `(1/2, 1/2, 1)`: the fourth triangle
carries `(1, 1, 1)`, whose sum exceeds `4 - 2`. -/
theorem not_isAdmissibleColouring_doubledTetrahedron_four (I : Fin 4 → Prop) :
    ¬ (doubledTetrahedron I).IsAdmissibleColouring 4 fun e =>
      (doubledTetrahedron.colouring I (fun s => if (0 : Fin 4) ∈ s.1 then 1 else 2) e : ℚ) / 2 := by
  intro h
  have h1 := h true 1 2 3 (by decide) (by decide) (by decide)
  have h2 : Admissible 4 2 2 2 := (HalfInteger.isAdmissibleTriple_natCast_div_two_iff 4 _ _ _).1 h1
  exact absurd h2 (by decide)

/-- Example and non-example. On the doubled tetrahedron the colouring with all colours `1` is
admissible at the level `5` and not at the level `4`. -/
theorem isAdmissibleColouring_one (I : Fin 4 → Prop) :
    (doubledTetrahedron I).IsAdmissibleColouring 5 (fun _ => 1) ∧
      ¬ (doubledTetrahedron I).IsAdmissibleColouring 4 (fun _ => 1) := by
  have key : ∀ r : ℕ, (doubledTetrahedron I).IsAdmissibleColouring r (fun _ => 1) ↔
      Admissible r 2 2 2 := by
    intro r
    have e : HalfInteger.IsAdmissibleTriple r 1 1 1 ↔ Admissible r 2 2 2 := by
      rw [← HalfInteger.isAdmissibleTriple_natCast_div_two_iff]
      norm_num
    rw [← e]
    constructor
    · intro h
      exact h true 0 1 2 (by decide) (by decide) (by decide)
    · intro h _ _ _ _ _ _ _
      exact h
  rw [key, key]
  decide

/-- Non-example. On the doubled tetrahedron the colouring with all colours `1/2` is not admissible
at any level: the sum `3/2` on a triangle is not an integer. -/
theorem not_isAdmissibleColouring_half (I : Fin 4 → Prop) (r : ℕ) :
    ¬ (doubledTetrahedron I).IsAdmissibleColouring r (fun _ => 1 / 2) := by
  intro h
  have h' := h true 0 1 2 (by decide) (by decide) (by decide)
  rw [show ((1 : ℚ) / 2) = ((1 : ℕ) : ℚ) / 2 by norm_num,
    HalfInteger.isAdmissibleTriple_natCast_div_two_iff] at h'
  exact absurd h'.2.2.2.2.2.2.1 (by decide)

/-- Non-example. On the doubled tetrahedron the colouring with all colours `2/3` is not admissible
at any level, although the sum `2` on a triangle is an integer: `2/3` is not a half-integer. -/
theorem not_isAdmissibleColouring_two_thirds (I : Fin 4 → Prop) (r : ℕ) :
    ¬ (doubledTetrahedron I).IsAdmissibleColouring r (fun _ => 2 / 3) := by
  intro h
  obtain ⟨a, -, ha⟩ := exists_of_isAdmissibleColouring h ((doubledTetrahedron I).edge true
    ⟨{0, 1}, Finset.card_pair (by decide)⟩)
  have h3 : (4 : ℚ) = 3 * a := by linarith
  have h4 : (4 : ℕ) = 3 * a := by exact_mod_cast h3
  omega

/-- Value. At the level `3` the doubled tetrahedron has exactly eight admissible colourings. -/
theorem ncard_isAdmissibleColouring_doubledTetrahedron_three (I : Fin 4 → Prop) :
    {c | (doubledTetrahedron I).IsAdmissibleColouring 3 c}.ncard = 8 := by
  have hset : {c | (doubledTetrahedron I).IsAdmissibleColouring 3 c} =
      (fun (c' : (doubledTetrahedron I).Edge → ℕ) e => (c' e : ℚ) / 2) ''
        ((doubledTetrahedron I).admissibleColourings 3 : Set ((doubledTetrahedron I).Edge → ℕ)) := by
    ext c
    rw [Set.mem_image]
    change (doubledTetrahedron I).IsAdmissibleColouring 3 c ↔ _
    rw [isAdmissibleColouring_iff_exists]
    constructor
    · rintro ⟨c', hc', hc⟩
      exact ⟨c', hc', (funext hc).symm⟩
    · rintro ⟨c', hc', rfl⟩
      exact ⟨c', hc', fun _ => rfl⟩
  have hinj : Function.Injective
      (fun (c' : (doubledTetrahedron I).Edge → ℕ) e => (c' e : ℚ) / 2) := by
    intro c₁ c₂ h
    funext e
    have := congrFun h e
    have h2 : (c₁ e : ℚ) = c₂ e := by
      simp only at this
      linarith
    exact_mod_cast h2
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_eq_sum_ones,
    doubledTetrahedron.sum_admissibleColourings_three]
  rfl

/-- The rotated tetrahedron, with one tetrahedron and two edges. Its colouring with the colours
`a/2` and `b/2` is `r`-admissible exactly when `(a/2, a/2, b/2)` is an admissible triple. -/
theorem isAdmissibleColouring_rotatedTetrahedron_iff (r a b : ℕ) :
    rotatedTetrahedron.IsAdmissibleColouring r
        (fun e => (rotatedTetrahedron.colouring a b e : ℚ) / 2) ↔
      HalfInteger.IsAdmissibleTriple r (a / 2) (a / 2) (b / 2) := by
  rw [isAdmissibleColouring_div_two_iff, rotatedTetrahedron.colouring_mem_admissibleColourings,
    HalfInteger.isAdmissibleTriple_natCast_div_two_iff]

end TuraevViro.AdmissibleColouringSanity
