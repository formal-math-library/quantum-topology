import Canon.Topology.Knot.FiniteType.ChordDiagram.Symbol

noncomputable section

open Set Real TangleSkeleton LinearChordDiagram ChordDiagram
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ChordDiagramSymbolSanity

/-- `pair` keeps the endpoints below `2n`. -/
theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  exact absurd ((D.pair_eq_self i).1 (((D.pair_eq_self _).2 (not_lt.1 h)).symm.trans
    (D.pair_pair i))) (not_le.2 hi)

/-- A diagram with one chord is `Θ`. -/
theorem eq_theta_of_degree (D : LinearChordDiagram) (h : D.degree = 1) :
    D = isolatedChords 1 := by
  have h0 := pair_lt D (i := 0) (by omega)
  have h1 := pair_lt D (i := 1) (by omega)
  have n0 := (D.pair_eq_self 0).not.2 (by omega)
  have n1 := (D.pair_eq_self 1).not.2 (by omega)
  have e0 : D.pair 0 = 1 := by omega
  have e1 : D.pair 1 = 0 := by rw [← e0, D.pair_pair]
  ext i
  · exact h
  · simp only [isolatedChords]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · simp [e0]
      · simp [e1]
    · rw [if_neg (by omega)]; exact (D.pair_eq_self i).2 (by omega)

/-- A diagram with no chords is the empty diagram. -/
theorem eq_empty_of_degree (D : LinearChordDiagram) (h : D.degree = 0) : D = empty := by
  ext i
  · exact h
  · exact (D.pair_eq_self i).2 (by omega)

/-- The nested diagram `{0,3},{1,2}`. -/
def nested : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then 3 - i else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- The crossed diagram `{0,2},{1,3}`. -/
def crossed : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then (i + 2) % 4 else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- `Θ` has an isolated chord. -/
theorem hasIsolatedChord_theta : (isolatedChords 1).HasIsolatedChord :=
  ⟨0, by decide, fun k h1 h2 => absurd h2 (by simp [isolatedChords]; omega)⟩

/-- `A_0` is the single circle without chords. -/
theorem card_degree_zero : Nat.card {C : ChordDiagram // C.degree = 0} = 1 := by
  have : Subsingleton {C : ChordDiagram // C.degree = 0} := ⟨fun ⟨C, hC⟩ ⟨C', hC'⟩ => by
    induction C using Quot.ind with | mk D => ?_
    induction C' using Quot.ind with | mk D' => ?_
    exact Subtype.ext (show ChordDiagram.mk D = ChordDiagram.mk D' by
      rw [eq_empty_of_degree D hC, eq_empty_of_degree D' hC'])⟩
  have : Nonempty {C : ChordDiagram // C.degree = 0} := ⟨⟨.mk .empty, rfl⟩⟩
  exact Nat.card_unique

/-- `|A_1| = 1`. -/
theorem card_degree_one : Nat.card {C : ChordDiagram // C.degree = 1} = 1 := by
  have : Subsingleton {C : ChordDiagram // C.degree = 1} := ⟨fun ⟨C, hC⟩ ⟨C', hC'⟩ => by
    induction C using Quot.ind with | mk D => ?_
    induction C' using Quot.ind with | mk D' => ?_
    exact Subtype.ext (show ChordDiagram.mk D = ChordDiagram.mk D' by
      rw [eq_theta_of_degree D hC, eq_theta_of_degree D' hC'])⟩
  have : Nonempty {C : ChordDiagram // C.degree = 1} := ⟨⟨.mk (isolatedChords 1), rfl⟩⟩
  exact Nat.card_unique

/-- The framed diagram with one dot and no chords. -/
def oneDot : LinearFramedChordDiagram := ⟨0, 1, id, fun _ => rfl, fun _ _ => rfl, by decide⟩

/-- Instance: the framed diagram with one chord `{0,2}` and one dot at `1` (degree `2`: one double
point and one zero of the framing, cut open at a point). -/
def chordDot : LinearFramedChordDiagram where
  chords := 1
  dots := 1
  pair i := if i = 0 then 2 else if i = 2 then 0 else i
  pair_pair i := by by_cases h0 : i = 0 <;> by_cases h2 : i = 2 <;> simp [h0, h2]
  pair_of_le i h := by rw [if_neg (by omega), if_neg (by omega)]
  card_fixed := by decide

/-- One chord and one dot make a framed chord diagram of degree `2`. -/
theorem degree_chordDot : (FramedChordDiagram.mk chordDot).degree = 2 := by
  rfl

/-- The number of dots, an invariant of framed chord diagrams. -/
def dotCount : FramedChordDiagram → ℕ := Quot.lift (·.dots) fun _ _ h => h.2.1.symm

/-- A single zero of the framing is a singularity of degree `1`. -/
theorem degree_oneDot : (FramedChordDiagram.mk oneDot).degree = 1 := by
  decide

/-- Degenerate: a framed chord diagram of degree `0` is the circle without chords or dots. -/
theorem eq_ofChordDiagram_empty_of_degree_eq_zero (F : FramedChordDiagram) (h : F.degree = 0) :
    F = FramedChordDiagram.ofChordDiagram (.mk .empty) := by
  induction F using Quot.ind with | mk D => ?_
  change D.chords + D.dots = 0 at h
  obtain ⟨c, d, pr, pp, pl, cf⟩ := D
  obtain ⟨rfl, rfl⟩ : c = 0 ∧ d = 0 := by simp only at h; omega
  obtain rfl : pr = id := funext fun i => pl i (by omega)
  rfl

/-- The framed diagram with a dot at `0` and the chord `{1,2}` (`chordDot` cut one point
later). -/
def dotChord : LinearFramedChordDiagram where
  chords := 1
  dots := 1
  pair i := if i = 1 then 2 else if i = 2 then 1 else i
  pair_pair i := by by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;> simp [h1, h2]
  pair_of_le i h := by rw [if_neg (by omega), if_neg (by omega)]
  card_fixed := by decide

/-- Characterisation: cutting the circle one point later gives the same framed chord diagram. -/
theorem mk_chordDot_eq_mk_dotChord :
    FramedChordDiagram.mk chordDot = FramedChordDiagram.mk dotChord :=
  Quot.sound ⟨rfl, rfl, by decide⟩

/-- `pair` keeps the points below `2 · chords + dots`. -/
theorem pair_lt_framed (D : LinearFramedChordDiagram) {i : ℕ} (hi : i < 2 * D.chords + D.dots) :
    D.pair i < 2 * D.chords + D.dots := by
  by_contra h
  have := D.pair_of_le _ (not_lt.1 h)
  rw [D.pair_pair] at this
  omega

/-- The next point around a circle of `p` points. -/
theorem succ_mod_eq {i p : ℕ} (hi : i < p) : (i + 1) % p = if i + 1 < p then i + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i + 1 = p by omega, Nat.mod_self]

/-- The previous point around a circle of `p` points. -/
theorem pred_mod_eq {a p : ℕ} (ha : a < p) :
    (a + (p - 1)) % p = if a = 0 then p - 1 else a - 1 := by
  split_ifs with h
  · subst h; rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show a + (p - 1) = a - 1 + p by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

/-- The number of points whose partner is the next point around the circle (chords
joining neighbours; a lone dot). -/
def adjacentCount (D : LinearFramedChordDiagram) : ℕ :=
  ((Finset.range (2 * D.chords + D.dots)).filter fun i =>
    D.pair i = (i + 1) % (2 * D.chords + D.dots)).card

/-- `adjacentCount` does not change when the circle is cut one point later. -/
theorem adjacentCount_eq (D E : LinearFramedChordDiagram) (hc : E.chords = D.chords)
    (hd : E.dots = D.dots) (h : ∀ i < 2 * D.chords + D.dots,
      E.pair i = (D.pair ((i + 1) % (2 * D.chords + D.dots)) + (2 * D.chords + D.dots - 1)) %
        (2 * D.chords + D.dots)) :
    adjacentCount E = adjacentCount D := by
  have hlt := fun {i} hi => pair_lt_framed D (i := i) hi
  unfold adjacentCount
  rw [hc, hd]
  generalize 2 * D.chords + D.dots = p at h hlt ⊢
  refine Finset.card_bij (fun i _ => (i + 1) % p) (fun i hi => ?_) (fun i hi i' hi' e => ?_)
    (fun j hj => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    obtain ⟨hi, he⟩ := hi
    have hj : (i + 1) % p < p := Nat.mod_lt _ (by omega)
    refine ⟨hj, ?_⟩
    rw [h i hi] at he
    have hJ := succ_mod_eq hi
    generalize (i + 1) % p = j at he hj hJ ⊢
    have ha := hlt hj
    generalize D.pair j = a at he ha ⊢
    rw [pred_mod_eq ha] at he
    rw [succ_mod_eq hj]
    split_ifs at he hJ ⊢ <;> omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hi hi'
    rw [succ_mod_eq hi.1, succ_mod_eq hi'.1] at e
    split_ifs at e <;> omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hj, he⟩ := hj
    rw [succ_mod_eq hj] at he
    obtain ⟨i, hi, hij⟩ : ∃ i < p, (i + 1) % p = j := by
      by_cases hj0 : j = 0
      · exact ⟨p - 1, by omega, by rw [succ_mod_eq (by omega), if_neg (by omega)]; omega⟩
      · exact ⟨j - 1, by omega, by rw [succ_mod_eq (by omega), if_pos (by omega)]; omega⟩
    refine ⟨i, ?_, hij⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    have hs : (if j + 1 < p then j + 1 else 0) < p := by split_ifs <;> omega
    refine ⟨hi, ?_⟩
    rw [h i hi, hij, he, pred_mod_eq hs]
    by_cases hj1 : j + 1 < p
    · rw [if_pos hj1, if_neg (by omega)]; omega
    · rw [if_neg hj1, if_pos rfl]; omega

/-- Non-instance: the crossed and the nested diagrams (two chords each, no dots) are different
framed chord diagrams: no rotation takes one to the other, since the rotation invariant
`adjacentCount` is `0` on the crossed diagram and `2` on the nested one. -/
theorem ofChordDiagram_crossed_ne_nested :
    FramedChordDiagram.ofChordDiagram (.mk crossed) ≠
      FramedChordDiagram.ofChordDiagram (.mk nested) := by
  intro h
  have h' := congrArg (Quot.lift adjacentCount fun D E h =>
    (adjacentCount_eq D E h.1 h.2.1 h.2.2).symm) h
  revert h'
  decide

/-- Non-instance: the one-dot diagram is not an (unframed) chord diagram. -/
theorem ofChordDiagram_ne_oneDot (C : ChordDiagram) :
    FramedChordDiagram.ofChordDiagram C ≠ FramedChordDiagram.mk oneDot := by
  intro h
  have h' := congrArg dotCount h
  induction C using Quot.ind
  exact zero_ne_one (α := ℕ) h'

/-- Agreement: a chord diagram keeps its degree as a framed chord diagram. -/
theorem degree_ofChordDiagram (C : ChordDiagram) :
    (FramedChordDiagram.ofChordDiagram C).degree = C.degree := by
  induction C using Quot.ind
  rfl

/-- Non-instance: `I_1` violates 1T, so it is not an (unframed) weight system. -/
theorem degreeIndicator_not_mem_weightSystem : degreeIndicator ℤ 1 ∉ weightSystem ℤ 1 := by
  intro h
  have := h.2.1 _ hasIsolatedChord_theta
  change (if (1 : ℕ) = 1 then (1 : ℤ) else 0) = 0 at this
  simp at this

/-- Agreement: with all strands upward, the horizontal 4T relation is Kohno's
`[t_ij + t_ik, t_jk]`. -/
theorem horizontalFourTerm_up (R : Type*) [CommRing R] :
    horizontalFourTerm R (fun _ => false) =
      (FreeAlgebra.ι R s(0, 1) + FreeAlgebra.ι R s(0, 2)) * FreeAlgebra.ι R s(1, 2) -
        FreeAlgebra.ι R s(1, 2) * (FreeAlgebra.ι R s(0, 1) + FreeAlgebra.ι R s(0, 2)) := by
  simp [horizontalFourTerm]
  noncomm_ring

/-- Characterisation: reversing strand `i` (one end in every term) changes the sign. -/
theorem horizontalFourTerm_reverse (R : Type*) [CommRing R] :
    horizontalFourTerm R ![true, false, false] = -horizontalFourTerm R fun _ => false := by
  have h₁ : ([0, 1, 1, 2] : List (Fin 3)).countP ![true, false, false] = 1 := by decide
  have h₂ : ([1, 2, 0, 1] : List (Fin 3)).countP ![true, false, false] = 1 := by decide
  have h₃ : ([0, 2, 1, 2] : List (Fin 3)).countP ![true, false, false] = 1 := by decide
  have h₄ : ([1, 2, 0, 2] : List (Fin 3)).countP ![true, false, false] = 1 := by decide
  simp only [horizontalFourTerm, h₁, h₂, h₃, h₄, pow_one, neg_smul, one_smul]
  simp
  noncomm_ring

/-- The chord ends met along a closing-up `c` of the three strands: `.inl a` is strand
`a`, read along its orientation (from the first letter of the word `w`, the upper chord, down, if
`o a`; from the last letter up otherwise), and `.inr m` is one end of the further chord `m`. An end
is labelled by its chord: `.inl n` the `n`-th letter of `w`, `.inr m` the further chord `m`. -/
def closeEnds (o : Fin 3 → Bool) (c : List (Fin 3 ⊕ ℕ)) (w : List (Sym2 (Fin 3))) :
    List (ℕ ⊕ ℕ) :=
  c.flatMap fun
    | .inl a =>
      let l := ((List.range w.length).filter fun n => a ∈ w.getD n s(0, 0)).map Sum.inl
      if o a then l else l.reverse
    | .inr m => [.inr m]

/-- The partner map of the closed-up word: the other end with the same label; the points
past the ends are fixed. -/
def closePair (o : Fin 3 → Bool) (c : List (Fin 3 ⊕ ℕ)) (w : List (Sym2 (Fin 3))) (p : ℕ) :
    ℕ :=
  let L := closeEnds o c w
  if p < L.length then ((List.range L.length).find? fun q => q ≠ p ∧ L[q]? = L[p]?).getD p
  else p

/-- `closePair` fixes the points past the ends. -/
theorem closePair_of_le (o : Fin 3 → Bool) (c : List (Fin 3 ⊕ ℕ)) (w : List (Sym2 (Fin 3)))
    {p : ℕ} (hp : (closeEnds o c w).length ≤ p) : closePair o c w p = p := by
  simp only [closePair]; rw [if_neg (by omega)]

/-- The linear chord diagram with `n` chords whose partner map on `0, …, 2n - 1` is the
fixed-point-free involution `f`. -/
def diagramOf (n : ℕ) (f : Fin (2 * n) → Fin (2 * n)) (h₁ : ∀ i, f (f i) = i)
    (h₂ : ∀ i, f i ≠ i) : LinearChordDiagram where
  degree := n
  pair i := if h : i < 2 * n then f ⟨i, h⟩ else i
  pair_pair i := by
    by_cases h : i < 2 * n
    · simp [h, h₁]
    · simp [h]
  pair_eq_self i := by
    by_cases h : i < 2 * n
    · simp only [h, dite_true]
      exact ⟨fun e => absurd (Fin.ext e) (h₂ _), fun e => absurd h (not_lt.2 e)⟩
    · simp [h]; omega

/-- `{0,1},{2,3}`, `{0,2},{1,3}`, `{0,2},{1,3}`, `{0,3},{1,2}` is a 4T quadruple (fixed
chord `{2,3}`, the moving end at `1`). -/
theorem isFourTerm_isolated_crossed_crossed_nested :
    IsFourTerm (isolatedChords 2) crossed crossed nested := by
  refine ⟨rfl, rfl, rfl, 2, 3, by omega, by omega, rfl, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    by_cases hi : i < 4
  all_goals first
    | (interval_cases i <;> decide)
    | (delta isolatedChords crossed nested
       simp only [Equiv.swap_apply_def]
       split_ifs <;> omega)

/-- The degree-3 4T quadruple with fixed chord `{3,5}`, the moving chord from `0`, and the
further chord `{1,4}` (or `{1,3}`) crossing it. -/
theorem isFourTerm_chord :
    IsFourTerm (diagramOf 3 ![2, 4, 0, 5, 1, 3] (by decide) (by decide))
      (diagramOf 3 ![3, 4, 5, 0, 1, 2] (by decide) (by decide))
      (diagramOf 3 ![4, 3, 5, 1, 0, 2] (by decide) (by decide))
      (diagramOf 3 ![5, 3, 4, 1, 2, 0] (by decide) (by decide)) := by
  refine ⟨rfl, rfl, rfl, 3, 5, by omega, by omega, rfl, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    by_cases hi : i < 6
  all_goals first
    | (interval_cases i <;> decide)
    | (simp only [diagramOf, Equiv.swap_apply_def]
       split_ifs <;> omega)

/-- Characterisation (Exercise 4.1.2, at the edge: no further chord): for every orientation `o`,
closing the strands up in the order `i, j, k`, each read along its orientation, sends the four
words of `horizontalFourTerm` to a 4T quadruple `D₀, D₁, D₂, D₃`, and the signs are `+, -, +, -`
times one global sign, `-(-1)^↓` with `↓` the number of downward strands. -/
theorem horizontalFourTerm_closes (R : Type*) [CommRing R] (o : Fin 3 → Bool) :
    ∃ (w : Fin 4 → List (Sym2 (Fin 3))) (D : Fin 4 → LinearChordDiagram),
      IsFourTerm (D 0) (D 1) (D 2) (D 3) ∧
      (∀ t, (D t).pair = closePair o [.inl 0, .inl 1, .inl 2] (w t)) ∧
      horizontalFourTerm R o = (-(-1) ^ ((o 0).toNat + (o 1).toNat + (o 2).toNat) : R) •
        ((List.map (FreeAlgebra.ι R) (w 0)).prod - (List.map (FreeAlgebra.ι R) (w 1)).prod +
          (List.map (FreeAlgebra.ι R) (w 2)).prod - (List.map (FreeAlgebra.ι R) (w 3)).prod) := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, o = ![x, y, z] :=
    ⟨o 0, o 1, o 2, by ext i; fin_cases i <;> rfl⟩
  refine ⟨![if y then [s(0, 1), s(1, 2)] else [s(1, 2), s(0, 1)],
    if y then [s(1, 2), s(0, 1)] else [s(0, 1), s(1, 2)],
    if z then [s(0, 2), s(1, 2)] else [s(1, 2), s(0, 2)],
    if z then [s(1, 2), s(0, 2)] else [s(0, 2), s(1, 2)]],
    ![isolatedChords 2, crossed, crossed, nested],
    isFourTerm_isolated_crossed_crossed_nested, fun t => ?_, ?_⟩
  · fin_cases t <;> funext p <;> cases x <;> cases y <;> cases z <;>
      (by_cases hp : p < 4
       · interval_cases p <;> decide
       · rw [closePair_of_le _ _ _ (le_trans (by decide) (not_lt.1 hp))]
         delta isolatedChords crossed nested
         simp; omega)
  · cases x <;> cases y <;> cases z <;> simp [horizontalFourTerm, List.countP_cons] <;> module

/-- Characterisation (Exercise 4.1.2, one further chord, strands closed up in the order `i, j, k`):
for every orientation `o`, with a further chord whose ends lie between `i` and `j` and between `j`
and `k`, the four words of `horizontalFourTerm` close to a 4T quadruple of degree `3` (distinct
as linear diagrams; D₀ and D₂ agree up to rotation), with the signs `+, -, +, -` times
`-(-1)^↓`. -/
theorem horizontalFourTerm_closes_chord (R : Type*) [CommRing R] (o : Fin 3 → Bool) :
    ∃ (w : Fin 4 → List (Sym2 (Fin 3))) (D : Fin 4 → LinearChordDiagram),
      IsFourTerm (D 0) (D 1) (D 2) (D 3) ∧
      (∀ t, (D t).pair = closePair o [.inl 0, .inr 0, .inl 1, .inr 0, .inl 2] (w t)) ∧
      horizontalFourTerm R o = (-(-1) ^ ((o 0).toNat + (o 1).toNat + (o 2).toNat) : R) •
        ((List.map (FreeAlgebra.ι R) (w 0)).prod - (List.map (FreeAlgebra.ι R) (w 1)).prod +
          (List.map (FreeAlgebra.ι R) (w 2)).prod - (List.map (FreeAlgebra.ι R) (w 3)).prod) := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, o = ![x, y, z] :=
    ⟨o 0, o 1, o 2, by ext i; fin_cases i <;> rfl⟩
  refine ⟨![if y then [s(0, 1), s(1, 2)] else [s(1, 2), s(0, 1)],
    if y then [s(1, 2), s(0, 1)] else [s(0, 1), s(1, 2)],
    if z then [s(0, 2), s(1, 2)] else [s(1, 2), s(0, 2)],
    if z then [s(1, 2), s(0, 2)] else [s(0, 2), s(1, 2)]],
    ![diagramOf 3 ![2, 4, 0, 5, 1, 3] (by decide) (by decide),
      diagramOf 3 ![3, 4, 5, 0, 1, 2] (by decide) (by decide),
      diagramOf 3 ![4, 3, 5, 1, 0, 2] (by decide) (by decide),
      diagramOf 3 ![5, 3, 4, 1, 2, 0] (by decide) (by decide)],
    isFourTerm_chord, fun t => ?_, ?_⟩
  · fin_cases t <;> funext p <;> cases x <;> cases y <;> cases z <;>
      (by_cases hp : p < 6
       · interval_cases p <;> decide
       · rw [closePair_of_le _ _ _ (le_trans (by decide) (not_lt.1 hp))]
         simp [diagramOf]; omega)
  · cases x <;> cases y <;> cases z <;> simp [horizontalFourTerm, List.countP_cons] <;> module

/-- Characterisation (Exercise 4.1.2, one further chord, strands closed up in the order `i, k, j`):
the same as `horizontalFourTerm_closes_chord` with `k` met before `j`: the moving end now runs
round the fixed chord's end on `k` first, and the global sign is still `-(-1)^↓`. -/
theorem horizontalFourTerm_closes_kj (R : Type*) [CommRing R] (o : Fin 3 → Bool) :
    ∃ (w : Fin 4 → List (Sym2 (Fin 3))) (D : Fin 4 → LinearChordDiagram),
      IsFourTerm (D 0) (D 1) (D 2) (D 3) ∧
      (∀ t, (D t).pair = closePair o [.inl 0, .inr 0, .inl 2, .inr 0, .inl 1] (w t)) ∧
      horizontalFourTerm R o = (-(-1) ^ ((o 0).toNat + (o 1).toNat + (o 2).toNat) : R) •
        ((List.map (FreeAlgebra.ι R) (w 0)).prod - (List.map (FreeAlgebra.ι R) (w 1)).prod +
          (List.map (FreeAlgebra.ι R) (w 2)).prod - (List.map (FreeAlgebra.ι R) (w 3)).prod) := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, o = ![x, y, z] :=
    ⟨o 0, o 1, o 2, by ext i; fin_cases i <;> rfl⟩
  refine ⟨![if z then [s(0, 2), s(1, 2)] else [s(1, 2), s(0, 2)],
    if z then [s(1, 2), s(0, 2)] else [s(0, 2), s(1, 2)],
    if y then [s(0, 1), s(1, 2)] else [s(1, 2), s(0, 1)],
    if y then [s(1, 2), s(0, 1)] else [s(0, 1), s(1, 2)]],
    ![diagramOf 3 ![2, 4, 0, 5, 1, 3] (by decide) (by decide),
      diagramOf 3 ![3, 4, 5, 0, 1, 2] (by decide) (by decide),
      diagramOf 3 ![4, 3, 5, 1, 0, 2] (by decide) (by decide),
      diagramOf 3 ![5, 3, 4, 1, 2, 0] (by decide) (by decide)],
    isFourTerm_chord, fun t => ?_, ?_⟩
  · fin_cases t <;> funext p <;> cases x <;> cases y <;> cases z <;>
      (by_cases hp : p < 6
       · interval_cases p <;> decide
       · rw [closePair_of_le _ _ _ (le_trans (by decide) (not_lt.1 hp))]
         simp [diagramOf]; omega)
  · cases x <;> cases y <;> cases z <;> simp [horizontalFourTerm, List.countP_cons] <;> module

/-- Doubling the chord of `Θ` gives two circles. -/
theorem components_theta_doubled :
    (isolatedChords 1).resolutionComponents ⟨{0}, by decide⟩ = 2 := by decide

/-- Degenerate: deleting the chord of `Θ` leaves the circle. -/
theorem components_theta_deleted :
    (isolatedChords 1).resolutionComponents ⟨∅, by decide⟩ = 1 := by decide

/-- Doubling both chords of the crossed diagram gives one curve. -/
theorem components_crossed_doubled :
    crossed.resolutionComponents ⟨{0, 1}, by decide⟩ = 1 := by decide

/-- Degenerate: the circle without chords resolves to one circle. -/
theorem components_empty : empty.resolutionComponents ⟨∅, by decide⟩ = 1 := by decide

end ChordDiagramSymbolSanity
