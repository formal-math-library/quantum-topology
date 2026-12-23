/-
Tests for the handle slides of chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.OrderCount
import Canon.Lemmas.StrandChord.ChordSum
import Canon.Lemmas.StrandChord.ClosureFramedChord
import Canon.Lemmas.StrandChord.ClosuresChords
import Canon.Lemmas.StrandChord.ClosuresDegreeOne
import Canon.Lemmas.StrandChord.DegreeOne
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.Published2.ChordSlide

/-!
# Tests for the handle slides of chord diagrams

The terms of degree one of the Kontsevich integral of a framed link hold its linking matrix, so a
slide acts on the diagrams with one chord as on the entries of this matrix.  The determinant of the
linking matrix of a link with two components is invariant under the slide of one over the other, and
the framing of the component that is slid is not.
-/

noncomputable section

namespace Published2.ChordSlideSanity

open ChordDiagram StrandChord ChordSlide Diagram

variable (R : Type*) [CommRing R] {k : ℕ}

/-! ### Formulas for the terms -/

/-- The terms of a slide: the strand `c` is doubled and the strands are closed up. -/
theorem coe_slide (b c : Fin k) (x : CompletedChordAlgebra R (Fin k)) (d : ℕ) :
    (slide R b c x d : Space R k) =
      ChordAlgebra.closures R (fun s : Option (Fin k) => s.getD b)
        (fun i => if i = b then [some b, none] else [some i])
        (ChordAlgebra.pull R (fun s : Option (Fin k) => some (s.getD c))
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin k)) d x)) := by
  rw [← CompletedChordAlgebra.component_pull]
  rfl

/-- Invariance compares the slide with the series `y` of the closures of all strands. -/
theorem isInvariant_iff {M : Type*} (b c : Fin k) (F : Space.Completed R k → M) :
    IsInvariant b c F ↔ ∀ (x : CompletedChordAlgebra R (Fin k)) (y : Space.Completed R k),
      (∀ d, (y d : Space R k) = ChordAlgebra.closures R id (fun i => [i])
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin k)) d x)) →
          F (slide R b c x) = F y :=
  ⟨fun h x _ hy => (h x).trans (congrArg F (funext fun d => Subtype.ext (hy d)).symm),
    fun h x => h x _ fun _ => rfl⟩

/-! ### Slides of one chord -/

/-- The diagram on `k` circles with one chord, from the circle `i` to the circle `j`. -/
def circleChord (i j : Fin k) : Space R k :=
  Space.ofWords R fun c => List.replicate ((if i = c then 1 else 0) + if j = c then 1 else 0) 0

/-- The closure of a diagram with one chord has one chord, between the circles of its strands. -/
private theorem closures_chord {ι : Type} [DecidableEq ι] {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (a b : ι) :
    ChordAlgebra.closures R comp o (ChordAlgebra.of R ι (chord a b)) =
      circleChord R (comp a) (comp b) := by
  rcases eq_or_ne a b with rfl | h
  · have e := closuresClass_glue_turn R ho hnd (fun _ => false) (chord a a) (fun _ => 0) (by
      intro x hx y hy _
      rw [chords_chord_diag] at hx hy ⊢
      rw [chordPoints, Finset.mem_biUnion] at hx hy
      simp only [Finset.mem_singleton, exists_eq_left] at hx hy
      rw [chordsAt, chordsAt, Finset.filter_singleton, Finset.filter_singleton, if_pos, if_pos]
      · simpa using hy
      · simpa using hx)
    rw [ChordAlgebra.closures_of R fun s => (ho s _).2 rfl]
    rw [glue_eq_self fun _ _ => ⟨rfl, rfl⟩] at e
    rw [e, circleChord]
    congr 1
    funext c
    simp only [Bool.false_eq_true, if_false, strandLetters_chord_diag]
    have hl : ∀ l : List ι, (l.flatMap fun x => if x = a then
        [({s((a, 0), (a, 1))} : Finset (Sym2 (ι × ℕ))), {s((a, 0), (a, 1))}] else []).map
          (fun _ => 0) = List.replicate (l.count a + l.count a) 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [List.flatMap_cons, List.map_append, ih, List.count_cons]
        by_cases h : x = a
        · simp [h, List.replicate_succ, Nat.add_add_add_comm]
        · simp [h]
    rw [hl, (hnd c).count]
    simp only [ho]
  · exact ChordAlgebra.closures_of_chord R ho hnd h

/-- The circles of a slide run through the strands that lie on them. -/
private theorem mem_slideList {b : Fin k} (s : Option (Fin k)) (i : Fin k) :
    (s ∈ if i = b then [some b, none] else [some i]) ↔ s.getD b = i := by
  rcases s with _ | s <;> split_ifs with h
  · simp [h]
  · simpa using Ne.symm h
  · simp [h]
  · simp

/-- No strand is met twice. -/
private theorem nodup_slideList (b i : Fin k) :
    (if i = b then [some b, none] else [some i]).Nodup := by
  split_ifs <;> simp

/-- The closure after a slide of a diagram with one chord on the strands and the copy. -/
private theorem closures_slide_chord (b : Fin k) (s t : Option (Fin k)) :
    ChordAlgebra.closures R (fun s : Option (Fin k) => s.getD b)
        (fun i => if i = b then [some b, none] else [some i])
        (ChordAlgebra.of R (Option (Fin k)) (chord s t)) =
      circleChord R (s.getD b) (t.getD b) :=
  closures_chord R mem_slideList (nodup_slideList b) s t

/-- The strands over the strand `i` when `c` is doubled. -/
private theorem filter_getD (c i : Fin k) :
    (Finset.univ.filter fun s : Option (Fin k) => some (s.getD c) = some i) =
      if i = c then {none, some c} else {some i} := by
  ext s
  rcases s with _ | s <;> split_ifs with h <;> simp [h, eq_comm]

/-- The circles of a chord have no order. -/
private theorem circleChord_comm (i j : Fin k) : circleChord R i j = circleChord R j i := by
  simp only [circleChord, add_comm]

/-- The slide of one chord: each foot on the strand `c` goes to either copy. -/
private theorem closures_pull_chord (b c i j : Fin k) :
    ChordAlgebra.closures R (fun s : Option (Fin k) => s.getD b)
        (fun i => if i = b then [some b, none] else [some i])
        (ChordAlgebra.pull R (fun s : Option (Fin k) => some (s.getD c))
          (ChordAlgebra.of R (Fin k) (chord i j))) =
      ∑ s ∈ if i = c then {none, some c} else {some i},
        ∑ t ∈ if j = c then {none, some c} else {some j},
          circleChord R (s.getD b) (t.getD b) := by
  rcases eq_or_ne i j with rfl | h
  · rw [ChordAlgebra.pull_of_chord_self, filter_getD]
    simp only [map_sum, closures_slide_chord]
  · rw [ChordAlgebra.pull_of_chord R _ h, filter_getD, filter_getD]
    simp only [map_sum, closures_slide_chord]

/-- The term of degree one of the slide of a diagram with one chord. -/
private theorem slide_chord (b c i j : Fin k) :
    (slide R b c (CompletedChordAlgebra.ofDiagram R (chord i j)) 1 : Space R k) =
      ∑ s ∈ if i = c then {none, some c} else {some i},
        ∑ t ∈ if j = c then {none, some c} else {some j},
          circleChord R (s.getD b) (t.getD b) := by
  rw [coe_slide, CompletedChordAlgebra.component_ofDiagram, degree_chord, if_pos rfl,
    closures_pull_chord]

/-- A chord with both feet on `c`: the self-linking of `c` enters that of `b` once and the linking
number of `b` and `c` twice. -/
theorem slide_chord_self (b c : Fin k) :
    (slide R b c (CompletedChordAlgebra.ofDiagram R (chord c c)) 1 : Space R k) =
      circleChord R c c + 2 • circleChord R b c + circleChord R b b := by
  rw [slide_chord, if_pos rfl]
  simp only [Finset.sum_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true,
    Finset.sum_singleton, Option.getD_none, Option.getD_some]
  rw [circleChord_comm R c b]
  abel

/-- A chord from another strand to `c`: the linking number of the circle `i` with `c` enters that
with `b`. -/
theorem slide_chord_right (b : Fin k) {c i : Fin k} (h : i ≠ c) :
    (slide R b c (CompletedChordAlgebra.ofDiagram R (chord i c)) 1 : Space R k) =
      circleChord R i c + circleChord R i b := by
  rw [slide_chord, if_pos rfl, if_neg h]
  simp only [Finset.sum_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true,
    Finset.sum_singleton, Option.getD_none, Option.getD_some]
  abel

/-- A chord without foot on `c` stays as it is. -/
theorem slide_chord_of_ne (b : Fin k) {c i j : Fin k} (hi : i ≠ c) (hj : j ≠ c) :
    (slide R b c (CompletedChordAlgebra.ofDiagram R (chord i j)) 1 : Space R k) =
      circleChord R i j := by
  rw [slide_chord, if_neg hi, if_neg hj, Finset.sum_singleton, Finset.sum_singleton,
    Option.getD_some, Option.getD_some]

/-! ### Slides of two chords -/

/-- The closure of two chords between different strands, the chord `0` above the chord `1`. -/
private theorem closures_chord_mul_chord {ι : Type} [DecidableEq ι] {comp : ι → Fin k}
    {o : Fin k → List ι} (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup)
    {a b c d : ι} (h : a ≠ b) (h' : c ≠ d) :
    ChordAlgebra.closures R comp o
        (ChordAlgebra.of R ι (chord a b) * ChordAlgebra.of R ι (chord c d)) =
      Space.ofWords R fun i => (o i).flatMap fun x =>
        (if a = x ∨ b = x then [0] else []) ++ if c = x ∨ d = x then [1] else [] := by
  have e := ChordAlgebra.closures_glue_const_prod_chord R ho hnd [(0, a, b), (1, c, d)]
    (by simp [h, h']) (by simp) (fun n : ℕ => n) (fun _ _ _ _ h => h) false
  have hp : Function.Injective fun s : ι => (s, 0) := fun _ _ h => (Prod.mk.inj h).1
  rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one, ← map_mul, ChordAlgebra.glue_of R hp, glue_eq_self fun _ _ => ⟨rfl, rfl⟩,
    glueSign_eq_one fun _ _ => rfl, one_smul, map_mul] at e
  rw [e]
  congr 1
  funext i
  refine List.flatMap_congr fun x _ => ?_
  by_cases h1 : a = x ∨ b = x <;> by_cases h2 : c = x ∨ d = x <;> simp [h1, h2]

/-- **Two chords between the circles, one above the other.**  When all feet on `1` go to the copy,
they are met by the circle `0` in the order in which they stand, and the two chords cross. -/
theorem slide_chord_mul_chord :
    (slide R (0 : Fin 2) 1 (CompletedChordAlgebra.ofDiagram R (chord 0 1 * chord 0 1)) 2 :
        Space R 2) =
      Space.ofWords R ![[0, 1], [0, 1]] + Space.ofWords R ![[0, 1, 0], [1]] +
        Space.ofWords R ![[0, 1, 1], [0]] + Space.ofWords R ![[0, 1, 0, 1], []] := by
  have hP : ChordAlgebra.pull R (fun s : Option (Fin 2) => some (s.getD 1))
      (ChordAlgebra.of R (Fin 2) (chord 0 1)) =
        ChordAlgebra.of R _ (chord (some 0) none) +
          ChordAlgebra.of R _ (chord (some 0) (some 1)) := by
    rw [ChordAlgebra.pull_of_chord R _ (by decide), filter_getD, filter_getD, if_neg (by decide),
      if_pos rfl, Finset.sum_singleton, Finset.sum_pair (by decide)]
  have hdeg : (chord 0 1 * chord 0 1 : Diagram (Fin 2)).degree = 2 := by
    rw [degree_mul, degree_chord]
  rw [coe_slide, CompletedChordAlgebra.component_ofDiagram, hdeg, if_pos rfl, map_mul, map_mul, hP,
    add_mul, mul_add, mul_add]
  simp only [map_add]
  have hc := fun {a b c d : Option (Fin 2)} (h : a ≠ b) (h' : c ≠ d) =>
    closures_chord_mul_chord R (mem_slideList (b := (0 : Fin 2))) (nodup_slideList 0) h h'
  rw [hc (by decide) (by decide), hc (by decide) (by decide), hc (by decide) (by decide),
    hc (by decide) (by decide)]
  have h : ∀ w w' v v' x x' y y' : Fin 2 → List ℕ, w = w' → v = v' → x = x' → y = y' →
      Space.ofWords R w + Space.ofWords R v + (Space.ofWords R x + Space.ofWords R y) =
        Space.ofWords R y' + Space.ofWords R v' + Space.ofWords R x' + Space.ofWords R w' := by
    rintro w _ v _ x _ y _ rfl rfl rfl rfl
    abel
  exact h _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- Two crossing chords on the circle `0` differ from two chords that do not cross, so that the
order of the feet on the copy matters. -/
theorem ofWords_cross_ne [Nontrivial R] :
    Space.ofWords R (![[0, 1, 0, 1], []] : Fin 2 → List ℕ) ≠
      Space.ofWords R ![[0, 1, 1, 0], []] := by
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross R (0 : Fin 2)
  have hc : IsCode (![[0, 1, 0, 1], []] : Fin 2 → List ℕ) := by decide
  have hp : IsCode (![[0, 1, 1, 0], []] : Fin 2 → List ℕ) := by decide
  intro h
  have h1 := congrArg (fun x => ε (Space.toReduced R 2 x)) h
  simp only [Space.ofWords_of_isCode R hc, Space.ofWords_of_isCode R hp, Space.toReduced_of,
    hε] at h1
  rw [if_pos (by decide), if_neg (by decide)] at h1
  exact one_ne_zero h1

/-! ### Invariant maps -/

/-- The words of a diagram with one chord. -/
private theorem isCode_circleChord (i j : Fin k) : IsCode fun c =>
    List.replicate ((if i = c then 1 else 0) + if j = c then 1 else 0) 0 := by
  intro e x hx
  obtain rfl : x = 0 := List.eq_of_mem_replicate hx
  simp only [List.count_replicate_self]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

/-- The coefficient of the diagram with one chord on the circle `c`. -/
def selfTerm (c : Fin k) (x : Space.Completed R k) : R :=
  onlyOn R c (fun _ => (1 : R)) (x 1 : Space R k)

/-- On two circles, the coefficient of the diagram with one chord between them. -/
def crossTerm (x : Space.Completed R 2) : R :=
  Space.orderCount R 2 1 (x 1 : Space R 2) - selfTerm R 0 x - selfTerm R 1 x

private theorem onlyOn_circleChord (c i j : Fin k) :
    onlyOn R c (fun _ => (1 : R)) (circleChord R i j) = if i = c ∧ j = c then 1 else 0 := by
  rw [circleChord, onlyOn_ofWords R c _ (isCode_circleChord i j), onlyWords]
  refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
  · simp only [List.replicate_eq_nil_iff] at h
    constructor <;> by_contra hc <;> simpa using h _ hc
  · rintro ⟨rfl, rfl⟩ d hd
    simp [hd.symm]

private theorem orderCount_circleChord (i j : Fin k) :
    Space.orderCount R k 1 (circleChord R i j) = 1 := by
  refine Space.orderCount_ofWords R (isCode_circleChord i j) ?_
  rw [length_flat]
  simp [Finset.sum_add_distrib]

/-- The terms of degree zero do not change under slides. -/
theorem isInvariant_zero (b c : Fin k) :
    IsInvariant b c fun x : Space.Completed R k => (x 0 : Space R k) := by
  rw [isInvariant_iff]
  intro x y hy
  rw [hy, coe_slide]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (ChordAlgebra.degreePart_zero R (Fin k) ▸
    GradedCompletion.component_mem 0 x :
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin k)) 0 x ∈ Submodule.span R {1})
  rw [← hr, map_smul, map_one, map_smul, map_smul,
    ChordAlgebra.closures_one R mem_slideList (nodup_slideList b),
    ChordAlgebra.closures_one R (fun s i => by simp) fun i => List.nodup_singleton i]

/-- The terms of degree one of a series on two strands, closed up without and with the slide of the
circle `0` over the circle `1`. -/
private theorem exists_terms_one (x : CompletedChordAlgebra R (Fin 2)) : ∃ r : Fin 3 → R,
    ChordAlgebra.closures R id (fun i => [i])
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1 x) =
      r 0 • circleChord R 0 0 + r 1 • circleChord R 0 1 + r 2 • circleChord R 1 1 ∧
    (slide R (0 : Fin 2) 1 x 1 : Space R 2) =
      r 0 • circleChord R 0 0 + r 1 • (circleChord R 0 0 + circleChord R 0 1) + r 2 •
        (circleChord R 0 0 + circleChord R 0 1 + (circleChord R 1 0 + circleChord R 1 1)) := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
    (ChordAlgebra.degreePart_one_fin_two R ▸ GradedCompletion.component_mem 1 x)
  have hx : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1 x =
      r 0 • ChordAlgebra.of R (Fin 2) (chord 0 0) + r 1 • ChordAlgebra.of R (Fin 2) (chord 0 1) +
        r 2 • ChordAlgebra.of R (Fin 2) (chord 1 1) := by
    rw [← hr, Fin.sum_univ_three]
    rfl
  have hclose : ∀ i j : Fin 2, ChordAlgebra.closures R id (fun i => [i])
      (ChordAlgebra.of R (Fin 2) (chord i j)) = circleChord R i j :=
    closures_chord R (fun s i => by simp) fun i => List.nodup_singleton i
  have h00 := closures_pull_chord R (0 : Fin 2) 1 0 0
  have h01 := closures_pull_chord R (0 : Fin 2) 1 0 1
  have h11 := closures_pull_chord R (0 : Fin 2) 1 1 1
  rw [if_neg (by decide), Finset.sum_singleton, Finset.sum_singleton] at h00
  rw [if_neg (by decide), if_pos rfl, Finset.sum_singleton, Finset.sum_pair (by decide)] at h01
  rw [if_pos rfl, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)] at h11
  refine ⟨r, ?_, ?_⟩
  · simp only [hx, map_add, map_smul, hclose]
  · rw [coe_slide, hx]
    simp only [map_add, map_smul, h00, h01, h11]
    rfl

/-- **The determinant of the linking matrix** of a framed link with two components, read off the
term of degree one of its Kontsevich integral, is invariant under the slide of one component over
the other.  Up to sign it is the order of the first homology of the manifold got by surgery. -/
theorem isInvariant_determinant : IsInvariant (0 : Fin 2) 1 fun x : Space.Completed R 2 =>
    4 * selfTerm R 0 x * selfTerm R 1 x - crossTerm R x ^ 2 := by
  rw [isInvariant_iff]
  intro x y hy
  obtain ⟨r, h, h'⟩ := exists_terms_one R x
  simp only [selfTerm, crossTerm, hy, h, h', map_add, map_smul, onlyOn_circleChord,
    orderCount_circleChord]
  simp
  ring

/-- The framing of the component over which the other one is slid is invariant. -/
theorem isInvariant_onlyOn : IsInvariant (0 : Fin 2) 1 fun x : Space.Completed ℤ 2 =>
    onlyOn ℤ 1 (fun _ => (1 : ℤ)) (x 1 : Space ℤ 2) := by
  rw [isInvariant_iff]
  intro x y hy
  obtain ⟨r, h, h'⟩ := exists_terms_one ℤ x
  simp only [hy, h, h', map_add, map_smul, onlyOn_circleChord]
  simp

/-- The framing of the component that is slid is not invariant: the framing of the other component
is added to it. -/
theorem not_isInvariant_onlyOn : ¬ IsInvariant (0 : Fin 2) 1 fun x : Space.Completed ℤ 2 =>
    onlyOn ℤ 0 (fun _ => (1 : ℤ)) (x 1 : Space ℤ 2) := by
  intro h
  have h1 : onlyOn ℤ 0 (fun _ => (1 : ℤ)) (slide ℤ (0 : Fin 2) 1
        (CompletedChordAlgebra.ofDiagram ℤ (chord 1 1)) 1 : Space ℤ 2) =
      onlyOn ℤ 0 (fun _ => (1 : ℤ)) (ChordAlgebra.closures ℤ id (fun i => [i])
        (GradedCompletion.component (ChordAlgebra.degreePart ℤ (Fin 2)) 1
          (CompletedChordAlgebra.ofDiagram ℤ (chord 1 1)))) := h _
  rw [slide_chord_self, CompletedChordAlgebra.component_ofDiagram, degree_chord, if_pos rfl,
    closures_chord ℤ (fun s i => by simp) fun i => List.nodup_singleton i] at h1
  simp only [map_add, map_nsmul, onlyOn_circleChord] at h1
  simp at h1

/-- The linking number of the two components enters the framing of the component that is slid: a
chord between them gives a chord with both feet on that component. -/
theorem onlyOn_slide_chord : onlyOn ℤ (0 : Fin 2) (fun _ => (1 : ℤ))
    (slide ℤ (0 : Fin 2) 1 (CompletedChordAlgebra.ofDiagram ℤ (chord 0 1)) 1 : Space ℤ 2) = 1 := by
  rw [slide_chord_right ℤ 0 (by decide), map_add, onlyOn_circleChord, onlyOn_circleChord]
  decide

end Published2.ChordSlideSanity

end
