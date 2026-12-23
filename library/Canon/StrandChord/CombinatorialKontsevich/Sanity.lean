/-
Tests of the combinatorial Kontsevich integral.
-/
import Canon.StrandChord.CombinatorialKontsevich
import Canon.Tangle.IsElementary
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.HorizontalKZ
import Canon.Lemmas.StrandChord.MonomialFamily
import Canon.Lemmas.StrandChord.ReverseStrands
import Canon.Lemmas.StrandChord.ClosuresChords
import Canon.Lemmas.StrandChord.ClosuresCap
import Canon.Lemmas.StrandChord.MonomialAssociatorTerms
import Canon.Lemmas.StrandChord.CrossingAssociator
import Canon.Lemmas.KZAssociator.Values
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.DegreeSmall

/-!
# Tests of the combinatorial Kontsevich integral
-/

namespace StrandChord

namespace CombinatorialKontsevichSanity

open ElementaryFactor combinatorialKontsevich

/-! ### The elementary tangles -/

/-- There are eight elementary oriented tangles. -/
theorem card_elementaryFactor : Nat.card ElementaryFactor = 8 := by
  let e : ElementaryFactor ≃ Fin 4 × Bool :=
    { toFun := fun g => match g with
        | strand b => (0, b) | cross b => (1, b) | cap b => (2, b) | cup b => (3, b)
      invFun := fun x => match x with
        | (0, b) => strand b | (1, b) => cross b | (2, b) => cap b | (3, b) => cup b
      left_inv := fun g => by cases g <;> rfl
      right_inv := fun x => by
        obtain ⟨i, b⟩ := x
        fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]

/-- The tangle that an elementary factor stands for, with the number of its arcs. -/
noncomputable def picture : ElementaryFactor → Σ a : ℕ, TangleB a 0
  | strand up => ⟨1, TangleB.strands [!up]⟩
  | cross positive => ⟨2, TangleB.crossing positive true true⟩
  | cap rightward => ⟨1, TangleB.cap rightward⟩
  | cup rightward => ⟨1, TangleB.cup rightward⟩

/-- The eight factors stand for elementary oriented tangles. -/
theorem isElementary_picture (g : ElementaryFactor) :
    TangleB.IsElementary true (picture g).2 := by
  cases g with
  | strand up => exact .strand (!up) (TangleB.IsotopicB.refl _)
  | cross positive =>
    exact .cross positive true true (fun _ => ⟨rfl, rfl⟩) (TangleB.IsotopicB.refl _)
  | cap rightward => exact .max rightward (TangleB.IsotopicB.refl _)
  | cup rightward => exact .min rightward (TangleB.IsotopicB.refl _)

/-- The elementary oriented tangles are the tangles equivalent to the picture of one of the
eight factors. -/
theorem isElementary_iff_exists_picture {a : ℕ} (T : TangleB a 0) :
    TangleB.IsElementary true T ↔
      ∃ g : ElementaryFactor, ∃ h : (picture g).1 = a, T.IsotopicB (h ▸ (picture g).2) := by
  constructor
  · intro hT
    cases hT with
    | strand down h =>
      refine ⟨strand (!down), rfl, ?_⟩
      show TangleB.IsotopicB _ (TangleB.strands [!!down])
      rw [Bool.not_not]
      exact h
    | cross pos up₀ up₁ hup h =>
      obtain ⟨rfl, rfl⟩ := hup rfl
      exact ⟨cross pos, rfl, h⟩
    | max rightward h => exact ⟨cap rightward, rfl, h⟩
    | min rightward h => exact ⟨cup rightward, rfl, h⟩
  · rintro ⟨g, rfl, h⟩
    cases g with
    | strand up => exact .strand (!up) h
    | cross positive => exact .cross positive true true (fun _ => ⟨rfl, rfl⟩) h
    | cap rightward => exact .max rightward h
    | cup rightward => exact .min rightward h

/-- The words on the two lines of the geometric crossing with both strands upwards are the
directions of the factor `cross`: a letter of a word is `true` where the strand points downwards. -/
theorem crossing_words (positive : Bool) :
    (TangleB.crossing positive true true).botWord = (cross positive).bottomDirs.map (!·) ∧
      (TangleB.crossing positive true true).topWord = (cross positive).topDirs.map (!·) := by
  rw [TangleB.crossing_botWord, TangleB.crossing_topWord]
  exact ⟨rfl, rfl⟩

/-- The directions of a factor at its end points are those of the geometric tangle that it
stands for. -/
theorem picture_words (g : ElementaryFactor) :
    (picture g).2.botWord = g.bottomDirs.map (!·) ∧ (picture g).2.topWord = g.topDirs.map (!·) := by
  cases g with
  | strand up => exact ⟨TangleB.strands_botWord _, TangleB.strands_topWord _⟩
  | cross positive => exact crossing_words positive
  | cap rightward =>
    refine ⟨(TangleB.cap_botWord rightward).trans ?_, TangleB.cap_topWord rightward⟩
    cases rightward <;> rfl
  | cup rightward =>
    refine ⟨TangleB.cup_botWord rightward, (TangleB.cup_topWord rightward).trans ?_⟩
    cases rightward <;> rfl

/-- The elementary tangles, listed. -/
def allFactors : Finset ElementaryFactor :=
  {strand true, strand false, cross true, cross false, cap true, cap false, cup true, cup false}

/-- Every elementary tangle is in the list. -/
theorem mem_allFactors (g : ElementaryFactor) : g ∈ allFactors := by
  rcases g with b | b | b | b <;> cases b <;> decide

/-- No elementary tangle has more than two end points on its upper line or on its lower line,
and the number of all its end points is even. -/
theorem length_dirs_le (g : ElementaryFactor) :
    g.topDirs.length ≤ 2 ∧ g.bottomDirs.length ≤ 2 ∧
      (g.topDirs.length + g.bottomDirs.length) % 2 = 0 := by
  have key : ∀ g ∈ allFactors, g.topDirs.length ≤ 2 ∧ g.bottomDirs.length ≤ 2 ∧
      (g.topDirs.length + g.bottomDirs.length) % 2 = 0 := by decide
  exact key g (mem_allFactors g)

/-- The link enters an elementary tangle at an end point: from below at a lower end point
where the strand points upwards, from above at an upper end point where it points downwards. -/
def enters (g : ElementaryFactor) : ℕ ⊕ ℕ → Bool
  | .inl p => !g.topDirs.getD p true
  | .inr p => g.bottomDirs.getD p false

/-- The end points of an elementary tangle: `Sum.inl p` for its upper end point number `p`, and
`Sum.inr p` for its lower end point number `p`. -/
def isEnd (g : ElementaryFactor) : ℕ ⊕ ℕ → Bool
  | .inl p => decide (p < g.topDirs.length)
  | .inr p => decide (p < g.bottomDirs.length)

/-- An end point of an elementary tangle has the number `0` or `1`. -/
theorem lt_two_of_isEnd {g : ElementaryFactor} {e : ℕ ⊕ ℕ} (he : isEnd g e = true) :
    ∃ p < 2, e = .inl p ∨ e = .inr p := by
  rcases e with p | p
  · exact ⟨p, lt_of_lt_of_le (of_decide_eq_true he) (length_dirs_le g).1, Or.inl rfl⟩
  · exact ⟨p, lt_of_lt_of_le (of_decide_eq_true he) (length_dirs_le g).2.1, Or.inr rfl⟩

/-- The arc through an end point of an elementary tangle ends at another end point of it, and
the arc through that one leads back. -/
theorem arc_arc (g : ElementaryFactor) {e : ℕ ⊕ ℕ} (he : isEnd g e = true) :
    isEnd g (g.arc e) = true ∧ g.arc e ≠ e ∧ g.arc (g.arc e) = e := by
  have key : ∀ g ∈ allFactors, ∀ p < 2, ∀ e ∈ [Sum.inl p, Sum.inr p], isEnd g e = true →
      isEnd g (g.arc e) = true ∧ g.arc e ≠ e ∧ g.arc (g.arc e) = e := by decide
  obtain ⟨p, hp, h⟩ := lt_two_of_isEnd he
  exact key g (mem_allFactors g) p hp e (by rcases h with rfl | rfl <;> simp) he

/-- An arc that the link enters at one end is left at the other end. -/
theorem enters_arc (g : ElementaryFactor) {e : ℕ ⊕ ℕ} (he : isEnd g e = true) :
    enters g (g.arc e) = !enters g e := by
  have key : ∀ g ∈ allFactors, ∀ p < 2, ∀ e ∈ [Sum.inl p, Sum.inr p], isEnd g e = true →
      enters g (g.arc e) = !enters g e := by decide
  obtain ⟨p, hp, h⟩ := lt_two_of_isEnd he
  exact key g (mem_allFactors g) p hp e (by rcases h with rfl | rfl <;> simp) he

/-- The link enters a cap directed from left to right at its left end, and a cup directed from
left to right at its left end too. -/
theorem enters_cap_cup :
    enters (cap true) (.inr 0) = true ∧ enters (cap false) (.inr 1) = true ∧
      enters (cup true) (.inl 0) = true ∧ enters (cup false) (.inl 1) = true := by
  decide

/-- The strands of a crossing exchange the two places. -/
theorem arc_cross (positive : Bool) :
    (cross positive).arc (.inr 0) = .inl 1 ∧ (cross positive).arc (.inr 1) = .inl 0 := by
  cases positive <;> decide

/-! ### Slices -/

/-- The slice `id ⊗ (X₊ ⊗ min)` of the source's example of a bracketed tensor product. -/
def exampleSlice : BracketedSlice :=
  NonAssocWord.of (strand true) * (NonAssocWord.of (cross true) * NonAssocWord.of (cup true))

/-- The elementary tangles of the example, from left to right. -/
theorem factors_exampleSlice : exampleSlice.factors = [strand true, cross true, cup true] := by
  decide

/-- The upper end points of the example form the word `x((xx)(xx))` of the source. -/
theorem topWord_exampleSlice :
    exampleSlice.topWord = NonAssocWord.of () *
      ((NonAssocWord.of () * NonAssocWord.of ()) * (NonAssocWord.of () * NonAssocWord.of ())) :=
  rfl

/-- The lower end points of the example form the word `x(xx)` of the source. -/
theorem bottomWord_exampleSlice :
    exampleSlice.bottomWord = NonAssocWord.of () * (NonAssocWord.of () * NonAssocWord.of ()) :=
  rfl

/-- The directions at the end points of the example: the cup, directed from left to right, goes
down at its left end. -/
theorem dirs_exampleSlice :
    exampleSlice.topDirs = [true, true, true, false, true] ∧
      exampleSlice.bottomDirs = [true, true, true] := by
  decide

/-- The arcs of the example: the strand, the two strands of the crossing, which exchange their
places, and the cup. -/
theorem arcEnd_exampleSlice :
    (List.range 5).map (fun p => arcEnd exampleSlice.factors (.inl p)) =
        [.inr 0, .inr 2, .inr 1, .inl 4, .inl 3] ∧
      (List.range 3).map (fun p => arcEnd exampleSlice.factors (.inr p)) =
        [.inl 0, .inl 2, .inl 1] := by
  decide

/-- The other bracketing `(id ⊗ X₊) ⊗ min` of the example is another slice, with the same
elementary tangles and another word of upper end points, `(x(xx))(xx)`. -/
theorem exampleSlice_ne :
    (NonAssocWord.of (strand true) * NonAssocWord.of (cross true)) * NonAssocWord.of (cup true) ≠
        exampleSlice ∧
      BracketedSlice.factors ((NonAssocWord.of (strand true) * NonAssocWord.of (cross true)) *
        NonAssocWord.of (cup true)) = exampleSlice.factors ∧
      BracketedSlice.topWord ((NonAssocWord.of (strand true) * NonAssocWord.of (cross true)) *
        NonAssocWord.of (cup true)) =
          (NonAssocWord.of () * (NonAssocWord.of () * NonAssocWord.of ())) *
            (NonAssocWord.of () * NonAssocWord.of ()) := by
  refine ⟨?_, by decide, rfl⟩
  intro h
  have h' : (some (FreeMagma.mul (FreeMagma.mul (.of (strand true)) (.of (cross true)))
      (.of (cup true))) : Option (FreeMagma ElementaryFactor)) =
      some (FreeMagma.mul (.of (strand true)) (FreeMagma.mul (.of (cross true))
        (.of (cup true)))) := h
  injection h' with h'
  injection h' with h₁ h₂
  exact absurd h₁ (by intro h₃; injection h₃)

/-- The elementary tangles of a tensor product of two slices are those of the two slices. -/
theorem factors_mul (S T : BracketedSlice) : (S * T).factors = S.factors ++ T.factors := by
  simp only [BracketedSlice.factors, map_mul]
  rfl

/-- The empty slice has no elementary tangle and no end point. -/
theorem factors_one :
    (1 : BracketedSlice).factors = [] ∧ (1 : BracketedSlice).topDirs = [] ∧
      (1 : BracketedSlice).bottomDirs = [] ∧ BracketedSlice.topWord 1 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- A slice of one elementary tangle. -/
theorem factors_of (g : ElementaryFactor) :
    BracketedSlice.factors (NonAssocWord.of g) = [g] ∧
      BracketedSlice.topDirs (NonAssocWord.of g) = g.topDirs ∧
      BracketedSlice.bottomDirs (NonAssocWord.of g) = g.bottomDirs := by
  refine ⟨rfl, ?_, ?_⟩
  · show List.flatMap _ [g] = _
    simp
  · show List.flatMap _ [g] = _
    simp

/-- The words of a slice have one letter for each end point: as many letters as the slice has
upper end points, respectively lower end points. -/
theorem length_topWord (T : BracketedSlice) :
    (BracketedSlice.topWord T).length = T.topDirs.length ∧
      (BracketedSlice.bottomWord T).length = T.bottomDirs.length := by
  have mul : ∀ u v : NonAssocWord Unit, (u * v).length = u.length + v.length := by
    intro u v
    refine WithOne.cases_on u ?_ fun a => ?_
    · rw [one_mul]
      exact (Nat.zero_add _).symm
    · refine WithOne.cases_on v ?_ fun b => ?_
      · rw [mul_one]
        rfl
      · rfl
  have dirs : ∀ S T : BracketedSlice, (S * T).topDirs = S.topDirs ++ T.topDirs ∧
      (S * T).bottomDirs = S.bottomDirs ++ T.bottomDirs := by
    intro S T
    unfold BracketedSlice.topDirs BracketedSlice.bottomDirs
    rw [factors_mul, List.flatMap_append, List.flatMap_append]
    exact ⟨rfl, rfl⟩
  refine WithOne.cases_on T ⟨rfl, rfl⟩ fun m => ?_
  induction m using FreeMagma.recOnMul with
  | ih1 g => rcases g with b | b | b | b <;> exact ⟨rfl, rfl⟩
  | ih2 a b iha ihb =>
    rw [WithOne.coe_mul, map_mul, map_mul, mul, mul, (dirs _ _).1, (dirs _ _).2,
      List.length_append, List.length_append, iha.1, iha.2, ihb.1, ihb.2]
    exact ⟨rfl, rfl⟩

/-! ### Presentations of links -/

/-- Whether slices and walks present a link is decided by checking the conditions. -/
abbrev decidableIsPresentation (P : List BracketedSlice) {k : ℕ} (walk : Fin k → List (ℕ × ℕ)) :
    Decidable (IsPresentation P walk) := by
  unfold IsPresentation
  infer_instance

attribute [local instance] decidableIsPresentation

/-- The unknot, cut into a cap and a cup. -/
def unknot : List BracketedSlice := [NonAssocWord.of (cap true), NonAssocWord.of (cup false)]

/-- The hump: an unknot with two maxima and two minima. -/
def hump : List BracketedSlice :=
  [NonAssocWord.of (cap true),
   NonAssocWord.of (strand true) * (NonAssocWord.of (strand false) * NonAssocWord.of (cap true)),
   NonAssocWord.of (strand true) * (NonAssocWord.of (cup true) * NonAssocWord.of (strand false)),
   NonAssocWord.of (cup false)]

/-- The walk of the hump. -/
def humpWalk : Fin 1 → List (ℕ × ℕ) :=
  ![[(2, 0), (1, 0), (0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 1)]]

/-- The slice `(X₋ ⊗ id*) ⊗ id*` of the source's left trefoil. -/
def crossSlice : BracketedSlice :=
  (NonAssocWord.of (cross false) * NonAssocWord.of (strand false)) * NonAssocWord.of (strand false)

/-- The left trefoil of the source's example of computation, with its brackets. -/
def trefoil : List BracketedSlice :=
  [NonAssocWord.of (cap true),
   (NonAssocWord.of (strand true) * NonAssocWord.of (cap true)) * NonAssocWord.of (strand false),
   crossSlice, crossSlice, crossSlice,
   (NonAssocWord.of (strand true) * NonAssocWord.of (cup false)) * NonAssocWord.of (strand false),
   NonAssocWord.of (cup false)]

/-- The walk of the left trefoil. -/
def trefoilWalk : Fin 1 → List (ℕ × ℕ) :=
  ![[(4, 0), (3, 1), (2, 0), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2), (4, 1), (3, 0), (2, 1),
    (1, 0), (0, 0), (0, 1), (1, 3), (2, 3), (3, 3), (4, 3), (5, 1), (5, 0)]]

/-- The Hopf link: two circles that cross twice. -/
def hopf : List BracketedSlice :=
  [NonAssocWord.of (cap true),
   (NonAssocWord.of (strand true) * NonAssocWord.of (cap true)) * NonAssocWord.of (strand false),
   (NonAssocWord.of (cross true) * NonAssocWord.of (strand false)) * NonAssocWord.of (strand false),
   (NonAssocWord.of (cross true) * NonAssocWord.of (strand false)) * NonAssocWord.of (strand false),
   (NonAssocWord.of (strand true) * NonAssocWord.of (cup false)) * NonAssocWord.of (strand false),
   NonAssocWord.of (cup false)]

/-- The walks of the two components of the Hopf link. -/
def hopfWalk : Fin 2 → List (ℕ × ℕ) :=
  ![[(3, 0), (2, 1), (1, 0), (0, 0), (0, 1), (1, 3), (2, 3), (3, 3), (4, 1), (4, 0)],
    [(3, 1), (2, 0), (1, 1), (1, 2), (2, 2), (3, 2)]]

/-- The unknot is presented by its two slices and the walk through its two strands. -/
theorem isPresentation_unknot : IsPresentation unknot ![[(0, 0), (0, 1)]] := by decide

/-- The walk may start at any of its strands. -/
theorem isPresentation_unknot_rotate : IsPresentation unknot ![[(0, 1), (0, 0)]] := by decide

/-- The two strands of the unknot lie on one component, not on two. -/
theorem not_isPresentation_unknot_two : ¬ IsPresentation unknot ![[(0, 0)], [(0, 1)]] := by
  decide

/-- A walk of the unknot passes once through each strand. -/
theorem not_isPresentation_unknot_twice :
    ¬ IsPresentation unknot ![[(0, 0), (0, 1), (0, 0), (0, 1)]] ∧
      ¬ IsPresentation unknot ![[(0, 0)]] := by
  decide

/-- The unknot with the opposite direction is presented by the caps and cups with the opposite
directions; the directions of the slices must agree. -/
theorem isPresentation_unknot_reverse :
    IsPresentation [NonAssocWord.of (cap false), NonAssocWord.of (cup true)]
        ![[(0, 1), (0, 0)]] ∧
      ¬ IsPresentation [NonAssocWord.of (cap true), NonAssocWord.of (cup true)]
        ![[(0, 0), (0, 1)]] := by
  decide

/-- A cap alone is not a link, and neither is a list without slices. -/
theorem not_isPresentation_cap :
    ¬ IsPresentation [NonAssocWord.of (cap true)] ![[(0, 0), (0, 1)]] ∧
      ¬ IsPresentation [] (![] : Fin 0 → List (ℕ × ℕ)) := by
  decide

/-- The empty link is presented by one empty slice. -/
theorem isPresentation_empty : IsPresentation [1] (![] : Fin 0 → List (ℕ × ℕ)) := by decide

/-- The hump is presented by its four slices and its walk. -/
theorem isPresentation_hump : IsPresentation hump humpWalk := by decide

/-- The walk of the hump runs in the direction of the link: the reversed walk is not one. -/
theorem not_isPresentation_hump_reverse :
    ¬ IsPresentation hump (fun c => (humpWalk c).reverse) := by
  decide

set_option maxRecDepth 4000 in
/-- The left trefoil of the source is presented by its seven slices and its walk. -/
theorem isPresentation_trefoil : IsPresentation trefoil trefoilWalk := by decide

set_option maxRecDepth 4000 in
/-- The Hopf link is presented by its six slices and the walks of its two components. -/
theorem isPresentation_hopf : IsPresentation hopf hopfWalk := by decide

/-- The link runs from the left end of the cap of the unknot to its right end and back through
the cup. -/
theorem next_unknot : next unknot (0, 0) = (0, 1) ∧ next unknot (0, 1) = (0, 0) := by decide

/-- In the hump, the link goes up the strand `(1, 0)` to the cap and down the strand `(1, 1)`
to the cup of the third slice. -/
theorem next_hump :
    next hump (1, 0) = (0, 0) ∧ next hump (0, 1) = (1, 1) ∧ next hump (1, 1) = (1, 2) ∧
      next hump (2, 1) = (2, 0) := by
  decide

/-! ### The values of the elementary tangles -/

/-- A vertical strand, a cap and a cup have the value without chords. -/
theorem factorValue_eq_one (m a : ℕ) (b : Bool) :
    factorValue m (strand b) a = 1 ∧ factorValue m (cap b) a = 1 ∧
      factorValue m (cup b) a = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The crossing `X₊` has the value `1 + u / 2 + ⋯` and the crossing `X₋` the value
`1 - u / 2 + ⋯`, for the chord `u` joining the two strands `a` and `a + 1` of the crossing. -/
theorem component_factorValue_cross {m a : ℕ} (h : a + 1 < m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0
        (factorValue m (cross true) a) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 1
        (factorValue m (cross true) a) =
          (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Fin m) (Diagram.chord ⟨a, by omega⟩ ⟨a + 1, h⟩) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0
        (factorValue m (cross false) a) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 1
        (factorValue m (cross false) a) =
          -((2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Fin m) (Diagram.chord ⟨a, by omega⟩ ⟨a + 1, h⟩)) := by
  have h2 : algebraMap ℚ ℂ 2⁻¹ = (2⁻¹ : ℂ) := by simp
  have ep : factorValue m (cross true) a =
      (CompletedChordAlgebra.rMatrix ℂ (⟨a, by omega⟩ : Fin m) ⟨a + 1, h⟩).val := by
    simp only [factorValue, h, ↓reduceDIte, ↓reduceIte]
  have en : factorValue m (cross false) a =
      GradedCompletion.exp (-CompletedChordAlgebra.halfChord ℂ (⟨a, by omega⟩ : Fin m)
        ⟨a + 1, h⟩) := by
    simp only [factorValue, h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ep, CompletedChordAlgebra.component_zero_rMatrix]
  · rw [ep, CompletedChordAlgebra.component_one_rMatrix, h2]
  · rw [en, GradedCompletion.component_zero_exp]
  · rw [en, GradedCompletion.component_one_exp, map_neg,
      CompletedChordAlgebra.component_halfChord, if_pos rfl, h2]

/-- The values of the two crossings of one pair of strands are inverse to each other. -/
theorem factorValue_cross_mul (m a : ℕ) :
    factorValue m (cross true) a * factorValue m (cross false) a = 1 := by
  by_cases h : a + 1 < m
  · simp only [factorValue, h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    exact Units.mul_inv _
  · simp only [factorValue, h, ↓reduceDIte, mul_one]

/-- The two crossings have different values. -/
theorem factorValue_cross_ne :
    factorValue 2 (cross true) 0 ≠ factorValue 2 (cross false) 0 := by
  intro e
  have h := (component_factorValue_cross (m := 2) (a := 0) (by decide)).2.1
  rw [e, (component_factorValue_cross (m := 2) (a := 0) (by decide)).2.2.2] at h
  have h2 : (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Fin 2) (Diagram.chord 0 1) = 0 := by
    have := congrArg (fun y => (2⁻¹ : ℂ) • y) (eq_neg_iff_add_eq_zero.mp h.symm)
    simpa [← two_smul ℂ, smul_smul] using this
  rcases smul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact ChordAlgebra.of_ne_zero ℂ (ι := Fin 2) (Diagram.chord 0 1) h3

/-- The crossing `X₋` is in the list: an elementary tangle with two end points on each line,
all directed upwards, whose value is the inverse of `exp(u / 2)`, the value of `X₊`. -/
theorem exists_factorValue_mul_rMatrix :
    ∃ g : ElementaryFactor, g.topDirs = [true, true] ∧ g.bottomDirs = [true, true] ∧
      factorValue 2 g 0 * (CompletedChordAlgebra.rMatrix ℂ (0 : Fin 2) 1).val = 1 := by
  refine ⟨cross false, rfl, rfl, ?_⟩
  simp only [factorValue, Nat.reduceAdd, Nat.lt_add_one, ↓reduceDIte, Bool.false_eq_true,
    ↓reduceIte]
  exact Units.inv_mul _

/-- No two elementary tangles of the list stand for the same oriented tangle: an elementary
tangle is determined by the directions at its end points and its value. -/
theorem eq_of_factorValue_eq {g g' : ElementaryFactor} (ht : g.topDirs = g'.topDirs)
    (hb : g.bottomDirs = g'.bottomDirs) (hv : factorValue 2 g 0 = factorValue 2 g' 0) :
    g = g' := by
  have key : ∀ g ∈ allFactors, ∀ g' ∈ allFactors, g.topDirs = g'.topDirs →
      g.bottomDirs = g'.bottomDirs →
        g = g' ∨ (g = cross true ∧ g' = cross false) ∨ (g = cross false ∧ g' = cross true) := by
    decide
  rcases key g (mem_allFactors g) g' (mem_allFactors g') ht hb with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact absurd hv factorValue_cross_ne
  · exact absurd hv.symm factorValue_cross_ne

/-- In a tensor product, each elementary tangle is drawn on the strands through its own upper
end points: a strand takes one strand, a crossing and a cup take two, a cap takes none. -/
theorem tensorValue_cons (m a : ℕ) (b : Bool) (l : List ElementaryFactor) :
    tensorValue m (strand b :: l) a = tensorValue m l (a + 1) ∧
      tensorValue m (cap b :: l) a = tensorValue m l a ∧
      tensorValue m (cup b :: l) a = tensorValue m l (a + 2) ∧
      tensorValue m (cross b :: l) a = factorValue m (cross b) a * tensorValue m l (a + 2) := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · exact one_mul _
  · exact one_mul _
  · exact one_mul _

/-- A tensor product without crossings has the value without chords. -/
theorem tensorValue_eq_one (m : ℕ) (l : List ElementaryFactor)
    (hl : ∀ g ∈ l, ∀ b, g ≠ cross b) (a : ℕ) : tensorValue m l a = 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons g l ih =>
    have hg : factorValue m g a = 1 := by
      cases g with
      | cross b => exact absurd rfl (hl _ List.mem_cons_self b)
      | _ => rfl
    show factorValue m g a * tensorValue m l _ = 1
    rw [hg, one_mul, ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')]

/-- The value of `id ⊗ (X₊ ⊗ min)`, the source's example of a slice: the crossing is drawn on
the second and the third of its five upper end points. -/
theorem tensorValue_exampleSlice :
    tensorValue 5 exampleSlice.factors 0 = factorValue 5 (cross true) 1 := by
  rw [factors_exampleSlice, (tensorValue_cons 5 0 true _).1, (tensorValue_cons 5 1 true _).2.2.2,
    tensorValue_eq_one 5 [cup true] (by decide), mul_one]

/-- After a cap, which has no upper end point, the next crossing is drawn on the first two
strands. -/
theorem tensorValue_cap_cross :
    tensorValue 2 [cap true, cross true] 0 = factorValue 2 (cross true) 0 := by
  rw [(tensorValue_cons 2 0 true _).2.1, (tensorValue_cons 2 0 true _).2.2.2]
  exact mul_one _

/-- The braid generator `σ₂ ∈ B₃`, the source's example of a simple tangle: the slice `id ⊗ X₊`,
with one strand to the left of the crossing and none to its right.  Its three upper and three
lower end points go up, the first strand goes straight up, the second and the third exchange
their places, and its value is that of the crossing on the second and the third strand. -/
theorem braidGenerator_two_three :
    BracketedSlice.factors (NonAssocWord.of (strand true) * NonAssocWord.of (cross true)) =
        [strand true, cross true] ∧
      BracketedSlice.topDirs (NonAssocWord.of (strand true) * NonAssocWord.of (cross true)) =
        [true, true, true] ∧
      BracketedSlice.bottomDirs (NonAssocWord.of (strand true) * NonAssocWord.of (cross true)) =
        [true, true, true] ∧
      (List.range 3).map (fun p => arcEnd [strand true, cross true] (.inr p)) =
        [.inl 0, .inl 2, .inl 1] ∧
      tensorValue 3 [strand true, cross true] 0 = factorValue 3 (cross true) 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [(tensorValue_cons 3 0 true _).1, (tensorValue_cons 3 1 true _).2.2.2]
  exact mul_one _

/-- Vertical strands to the left of a slice move it to the right, by one strand each. -/
theorem tensorValue_replicate_strand_append (m a : ℕ) (l : List ElementaryFactor) (c : ℕ) :
    tensorValue m (List.replicate a (strand true) ++ l) c = tensorValue m l (c + a) := by
  induction a generalizing c with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, (tensorValue_cons m c true _).1, ih]
    congr 1
    omega

/-- The braid generator `σ_i ∈ B_n` of the source, the slice
`id^{⊗(i-1)} ⊗ X₊ ⊗ id^{⊗(n-i-1)}` with `a = i - 1` strands to the left of the crossing and
`b = n - i - 1` to its right: all the `n = a + 2 + b` upper end points go up, and the value is
that of the crossing on the strands `a` and `a + 1`.  The slice with `X₋` in place of `X₊` has
the inverse value. -/
theorem tensorValue_braidGenerator (a b : ℕ) :
    (List.replicate a (strand true) ++ cross true :: List.replicate b (strand true)).flatMap
        ElementaryFactor.topDirs = List.replicate (a + 2 + b) true ∧
      tensorValue (a + 2 + b)
          (List.replicate a (strand true) ++ cross true :: List.replicate b (strand true)) 0 =
        factorValue (a + 2 + b) (cross true) a ∧
      tensorValue (a + 2 + b)
          (List.replicate a (strand true) ++ cross true :: List.replicate b (strand true)) 0 *
        tensorValue (a + 2 + b)
          (List.replicate a (strand true) ++ cross false :: List.replicate b (strand true)) 0 =
        1 := by
  have hone : ∀ c, tensorValue (a + 2 + b) (List.replicate b (strand true)) c = 1 := fun c =>
    tensorValue_eq_one _ _ (fun g hg p => by
      rw [List.eq_of_mem_replicate hg]
      exact fun h => ElementaryFactor.noConfusion h) c
  have hval : ∀ p, tensorValue (a + 2 + b)
      (List.replicate a (strand true) ++ cross p :: List.replicate b (strand true)) 0 =
        factorValue (a + 2 + b) (cross p) a := fun p => by
    rw [tensorValue_replicate_strand_append, (tensorValue_cons _ _ p _).2.2.2, hone, mul_one,
      zero_add]
  refine ⟨?_, hval true, ?_⟩
  · simp [List.flatMap_append, List.flatMap_replicate, ElementaryFactor.topDirs,
      List.replicate_add]
  · rw [hval true, hval false]
    exact factorValue_cross_mul _ a

/-! ### The associator elements of the words of end points -/

/-- The letter `x` of the words of end points. -/
def x : NonAssocWord Unit := NonAssocWord.of ()

/-- The associator elements form the family with the properties that fix them. -/
theorem assoc_isFamily : monomialAssociator.IsFamily monomialAssociator :=
  Classical.choose_spec monomialAssociator.exists_isFamily

/-- Where one of the two slices has no end point, the associator element is `1`. -/
theorem boundaryAssociator_one (m : ℕ) (u : NonAssocWord Unit) :
    boundaryAssociator m 1 u = 1 ∧ boundaryAssociator m u 1 = 1 := by
  refine ⟨rfl, ?_⟩
  cases u <;> rfl

/-- Where the brackets of the two slices agree, the associator element is `1`. -/
theorem boundaryAssociator_self (m : ℕ) (u : NonAssocWord Unit) : boundaryAssociator m u u = 1 := by
  cases u with
  | none => rfl
  | some u =>
    show CompletedHorizontalAlgebra.toCompleted ℂ (Fin m) (monomialAssociator m u u) = 1
    obtain ⟨h0, h1, -, -, h3, h5⟩ := assoc_isFamily
    by_cases hu : u.length = m
    · rw [MonomialCoherence.self_of_properties monomialAssociator
        (fun n hn u v hu hv => h0 n u v hn hu hv) h1 h3 hu, map_one]
    · rw [h5 m u u (fun h => hu h.1), map_one]

/-- On two strands every associator element is `1`: two points have one bracketing. -/
theorem boundaryAssociator_two (u v : NonAssocWord Unit) : boundaryAssociator 2 u v = 1 := by
  cases u with
  | none => rfl
  | some u =>
    cases v with
    | none => rfl
    | some v =>
      show CompletedHorizontalAlgebra.toCompleted ℂ (Fin 2) (monomialAssociator 2 u v) = 1
      obtain ⟨h0, -, -, -, -, h5⟩ := assoc_isFamily
      by_cases huv : u.length = 2 ∧ v.length = 2
      · rw [h0 2 u v (by decide) huv.1 huv.2, map_one]
      · rw [h5 2 u v huv, map_one]

/-- `Φ(x(xx), (xx)x)` is the Knizhnik–Zamolodchikov associator `Φ_KZ`, in the completed algebra
of chord diagrams on three strands. -/
theorem boundaryAssociator_three :
    boundaryAssociator 3 (x * (x * x)) ((x * x) * x) = kzAssociator := by
  show CompletedHorizontalAlgebra.toCompleted ℂ (Fin 3)
    (monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
      (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) = _
  rw [assoc_isFamily.2.1 3 (FreeMagma.of ()) (FreeMagma.of ()) (FreeMagma.of ()) rfl]
  show CompletedHorizontalAlgebra.toCompleted ℂ (Fin 3)
    (CompletedHorizontalAlgebra.cabling ℂ 3 1 1 1 horizontalKZAssociator) = _
  rw [CompletedHorizontalAlgebra.cabling_one_one_one, toCompleted_horizontalKZAssociator]

/-- `Φ(x(xx), (xx)x) = 1 + 0 + ⋯`: the terms of degrees zero and one. -/
theorem component_boundaryAssociator_three :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 0
        (boundaryAssociator 3 (x * (x * x)) ((x * x) * x)) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1
        (boundaryAssociator 3 (x * (x * x)) ((x * x) * x)) = 0 := by
  rw [boundaryAssociator_three, ← toCompleted_horizontalKZAssociator]
  simp only [CompletedHorizontalAlgebra.component_toCompleted]
  exact ⟨component_zero_horizontalKZAssociator, component_one_horizontalKZAssociator⟩

/-- `Φ(x(xx), (xx)x) = 1 + (u₁₂ u₂₃ - u₂₃ u₁₂) / 24 + ⋯`, the expansion of the source: the term
of degree two. -/
theorem component_two_boundaryAssociator_three :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2
        (boundaryAssociator 3 (x * (x * x)) ((x * x) * x)) =
      (24 : ℂ)⁻¹ • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) := by
  rw [boundaryAssociator_three, ← toCompleted_horizontalKZAssociator,
    CompletedHorizontalAlgebra.component_toCompleted]
  exact component_two_horizontalKZAssociator

/-- The associator elements of two words, in the two orders, are inverse to each other. -/
theorem boundaryAssociator_mul_symm :
    boundaryAssociator 3 ((x * x) * x) (x * (x * x)) *
      boundaryAssociator 3 (x * (x * x)) ((x * x) * x) = 1 := by
  show CompletedHorizontalAlgebra.toCompleted ℂ (Fin 3)
      (monomialAssociator 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))) *
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin 3)
      (monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) = 1
  obtain ⟨h0, h1, -, -, h3, -⟩ := assoc_isFamily
  rw [← map_mul, ← h3 3 _ _ _ rfl rfl rfl,
    MonomialCoherence.self_of_properties monomialAssociator
      (fun n hn u v hu hv => h0 n u v hn hu hv) h1 h3 (n := 3) rfl, map_one]

/-! ### Reversed strands -/

/-- The operation `x ↦ x↓` is the product of the orientation-reversal maps `S_p`, built on the
sign-change operation `StrandChord.signChange`, of the strands `p` that point downwards. -/
theorem reverseDown_eq_reverseStrands (dirs : List Bool)
    (y : CompletedChordAlgebra ℂ (Fin dirs.length)) :
    reverseDown dirs y =
      ElementaryTangle.reverseStrands (Finset.univ.filter fun p => dirs.get p = false) y := by
  have e : (fun c : Fin dirs.length =>
      decide (c ∈ Finset.univ.filter fun p => dirs.get p = false)) = fun c => !dirs.get c := by
    funext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases dirs.get c <;> rfl
  rw [ElementaryTangle.reverseStrands_apply, e]
  rfl

/-- One strand that points downwards: the operation is the map `S_p` of this strand. -/
theorem reverseDown_single :
    reverseDown [true, false] = ElementaryTangle.reverseStrand 2 1 ∧
      reverseDown [false, true] = ElementaryTangle.reverseStrand 2 0 := by
  constructor
  · funext y
    have e : (Finset.univ.filter fun p : Fin ([true, false] : List Bool).length =>
        ([true, false] : List Bool).get p = false) = {(1 : Fin 2)} := by decide
    rw [reverseDown_eq_reverseStrands, e]
    exact congrArg (fun f : Module.End ℂ (CompletedChordAlgebra ℂ (Fin 2)) => f y)
      (Finset.noncommProd_singleton _ _)
  · funext y
    have e : (Finset.univ.filter fun p : Fin ([false, true] : List Bool).length =>
        ([false, true] : List Bool).get p = false) = {(0 : Fin 2)} := by decide
    rw [reverseDown_eq_reverseStrands, e]
    exact congrArg (fun f : Module.End ℂ (CompletedChordAlgebra ℂ (Fin 2)) => f y)
      (Finset.noncommProd_singleton _ _)

/-- Where all strands point upwards, nothing is reversed. -/
theorem reverseDown_of_forall_up (dirs : List Bool) (h : ∀ b ∈ dirs, b = true)
    (y : CompletedChordAlgebra ℂ (Fin dirs.length)) : reverseDown dirs y = y := by
  unfold reverseDown
  have e : (fun c : Fin dirs.length => !dirs.get c) = fun _ => false := by
    funext c
    rw [h _ (List.get_mem dirs c)]
    rfl
  rw [e]
  exact CompletedChordAlgebra.glue_self ℂ (fun _ => 0) y

/-- Reversing twice gives the element back. -/
theorem reverseDown_reverseDown (dirs : List Bool) (y : CompletedChordAlgebra ℂ (Fin dirs.length)) :
    reverseDown dirs (reverseDown dirs y) = y := by
  have inj : Function.Injective (fun c : Fin dirs.length => (c, 0)) :=
    fun _ _ h => (Prod.mk.inj h).1
  unfold reverseDown
  exact (CompletedChordAlgebra.glue_glue ℂ inj inj _ _ (q := fun s => (s, 0)) inj
    (t := fun _ => false) (fun _ => rfl) (fun _ _ _ h => absurd h (lt_irrefl _))
    (fun _ => (Bool.xor_self _).symm) y).trans (CompletedChordAlgebra.glue_self ℂ (fun _ => 0) y)

/-- The operation `x ↦ x↓` does not change the term of degree `0` of an element that begins
with `1`. -/
theorem component_zero_reverseDown (dirs : List Bool)
    (y : CompletedChordAlgebra ℂ (Fin dirs.length))
    (hy : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin dirs.length)) 0 y = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin dirs.length)) 0
      (reverseDown dirs y) = 1 := by
  unfold reverseDown
  rw [CompletedChordAlgebra.component_glue, hy]
  exact ChordAlgebra.glue_one (fun _ _ h => (Prod.mk.inj h).1) _

/-- The reversal of the third of three strands, on a term of a series that is the class of a
diagram: the class of the diagram with its end points on the third strand in the opposite
order, with the sign of the number of these points. -/
theorem component_glue_reverse_third (y : CompletedChordAlgebra ℂ (Fin 3)) (d : ℕ)
    (D : Diagram (Fin 3))
    (hD : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d y =
      ChordAlgebra.of ℂ (Fin 3) D) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d
        (CompletedChordAlgebra.glue ℂ (fun c => (c, 0))
          (fun c : Fin ([true, true, false] : List Bool).length =>
            !([true, true, false] : List Bool).get c) y) =
      Diagram.glueSign (fun c : Fin 3 => ![false, false, true] c) D •
        ChordAlgebra.of ℂ (Fin 3)
          (Diagram.glue (fun c => (c, 0)) (fun c : Fin 3 => ![false, false, true] c) D) := by
  have inj : Function.Injective (fun c : Fin 3 => (c, 0)) := fun _ _ h => (Prod.mk.inj h).1
  have e : (fun c : Fin ([true, true, false] : List Bool).length =>
      !([true, true, false] : List Bool).get c) = fun c : Fin 3 => ![false, false, true] c := by
    funext c
    fin_cases c <;> rfl
  have h2 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d
        (CompletedChordAlgebra.glue ℂ (fun c => (c, 0))
          (fun c : Fin ([true, true, false] : List Bool).length =>
            !([true, true, false] : List Bool).get c) y) =
      ChordAlgebra.glue ℂ (fun c => (c, 0)) (fun c : Fin 3 => ![false, false, true] c)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d y) := by
    rw [e]
    exact CompletedChordAlgebra.component_glue ℂ _ _ d y
  rw [h2, hD, ChordAlgebra.glue_of ℂ inj]

/-- The operation `S₃` of the source's example, on three strands of which the third points
downwards, in degree one: the chord of the first two strands is kept, and the chord of the last
two strands changes its sign. -/
theorem component_reverseDown_three (y : CompletedChordAlgebra ℂ (Fin 3)) :
    (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 y =
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) →
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1
        (reverseDown [true, true, false] y) = ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) ∧
    (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 y =
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) →
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1
        (reverseDown [true, true, false] y) = -ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (component_glue_reverse_third y 1 _ h).trans ?_
    rw [show Diagram.glueSign (fun c : Fin 3 => ![false, false, true] c)
        (Diagram.chord (0 : Fin 3) 1) = 1 by decide,
      show Diagram.glue (fun c => (c, 0)) (fun c : Fin 3 => ![false, false, true] c)
        (Diagram.chord (0 : Fin 3) 1) = Diagram.chord 0 1 by decide, one_smul]
  · refine (component_glue_reverse_third y 1 _ h).trans ?_
    rw [show Diagram.glueSign (fun c : Fin 3 => ![false, false, true] c)
        (Diagram.chord (1 : Fin 3) 2) = -1 by decide,
      show Diagram.glue (fun c => (c, 0)) (fun c : Fin 3 => ![false, false, true] c)
        (Diagram.chord (1 : Fin 3) 2) = Diagram.chord 1 2 by decide, neg_one_smul]

/-- The operation `S₃` on three strands of which the third points downwards, in degree two: the
product of the chord of the first two strands and the chord of the last two changes its
sign. -/
theorem component_two_reverseDown_three (y : CompletedChordAlgebra ℂ (Fin 3))
    (h : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 y =
      ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1 * Diagram.chord 1 2)) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2
        (reverseDown [true, true, false] y) =
      -ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1 * Diagram.chord 1 2) := by
  refine (component_glue_reverse_third y 2 _ h).trans ?_
  rw [show Diagram.glueSign (fun c : Fin 3 => ![false, false, true] c)
      (Diagram.chord (0 : Fin 3) 1 * Diagram.chord 1 2) = -1 by decide,
    show Diagram.glue (fun c => (c, 0)) (fun c : Fin 3 => ![false, false, true] c)
      (Diagram.chord (0 : Fin 3) 1 * Diagram.chord 1 2) =
        Diagram.chord 0 1 * Diagram.chord 1 2 by decide, neg_one_smul]

/-- On three strands of which the third points downwards, the product of the chord of the first
two strands and the chord of the last two changes its sign and keeps its order: the two end
points on the second strand, which points upwards, are not exchanged. -/
theorem reverseDown_chord_mul_chord :
    reverseDown [true, true, false]
        (CompletedChordAlgebra.ofDiagram ℂ (Diagram.chord 0 1 * Diagram.chord 1 2)) =
      -CompletedChordAlgebra.ofDiagram ℂ (Diagram.chord 0 1 * Diagram.chord 1 2) := by
  have hdeg : (Diagram.chord (0 : Fin 3) 1 * Diagram.chord 1 2).degree = 2 := by decide
  refine GradedCompletion.ext fun d => ?_
  show GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d
      (reverseDown [true, true, false]
        (CompletedChordAlgebra.ofDiagram ℂ (Diagram.chord 0 1 * Diagram.chord 1 2))) =
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d
      (-CompletedChordAlgebra.ofDiagram ℂ (Diagram.chord 0 1 * Diagram.chord 1 2))
  by_cases hd : d = 2
  · subst hd
    rw [component_two_reverseDown_three _
        (by rw [CompletedChordAlgebra.component_ofDiagram, if_pos hdeg.symm]),
      map_neg, CompletedChordAlgebra.component_ofDiagram, if_pos hdeg.symm]
  · unfold reverseDown
    rw [CompletedChordAlgebra.component_glue, map_neg,
      CompletedChordAlgebra.component_ofDiagram, if_neg (by rw [hdeg]; exact hd), map_zero,
      CompletedChordAlgebra.component_ofDiagram, if_neg (by rw [hdeg]; exact hd), neg_zero]

/-! ### Closing along the link -/

open ChordDiagram

/-- The diagram of two crossing chords on a circle. -/
def crossedChords : OnCircles 1 := OnCircles.mk ![[0, 1, 0, 1]] (by decide)

/-- The diagram of one chord joining two circles. -/
def mixedChord : OnCircles 2 := OnCircles.mk ![[0], [0]] (by decide)

/-- Closing the element without chords gives, on any circles, the diagram without chords. -/
theorem closeUp_one {ι : Type} [DecidableEq ι] {k : ℕ} (circle : ι → Fin k)
    (o : Fin k → List ι) (ho : ∀ s, s ∈ o (circle s)) (d : ℕ) :
    (closeUp circle o 1).term d =
      if d = 0 then ReducedSpace.of ℂ (OnCircles.mk (fun _ : Fin k => []) isCode_empty)
      else 0 := by
  show Space.toReduced ℂ k (ChordAlgebra.closures ℂ circle o
    (ChordAlgebra.glue ℂ (fun s => (s, 0)) (fun _ => true)
      (GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) d 1))) = _
  rw [GradedCompletion.component_one]
  split_ifs with hd
  · rw [ChordAlgebra.glue_one (fun _ _ h => (Prod.mk.inj h).1),
      show (1 : ChordAlgebra ℂ ι) = ChordAlgebra.of ℂ ι 1 from (map_one _).symm,
      ChordAlgebra.closures_of ℂ ho]
    unfold Diagram.closuresClass Space.ofLines
    classical
    simp only [Diagram.chords_one, Finset.image_empty, linesWord_empty]
    rw [Space.ofWords_of_isCode ℂ isCode_empty, Space.toReduced_of]
  · rw [map_zero, map_zero, map_zero]

/-- Closing two chords on three strands of one circle, the chord of the first two strands on
top: along the circle the strands are passed from the bottom to the top, so the two chords
cross.  With the other chord on top they do not cross, and one of them is isolated. -/
theorem closeUp_chord_mul_chord :
    (closeUp (fun _ : Fin 3 => (0 : Fin 1)) (fun _ => [0, 1, 2])
        (CompletedChordAlgebra.ofDiagram ℂ (Diagram.chord 0 1 * Diagram.chord 1 2))).term 2 =
      ReducedSpace.of ℂ crossedChords ∧
    (closeUp (fun _ : Fin 3 => (0 : Fin 1)) (fun _ => [0, 1, 2])
        (CompletedChordAlgebra.ofDiagram ℂ (Diagram.chord 1 2 * Diagram.chord 0 1))).term 2 =
      0 := by
  have ho : ∀ (s : Fin 3) (i : Fin 1), s ∈ ([0, 1, 2] : List (Fin 3)) ↔ (0 : Fin 1) = i := by
    decide
  have key : ∀ cs : List (ℕ × Fin 3 × Fin 3), (∀ c ∈ cs, c.2.1 ≠ c.2.2) →
      (cs.map Prod.fst).Nodup → cs.length = 2 →
      (closeUp (fun _ : Fin 3 => (0 : Fin 1)) (fun _ => [0, 1, 2])
        (CompletedChordAlgebra.ofDiagram ℂ
          (cs.map fun c => Diagram.chord c.2.1 c.2.2).prod)).term 2 =
      Space.toReduced ℂ 1 (Space.ofWords ℂ fun _ : Fin 1 => ([0, 1, 2] : List (Fin 3)).flatMap
        fun x => ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map fun c => c.1).reverse) := by
    intro cs hcs hT hlen
    show Space.toReduced ℂ 1 (ChordAlgebra.closures ℂ _ _
      (ChordAlgebra.glue ℂ (fun s => (s, 0)) (fun _ => true)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2
          (CompletedChordAlgebra.ofDiagram ℂ _)))) = _
    have hdeg : (cs.map fun c => Diagram.chord c.2.1 c.2.2).prod.degree = 2 := by
      obtain ⟨c₁, c₂, rfl⟩ := List.length_eq_two.mp hlen
      simp [Diagram.degree_mul, Diagram.degree_chord]
    rw [CompletedChordAlgebra.component_ofDiagram, if_pos hdeg.symm, map_list_prod,
      List.map_map]
    exact congrArg _ (ChordAlgebra.closures_glue_prod_chord ℂ ho (fun _ => by decide) cs hcs hT
      id fun _ _ _ _ h => h)
  constructor
  · have h := key [(0, 0, 1), (1, 1, 2)] (by decide) (by decide) rfl
    rw [show (([(0, 0, 1), (1, 1, 2)] : List (ℕ × Fin 3 × Fin 3)).map
        fun c => Diagram.chord c.2.1 c.2.2).prod = Diagram.chord 0 1 * Diagram.chord 1 2 by
      simp] at h
    rw [h, show (fun _ : Fin 1 => ([0, 1, 2] : List (Fin 3)).flatMap fun x =>
        ((([(0, 0, 1), (1, 1, 2)] : List (ℕ × Fin 3 × Fin 3)).filter
          fun c => c.2.1 = x ∨ c.2.2 = x).map fun c => c.1).reverse) = ![[0, 1, 0, 1]] by
      funext i
      fin_cases i
      decide, Space.ofWords_of_isCode ℂ (by decide), Space.toReduced_of]
    rfl
  · have h := key [(0, 1, 2), (1, 0, 1)] (by decide) (by decide) rfl
    rw [show (([(0, 1, 2), (1, 0, 1)] : List (ℕ × Fin 3 × Fin 3)).map
        fun c => Diagram.chord c.2.1 c.2.2).prod = Diagram.chord 1 2 * Diagram.chord 0 1 by
      simp] at h
    rw [h, show (fun _ : Fin 1 => ([0, 1, 2] : List (Fin 3)).flatMap fun x =>
        ((([(0, 1, 2), (1, 0, 1)] : List (ℕ × Fin 3 × Fin 3)).filter
          fun c => c.2.1 = x ∨ c.2.2 = x).map fun c => c.1).reverse) = ![[1, 1, 0, 0]] by
      funext i
      fin_cases i
      decide, Space.ofWords_of_isCode ℂ (by decide), Space.toReduced_of]
    exact ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (by decide)

/-- The class of two crossing chords is not zero: the two closings above differ. -/
theorem of_crossedChords_ne_zero : ReducedSpace.of ℂ crossedChords ≠ 0 :=
  ReducedSpace.of_cross_ne_zero ℂ _

/-! ### Interfaces without chords -/

/-- On fewer than three strands every associator element is `1`. -/
theorem boundaryAssociator_of_lt_three {m : ℕ} (hm : m < 3) (u v : NonAssocWord Unit) :
    boundaryAssociator m u v = 1 := by
  cases u with
  | none => rfl
  | some u =>
    cases v with
    | none => rfl
    | some v =>
      show CompletedHorizontalAlgebra.toCompleted ℂ (Fin m) (monomialAssociator m u v) = 1
      obtain ⟨h0, -, -, -, -, h5⟩ := assoc_isFamily
      by_cases huv : u.length = m ∧ v.length = m
      · rw [h0 m u v hm huv.1 huv.2, map_one]
      · rw [h5 m u v huv, map_one]

/-- The operation `x ↦ x↓` keeps the element without chords. -/
theorem reverseDown_one (dirs : List Bool) : reverseDown dirs 1 = 1 := by
  unfold reverseDown
  exact CompletedChordAlgebra.glue_one (fun _ _ h => (Prod.mk.inj h).1) _

/-- Where two slices meet in at most two points and the lower one has no crossing, no chords
are drawn. -/
theorem interfaceValue_eq_one (P : List BracketedSlice) (j : ℕ)
    (hm : (P.getD j 1).bottomDirs.length < 3)
    (hc : ∀ g ∈ (P.getD (j + 1) 1).factors, ∀ b, g ≠ cross b) : interfaceValue P j = 1 := by
  unfold interfaceValue
  rw [boundaryAssociator_of_lt_three hm, tensorValue_eq_one _ _ hc, mul_one, reverseDown_one]

/-- Where the slice `id ⊗ (id ⊗ id)` lies on the slice `(id ⊗ id) ⊗ id`, the factor of the
product is the associator element from the word `x(xx)` of the upper slice to the word `(xx)x`
of the lower slice, the Knizhnik–Zamolodchikov associator: the words are read off the two
slices that meet, and not off one of them alone. -/
theorem interfaceValue_three :
    interfaceValue
        [NonAssocWord.of (strand true) *
            (NonAssocWord.of (strand true) * NonAssocWord.of (strand true)),
          (NonAssocWord.of (strand true) * NonAssocWord.of (strand true)) *
            NonAssocWord.of (strand true)] 0 =
      kzAssociator := by
  show reverseDown [true, true, true] (boundaryAssociator 3 (x * (x * x)) ((x * x) * x)) *
    tensorValue 3 [strand true, strand true, strand true] 0 = _
  rw [tensorValue_eq_one _ _ (by decide), mul_one, reverseDown_of_forall_up _ (by decide),
    boundaryAssociator_three]

/-- Where the slice `id ⊗ (id ⊗ id)` lies on the slice `X₊ ⊗ id`, whose words are `x(xx)` and
`(xx)x`, the factor of the product is `Φ_KZ · exp(u₁₂ / 2)`: the associator element on top of
the value of the crossing, which is drawn on the first two strands. -/
theorem interfaceValue_three_cross :
    interfaceValue
        [NonAssocWord.of (strand true) *
            (NonAssocWord.of (strand true) * NonAssocWord.of (strand true)),
          NonAssocWord.of (cross true) * NonAssocWord.of (strand true)] 0 =
      kzAssociator * (CompletedChordAlgebra.rMatrix ℂ (0 : Fin 3) 1).val := by
  show reverseDown [true, true, true] (boundaryAssociator 3 (x * (x * x)) ((x * x) * x)) *
    tensorValue 3 [cross true, strand true] 0 = _
  rw [(tensorValue_cons 3 0 true _).2.2.2, tensorValue_eq_one 3 [strand true] (by decide),
    mul_one, reverseDown_of_forall_up _ (by decide), boundaryAssociator_three]
  rfl

/-- The order of the two factors shows in degree three.  The term of degree three of the factor
`Φ_KZ · exp(u₁₂ / 2)` for the slice `X₊ ⊗ id` under the slice `id ⊗ (id ⊗ id)` exceeds that of
`Φ_KZ` by `(u₁₂ u₂₃ - u₂₃ u₁₂) u₁₂ / 48 + u₁₂³ / 48`: the term `(u₁₂ u₂₃ - u₂₃ u₁₂) / 24` of the
associator lies on top of the term `u₁₂ / 2` of the crossing, and not below it. -/
theorem component_three_interfaceValue_three_cross :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 3
        (interfaceValue
          [NonAssocWord.of (strand true) *
              (NonAssocWord.of (strand true) * NonAssocWord.of (strand true)),
            NonAssocWord.of (cross true) * NonAssocWord.of (strand true)] 0) -
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 3 kzAssociator =
      (48 : ℂ)⁻¹ • ((ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) +
        (48 : ℂ)⁻¹ • ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) ^ 3 := by
  rw [interfaceValue_three_cross]
  exact component_three_kzAssociator_mul_rMatrix.1

/-- A product of factors without chords has no chords. -/
theorem orderedProduct_eq_one (P : List BracketedSlice)
    (h : ∀ j < P.length, interfaceValue P j = 1) : orderedProduct P = 1 := by
  unfold orderedProduct
  refine List.prod_eq_one fun y hy => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  rw [h j (List.mem_range.mp hj)]
  refine CompletedChordAlgebra.glue_one (fun a b hab => Fin.ext ?_) _
  exact congrArg Prod.snd (congrArg Subtype.val (Prod.mk.inj hab).1)

/-! ### The combinatorial Kontsevich integral -/

/-- Slices and walks that do not present a link get the value `0`. -/
theorem combinatorialKontsevich_of_not_isPresentation {P : List BracketedSlice} {k : ℕ}
    {walk : Fin k → List (ℕ × ℕ)} (h : ¬ IsPresentation P walk) :
    combinatorialKontsevich P walk = 0 :=
  dif_neg h

/-- The strands of a list of slices are listed without repetition. -/
theorem nodup_strands (P : List BracketedSlice) : (strands P).Nodup := by
  unfold strands
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => List.nodup_range.map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_range (n := P.length))
  intro z hz hz'
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hz
  obtain ⟨p', -, e⟩ := List.mem_map.mp hz'
  exact hab (Prod.mk.inj e).1.symm

/-- In a presentation of a link, a walk passes through no strand twice. -/
theorem nodup_walk {P : List BracketedSlice} {k : ℕ}
    {walk : Fin k → List (ℕ × ℕ)} (h : IsPresentation P walk) (c : Fin k) : (walk c).Nodup :=
  (List.nodup_flatten.mp (h.2.2.1.nodup_iff.mpr (nodup_strands P))).1 _
    ((List.mem_ofFn' _ _).mpr ⟨c, rfl⟩)

/-- In a presentation, the first walk through a strand passes through it. -/
theorem mem_walk_findIdx {P : List BracketedSlice} {k : ℕ} {walk : Fin k → List (ℕ × ℕ)}
    (h : IsPresentation P walk) (s : Strand P) :
    s.1 ∈ walk ⟨(List.ofFn walk).findIdx fun l => decide (s.1 ∈ l), h.findIdx_lt s⟩ := by
  have hlt : (List.ofFn walk).findIdx (fun l => decide (s.1 ∈ l)) < (List.ofFn walk).length := by
    rw [List.length_ofFn]
    exact h.findIdx_lt s
  have hmem := List.findIdx_getElem (w := hlt)
  rw [List.getElem_ofFn] at hmem
  exact of_decide_eq_true hmem

/-- In a presentation of a link, every strand lies on exactly one walk: the circle of a strand
is determined. -/
theorem existsUnique_mem_walk {P : List BracketedSlice} {k : ℕ}
    {walk : Fin k → List (ℕ × ℕ)} (h : IsPresentation P walk) (s : Strand P) :
    ∃! c, s.1 ∈ walk c := by
  obtain ⟨c, hc⟩ : ∃ c, s.1 ∈ walk c := ⟨_, mem_walk_findIdx h s⟩
  refine ⟨c, hc, fun c' hc' => ?_⟩
  by_contra hne
  have hd := (List.nodup_flatten.mp (h.2.2.1.nodup_iff.mpr (nodup_strands P))).2
  rw [List.pairwise_ofFn] at hd
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hd hlt hc' hc
  · exact hd hlt hc hc'

/-- The strands of a walk, as strands of the link, are the strands that lie on it. -/
theorem mem_pmap_walk {P : List BracketedSlice} (l : List (ℕ × ℕ))
    (H : ∀ y ∈ l, y.2 < (P.getD y.1 1).bottomDirs.length) (s : Strand P) :
    s ∈ l.pmap (fun y hy => (⟨y, hy⟩ : Strand P)) H ↔ s.1 ∈ l := by
  rw [List.mem_pmap]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hs
    exact ⟨s.1, hs, rfl⟩

/-- The value of a presentation is the closing of the product along the walks, the circle of
a strand being given by any rule that names a walk through it: the strand lies on one walk
only, so the rule of the definition, the first walk through the strand, selects nothing. -/
theorem combinatorialKontsevich_eq_closeUp {P : List BracketedSlice} {k : ℕ}
    {walk : Fin k → List (ℕ × ℕ)} (h : IsPresentation P walk) (circle : Strand P → Fin k)
    (hc : ∀ s, s.1 ∈ walk (circle s)) :
    combinatorialKontsevich P walk =
      closeUp circle (fun c => (walk c).pmap (fun y hy => (⟨y, hy⟩ : Strand P))
        fun _ hy => h.lt_of_mem_walk c hy) (orderedProduct P) := by
  unfold combinatorialKontsevich
  rw [dif_pos h]
  congr 1
  funext s
  exact (existsUnique_mem_walk h s).unique (mem_walk_findIdx h s) (hc s)

/-- A link whose product has no chords has the value without chords: the diagram without
chords on its circles in degree `0`, and nothing in the other degrees. -/
theorem term_combinatorialKontsevich_of_orderedProduct_eq_one {P : List BracketedSlice} {k : ℕ}
    {walk : Fin k → List (ℕ × ℕ)} (h : IsPresentation P walk) (h1 : orderedProduct P = 1)
    (d : ℕ) :
    (combinatorialKontsevich P walk).term d =
      if d = 0 then ReducedSpace.of ℂ (OnCircles.mk (fun _ : Fin k => []) isCode_empty)
      else 0 := by
  rw [combinatorialKontsevich_eq_closeUp h _ (mem_walk_findIdx h), h1]
  exact closeUp_one _ _ (fun s => (mem_pmap_walk _ _ s).mpr (mem_walk_findIdx h s)) d

/-- The combinatorial Kontsevich integral of the unknot, cut into a cap and a cup, is `1`. -/
theorem combinatorialKontsevich_unknot :
    combinatorialKontsevich unknot ![[(0, 0), (0, 1)]] = 1 := by
  funext d
  apply Subtype.ext
  have h1 : orderedProduct unknot = 1 := by
    refine orderedProduct_eq_one unknot fun j hj => ?_
    have key : ∀ j < 2, (unknot.getD j 1).bottomDirs.length < 3 ∧
        ∀ g ∈ (unknot.getD (j + 1) 1).factors, ∀ b, g ≠ cross b := by decide
    exact interfaceValue_eq_one unknot j (key j hj).1 (key j hj).2
  rw [Completed.one_apply]
  exact term_combinatorialKontsevich_of_orderedProduct_eq_one isPresentation_unknot h1 d

/-- The unknot cut by one more line, into a cap, two vertical strands and a cup, has the value
`1` as well. -/
theorem combinatorialKontsevich_unknot_three :
    combinatorialKontsevich [NonAssocWord.of (cap true),
      NonAssocWord.of (strand true) * NonAssocWord.of (strand false),
      NonAssocWord.of (cup false)] ![[(1, 0), (0, 0), (0, 1), (1, 1)]] = 1 := by
  funext d
  apply Subtype.ext
  have hP : IsPresentation [NonAssocWord.of (cap true),
      NonAssocWord.of (strand true) * NonAssocWord.of (strand false),
      NonAssocWord.of (cup false)] ![[(1, 0), (0, 0), (0, 1), (1, 1)]] := by decide
  have h1 : orderedProduct [NonAssocWord.of (cap true),
      NonAssocWord.of (strand true) * NonAssocWord.of (strand false),
      NonAssocWord.of (cup false)] = 1 := by
    refine orderedProduct_eq_one _ fun j hj => ?_
    have key : ∀ j < 3, (([NonAssocWord.of (cap true),
        NonAssocWord.of (strand true) * NonAssocWord.of (strand false),
        NonAssocWord.of (cup false)] : List BracketedSlice).getD j 1).bottomDirs.length < 3 ∧
        ∀ g ∈ (([NonAssocWord.of (cap true),
          NonAssocWord.of (strand true) * NonAssocWord.of (strand false),
          NonAssocWord.of (cup false)] : List BracketedSlice).getD (j + 1) 1).factors,
          ∀ b, g ≠ cross b := by decide
    exact interfaceValue_eq_one _ j (key j hj).1 (key j hj).2
  rw [Completed.one_apply]
  exact term_combinatorialKontsevich_of_orderedProduct_eq_one hP h1 d

/-- The combinatorial Kontsevich integral of the empty link is the empty diagram. -/
theorem term_combinatorialKontsevich_empty (d : ℕ) :
    (combinatorialKontsevich [1] (![] : Fin 0 → List (ℕ × ℕ))).term d =
      if d = 0 then ReducedSpace.of ℂ (OnCircles.mk (fun _ : Fin 0 => []) isCode_empty)
      else 0 := by
  refine term_combinatorialKontsevich_of_orderedProduct_eq_one isPresentation_empty
    (orderedProduct_eq_one _ fun j hj => ?_) d
  have key : ∀ j < 1, ((([1] : List BracketedSlice).getD j 1).bottomDirs.length < 3 ∧
      ∀ g ∈ (([1] : List BracketedSlice).getD (j + 1) 1).factors, ∀ b, g ≠ cross b) := by
    decide
  exact interfaceValue_eq_one _ j (key j hj).1 (key j hj).2

/-! ### The first strand of a walk -/

/-- The strands of a rotated walk, as strands of the link, are those of the walk, rotated. -/
theorem pmap_isRotated {P : List BracketedSlice} {l l' : List (ℕ × ℕ)} (hrot : l ~r l')
    (H : ∀ y ∈ l, y.2 < (P.getD y.1 1).bottomDirs.length)
    (H' : ∀ y ∈ l', y.2 < (P.getD y.1 1).bottomDirs.length) :
    l.pmap (fun y hy => (⟨y, hy⟩ : Strand P)) H ~r
      l'.pmap (fun y hy => (⟨y, hy⟩ : Strand P)) H' := by
  have key : ∀ (l : List (ℕ × ℕ)) (H : ∀ y ∈ l, y.2 < (P.getD y.1 1).bottomDirs.length),
      l.pmap (fun y hy => (⟨y, hy⟩ : Strand P)) H = l.filterMap fun y =>
        if hy : y.2 < (P.getD y.1 1).bottomDirs.length then some ⟨y, hy⟩ else none := by
    intro l H
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.pmap_cons, List.filterMap_cons_some (dif_pos (H a List.mem_cons_self)),
        ih fun y hy => H y (List.mem_cons_of_mem _ hy)]
  obtain ⟨n, rfl⟩ := hrot
  rw [key, key, List.rotate_eq_drop_append_take_mod, List.filterMap_append]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.filterMap_append]
  exact List.isRotated_append

/-- The walks of a presentation may start at any of their strands: walks that are rotations of
the walks of a presentation form a presentation of the same link. -/
theorem isPresentation_of_isRotated {P : List BracketedSlice} {k : ℕ}
    {walk walk' : Fin k → List (ℕ × ℕ)} (h : IsPresentation P walk)
    (hrot : ∀ c, walk c ~r walk' c) : IsPresentation P walk' := by
  choose n hn using hrot
  obtain rfl : walk' = fun c => (walk c).rotate (n c) := funext fun c => (hn c).symm
  refine ⟨h.1, h.2.1, ?_, fun c => ⟨?_, fun y hy => ?_⟩⟩
  · refine List.Perm.trans ?_ h.2.2.1
    rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.flatMap_def, ← List.flatMap_def]
    exact List.Perm.flatMap_left _ fun c _ => List.rotate_perm _ _
  · rw [Ne, List.rotate_eq_nil_iff]
    exact (h.2.2.2 c).1
  · rw [List.formPerm_rotate _ (nodup_walk h c)]
    exact (h.2.2.2 c).2 y (List.mem_rotate.mp hy)

/-- The combinatorial Kontsevich integral does not depend on the strands at which the walks of
the components start. -/
theorem combinatorialKontsevich_of_isRotated {P : List BracketedSlice} {k : ℕ}
    {walk walk' : Fin k → List (ℕ × ℕ)} (hrot : ∀ c, walk c ~r walk' c) :
    combinatorialKontsevich P walk' = combinatorialKontsevich P walk := by
  by_cases h : IsPresentation P walk
  · have h' := isPresentation_of_isRotated h hrot
    have hc := mem_walk_findIdx h
    rw [combinatorialKontsevich_eq_closeUp h _ hc,
      combinatorialKontsevich_eq_closeUp h' _ fun s => (hrot _).mem_iff.mp (hc s)]
    funext d
    apply Subtype.ext
    show Space.toReduced ℂ k (ChordAlgebra.closures ℂ _ _ _) =
      Space.toReduced ℂ k (ChordAlgebra.closures ℂ _ _ _)
    rw [ChordAlgebra.closures_of_isRotated ℂ (o := fun c => (walk c).pmap
      (fun y hy => (⟨y, hy⟩ : Strand P)) fun _ hy => h.lt_of_mem_walk c hy)
      (fun s i => ?_) (fun i => ?_) (fun i => ?_)]
    · rw [mem_pmap_walk]
      exact ⟨fun hs => (existsUnique_mem_walk h s).unique (hc s) hs, fun e => e ▸ hc s⟩
    · exact (nodup_walk h i).pmap fun a _ b _ e => congrArg Subtype.val e
    · exact pmap_isRotated (hrot i) _ _
  · rw [combinatorialKontsevich_of_not_isPresentation h,
      combinatorialKontsevich_of_not_isPresentation fun h' =>
        h (isPresentation_of_isRotated h' fun c => (hrot c).symm)]

/-- The unknot has the value `1` from either of its two strands. -/
theorem combinatorialKontsevich_unknot_rotate :
    combinatorialKontsevich unknot ![[(0, 1), (0, 0)]] = 1 := by
  rw [← combinatorialKontsevich_unknot]
  refine combinatorialKontsevich_of_isRotated fun c => ?_
  fin_cases c
  exact ⟨1, rfl⟩

/-! ### The first terms -/

/-- Every associator element of two words of end points is `1 + (terms of degree at least
two)`. -/
theorem component_boundaryAssociator (m : ℕ) (u v : NonAssocWord Unit) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0
        (boundaryAssociator m u v) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 1
        (boundaryAssociator m u v) = 0 := by
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0 1 = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 1 1 = 0 :=
    ⟨GradedCompletion.component_zero_one, by
      rw [GradedCompletion.component_one, if_neg (by decide)]⟩
  cases u with
  | none => exact h1
  | some u =>
    cases v with
    | none => exact h1
    | some v =>
      show GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0
          (CompletedHorizontalAlgebra.toCompleted ℂ (Fin m) (monomialAssociator m u v)) = 1 ∧
        GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 1
          (CompletedHorizontalAlgebra.toCompleted ℂ (Fin m) (monomialAssociator m u v)) = 0
      rw [CompletedHorizontalAlgebra.component_toCompleted,
        CompletedHorizontalAlgebra.component_toCompleted]
      exact ⟨component_zero_monomialAssociator m u v, component_one_monomialAssociator m u v⟩

/-- The value of an elementary tangle begins with `1`. -/
theorem component_zero_factorValue (m : ℕ) (g : ElementaryFactor) (a : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0 (factorValue m g a) = 1 := by
  cases g with
  | cross b =>
    by_cases h : a + 1 < m
    · cases b
      · exact (component_factorValue_cross h).2.2.1
      · exact (component_factorValue_cross h).1
    · simp only [factorValue, h, ↓reduceDIte]
      exact GradedCompletion.component_zero_one
  | _ => exact GradedCompletion.component_zero_one

/-- The tensor product of the values of elementary tangles begins with `1`. -/
theorem component_zero_tensorValue (m : ℕ) (l : List ElementaryFactor) (a : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0 (tensorValue m l a) = 1 := by
  induction l generalizing a with
  | nil => exact GradedCompletion.component_zero_one
  | cons g l ih =>
    show GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0
      (factorValue m g a * tensorValue m l _) = 1
    rw [GradedCompletion.component_zero_mul, ih, mul_one, component_zero_factorValue]

/-- Each factor `Φ(w̲ⱼ, w̄ⱼ₊₁)↓ⱼ · Zⱼ₊₁` begins with `1`, and its term of degree one is that of
`Zⱼ₊₁`: the associator elements have none. -/
theorem component_interfaceValue (P : List BracketedSlice) (j : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ _) 0 (interfaceValue P j) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ _) 1 (interfaceValue P j) =
        GradedCompletion.component (ChordAlgebra.degreePart ℂ _) 1
          (tensorValue _ (P.getD (j + 1) 1).factors 0) := by
  have h0 := component_zero_reverseDown (P.getD j 1).bottomDirs _
    (component_boundaryAssociator _ (P.getD j 1).bottomWord (P.getD (j + 1) 1).topWord).1
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart ℂ _) 1
      (reverseDown (P.getD j 1).bottomDirs (boundaryAssociator _ (P.getD j 1).bottomWord
        (P.getD (j + 1) 1).topWord)) = 0 := by
    unfold reverseDown
    rw [CompletedChordAlgebra.component_glue,
      (component_boundaryAssociator _ (P.getD j 1).bottomWord (P.getD (j + 1) 1).topWord).2,
      map_zero]
  unfold interfaceValue
  constructor
  · rw [GradedCompletion.component_zero_mul, h0, component_zero_tensorValue, mul_one]
  · rw [KZAssociator.component_one_mul_of_one h0 (component_zero_tensorValue _ _ _), h1,
      zero_add]

/-- A product of series that begin with `1` begins with `1`, and its term of degree one is the
sum of their terms of degree one. -/
theorem component_list_prod {ι : Type} [DecidableEq ι] (L : List (CompletedChordAlgebra ℂ ι))
    (hL : ∀ y ∈ L, GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) 0 y = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) 0 L.prod = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) 1 L.prod =
        (L.map (GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) 1)).sum := by
  induction L with
  | nil =>
    exact ⟨GradedCompletion.component_zero_one, by
      rw [List.prod_nil, GradedCompletion.component_one, if_neg (by decide)]
      rfl⟩
  | cons y L ih =>
    obtain ⟨i0, i1⟩ := ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hy := hL y List.mem_cons_self
    rw [List.prod_cons]
    exact ⟨by rw [GradedCompletion.component_zero_mul, hy, i0, mul_one], by
      rw [KZAssociator.component_one_mul_of_one hy i0, i1, List.map_cons, List.sum_cons]⟩

/-- The strands where a slice meets the next one are different strands of the link. -/
theorem injective_strand (P : List BracketedSlice) (j : ℕ) :
    Function.Injective fun p : Fin (P.getD j 1).bottomDirs.length =>
      ((⟨(j, p), p.2⟩ : Strand P), 0) :=
  fun _ _ hab => Fin.ext (congrArg Prod.snd (congrArg Subtype.val (Prod.mk.inj hab).1))

/-- The product along the link begins with `1`, and its term of degree one is the sum of the
terms of degree one of the tensor products of all slices, each on the strands above its
slice. -/
theorem component_orderedProduct (P : List BracketedSlice) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Strand P)) 0 (orderedProduct P) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Strand P)) 1 (orderedProduct P) =
        ((List.range P.length).map fun j =>
          ChordAlgebra.glue ℂ
            (fun p : Fin (P.getD j 1).bottomDirs.length => ((⟨(j, p), p.2⟩ : Strand P), 0))
            (fun _ => false)
            (GradedCompletion.component (ChordAlgebra.degreePart ℂ _) 1
              (tensorValue _ (P.getD (j + 1) 1).factors 0))).sum := by
  have h := component_list_prod ((List.range P.length).map fun j =>
    CompletedChordAlgebra.glue ℂ
      (fun p : Fin (P.getD j 1).bottomDirs.length => ((⟨(j, p), p.2⟩ : Strand P), 0))
      (fun _ => false) (interfaceValue P j)) (by
    intro y hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    rw [CompletedChordAlgebra.component_glue, (component_interfaceValue P j).1]
    exact ChordAlgebra.glue_one (injective_strand P j) _)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  show GradedCompletion.component (ChordAlgebra.degreePart ℂ (Strand P)) 1
    (CompletedChordAlgebra.glue ℂ _ _ (interfaceValue P j)) = _
  rw [CompletedChordAlgebra.component_glue, (component_interfaceValue P j).2]

/-- Two strands that point upwards above a crossing `X₊`. -/
def crossPair : List BracketedSlice :=
  [NonAssocWord.of (strand true) * NonAssocWord.of (strand true), NonAssocWord.of (cross true)]

/-- Two strands above a crossing `X₊`: the chords of the crossing are drawn on the two strands
where the first slice meets the second one, and the term of degree one of the product is half
the chord of these two strands. -/
theorem component_one_orderedProduct_crossPair :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Strand crossPair)) 1
        (orderedProduct crossPair) =
      (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Strand crossPair)
        (Diagram.chord ⟨(0, 0), by decide⟩ ⟨(0, 1), by decide⟩) := by
  rw [(component_orderedProduct crossPair).2]
  have key : ∀ j ∈ List.range crossPair.length,
      ChordAlgebra.glue ℂ
          (fun p : Fin (crossPair.getD j 1).bottomDirs.length =>
            ((⟨(j, p), p.2⟩ : Strand crossPair), 0))
          (fun _ => false)
          (GradedCompletion.component (ChordAlgebra.degreePart ℂ _) 1
            (tensorValue _ (crossPair.getD (j + 1) 1).factors 0)) =
        if j = 0 then (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Strand crossPair)
          (Diagram.chord ⟨(0, 0), by decide⟩ ⟨(0, 1), by decide⟩)
        else 0 := by
    intro j hj
    have hj' : j < 2 := List.mem_range.mp hj
    have one : ∀ j, (crossPair.getD (j + 1) 1).factors = [cross true] →
        ∀ h1 : 0 + 1 < (crossPair.getD j 1).bottomDirs.length,
        ChordAlgebra.glue ℂ
          (fun p : Fin (crossPair.getD j 1).bottomDirs.length =>
            ((⟨(j, p), p.2⟩ : Strand crossPair), 0))
          (fun _ => false)
          (GradedCompletion.component (ChordAlgebra.degreePart ℂ _) 1
            (tensorValue _ (crossPair.getD (j + 1) 1).factors 0)) =
        (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Strand crossPair)
          (Diagram.chord ⟨(j, 0), Nat.lt_of_succ_lt h1⟩ ⟨(j, 1), h1⟩) := by
      intro j e h1
      rw [e, (tensorValue_cons _ 0 true _).2.2.2, tensorValue_eq_one _ _ (by decide), mul_one,
        (component_factorValue_cross h1).2.1, map_smul,
        ChordAlgebra.glue_of_chord_of_injective_fst ℂ
          (fun a b hab => Fin.ext (congrArg Prod.snd (congrArg Subtype.val hab)))
          (fun e => by simpa using congrArg Fin.val e)]
    interval_cases j
    · exact one 0 (by decide) (by decide)
    · rw [tensorValue_eq_one _ _ (by decide), GradedCompletion.component_one,
        if_neg (by decide), map_zero]
      rfl
  rw [List.map_congr_left key]
  show ((List.range 2).map _).sum = _
  simp [List.range_succ]

/-- The term of a degree of the closing is read off the term of this degree. -/
theorem term_closeUp_congr {ι : Type} [DecidableEq ι] {k : ℕ} (circle : ι → Fin k)
    (o : Fin k → List ι) {X Y : CompletedChordAlgebra ℂ ι} {d : ℕ}
    (h : GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) d X =
      GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) d Y) :
    (closeUp circle o X).term d = (closeUp circle o Y).term d := by
  show Space.toReduced ℂ k (ChordAlgebra.closures ℂ circle o
      (ChordAlgebra.glue ℂ (fun s => (s, 0)) (fun _ => true)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) d X))) =
    Space.toReduced ℂ k (ChordAlgebra.closures ℂ circle o
      (ChordAlgebra.glue ℂ (fun s => (s, 0)) (fun _ => true)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) d Y)))
  rw [h]

/-- The combinatorial Kontsevich integral of every link begins with the diagram without chords
on its circles. -/
theorem term_zero_combinatorialKontsevich {P : List BracketedSlice} {k : ℕ}
    {walk : Fin k → List (ℕ × ℕ)} (h : IsPresentation P walk) :
    (combinatorialKontsevich P walk).term 0 =
      ReducedSpace.of ℂ (OnCircles.mk (fun _ : Fin k => []) isCode_empty) := by
  rw [combinatorialKontsevich_eq_closeUp h _ (mem_walk_findIdx h),
    term_closeUp_congr _ _ ((component_orderedProduct P).1.trans
      GradedCompletion.component_zero_one.symm),
    closeUp_one _ _ (fun s => (mem_pmap_walk _ _ s).mpr (mem_walk_findIdx h s)) 0, if_pos rfl]

/-! ### Closing products of chords -/

/-- In a presentation, the strands of a walk, as strands of the link, are the strands of its
circle, for any rule that names a walk through each strand, and none of them is repeated. -/
theorem mem_pmap_walk_iff {P : List BracketedSlice} {k : ℕ} {walk : Fin k → List (ℕ × ℕ)}
    (h : IsPresentation P walk) (circle : Strand P → Fin k) (hc : ∀ s, s.1 ∈ walk (circle s)) :
    (∀ (s : Strand P) (i : Fin k), s ∈ (walk i).pmap (fun y hy => (⟨y, hy⟩ : Strand P))
        (fun _ hy => h.lt_of_mem_walk i hy) ↔ circle s = i) ∧
      ∀ i : Fin k, ((walk i).pmap (fun y hy => (⟨y, hy⟩ : Strand P))
        fun _ hy => h.lt_of_mem_walk i hy).Nodup := by
  refine ⟨fun s i => ?_, fun i => ?_⟩
  · rw [mem_pmap_walk]
    exact ⟨fun hs => (existsUnique_mem_walk h s).unique (hc s) hs, fun e => e ▸ hc s⟩
  · exact (nodup_walk h i).pmap fun a _ b _ e => congrArg Subtype.val e

/-- Along a walk, the strands of the link carry the letters of their places. -/
theorem flatMap_pmap_walk {P : List BracketedSlice} (l : List (ℕ × ℕ))
    (hl : ∀ y ∈ l, y.2 < (P.getD y.1 1).bottomDirs.length) (G : ℕ × ℕ → List ℕ) :
    (l.pmap (fun y hy => (⟨y, hy⟩ : Strand P)) hl).flatMap (fun s => G s.1) = l.flatMap G := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.pmap_cons, List.flatMap_cons, List.flatMap_cons,
      ih fun z hz => hl z (List.mem_cons_of_mem _ hz)]

/-- The closing of the terms of the product along a presented link, as a linear map: every
strand is passed from its bottom to its top, along the walks. -/
noncomputable def closing {P : List BracketedSlice} {k : ℕ} {walk : Fin k → List (ℕ × ℕ)}
    (h : IsPresentation P walk) : ChordAlgebra ℂ (Strand P) →ₗ[ℂ] ReducedSpace ℂ k :=
  Space.toReduced ℂ k ∘ₗ ChordAlgebra.closures ℂ
      (fun s : Strand P =>
        (⟨(List.ofFn walk).findIdx fun l => decide (s.1 ∈ l), h.findIdx_lt s⟩ : Fin k))
      (fun i => (walk i).pmap (fun y hy => (⟨y, hy⟩ : Strand P))
        fun _ hy => h.lt_of_mem_walk i hy) ∘ₗ
    ChordAlgebra.glue ℂ (fun s => (s, 0)) (fun _ => true)

/-- The terms of the combinatorial Kontsevich integral are the closings of the terms of the
product along the link. -/
theorem term_combinatorialKontsevich {P : List BracketedSlice} {k : ℕ}
    {walk : Fin k → List (ℕ × ℕ)} (h : IsPresentation P walk) (d : ℕ) :
    (combinatorialKontsevich P walk).term d =
      closing h (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Strand P)) d
        (orderedProduct P)) := by
  rw [combinatorialKontsevich_eq_closeUp h _ (mem_walk_findIdx h)]
  rfl

/-- **Closing a product of chords.**  A product of chords between different strands of a
presented link, numbered without repetition, closes to the chord diagram in which the circle
of each component reads, along its walk, the numbers of the chords that end on each strand,
the chord of the last factor first: the link passes every strand from the bottom to the
top. -/
theorem closing_prod_chord {P : List BracketedSlice} {k : ℕ} {walk : Fin k → List (ℕ × ℕ)}
    (h : IsPresentation P walk) (cs : List (ℕ × Strand P × Strand P))
    (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2) (hT : (cs.map Prod.fst).Nodup) {w : Fin k → List ℕ}
    (hw : IsCode w)
    (hcode : ∀ i, ((walk i).flatMap fun y =>
      ((cs.filter fun c => c.2.1.1 = y ∨ c.2.2.1 = y).map Prod.fst).reverse) = w i) :
    closing h ((cs.map fun c => ChordAlgebra.of ℂ (Strand P) (Diagram.chord c.2.1 c.2.2)).prod) =
      ReducedSpace.of ℂ (OnCircles.mk w hw) := by
  obtain ⟨ho, hnd⟩ := mem_pmap_walk_iff h _ (mem_walk_findIdx h)
  show Space.toReduced ℂ k (ChordAlgebra.closures ℂ _ _
    (ChordAlgebra.glue ℂ (fun s => (s, 0)) (fun _ => true) _)) = _
  rw [ChordAlgebra.closures_glue_prod_chord ℂ ho hnd cs hcs hT id fun _ _ _ _ e => e]
  have e : (fun i => ((walk i).pmap (fun y hy => (⟨y, hy⟩ : Strand P))
      fun _ hy => h.lt_of_mem_walk i hy).flatMap fun x =>
        ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map fun c => id c.1).reverse) = w := by
    funext i
    rw [← hcode i, ← flatMap_pmap_walk (walk i) (fun _ hy => h.lt_of_mem_walk i hy)]
    refine List.flatMap_congr fun x _ => ?_
    simp only [Subtype.ext_iff, id]
  rw [e, Space.ofWords_of_isCode ℂ hw, Space.toReduced_of]

/-! ### The Hopf link -/

/-- The term of degree one of the product along the Hopf link: half the chord of the two
strands above each of its two crossings. -/
theorem component_one_orderedProduct_hopf :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Strand hopf)) 1 (orderedProduct hopf) =
      (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Strand hopf)
          (Diagram.chord ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩) +
        (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Strand hopf)
          (Diagram.chord ⟨(2, 0), by decide⟩ ⟨(2, 1), by decide⟩) := by
  rw [(component_orderedProduct hopf).2]
  have key : ∀ j ∈ List.range hopf.length,
      ChordAlgebra.glue ℂ
          (fun p : Fin (hopf.getD j 1).bottomDirs.length => ((⟨(j, p), p.2⟩ : Strand hopf), 0))
          (fun _ => false)
          (GradedCompletion.component (ChordAlgebra.degreePart ℂ _) 1
            (tensorValue _ (hopf.getD (j + 1) 1).factors 0)) =
        if j = 1 then (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Strand hopf)
          (Diagram.chord ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩)
        else if j = 2 then (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Strand hopf)
          (Diagram.chord ⟨(2, 0), by decide⟩ ⟨(2, 1), by decide⟩)
        else 0 := by
    intro j hj
    have hj' : j < 6 := List.mem_range.mp hj
    have none : ∀ j, (∀ g ∈ (hopf.getD (j + 1) 1).factors, ∀ b, g ≠ cross b) →
        ChordAlgebra.glue ℂ
          (fun p : Fin (hopf.getD j 1).bottomDirs.length => ((⟨(j, p), p.2⟩ : Strand hopf), 0))
          (fun _ => false)
          (GradedCompletion.component (ChordAlgebra.degreePart ℂ _) 1
            (tensorValue _ (hopf.getD (j + 1) 1).factors 0)) = 0 := by
      intro j hc
      rw [tensorValue_eq_one _ _ hc, GradedCompletion.component_one, if_neg (by decide),
        map_zero]
    have one : ∀ j, (hopf.getD (j + 1) 1).factors = [cross true, strand false, strand false] →
        ∀ h1 : 0 + 1 < (hopf.getD j 1).bottomDirs.length,
        ChordAlgebra.glue ℂ
          (fun p : Fin (hopf.getD j 1).bottomDirs.length => ((⟨(j, p), p.2⟩ : Strand hopf), 0))
          (fun _ => false)
          (GradedCompletion.component (ChordAlgebra.degreePart ℂ _) 1
            (tensorValue _ (hopf.getD (j + 1) 1).factors 0)) =
        (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Strand hopf)
          (Diagram.chord ⟨(j, 0), Nat.lt_of_succ_lt h1⟩ ⟨(j, 1), h1⟩) := by
      intro j e h1
      rw [e, (tensorValue_cons _ 0 true _).2.2.2, tensorValue_eq_one _ _ (by decide), mul_one,
        (component_factorValue_cross h1).2.1, map_smul,
        ChordAlgebra.glue_of_chord_of_injective_fst ℂ
          (fun a b hab => Fin.ext (congrArg Prod.snd (congrArg Subtype.val hab)))
          (fun e => by simpa using congrArg Fin.val e)]
    interval_cases j
    · exact none 0 (by decide)
    · exact one 1 (by decide) (by decide)
    · exact one 2 (by decide) (by decide)
    · exact none 3 (by decide)
    · exact none 4 (by decide)
    · exact none 5 (by decide)
  rw [List.map_congr_left key]
  show ((List.range 6).map _).sum = _
  simp [List.range_succ]

/-- The term of degree one of the combinatorial Kontsevich integral of the Hopf link with two
crossings `X₊`: the chord joining its two circles, with the coefficient `1`, the linking number
of the two components. -/
theorem term_one_combinatorialKontsevich_hopf :
    (combinatorialKontsevich hopf hopfWalk).term 1 = ReducedSpace.of ℂ mixedChord := by
  have h := isPresentation_hopf
  have e1 := closing_prod_chord h [(0, ⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩)]
    (by decide) (by decide) (w := ![[0], [0]]) (by decide) (by decide)
  have e2 := closing_prod_chord h [(0, ⟨(2, 0), by decide⟩, ⟨(2, 1), by decide⟩)]
    (by decide) (by decide) (w := ![[0], [0]]) (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at e1 e2
  rw [term_combinatorialKontsevich h, component_one_orderedProduct_hopf, map_add, map_smul,
    map_smul, e1, e2, ← add_smul]
  norm_num
  rfl

/-! ### The hump -/

/-- The associator element `Φ(x (x (x x)), x ((x x) x))` of the hump is the
Knizhnik–Zamolodchikov associator on the last three of four strands. -/
theorem boundaryAssociator_four :
    boundaryAssociator 4 (x * (x * (x * x))) (x * ((x * x) * x)) =
      CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4)
        (CompletedHorizontalAlgebra.placeLast ℂ 1 3 horizontalKZAssociator) := by
  show CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4)
    (monomialAssociator 4
      (FreeMagma.of () * (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())))
      (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()))) = _
  obtain ⟨-, h1, h2, -, -, -⟩ := assoc_isFamily
  rw [show monomialAssociator 4
        (FreeMagma.of () * (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())))
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) =
      CompletedHorizontalAlgebra.placeLast ℂ 1 3 (monomialAssociator 3
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) from
      h2 3 (FreeMagma.of ()) _ _ rfl rfl,
    show monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) =
      CompletedHorizontalAlgebra.cabling ℂ 3 1 1 1 horizontalKZAssociator from
      h1 3 (FreeMagma.of ()) (FreeMagma.of ()) (FreeMagma.of ()) rfl,
    CompletedHorizontalAlgebra.cabling_one_one_one]

/-- Where the second slice of the hump meets the third one, four strands pass, and the factor
of the product is the associator element of the two words with the second and the fourth
strand reversed. -/
theorem interfaceValue_hump :
    interfaceValue hump 1 = reverseDown [true, false, true, false]
      (boundaryAssociator 4 (x * (x * (x * x))) (x * ((x * x) * x))) := by
  show reverseDown [true, false, true, false]
      (boundaryAssociator 4 (x * (x * (x * x))) (x * ((x * x) * x))) *
    tensorValue 4 [strand true, cup true, strand false] 0 = _
  rw [tensorValue_eq_one _ _ (by decide), mul_one]

/-- The term of degree two of the associator element of the hump, on the last three of its four
strands. -/
theorem component_two_boundaryAssociator_four :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 4)) 2
        (boundaryAssociator 4 (x * (x * (x * x))) (x * ((x * x) * x))) =
      (24 : ℂ)⁻¹ • (ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 1 2 * Diagram.chord 2 3) -
        ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 2 3 * Diagram.chord 1 2)) := by
  have e1 : (Finset.univ.filter fun a : Fin (1 + 3) =>
      (Fin.addCases (fun _ : Fin 1 => none) (fun j : Fin 3 => some j) a : Option (Fin 3)) =
        some 0) = {(1 : Fin 4)} := by decide
  have e2 : (Finset.univ.filter fun a : Fin (1 + 3) =>
      (Fin.addCases (fun _ : Fin 1 => none) (fun j : Fin 3 => some j) a : Option (Fin 3)) =
        some 1) = {(2 : Fin 4)} := by decide
  have e3 : (Finset.univ.filter fun a : Fin (1 + 3) =>
      (Fin.addCases (fun _ : Fin 1 => none) (fun j : Fin 3 => some j) a : Option (Fin 3)) =
        some 2) = {(3 : Fin 4)} := by decide
  rw [boundaryAssociator_four, CompletedHorizontalAlgebra.component_toCompleted]
  unfold CompletedHorizontalAlgebra.placeLast
  rw [CompletedHorizontalAlgebra.component_pull, component_two_horizontalKZAssociator, map_smul,
    map_sub, map_mul, map_mul, ChordAlgebra.pull_of_chord ℂ _ (by decide),
    ChordAlgebra.pull_of_chord ℂ _ (by decide), e1, e2, e3, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, map_mul, map_mul]

/-- The term of degree two where the second slice of the hump meets the third one: the second
and the fourth strand are reversed, each with one end point of one chord of every diagram, so
that both products keep their coefficients. -/
theorem component_two_interfaceValue_hump :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 4)) 2 (interfaceValue hump 1) =
      (24 : ℂ)⁻¹ • (ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 1 2 * Diagram.chord 2 3) -
        ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 2 3 * Diagram.chord 1 2)) := by
  have inj : Function.Injective (fun c : Fin 4 => (c, 0)) := fun _ _ h => (Prod.mk.inj h).1
  have e : (fun c : Fin ([true, false, true, false] : List Bool).length =>
      !([true, false, true, false] : List Bool).get c) =
      fun c : Fin 4 => ![false, true, false, true] c := by
    funext c
    fin_cases c <;> rfl
  have h : reverseDown [true, false, true, false]
      (boundaryAssociator 4 (x * (x * (x * x))) (x * ((x * x) * x))) =
      CompletedChordAlgebra.glue ℂ (fun c => (c, 0))
        (fun c : Fin ([true, false, true, false] : List Bool).length =>
          !([true, false, true, false] : List Bool).get c)
        (boundaryAssociator 4 (x * (x * (x * x))) (x * ((x * x) * x))) := rfl
  rw [e] at h
  rw [interfaceValue_hump, h]
  refine (CompletedChordAlgebra.component_glue ℂ _ _ 2 _).trans ?_
  show ChordAlgebra.glue ℂ (fun c : Fin 4 => (c, 0))
    (fun c : Fin 4 => ![false, true, false, true] c)
    (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 4)) 2
      (boundaryAssociator 4 (x * (x * (x * x))) (x * ((x * x) * x)))) = _
  rw [component_two_boundaryAssociator_four, map_smul, map_sub, ChordAlgebra.glue_of ℂ inj,
    ChordAlgebra.glue_of ℂ inj,
    show Diagram.glueSign (fun c : Fin 4 => ![false, true, false, true] c)
      (Diagram.chord (1 : Fin 4) 2 * Diagram.chord 2 3) = 1 by decide,
    show Diagram.glueSign (fun c : Fin 4 => ![false, true, false, true] c)
      (Diagram.chord (2 : Fin 4) 3 * Diagram.chord 1 2) = 1 by decide,
    show Diagram.glue (fun c => (c, 0)) (fun c : Fin 4 => ![false, true, false, true] c)
      (Diagram.chord (1 : Fin 4) 2 * Diagram.chord 2 3) =
        Diagram.chord 1 2 * Diagram.chord 2 3 by decide,
    show Diagram.glue (fun c => (c, 0)) (fun c : Fin 4 => ![false, true, false, true] c)
      (Diagram.chord (2 : Fin 4) 3 * Diagram.chord 1 2) =
        Diagram.chord 2 3 * Diagram.chord 1 2 by decide, one_smul, one_smul]

/-- The product along the hump has one factor with chords. -/
theorem orderedProduct_hump :
    orderedProduct hump = CompletedChordAlgebra.glue ℂ
      (fun p : Fin 4 => ((⟨(1, p), p.2⟩ : Strand hump), 0)) (fun _ => false)
      (interfaceValue hump 1) := by
  have one : ∀ j, (hump.getD j 1).bottomDirs.length < 3 →
      (∀ g ∈ (hump.getD (j + 1) 1).factors, ∀ b, g ≠ cross b) →
      CompletedChordAlgebra.glue ℂ
        (fun p : Fin (hump.getD j 1).bottomDirs.length => ((⟨(j, p), p.2⟩ : Strand hump), 0))
        (fun _ => false) (interfaceValue hump j) = 1 := by
    intro j hj hc
    rw [interfaceValue_eq_one hump j hj hc]
    exact CompletedChordAlgebra.glue_one (injective_strand hump j) _
  unfold orderedProduct
  rw [show List.range hump.length = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  rw [one 0 (by decide) (by decide), one 2 (by decide) (by decide),
    one 3 (by decide) (by decide), one_mul, mul_one, mul_one, mul_one]
  rfl

/-- The term of degree two of the product along the hump. -/
theorem component_two_orderedProduct_hump :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Strand hump)) 2 (orderedProduct hump) =
      (24 : ℂ)⁻¹ •
        (ChordAlgebra.of ℂ (Strand hump) (Diagram.chord ⟨(1, 1), by decide⟩ ⟨(1, 2), by decide⟩) *
            ChordAlgebra.of ℂ (Strand hump)
              (Diagram.chord ⟨(1, 2), by decide⟩ ⟨(1, 3), by decide⟩) -
          ChordAlgebra.of ℂ (Strand hump) (Diagram.chord ⟨(1, 2), by decide⟩ ⟨(1, 3), by decide⟩) *
            ChordAlgebra.of ℂ (Strand hump)
              (Diagram.chord ⟨(1, 1), by decide⟩ ⟨(1, 2), by decide⟩)) := by
  have he : Function.Injective fun p : Fin 4 => (⟨(1, p), p.2⟩ : Strand hump) :=
    fun a b hab => Fin.ext (congrArg Prod.snd (congrArg Subtype.val hab))
  have chord : ∀ a b : Fin 4, a ≠ b →
      ChordAlgebra.glue ℂ (fun p : Fin 4 => ((⟨(1, p), p.2⟩ : Strand hump), 0)) (fun _ => false)
        (ChordAlgebra.of ℂ (Fin 4) (Diagram.chord a b)) =
      ChordAlgebra.of ℂ (Strand hump) (Diagram.chord ⟨(1, a), a.2⟩ ⟨(1, b), b.2⟩) :=
    fun a b hab => ChordAlgebra.glue_of_chord_of_injective_fst ℂ he hab
  rw [orderedProduct_hump]
  refine (CompletedChordAlgebra.component_glue ℂ _ _ 2 _).trans ?_
  rw [component_two_interfaceValue_hump, map_smul, map_sub,
    show ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 1 2 * Diagram.chord 2 3) =
      ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 1 2) *
        ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 2 3) from map_mul _ _ _,
    show ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 2 3 * Diagram.chord 1 2) =
      ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 2 3) *
        ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 1 2) from map_mul _ _ _,
    ChordAlgebra.glue_relabel_mul he, ChordAlgebra.glue_relabel_mul he,
    chord 1 2 (by decide), chord 2 3 (by decide)]
  rfl

/-- **The hump.**  The combinatorial Kontsevich integral of the hump, the unknot with two
maxima, is `1 + X / 24 + ⋯`, where `X` is the diagram of two crossing chords: the value of
the source. -/
theorem term_two_combinatorialKontsevich_hump :
    (combinatorialKontsevich hump humpWalk).term 2 =
      (24 : ℂ)⁻¹ • ReducedSpace.of ℂ crossedChords := by
  have h := isPresentation_hump
  have e1 := closing_prod_chord h
    [(0, ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩), (1, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩)]
    (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide)
  have e2 := closing_prod_chord h
    [(0, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩), (1, ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩)]
    (by decide) (by decide) (w := ![[1, 1, 0, 0]]) (by decide) (by decide)
  have z : ReducedSpace.of ℂ (OnCircles.mk (k := 1) ![[1, 1, 0, 0]] (by decide)) = 0 :=
    ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (by decide)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at e1 e2
  rw [term_combinatorialKontsevich h, component_two_orderedProduct_hump, map_smul, map_sub, e1,
    e2, z, sub_zero]
  rfl

/-! ### The left trefoil -/
/-- A knot has no term of degree one: the only chord diagram with one chord on a circle has an
isolated chord, and the source's integral lies in the algebra with the one-term relation. -/
theorem term_one_combinatorialKontsevich_knot (P : List BracketedSlice)
    (walk : Fin 1 → List (ℕ × ℕ)) : (combinatorialKontsevich P walk).term 1 = 0 := by
  have hbot : ReducedSpace.degree ℂ 1 1 = ⊥ := by
    unfold ReducedSpace.degree
    rw [Submodule.span_eq_bot]
    rintro _ ⟨D, hD, rfl⟩
    rw [(OnCircles.order_eq_one_iff D).mp hD]
    exact ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (by decide)
  exact (Submodule.mem_bot ℂ).mp (hbot.le ((combinatorialKontsevich P walk) 1).2)

section Relabel

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Moving the strands along a one-to-one map of strands sends the chord between two different
strands to the chord between their images. -/
theorem glue_relabel_of_chord {e : ι → κ} (he : Function.Injective e) {a b : ι} (hab : a ≠ b) :
    ChordAlgebra.glue R (fun s => (e s, 0)) (fun _ => false)
        (ChordAlgebra.of R ι (Diagram.chord a b)) =
      ChordAlgebra.of R κ (Diagram.chord (e a) (e b)) :=
  ChordAlgebra.glue_of_chord_of_injective_fst R he hab

/-- Moving the strands along a one-to-one map of strands sends the unit to the unit. -/
theorem glue_relabel_one {e : ι → κ} (he : Function.Injective e) :
    ChordAlgebra.glue R (fun s => (e s, 0)) (fun _ => false) (1 : ChordAlgebra R ι) = 1 :=
  ChordAlgebra.glue_one (fun _ _ h => he (Prod.mk.inj h).1) _

/-- Placing a diagram on the first `n` of `n + m` strands sends the chord between two strands
to the chord between the same strands. -/
theorem pull_addCases_some_of_chord (m : ℕ) {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    ChordAlgebra.pull R (Fin.addCases (fun j : Fin n => some j) fun _ : Fin m => none)
        (ChordAlgebra.of R (Fin n) (Diagram.chord i j)) =
      ChordAlgebra.of R (Fin (n + m)) (Diagram.chord (Fin.castAdd m i) (Fin.castAdd m j)) := by
  have key : ∀ i : Fin n, Finset.univ.filter (fun a : Fin (n + m) =>
      Fin.addCases (motive := fun _ => Option (Fin n)) (fun j : Fin n => some j)
        (fun _ : Fin m => none) a = some i) = {Fin.castAdd m i} := by
    intro i
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ha => ?_, fun ha => ⟨Finset.mem_univ _, ?_⟩⟩
    · induction a using Fin.addCases with
      | left a =>
        rw [Fin.addCases_left] at ha
        rw [Option.some.inj ha.2]
      | right a =>
        rw [Fin.addCases_right] at ha
        exact absurd ha.2 (by simp)
    · rw [ha, Fin.addCases_left]
  rw [ChordAlgebra.pull_of_chord R _ h, key, key, Finset.sum_singleton, Finset.sum_singleton]

variable [Algebra ℚ R]

/-- The term of degree `1` of the inverse of `R_ij` is minus half the chord `u_ij`. -/
theorem component_one_inv_rMatrix (i j : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 1
        ((CompletedChordAlgebra.rMatrix R i j)⁻¹).val =
      -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (Diagram.chord i j)) := by
  show GradedCompletion.component _ 1
    (GradedCompletion.exp (-CompletedChordAlgebra.halfChord R i j)) = _
  rw [GradedCompletion.component_one_exp, map_neg, CompletedChordAlgebra.component_halfChord,
    if_pos rfl]

/-- The term of degree `2` of the inverse of `R_ij` is one eighth of the square of the chord
`u_ij`. -/
theorem component_two_inv_rMatrix (i j : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 2
        ((CompletedChordAlgebra.rMatrix R i j)⁻¹).val =
      algebraMap ℚ R 8⁻¹ •
        (ChordAlgebra.of R ι (Diagram.chord i j) * ChordAlgebra.of R ι (Diagram.chord i j)) := by
  show GradedCompletion.component _ 2
    (GradedCompletion.exp (-CompletedChordAlgebra.halfChord R i j)) = _
  rw [GradedCompletion.component_two_exp
      (by rw [map_neg, CompletedChordAlgebra.component_zero_halfChord, neg_zero]),
    map_neg, map_neg, CompletedChordAlgebra.component_halfChord,
    CompletedChordAlgebra.component_halfChord, if_neg (by decide), if_pos rfl,
    neg_zero, zero_add, neg_mul_neg, smul_mul_smul_comm, smul_smul, ← map_mul, ← map_mul]
  congr 2
  norm_num

omit [Algebra ℚ R] in
/-- Moving the strands along a one-to-one map of strands is multiplicative on the completed
algebras. -/
theorem completedGlue_relabel_mul {e : ι → κ} (he : Function.Injective e)
    (X Y : CompletedChordAlgebra R ι) :
    CompletedChordAlgebra.glue R (fun s => (e s, 0)) (fun _ => false) (X * Y) =
      CompletedChordAlgebra.glue R (fun s => (e s, 0)) (fun _ => false) X *
        CompletedChordAlgebra.glue R (fun s => (e s, 0)) (fun _ => false) Y := by
  refine GradedCompletion.ext fun d => ?_
  rw [CompletedChordAlgebra.component_glue, GradedCompletion.component_mul, map_sum,
    GradedCompletion.component_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ChordAlgebra.glue_relabel_mul he, CompletedChordAlgebra.component_glue,
    CompletedChordAlgebra.component_glue]

/-- The inverse of `R_ab`, its strands moved along a one-to-one map, begins with `1`. -/
theorem component_zero_glue_inv_rMatrix {e : ι → κ} (he : Function.Injective e) (a b : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) 0
      (CompletedChordAlgebra.glue R (fun s => (e s, 0)) (fun _ => false)
        ((CompletedChordAlgebra.rMatrix R a b)⁻¹).val) = 1 := by
  rw [CompletedChordAlgebra.component_glue]
  show ChordAlgebra.glue R _ _
    (GradedCompletion.component _ 0
      (GradedCompletion.exp (-CompletedChordAlgebra.halfChord R a b))) = 1
  rw [GradedCompletion.component_zero_exp, glue_relabel_one R he]

/-- The term of degree `1` of the inverse of `R_ab`, its strands moved along a one-to-one map
`e`, is minus half the chord joining the strands `e a` and `e b`. -/
theorem component_one_glue_inv_rMatrix {e : ι → κ} (he : Function.Injective e) {a b : ι}
    (hab : a ≠ b) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) 1
        (CompletedChordAlgebra.glue R (fun s => (e s, 0)) (fun _ => false)
          ((CompletedChordAlgebra.rMatrix R a b)⁻¹).val) =
      -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R κ (Diagram.chord (e a) (e b))) := by
  rw [CompletedChordAlgebra.component_glue, component_one_inv_rMatrix, map_neg, map_smul,
    glue_relabel_of_chord R he hab]

/-- The term of degree `2` of the inverse of `R_ab`, its strands moved along a one-to-one map
`e`, is one eighth of the square of the chord joining the strands `e a` and `e b`. -/
theorem component_two_glue_inv_rMatrix {e : ι → κ} (he : Function.Injective e) {a b : ι}
    (hab : a ≠ b) :
    GradedCompletion.component (ChordAlgebra.degreePart R κ) 2
        (CompletedChordAlgebra.glue R (fun s => (e s, 0)) (fun _ => false)
          ((CompletedChordAlgebra.rMatrix R a b)⁻¹).val) =
      algebraMap ℚ R 8⁻¹ •
        (ChordAlgebra.of R κ (Diagram.chord (e a) (e b)) *
          ChordAlgebra.of R κ (Diagram.chord (e a) (e b))) := by
  rw [CompletedChordAlgebra.component_glue, component_two_inv_rMatrix, map_smul,
    ChordAlgebra.glue_relabel_mul he, glue_relabel_of_chord R he hab]

end Relabel

/-- The strands where a slice meets the next one are different strands of the link. -/
theorem injective_fst_strand (P : List BracketedSlice) (j : ℕ) :
    Function.Injective fun p : Fin (P.getD j 1).bottomDirs.length => (⟨(j, p), p.2⟩ : Strand P) :=
  fun _ _ h => Fin.ext (congrArg Prod.snd (congrArg Subtype.val h))

/-- A factor that is the diagram without chords does not change the ordered product. -/
theorem glue_interfaceValue_eq_one (P : List BracketedSlice) (j : ℕ)
    (hj : (P.getD j 1).bottomDirs.length < 3)
    (hc : ∀ g ∈ (P.getD (j + 1) 1).factors, ∀ b, g ≠ cross b) :
    CompletedChordAlgebra.glue ℂ
      (fun p : Fin (P.getD j 1).bottomDirs.length => ((⟨(j, p), p.2⟩ : Strand P), 0))
      (fun _ => false) (interfaceValue P j) = 1 := by
  rw [interfaceValue_eq_one P j hj hc]
  exact CompletedChordAlgebra.glue_one (injective_strand P j) _

/-- Closing a product of two chords between different strands of a presented link: the circle
of each component reads, along its walk, the chords that end on each strand, the chord of the
second factor first; the first factor has the name `0` and the second one the name `1`. -/
theorem closing_chord_mul_chord {P : List BracketedSlice} {k : ℕ} {walk : Fin k → List (ℕ × ℕ)}
    (h : IsPresentation P walk) {a b c d : Strand P} (hab : a ≠ b) (hcd : c ≠ d)
    {w : Fin k → List ℕ} (hw : IsCode w)
    (hcode : ∀ i, ((walk i).flatMap fun y =>
      ((([(0, a, b), (1, c, d)] : List (ℕ × Strand P × Strand P)).filter
        fun t => t.2.1.1 = y ∨ t.2.2.1 = y).map Prod.fst).reverse) = w i) :
    closing h (ChordAlgebra.of ℂ (Strand P) (Diagram.chord a b) *
        ChordAlgebra.of ℂ (Strand P) (Diagram.chord c d)) =
      ReducedSpace.of ℂ (OnCircles.mk w hw) := by
  have e := closing_prod_chord h [(0, a, b), (1, c, d)]
    (by
      intro t ht
      rw [List.mem_cons, List.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hab
      · exact hcd)
    (show ([0, 1] : List ℕ).Nodup by decide) hw hcode
  rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one] at e
  exact e

/-! ### The associator elements on three and four strands -/

/-- The terms of an element placed on the first `n` of `n + m` strands. -/
theorem component_toCompleted_placeFirst (n m d : ℕ)
    (y : CompletedHorizontalAlgebra ℂ (Fin n)) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (n + m))) d
        (CompletedHorizontalAlgebra.toCompleted ℂ (Fin (n + m))
          (CompletedHorizontalAlgebra.placeFirst ℂ n m y)) =
      ChordAlgebra.pull ℂ (Fin.addCases (fun j : Fin n => some j) fun _ : Fin m => none)
        (GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) d y) := by
  rw [CompletedHorizontalAlgebra.component_toCompleted]
  exact CompletedHorizontalAlgebra.component_pull ℂ _ d y

/-- The associator element `Φ(x (x x), (x x) x)` is the Knizhnik–Zamolodchikov associator. -/
theorem monomialAssociator_three :
    monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) = horizontalKZAssociator :=
  (assoc_isFamily.2.1 3 (FreeMagma.of ()) (FreeMagma.of ()) (FreeMagma.of ()) rfl).trans
    (CompletedHorizontalAlgebra.cabling_one_one_one ℂ _)

/-- The associator element of a word with itself is `1`. -/
theorem monomialAssociator_self {n : ℕ} {u : FreeMagma Unit} (hu : u.length = n) :
    monomialAssociator n u u = 1 := by
  obtain ⟨h0, h1, -, -, h3, -⟩ := assoc_isFamily
  exact MonomialCoherence.self_of_properties monomialAssociator
    (fun n hn u v hu hv => h0 n u v hn hu hv) h1 h3 hu

/-- The associator element `Φ((x x) x, x (x x))` is an inverse of the Knizhnik–Zamolodchikov
associator. -/
theorem horizontalKZAssociator_mul_monomialAssociator_three :
    horizontalKZAssociator *
      monomialAssociator 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())) = 1 := by
  rw [← monomialAssociator_three]
  exact (assoc_isFamily.2.2.2.2.1 3 _ _ _ rfl rfl rfl).symm.trans (monomialAssociator_self rfl)

/-- The term of degree two of the associator element `Φ((x x) x, x (x x))` is
`-(u₁₂ u₂₃ - u₂₃ u₁₂) / 24`. -/
theorem component_two_monomialAssociator_three_symm :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 2
        (monomialAssociator 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
          (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))) =
      (-(24 : ℂ)⁻¹) • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) := by
  have h := congrArg (GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 2)
    horizontalKZAssociator_mul_monomialAssociator_three
  rw [KZAssociator.component_two_mul_of_one component_zero_horizontalKZAssociator
    (component_zero_monomialAssociator 3 _ _), component_one_horizontalKZAssociator, zero_mul,
    add_zero, GradedCompletion.component_one, if_neg (by decide),
    component_two_horizontalKZAssociator] at h
  rw [eq_neg_of_add_eq_zero_right h, neg_smul]

/-- The associator element `Φ((x (x x)) x, ((x x) x) x)` is the Knizhnik–Zamolodchikov
associator on the first three of four strands. -/
theorem monomialAssociator_four_first :
    monomialAssociator 4
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ())
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) =
      CompletedHorizontalAlgebra.placeFirst ℂ 3 1 horizontalKZAssociator := by
  rw [← monomialAssociator_three]
  exact assoc_isFamily.2.2.2.1 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
    (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) (FreeMagma.of ()) rfl rfl

/-- The associator element `Φ(((x x) x) x, (x (x x)) x)` is the element `Φ((x x) x, x (x x))`
on the first three of four strands. -/
theorem monomialAssociator_four_first_symm :
    monomialAssociator 4
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ()) =
      CompletedHorizontalAlgebra.placeFirst ℂ 3 1
        (monomialAssociator 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
          (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))) :=
  assoc_isFamily.2.2.2.1 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
    (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())) (FreeMagma.of ()) rfl rfl

/-! ### The product `S₃(Φ) · R⁻¹ · R⁻¹ · R⁻¹ · S₃(Φ⁻¹)` -/

/-- The element `S₃(y ⊗ 1)` on four strands, for an element `y` on three strands: `y` is placed
on the first three strands and the third strand is reversed.  It is the gluing that turns the
last two strands upside down; the last strand carries no chords. -/
noncomputable def reverseThird (y : CompletedHorizontalAlgebra ℂ (Fin 3)) :
    CompletedChordAlgebra ℂ (Fin 4) :=
  CompletedChordAlgebra.glue ℂ (fun p : Fin 4 => (p, 0)) ![false, false, true, true]
    (CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4)
      (CompletedHorizontalAlgebra.placeFirst ℂ 3 1 y))

/-- The terms of an element placed on the first three of four strands, with the third strand
reversed. -/
theorem component_reverseThird (d : ℕ) (y : CompletedHorizontalAlgebra ℂ (Fin 3)) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 4)) d (reverseThird y) =
      ChordAlgebra.glue ℂ (fun p : Fin 4 => (p, 0)) ![false, false, true, true]
        (ChordAlgebra.pull ℂ (Fin.addCases (fun j : Fin 3 => some j) fun _ : Fin 1 => none)
          (GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) d y)) := by
  rw [reverseThird, CompletedChordAlgebra.component_glue]
  exact congrArg _ (component_toCompleted_placeFirst 3 1 d y)

/-- Reversing the third strand changes the sign of the commutator of the chords `u₁₂` and
`u₂₃`. -/
theorem glue_pull_commutator :
    ChordAlgebra.glue ℂ (fun p : Fin 4 => (p, 0)) ![false, false, true, true]
        (ChordAlgebra.pull ℂ (Fin.addCases (fun j : Fin 3 => some j) fun _ : Fin 1 => none)
          (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
              ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
              ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1))) =
      ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 1 2) *
          ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 0 1) -
        ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 0 1) *
          ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 1 2) := by
  have hp : Function.Injective (fun p : Fin 4 => (p, (0 : ℕ))) := fun _ _ h => (Prod.mk.inj h).1
  rw [map_sub, map_mul, map_mul, pull_addCases_some_of_chord ℂ 1 (by decide),
    pull_addCases_some_of_chord ℂ 1 (by decide)]
  show ChordAlgebra.glue ℂ (fun p : Fin 4 => (p, 0)) ![false, false, true, true]
    (ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 0 1) * ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 1 2) -
      ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 1 2) *
        ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 0 1)) = _
  rw [map_sub, ← map_mul, ← map_mul, ChordAlgebra.glue_of ℂ hp, ChordAlgebra.glue_of ℂ hp,
    show Diagram.glue (fun p : Fin 4 => (p, 0)) ![false, false, true, true]
      (Diagram.chord 0 1 * Diagram.chord 1 2) = Diagram.chord 0 1 * Diagram.chord 1 2 by decide,
    show Diagram.glue (fun p : Fin 4 => (p, 0)) ![false, false, true, true]
      (Diagram.chord 1 2 * Diagram.chord 0 1) = Diagram.chord 1 2 * Diagram.chord 0 1 by decide,
    show Diagram.glueSign ![false, false, true, true]
      (Diagram.chord (0 : Fin 4) 1 * Diagram.chord 1 2) = -1 by decide,
    show Diagram.glueSign ![false, false, true, true]
      (Diagram.chord (1 : Fin 4) 2 * Diagram.chord 0 1) = -1 by decide, neg_one_smul,
    neg_one_smul, neg_sub_neg]

section

variable {κ : Type*} [DecidableEq κ]

/-- An element that begins with `1`, placed on the first three of four strands with the third
strand reversed and moved along a one-to-one map of strands, begins with `1`. -/
theorem component_zero_glue_reverseThird {e : Fin 4 → κ} (he : Function.Injective e)
    {y : CompletedHorizontalAlgebra ℂ (Fin 3)}
    (hy : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 0 y = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ κ) 0
      (CompletedChordAlgebra.glue ℂ (fun p => (e p, 0)) (fun _ => false) (reverseThird y)) =
        1 := by
  rw [CompletedChordAlgebra.component_glue, component_reverseThird, hy, map_one,
    ChordAlgebra.glue_one fun _ _ h => (Prod.mk.inj h).1, glue_relabel_one ℂ he]

/-- An element without a term of degree one, placed on the first three of four strands with the
third strand reversed and moved along a map of strands, has no term of degree one. -/
theorem component_one_glue_reverseThird (e : Fin 4 → κ)
    {y : CompletedHorizontalAlgebra ℂ (Fin 3)}
    (hy : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 1 y = 0) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ κ) 1
      (CompletedChordAlgebra.glue ℂ (fun p => (e p, 0)) (fun _ => false) (reverseThird y)) =
        0 := by
  rw [CompletedChordAlgebra.component_glue, component_reverseThird, hy, map_zero, map_zero,
    map_zero]

/-- An element with the term `c (u₁₂ u₂₃ - u₂₃ u₁₂)` of degree two, placed on the first three of
four strands with the third strand reversed and moved along a one-to-one map `e` of strands,
has the term `c (u₂₃ u₁₂ - u₁₂ u₂₃)` of degree two in the chords of the strands `e 0`, `e 1`
and `e 2`. -/
theorem component_two_glue_reverseThird {e : Fin 4 → κ} (he : Function.Injective e)
    {y : CompletedHorizontalAlgebra ℂ (Fin 3)} {c : ℂ}
    (hy : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 2 y =
      c • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1))) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ κ) 2
        (CompletedChordAlgebra.glue ℂ (fun p => (e p, 0)) (fun _ => false) (reverseThird y)) =
      c • (ChordAlgebra.of ℂ κ (Diagram.chord (e 1) (e 2)) *
          ChordAlgebra.of ℂ κ (Diagram.chord (e 0) (e 1)) -
        ChordAlgebra.of ℂ κ (Diagram.chord (e 0) (e 1)) *
          ChordAlgebra.of ℂ κ (Diagram.chord (e 1) (e 2))) := by
  rw [CompletedChordAlgebra.component_glue, component_reverseThird, hy, map_smul, map_smul,
    glue_pull_commutator, map_smul, map_sub, ChordAlgebra.glue_relabel_mul he,
    ChordAlgebra.glue_relabel_mul he, glue_relabel_of_chord ℂ he (by decide),
    glue_relabel_of_chord ℂ he (by decide)]

/-- **The term of degree two of `S₃(Φ) · R⁻¹ · R⁻¹ · R⁻¹ · S₃(Φ⁻¹)`**, the product of the
source for the left trefoil, its factors drawn on strands that are the images of four strands
under one-to-one maps `e₁`, `e₁`, `e₂`, `e₃` and `e₄`: each associator gives a commutator of
chords divided by `24`, each factor `R⁻¹` the square of its chord divided by `8`, and two
factors `R⁻¹` the product of their chords divided by `4`. -/
theorem component_two_mul_inv_rMatrix_mul {e₁ e₂ e₃ e₄ : Fin 4 → κ}
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂) (h₃ : Function.Injective e₃)
    (h₄ : Function.Injective e₄) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ κ) 2
        (CompletedChordAlgebra.glue ℂ (fun p => (e₁ p, 0)) (fun _ => false)
            (reverseThird horizontalKZAssociator) *
          (CompletedChordAlgebra.glue ℂ (fun p => (e₁ p, 0)) (fun _ => false)
              ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val *
            CompletedChordAlgebra.glue ℂ (fun p => (e₂ p, 0)) (fun _ => false)
              ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val *
            CompletedChordAlgebra.glue ℂ (fun p => (e₃ p, 0)) (fun _ => false)
              ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val) *
          CompletedChordAlgebra.glue ℂ (fun p => (e₄ p, 0)) (fun _ => false)
            (reverseThird
              (monomialAssociator 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
                (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))))) =
      (24 : ℂ)⁻¹ • (ChordAlgebra.of ℂ κ (Diagram.chord (e₁ 1) (e₁ 2)) *
            ChordAlgebra.of ℂ κ (Diagram.chord (e₁ 0) (e₁ 1)) -
          ChordAlgebra.of ℂ κ (Diagram.chord (e₁ 0) (e₁ 1)) *
            ChordAlgebra.of ℂ κ (Diagram.chord (e₁ 1) (e₁ 2))) +
        ((8 : ℂ)⁻¹ • (ChordAlgebra.of ℂ κ (Diagram.chord (e₁ 0) (e₁ 1)) *
              ChordAlgebra.of ℂ κ (Diagram.chord (e₁ 0) (e₁ 1)) +
            ChordAlgebra.of ℂ κ (Diagram.chord (e₂ 0) (e₂ 1)) *
              ChordAlgebra.of ℂ κ (Diagram.chord (e₂ 0) (e₂ 1)) +
            ChordAlgebra.of ℂ κ (Diagram.chord (e₃ 0) (e₃ 1)) *
              ChordAlgebra.of ℂ κ (Diagram.chord (e₃ 0) (e₃ 1))) +
          (4 : ℂ)⁻¹ • (ChordAlgebra.of ℂ κ (Diagram.chord (e₁ 0) (e₁ 1)) *
              ChordAlgebra.of ℂ κ (Diagram.chord (e₂ 0) (e₂ 1)) +
            ChordAlgebra.of ℂ κ (Diagram.chord (e₁ 0) (e₁ 1)) *
              ChordAlgebra.of ℂ κ (Diagram.chord (e₃ 0) (e₃ 1)) +
            ChordAlgebra.of ℂ κ (Diagram.chord (e₂ 0) (e₂ 1)) *
              ChordAlgebra.of ℂ κ (Diagram.chord (e₃ 0) (e₃ 1)))) +
        (-(24 : ℂ)⁻¹) • (ChordAlgebra.of ℂ κ (Diagram.chord (e₄ 1) (e₄ 2)) *
            ChordAlgebra.of ℂ κ (Diagram.chord (e₄ 0) (e₄ 1)) -
          ChordAlgebra.of ℂ κ (Diagram.chord (e₄ 0) (e₄ 1)) *
            ChordAlgebra.of ℂ κ (Diagram.chord (e₄ 1) (e₄ 2))) := by
  have h2 : algebraMap ℚ ℂ 2⁻¹ = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  have h8 : algebraMap ℚ ℂ 8⁻¹ = (8 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  have a1 := component_zero_glue_inv_rMatrix ℂ h₁ 0 1
  have a2 := component_zero_glue_inv_rMatrix ℂ h₂ 0 1
  have a3 := component_zero_glue_inv_rMatrix ℂ h₃ 0 1
  have a12 : GradedCompletion.component (ChordAlgebra.degreePart ℂ κ) 0
      (CompletedChordAlgebra.glue ℂ (fun p => (e₁ p, 0)) (fun _ => false)
          ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val *
        CompletedChordAlgebra.glue ℂ (fun p => (e₂ p, 0)) (fun _ => false)
          ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val) = 1 := by
    rw [GradedCompletion.component_zero_mul, a1, a2, mul_one]
  have a123 : GradedCompletion.component (ChordAlgebra.degreePart ℂ κ) 0
      (CompletedChordAlgebra.glue ℂ (fun p => (e₁ p, 0)) (fun _ => false)
          ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val *
        CompletedChordAlgebra.glue ℂ (fun p => (e₂ p, 0)) (fun _ => false)
          ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val *
        CompletedChordAlgebra.glue ℂ (fun p => (e₃ p, 0)) (fun _ => false)
          ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val) = 1 := by
    rw [GradedCompletion.component_zero_mul, a12, a3, mul_one]
  rw [KZAssociator.component_two_mul_mul
      (component_zero_glue_reverseThird h₁ component_zero_horizontalKZAssociator)
      (component_one_glue_reverseThird _ component_one_horizontalKZAssociator) a123
      (component_zero_glue_reverseThird h₄ (component_zero_monomialAssociator 3 _ _))
      (component_one_glue_reverseThird _ (component_one_monomialAssociator 3 _ _)),
    component_two_glue_reverseThird h₁ component_two_horizontalKZAssociator,
    component_two_glue_reverseThird h₄ component_two_monomialAssociator_three_symm,
    KZAssociator.component_two_mul_of_one a12 a3, KZAssociator.component_two_mul_of_one a1 a2,
    KZAssociator.component_one_mul_of_one a1 a2,
    component_one_glue_inv_rMatrix ℂ h₁ (by decide),
    component_one_glue_inv_rMatrix ℂ h₂ (by decide),
    component_one_glue_inv_rMatrix ℂ h₃ (by decide),
    component_two_glue_inv_rMatrix ℂ h₁ (by decide),
    component_two_glue_inv_rMatrix ℂ h₂ (by decide),
    component_two_glue_inv_rMatrix ℂ h₃ (by decide), h2, h8]
  simp only [neg_mul_neg, add_mul, smul_mul_smul_comm]
  module

end

/-! ### The slices of the left trefoil -/

/-- The Kontsevich integrals of the elementary tangles of the slice `(X₋ ⊗ id*) ⊗ id*`: the
inverse of `R` on the first two of the four strands. -/
theorem tensorValue_cross_strand_strand :
    tensorValue 4 [cross false, strand false, strand false] 0 =
      ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val := by
  have e : tensorValue 4 [cross false, strand false, strand false] 0 =
      factorValue 4 (cross false) 0 * tensorValue 4 [strand false, strand false] 2 := rfl
  rw [e, tensorValue_eq_one _ _ (by decide), mul_one, factorValue, dif_pos (by decide)]
  rfl

/-- Of four strands of which the first two point upwards and the last two downwards, the last
two are turned upside down. -/
theorem not_get_trefoil :
    (fun p : Fin 4 => !([true, true, false, false] : List Bool).get p) =
      ![false, false, true, true] := by
  funext p
  fin_cases p <;> rfl

/-- Where the second slice of the trefoil meets the third one, the factor is the associator on
the first three of the four strands, with the third strand reversed, on top of the inverse of
`R` on the first two strands. -/
theorem interfaceValue_trefoil_one :
    interfaceValue trefoil 1 =
      reverseThird horizontalKZAssociator *
        ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val := by
  have e : interfaceValue trefoil 1 =
      reverseDown [true, true, false, false]
          (CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4) (monomialAssociator 4
            (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ())
            (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()))) *
        tensorValue 4 [cross false, strand false, strand false] 0 := rfl
  rw [e, tensorValue_cross_strand_strand, monomialAssociator_four_first]
  unfold reverseDown
  exact congrArg (fun r => CompletedChordAlgebra.glue ℂ (fun p : Fin 4 => (p, 0)) r _ * _)
    not_get_trefoil

/-- Where the third slice of the trefoil meets the fourth one, the factor is the inverse of `R`
on the first two of the four strands. -/
theorem interfaceValue_trefoil_two :
    interfaceValue trefoil 2 = ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val := by
  have e : interfaceValue trefoil 2 =
      reverseDown [true, true, false, false]
          (CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4) (monomialAssociator 4
            (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
            (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()))) *
        tensorValue 4 [cross false, strand false, strand false] 0 := rfl
  have hs : monomialAssociator 4
      (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
      (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) = 1 :=
    monomialAssociator_self rfl
  rw [e, hs, map_one, reverseDown_one, one_mul, tensorValue_cross_strand_strand]

/-- Where the fourth slice of the trefoil meets the fifth one, the factor is the inverse of `R`
on the first two of the four strands. -/
theorem interfaceValue_trefoil_three :
    interfaceValue trefoil 3 = ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val :=
  interfaceValue_trefoil_two

/-- Where the fifth slice of the trefoil meets the sixth one, the factor is the associator
element `Φ((x x) x, x (x x))` on the first three of the four strands, with the third strand
reversed. -/
theorem interfaceValue_trefoil_four :
    interfaceValue trefoil 4 =
      reverseThird (monomialAssociator 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))) := by
  have e : interfaceValue trefoil 4 =
      reverseDown [true, true, false, false]
          (CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4) (monomialAssociator 4
            (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
            (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ()))) *
        tensorValue 4 [strand true, cup false, strand false] 0 := rfl
  rw [e, tensorValue_eq_one _ _ (by decide), mul_one, monomialAssociator_four_first_symm]
  unfold reverseDown
  exact congrArg (fun r => CompletedChordAlgebra.glue ℂ (fun p : Fin 4 => (p, 0)) r _)
    not_get_trefoil

/-- The ordered product of the trefoil has four factors with chords. -/
theorem orderedProduct_trefoil_eq_mul :
    orderedProduct trefoil =
      CompletedChordAlgebra.glue ℂ
          (fun p : Fin 4 => ((⟨(1, p), p.2⟩ : Strand trefoil), 0)) (fun _ => false)
          (interfaceValue trefoil 1) *
        (CompletedChordAlgebra.glue ℂ
            (fun p : Fin 4 => ((⟨(2, p), p.2⟩ : Strand trefoil), 0)) (fun _ => false)
            (interfaceValue trefoil 2) *
          (CompletedChordAlgebra.glue ℂ
              (fun p : Fin 4 => ((⟨(3, p), p.2⟩ : Strand trefoil), 0)) (fun _ => false)
              (interfaceValue trefoil 3) *
            CompletedChordAlgebra.glue ℂ
              (fun p : Fin 4 => ((⟨(4, p), p.2⟩ : Strand trefoil), 0)) (fun _ => false)
              (interfaceValue trefoil 4))) := by
  have h0 := glue_interfaceValue_eq_one trefoil 0 (by decide) (by decide)
  have h5 := glue_interfaceValue_eq_one trefoil 5 (by decide) (by decide)
  have h6 := glue_interfaceValue_eq_one trefoil 6 (by decide) (by decide)
  unfold orderedProduct
  rw [show List.range (trefoil).length = [0, 1, 2, 3, 4, 5, 6] from rfl, List.map_cons,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons,
    List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, h0, h5, h6, one_mul, mul_one,
    mul_one, mul_one]
  rfl

/-- **The ordered product of the trefoil**: the associator with its third strand reversed, the
three inverses of `R` of the three crossings, and the associator element `Φ((x x) x, x (x x))`
with its third strand reversed, each on the strands where its two slices meet. -/
theorem orderedProduct_trefoil :
    orderedProduct trefoil =
      CompletedChordAlgebra.glue ℂ
            (fun p : Fin 4 => ((⟨(1, p), p.2⟩ : Strand trefoil), 0)) (fun _ => false)
            (reverseThird horizontalKZAssociator) *
          (CompletedChordAlgebra.glue ℂ
              (fun p : Fin 4 => ((⟨(1, p), p.2⟩ : Strand trefoil), 0)) (fun _ => false)
              ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val *
            CompletedChordAlgebra.glue ℂ
              (fun p : Fin 4 => ((⟨(2, p), p.2⟩ : Strand trefoil), 0)) (fun _ => false)
              ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val *
            CompletedChordAlgebra.glue ℂ
              (fun p : Fin 4 => ((⟨(3, p), p.2⟩ : Strand trefoil), 0)) (fun _ => false)
              ((CompletedChordAlgebra.rMatrix ℂ (0 : Fin 4) 1)⁻¹).val) *
        CompletedChordAlgebra.glue ℂ
          (fun p : Fin 4 => ((⟨(4, p), p.2⟩ : Strand trefoil), 0)) (fun _ => false)
          (reverseThird
            (monomialAssociator 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
              (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())))) := by
  have he : Function.Injective (fun p : Fin 4 => (⟨(1, p), p.2⟩ : Strand trefoil)) :=
    injective_fst_strand trefoil 1
  rw [orderedProduct_trefoil_eq_mul, interfaceValue_trefoil_one, interfaceValue_trefoil_two,
    interfaceValue_trefoil_three, interfaceValue_trefoil_four,
    completedGlue_relabel_mul ℂ he]
  simp only [mul_assoc]


/-- **The term of degree two of the ordered product of the trefoil.**  Each associator gives a
commutator of chords divided by `24`, each crossing the square of its chord divided by `8`, and
two crossings the product of their chords divided by `4`; the chords join the strands
`(j, 0)`, `(j, 1)` and `(j, 2)` where the slice number `j` meets the next one. -/
theorem component_two_orderedProduct_trefoil :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Strand trefoil)) 2
        (orderedProduct trefoil) =
      (24 : ℂ)⁻¹ •
          (ChordAlgebra.of ℂ (Strand trefoil)
              (Diagram.chord ⟨(1, 1), by decide⟩ ⟨(1, 2), by decide⟩) *
            ChordAlgebra.of ℂ (Strand trefoil)
              (Diagram.chord ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩) -
          ChordAlgebra.of ℂ (Strand trefoil)
              (Diagram.chord ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩) *
            ChordAlgebra.of ℂ (Strand trefoil)
              (Diagram.chord ⟨(1, 1), by decide⟩ ⟨(1, 2), by decide⟩)) +
        ((8 : ℂ)⁻¹ •
            (ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩) *
              ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩) +
            ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(2, 0), by decide⟩ ⟨(2, 1), by decide⟩) *
              ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(2, 0), by decide⟩ ⟨(2, 1), by decide⟩) +
            ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(3, 0), by decide⟩ ⟨(3, 1), by decide⟩) *
              ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(3, 0), by decide⟩ ⟨(3, 1), by decide⟩)) +
          (4 : ℂ)⁻¹ •
            (ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩) *
              ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(2, 0), by decide⟩ ⟨(2, 1), by decide⟩) +
            ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩) *
              ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(3, 0), by decide⟩ ⟨(3, 1), by decide⟩) +
            ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(2, 0), by decide⟩ ⟨(2, 1), by decide⟩) *
              ChordAlgebra.of ℂ (Strand trefoil)
                (Diagram.chord ⟨(3, 0), by decide⟩ ⟨(3, 1), by decide⟩))) +
        (-(24 : ℂ)⁻¹) •
          (ChordAlgebra.of ℂ (Strand trefoil)
              (Diagram.chord ⟨(4, 1), by decide⟩ ⟨(4, 2), by decide⟩) *
            ChordAlgebra.of ℂ (Strand trefoil)
              (Diagram.chord ⟨(4, 0), by decide⟩ ⟨(4, 1), by decide⟩) -
          ChordAlgebra.of ℂ (Strand trefoil)
              (Diagram.chord ⟨(4, 0), by decide⟩ ⟨(4, 1), by decide⟩) *
            ChordAlgebra.of ℂ (Strand trefoil)
              (Diagram.chord ⟨(4, 1), by decide⟩ ⟨(4, 2), by decide⟩)) := by
  rw [orderedProduct_trefoil]
  exact component_two_mul_inv_rMatrix_mul (injective_fst_strand trefoil 1) (injective_fst_strand trefoil 2)
    (injective_fst_strand trefoil 3) (injective_fst_strand trefoil 4)


/-- **The left trefoil.**  The combinatorial Kontsevich integral of the left trefoil is
`1 + 25 X / 24 + ⋯`, where `X` is the diagram of two crossing chords: the value of the source's
example of computation.  The three crossings give `3 / 8 + 3 / 4` and the two associators
`-1 / 24 - 1 / 24`. -/
theorem term_two_combinatorialKontsevich_trefoil :
    (combinatorialKontsevich trefoil trefoilWalk).term 2 =
      (25 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords := by
  have h := isPresentation_trefoil
  have hX : ReducedSpace.of ℂ (OnCircles.mk (k := 1) ![[1, 0, 1, 0]] (by decide)) =
      ReducedSpace.of ℂ crossedChords := congrArg _ (by decide)
  have h₁ : ReducedSpace.of ℂ (OnCircles.mk (k := 1) ![[1, 0, 0, 1]] (by decide)) = 0 :=
    ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (by decide)
  have h₂ : ReducedSpace.of ℂ (OnCircles.mk (k := 1) ![[0, 1, 1, 0]] (by decide)) = 0 :=
    ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (by decide)
  rw [term_combinatorialKontsevich h, component_two_orderedProduct_trefoil]
  simp only [map_add, map_sub, map_smul]
  rw [closing_chord_mul_chord h
      (a := ⟨(1, 1), by decide⟩) (b := ⟨(1, 2), by decide⟩) (c := ⟨(1, 0), by decide⟩)
      (d := ⟨(1, 1), by decide⟩) (by decide) (by decide) (w := ![[1, 0, 0, 1]]) (by decide)
      (by decide),
    closing_chord_mul_chord h
      (a := ⟨(1, 0), by decide⟩) (b := ⟨(1, 1), by decide⟩) (c := ⟨(1, 1), by decide⟩)
      (d := ⟨(1, 2), by decide⟩) (by decide) (by decide) (w := ![[1, 0, 1, 0]]) (by decide)
      (by decide),
    closing_chord_mul_chord h
      (a := ⟨(1, 0), by decide⟩) (b := ⟨(1, 1), by decide⟩) (c := ⟨(1, 0), by decide⟩)
      (d := ⟨(1, 1), by decide⟩) (by decide) (by decide) (w := ![[1, 0, 1, 0]]) (by decide)
      (by decide),
    closing_chord_mul_chord h
      (a := ⟨(2, 0), by decide⟩) (b := ⟨(2, 1), by decide⟩) (c := ⟨(2, 0), by decide⟩)
      (d := ⟨(2, 1), by decide⟩) (by decide) (by decide) (w := ![[1, 0, 1, 0]]) (by decide)
      (by decide),
    closing_chord_mul_chord h
      (a := ⟨(3, 0), by decide⟩) (b := ⟨(3, 1), by decide⟩) (c := ⟨(3, 0), by decide⟩)
      (d := ⟨(3, 1), by decide⟩) (by decide) (by decide) (w := ![[1, 0, 1, 0]]) (by decide)
      (by decide),
    closing_chord_mul_chord h
      (a := ⟨(1, 0), by decide⟩) (b := ⟨(1, 1), by decide⟩) (c := ⟨(2, 0), by decide⟩)
      (d := ⟨(2, 1), by decide⟩) (by decide) (by decide) (w := ![[1, 0, 1, 0]]) (by decide)
      (by decide),
    closing_chord_mul_chord h
      (a := ⟨(1, 0), by decide⟩) (b := ⟨(1, 1), by decide⟩) (c := ⟨(3, 0), by decide⟩)
      (d := ⟨(3, 1), by decide⟩) (by decide) (by decide) (w := ![[1, 0, 1, 0]]) (by decide)
      (by decide),
    closing_chord_mul_chord h
      (a := ⟨(2, 0), by decide⟩) (b := ⟨(2, 1), by decide⟩) (c := ⟨(3, 0), by decide⟩)
      (d := ⟨(3, 1), by decide⟩) (by decide) (by decide) (w := ![[1, 0, 1, 0]]) (by decide)
      (by decide),
    closing_chord_mul_chord h
      (a := ⟨(4, 1), by decide⟩) (b := ⟨(4, 2), by decide⟩) (c := ⟨(4, 0), by decide⟩)
      (d := ⟨(4, 1), by decide⟩) (by decide) (by decide) (w := ![[1, 0, 1, 0]]) (by decide)
      (by decide),
    closing_chord_mul_chord h
      (a := ⟨(4, 0), by decide⟩) (b := ⟨(4, 1), by decide⟩) (c := ⟨(4, 1), by decide⟩)
      (d := ⟨(4, 2), by decide⟩) (by decide) (by decide) (w := ![[0, 1, 1, 0]]) (by decide)
      (by decide), hX, h₁, h₂]
  module

/-! ### The associator elements are not a choice -/

/-- Only one family has the properties of the associator elements: the elements `Φ(u, v)` that
the integral places between two slices are fixed by these properties, whichever family with
them is taken. -/
theorem monomialAssociator_unique
    (Ψ : (n : ℕ) → FreeMagma Unit → FreeMagma Unit → CompletedHorizontalAlgebra ℂ (Fin n))
    (hΨ : monomialAssociator.IsFamily Ψ) : Ψ = monomialAssociator := by
  funext n u v
  by_cases h : u.length = n ∧ v.length = n
  · exact (MonomialCoherence.eq_family Ψ (fun n hn u v hu hv => hΨ.1 n u v hn hu hv) hΨ.2.1
      hΨ.2.2.2.1 hΨ.2.2.2.2.1 h.1 h.2).trans
      (MonomialCoherence.eq_family monomialAssociator
        (fun n hn u v hu hv => assoc_isFamily.1 n u v hn hu hv) assoc_isFamily.2.1
        assoc_isFamily.2.2.2.1 assoc_isFamily.2.2.2.2.1 h.1 h.2).symm
  · rw [hΨ.2.2.2.2.2 n u v h, assoc_isFamily.2.2.2.2.2 n u v h]

/-- The associator elements of the integral are not a choice: whichever family `Ψ` with the
properties of the associator elements is taken, `Φ(u, v)` of two non-empty words `u`, `v` is
the value of `Ψ` at them. -/
theorem boundaryAssociator_eq_of_isFamily
    (Ψ : (n : ℕ) → FreeMagma Unit → FreeMagma Unit → CompletedHorizontalAlgebra ℂ (Fin n))
    (hΨ : monomialAssociator.IsFamily Ψ) (m : ℕ) (u v : FreeMagma Unit) :
    boundaryAssociator m (u : NonAssocWord Unit) (v : NonAssocWord Unit) =
      CompletedHorizontalAlgebra.toCompleted ℂ (Fin m) (Ψ m u v) := by
  rw [monomialAssociator_unique Ψ hΨ]
  rfl

/-- A cabled rebracketing: `Φ((x x) (x x), ((x x) x) x)` is the Knizhnik–Zamolodchikov
associator with its first strand doubled. -/
theorem boundaryAssociator_four_cabled :
    boundaryAssociator 4 ((x * x) * (x * x)) (((x * x) * x) * x) =
      CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4)
        (CompletedHorizontalAlgebra.cabling ℂ 4 2 1 1 horizontalKZAssociator) :=
  congrArg (CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4))
    (assoc_isFamily.2.1 4 (FreeMagma.of () * FreeMagma.of ()) (FreeMagma.of ())
      (FreeMagma.of ()) rfl)

/-- A composite rebracketing: `Φ(x (x (x x)), ((x x) x) x)` is the product of the
Knizhnik–Zamolodchikov associator with its last strand doubled and the one with its first
strand doubled, the two steps through `(x x) (x x)`. -/
theorem boundaryAssociator_four_composite :
    boundaryAssociator 4 (x * (x * (x * x))) (((x * x) * x) * x) =
      CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4)
        (CompletedHorizontalAlgebra.cabling ℂ 4 1 1 2 horizontalKZAssociator) *
      CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4)
        (CompletedHorizontalAlgebra.cabling ℂ 4 2 1 1 horizontalKZAssociator) := by
  show CompletedHorizontalAlgebra.toCompleted ℂ (Fin 4)
    (monomialAssociator 4
      (FreeMagma.of () * (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())))
      (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) = _
  rw [assoc_isFamily.2.2.2.2.1 4 _ _
      (FreeMagma.of () * FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())) rfl rfl rfl,
    map_mul,
    show monomialAssociator 4
        (FreeMagma.of () * (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())))
        (FreeMagma.of () * FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())) =
      CompletedHorizontalAlgebra.cabling ℂ 4 1 1 2 horizontalKZAssociator from
      assoc_isFamily.2.1 4 (FreeMagma.of ()) (FreeMagma.of ())
        (FreeMagma.of () * FreeMagma.of ()) rfl,
    show monomialAssociator 4
        (FreeMagma.of () * FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) =
      CompletedHorizontalAlgebra.cabling ℂ 4 2 1 1 horizontalKZAssociator from
      assoc_isFamily.2.1 4 (FreeMagma.of () * FreeMagma.of ()) (FreeMagma.of ())
        (FreeMagma.of ()) rfl]

end CombinatorialKontsevichSanity

end StrandChord
