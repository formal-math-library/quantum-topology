/-
The combinatorial Kontsevich integral of a link cut into elementary tangles.
-/
import Canon.StrandChord.MonomialAssociator
import Canon.Topology.Knot.Kontsevich.Word
import Canon.ChordDiagram.CompletedSpace
import Canon.Lemmas.StrandChord.ClosuresRational

/-!
# The combinatorial Kontsevich integral

Chmutov, Duzhin and Mostovoy cut an oriented link by horizontal lines into slices, each a tensor
product of elementary tangles: vertical strands, crossings, caps and cups.  With brackets chosen
on every slice, the combinatorial Kontsevich integral is the product, taken along the link from
the top to the bottom, of the Kontsevich integrals of the elementary tangles, which are
exponentials of a chord at the crossings and have no chords elsewhere, and of the associator
elements that pass from the brackets of the lower end points of a slice to the brackets of the
upper end points of the next one, with the strands that point downwards reversed.

Here a link cut in this way is recorded by the list of its slices, each a bracketed word in the
elementary tangles, and by the walks of its components through the points where the slices meet.
The chords of the product lie on the strands through these points; the chords of a crossing are
drawn on its two strands just above the crossing point.

## Main definitions

* `StrandChord.ElementaryFactor`: the elementary oriented tangles.
* `StrandChord.combinatorialKontsevich P walk`: the combinatorial Kontsevich integral of the link
  with the slices `P`, whose components run through the walks `walk`.
-/

namespace StrandChord

/-- The **elementary tangles**, with the directions of their strands: the eight oriented tangles
of which the slices of a link are tensor products.

* `strand true` is `id`, one vertical strand from the lower line to the upper line, directed
  upwards, and `strand false` is `id*`, the same strand directed downwards.
* `cross true` is `X₊` and `cross false` is `X₋`: two strands that join two lower end points to
  two upper end points and cross once, both directed upwards; in `X₊` the strand that starts at
  the lower left end point passes over the other one, and in `X₋` under it.
* `cap true` and `cap false` are the two tangles `max`: one arc with both end points on the
  lower line and a single local maximum, directed from left to right for `true` and from right
  to left for `false`.
* `cup true` and `cup false` are the two tangles `min`: one arc with both end points on the
  upper line and a single local minimum, directed from left to right for `true` and from right
  to left for `false`.

See more: cdm-vassiliev-book p.31
Convention: the oriented list of the source: `id`, `id*`, `X₊`, `X₋` with both strands upwards, and the two directions of `max` and of `min`; a crossing with a strand directed downwards is not in it. -/
inductive ElementaryFactor
  | strand (up : Bool)
  | cross (positive : Bool)
  | cap (rightward : Bool)
  | cup (rightward : Bool)
  deriving DecidableEq

namespace ElementaryFactor

/-- The directions of the strands of an elementary tangle at its upper end points, from left to
right: `true` for a strand that points upwards there.  A cap has no upper end point; a cup
directed from left to right goes down at its left end and comes up at its right end. -/
def topDirs : ElementaryFactor → List Bool
  | strand up => [up]
  | cross _ => [true, true]
  | cap _ => []
  | cup rightward => [!rightward, rightward]

/-- The directions of the strands of an elementary tangle at its lower end points, from left to
right: `true` for a strand that points upwards there.  A cup has no lower end point; a cap
directed from left to right goes up at its left end and comes down at its right end. -/
def bottomDirs : ElementaryFactor → List Bool
  | strand up => [up]
  | cross _ => [true, true]
  | cap rightward => [rightward, !rightward]
  | cup _ => []

/-- The other end of the arc of an elementary tangle that ends at a given end point.  The end
points are `Sum.inl p`, the upper end point number `p`, and `Sum.inr p`, the lower end point
number `p`, numbered from `0` and from the left.  The strand joins its two end points; the
strands of a crossing join the lower left point to the upper right one and the lower right
point to the upper left one; a cap joins its two lower end points and a cup its two upper
ones. -/
def arc : ElementaryFactor → ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | strand _, e => e.swap
  | cross _, e => (e.map (1 - ·) (1 - ·)).swap
  | cap _, e => e.map (1 - ·) (1 - ·)
  | cup _, e => e.map (1 - ·) (1 - ·)

end ElementaryFactor

/-- A slice of a link: a tensor product `T₁ ⊗ ⋯ ⊗ T_r` of elementary tangles, placed side by
side from left to right, with a choice of brackets.  It is a non-associative word in the
elementary tangles; the empty word is the empty tangle. -/
abbrev BracketedSlice : Type := NonAssocWord ElementaryFactor

namespace BracketedSlice

/-- The elementary tangles of a slice, from left to right. -/
def factors (T : BracketedSlice) : List ElementaryFactor :=
  FreeMonoid.toList (NonAssocWord.toFreeMonoid T)

/-- The directions of the strands of a slice at its upper end points, from left to right:
`true` for a strand that points upwards. -/
def topDirs (T : BracketedSlice) : List Bool :=
  T.factors.flatMap ElementaryFactor.topDirs

/-- The directions of the strands of a slice at its lower end points, from left to right:
`true` for a strand that points upwards. -/
def bottomDirs (T : BracketedSlice) : List Bool :=
  T.factors.flatMap ElementaryFactor.bottomDirs

/-- The non-associative word `w̄` of the upper end points of a slice: every upper end point is a
letter `x`, the end points of one elementary tangle are bracketed together, and these words are
bracketed as the elementary tangles are in the slice.  An elementary tangle contributes the
product of one letter for each of its upper end points: nothing for a cap, `x` for a vertical
strand and `x x` for a crossing and for a cup. -/
def topWord : BracketedSlice →* NonAssocWord Unit :=
  WithOne.lift (FreeMagma.lift fun g => (g.topDirs.map fun _ => NonAssocWord.of ()).prod)

/-- The non-associative word `w̲` of the lower end points of a slice: every lower end point is a
letter `x`, the end points of one elementary tangle are bracketed together, and these words are
bracketed as the elementary tangles are in the slice.  An elementary tangle contributes the
product of one letter for each of its lower end points: nothing for a cup, `x` for a vertical
strand and `x x` for a crossing and for a cap. -/
def bottomWord : BracketedSlice →* NonAssocWord Unit :=
  WithOne.lift (FreeMagma.lift fun g => (g.bottomDirs.map fun _ => NonAssocWord.of ()).prod)

end BracketedSlice

namespace combinatorialKontsevich

/-- The other end of the arc of a slice that ends at a given end point, for the slice with the
elementary tangles of a list, from left to right.  The end points are `Sum.inl p`, the upper end
point number `p` of the slice, and `Sum.inr p`, its lower end point number `p`, numbered from
`0` and from the left.  An end point of the first elementary tangle is joined by the arc of
this tangle; another end point is joined by the arc of the rest of the slice, whose end points
come after those of the first tangle.  An end point that the slice does not have is
returned. -/
def arcEnd (l : List ElementaryFactor) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  l.foldr (fun g rest e =>
    if Sum.elim (fun p => decide (p < g.topDirs.length))
        (fun p => decide (p < g.bottomDirs.length)) e then g.arc e
    else Sum.map (· + g.topDirs.length) (· + g.bottomDirs.length)
      (rest (Sum.map (· - g.topDirs.length) (· - g.bottomDirs.length) e))) id

/-- The Kontsevich integral of an elementary tangle, drawn on `m` strands of which the strand
number `a` passes through its first upper end point: `exp(u / 2)` for the crossing `X₊` and
`exp(-u / 2)` for the crossing `X₋`, where `u` is the chord joining the strands `a` and
`a + 1`, the two strands of the crossing, and the diagram without chords for a vertical strand,
a cap and a cup. -/
noncomputable def factorValue (m : ℕ) :
    ElementaryFactor → ℕ → CompletedChordAlgebra ℂ (Fin m)
  | .strand _, _ => 1
  | .cross positive, a =>
    if h : a + 1 < m then
      (if positive then CompletedChordAlgebra.rMatrix ℂ (⟨a, by omega⟩ : Fin m) ⟨a + 1, h⟩
        else (CompletedChordAlgebra.rMatrix ℂ (⟨a, by omega⟩ : Fin m) ⟨a + 1, h⟩)⁻¹).val
    else 1
  | .cap _, _ => 1
  | .cup _, _ => 1

/-- The tensor product `Z(T₁) ⊗ ⋯ ⊗ Z(T_r)` formed from the Kontsevich integrals of a list of
elementary tangles, drawn on the `m` strands through the upper end points of the slice
`T₁ ⊗ ⋯ ⊗ T_r`, the strand number `a` passing through the first upper end point of `T₁`: the
product of these Kontsevich integrals, each on its own strands. -/
noncomputable def tensorValue (m : ℕ) (l : List ElementaryFactor) :
    ℕ → CompletedChordAlgebra ℂ (Fin m) :=
  l.foldr (fun g rest a => factorValue m g a * rest (a + g.topDirs.length)) fun _ => 1

/-- The associator element `Φ(u, v)` of two words of end points, in the completed algebra of
chord diagrams on `m` strands: the element `StrandChord.monomialAssociator m u v` of the
completed algebra of horizontal chord diagrams, and `1` when one of the words is empty. -/
noncomputable def boundaryAssociator (m : ℕ) (u v : NonAssocWord Unit) :
    CompletedChordAlgebra ℂ (Fin m) :=
  Option.elim u 1 fun u => Option.elim v 1 fun v =>
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin m) (monomialAssociator m u v)

/-- The operation `x ↦ x↓` for strands with the directions `dirs`: the operations `S_p` of all
strands `p` that point downwards are applied to `x`.  The operation `S_p` sends a chord diagram
to the diagram with the end points on the strand `p` in the opposite order, times `-1` to the
number of these end points; all of them together are the gluing that keeps every strand in its
place and turns the strands that point downwards upside down. -/
noncomputable def reverseDown (dirs : List Bool)
    (x : CompletedChordAlgebra ℂ (Fin dirs.length)) : CompletedChordAlgebra ℂ (Fin dirs.length) :=
  CompletedChordAlgebra.glue ℂ (fun p => (p, 0)) (fun p => !dirs.get p) x

/-- The strands on which the chords of a link with the slices `P = [T₁, …, Tₙ]` are drawn: a
short vertical strand through each point where two slices meet.  The strand `(j, p)` passes
through the lower end point number `p` of the slice number `j` of the list, which is the upper
end point number `p` of the next slice; slices and points are numbered from `0`, and the slices
after the last one are empty. -/
abbrev Strand (P : List BracketedSlice) : Type :=
  {x : ℕ × ℕ // x.2 < (P.getD x.1 1).bottomDirs.length}

/-- The list of the strands of a link with the slices `P`. -/
def strands (P : List BracketedSlice) : List (ℕ × ℕ) :=
  (List.range P.length).flatMap fun j =>
    (List.range (P.getD j 1).bottomDirs.length).map (Prod.mk j)

/-- The strand that the link reaches after the strand `x`, when it runs in its direction.  From
a strand that points upwards the link enters the slice above it, and from a strand that points
downwards the slice below it; it follows the arc of this slice to its other end. -/
def next (P : List BracketedSlice) (x : ℕ × ℕ) : ℕ × ℕ :=
  if (P.getD x.1 1).bottomDirs.getD x.2 true then
    Sum.elim (fun q => (x.1 - 1, q)) (fun q => (x.1, q))
      (arcEnd (P.getD x.1 1).factors (.inr x.2))
  else
    Sum.elim (fun q => (x.1, q)) (fun q => (x.1 + 1, q))
      (arcEnd (P.getD (x.1 + 1) 1).factors (.inl x.2))

/-- The slices `P = [T₁, …, Tₙ]`, from the top to the bottom, and the walks `walk` present an
oriented link `K = T₁ T₂ ⋯ Tₙ` with `k` numbered components:

* `n ≥ 1`;
* the first slice has no upper end point, the last slice has no lower end point, and the lower
  end points of each slice are the upper end points of the next one, with the same directions;
* every strand lies on exactly one walk, once;
* every walk has a strand, and after each of its strands comes the strand that the link reaches
  next, the first strand coming after the last one. -/
def IsPresentation (P : List BracketedSlice) {k : ℕ} (walk : Fin k → List (ℕ × ℕ)) : Prop :=
  P ≠ [] ∧ P.map BracketedSlice.topDirs ++ [[]] = [] :: P.map BracketedSlice.bottomDirs ∧
  (List.ofFn walk).flatten.Perm (strands P) ∧
  ∀ c, walk c ≠ [] ∧ ∀ x ∈ walk c, (walk c).formPerm x = next P x

/-- The strands of the list are the pairs `(j, p)` with `p` less than the number of the lower
end points of the slice number `j`. -/
theorem mem_strands {P : List BracketedSlice} {x : ℕ × ℕ} :
    x ∈ strands P ↔ x.2 < (P.getD x.1 1).bottomDirs.length := by
  obtain ⟨j, p⟩ := x
  simp only [strands, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j', -, p', hp', rfl, rfl⟩
    exact hp'
  · intro h
    refine ⟨j, ?_, p, h, rfl, rfl⟩
    by_contra hj
    rw [List.getD_eq_default _ _ (not_lt.mp hj)] at h
    exact absurd h (Nat.not_lt_zero _)

/-- In a presentation of a link, the walks pass through strands of the link only. -/
theorem IsPresentation.lt_of_mem_walk {P : List BracketedSlice} {k : ℕ}
    {walk : Fin k → List (ℕ × ℕ)} (h : IsPresentation P walk) (c : Fin k) {x : ℕ × ℕ}
    (hx : x ∈ walk c) : x.2 < (P.getD x.1 1).bottomDirs.length :=
  mem_strands.1 ((h.2.2.1.mem_iff (a := x)).1
    (List.mem_flatten.2 ⟨walk c, (List.mem_ofFn' _ _).2 ⟨c, rfl⟩, hx⟩))

/-- In a presentation of a link, every strand lies on a walk: the first walk through it has a
number less than the number of the walks. -/
theorem IsPresentation.findIdx_lt {P : List BracketedSlice} {k : ℕ}
    {walk : Fin k → List (ℕ × ℕ)} (h : IsPresentation P walk) (s : Strand P) :
    (List.ofFn walk).findIdx (fun l => decide (s.1 ∈ l)) < k := by
  obtain ⟨l, hl, hs⟩ := List.mem_flatten.1 ((h.2.2.1.mem_iff (a := s.1)).2 (mem_strands.2 s.2))
  have hlt := List.findIdx_lt_length_of_exists (xs := List.ofFn walk)
    (p := fun l => decide (s.1 ∈ l)) ⟨l, hl, decide_eq_true hs⟩
  rwa [List.length_ofFn] at hlt

/-- The factor `Φ(w̲ⱼ, w̄ⱼ₊₁)↓ⱼ · Zⱼ₊₁` of the combinatorial Kontsevich integral, drawn on the
strands where the slice number `j` meets the next one: the associator element of the word of
the lower end points of the slice and the word of the upper end points of the next slice, with
the strands that point downwards reversed, on top of the tensor product of the values of the
Kontsevich integral on the elementary tangles of the next slice. -/
noncomputable def interfaceValue (P : List BracketedSlice) (j : ℕ) :
    CompletedChordAlgebra ℂ (Fin (P.getD j 1).bottomDirs.length) :=
  reverseDown (P.getD j 1).bottomDirs
      (boundaryAssociator _ (P.getD j 1).bottomWord (P.getD (j + 1) 1).topWord) *
    tensorValue _ (P.getD (j + 1) 1).factors 0

/-- The product `Z₁ · Φ(w̲₁, w̄₂)↓₁ · Z₂ · ⋯ · Φ(w̲ₙ₋₁, w̄ₙ)↓ₙ₋₁ · Zₙ` for the slices
`P = [T₁, …, Tₙ]`, in the completed algebra of chord diagrams on all strands of the link: the
product of the factors `Φ(w̲ⱼ, w̄ⱼ₊₁)↓ⱼ · Zⱼ₊₁`, each drawn on the strands where its two slices
meet, from the top to the bottom, the first factor of a product being the upper diagram.  The
factor `Z₁` does not occur: a slice without upper end points has no crossing. -/
noncomputable def orderedProduct (P : List BracketedSlice) : CompletedChordAlgebra ℂ (Strand P) :=
  ((List.range P.length).map fun j =>
    CompletedChordAlgebra.glue ℂ
      (fun p : Fin (P.getD j 1).bottomDirs.length => ((⟨(j, p), p.2⟩ : Strand P), 0))
      (fun _ => false) (interfaceValue P j)).prod

/-- The closing map along closed curves: the strand `s` lies on the circle `circle s`, and the
curve of the circle `c` runs through the strands of the list `o c` in their order, through each
strand from its bottom to its top.  A formal sum of chord diagrams on the strands goes, term by
term, to the sum of the chord diagrams on the circles that have the same chords; no sign
arises, since the closing map of the library runs through the strands from the top to the
bottom and every strand is turned upside down first, with the sign `-1` for each of the two
end points of a chord. -/
noncomputable def closeUp {ι : Type} [DecidableEq ι] {k : ℕ} (circle : ι → Fin k)
    (o : Fin k → List ι) (X : CompletedChordAlgebra ℂ ι) : ChordDiagram.Completed ℂ k :=
  fun d => ⟨ChordDiagram.Space.toReduced ℂ k (ChordAlgebra.closures ℂ circle o
      (ChordAlgebra.glue ℂ (fun s => (s, 0)) (fun _ => true)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ ι) d X))),
    ChordAlgebra.toReduced_closures_glue_mem_degree ℂ _ _ _ _
      (GradedCompletion.component_mem d X)⟩

end combinatorialKontsevich

open combinatorialKontsevich in
open Classical in
/-- The **combinatorial Kontsevich integral** `Z_comb(K)` of an oriented link `K` with `k`
numbered components, cut into slices `K = T₁ T₂ ⋯ Tₙ`, `T₁` on top, each a tensor product of
elementary tangles with brackets: `P` lists the slices, `walk c` the strands through which the
component `c` runs, in its direction.  It is

`Z_comb(K) = Z₁ · Φ(w̲₁, w̄₂)↓₁ · Z₂ · ⋯ · Zₙ₋₁ · Φ(w̲ₙ₋₁, w̄ₙ)↓ₙ₋₁ · Zₙ`

in the completed space of chord diagrams on `k` circles over `ℂ`, multiplied from top to bottom.
`Zᵢ` is the tensor product of `exp(u / 2)` for each `X₊` and `exp(-u / 2)` for each `X₋` of
`Tᵢ`, `u` the chord joining the crossing's two strands.  `Φ(w̲ᵢ, w̄ᵢ₊₁)` is the associator element
of the bracketed words of the lower end points of `Tᵢ` and the upper ones of `Tᵢ₊₁`;
`↓ᵢ` applies to it the reversal `S_p` of every downward strand `p`.  Presentations are
`combinatorialKontsevich.IsPresentation`.  As in the
unframed theory, isolated chords vanish, so a knot has no term of degree one and the left trefoil
gives `1 + 25 X / 24 + ⋯`; the framed integral, modulo four-term relations only, is
`Kontsevich.ParenthesizedDiagram.combinatorialIntegral`.

See more: cdm-vassiliev-book p.301
See more: cdm-vassiliev-book p.302
See more: cdm-vassiliev-book p.304
See more: cdm-vassiliev-book p.301
Convention: values modulo one- and four-term relations, as in the book's chapter (no framing term); `ElementaryFactor`: crossings point upwards; `0` when slices and walks present no link; strand `(j, p)` at lower end `p` of slice `j`, both from `0`; chords above the crossing; any starting point. -/
noncomputable def combinatorialKontsevich (P : List BracketedSlice) {k : ℕ}
    (walk : Fin k → List (ℕ × ℕ)) : ChordDiagram.Completed ℂ k :=
  if h : IsPresentation P walk then
    closeUp
      (fun s : Strand P => ⟨(List.ofFn walk).findIdx fun l => decide (s.1 ∈ l), h.findIdx_lt s⟩)
      (fun c => (walk c).pmap (fun x hx => (⟨x, hx⟩ : Strand P)) fun _ hx => h.lt_of_mem_walk c hx)
      (orderedProduct P)
  else 0

end StrandChord
