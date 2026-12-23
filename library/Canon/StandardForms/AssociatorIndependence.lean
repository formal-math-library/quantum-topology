/-
The combinatorial Kontsevich integral of parenthesised tangle diagrams for any associator.
-/
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.StandardForms.AssociatorIndependence.Rotate

/-!
# The combinatorial Kontsevich integral of parenthesised tangles

A framed oriented tangle in blackboard framing is cut by horizontal lines into pieces, one piece
to a level beside vertical strands, with brackets on every cut; the outer cuts carry the bracketed
words of signs `u`, on top, and `v`, at the bottom.  The levels are those of decomposed
parenthesised link diagrams.  An associator gives each level an element, and their product along
the components is a series of chord diagrams on the skeleton of the tangle, modulo the four-term
relations only.  The algebras of the two outer words act by stacking at the two ends.

Along every component the heights of chord ends increase in its direction.  The elements of the
levels are pictures on the page with the strands upwards, and a downward strand is turned over
with the sign `-1` for each chord end on it.

## Main definitions

* `StandardForms.AssociatorIndependence.IsGroupLikeAssociator`: the associators.
* `StandardForms.AssociatorIndependence.TangleDiagram u v a c`: the decompositions into
  elementary pieces of parenthesised tangles from `u` to `v` with `a` arcs and `c` circles.
* `StandardForms.AssociatorIndependence.TangleSeries`: series of chord diagrams on `a` intervals
  and `c` circles.
* `StandardForms.AssociatorIndependence.TangleDiagram.integral`: the value `Z_Φ`.
* `StandardForms.AssociatorIndependence.TangleDiagram.stackTop`, `stackBottom`: the two actions
  by stacking.
* `StandardForms.AssociatorIndependence.connectedSumEach`: the connected sum along every
  component of a link, by which integrals of links are normalised.
* `StandardForms.AssociatorIndependence.unknotNormalizedIntegral`: the integral of a link diagram
  with the powers of the inverse value of the unknot given by its maxima joined to its components.
-/

open StrandChord
open StrandChord.CompletedChordAlgebra (rMatrix pull glue permute double)
open Kontsevich (Level)

noncomputable section

namespace StandardForms.AssociatorIndependence

variable (R : Type*) [CommRing R]

/-- An **associator** of chord diagrams on three strands: a group-like element `Φ` of the
completed algebra of chord diagrams on three upward strands that goes to `1` when any strand is
deleted, is skew symmetric, satisfies the pentagon and satisfies both hexagons for
`R = exp(u / 2)`, `u` the chord of two strands.  It is not assumed even or horizontal.

See more: bar-natan-dancso-w-knotted-ii p.49
See more: cdm-vassiliev-book p.311
Convention: non-degeneracy is that deleting any strand gives 1, so twists on single strands, which would change tangle values, are excluded; R = exp(u/2); skew symmetry is Φ^{321} = Φ⁻¹; the inherited fields are these conditions with the hexagon doubling the second strand, `hexagon'` doubles the first. -/
structure IsGroupLikeAssociator [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) : Prop
    extends IsAssociator R Φ where
  /-- `Φ` is group-like. -/
  groupLike : IsGroupLike Φ
  /-- The hexagon that doubles the first strand. -/
  hexagon' : double R 0 (rMatrix R (0 : Fin 2) 1).val =
    permute R (finRotate 3).symm Φ * (rMatrix R (0 : Fin 3) 2).val *
      Ring.inverse (permute R (Equiv.swap 1 2) Φ) * (rMatrix R (1 : Fin 3) 2).val * Φ

/-! ### Decomposed parenthesised diagrams of tangles -/

/-- The directions along the cuts of the levels `ls` below the word `u`: the cut `0` carries `u`,
the cut `j + 1` the word below the level `j`. -/
def cutDirs (u : NonAssocWord Bool) (ls : List Level) : List (List Bool) :=
  (u :: ls.map Level.bottom).map Level.signList

/-- All points of all cuts, the outer two included. -/
def allPoints (u : NonAssocWord Bool) (ls : List Level) : List (ℕ × ℕ) :=
  Level.cutPoints (cutDirs u ls) (ls.length + 1)

/-- The strand at the point `x` of a cut is directed upwards. -/
def isUpAt (u : NonAssocWord Bool) (ls : List Level) (x : ℕ × ℕ) : Bool :=
  ((cutDirs u ls).getD x.1 []).getD x.2 false

/-- At the end point `x` the tangle is entered: `x` is a downward point of the top line or an
upward point of the bottom line. -/
def isEntering (u : NonAssocWord Bool) (ls : List Level) (x : ℕ × ℕ) : Bool :=
  (x.1 == 0 && !isUpAt u ls x) || (x.1 == ls.length && isUpAt u ls x)

/-- At the end point `x` the tangle is left: `x` is an upward point of the top line or a downward
point of the bottom line. -/
def isLeaving (u : NonAssocWord Bool) (ls : List Level) (x : ℕ × ℕ) : Bool :=
  (x.1 == 0 && isUpAt u ls x) || (x.1 == ls.length && !isUpAt u ls x)

/-- The next point of a cut in the direction of the strand at the point `x`: through the level
above for an upward strand, through the level below for a downward one; none where the tangle is
left. -/
def nextPoint (u : NonAssocWord Bool) (ls : List Level) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if isLeaving u ls x then none
  else some (Level.cutPoint (Diagram.Sliced.exit ((Level.shapes ls).map Level.Shape.row)
    (if isUpAt u ls x then (x.1 - 1, false, x.2) else (x.1, true, x.2))))

/-- A **decomposition of a parenthesised tangle diagram into elementary ones**: a way of writing
a framed oriented tangle in blackboard framing, from the bracketed word of signs `u` on its top
line to `v` on its bottom line, as a product of elementary parenthesised pieces, with brackets
chosen on every intermediate cut.  The tangle has `a` numbered arcs and `c` numbered circles.

`slices` lists the factors from the top down: each has vertical strands and one crossing, maximum
or minimum of two points bracketed together, or one move of brackets, and neighbouring factors
share their word.  There may be no factor, for `u = v`.  `walk` says which component is which: it
lists, component by component, the points of all cuts passed by the component in its direction,
an arc from the end point where the tangle is entered to the one where it is left, a circle once
round from its first downward point.  No base point is chosen, so the factors and the numbering
of the components determine the lists.

See more: cdm-vassiliev-book p.304
See more: le-murakami-universal-vk p.6
See more: le-murakami-universal-vk p.3
Convention: this is the decomposition that the integral is computed from, not the tangle up to isotopy; its framing is the blackboard one; `true` in a word is upwards; components are numbered; a circle's list begins by rule at its highest, then leftmost, downward point, as for `Kontsevich.ParenthesizedDiagram`. -/
structure TangleDiagram (u v : NonAssocWord Bool) (a c : ℕ) where
  /-- The levels, from the top down. -/
  slices : List Level
  /-- The outer words are `u` and `v` and neighbouring levels share their word. -/
  joins : Level.IsProduct u slices v
  /-- The points passed by each component, in the order of its direction. -/
  walk : Fin a ⊕ Fin c → List (ℕ × ℕ)
  /-- Every point of every cut lies on exactly one component, once. -/
  exhausts : ((List.ofFn fun i => walk (.inl i)).flatten ++
    (List.ofFn fun j => walk (.inr j)).flatten).Perm (allPoints u slices)
  /-- Along an arc each point is followed by the next one in the direction. -/
  arc_chain : ∀ i, (walk (.inl i)).IsChain fun x y => nextPoint u slices x = some y
  /-- The arcs begin exactly at the end points where the tangle is entered. -/
  arc_starts : ((List.ofFn fun i => (walk (.inl i)).head?).Perm
    (((allPoints u slices).filter (isEntering u slices)).map some))
  /-- The arcs stop exactly at the end points where the tangle is left. -/
  arc_stops : ((List.ofFn fun i => (walk (.inl i)).getLast?).Perm
    (((allPoints u slices).filter (isLeaving u slices)).map some))
  /-- A circle has points, and each is followed by the next one, the last by the first. -/
  circle_cycle : ∀ j, walk (.inr j) ≠ [] ∧ ∀ x ∈ walk (.inr j),
    nextPoint u slices x = some ((walk (.inr j)).formPerm x)
  /-- The list of a circle begins at its first downward point. -/
  circle_start : ∀ j, Level.StartsFirst (cutDirs u slices) (walk (.inr j))

/-- A word has as many signs as letters. -/
theorem length_signList (w : NonAssocWord Bool) :
    (Level.signList w).length = NonAssocWord.length w := by
  refine WithOne.cases_on w rfl fun t => ?_
  induction t using FreeMagma.recOnMul with
  | ih1 x => rfl
  | ih2 x y hx hy =>
    show (FreeMonoid.toList (NonAssocWord.toFreeMonoid
      ((x : NonAssocWord Bool) * (y : NonAssocWord Bool)))).length = _
    rw [map_mul, FreeMonoid.toList_mul, List.length_append]
    exact congrArg₂ (· + ·) hx hy

namespace TangleDiagram

variable {R} {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)

/-- The short strands of a diagram: one through each point of each cut. -/
abbrev Strand : Type := {x : ℕ × ℕ // x ∈ allPoints u T.slices}

/-- Every point lies on a component. -/
theorem exists_walk (s : T.Strand) : ∃ k, s.1 ∈ T.walk k := by
  rcases List.mem_append.1 (T.exhausts.mem_iff.2 s.2) with h | h <;>
    obtain ⟨l, hl, hs⟩ := List.mem_flatten.1 h <;>
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl <;> exact ⟨_, hs⟩

/-- The component through a point; there is only one (`componentAt_eq`). -/
def componentAt (s : T.Strand) : Fin a ⊕ Fin c := (T.exists_walk s).choose

/-- No point is listed twice. -/
theorem nodup_points : (allPoints u T.slices).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun j _ => List.nodup_range.map fun p q h => (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_range (n := T.slices.length + 1)).imp fun {j k} hjk => ?_
  intro x hx hx'
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨q, -, h⟩ := List.mem_map.1 hx'
  exact hjk (Prod.mk.inj h).1.symm

/-- A point lies on one component only. -/
theorem componentAt_eq (s : T.Strand) {k : Fin a ⊕ Fin c} (hk : s.1 ∈ T.walk k) :
    T.componentAt s = k := by
  obtain ⟨h₁, h₂, hd⟩ := List.nodup_append.1 (T.exhausts.nodup_iff.2 T.nodup_points)
  have hp₁ := List.pairwise_ofFn.1 (List.nodup_flatten.1 h₁).2
  have hp₂ := List.pairwise_ofFn.1 (List.nodup_flatten.1 h₂).2
  have hs : s.1 ∈ T.walk (T.componentAt s) := (T.exists_walk s).choose_spec
  rcases hc : T.componentAt s with i | i <;> rw [hc] at hs <;> rcases k with k | k
  · rcases lt_trichotomy i k with h | h | h
    · exact absurd hk (hp₁ h hs)
    · rw [h]
    · exact absurd hs (hp₁ h hk)
  · exact absurd rfl (hd s.1 (List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hs⟩) s.1
      (List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨k, rfl⟩, hk⟩))
  · exact absurd rfl (hd s.1 (List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨k, rfl⟩, hk⟩) s.1
      (List.mem_flatten.2 ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hs⟩))
  · rcases lt_trichotomy i k with h | h | h
    · exact absurd hk (hp₂ h hs)
    · rw [h]
    · exact absurd hs (hp₂ h hk)

/-- The component through an end point where the tangle is entered or left is an arc. -/
theorem componentAt_ne_inr (s : T.Strand)
    (hs : isEntering u T.slices s.1 = true ∨ isLeaving u T.slices s.1 = true) (j : Fin c) :
    T.componentAt s ≠ .inr j := by
  have key : ∃ i, s.1 ∈ T.walk (.inl i) := by
    rcases hs with hs | hs
    · obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 (T.arc_starts.mem_iff.2
        (List.mem_map_of_mem (List.mem_filter.2 ⟨s.2, hs⟩)))
      exact ⟨i, List.mem_of_mem_head? hi⟩
    · obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 (T.arc_stops.mem_iff.2
        (List.mem_map_of_mem (List.mem_filter.2 ⟨s.2, hs⟩)))
      exact ⟨i, List.mem_of_mem_getLast? hi⟩
  obtain ⟨i, hi⟩ := key
  rw [T.componentAt_eq s hi]
  exact Sum.inl_ne_inr

/-- The cut below the levels carries the word `v`. -/
theorem getD_last : (u :: T.slices.map Level.bottom).getD T.slices.length 1 = v := by
  rw [← T.joins, List.getD_append_right _ _ _ _ (by simp)]
  simp

/-- The point number `p` of the top line. -/
def topPoint (p : Fin (NonAssocWord.length u)) : T.Strand :=
  ⟨(0, p), List.mem_flatMap.2 ⟨0, List.mem_range.2 (Nat.succ_pos _),
    List.mem_map.2 ⟨p, List.mem_range.2 (by simp [cutDirs, length_signList]), rfl⟩⟩⟩

/-- The point number `p` of the bottom line. -/
def bottomPoint (p : Fin (NonAssocWord.length v)) : T.Strand :=
  ⟨(T.slices.length, p), List.mem_flatMap.2 ⟨T.slices.length, List.mem_range.2 (Nat.lt_succ_self _),
    List.mem_map.2 ⟨p, List.mem_range.2 (by
      rw [cutDirs, show ([] : List Bool) = Level.signList 1 from rfl, List.getD_map, T.getD_last,
        length_signList]
      exact p.2), rfl⟩⟩⟩

end TangleDiagram

/-! ### Chord diagrams on the skeleton -/

/-- The series all of whose terms are relations: in each degree combinations of differences of a
diagram and that diagram with the end points on one circle moved one step round it, the highest
becoming the lowest. -/
def seriesRotationRel (a c : ℕ) : Submodule R (CompletedChordAlgebra R (Fin a ⊕ Fin c)) :=
  ⨅ d, (rotationRel R a c d).comap (GradedCompletion.component _ d)

/-- The completed space of chord diagrams on `a` intervals and `c` oriented circles modulo the
four-term relations only: formal series of diagrams on one line for each component, heights
increasing in its direction, where moving the point at which the line of a circle is cut past an
end point changes nothing.

See more: le-murakami-universal-vk p.3
See more: cdm-vassiliev-book p.310
Convention: coefficients in any commutative ring; the intervals are the lines numbered `Sum.inl`, the circles those numbered `Sum.inr`, each cut open at one point; the relations are imposed degree by degree. -/
def TangleSeries (a c : ℕ) : Type _ :=
  CompletedChordAlgebra R (Fin a ⊕ Fin c) ⧸ seriesRotationRel R a c
deriving AddCommGroup, Module R

variable {R} in
/-- The class of a series of diagrams on the lines. -/
def TangleSeries.mk {a c : ℕ} :
    CompletedChordAlgebra R (Fin a ⊕ Fin c) →ₗ[R] TangleSeries R a c :=
  (seriesRotationRel R a c).mkQ

namespace TangleDiagram

variable {R} {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)

section

variable [Algebra ℚ R]

/-- The element of the level `j`, drawn on the strands through the cut above it. -/
def levelValue (Φ : CompletedChordAlgebra R (Fin 3)) (j : Fin T.slices.length) :
    CompletedChordAlgebra R T.Strand :=
  pull R (fun s : T.Strand =>
    if h : s.1.1 = (j : ℕ) ∧ s.1.2 < T.slices[j].shape.width then some ⟨s.1.2, h.2⟩ else none)
    (Level.Shape.value Φ T.slices[j].shape)

/-- The product of the elements of all levels, joined along the components in their directions,
the strands directed downwards turned over. -/
def composite (Φ : CompletedChordAlgebra R (Fin 3)) :
    CompletedChordAlgebra R (Fin a ⊕ Fin c) :=
  glue R (fun s => (T.componentAt s, (T.walk (T.componentAt s)).idxOf s.1))
    (fun s => !isUpAt u T.slices s.1) (List.ofFn (T.levelValue Φ)).prod

/-- The **combinatorial integral `Z_Φ(T)`** of a decomposed parenthesised tangle diagram.  A
crossing gives `exp(±u / 2)` on its two strands, the sign that of the crossing read with both
strands upwards, a maximum or a minimum gives no chord, and a move gives `Φ` for `A (B C)` above
`(A B) C` and `Φ⁻¹` the other way, cabled over the three words; a downward strand is turned over,
with the sign `-1` for each chord end on it; the levels are composed along the components.

See more: le-murakami-universal-vk p.9
See more: le-murakami-universal-vk p.10
See more: cdm-vassiliev-book p.304
Convention: Φ is any element on three strands and the reverse move takes `Ring.inverse Φ`; the levels are pictured with all strands upwards and downward strands turned, which gives the signs of turning the upward ones from downward pictures, as every diagram has an even number of ends. -/
def integral (Φ : CompletedChordAlgebra R (Fin 3)) : TangleSeries R a c :=
  TangleSeries.mk (T.composite Φ)

end

/-- An element `x` on strands placed at some end points, stacked there on a series on the
skeleton: the strand `p` becomes the piece `(q p).2` of the line `(q p).1`, the line itself being
the piece `1`, and it is turned over where `r p` is true. -/
def stackAt {m : ℕ} (q : Fin m → (Fin a ⊕ Fin c) × ℕ) (hq : ∀ p j, (q p).1 ≠ .inr j)
    (r : Fin m → Bool) (x : CompletedChordAlgebra R (Fin m)) :
    TangleSeries R a c →ₗ[R] TangleSeries R a c :=
  Submodule.mapQ _ _
    ((glue R (Sum.elim q fun l => (l, 1)) (Sum.elim r fun _ => false)).comp
      ((LinearMap.mulLeft R (pull R Sum.getLeft? x)).comp (pull R Sum.getRight?).toLinearMap))
    fun z hz => by
      simp only [seriesRotationRel, Submodule.mem_comap, Submodule.mem_iInf] at hz ⊢
      intro d
      by_cases hp : Function.Injective (Sum.elim q fun l => (l, 1))
      · exact glue_mul_mem_rotationRel hp (fun _ => rfl)
          (fun s j h => by rcases s with s | s
                           · exact absurd h (hq s j)
                           · exact congrArg Sum.inr h)
          (fun _ => rfl) x hz d
      · rw [LinearMap.comp_apply, CompletedChordAlgebra.component_glue, ChordAlgebra.glue,
          dif_neg hp]
        exact zero_mem _

/-- The piece on its component of a strand added at an end point: below the component (`0`)
where it is entered, above it (`2`) where it is left. -/
def endPiece (s : T.Strand) (enters : Bool) : (Fin a ⊕ Fin c) × ℕ :=
  (T.componentAt s, if enters then 0 else 2)

/-- **Stacking at the `u`-end**: the action of the completed algebra of chord diagrams on the
points of the top line on series of chord diagrams on the skeleton.  The element is put above the
tangle, as it stands at upward end points; on the strands at downward end points it is moved by
the reversal of orientation of page 4, the antipode: the strand is turned over and each of the `n`
chord ends on it gives a factor `-1`.

See more: cdm-vassiliev-book p.315
See more: le-murakami-universal-vk p.14
See more: le-murakami-universal-vk p.4
Convention: the element is a page picture on upward strands numbered from the left, so at a downward end point it enters through the reversal of a strand, which carries `(-1)^n`; a product acts with its first factor on top. -/
def stackTop (x : CompletedChordAlgebra R (Fin (NonAssocWord.length u))) :
    TangleSeries R a c →ₗ[R] TangleSeries R a c :=
  stackAt (fun p => T.endPiece (T.topPoint p) (!isUpAt u T.slices (0, p)))
    (fun p j => T.componentAt_ne_inr (T.topPoint p) (by
      cases h : isUpAt u T.slices (0, p) <;>
        simp [isEntering, isLeaving, topPoint, h]) j)
    (fun p => !isUpAt u T.slices (0, p)) x

/-- **Stacking at the `v`-end**: the action of the completed algebra of chord diagrams on the
points of the bottom line on series of chord diagrams on the skeleton.  The element is put below
the tangle, as it stands at upward end points; on the strands at downward end points it is moved
by the reversal of orientation of page 4, the antipode: the strand is turned over and each of the
`n` chord ends on it gives a factor `-1`.

See more: cdm-vassiliev-book p.315
See more: le-murakami-universal-vk p.14
See more: le-murakami-universal-vk p.4
Convention: the element is a page picture on upward strands numbered from the left, so at a downward end point it enters through the reversal of a strand, which carries `(-1)^n`; acting on the right: a product acts with its last factor at the bottom. -/
def stackBottom (x : CompletedChordAlgebra R (Fin (NonAssocWord.length v))) :
    TangleSeries R a c →ₗ[R] TangleSeries R a c :=
  stackAt (fun p => T.endPiece (T.bottomPoint p) (isUpAt u T.slices (T.slices.length, p)))
    (fun p j => T.componentAt_ne_inr (T.bottomPoint p) (by
      cases h : isUpAt u T.slices (T.slices.length, p) <;>
        simp [isEntering, isLeaving, bottomPoint, h]) j)
    (fun p => !isUpAt u T.slices (T.slices.length, p)) x

end TangleDiagram

/-- The **connected sum along every component**: from a series `a i` of chord diagrams on one
circle for each component `i` and a series `x` on `k` circles, the series `x` acted on by `a i`
by connected sum along the circle `i`, for all `i` one after another.  The order does not matter.
The integral of a link diagram is normalised in this way by powers of the inverse value at the
unknot.

See more: cdm-vassiliev-book p.159
See more: le-murakami-ohtsuki p.10
Convention: the actions of the algebras of the single circles taken together, on completed spaces of chord diagrams modulo four-term relations alone; the page of Le, Murakami and Ohtsuki joins `ν` to `Ẑ(L)`, here any series `a i` are joined to any series; coefficients in any commutative ring. -/
def connectedSumEach {R : Type*} [CommRing R] {k : ℕ}
    (a : Fin k → ChordDiagram.Space.Completed R 1) (x : ChordDiagram.Space.Completed R k) :
    ChordDiagram.Space.Completed R k :=
  (List.finRange k).foldr (fun i y => ChordDiagram.Space.Completed.connectedSum i (a i) y) x

/-- The **integral of a link diagram normalised by the unknot**: to each component `i` of `D`,
which has `s i` maxima, the power `ν⁻¹ ^ s i` of the inverse of `ν = Z_Φ(H)` is joined by connected
sum, the unknot `H` being the hump.

See more: le-murakami-universal-vk p.10
See more: le-murakami-ohtsuki p.9
Convention: ν is `Kontsevich.ParenthesizedDiagram.humpValue`, the value at the zero-framed unknot with two maxima, so the inverse of the ν of the second page; `Ring.inverse` is the inverse whenever Φ has constant term 1. -/
def unknotNormalizedIntegral {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (D : Kontsevich.ParenthesizedDiagram k) (Φ : CompletedChordAlgebra R (Fin 3)) :
    ChordDiagram.Space.Completed R k :=
  connectedSumEach
    (fun i => Ring.inverse (Kontsevich.ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima i)
    (D.combinatorialIntegral Φ)

end StandardForms.AssociatorIndependence

end
