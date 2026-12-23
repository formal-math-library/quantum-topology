import Canon.Braid.ClosureDiagram
import Canon.Diagram.Linking
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking
import Canon.Lemmas.ReshetikhinTuraev.ClosureDiagramLinking
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.QuantumInvariant.ClosureSurgery.Sanity
import Canon.ReshetikhinTuraev.LinkingMatrix

/-!
# Tests for the linking matrix of a closed braid

Values of `ReshetikhinTuraev.linkingMatrix` on the braid words of the kinked unknots, the Hopf
links, the trefoil, the figure-eight knot, the torus link `T(2, 4)`, the Borromean rings and
some words in which strands change positions, and on a closed braid with the linking data of
Example 1.18 of Beke and Hayden.  Comparison with the linking matrix `Diagram.PD.linkingMatrix`
of the diagram `Braid.closureDiagram` of the closure: on words on two and three strands by
computation, and for every word (`linkingMatrix_eq_closureDiagram`).  Comparison with the link
in space: the entries off the diagonal are the Gauss linking numbers of the closed braid of the
word (`linkingMatrix_eq_linkingNumber`), and the matrix is the linking matrix
`Knot.Link.linkingMatrix` of every framed link in the 3-sphere that is the closure of the word
with its blackboard framing (`linkingMatrix_eq_of_isFramedClosure`); every word has such a closed
braid and such a framed closure, so the two comparisons are about actual links
(`exists_isClosedBraidFrom_linkingNumber_eq`, `exists_isFramedClosure_linkingMatrix_eq`).
General properties: the symmetry, the comparison of the index
set with the cycles of the permutation of the strands, the exactness of the division by two, and
the sum of the entries, which is the exponent sum of the braid (for a knot the framing is the
writhe).  Words that differ by a relation of the braid group, by a free cancellation or by a
conjugation, whose closures are the same framed link, have the same linking matrix.
-/

namespace ReshetikhinTuraev

section Values

/-- Value. The closure of the empty word on `n` strands is the unlink of `n` components, each
with framing `0`: the linking matrix is the zero matrix of size `n`. -/
theorem linkingMatrix_unlink (n : ℕ) :
    linkingMatrix ([] : List (Fin (n - 1) × Bool)) = 0 :=
  linkingMatrix_nil

/-- Value. The closure of the empty word on five strands has five components. -/
theorem linkingMatrix_unlink_card :
    Fintype.card (Component ([] : List (Fin (5 - 1) × Bool))) = 5 ∧
      linkingMatrix ([] : List (Fin (5 - 1) × Bool)) = 0 := by
  decide

/-- Value. The closure of `σ 0` on two strands is the unknot with one positive kink: it has one
component, and the linking matrix is `(1)`, the framing `1`. -/
theorem linkingMatrix_positive_kink :
    Fintype.card (Component ([(0, true)] : List (Fin (2 - 1) × Bool))) = 1 ∧
      linkingMatrix ([(0, true)] : List (Fin (2 - 1) × Bool)) = Matrix.of fun _ _ => 1 := by
  decide

/-- Value. The closure of the inverse of `σ 0` on two strands is the unknot with one negative
kink: the linking matrix is `(-1)`. -/
theorem linkingMatrix_negative_kink :
    Fintype.card (Component ([(0, false)] : List (Fin (2 - 1) × Bool))) = 1 ∧
      linkingMatrix ([(0, false)] : List (Fin (2 - 1) × Bool)) = Matrix.of fun _ _ => -1 := by
  decide

/-- Value. The closure of `σ 0 * σ 0` on two strands is the positive Hopf link: two components
with framings `0` and linking number `1`. -/
theorem linkingMatrix_hopf :
    Fintype.card (Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))) = 2 ∧
      linkingMatrix ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) =
        Matrix.of fun c d => if c = d then 0 else 1 := by
  decide

/-- Value. The closure of the inverse of `σ 0 * σ 0` on two strands is the negative Hopf link:
linking number `-1`, framings `0`. -/
theorem linkingMatrix_negative_hopf :
    linkingMatrix ([(0, false), (0, false)] : List (Fin (2 - 1) × Bool)) =
      Matrix.of fun c d => if c = d then 0 else -1 := by
  decide

/-- Value. The closure of `σ 0 * (σ 0)⁻¹` on two strands has two components with linking
number `0`: the crossings cancel. -/
theorem linkingMatrix_cancel :
    Fintype.card (Component ([(0, true), (0, false)] : List (Fin (2 - 1) × Bool))) = 2 ∧
      linkingMatrix ([(0, true), (0, false)] : List (Fin (2 - 1) × Bool)) = 0 := by
  decide

/-- Value. The closure of `σ 0 ^ 3` on two strands is the right-handed trefoil with its
blackboard framing: one component with framing `3`. -/
theorem linkingMatrix_trefoil :
    Fintype.card
        (Component ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))) = 1 ∧
      linkingMatrix ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) =
        Matrix.of fun _ _ => 3 := by
  decide

/-- Value. The closure of `σ 0 ^ 4` on two strands is the torus link `T(2, 4)`: two components
with linking number `2` and framings `0`. -/
theorem linkingMatrix_torus_two_four :
    linkingMatrix ([(0, true), (0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) =
      Matrix.of fun c d => if c = d then 0 else 2 := by
  decide

/-- Value. The closure of `σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹` on three strands is the figure-eight
knot: one component, and its blackboard framing is `0`. -/
theorem linkingMatrix_figure_eight :
    Fintype.card
        (Component
          ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))) = 1 ∧
      linkingMatrix ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))
        = 0 := by
  decide

/-- Value. The closure of `(σ 0 * (σ 1)⁻¹) ^ 3` on three strands is the Borromean rings: three
components, all framings and all linking numbers `0`. -/
theorem linkingMatrix_borromean :
    Fintype.card
        (Component
          ([(0, true), (1, false), (0, true), (1, false), (0, true), (1, false)] :
            List (Fin (3 - 1) × Bool))) = 3 ∧
      linkingMatrix
        ([(0, true), (1, false), (0, true), (1, false), (0, true), (1, false)] :
          List (Fin (3 - 1) × Bool)) = 0 := by
  decide

/-- Value. In the closure of `σ 0 * σ 1 * σ 1 * (σ 0)⁻¹` on three strands the strand that starts
in position `0` moves to position `1`, winds once around the strand in position `2` and moves
back.  The three components are the strands; the first and the third have linking number `1`
and the other linking numbers vanish.  So a crossing is counted for the strands that meet in it,
not for the positions in which they start. -/
theorem linkingMatrix_moving_strand :
    (linkingMatrix
        ([(0, true), (1, true), (1, true), (0, false)] : List (Fin (3 - 1) × Bool))).submatrix
        (Component.mk _) (Component.mk _) =
      Matrix.of fun a b : Fin 3 => if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1 else 0 := by
  decide

/-- Value. The closure of `σ 0 * σ 0 * σ 1` on three strands has two components: the strand
from position `0`, with framing `0`, and the strands from positions `1` and `2`, which close to
one component with one positive kink, so with framing `1`; their linking number is `1`.  This
word is the word `σ 0 * σ 0` of the Hopf link with one more strand and the letter `σ 1`: the
closure is again the Hopf link, and the blackboard framing of one component has gone up from
`0` to `1`. -/
theorem linkingMatrix_two_components :
    Fintype.card
        (Component ([(0, true), (0, true), (1, true)] : List (Fin (3 - 1) × Bool))) = 2 ∧
      (linkingMatrix ([(0, true), (0, true), (1, true)] : List (Fin (3 - 1) × Bool))).submatrix
          (Component.mk _) (Component.mk _) =
        Matrix.of fun a b : Fin 3 => if a = 0 ∧ b = 0 then 0 else 1 := by
  decide

/-- Value. The closure of `σ 0 * σ 2` on four strands is the unlink of two unknots with one
positive kink each: the linking matrix is the identity matrix of size `2`. -/
theorem linkingMatrix_two_kinks :
    Fintype.card (Component ([(0, true), (2, true)] : List (Fin (4 - 1) × Bool))) = 2 ∧
      linkingMatrix ([(0, true), (2, true)] : List (Fin (4 - 1) × Bool)) = 1 := by
  decide

/-- A braid word on six strands whose closure has the linking data of Example 1.18 of Beke and
Hayden. -/
def threeComponentWord : List (Fin (6 - 1) × Bool) :=
  [(1, true), (2, true), (1, true), (1, true), (2, true), (2, true), (0, true), (0, true),
    (0, true), (0, true), (3, true), (3, false), (4, false)]

/-- Value. A closed braid on six strands with the linking data of Example 1.18 of Beke and
Hayden.  The strands from positions `1`, `2`, `3` close to one component with six positive
crossings with itself, the strand from position `0` winds twice around it, and the strands from
positions `4`, `5` close to an unknot with one negative kink, which crosses the first component
once positively and once negatively.  In the order first, second, third component the linking
matrix has rows `(6, 2, 0)`, `(2, 0, 0)`, `(0, 0, -1)`. -/
theorem linkingMatrix_three_components :
    Fintype.card (Component threeComponentWord) = 3 ∧
      (linkingMatrix threeComponentWord).submatrix
          (fun i : Fin 3 => Component.mk _ (![1, 0, 4] i))
          (fun i : Fin 3 => Component.mk _ (![1, 0, 4] i)) =
        !![6, 2, 0; 2, 0, 0; 0, 0, -1] := by
  decide

end Values

section Diagram

/-- Comparison. For the words `σ 0`, `σ 0 ^ 2`, `(σ 0)⁻¹ ^ 2`, `σ 0 ^ 3` and `σ 0 ^ 4` on two
strands, the linking matrix of the word is the linking matrix `Diagram.PD.linkingMatrix` of the
diagram of its closure, with the strands directed down the braid: the component of the closure
through the position `a` is the component of the diagram through the dart above the first
crossing at that position. -/
theorem linkingMatrix_eq_closureDiagram_two :
    ∀ w ∈ ([[(0, true)], [(0, true), (0, true)], [(0, false), (0, false)],
        [(0, true), (0, true), (0, true)], [(0, true), (0, true), (0, true), (0, true)]] :
        List (List (Fin (2 - 1) × Bool))),
      ∀ (h : 0 < w.length) (a b : Fin 2),
        linkingMatrix w (Component.mk w a) (Component.mk w b) =
          (Braid.closureDiagram w).linkingMatrix (Braid.closureOrientation w)
            ((Braid.closureDiagram w).componentOf (⟨0, h⟩, Braid.dartAt w ⟨0, h⟩ a false))
            ((Braid.closureDiagram w).componentOf (⟨0, h⟩, Braid.dartAt w ⟨0, h⟩ b false)) := by
  decide

/-- Comparison. The same on three strands, for the word `(σ 0 * (σ 1)⁻¹) ^ 3` of the Borromean
rings and for the word `σ 0 * σ 1 * σ 1`, whose closure has a component with a crossing with
itself: the positions `0` and `1` meet the first crossing and the position `2` the second. -/
theorem linkingMatrix_eq_closureDiagram_three :
    ∀ w ∈ ([[(0, true), (1, false), (0, true), (1, false), (0, true), (1, false)],
        [(0, true), (1, true), (1, true)]] : List (List (Fin (3 - 1) × Bool))),
      ∀ (h : 1 < w.length) (a b : Fin 3),
        linkingMatrix w (Component.mk w a) (Component.mk w b) =
          (Braid.closureDiagram w).linkingMatrix (Braid.closureOrientation w)
            ((Braid.closureDiagram w).componentOf
              (if a = 2 then ⟨1, h⟩ else ⟨0, Nat.lt_trans Nat.zero_lt_one h⟩,
                Braid.dartAt w (if a = 2 then ⟨1, h⟩ else ⟨0, Nat.lt_trans Nat.zero_lt_one h⟩)
                  a false))
            ((Braid.closureDiagram w).componentOf
              (if b = 2 then ⟨1, h⟩ else ⟨0, Nat.lt_trans Nat.zero_lt_one h⟩,
                Braid.dartAt w (if b = 2 then ⟨1, h⟩ else ⟨0, Nat.lt_trans Nat.zero_lt_one h⟩)
                  b false)) := by
  decide

/-- Comparison, for every word. **The linking matrix of a braid word is the linking matrix of
the diagram of its closure**, `Diagram.PD.linkingMatrix` of `Braid.closureDiagram w` with the
strands directed down the braid.  The dart above the crossing of the `j`-th letter at one of its
two positions `q` lies on the strand that is in the position `q` after the first `j` letters,
and this strand starts in the position `(Braid.strandPerm (w.take j)).symm q`.  Two such darts
lie on one component of the diagram exactly when their strands lie on one component of the
closure, and the entries of the two matrices at these components are equal. -/
theorem linkingMatrix_eq_closureDiagram {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (j j' : Fin w.length) (q q' : Fin n)
    (hq : q.val = (w.get j).1.val ∨ q.val = (w.get j).1.val + 1)
    (hq' : q'.val = (w.get j').1.val ∨ q'.val = (w.get j').1.val + 1) :
    ((Braid.closureDiagram w).componentOf (j, Braid.dartAt w j q.val false) =
        (Braid.closureDiagram w).componentOf (j', Braid.dartAt w j' q'.val false) ↔
      Component.mk w ((Braid.strandPerm (w.take j.val)).symm q) =
        Component.mk w ((Braid.strandPerm (w.take j'.val)).symm q')) ∧
      linkingMatrix w (Component.mk w ((Braid.strandPerm (w.take j.val)).symm q))
          (Component.mk w ((Braid.strandPerm (w.take j'.val)).symm q')) =
        (Braid.closureDiagram w).linkingMatrix (Braid.closureOrientation w)
          ((Braid.closureDiagram w).componentOf (j, Braid.dartAt w j q.val false))
          ((Braid.closureDiagram w).componentOf (j', Braid.dartAt w j' q'.val false)) :=
  ⟨componentOf_closureDiagram_above_eq_iff w hq hq',
    (linkingMatrix_closureDiagram_above w hq hq').symm⟩

/-- Comparison, for every word and every two darts of the diagram of its closure.  Each dart
lies on the component of a dart above a crossing, so every entry of the linking matrix of the
diagram at two components with crossings is an entry of the linking matrix of the word, the
one that `linkingMatrix_eq_closureDiagram` names. -/
theorem linkingMatrix_eq_closureDiagram_of_dart {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d d' : (Braid.closureDiagram w).Dart) :
    ∃ (j j' : Fin w.length) (q q' : Fin n),
      (q.val = (w.get j).1.val ∨ q.val = (w.get j).1.val + 1) ∧
      (q'.val = (w.get j').1.val ∨ q'.val = (w.get j').1.val + 1) ∧
      (Braid.closureDiagram w).componentOf d =
        (Braid.closureDiagram w).componentOf (j, Braid.dartAt w j q.val false) ∧
      (Braid.closureDiagram w).componentOf d' =
        (Braid.closureDiagram w).componentOf (j', Braid.dartAt w j' q'.val false) ∧
      (Braid.closureDiagram w).linkingMatrix (Braid.closureOrientation w)
          ((Braid.closureDiagram w).componentOf d) ((Braid.closureDiagram w).componentOf d') =
        linkingMatrix w (Component.mk w ((Braid.strandPerm (w.take j.val)).symm q))
          (Component.mk w ((Braid.strandPerm (w.take j'.val)).symm q')) := by
  obtain ⟨j, q, hq, hd⟩ := exists_componentOf_eq_above w d
  obtain ⟨j', q', hq', hd'⟩ := exists_componentOf_eq_above w d'
  refine ⟨j, j', q, q', hq, hq', hd, hd', ?_⟩
  rw [hd, hd']
  exact linkingMatrix_closureDiagram_above w hq hq'

end Diagram

section ClosedBraid

open scoped Manifold

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The components of the closed braid of a word correspond one-to-one to the indices of the
linking matrix: the component `c`, which starts in the slot `f c`, goes to the cycle of
`f c`. -/
theorem bijective_component_mk_of_isClosedBraidFrom {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosedBraidFrom w f L) :
    Function.Bijective fun c : Fin m => Component.mk w (f c) := by
  constructor
  · intro c c' hc
    obtain ⟨c₀, -, huniq⟩ := h.1 (f c')
    have h1 : c = c₀ := huniq c ((Component.mk_eq_mk_iff w _ _).1 hc)
    have h2 : c' = c₀ := huniq c' (Equiv.Perm.SameCycle.refl _ _)
    rw [h1, h2]
  · intro x
    obtain ⟨k, rfl⟩ := Component.mk_surjective w x
    obtain ⟨c, hc, -⟩ := h.1 k
    exact ⟨c, (Component.mk_eq_mk_iff w _ _).2 hc⟩

/-- Comparison with the link in space. **The entries of the linking matrix off the diagonal are
the Gauss linking numbers of the closed braid**: if `L` is the closed braid in `ℝ³` of the word
`w` whose component `c` starts in the slot `f c`, the components of `L` correspond one-to-one to
the indices of the linking matrix of `w`, the component `c` going to the cycle of `f c`, and
the entry at the cycles of two different components is their linking number
`Knot.Link.linkingNumber`. -/
theorem linkingMatrix_eq_linkingNumber {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosedBraidFrom w f L) :
    (Function.Bijective fun c : Fin m => Component.mk w (f c)) ∧
      ∀ a b : Fin m, a ≠ b →
        linkingMatrix w (Component.mk w (f a)) (Component.mk w (f b)) = L.linkingNumber a b :=
  ⟨bijective_component_mk_of_isClosedBraidFrom h,
    fun _ _ hab => (linkingNumber_eq_linkingMatrix h hab).symm⟩

/-- Comparison with the linking matrix of a framed link. **The linking matrix of a word is the
linking matrix of its framed closure**: if the framed link `L` in the 3-sphere is the closure of
the word `w` with its blackboard framing, its component `c` being the cycle `e c`
(`Braid.IsFramedClosure`), then the linking matrix `Knot.Link.linkingMatrix` of `L`, which has
the framings on the diagonal and the linking numbers in the 3-sphere off it, is the linking
matrix of the word. -/
theorem linkingMatrix_eq_of_isFramedClosure
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (h : Braid.IsFramedClosure w L e) (a b : Fin m) :
    L.toLink.linkingMatrix L.framing a b = linkingMatrix w (e a) (e b) := by
  obtain ⟨f, L₀, hf, hiso, he, hfr⟩ := h
  change (if a = b then L.framing a else L.toLink.sphereLinkingNumber a b) = _
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, hfr a]
  · rw [if_neg hab, Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso a b,
      linkingNumber_eq_linkingMatrix hf hab, he a, he b]

/-- The comparison with the link in space is about an actual link: every word `w` has a closed
braid in `ℝ³`, and the entries of the linking matrix of `w` off the diagonal are the Gauss
linking numbers of the components of this link. -/
theorem exists_isClosedBraidFrom_linkingNumber_eq (w : List (Fin (n - 1) × Bool)) :
    ∃ (m : ℕ) (f : Fin m → Fin n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      Braid.IsClosedBraidFrom w f L ∧
        (Function.Bijective fun c : Fin m => Component.mk w (f c)) ∧
        ∀ a b : Fin m, a ≠ b →
          linkingMatrix w (Component.mk w (f a)) (Component.mk w (f b)) = L.linkingNumber a b := by
  obtain ⟨L, f, hf⟩ := Braid.ClosedBraid.exists_isClosedBraid w
  exact ⟨_, f, L, hf, linkingMatrix_eq_linkingNumber hf⟩

/-- The comparison with framed links is about an actual framed link: every word `w` has a
framed closure in the 3-sphere, and the linking matrix of this framed link is the linking matrix
of `w`. -/
theorem exists_isFramedClosure_linkingMatrix_eq (w : List (Fin (n - 1) × Bool)) :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (e : Fin m → Component w), Braid.IsFramedClosure w L e ∧
        ∀ a b : Fin m, L.toLink.linkingMatrix L.framing a b = linkingMatrix w (e a) (e b) := by
  obtain ⟨m, L, e, h⟩ := Braid.exists_isFramedClosure w
  exact ⟨m, L, e, h, linkingMatrix_eq_of_isFramedClosure h⟩

end ClosedBraid

section Properties

/-- The linking matrix of a closed braid is symmetric. -/
theorem linkingMatrix_symm {n : ℕ} (w : List (Fin (n - 1) × Bool)) (c d : Component w) :
    linkingMatrix w c d = linkingMatrix w d c :=
  linkingMatrix_apply_comm w c d

/-- The index set of the linking matrix is the set of cycles of the permutation of the strands
of the word, the permutation whose cycles are the components of the closed braid: two positions
give the same index exactly when they lie in the same cycle of `Braid.strandPerm`, and every
index comes from a position. -/
theorem linkingMatrix_index_iff_sameCycle {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (∀ a b : Fin n, Component.mk w a = Component.mk w b ↔
        (Braid.strandPerm w).SameCycle a b) ∧
      (∀ c d : Component w, ∃ a b : Fin n, Component.mk w a = c ∧ Component.mk w b = d ∧
        linkingMatrix w (Component.mk w a) (Component.mk w b) = linkingMatrix w c d) := by
  refine ⟨fun a b => Component.mk_eq_mk_iff w a b, fun c d => ?_⟩
  obtain ⟨a, rfl⟩ := Component.mk_surjective w c
  obtain ⟨b, rfl⟩ := Component.mk_surjective w d
  exact ⟨a, b, rfl, rfl, rfl⟩

/-- The division by two is exact: twice an entry of the linking matrix is the signed number of
crossings between a strand of the first component and a strand of the second, a crossing of
two strands of one component being counted twice.  So an entry off the diagonal is half the
signed number of crossings between the two components, their linking number, and nothing is
rounded. -/
theorem two_mul_linkingMatrix_apply {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (c d : Component w) :
    2 * linkingMatrix w c d =
      ∑ a, ∑ b, if Component.mk w a = c ∧ Component.mk w b = d then crossing w a b else 0 :=
  two_mul_linkingMatrix w c d

/-- The entries of the linking matrix of a closed braid add up to the exponent sum of the
braid, the writhe of the diagram of the closed braid: every crossing of the diagram is counted
once, in the framing of a component or in the linking number of two components, which occurs
twice in the matrix. -/
theorem sum_linkingMatrix_eq_exponentSum {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (∑ c, ∑ d, linkingMatrix w c d) =
      Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  rw [sum_sum_linkingMatrix, Braid.BraidGroup.toAdd_exponentSum_mk]

/-- When the closure of a braid word is a knot, its linking matrix is the `1 × 1` matrix whose
entry is the exponent sum of the braid: the blackboard framing of a knot diagram is its
writhe. -/
theorem linkingMatrix_eq_exponentSum_of_card_eq_one {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (h : Fintype.card (Component w) = 1) (c d : Component w) :
    linkingMatrix w c d =
      Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h
  rw [← sum_linkingMatrix_eq_exponentSum, Fintype.sum_eq_single x fun y hy => absurd (hx y) hy,
    Fintype.sum_eq_single x fun y hy => absurd (hx y) hy, hx c, hx d]

/-- The two sides of the braid relation `σ 0 * σ 1 * σ 0 = σ 1 * σ 0 * σ 1`, between two other
letters, have closures with the same linking matrix. -/
theorem linkingMatrix_braid_relation :
    ∀ a b : Fin 3,
      linkingMatrix
          ([(1, false), (0, true), (1, true), (0, true), (0, true)] : List (Fin (3 - 1) × Bool))
          (Component.mk _ a) (Component.mk _ b) =
        linkingMatrix
          ([(1, false), (1, true), (0, true), (1, true), (0, true)] : List (Fin (3 - 1) × Bool))
          (Component.mk _ a) (Component.mk _ b) := by
  decide

/-- Exchanging the commuting letters `σ 0` and `σ 2` in a word on four strands does not change
the linking matrix of the closure. -/
theorem linkingMatrix_far_commutation :
    ∀ a b : Fin 4,
      linkingMatrix
          ([(1, true), (0, true), (2, true), (1, true)] : List (Fin (4 - 1) × Bool))
          (Component.mk _ a) (Component.mk _ b) =
        linkingMatrix
          ([(1, true), (2, true), (0, true), (1, true)] : List (Fin (4 - 1) × Bool))
          (Component.mk _ a) (Component.mk _ b) := by
  decide

/-- Inserting a letter and its inverse in a word does not change the linking matrix of the
closure. -/
theorem linkingMatrix_free_cancellation :
    ∀ a b : Fin 3,
      linkingMatrix
          ([(0, true), (1, true), (1, false), (0, true), (1, true)] : List (Fin (3 - 1) × Bool))
          (Component.mk _ a) (Component.mk _ b) =
        linkingMatrix ([(0, true), (0, true), (1, true)] : List (Fin (3 - 1) × Bool))
          (Component.mk _ a) (Component.mk _ b) := by
  decide

/-- The closure of a conjugate is the same framed link: the closure of
`σ 1 * (σ 0 * σ 0 * σ 1) * (σ 1)⁻¹` has the linking matrix of the closure of `σ 0 * σ 0 * σ 1`,
the strand that starts in position `a` of the conjugate being the strand that starts in the
position to which the first letter `σ 1` moves `a`. -/
theorem linkingMatrix_conjugate :
    ∀ a b : Fin 3,
      linkingMatrix
          ([(1, true), (0, true), (0, true), (1, true), (1, false)] : List (Fin (3 - 1) × Bool))
          (Component.mk _ a) (Component.mk _ b) =
        linkingMatrix ([(0, true), (0, true), (1, true)] : List (Fin (3 - 1) × Bool))
          (Component.mk _ (Equiv.swap 1 2 a)) (Component.mk _ (Equiv.swap 1 2 b)) := by
  decide

/-- Non-example. The linking matrix of the Hopf link is not zero, and it is not a diagonal
matrix: the Hopf link is not an unlink of framed unknots. -/
theorem linkingMatrix_hopf_ne_zero :
    linkingMatrix ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ≠ 0 ∧
      linkingMatrix ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ≠
        Matrix.of fun c d =>
          if c = d then linkingMatrix ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) c c
          else 0 := by
  decide

/-- Non-example. The two trefoils have different linking matrices: the closure of `σ 0 ^ 3` has
framing `3` and the closure of its inverse has framing `-3`. -/
theorem linkingMatrix_mirror_trefoil :
    linkingMatrix ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) =
      Matrix.of fun _ _ => -3 := by
  decide

end Properties

end ReshetikhinTuraev
