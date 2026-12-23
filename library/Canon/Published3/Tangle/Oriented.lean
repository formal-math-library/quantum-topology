/-
Oriented tangles between standard end points, their isotopy classes and the reversal of their
components.
-/
import Canon.Tangle.Isotopy
import Canon.Tangle.EndWord
import Canon.Lemmas.Tangle.CarrierReparam

/-!
# Oriented tangles between standard end points

An `(n, m)`-tangle consists of arcs and closed curves in the slab `ℝ² × [0, 1]`, the arcs ending at
the points `1, …, n` of the bottom line and the points `1, …, m` of the top line.  Its components
are oriented.  The file forms the set of these tangles, their isotopy as an equivalence relation,
and the operation that reverses the orientation of chosen components; two oriented tangles with the
same end points are isotopic as unoriented tangles when some reversal of components makes them
isotopic.

The tangles are those of `TangleB`, in a box of height `1`, and their isotopy is
`TangleB.IsotopicB`.

## Main definitions

* `Published3.OrientedTangle n m`: the oriented `(n, m)`-tangles.
* `Published3.OrientedTangle.isotopySetoid n m`: isotopy of these tangles.
* `Published3.OrientedTangle.reverseComponents`: the reversal of some components.
* `Published3.OrientedTangle.IsotopicUnoriented`: isotopy of the underlying unoriented tangles.

## See more

* S. Cautis, J. Kamnitzer, *Knot homology via derived categories of coherent sheaves I, SL(2)
  case*, Section 4
* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, Section 1.7
-/

open Set

namespace Published3

/-- The oriented `(n, m)`-tangles: the tangles with any number of arcs and any number of closed
components in the slab between the planes `z = 0` and `z = 1` whose arcs have the end points
`(1, 0, 0), …, (n, 0, 0)` in the bottom plane and `(1, 0, 1), …, (m, 0, 1)` in the top plane.  The
end points of the arcs of a tangle are pairwise distinct, so each of these `n + m` points is the end
of exactly one arc, and there are `(n + m) / 2` arcs.  Every component is oriented by its parameter.

See more: cautis-kamnitzer-knot-homology-derived p.15
Convention: the slab is read as a box of height 1 and of any width, with `y` between -1 and 1. -/
structure OrientedTangle (n m : ℕ) where
  /-- The number of arcs. -/
  arcs : ℕ
  /-- The number of closed components. -/
  circles : ℕ
  /-- The tangle in a box. -/
  tangle : TangleB arcs circles
  /-- The height of the box. -/
  height_eq : tangle.height = 1
  /-- The end points of the arcs. -/
  range_endPoint : range tangle.endPoint =
    (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 n ∪
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 m

namespace OrientedTangle

variable {n m : ℕ}

/-- The tangle in a box of an oriented tangle, together with the numbers of its arcs and of its
closed components. -/
def toSigma (T : OrientedTangle n m) : Σ a c : ℕ, TangleB a c :=
  ⟨T.arcs, T.circles, T.tangle⟩

/-- Isotopy of oriented `(n, m)`-tangles, as an equivalence relation on the set of these tangles;
its classes are the isotopy classes of `(n, m)`-tangles.  Isotopic tangles have the same numbers of
arcs and of closed components, and one is deformed into the other through a smooth family of tangles
whose end points do not move, up to orientation-preserving changes of parametrisation and a
rescaling of the box in which it is given.

See more: cdm-vassiliev-book p.28 -/
def isotopySetoid (n m : ℕ) : Setoid (OrientedTangle n m) where
  r T T' := ∃ (a c : ℕ) (S S' : TangleB a c),
    T.toSigma = ⟨a, c, S⟩ ∧ T'.toSigma = ⟨a, c, S'⟩ ∧ S.IsotopicB S'
  iseqv := by
    refine ⟨fun T => ⟨_, _, _, _, rfl, rfl, .refl _⟩, ?_, ?_⟩
    · rintro T T' ⟨a, c, S, S', h, h', hi⟩
      exact ⟨a, c, S', S, h', h, hi.symm⟩
    · rintro T T' T'' ⟨a, c, S, S', h, h', hi⟩ ⟨a₂, c₂, S₂, S₂', h₂, h₂', hi₂⟩
      obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1 (h'.symm.trans h₂)
      obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₃)
      obtain rfl := eq_of_heq h₃
      exact ⟨a, c, S, S₂', h, h₂', hi.trans hi₂⟩

/-- The oriented tangle obtained from `T` by reversing the orientation of some of its components:
of the arcs `i` with `s i = true` and of the closed components `j` with `r j = true`.  These are run
through backwards; the other components are unchanged.

See more: cdm-vassiliev-book p.257 -/
def reverseComponents (T : OrientedTangle n m) (s : Fin T.arcs → Bool) (r : Fin T.circles → Bool) :
    OrientedTangle n m where
  arcs := T.arcs
  circles := T.circles
  tangle := T.tangle.reverse s r
  height_eq := T.height_eq
  range_endPoint := by
    have key : ∀ e, (T.tangle.reverse s r).endPoint e =
        T.tangle.endPoint (e.1, e.2 ^^ s e.1) := by
      rintro ⟨i, b⟩
      show T.tangle.arc i (TangleB.revParam (s i) (if b then 1 else 0)) =
        T.tangle.arc i (if (b ^^ s i) = true then 1 else 0)
      cases b <;> cases s i <;> simp [TangleB.revParam]
    refine Eq.trans (Subset.antisymm ?_ ?_) T.range_endPoint
    · rintro _ ⟨e, rfl⟩
      exact ⟨_, (key e).symm⟩
    · rintro _ ⟨e, rfl⟩
      exact ⟨(e.1, e.2 ^^ s e.1), by rw [key]; simp⟩

/-- The oriented tangles `T` and `T'` are isotopic as unoriented tangles: after the reversal of some
of the components of `T` they are isotopic as oriented tangles.

See more: cdm-vassiliev-book p.28
See more: khovanov-functor-valued-tangles p.27 -/
def IsotopicUnoriented (T T' : OrientedTangle n m) : Prop :=
  ∃ (s : Fin T.arcs → Bool) (r : Fin T.circles → Bool),
    (isotopySetoid n m).r (T.reverseComponents s r) T'

end OrientedTangle

end Published3
