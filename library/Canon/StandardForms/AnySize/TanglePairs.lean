import Canon.FurtherTheorems.TangleHypothesis.Pairs

/-!
# The two values of a functor out of the delooped tangles, for targets of any size

The framed `k`-dimensional tangles in `ℝ^m × ℝ^k`, delooped `m` times, form a small
`(∞, m + k)`-category with a distinguished object, the empty tangle, and the point `{0}` of `ℝ^m` is
an `m`-fold endomorphism of it.  The tangles are lifted, level by level, to the universe `w` of an
`(∞, m + k)`-category `C`.  A functor from the lifted tangles to `C` has two values of interest: an
object of `C` and an `m`-fold endomorphism of this object.  This file defines the space of such
pairs and the map that sends a functor to its pair.

## Main definitions

* `StandardForms.AnySize.liftedPairSpace m k C`: the pairs of an object of `C` and an `m`-fold
  endomorphism of it.
* `StandardForms.AnySize.liftedEvPair m k C`: evaluation of functors out of the lifted tangles at
  the distinguished object and at the point.
-/

universe w

open CategoryTheory HigherBord HigherCat HigherTangle FurtherTheorems.TangleHypothesis

namespace StandardForms.AnySize

variable (m k : ℕ)

/-- The boundary of the `m`-cell in the universe `w`, mapped to the lifted families of intervals:
the faces of the framed point `{0}` of `ℝ^m` are empty tangles, and these are their intervals. -/
noncomputable def liftedBoundaryIntervals :
    representableBoundary.{w} (cellIndex (m + k) m) ⟶ IntN (m + k) ⋙ SSet.uliftFunctor.{w, 0} :=
  representableBoundaryι _ ≫ representable.desc (C := IntN (m + k) ⋙ SSet.uliftFunctor.{w, 0})
    (ULift.up (Tang.pointIntervals m k))

/-- On the boundary of the `m`-cell the map that classifies the lifted point runs through the lifted
empty tangles. -/
theorem boundaryι_comp_desc_point :
    representableBoundaryι.{w} (cellIndex (m + k) m) ≫
        representable.desc (C := Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0})
          (ULift.up (Tang.point 0 m k)) =
      liftedBoundaryIntervals m k ≫
        Functor.whiskerRight (Tang.empty 0 m k) SSet.uliftFunctor.{w, 0} := by
  ext K L f
  exact congrArg ULift.up (congrArg (fun t => (t.app K).app L ⟨ULift.up f.1.down, f.2⟩)
    (Tang.cellBoundary_point 0 m k))

/-- The space of the pairs `(1, η)` of an object `1` of an `(∞, m + k)`-category `C`, of any
universe, and an object `η` of `Ω^m C`, that is, an `m`-fold endomorphism `η` of `1`.  A vertex of
it consists of
* an `m`-morphism `η` of `C`, as a coherent map from the `m`-cell to `C`,
* an object `1` of `C`, as a coherent map to `C` from the lifted families of intervals
  `IntN (m + k)`: the levels of `IntN (m + k)` are contractible, and for every `C` evaluation at any
  family of intervals is a weak homotopy equivalence from these maps to the objects of `C`,
* a path from the boundary of `η` to the boundary all of whose cells are the object `1`.

So the pairs with a given object `x` are the space `HigherCat.kEnd m C x` of the `m`-fold
endomorphisms of `x`.  For `m = 0` the boundary is empty, and `η` is any object of `C`.  The levels
of an `(∞, m + k)`-category `C` are Kan complexes, so that the space is a homotopy pullback, and it
is equivalent to the one in which `1` is an object of `C` itself.

See more: lurie-classification-tft-cobordism-hypothesis p.107

Convention: an object of C is a coherent map to C from the lifted IntN, the base of the lifted tangles: its levels are contractible, so these maps are equivalent to the objects of C; C is any (m+k)-uple simplicial space, in any universe, the source's complete (m+k)-fold Segal, with Kan complexes as levels. -/
noncomputable abbrev liftedPairSpace (C : NUpleSimplicialSpace.{w} (m + k)) : SSet.{w} :=
  hoPullback (coherentNat.precomp (representableBoundaryι (cellIndex (m + k) m)) C)
    (coherentNat.precomp (liftedBoundaryIntervals m k) C)

/-- The pair `(1, η)` of a functor `Z` to an `(∞, m + k)`-category `C`, of any universe, from the
`m`-fold delooping of the framed `k`-dimensional tangles in `ℝ^m × ℝ^k`, lifted to this universe.
The object `1` is the value of `Z` at the distinguished object, its restriction to the lifted empty
tangles.  The endomorphism `η` of `1` is the value of `Ω^m Z` at the lift of the point `{0}` of
`ℝ^m` with its standard framing.  The boundary of this point is empty, so that the boundary of `η`
is constant at `1`.

The map goes from the space of objects of the `(∞, m + k)`-category of functors to the space of
pairs.

See more: lurie-classification-tft-cobordism-hypothesis p.107

Convention: m = n - k; the delooping is the (m+k)-uple simplicial space Tang 0 m k, not completed, its small spaces lifted to the universe of C; C is any (m+k)-uple simplicial space; this is the map Z ↦ (1, η) alone, that it is an equivalence for C with adjoints is a theorem. -/
noncomputable def liftedEvPair (C : NUpleSimplicialSpace.{w} (m + k)) :
    (functorCategory (Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0}) C).core ⟶ liftedPairSpace m k C :=
  functorCategory.toMap _ C ≫ hoPullback.lift
    (a := coherentNat.precomp (representable.desc (ULift.up (Tang.point 0 m k))) C)
    (b := coherentNat.precomp (Functor.whiskerRight (Tang.empty 0 m k) SSet.uliftFunctor.{w, 0}) C)
    (by rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, boundaryι_comp_desc_point])

end StandardForms.AnySize
