/-
Replacing the strands of chord diagrams by copies of themselves.
-/
import Canon.Lemmas.StrandChord.FourTerm

/-!
# Cabling of chord diagrams on strands

A map `f : κ → Option ι` of strands tells over which strand of `ι`, if any, each strand of `κ`
lies.  The algebra map `ChordAlgebra.pull R f` sends a chord diagram on the strands `ι` to the
sum of its liftings to the strands `κ`.  Doubling a strand, deleting a strand, permuting the
strands and adding a strand without end points are of this form.
-/

namespace StrandChord

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- The sum of the classes of the liftings of a diagram along a map of strands; it is
multiplicative for stacking. -/
noncomputable def liftSum (f : κ → Option ι) : Diagram ι →* ChordAlgebra R κ where
  toFun D := ((D.lifts f).map (of R κ)).sum
  map_one' := liftSum_one R f
  map_mul' := liftSum_mul R f

/-- `pull R f`, for a map of strands `f : κ → Option ι`, is the algebra map from chord diagrams
on the strands `ι` to chord diagrams on the strands `κ` that replaces each strand `j` by the
strands `a` with `f a = some j`, copies of `j`, and sends a diagram to the sum of all its
liftings to the new strands.  A strand `a` with `f a = none` is a new strand without end
points, and a diagram with an end point on a strand that has no copy is sent to `0`.

See more: cdm-vassiliev-book p.273
Convention: `f` is any map from the new strands to the old ones or to `none`, where the source replaces the strand `i` by `n_i` copies; a strand over `none` is new, without end points; a diagram with an end point on a strand without copy has no lifting and goes to 0; the default of `ofRaw` is not reached. -/
noncomputable def pull (f : κ → Option ι) : ChordAlgebra R ι →ₐ[R] ChordAlgebra R κ :=
  lift R ι (liftSum R f) (lift_rel R (liftSum R f) fun _ _ _ r hpq => liftSum_fourTerm R f hpq r)

end ChordAlgebra

end StrandChord
