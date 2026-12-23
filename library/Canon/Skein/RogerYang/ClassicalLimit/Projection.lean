/-
The map from the skein algebra of arcs and links onto its classical limit.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.ChangeOfCoefficients
import Canon.Skein.RogerYang.ClassicalLimit
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The map of Roger and Yang onto the classical limit

A change of coefficients that sends `q ^ (1/2)` to `1` and each puncture variable to itself gives
a semilinear map from the skein module of arcs and links to the classical limit, a link going to
its class.  Over `ℂ⟦h⟧[v^±]` with `h ↦ 0` this is the map `p` of Roger and Yang.

## Main definition

* `Skein.RogerYang.ClassicalLimit.projection o f hs hu`: the map `p`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.RogerYang

open FurtherTheory.RogerYang

attribute [local instance] LinkClass.monoid

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  (o : Manifold.Orientation (𝓡 2) Sbar)

/-- The map `p` from the skein module of arcs and links to the classical limit.  A change of
coefficients `f` with `f s = 1` and `f (u' v) = u v` acts on the scalars, and the class of a link
goes to the class of the same link.

See more: roger-yang-skein-algebra-arcs p.9
Convention: `h ↦ 0`, `v^± ↦ v^±` is any ring map `f` with `f s = 1`, `f (u' v) = u v`; the domain is the skein module, whose stacking product `p` turns into the product (proved, not data); the projection of a link is its class in `ClassicalLimit`, the model of the algebra of curves. -/
def ClassicalLimit.projection {R' R : Type*} [CommRing R'] [CommRing R] (f : R' →+* R)
    {s : R'ˣ} {u' : V → R'ˣ} {u : V → Rˣ} (hs : f s = 1) (hu : ∀ v, f (u' v) = u v) :
    SkeinModule o R' s u' →ₛₗ[f] ClassicalLimit o R u :=
  (Submodule.span R' (relators o R' s u')).liftQ
    ((RingQuot.mkAlgHom R _).toLinearMap.comp <|
      (MonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap.comp <|
        Finsupp.mapRange.linearMap f.toSemilinearMap)
    (Submodule.span_le.2 fun _ hx => (RingQuot.mkAlgHom_rel R (by
      rw [sub_zero]; exact mapRange_mem_relators o f hs hu hx)).trans (map_zero _))

end Skein.RogerYang
