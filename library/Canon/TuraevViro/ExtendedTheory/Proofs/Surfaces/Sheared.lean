/-
A triangulated surface read through a shear.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Copy
import Canon.TuraevViro.Extended.TriangulatedBordism
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.ShearOrdering

/-!
# Shearing a triangulated surface

A homeomorphism of the realisation which fixes the vertices and keeps the positive orderings of a
triangulated surface gives a triangulated surface with the same closure by discs.  Shears by
families which are of class `C¹` with positive derivative off height `0` are such homeomorphisms.

## Main definitions

* `TuraevViro.Surfaces.reparametriseSurface`: the surface read through a homeomorphism.

## Main results

* `TuraevViro.Surfaces.exists_sheared`: the sheared surface.
-/

open Function Set AbstractSimplicialComplex BordismB
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

/-- A vertex that is fixed stays in its place. -/
theorem simplex_singleton_reparametrise {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {e : T.complex.stdRealization ≃ₜ T.complex.stdRealization} {v : Fin T.numVertices}
    (h : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace {v} → e y = y) :
    (reparametrise T e).simplex {v} = T.simplex {v} := by
  ext z
  constructor <;> rintro ⟨y, hy, rfl⟩
  · exact ⟨y, hy, (congrArg T.toHomeomorph (h y hy)).symm⟩
  · exact ⟨y, hy, congrArg T.toHomeomorph (h y hy)⟩

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N}

/-- **The surface read through a homeomorphism** that keeps the vertices and the positive
orderings. -/
abbrev reparametriseSurface (T : SurfaceTriangulation reversed S p)
    (e : T.triangulation.complex.stdRealization ≃ₜ T.triangulation.complex.stdRealization)
    (hv : ∀ v, (reparametrise T.triangulation e).simplex {v} = T.triangulation.simplex {v})
    (hP : {s : Fin 3 → Fin T.triangulation.numVertices |
        T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s} =
      {s | (reparametrise T.triangulation e).IsPositiveOrdering
        (orientBy reversed S.orientation) s}) : SurfaceTriangulation reversed S p where
  triangulation := reparametrise T.triangulation e
  smooth := fun s hs => ⟨(T.smooth s hs).1, fun h => ((T.smooth s hs).2 h).imp fun v hv =>
    ⟨hv.1, (Set.ext_iff.1 hP v).1 hv.2⟩⟩
  marked := T.marked
  simplex_marked := fun j => (hv _).trans (T.simplex_marked j)
  closure := ShortProofs.TuraevViroExtended.copyClosure hP T.closure

/-- **The sheared surface.** -/
theorem exists_sheared (T : SurfaceTriangulation reversed S p)
    {E : Finset (Fin T.triangulation.numVertices × Fin T.triangulation.numVertices)}
    {F : Fin T.triangulation.numVertices × Fin T.triangulation.numVertices → ℝ → ℝ → ℝ}
    (hS : IsShear T.triangulation.complex E F)
    (hF : ∀ p ∈ E, ∀ r s, 0 < r → ∃ D : ℝ, 0 < D ∧ ContDiffAt ℝ 1 (uncurry (F p)) (r, s) ∧
      HasDerivAt (F p r) D s)
    {e : T.triangulation.complex.stdRealization ≃ₜ T.triangulation.complex.stdRealization}
    (he : ∀ y, (e y : Fin T.triangulation.numVertices → ℝ) = shearMap E F y) :
    ∃ T' : SurfaceTriangulation reversed S p, T'.triangulation = reparametrise T.triangulation e :=
  ⟨reparametriseSurface T e (fun _ => simplex_singleton_reparametrise fun y hy => Subtype.ext
      ((he y).trans (hS.map_eq_self hy fun q hq h₁ h₂ => hS.ne q hq
        ((Finset.mem_singleton.1 h₁).trans (Finset.mem_singleton.1 h₂).symm))))
    (Set.ext fun s => (hS.isPositiveOrderingOver_iff hF he le_rfl s).symm), rfl⟩

end TuraevViro.Surfaces
