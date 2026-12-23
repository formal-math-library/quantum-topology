/-
A triangulated surface moved by a diffeomorphism which fixes the circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.Reposition
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Surface

/-!
# Triangulated surfaces under diffeomorphisms fixing the circles

A diffeomorphism which preserves the orientation and fixes the circles pointwise, without
necessarily respecting the collars, carries a triangulation with marked points to another on the
same complex.  If it is the end of an isotopy of an isomorphism `q`, fixed on the circles, then a
cobordism triangulated into the triangulation carried by `q` is triangulated into the moved one.

## Main definitions

* `ShortProofs.TuraevViroExtended.movedSurface`: the moved triangulation.

## Main results

* `ShortProofs.TuraevViroExtended.exists_repositioned_movedSurface`: the isotopy absorbed.
-/

open Set Function BordismB TuraevViro
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S₀ U : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}

/-- A diffeomorphism preserving the orientations of two surfaces preserves them both reversed. -/
theorem preserves_orientBy_diffeomorph (L : S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ U.carrier)
    (hL : S.orientation.Preserves U.orientation L) :
    (orientBy reversed S.orientation).Preserves (orientBy reversed U.orientation) L := by
  cases reversed
  · exact hL
  · exact preserves_orientBy hL

variable (T : SurfaceTriangulation reversed S p)
  (L : S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ U.carrier)
  (hL : S.orientation.Preserves U.orientation L)
  (hfix : ∀ y, L (S.outCollar (⟨0, le_rfl⟩, y)) = U.outCollar (⟨0, le_rfl⟩, y))

include hL in
/-- The moved triangulation has the positive orderings of the given one. -/
theorem positiveOrderings_moved :
    {s : Fin 3 → Fin T.triangulation.numVertices |
        T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s} =
      {s | (T.triangulation.mapHomeomorph L.toHomeomorph).IsPositiveOrdering
        (orientBy reversed U.orientation) s} :=
  Set.ext fun s => (isPositiveOrderingOver_mapHomeomorph_iff T.triangulation L.toHomeomorph L
    (preserves_orientBy_diffeomorph L hL) (fun _ => rfl) s).symm

/-- The triangulation of `U` moved from that of `S` by `L`: the same complex, marked vertices
and discs. -/
def movedSurface : SurfaceTriangulation reversed U p where
  triangulation := T.triangulation.mapHomeomorph L.toHomeomorph
  smooth := isSmoothlyOrientable_mapHomeomorph T.triangulation L.toHomeomorph L
    (preserves_orientBy_diffeomorph L hL) (fun _ => rfl) T.smooth
  marked := T.marked
  simplex_marked j := by
    calc (T.triangulation.mapHomeomorph L.toHomeomorph).simplex {T.marked j}
        = L '' T.triangulation.simplex {T.marked j} :=
          (Set.image_image L T.triangulation.toHomeomorph _).symm
      _ = {L (S.outCollar (⟨0, le_rfl⟩, p j))} := by rw [T.simplex_marked j, Set.image_singleton]
      _ = {U.outCollar (⟨0, le_rfl⟩, p j)} := by rw [hfix]
  closure := copyClosure (positiveOrderings_moved T L hL) T.closure

/-- The homeomorphism of the moved triangulation is that of the given one followed by `L`. -/
theorem movedSurface_toHomeomorph
    (x : ↥(⋃ s ∈ T.triangulation.faces, AbstractSimplicialComplex.closedFace s)) :
    (movedSurface T L hL hfix).triangulation.toHomeomorph x = L (T.triangulation.toHomeomorph x) :=
  rfl

/-- **An isotopy from an isomorphism to `L` is absorbed.**  A cobordism triangulated into the
triangulation carried by `q` is triangulated, with the same complex and positive orderings, into
the one moved by `L`. -/
theorem exists_repositioned_movedSurface (q : CollarDiffeo S U) {W : TwoBordism S₀ U}
    {T₀ : SurfaceTriangulation reversed S₀ p}
    (K : CobordismTriangulation W T₀ (transportSurface T q))
    (G : I → U.carrier → U.carrier) (hG : Continuous fun z : I × U.carrier => G z.1 z.2)
    (hbij : ∀ t, Bijective (G t)) (h0 : ∀ z, G 0 z = z)
    (hcirc : ∀ t y, G t (U.outCollar (⟨0, le_rfl⟩, y)) = U.outCollar (⟨0, le_rfl⟩, y))
    (h1 : ∀ z, G 1 (q z) = L z) :
    ∃ (K' : CobordismTriangulation W T₀ (movedSurface T L hL hfix))
      (f : Fin K.triangulation.numVertices → Fin K'.triangulation.numVertices),
      StrictMono f ∧ Surjective f ∧
      (∀ s, s ∈ K'.triangulation.faces ↔ ∃ t ∈ K.triangulation.faces, t.image f = s) ∧
      (∀ u : Fin 4 → Fin K.triangulation.numVertices, Injective u →
        Finset.univ.image u ∈ K.triangulation.faces →
          (K'.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              (f ∘ u) ↔
            K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              u)) ∧
      (∀ x, K'.relative.source x = f (K.relative.source x)) ∧
      ∀ x, K'.relative.target x = f (K.relative.target x) := by
  classical
  refine exists_repositioned K (T' := movedSurface T L hL hfix) (φ := id) strictMono_id
    (fun s => Iff.of_eq (congrArg (· ∈ T.triangulation.faces) (Finset.image_id).symm))
    G hG hbij h0 hcirc fun x hx hy => ?_
  refine (h1 _).trans ?_
  exact congrArg (fun z => L (T.triangulation.toHomeomorph z))
    (Subtype.ext (congrArg (fun y : stdSimplex ℝ _ => ⇑y) (stdSimplex.map_id_apply x)))

end ShortProofs.TuraevViroExtended
