/-
Prime orientable three-manifolds are irreducible or products of a circle and a sphere.
-/
import Canon.Bridge.Proofs.KneserMilnor.Nonseparating
import Canon.TopManifold.PrimeDecomposition.Statements

/-!
# Prime manifolds

A sphere in a prime manifold which bounds no ball does not separate, and a manifold with such a
sphere is the product of a circle and a sphere.
-/

universe u

namespace TopManifold

/-- A prime compact connected oriented 3-manifold is irreducible or is homeomorphic to the product
of a circle and a 2-sphere.

Route: the page cites Hempel, Lemma 3.13, whose proof uses the following.
(1) A separating sphere makes the manifold a sum, by capping the sides:
`KneserMilnor.exists_isConnectedSum_of_separating`.  So by primeness it bounds a ball, there by
Alexander's theorem, here by the topological Schoenflies theorem:
`KneserMilnor.boundsBall_of_summand`.
(2) For a nonseparating sphere, the boundary of a neighbourhood of the sphere and of an arc that
meets it once.  In its place stands a sphere round both caps of the cut manifold, which is therefore
a three-sphere: `KneserMilnor.nonempty_homeomorph_sphere_doubleCap`.
(3) The two sphere bundles over the circle.  In place of their classification, two balls in the
three-sphere are standard (`KneserMilnor.exists_isMove_two_balls`) and orientability fixes the
gluing (`KneserMilnor.eq_of_glued_polarChart`).
Departure: the manifold is not smoothed or triangulated; smoothing enters only where the move of
balls straightens an open embedding of coordinate space at a point
(`KneserMilnor.exists_straighten_origin`). -/
theorem isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime_proved
    (N : OrientedManifold.{u} 3) [CompactSpace N.carrier] [ConnectedSpace N.carrier]
    (hN : IsPrime N) :
    Manifold3.IsIrreducible N.carrier ∨
      Nonempty (N.carrier ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨c, hc, hball⟩ : ∃ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N.carrier,
      Topology.IsOpenEmbedding c ∧
        ¬Manifold3.BoundsBall (Set.range fun x => c (x, 0)) := by
    by_contra hne
    exact h fun c hc => by_contra fun hb => hne ⟨c, hc, hb⟩
  exact KneserMilnor.nonempty_homeomorph_circle_prod_sphere_of_nonseparating
    (fun _ hd => KneserMilnor.boundsBall_of_isPrime hN hd) hc
    (by_contra fun hsep => hball (KneserMilnor.boundsBall_of_isPrime hN hc hsep)) hball

end TopManifold
