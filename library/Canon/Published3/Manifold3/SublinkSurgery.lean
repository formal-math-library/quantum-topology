import Canon.Manifold3.FiniteType

/-!
# Surgery along a sublink

The alternating sum of a framed link `L` in a homology sphere `M` has one term for each sublink of
`L`: the manifold given by surgery along this sublink alone.

## Main definitions

* `Published3.IsSublinkSurgeryClass T s c`: surgery along the components of `L` with their numbers
  in `s` gives the homology sphere `c`.
-/

open scoped Manifold

namespace Published3

/-- The class `c` of integral homology spheres is the term `M_{L'}` of the **sublink** `L'` in the
alternating sum of a framed link `L`: surgery along `L'` in the oriented 3-manifold `M` gives a
manifold of this class. The link is framed by its tube `T`, and `L'` is formed by the components
whose numbers lie in `s`; the other components are forgotten.

See more: ohtsuki-problems-invariants p.145
Convention: surgery is a relation between manifolds, so the term is a relation too; a sublink has no term if surgery along it gives no integral homology sphere. -/
def IsSublinkSurgeryClass {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
    {L : Knot.Link (𝓡 3) M.carrier d} (T : Knot.Tube L) (s : Finset (Fin d))
    (c : Manifold3.HomologySphereClass) : Prop :=
  ∃ (W : BordismB.ClosedOrientedManifold 3)
    (hW : Manifold3.IsIntegralHomologySphere (𝓡 3) W.carrier),
    Clasper.IsTubeSurgery M.orientation (fun i : s => T i) W.orientation ∧
      c = Manifold3.HomologySphereClass.mk W hW

end Published3
