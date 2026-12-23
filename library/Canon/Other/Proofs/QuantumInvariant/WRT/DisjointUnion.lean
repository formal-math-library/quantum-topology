import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# The invariant `⟨·⟩'_r` of manifolds that need not be connected

Surgery on a link gives connected manifolds. To a disjoint union of such manifolds `⟨·⟩'_r` gives
the product of their values, as a topological quantum field theory does.
-/

noncomputable section

namespace Canon

namespace ClosedOrientedManifold

/-- `x` is a value `⟨·⟩'_r`, `r ≥ 3` odd, at the primitive `2r`-th root of unity `A = a`, of the
closed oriented manifold `M`, which may be disconnected or empty: `M` is orientation-preservingly
homeomorphic to the disjoint union of finitely many manifolds with values given by surgery, and
`x` is the product of these values.


-/
def IsMultiplicativeSO3RTInvariant (M : ClosedOrientedManifold 3) (r : ℕ) (a : ℂˣ) (x : ℂ) :
    Prop :=
  (3 ≤ r ∧ Odd r ∧ IsPrimitiveRoot (a : ℂ) (2 * r)) ∧
    ∃ (n : ℕ) (C : Fin n → ClosedOrientedManifold 3) (y : Fin n → ℂ),
    AreOrientedHomeomorphic ((List.ofFn C).foldr disjointUnion (empty 3)).orientation
      M.orientation ∧
    (∀ i, (C i).IsSO3RTInvariant r a (y i)) ∧ x = ∏ i, y i

end ClosedOrientedManifold

end Canon

end
