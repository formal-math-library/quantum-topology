import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# The Reshetikhin–Turaev invariant of manifolds that need not be connected

Surgery on links gives the connected manifolds. A disjoint union of these takes the product of
their values, and the empty manifold the value `1`.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (SimpleClass C)] [IsModularCategory k C]

/-- The Reshetikhin–Turaev invariant of a closed oriented three-manifold `M`, which may be
disconnected or empty: `M` is orientation-preservingly homeomorphic to the disjoint union of
finitely many manifolds with values given by surgery, and `x` is the product of these values.


-/
def IsMultiplicativeReshetikhinTuraevValue (D : k) (M : ClosedOrientedManifold 3) (x : k) :
    Prop :=
  D ^ 2 = sphericalDim k C ∧
    ∃ (n : ℕ) (N : Fin n → ClosedOrientedManifold 3) (y : Fin n → k),
      AreOrientedHomeomorphic
          ((List.ofFn N).foldr ClosedOrientedManifold.disjointUnion
            (ClosedOrientedManifold.empty 3)).orientation M.orientation ∧
        (∀ i, IsReshetikhinTuraevValue k C D (N i).orientation (y i)) ∧ x = ∏ i, y i

end Canon
