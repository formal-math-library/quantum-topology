import Canon.Other.Proofs.Manifold.Surface

/-!
# Surfaces of finite type by genus and number of punctures

The surface `F_{g,p}` is a closed oriented surface of genus `g` with `p` points removed.
-/

namespace Canon

/-- The space `F` has the topological type of a surface of genus `g` with `p` punctures: it is
homeomorphic to a closed connected orientable surface of genus `g` from which `p` points are
removed.


-/
def IsPuncturedClosedSurface (g p : ℕ) (F : Type*) [TopologicalSpace F] : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S), IsSurfaceOfType g 0 S ∧
    ∃ V : Finset S, V.card = p ∧ Nonempty (F ≃ₜ ((V : Set S)ᶜ : Set S))

end Canon
