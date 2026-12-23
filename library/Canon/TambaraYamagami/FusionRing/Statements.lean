/-
Categorifications of the Tambara–Yamagami fusion rings: statement.
-/
import Canon.TambaraYamagami.FusionRing
import Canon.TensorCat.CategorificationEquivalence
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Categorifications of the Tambara–Yamagami fusion rings: statement
-/

namespace TambaraYamagami

namespace FusionRing

universe u

/-- Let `k` be an algebraically closed field of characteristic zero and `G` a finite group.
The based ring `TY_G`, with its basis `G ∪ {X}` and its involution `g ↦ g⁻¹`, `X ↦ X`, has a
categorification over `k` if and only if `G` is commutative. In that case the equivalence
classes of categorifications of `TY_G` over `k`, two categorifications being equivalent when a
tensor equivalence `F` satisfies `Gr(F) ∘ i = i'`, are in bijection with the pairs of a
symmetric group isomorphism from `G` to its group of characters `G →* kˣ` and a sign.

The categories range over the types of the universe above that of `k` and `G`, with
morphisms in the universe of `k` and `G`, as for the category of finite dimensional vector
spaces over `k`.

Catalogue: qt-prop-categorifiability-of-tambara-yamagami-rings
First proved or stated (we believe): Tambara, Yamagami (1998), Tensor categories with fusion rules of self-duality for finite abelian groups. -/
theorem categorification_classification (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type u) [Group G] [Finite G] :
    (Nonempty (TensorCat.Categorification.{u, u, u, u + 1} k (FusionRing G)) ↔
        ∀ g h : G, g * h = h * g) ∧
      ((∀ g h : G, g * h = h * g) →
        Nonempty
          (Quot (TensorCat.Categorification.IsEquivalent.{u, u, u, u + 1}
              (k := k) (R := FusionRing G)) ≃
            {φ : G ≃* (G →* kˣ) // ∀ g h : G, φ g h = φ h g} × ℤˣ)) :=
  sorry

end FusionRing

end TambaraYamagami
