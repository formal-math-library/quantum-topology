import Canon.Other.Proofs.Category.Modular.AnomalyRoot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SurgeryValue

/-!
# Reshetikhin–Turaev values of central charge one

When the central charge for the root `D` is `1` the signature drops out of the formula: the value
of a manifold is `D ^ (-m - 1)` times the weighted sum of any diagram of any link presenting it.

## Main results

* `IsReshetikhinTuraevValue.eq_of_centralCharge_one`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]
  {D : k} (hD : D ^ 2 = sphericalDim k C)
  (h1 : anomalyRootOfDimRoot k C D hD = 1)

include hD h1

/-- At central charge one the inverse Gauss sum is the root. -/
theorem gaussSumInv_eq_of_centralCharge_one : gaussSumInv k C = D := by
  exact (eq_of_div_eq_one h1).symm

/-- At central charge one the value by surgery is `D ^ (-m - 1)` times the weighted sum of any
diagram of any presenting link. -/
theorem IsReshetikhinTuraevValue.eq_of_centralCharge_one {M : ClosedOrientedManifold 3} {y : k}
    (hy : IsReshetikhinTuraevValue k C D M.orientation y) {L : SpatialFramedLink} {m : ℕ}
    {d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    (hL : L.IsSurgeryPresentation M.orientation) (hdL : d.linkDiagram.RepresentsFramed L) :
    y = (D ^ (m + 1))⁻¹ * colouringSum k C d hd := by
  have := Fintype.ofFinite (SimpleClass C)
  have hD0 : D ≠ 0 := fun h0 => by simp [anomalyRootOfDimRoot, h0] at h1
  have hx : IsReshetikhinTuraevValue k C D M.orientation (reshetikhinTuraevFormula k C D L d hd) :=
    ⟨hD, L, m, d, hd, hL, hdL, rfl⟩
  rw [Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic (.refl M.orientation) hy hx,
    reshetikhinTuraevFormula, gaussSumInv_eq_of_centralCharge_one hD h1, div_self hD0, one_zpow,
    mul_one]

end Canon

end
