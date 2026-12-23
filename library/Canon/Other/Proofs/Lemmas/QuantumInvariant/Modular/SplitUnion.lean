import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Diagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.Juxtaposition
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.StandardValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SplitKirby

/-!
# The number of a split union

The indices of inertia of a split union are sums, and the number that the formula gives to it is
`D` times the product of those of the two parts.

## Main results

* `Canon.SpatialFramedLink.IsSplitUnion.sigma_eq`
* `Canon.Modular.linkValue_splitUnion`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

/-- The numbers of positive and of negative eigenvalues of a split union are sums. -/
theorem SpatialFramedLink.IsSplitUnion.sigma_eq {A B L : SpatialFramedLink}
    (h : A.IsSplitUnion B L) :
    L.sigmaPos = A.sigmaPos + B.sigmaPos ∧ L.sigmaNeg = A.sigmaNeg + B.sigmaNeg := by
  obtain ⟨D, hD⟩ := A.exists_representsFramed
  obtain ⟨D', hD'⟩ := B.exists_representsFramed
  have hU := h.representsFramed_disjointUnion hD hD'
  obtain ⟨κ, hl, hr⟩ := (LinkDiagram.Split.disjointUnion D D').exists_componentEquiv
  obtain ⟨hp, hn⟩ := (LinkDiagram.Split.disjointUnion D D').index_eq hl hr
  rw [hU.indices_eq_inertia.1, hD.indices_eq_inertia.1, hD'.indices_eq_inertia.1] at hp
  rw [hU.indices_eq_inertia.2, hD.indices_eq_inertia.2, hD'.indices_eq_inertia.2] at hn
  exact ⟨hp, hn⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (SimpleClass C)] [IsFusionCategory k C]

namespace Modular

/-- A split union gets `D` times the product of the numbers of its parts. -/
theorem linkValue_splitUnion (D : k) (hp : gaussSumInv k C ≠ 0) {A B L : SpatialFramedLink}
    (h : A.IsSplitUnion B L) :
    linkValue k C D L = D * linkValue k C D A * linkValue k C D B := by
  obtain ⟨d, hd⟩ := A.exists_isNumberedDiagram
  obtain ⟨e, he⟩ := B.exists_isNumberedDiagram
  have hrep := LinkDiagram.RepresentsFramed.of_isIso
    (h.representsFramed_disjointUnion hd.representsFramed he.representsFramed)
    (SlicedTangle.linkDiagram_stackLabelled_isIso d e).symm
  rw [linkValue_eq D (hd.isComponentLabelled.stack he.isComponentLabelled) hrep,
    linkValue_eq D hd.isComponentLabelled hd.representsFramed,
    linkValue_eq D he.isComponentLabelled he.representsFramed, reshetikhinTuraevFormula,
    reshetikhinTuraevFormula, reshetikhinTuraevFormula,
    colouringSum_stackLabelled k C hd.isComponentLabelled he.isComponentLabelled,
    h.sigma_eq.1, h.sigma_eq.2]
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  rw [show ((A.sigmaPos + B.sigmaPos : ℕ) : ℤ) - (A.sigmaNeg + B.sigmaNeg : ℕ) =
      ((A.sigmaPos : ℤ) - A.sigmaNeg) + ((B.sigmaPos : ℤ) - B.sigmaNeg) by push_cast; ring,
    zpow_add₀ (div_ne_zero hp hD)]
  field_simp
  ring

/-- A split unknot framed `0` multiplies the number by `D`. -/
theorem linkValue_splitUnion_flatUnknot (D : k) (hD : D ^ 2 = sphericalDim k C) (hD0 : D ≠ 0)
    (hp : gaussSumInv k C ≠ 0) {A L : SpatialFramedLink}
    (h : A.IsSplitUnion CircleFraming.flatUnknot L) :
    linkValue k C D L = D * linkValue k C D A := by
  rw [linkValue_splitUnion D hp h, linkValue_flatUnknot D hD hD0, mul_one]

end Modular

end Canon

end
