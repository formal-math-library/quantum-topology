import Canon.Other.Proofs.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.QuantumInvariant.CGP.Presentation
import Canon.Other.Proofs.QuantumInvariant.KirbyColouredValue

/-!
# The invariant of compatible triples by surgery

The invariant of Costantino, Geer and Patureau-Mirand of a compatible triple is the renormalised
value of a computable surgery presentation whose link carries Kirby colours of the induced
degrees, divided by the normalising constants to the powers of the inertia of the linking matrix.

## Main definitions

* `Canon.SurgeryRibbonDiagram.IsKirbyColouredValue`
* `Canon.ColouredTriple.IsCGPInvariant`
-/

noncomputable section

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The number `y` divided by `Δ₊ ^ p * Δ₋ ^ s`, where `(p, s)` counts the positive and the
negative eigenvalues of the linking matrix of `L`. -/
def SpatialFramedLink.normalizedValue (L : SpatialFramedLink) (r : ℕ) [r.AtLeastTwo] (y : ℂ) : ℂ :=
  y / (deltaPlus r ^ L.sigmaPos * deltaMinus r ^ L.sigmaNeg)

/-- `y` is the value of `F'` on the drawn link and graph with component `i` of the link coloured
by a Kirby colour `Ω i = ∑ d(α + k) V_(α+k)` of degree `g i`: each such colour is expanded, so `y`
is the sum, over the choices of one module `V_(α+k)` for each component, of the product of their
weights `d(α + k)` times the value of the graph so coloured.


-/
def SurgeryRibbonDiagram.IsKirbyColouredValue (D : SurgeryRibbonDiagram r)
    (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Ω : Fin D.numSurgery → UnrolledWeightModule r →₀ ℂ) (y : ℂ) : Prop :=
  (∀ i, IsKirbyColour r (g i) (Ω i)) ∧ IsExtendedRenormalizedValue D.colour Ω y

/-- `x` is the value of the diagram with component `i` of the link coloured by the Kirby colour
`Ω i` of degree `g i`, divided by the normalisation of the link `L`. -/
def SurgeryRibbonDiagram.HasNormalizedValue (D : SurgeryRibbonDiagram r)
    (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (L : SpatialFramedLink)
    (Ω : Fin D.numSurgery → UnrolledWeightModule r →₀ ℂ) (y x : ℂ) : Prop :=
  D.IsKirbyColouredValue g Ω y ∧ x = L.normalizedValue r y

namespace ColouredTriple

/-- `x` is a value `N(M, T, ω)` of the compatible triple: for a computable surgery presentation
`L ∪ T` with induced degrees `g` and a Kirby colour of degree `g i` on each component of the
link, `x` is the renormalised value divided by `Δ₊ ^ p * Δ₋ ^ s`, where `(p, s)` counts the
positive and the negative eigenvalues of the linking matrix.

-/
def IsCGPInvariant (X : ColouredTriple r) (x : ℂ) : Prop :=
  X.IsCompatible ∧ ¬ 4 ∣ r ∧
    ∃ (D : SurgeryRibbonDiagram r) (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (L : SpatialFramedLink) (Ω : Fin D.numSurgery → UnrolledWeightModule r →₀ ℂ) (y : ℂ),
      D.Presents X g L ∧ D.IsComputable X g ∧ D.HasNormalizedValue g L Ω y x

end ColouredTriple

end Canon

end
