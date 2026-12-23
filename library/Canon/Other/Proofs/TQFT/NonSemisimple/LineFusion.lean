import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Line
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph

/-!
# The coupon joining one-dimensional modules

Lines of upward ends coloured by one-dimensional modules `ℂ^H_(jr)` multiply to the module of
the sum of their indices, so two lines with the same sum are joined by a coupon that carries the
product of the standard vectors to the product of the standard vectors.

## Main definitions

* `Canon.UnrolledWeightModule.lineFusionLabel r s t h`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

variable (r : ℕ) [r.AtLeastTwo]

/-- A line of upward ends coloured by one-dimensional modules. -/
def lineEnds (l : List ℤ) : List (TangleEnd (UnrolledWeightModule r)) :=
  l.map fun j ↦ (lineModule r j, true)

/-- The object of such a line is the module of the sum of the indices, by multiplication. -/
def lineEndsIso : ∀ l : List ℤ, endsObject id (lineEnds r l) ≅ lineModule r l.sum
  | [] => lineModuleZeroIso.symm
  | j :: l => whiskerLeftIso (lineModule r j) (lineEndsIso l) ≪≫ lineModuleTensorIso j l.sum ≪≫
      eqToIso (congrArg (lineModule r) List.sum_cons.symm)

/-- The coupon from the line with indices `s` up to the line with indices `t` of the same sum,
coloured by the identification of both products with the module of the sum. -/
def lineFusionLabel (s t : List ℤ) (h : s.sum = t.sum) :
    CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  ⟨lineEnds r s, lineEnds r t,
    (lineEndsIso r s).hom ≫ eqToHom (congrArg (lineModule r) h) ≫ (lineEndsIso r t).inv⟩

end Canon.UnrolledWeightModule

end
