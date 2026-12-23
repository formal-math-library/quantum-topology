import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Reversal
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour

/-!
# The Kirby brackets of unoriented framed links

Diagrams of framed links that differ by isotopy and reversals of components have the same
brackets coloured by the Kirby colour, by its even part and by `Ω_r`.
-/

noncomputable section

namespace Canon.LinkDiagram.RepresentsFramed

variable {D E : LinkDiagram} {A B : SpatialFramedLink} (hD : D.RepresentsFramed A)
  (hE : E.RepresentsFramed B) (h : A.IsIsotopicUnoriented B)
include hD hE h

/-- The brackets coloured by the Kirby colour agree. -/
theorem kirbyBracket_eq (N : ℕ) : D.kirbyBracket N = E.kirbyBracket N := by
  obtain ⟨e, -, hc⟩ := hD.exists_coloredBracket_eq hE h
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun c => ?_
  rw [← hc, ← e.prod_comp]
  simp [Equiv.arrowCongr, Function.comp_def]

/-- The brackets coloured by the even Kirby colour agree. -/
theorem evenKirbyBracket_eq (r : ℕ) : D.evenKirbyBracket r = E.evenKirbyBracket r := by
  obtain ⟨e, -, hc⟩ := hD.exists_coloredBracket_eq hE h
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun c => ?_
  rw [← hc, ← e.prod_comp]
  simp [Equiv.arrowCongr, Function.comp_def]

/-- The values on the colour `Ω_r` agree. -/
theorem kirbyJones_eq (r : ℕ) : D.kirbyJones r = E.kirbyJones r := by
  obtain ⟨e, hs, hc⟩ := hD.exists_coloredBracket_eq hE h
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun c => ?_
  rw [framedColoredJones, framedColoredJones, ← hc, ← e.prod_comp, ← e.prod_comp]
  simp [Equiv.arrowCongr, Function.comp_def, hs]

end Canon.LinkDiagram.RepresentsFramed
