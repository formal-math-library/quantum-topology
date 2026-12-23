import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.Moves
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# The value `⟨·⟩'_r` under Kirby moves

Isotopy, reversal of components and blow-ups keep `⟨·⟩'_r`; so if band slides keep it, Kirby
equivalent framed links share their values.
-/

noncomputable section

namespace Canon

open LinkDiagram

variable {r : ℕ} {a : ℂˣ}

/-- A blow-up keeps the value `⟨·⟩'_r` of diagrams. -/
theorem SpatialFramedLink.IsBlowUp.so3RTValue_eq (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) {A B : SpatialFramedLink} (h : A.IsBlowUp B)
    {D E : LinkDiagram} (hD : D.RepresentsFramed A) (hE : E.RepresentsFramed B) :
    D.so3RTValue r a = E.so3RTValue r a := by
  obtain ⟨A', B', h₁, h₂, h₃⟩ := h
  obtain ⟨D', C, B'', hD', hC, hB, hU⟩ := h₂.exists_split
  obtain ⟨F, hF⟩ := B'.exists_representsFramed
  rw [hD.so3RTValue_eq hD' h₁, ← (Split.disjointUnion D' C).so3RTValue_curl hr hodd ha hC,
    ← hF.so3RTValue_eq hU hB, hF.so3RTValue_eq hE h₃]

/-- If band slides keep `⟨·⟩'_r`, diagrams of Kirby equivalent framed links share it. -/
theorem SpatialFramedLink.IsKirbyEquivalent.so3RTValue_eq_of_slide (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
    (hslide : ∀ {A B : SpatialFramedLink} {D E : LinkDiagram}, A.IsBandSlide B →
      D.RepresentsFramed A → E.RepresentsFramed B → D.so3RTValue r a = E.so3RTValue r a)
    {L L' : SpatialFramedLink} (h : L.IsKirbyEquivalent L') {D E : LinkDiagram}
    (hD : D.RepresentsFramed L) (hE : E.RepresentsFramed L') :
    D.so3RTValue r a = E.so3RTValue r a := by
  induction h generalizing D E with
  | rel A B h =>
    rcases h with h | h | h | ⟨A', B', h₁, h₂, h₃⟩
    · exact hD.so3RTValue_eq hE h
    · exact h.so3RTValue_eq hr hodd ha hD hE
    · exact (h.so3RTValue_eq hr hodd ha hE hD).symm
    · obtain ⟨D', hD'⟩ := A'.exists_representsFramed
      obtain ⟨E', hE'⟩ := B'.exists_representsFramed
      rw [hD.so3RTValue_eq hD' h₁, hslide h₂ hD' hE', hE'.so3RTValue_eq hE h₃]
  | refl A => exact hD.so3RTValue_eq hE (SpatialFramedLink.isIsotopicUnoriented_refl A)
  | symm A B _ ih => exact (ih hE hD).symm
  | trans A B C _ _ ih₁ ih₂ =>
    obtain ⟨F, hF⟩ := B.exists_representsFramed
    exact (ih₁ hD hF).trans (ih₂ hF hE)

/-- If band slides keep `⟨·⟩'_r`, Kirby equivalent framed links have the same values. -/
theorem SpatialFramedLink.IsKirbyEquivalent.isSO3RTValue_iff_of_slide (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
    (hslide : ∀ {A B : SpatialFramedLink} {D E : LinkDiagram}, A.IsBandSlide B →
      D.RepresentsFramed A → E.RepresentsFramed B → D.so3RTValue r a = E.so3RTValue r a)
    {L L' : SpatialFramedLink} (h : L.IsKirbyEquivalent L') (x : ℂ) :
    L.IsSO3RTValue r a x ↔ L'.IsSO3RTValue r a x := by
  obtain ⟨D, hD⟩ := L.exists_representsFramed
  obtain ⟨E, hE⟩ := L'.exists_representsFramed
  rw [hD.isSO3RTValue_iff, hE.isSO3RTValue_iff,
    h.so3RTValue_eq_of_slide hr hodd ha hslide hD hE]

end Canon

end
