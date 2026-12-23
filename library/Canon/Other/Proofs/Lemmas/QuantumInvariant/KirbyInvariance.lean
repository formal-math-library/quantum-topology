import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyDivisors
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SplitKirby
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SurgeryValue

/-!
# The values `τ_ζ` and `θ_p` under isotopies and blow-ups

The values `τ_ζ` and `θ_p` of a framed link are unchanged by isotopy without directions and by a
blow-up. So values that agree across one band slide agree along a chain of Kirby moves.

## Main results

* `Canon.SpatialFramedLink.IsUnitCircleAdded.isWRTValue_iff`
* `Canon.SpatialFramedLink.IsKirbyEquivalent.isWRTValue_iff_of_slide`
* `Canon.SpatialFramedLink.IsKirbyEquivalent.isThetaValue_iff_of_slide`
-/

noncomputable section

namespace Canon

namespace LinkDiagram

/-- At a primitive `2p`-th root of unity, `p ≥ 3`, either curl has `θ_p = 1`. -/
theorem thetaValue_curls {p : ℕ} {a : ℂˣ} (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) :
    curl.thetaValue p a = 1 ∧ curl.mirror.thetaValue p a = 1 := by
  obtain ⟨h, h'⟩ := bracketEval_kirbyBracket_curl_ne_zero ha hp
  constructor
  · rw [thetaValue, indices_curl.1, indices_curl.2, pow_one, pow_zero, mul_one, div_self h]
  · rw [thetaValue, indices_curl_mirror.1, indices_curl_mirror.2, pow_one, pow_zero, one_mul,
      div_self h']

end LinkDiagram

namespace SpatialFramedLink

variable {A B L L' : SpatialFramedLink} {r : ℕ} {z : ℂˣ}

/-- The value does not depend on the isotopy class or on directions. -/
theorem IsIsotopicUnoriented.isWRTValue_iff (h : A.IsIsotopicUnoriented B) (x : ℂ) :
    A.IsWRTValue r z x ↔ B.IsWRTValue r z x := by
  obtain ⟨D, hD⟩ := A.exists_representsFramed
  obtain ⟨E, hE⟩ := B.exists_representsFramed
  rw [hD.isWRTValue_iff, hE.isWRTValue_iff, hD.wrtValue_eq hE h]

/-- Adding a split circle framed `±1` does not change the value at a primitive `4r`-th root. -/
theorem IsUnitCircleAdded.isWRTValue_iff (h : A.IsUnitCircleAdded B) (hr : 1 ≤ r)
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (x : ℂ) :
    A.IsWRTValue r z x ↔ B.IsWRTValue r z x := by
  obtain ⟨D, C, B', hD, hC, hB, hU⟩ := h.exists_split
  rw [hB.isWRTValue_iff, hD.isWRTValue_iff, hU.isWRTValue_iff]
  suffices key : (D.disjointUnion C).wrtValue r z = D.wrtValue r z by rw [key]
  rcases eq_or_lt_of_le hr with rfl | hr'
  · simp [LinkDiagram.wrtValue]
  obtain ⟨LU, hLU, -⟩ := hU
  obtain ⟨LD, hLD, -⟩ := hD
  have hneg := LinkDiagram.isPrimitiveRoot_neg hz hr
  have hcurl : C.thetaValue (2 * r) (-z) = 1 := by
    rcases hC with rfl | rfl
    exacts [(LinkDiagram.thetaValue_curls hneg (by omega)).1,
      (LinkDiagram.thetaValue_curls hneg (by omega)).2]
  rw [hLU.wrtValue_eq_thetaValue (by omega), hLD.wrtValue_eq_thetaValue (by omega),
    (LinkDiagram.Split.disjointUnion D C).thetaValue_eq, hcurl, mul_one]

/-- If band slides keep the value, so does every chain of Kirby moves. -/
theorem IsKirbyEquivalent.isWRTValue_iff_of_slide (h : L.IsKirbyEquivalent L') (hr : 1 ≤ r)
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r))
    (hslide : ∀ A B : SpatialFramedLink, IsBandSlide A B →
      ∀ x, A.IsWRTValue r z x ↔ B.IsWRTValue r z x) (x : ℂ) :
    L.IsWRTValue r z x ↔ L'.IsWRTValue r z x := by
  have blowUp : ∀ {P Q : SpatialFramedLink}, P.IsBlowUp Q →
      (P.IsWRTValue r z x ↔ Q.IsWRTValue r z x) := fun ⟨_, _, ha, hab, hb⟩ =>
    ((ha.isWRTValue_iff x).trans (hab.isWRTValue_iff hr hz x)).trans (hb.isWRTValue_iff x)
  induction h with
  | rel P Q hPQ =>
    rcases hPQ with h | h | h | ⟨A, B, ha, hab, hb⟩
    · exact h.isWRTValue_iff x
    · exact blowUp h
    · exact (blowUp h).symm
    · exact ((ha.isWRTValue_iff x).trans (hslide A B hab x)).trans (hb.isWRTValue_iff x)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {p : ℕ} {a : ℂˣ}

/-- The value `θ_p` does not depend on the isotopy class or on directions. -/
theorem IsIsotopicUnoriented.isThetaValue_iff (h : A.IsIsotopicUnoriented B) (x : ℂ) :
    A.IsThetaValue p a x ↔ B.IsThetaValue p a x := by
  obtain ⟨D, hD⟩ := A.exists_representsFramed
  obtain ⟨E, hE⟩ := B.exists_representsFramed
  rw [hD.isThetaValue_iff, hE.isThetaValue_iff, hD.thetaValue_eq hE h]

/-- Adding a split circle framed `±1` does not change `θ_p` at a primitive `2p`-th root. -/
theorem IsUnitCircleAdded.isThetaValue_iff (h : A.IsUnitCircleAdded B) (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (x : ℂ) :
    A.IsThetaValue p a x ↔ B.IsThetaValue p a x := by
  obtain ⟨D, C, B', hD, hC, hB, hU⟩ := h.exists_split
  rw [hB.isThetaValue_iff, hD.isThetaValue_iff, hU.isThetaValue_iff,
    (LinkDiagram.Split.disjointUnion D C).thetaValue_eq]
  rcases hC with rfl | rfl
  · rw [(LinkDiagram.thetaValue_curls ha hp).1, mul_one]
  · rw [(LinkDiagram.thetaValue_curls ha hp).2, mul_one]

/-- If band slides keep `θ_p`, so does every chain of Kirby moves. -/
theorem IsKirbyEquivalent.isThetaValue_iff_of_slide (h : L.IsKirbyEquivalent L') (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hslide : ∀ A B : SpatialFramedLink, IsBandSlide A B →
      ∀ x, A.IsThetaValue p a x ↔ B.IsThetaValue p a x) (x : ℂ) :
    L.IsThetaValue p a x ↔ L'.IsThetaValue p a x := by
  have blowUp : ∀ {P Q : SpatialFramedLink}, P.IsBlowUp Q →
      (P.IsThetaValue p a x ↔ Q.IsThetaValue p a x) := fun ⟨_, _, h₁, h₂, h₃⟩ =>
    ((h₁.isThetaValue_iff x).trans (h₂.isThetaValue_iff hp ha x)).trans (h₃.isThetaValue_iff x)
  induction h with
  | rel P Q hPQ =>
    rcases hPQ with h | h | h | ⟨A, B, h₁, h₂, h₃⟩
    · exact h.isThetaValue_iff x
    · exact blowUp h
    · exact (blowUp h).symm
    · exact ((h₁.isThetaValue_iff x).trans (hslide A B h₂ x)).trans (h₃.isThetaValue_iff x)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end SpatialFramedLink

end Canon

end
