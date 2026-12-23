import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnorientedKirbyBracket
import Canon.Other.Proofs.QuantumInvariant.WRT.Basic

/-!
# Surgery values of framed links

Diagrams of framed links that differ by isotopy and reversals have linking matrices of the same
inertia and the same brackets coloured by the Kirby colours, hence the same surgery values: each
framed link takes the value of any of its diagrams and no other.

## Main results

* `Canon.LinkDiagram.RepresentsFramed.thetaValue_eq`, `wrtValue_eq`, `so3RTValue_eq`
* `Canon.SpatialFramedLink.existsUnique_values`
-/

noncomputable section

namespace Canon.LinkDiagram.RepresentsFramed

variable {A B F : SpatialFramedLink} {D E : LinkDiagram}

/-- Diagrams of framed links isotopic without directions have equal values `θ_p`. -/
theorem thetaValue_eq (hD : D.RepresentsFramed A) (hE : E.RepresentsFramed B)
    (h : A.IsIsotopicUnoriented B) (p : ℕ) (a : ℂˣ) : D.thetaValue p a = E.thetaValue p a := by
  obtain ⟨hp, hn⟩ := hD.indices_eq hE h
  rw [thetaValue, thetaValue, hp, hn, hD.kirbyBracket_eq hE h]

/-- Diagrams of framed links isotopic without directions have equal values `τ_ζ`. -/
theorem wrtValue_eq (hD : D.RepresentsFramed A) (hE : E.RepresentsFramed B)
    (h : A.IsIsotopicUnoriented B) (r : ℕ) (z : ℂˣ) : D.wrtValue r z = E.wrtValue r z := by
  obtain ⟨hp, hn⟩ := hD.indices_eq hE h
  rw [wrtValue, wrtValue, hp, hn, hD.kirbyJones_eq hE h]

/-- Diagrams of framed links isotopic without directions have equal values `⟨·⟩'_r`. -/
theorem so3RTValue_eq {r : ℕ} {a : ℂˣ} (hD : D.RepresentsFramed A) (hE : E.RepresentsFramed B)
    (h : A.IsIsotopicUnoriented B) : D.so3RTValue r a = E.so3RTValue r a := by
  obtain ⟨hp, hn⟩ := hD.indices_eq hE h
  have hc : D.numComponents = E.numComponents := by
    obtain ⟨s, e, -⟩ := h
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    rw [hD.represents.numComponents_eq, hE.represents.numComponents_eq]
    exact this
  rw [so3RTValue, so3RTValue, hp, hn, hc, hD.evenKirbyBracket_eq hE h r]

/-- A framed link takes the value `θ_p` of any of its diagrams, and no other. -/
theorem isThetaValue_iff (hD : D.RepresentsFramed F) (p : ℕ) (a : ℂˣ) (x : ℂ) :
    F.IsThetaValue p a x ↔ x = D.thetaValue p a :=
  ⟨fun ⟨_, hE, e⟩ => e.trans (hE.thetaValue_eq hD (SpatialFramedLink.isIsotopicUnoriented_refl F)
    p a), fun e => ⟨D, hD, e⟩⟩

/-- A framed link takes the value `τ_ζ` of any of its diagrams, and no other. -/
theorem isWRTValue_iff (hD : D.RepresentsFramed F) (r : ℕ) (z : ℂˣ) (x : ℂ) :
    F.IsWRTValue r z x ↔ x = D.wrtValue r z :=
  ⟨fun ⟨_, hE, e⟩ => e.trans (hE.wrtValue_eq hD (SpatialFramedLink.isIsotopicUnoriented_refl F)
    r z), fun e => ⟨D, hD, e⟩⟩

/-- A framed link takes the value `⟨·⟩'_r` of any of its diagrams, and no other. -/
theorem isSO3RTValue_iff {r : ℕ} {a : ℂˣ} (hD : D.RepresentsFramed F) (x : ℂ) :
    F.IsSO3RTValue r a x ↔ x = D.so3RTValue r a :=
  ⟨fun ⟨_, hE, e⟩ => e.trans (hE.so3RTValue_eq hD (SpatialFramedLink.isIsotopicUnoriented_refl F)),
    fun e => ⟨D, hD, e⟩⟩

end Canon.LinkDiagram.RepresentsFramed

namespace Canon.SpatialFramedLink

variable (F : SpatialFramedLink)

/-- Every framed link has exactly one value of each surgery invariant. -/
theorem existsUnique_values (r : ℕ) (a : ℂˣ) :
    (∃! x, F.IsThetaValue r a x) ∧ (∃! x, F.IsWRTValue r a x) ∧
      ∃! x, F.IsSO3RTValue r a x := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  exact ⟨⟨_, (hD.isThetaValue_iff r a _).2 rfl, fun x => (hD.isThetaValue_iff r a x).1⟩,
    ⟨_, (hD.isWRTValue_iff r a _).2 rfl, fun x => (hD.isWRTValue_iff r a x).1⟩,
    ⟨_, (hD.isSO3RTValue_iff _).2 rfl, fun x => (hD.isSO3RTValue_iff x).1⟩⟩

end Canon.SpatialFramedLink

end
