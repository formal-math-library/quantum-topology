import Canon.Topology.Knot.FiniteType.Vassiliev

namespace VassilievFourTermDictionary

open LinearChordDiagram

/-- For any function on chord diagrams, the 4T clause of `weightSystem` at `D₁, D₂, D₃, D₄` is
Bar-Natan's equation (3), `W(S) - W(E) = -W(W) + W(N)`, with `S = D₂`, `E = D₁`, `W = D₄` and
`N = D₃`; the values lie in any commutative ring `F` (Bar-Natan: a field `𝐅`).
Catalogue: qt-def-weight-system. -/
theorem fourTerm_iff_printed {F : Type*} [CommRing F] (W : ChordDiagram → F)
    (D₁ D₂ D₃ D₄ : LinearChordDiagram) :
    W (.mk D₂) + W (.mk D₄) = W (.mk D₁) + W (.mk D₃) ↔
      W (.mk D₂) - W (.mk D₁) = -W (.mk D₄) + W (.mk D₃) := by
  constructor <;> intro h <;> linear_combination h

/-- A weight system of degree `m` satisfies Bar-Natan's equation (3) on every 4T quadruple, read
through the dictionary `S = D₂`, `E = D₁`, `W = D₄`, `N = D₃`.
Catalogue: qt-def-weight-system. -/
theorem printed_fourTerm_of_mem {F : Type*} [CommRing F] {m : ℕ} {W : ChordDiagram → F}
    (hW : W ∈ weightSystem F m) {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    W (.mk D₂) - W (.mk D₁) = -W (.mk D₄) + W (.mk D₃) := by
  obtain ⟨-, -, h4⟩ := hW
  exact (fourTerm_iff_printed W D₁ D₂ D₃ D₄).1 (h4 D₁ D₂ D₃ D₄ h)

/-- Membership in `weightSystem F m` with its 4T clause written as Bar-Natan's equation (3)
through the dictionary `S = D₂`, `E = D₁`, `W = D₄`, `N = D₃`: a function on all chord diagrams,
zero off degree `m` (the extension by zero of a function on degree-`m` diagrams), zero on
diagrams with an isolated chord, and satisfying (3) on every 4T quadruple.
Catalogue: qt-def-weight-system. -/
theorem mem_weightSystem_iff_printed {F : Type*} [CommRing F] {m : ℕ} {W : ChordDiagram → F} :
    W ∈ weightSystem F m ↔ (∀ C : ChordDiagram, C.degree ≠ m → W C = 0) ∧
      (∀ D : LinearChordDiagram, D.HasIsolatedChord → W (.mk D) = 0) ∧
      ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
        W (.mk D₂) - W (.mk D₁) = -W (.mk D₄) + W (.mk D₃) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun D₁ D₂ D₃ D₄ h =>
      (fourTerm_iff_printed W D₁ D₂ D₃ D₄).1 (h3 D₁ D₂ D₃ D₄ h)⟩
  · rintro ⟨h1, h2, h3⟩
    show _ ∧ _ ∧ _
    exact ⟨h1, h2, fun D₁ D₂ D₃ D₄ h =>
      (fourTerm_iff_printed W D₁ D₂ D₃ D₄).2 (h3 D₁ D₂ D₃ D₄ h)⟩

/-- Where the fixed chord stands in the four diagrams of a 4T quadruple, with `0 < a < b`: in
`E = D₁` it is `{a, b}` (the moving endpoint at `a - 1`, just before `a`); in `S = D₂` it is
`{a - 1, b}` (the moving endpoint at `a`, just after it); in `N = D₃` it is `{a - 1, b}` (the
moving endpoint at `b - 1`, just before the second end); in `W = D₄` it is `{a - 1, b - 1}`
(the moving endpoint at `b`, just after it). So `S` and `E` differ by the moving endpoint
crossing the first end of the fixed chord, and `W` and `N` by its crossing the second end.
Catalogue: qt-def-weight-system. -/
theorem fixedChord_of_isFourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    ∃ a b, 0 < a ∧ a < b ∧ D₁.pair a = b ∧ D₂.pair (a - 1) = b ∧ D₃.pair (a - 1) = b ∧
      D₄.pair (a - 1) = b - 1 := by
  obtain ⟨-, -, -, a, b, ha, hab, h1, h2, h3, h4⟩ := h
  have e2 : D₂.pair (a - 1) = b := by
    rw [h2, Equiv.swap_apply_left, h1, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have e3 : D₃.pair (a - 1) = b := by
    rw [h3]
    dsimp only
    have hg : (if a - 1 = b - 1 then a - 1 else
        if a - 1 ≤ a - 1 ∧ a - 1 < b - 1 then a - 1 + 1 else a - 1) = a := by
      split_ifs <;> omega
    rw [hg, h1]
    split_ifs <;> omega
  have e4 : D₄.pair (a - 1) = b - 1 := by
    rw [h4, Equiv.swap_apply_of_ne_of_ne (by omega : a - 1 ≠ b - 1) (by omega : a - 1 ≠ b), e3,
      Equiv.swap_apply_right]
  exact ⟨a, b, ha, hab, h1, e2, e3, e4⟩

end VassilievFourTermDictionary
