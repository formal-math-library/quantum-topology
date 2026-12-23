import Canon.Skein.CharacterVariety.TorusKnot
import Mathlib.Data.ZMod.Basic

namespace TorusKnotGroup.WideningPhi

/-- Over the field `ZMod 3`, `φ_3(1) = 1 + 1 + 1 = 0`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.1, unnumbered, pdf p. 32.
Catalogue: qt-not-the-function-k. -/
theorem phi_three_one_zmod_three : phi 3 (1 : ZMod 3) = 0 := by
  simp [phi]
  decide

/-- The source's field is `ℂ`; `ZMod 3` is not a subfield of `ℂ`: it admits no ring map to `ℂ`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.1, unnumbered, pdf p. 32.
Catalogue: qt-not-the-function-k. -/
theorem not_nonempty_ringHom_zmod_three_complex : ¬ Nonempty (ZMod 3 →+* ℂ) := by
  rintro ⟨f⟩
  have h := map_natCast f 3
  rw [ZMod.natCast_self, map_zero] at h
  norm_num at h

/-- The printed case back: over `ℂ`, `φ_3(1) = 3`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.1, unnumbered, pdf p. 32.
Catalogue: qt-not-the-function-k. -/
theorem phi_three_one_complex : phi 3 (1 : ℂ) = 3 := by
  simp [phi]

/-- At `k = 0` the sum is empty: `φ_0(ζ) = 0` (degenerate).
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.1, unnumbered, pdf p. 32.
Catalogue: qt-not-the-function-k. -/
theorem phi_zero (ζ : ℂ) : phi 0 ζ = 0 := by
  simp [phi]

/-- The source's `φ_k` starts at `k = 1`; `k = 0` lies outside it.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.1, unnumbered, pdf p. 32.
Catalogue: qt-not-the-function-k. -/
theorem not_one_le_zero : ¬ (1 ≤ (0 : ℕ)) := by
  decide

end TorusKnotGroup.WideningPhi
