import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.Cocycle
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Octahedra

/-!
# The corners of the octahedra of a double twist knot

The corners at the translates of `F` of the eight tetrahedra of a double twist knot fit together to
one fundamental domain of the cusp: the signed sum of their values is `-1`, whatever the coordinates
of the vertices are.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.EvenFrame.sum_cornerSum`
* `KashaevVolumeConjecture.DoubleTwist.OddFrame.sum_cornerSum`
-/

noncomputable section

namespace KashaevVolumeConjecture.DoubleTwist

open CornerCount

variable {G P : Type*} [Group G] [MulAction G P] {F p₁ p₂ : P} {q : P → ℤ × ℤ} {X v A B L : G}

/-- **The corners of the octahedra for an even first band.** -/
theorem EvenFrame.sum_cornerSum (h : EvenFrame X v A B L F p₁ p₂) (hq : IsTranslated G F q)
    (hqX : ∀ y, y ≠ F → q (X • y) = q y + (1, 0)) (hqL : ∀ y, y ≠ F → q (L • y) = q y + (0, 1))
    (hp₁ : ∀ δ : G, δ • F ≠ p₁) (hp₂ : ∀ δ : G, δ • F ≠ p₂) (hAF : A • F ≠ F) (hBF : B • F ≠ F) :
    ∑ t, evenSign t * cornerSum G F q (evenTetrahedra X v A B F p₁ p₂ t) = -1 := by
  have hne : ∀ t, evenTetrahedra X v A B F p₁ p₂ t 2 ≠ evenTetrahedra X v A B F p₁ p₂ t 3 :=
    fun t => by
    obtain ⟨γ, δ, h2, h3, hne⟩ := h.exists_smul_ne hAF hBF t
    rwa [h2, h3] at hne
  obtain ⟨hXF, hLF, hv, hA, hB, hAv, hAB, hvB, hX⟩ := h
  have hXp₂ : ∀ δ : G, δ • F ≠ X • p₂ := fun δ h => hp₂ (X⁻¹ * δ) (by
    rw [mul_smul, h, inv_smul_smul])
  have i : ∀ {σ : G} {y z : P}, σ • y = z → σ⁻¹ • z = y := fun h => inv_smul_eq_iff.2 h.symm
  have hAB' : ∀ y : P, A • B • y = B • A • L • y := fun y => by
    rw [smul_smul, hAB, mul_smul, mul_smul]
  have hAB'' : ∀ y : P, A • B • L⁻¹ • A⁻¹ • y = B • y := fun y => by
    rw [hAB', smul_inv_smul, smul_inv_smul]
  have hvB' : ∀ y : P, v • B • X • y = X • B • y := fun y => by
    rw [smul_smul, hvB, mul_smul, mul_smul, inv_smul_smul]
  have hAv' : ∀ y : P, v • A • y = A • v • y := fun y => by rw [smul_smul, ← hAv, mul_smul]
  have hvBF : v • B • F = X • B • F := by rw [← hvB', hXF]
  have hABF : A • B • F = B • A • F := by rw [hAB', hLF]
  have hp₂' : A • B • L⁻¹ • A⁻¹ • p₂ = p₂ := by rw [hAB'', hB]
  have hXp₂' : v • A • B • X • L⁻¹ • A⁻¹ • p₂ = X • p₂ := by
    rw [hAv', hvB', ← inv_smul_eq_iff.2 hp₂'.symm, hX]
  have t1 := cornerSum_eq_of_smul hq hp₁ hp₂ (C := F) (D := B • F) (hne 0) 1 B (x₁ := p₁)
    (y₁ := p₂) (D₁ := B • F) (x₂ := B⁻¹ • p₁) (y₂ := p₂) (C₂ := B⁻¹ • F) (one_smul _ _)
    (one_smul _ _) (one_smul _ _) (one_smul _ _) rfl (smul_inv_smul _ _) hB (smul_inv_smul _ _)
  have t2 := cornerSum_eq_of_smul hq hp₁ hp₂ (C := B • F) (D := A • B • F) (hne 1) B (A * B)
    (x₁ := B⁻¹ • p₁) (y₁ := p₂) (D₁ := A • F) (x₂ := B⁻¹ • p₁) (y₂ := L⁻¹ • A⁻¹ • p₂)
    (C₂ := L⁻¹ • A⁻¹ • F) rfl (smul_inv_smul _ _) hB hABF.symm (mul_smul _ _ _)
    (by rw [mul_smul, smul_inv_smul, hA]) (by rw [mul_smul, hp₂']) (by rw [mul_smul, hAB''])
  have t3 := cornerSum_eq_of_smul hq hp₁ hp₂ (C := A • F) (D := A • B • F) (hne 2) A (A * B)
    (x₁ := p₁) (y₁ := A⁻¹ • p₂) (D₁ := B • F) (x₂ := B⁻¹ • p₁) (y₂ := L⁻¹ • A⁻¹ • p₂)
    (C₂ := B⁻¹ • F) rfl hA (smul_inv_smul _ _) rfl (mul_smul _ _ _)
    (by rw [mul_smul, smul_inv_smul, hA]) (by rw [mul_smul, hp₂']) (by rw [mul_smul, smul_inv_smul])
  have t4 := cornerSum_eq_of_smul hq hp₁ hp₂ (C := F) (D := A • F) (hne 3) 1 A (x₁ := p₁)
    (y₁ := p₂) (D₁ := A • F) (x₂ := p₁) (y₂ := A⁻¹ • p₂) (C₂ := A⁻¹ • F) (one_smul _ _)
    (one_smul _ _) (one_smul _ _) (one_smul _ _) rfl hA (smul_inv_smul _ _) (smul_inv_smul _ _)
  have s1 := cornerSum_eq_of_smul hq hp₁ hXp₂ (C := F) (D := v • B • F) (hne 4) 1 (v * B)
    (x₁ := p₁) (y₁ := X • p₂) (D₁ := X • B • F) (x₂ := B⁻¹ • p₁) (y₂ := X • p₂)
    (C₂ := X • B⁻¹ • F) (one_smul _ _) (one_smul _ _) (one_smul _ _) (by rw [one_smul, hvBF])
    (mul_smul _ _ _) (by rw [mul_smul, smul_inv_smul, hv]) (by rw [mul_smul, hvB', hB])
    (by rw [mul_smul, hvB', smul_inv_smul, hXF])
  have s2 := cornerSum_eq_of_smul hq hp₁ hXp₂ (C := v • B • F) (D := v • A • B • F) (hne 5) (v * B)
    (v * A * B) (x₁ := B⁻¹ • p₁) (y₁ := X • p₂) (D₁ := A • F) (x₂ := B⁻¹ • p₁)
    (y₂ := X • L⁻¹ • A⁻¹ • p₂) (C₂ := L⁻¹ • A⁻¹ • F) (mul_smul _ _ _)
    (by rw [mul_smul, smul_inv_smul, hv]) (by rw [mul_smul, hvB', hB]) (by rw [mul_smul, hABF])
    (by rw [mul_smul, mul_smul]) (by rw [mul_smul, mul_smul, smul_inv_smul, hA, hv])
    (by rw [mul_smul, mul_smul, hXp₂']) (by rw [mul_smul, mul_smul, hAB''])
  have s3 := cornerSum_eq_of_smul hq hp₁ hXp₂ (C := A • F) (D := v • A • B • F) (hne 6) A
    (v * A * B) (x₁ := p₁) (y₁ := X • A⁻¹ • p₂) (D₁ := X • B • F) (x₂ := B⁻¹ • p₁)
    (y₂ := X • L⁻¹ • A⁻¹ • p₂) (C₂ := X • B⁻¹ • F) rfl hA hX (by rw [hAv', hvBF])
    (by rw [mul_smul, mul_smul]) (by rw [mul_smul, mul_smul, smul_inv_smul, hA, hv])
    (by rw [mul_smul, mul_smul, hXp₂']) (by rw [mul_smul, mul_smul, hAv', hvB', smul_inv_smul, hXF])
  have s4 := cornerSum_eq_of_smul hq hp₁ hXp₂ (C := F) (D := A • F) (hne 7) 1 A (x₁ := p₁)
    (y₁ := X • p₂) (D₁ := A • F) (x₂ := p₁) (y₂ := X • A⁻¹ • p₂) (C₂ := A⁻¹ • F) (one_smul _ _)
    (one_smul _ _) (one_smul _ _) (one_smul _ _) rfl hA hX (smul_inv_smul _ _)
  -- the coordinates
  have hσp₂ : ∀ σ : G, σ⁻¹ • p₂ ≠ F := fun σ h => hp₂ σ (inv_smul_eq_iff.1 h).symm
  have hσF : ∀ {σ : G}, σ • F ≠ F → σ⁻¹ • F ≠ F := fun h h' => h (inv_smul_eq_iff.1 h').symm
  have hqL' : ∀ {y}, y ≠ F → q (L⁻¹ • y) = q y - (0, 1) := fun {y} hy => by
    have h := hqL (L⁻¹ • y) fun h => hy ((inv_smul_eq_iff.1 h).trans hLF)
    rw [smul_inv_smul] at h
    rw [h, add_sub_cancel_right]
  have hp₂F : p₂ ≠ F := by simpa using hσp₂ 1
  have e₁ := hqX _ (show L⁻¹ • A⁻¹ • p₂ ≠ F by rw [smul_smul, ← mul_inv_rev]; exact hσp₂ _)
  rw [Fin.sum_univ_eight]
  show 1 * cornerSum G F q ![p₁, p₂, F, B • F] + 1 * cornerSum G F q ![p₁, p₂, B • F, A • B • F] +
    -1 * cornerSum G F q ![p₁, p₂, A • F, A • B • F] + -1 * cornerSum G F q ![p₁, p₂, F, A • F] +
    -1 * cornerSum G F q ![p₁, X • p₂, F, v • B • F] +
    -1 * cornerSum G F q ![p₁, X • p₂, v • B • F, v • A • B • F] +
    1 * cornerSum G F q ![p₁, X • p₂, A • F, v • A • B • F] +
    1 * cornerSum G F q ![p₁, X • p₂, F, A • F] = -1
  rw [t1, t2, t3, t4, s1, s2, s3, s4]
  simp only [triangleForm, e₁, hqX _ hp₂F, hqX _ hBF, hqX _ (hσF hBF), hqX _ (hσp₂ A),
    hqL' (hσp₂ A), hqL' (hσF hAF), Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

/-- **The corners of the octahedra for an odd first band.** -/
theorem OddFrame.sum_cornerSum (h : OddFrame X v A B L F p₁ p₂) (hq : IsTranslated G F q)
    (hqX : ∀ y, y ≠ F → q (X • y) = q y + (1, 0)) (hqL : ∀ y, y ≠ F → q (L • y) = q y + (0, 1))
    (hp₁ : ∀ δ : G, δ • F ≠ p₁) (hp₂ : ∀ δ : G, δ • F ≠ p₂) (hABF : A • F ≠ B • F)
    (hBF : B • F ≠ F) :
    ∑ t, oddSign t * cornerSum G F q (oddTetrahedra X v A B F p₁ p₂ t) = -1 := by
  have hne : ∀ t, oddTetrahedra X v A B F p₁ p₂ t 2 ≠ oddTetrahedra X v A B F p₁ p₂ t 3 :=
    fun t => by
    obtain ⟨γ, δ, h2, h3, hne⟩ := h.exists_smul_ne hABF hBF t
    rwa [h2, h3] at hne
  obtain ⟨hXF, hLF, hv, hA, hB, hAv, hAB, hvB, hX⟩ := h
  have hXp₂ : ∀ δ : G, δ • F ≠ X • p₂ := fun δ h => hp₂ (X⁻¹ * δ) (by
    rw [mul_smul, h, inv_smul_smul])
  have i : ∀ {σ : G} {y z : P}, σ • y = z → σ⁻¹ • z = y := fun h => inv_smul_eq_iff.2 h.symm
  have hAB' : ∀ y : P, B⁻¹ • A • L • y = A • X • B • y := fun y => by
    rw [← mul_smul, ← mul_smul, hAB, mul_smul, mul_smul]
  have hvB' : ∀ y : P, v • B • X • y = X • B • y := fun y => by
    rw [smul_smul, hvB, mul_smul, mul_smul, inv_smul_smul]
  have hAv' : ∀ y : P, v • A • y = A • v • y := fun y => by rw [smul_smul, ← hAv, mul_smul]
  have hvBF : v • B • F = X • B • F := by rw [← hvB', hXF]
  have hABF' : B⁻¹ • A • F = A • X • B • F := by rw [← hAB', hLF]
  have hvB'' : ∀ y : P, v • y = X • B • X⁻¹ • B⁻¹ • y := fun y => by
    rw [← hvB', smul_inv_smul, smul_inv_smul]
  have hp₁' : B⁻¹ • A • L • X⁻¹ • B⁻¹ • p₁ = p₁ := by rw [hAB', ← hvB'', hv, hA]
  have hp₂' : B⁻¹ • A • X⁻¹ • A⁻¹ • p₂ = X • p₂ := i (smul_left_cancel v (by rw [hvB', hB, hX]))
  have t1 := cornerSum_eq_of_smul hq hp₁ hp₂ (C := F) (D := B • F) (hne 0) 1 B (x₁ := p₁)
    (y₁ := p₂) (D₁ := B • F) (x₂ := B⁻¹ • p₁) (y₂ := p₂) (C₂ := B⁻¹ • F) (one_smul _ _)
    (one_smul _ _) (one_smul _ _) (one_smul _ _) rfl (smul_inv_smul _ _) hB (smul_inv_smul _ _)
  have t2 := cornerSum_eq_of_smul hq hp₁ hp₂ (C := B • F) (D := A • F) (hne 1) B A
    (x₁ := B⁻¹ • p₁) (y₁ := p₂) (D₁ := B⁻¹ • A • F) (x₂ := p₁) (y₂ := A⁻¹ • p₂)
    (C₂ := A⁻¹ • B • F) rfl (smul_inv_smul _ _) hB (smul_inv_smul _ _) rfl hA (smul_inv_smul _ _)
    (smul_inv_smul _ _)
  have t3 := cornerSum_eq_of_smul hq hp₁ hp₂ (C := A • F) (D := B⁻¹ • A • F) (hne 2) A (B⁻¹ * A)
    (x₁ := p₁) (y₁ := A⁻¹ • p₂) (D₁ := X • B • F) (x₂ := L • X⁻¹ • B⁻¹ • p₁) (y₂ := A⁻¹ • p₂)
    (C₂ := L • B⁻¹ • F) rfl hA (smul_inv_smul _ _) hABF'.symm (mul_smul _ _ _)
    (by rw [mul_smul, hp₁']) (by rw [mul_smul, smul_inv_smul, i hB])
    (by rw [mul_smul, hAB', smul_inv_smul, hXF])
  have t4 := cornerSum_eq_of_smul hq hp₁ hp₂ (C := F) (D := B⁻¹ • A • F) (hne 3) 1 (B⁻¹ * A)
    (x₁ := p₁) (y₁ := p₂) (D₁ := B⁻¹ • A • F) (x₂ := L • X⁻¹ • B⁻¹ • p₁) (y₂ := A⁻¹ • p₂)
    (C₂ := A⁻¹ • B • F)
    (one_smul _ _) (one_smul _ _) (one_smul _ _) (one_smul _ _) (mul_smul _ _ _)
    (by rw [mul_smul, hp₁']) (by rw [mul_smul, smul_inv_smul, i hB])
    (by rw [mul_smul, smul_inv_smul, inv_smul_smul])
  have s1 := cornerSum_eq_of_smul hq hp₁ hXp₂ (C := F) (D := v • B • F) (hne 4) 1 (v * B)
    (x₁ := p₁) (y₁ := X • p₂) (D₁ := X • B • F) (x₂ := B⁻¹ • p₁) (y₂ := X • p₂)
    (C₂ := X • B⁻¹ • F) (one_smul _ _) (one_smul _ _) (one_smul _ _) (by rw [one_smul, hvBF])
    (mul_smul _ _ _) (by rw [mul_smul, smul_inv_smul, hv]) (by rw [mul_smul, hvB', hB])
    (by rw [mul_smul, hvB', smul_inv_smul, hXF])
  have s2 := cornerSum_eq_of_smul hq hp₁ hXp₂ (C := v • B • F) (D := v • A • F) (hne 5)
    (v * B) (v * A) (x₁ := B⁻¹ • p₁) (y₁ := X • p₂) (D₁ := B⁻¹ • A • F) (x₂ := p₁)
    (y₂ := X⁻¹ • A⁻¹ • p₂) (C₂ := A⁻¹ • B • F) (mul_smul _ _ _)
    (by rw [mul_smul, smul_inv_smul, hv]) (by rw [mul_smul, hvB', hB])
    (by rw [mul_smul, smul_inv_smul]) (mul_smul _ _ _) (by rw [mul_smul, hA, hv])
    (by rw [mul_smul, hX]) (by rw [mul_smul, smul_inv_smul])
  have s3 := cornerSum_eq_of_smul hq hp₁ hXp₂ (C := v • A • F) (D := B⁻¹ • A • F) (hne 6)
    (v * A) (B⁻¹ * A) (x₁ := p₁) (y₁ := X⁻¹ • A⁻¹ • p₂) (D₁ := B • F)
    (x₂ := L • X⁻¹ • B⁻¹ • p₁) (y₂ := X⁻¹ • A⁻¹ • p₂) (C₂ := L • X⁻¹ • B⁻¹ • F) (mul_smul _ _ _)
    (by rw [mul_smul, hA, hv]) (by rw [mul_smul, hX]) (by rw [mul_smul, hAv', hvBF, hABF'])
    (mul_smul _ _ _) (by rw [mul_smul, hp₁']) (by rw [mul_smul, hp₂'])
    (by rw [mul_smul, hAB', ← hvB'', hAv'])
  have s4 := cornerSum_eq_of_smul hq hp₁ hXp₂ (C := F) (D := B⁻¹ • A • F) (hne 7) 1 (B⁻¹ * A)
    (x₁ := p₁) (y₁ := X • p₂) (D₁ := B⁻¹ • A • F) (x₂ := L • X⁻¹ • B⁻¹ • p₁)
    (y₂ := X⁻¹ • A⁻¹ • p₂) (C₂ := A⁻¹ • B • F)
    (one_smul _ _) (one_smul _ _) (one_smul _ _) (one_smul _ _) (mul_smul _ _ _)
    (by rw [mul_smul, hp₁']) (by rw [mul_smul, hp₂'])
    (by rw [mul_smul, smul_inv_smul, inv_smul_smul])
  -- the coordinates
  have hσ : ∀ {y : P}, (∀ δ : G, δ • F ≠ y) → ∀ σ : G, σ⁻¹ • y ≠ F := fun h σ h' =>
    h σ (inv_smul_eq_iff.1 h').symm
  have hBF' : B⁻¹ • F ≠ F := fun h => hBF (inv_smul_eq_iff.1 h).symm
  have hqX' : ∀ {y}, y ≠ F → q (X⁻¹ • y) = q y - (1, 0) := fun {y} hy => by
    have h := hqX (X⁻¹ • y) fun h => hy ((inv_smul_eq_iff.1 h).trans hXF)
    rw [smul_inv_smul] at h
    rw [h, add_sub_cancel_right]
  have hp₂F : p₂ ≠ F := by simpa using hσ hp₂ 1
  have e₁ := hqL (X⁻¹ • B⁻¹ • p₁) (by rw [smul_smul, ← mul_inv_rev]; exact hσ hp₁ _)
  have e₂ := hqL (X⁻¹ • B⁻¹ • F) fun h => hBF' ((inv_smul_eq_iff.1 h).trans hXF)
  rw [Fin.sum_univ_eight]
  show 1 * cornerSum G F q ![p₁, p₂, F, B • F] + 1 * cornerSum G F q ![p₁, p₂, B • F, A • F] +
    1 * cornerSum G F q ![p₁, p₂, A • F, B⁻¹ • A • F] +
    -1 * cornerSum G F q ![p₁, p₂, F, B⁻¹ • A • F] +
    -1 * cornerSum G F q ![p₁, X • p₂, F, v • B • F] +
    -1 * cornerSum G F q ![p₁, X • p₂, v • B • F, v • A • F] +
    -1 * cornerSum G F q ![p₁, X • p₂, v • A • F, B⁻¹ • A • F] +
    1 * cornerSum G F q ![p₁, X • p₂, F, B⁻¹ • A • F] = -1
  rw [t1, t2, t3, t4, s1, s2, s3, s4]
  simp only [triangleForm, e₁, e₂, hqX _ hp₂F, hqX _ hBF, hqX _ hBF', hqL _ hBF', hqX' (hσ hp₂ A),
    hqX' (hσ hp₁ B), hqX' hBF', Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

end KashaevVolumeConjecture.DoubleTwist

end
