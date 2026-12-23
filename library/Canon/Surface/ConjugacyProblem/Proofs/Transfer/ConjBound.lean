/-
A computable bound on the automorphisms whose short curves cross little.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Model.Transport
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Bound
import Canon.Surface.ConjugacyProblem.Proofs.Transfer.Displacement

/-!
# Small automorphisms from crossings

If an automorphism carries every short class to one which crosses short classes little then one
conjugate of it sends all generators to short elements, and so does one conjugate of its inverse.
The product of the two is inner, by a short element, so the automorphism is small.

## Main results

* `NormalSurfaces.Conjugacy.IsSmallOuter.of_images`: small from the images in both directions.
* `NormalSurfaces.Conjugacy.exists_isSmallOuter_of_inter`: the bound, computable.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Function Canon
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- An automorphism is small if one conjugate of it and one of its inverse send every generator
to short elements, as conjugators are bounded. -/
theorem IsSmallOuter.of_images {G N : ℕ} {β : ℕ → ℕ → ℕ} (hβ : ConjugatorBound β) (hG : 2 ≤ G)
    {φ : MulAut (SurfaceGroup G)} {w w' : SurfaceGroup G}
    (h : ∀ s, HasLengthLE (w * φ (PresentedGroup.of s) * w⁻¹) N)
    (h' : ∀ s, HasLengthLE (w' * φ⁻¹ (PresentedGroup.of s) * w'⁻¹) N) :
    IsSmallOuter ((2 * β G (N * N) + 1) * N) φ := by
  set ψ₁ := MulAut.conj w * φ
  set ψ₂ := MulAut.conj w' * φ⁻¹
  have h₁ : ∀ s, HasLengthLE (ψ₁ (PresentedGroup.of s)) N := h
  have h₂ : ∀ s, HasLengthLE (ψ₂ (PresentedGroup.of s)) N := h'
  set v := w * φ w'
  have hv : ∀ x, ψ₁ (ψ₂ x) = v * x * v⁻¹ := fun x => by
    simp [ψ₁, ψ₂, v, mul_assoc]
  have hlen : HasLengthLE v (β G (N * N)) := (hβ G hG (N * N)).1 v fun s => hv _ ▸ (h₂ s).map h₁
  refine ⟨w, fun s => ⟨(h₁ s).mono (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩⟩
  have hs : ψ₁.symm (PresentedGroup.of s) = ψ₂ (v⁻¹ * PresentedGroup.of s * v) :=
    ψ₁.symm_apply_eq.2 (by rw [hv]; group)
  show HasLengthLE (ψ₁.symm (PresentedGroup.of s)) _
  rw [hs]
  exact ((hlen.inv.mul (hasLengthLE_of s)).mul hlen).map h₂ |>.mono
    (Nat.mul_le_mul_right _ (by omega))

/-- The lengths of the curves which are asked about. -/
def askedLength (ℓ G : ℕ) : ℕ :=
  (4 * (G - 1) + 1) * ((G - 1) * ℓ + 2 * (G - 1))

/-- The lengths of the images of the generators. -/
def transferLength (K G B : ℕ) : ℕ :=
  (4 * (G - 1) + 1) * (K * ((2 * (G - 1) + 1) * ((G - 1) * (B + 1)) + 1) + 2 * (G - 1))

/-- The asked lengths are computable. -/
theorem computable_askedLength (ℓ : ℕ) : Computable (askedLength ℓ) := by
  have hm : Primrec fun G : ℕ => G - 1 := Primrec.pred
  exact (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) hm))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hm (Primrec.const ℓ))
      (Primrec.nat_mul.comp (Primrec.const 2) hm))).to_comp

/-- The lengths of the images are computable. -/
theorem computable_transferLength (K : ℕ) : Computable₂ (transferLength K) := by
  have hm : Primrec fun q : ℕ × ℕ => q.1 - 1 := Primrec.pred.comp Primrec.fst
  exact (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) hm))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const K) (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hm))
        (Primrec.nat_mul.comp hm (Primrec.succ.comp Primrec.snd)))))
      (Primrec.nat_mul.comp (Primrec.const 2) hm))).to_comp.to₂

/-- **Small from crossings.**  With a computable length and a computable bound, an automorphism
is small if the images of the short classes cross the short classes at most `B` times. -/
theorem exists_isSmallOuter_of_inter :
    ∃ (L : ℕ → ℕ) (b : ℕ → ℕ → ℕ), Computable L ∧ Computable₂ b ∧
      ∀ {G : ℕ} (M : MarkedSurface G) (φ : MulAut (SurfaceGroup G)) (B : ℕ),
        (∀ c d : M.Curve, classLength c.1 ≤ L G → classLength d.1 ≤ L G →
          M.inter (φ • c) d ≤ B) → IsSmallOuter (b G B) φ := by
  obtain ⟨E, _, _, _, p, hp, hps, ⟨N⟩, ⟨χ⟩⟩ := exists_genusTwo_necklace
  obtain ⟨ℓ, K, hK⟩ := exists_conj_bound N (by omega) hp hps χ.symm
  obtain ⟨β, hβc, hβ⟩ := exists_conjugatorBound
  refine ⟨askedLength ℓ,
    fun G B => (2 * β G (transferLength K G B * transferLength K G B) + 1) * transferLength K G B,
    computable_askedLength ℓ, ?_, fun {G} M φ B hinter => ?_⟩
  · have hN : Computable fun q : ℕ × ℕ => transferLength K q.1 q.2 := computable_transferLength K
    exact (Primrec.nat_mul.to_comp.comp (Computable.succ.comp (Primrec.nat_mul.to_comp.comp
      (Computable.const 2) (hβc.comp Computable.fst (Primrec.nat_mul.to_comp.comp hN hN)))) hN).to₂
  obtain ⟨m, rfl⟩ : ∃ m, G = m + 1 := ⟨G - 1, by have := M.two_le; omega⟩
  obtain ⟨x₀, e, ⟨A⟩⟩ := exists_adaptedCover (StandardCollar.orientation 2) hp hps χ.symm M
  set M' : MarkedSurface (m + 1) := { M with base := x₀, marking := e }
  let f : M'.Curve → M.Curve := fun c => ⟨c.1, M'.exists_carries_of_curve M c⟩
  have hφ : ∀ c d : M'.Curve, classLength c.1 ≤ askedLength ℓ (m + 1) →
      classLength d.1 ≤ askedLength ℓ (m + 1) → M'.inter (φ • c) d ≤ B := fun c d hc hd => by
    rw [M.inter_congr M' (c := φ • f c) (d := f d) (c' := φ • c) (d' := d) rfl rfl]
    exact hinter _ _ hc hd
  have hφ' : ∀ c d : M'.Curve, classLength c.1 ≤ askedLength ℓ (m + 1) →
      classLength d.1 ≤ askedLength ℓ (m + 1) → M'.inter (φ⁻¹ • c) d ≤ B := fun c d hc hd => by
    rw [← M'.inter_smul φ, smul_inv_smul, M'.inter_comm]
    exact hφ d c hd hc
  simp only [askedLength, Nat.add_sub_cancel] at hφ hφ'
  obtain ⟨w, hw⟩ := hK A φ B hφ
  obtain ⟨w', hw'⟩ := hK A φ⁻¹ B hφ'
  have hm : transferLength K (m + 1) B =
      (4 * m + 1) * (K * ((2 * m + 1) * (m * (B + 1)) + 1) + 2 * m) := by
    simp [transferLength]
  show IsSmallOuter ((2 * β (m + 1) (_ * _) + 1) * _) φ
  rw [hm]
  exact IsSmallOuter.of_images hβ M.two_le hw hw'

end NormalSurfaces.Conjugacy

end
