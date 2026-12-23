/-
Automorphisms which keep a bounded family short are small.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Bounds

/-!
# Automorphisms which keep a family short

An automorphism which carries every class of a bounded family to a short one carries, with its
inverse, every short class to a class that crosses short classes boundedly.  So it is small as
soon as that makes it small.

## Main definitions

* `NormalSurfaces.Conjugacy.crossingBound`: the bound of the crossings.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.IsBoundedFamily.inter_smul_le`: the crossings.
* `NormalSurfaces.Conjugacy.computable_crossingBound`: their bound is computable.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- The crossings of short classes with the images of short classes, for a family of at most
`H` classes with the bound `b` whose images have length at most `N`. -/
def crossingBound (b : ℕ → ℕ) (H L N : ℕ) : ℕ :=
  b (b 0 * (H * b (b 0 * (H * b (N + b 0)) + L)) + L)

/-- The bound of the crossings is computable in the genus and the length. -/
theorem computable_crossingBound {b : ℕ → ℕ → ℕ} {H L : ℕ → ℕ} (hb : Computable₂ b)
    (hH : Computable H) (hL : Computable L) :
    Computable₂ fun G N => crossingBound (b G) (H G) (L G) N := by
  have h0 : Computable fun p : ℕ × ℕ => b p.1 0 :=
    hb.comp Computable.fst (Computable.const 0)
  have hstep : ∀ {u : ℕ × ℕ → ℕ}, Computable u →
      Computable fun p : ℕ × ℕ => b p.1 0 * (H p.1 * b p.1 (u p)) := fun hu =>
    Primrec.nat_mul.to_comp.comp h0 (Primrec.nat_mul.to_comp.comp (hH.comp Computable.fst)
      (hb.comp Computable.fst hu))
  exact (hb.comp Computable.fst (Primrec.nat_add.to_comp.comp (hstep (Primrec.nat_add.to_comp.comp
    (hstep (Primrec.nat_add.to_comp.comp Computable.snd h0)) (hL.comp Computable.fst)))
    (hL.comp Computable.fst))).to₂

namespace MarkedSurface

variable {G : ℕ} {M : MarkedSurface G} {F₀ : Finset M.Curve} {b : ℕ → ℕ} {H : ℕ}

/-- **Crossings with the images of short classes**, for an automorphism which keeps the bounded
family short. -/
theorem IsBoundedFamily.inter_smul_le (hF : M.IsBoundedFamily b F₀) (hcard : F₀.card ≤ H)
    {L N : ℕ} (φ : MulAut (SurfaceGroup G)) (h : ∀ x ∈ F₀, classLength (φ • x).1 ≤ N)
    (c d : M.Curve) (hc : classLength c.1 ≤ L) (hd : classLength d.1 ≤ L) :
    M.inter (φ • c) d ≤ crossingBound b H L N := by
  obtain ⟨hlen, hfill, -, hinter⟩ := hF
  -- a class whose crossings with the family are bounded is short
  have hshort : ∀ {B} (e : M.Curve), (∀ x ∈ F₀, M.inter x e ≤ B) →
      classLength e.1 ≤ b 0 * (H * B) := fun {B} e he =>
    (hfill 0 e).trans (Nat.mul_le_mul_left _ (((Finset.sum_le_card_nsmul F₀ _ B he).trans_eq
      (smul_eq_mul _ _)).trans (Nat.mul_le_mul_right _ hcard)))
  have hinv : ∀ x ∈ F₀, classLength (φ⁻¹ • x).1 ≤ b 0 * (H * b (N + b 0)) := fun x hx =>
    hshort _ fun y hy => by
      rw [← M.inter_smul φ, smul_inv_smul]
      exact hinter _ _ ((h y hy).trans (Nat.le_add_right _ _))
        ((hlen 0 x hx).trans (Nat.le_add_left _ _))
  exact hinter _ _ ((hshort _ fun x hx => by
    rw [← M.inter_smul φ⁻¹, inv_smul_smul]
    exact hinter _ _ ((hinv x hx).trans (Nat.le_add_right _ _))
      (hc.trans (Nat.le_add_left _ _))).trans (Nat.le_add_right _ _))
    (hd.trans (Nat.le_add_left _ _))

end MarkedSurface

end NormalSurfaces.Conjugacy

end
