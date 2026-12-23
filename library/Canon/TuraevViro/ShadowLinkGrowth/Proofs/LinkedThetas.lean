/-
The value of two linked theta graphs as a sum over colours.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopAlgebra

/-!
# Two linked theta graphs

Two theta graphs link so that each edge of one passes through a face of the other.  Resolving the
two double crossings of such a picture gives a sum over three colours of squares of tetrahedral
coefficients, weighted by ratios of twists.  In this form the value is visibly symmetric in the
colours of the two graphs, up to the inversion of the twists.

## Main definitions and results

* `TuraevViro.ShadowLink.linkedThetas`: the sum.
* `TuraevViro.ShadowLink.linkedThetas_symm`: its symmetry.
* `TuraevViro.ShadowLink.linkedThetas_zeroColour`: its value when one graph is coloured `0`.
* `TuraevViro.ShadowLink.hopfSum`: the Hopf link as a sum of twists.
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ} (q : ℂˣ)

/-- The edge `x 1` circles `i 0` once against, and `x 0` circles `i 1` once along, the
orientation: the value of the two graphs with twists `t`. -/
def linkedThetas (t : Colour r → ℂ) (i x : Fin 3 → Colour r) : ℂ :=
  ∑ a : Colour r, ∑ h : Colour r, ∑ f : Colour r,
    (colorWeight q a.1 * triangleInv r q (x 1).1 a.1 (i 0).1 * (t (x 1) * t (i 0) / t a) *
        triangleInv r q (x 2).1 a.1 h.1 *
        tetrahedronTerm r q (i 0).1 h.1 (x 0).1 (x 2).1 (x 1).1 a.1 ^ 2) *
      (colorWeight q h.1 * triangleInv r q (x 0).1 h.1 (i 0).1 ^ 2) *
      (colorWeight q f.1 * triangleInv r q (x 0).1 f.1 (i 1).1 * (t f / (t (x 0) * t (i 1))) *
        triangleInv r q f.1 h.1 (i 2).1 *
        tetrahedronTerm r q (i 2).1 (i 0).1 (i 1).1 (x 0).1 f.1 h.1 ^ 2)

open Classical in
/-- The Hopf link of two colours, expanded by the twists of the colours in their product. -/
def hopfSum (t : Colour r → ℂ) (a p : Colour r) : ℂ :=
  ∑ e : Colour r,
    if IsAdmissibleTriple r a.1 e.1 p.1 then colorWeight q e.1 * (t e / (t a * t p)) else 0

variable {q}

/-- A triangle read in the opposite order. -/
theorem triangleInv_reverse (a b c : ℕ) : triangleInv r q a b c = triangleInv r q c b a := by
  rw [triangleInv_swap, triangleInv_rotate, triangleInv_rotate]

/-- A triangle with its last two edges exchanged. -/
theorem triangleInv_swap_right (a b c : ℕ) : triangleInv r q a b c = triangleInv r q a c b := by
  rw [triangleInv_rotate, triangleInv_swap, triangleInv_rotate, triangleInv_rotate]

/-- **Symmetry of the linked graphs**: exchanging them inverts the twists. -/
theorem linkedThetas_symm (t : Colour r → ℂ) (i x : Fin 3 → Colour r) :
    linkedThetas q t i x = linkedThetas q t⁻¹ x i := by
  unfold linkedThetas
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun h _ => sum_comm) ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun h _ => sum_congr rfl fun a _ => ?_
  have e₁ : tetrahedronTerm r q (x 0).1 h.1 (i 0).1 (i 2).1 (i 1).1 f.1 =
      tetrahedronTerm r q (i 2).1 (i 0).1 (i 1).1 (x 0).1 f.1 h.1 := by
    rw [tetrahedronTerm_turn (i 2).1, tetrahedronTerm_swap01 (x 0).1 (i 0).1]
  have e₂ : tetrahedronTerm r q (x 2).1 (x 0).1 (x 1).1 (i 0).1 a.1 h.1 =
      tetrahedronTerm r q (i 0).1 h.1 (x 0).1 (x 2).1 (x 1).1 a.1 := by
    rw [tetrahedronTerm_turn (i 0).1 h.1, tetrahedronTerm_swap23 (x 2).1 h.1]
  rw [e₁, e₂, triangleInv_reverse (i 1).1 f.1 (x 0).1, triangleInv_reverse (i 0).1 h.1 (x 0).1,
    triangleInv_reverse (i 0).1 a.1 (x 1).1, triangleInv_rotate (i 2).1 f.1 h.1,
    triangleInv_swap (x 2).1 a.1 h.1, triangleInv_swap_right a.1 (x 2).1 h.1]
  simp only [Pi.inv_apply, div_eq_mul_inv, mul_inv, inv_inv]
  ring

open Classical in
/-- With one graph coloured `0` the value is the trihedral coefficient of the other. -/
theorem linkedThetas_zeroColour (hr : 2 ≤ r)
    (hz : ∀ d : ℕ, 0 < d → d < r → Canon.qInt q d ≠ 0) {t : Colour r → ℂ}
    (ht : ∀ a, t a ≠ 0) (i : Fin 3 → Colour r) :
    linkedThetas q t i (fun _ => zeroColour) =
      if IsAdmissibleTriple r (i 0).1 (i 1).1 (i 2).1 then
        thetaCoefficient q (i 0).1 (i 1).1 (i 2).1 else 0 := by
  have h0 : ∀ b c : Colour r, triangleInv r q 0 b.1 c.1 =
      if b = c then (colorWeight q b.1)⁻¹ else 0 := triangleInv_zero hr hz
  unfold linkedThetas
  simp only [zeroColour_val, h0]
  rw [sum_eq_single (i 0) (fun a _ ha => by simp [ha]) (by simp),
    sum_eq_single (i 0) (fun h _ hh => by simp [hh]) (by simp),
    sum_eq_single (i 1) (fun f _ hf => by simp [hf]) (by simp)]
  simp only [if_true]
  set g := i 0
  set al := i 1
  set be := i 2
  have hg := colorWeight_ne_zero hr hz g
  have hal := colorWeight_ne_zero hr hz al
  have e₁ : tetrahedronTerm r q g.1 g.1 0 0 0 g.1 = colorWeight q g.1 := by
    have h := triangleInv_mul_tetrahedronTerm_zero hr hz g (zeroColour : Colour r) g
    have e : triangleInv r q g.1 0 g.1 = (colorWeight q g.1)⁻¹ := by
      rw [triangleInv_swap, h0, if_pos rfl]
    rw [zeroColour_val, e, if_pos (inv_ne_zero hg), inv_mul_eq_one₀ hg] at h
    rw [tetrahedronTerm_turn, ← h]
  have e₂ : triangleInv r q g.1 al.1 be.1 * tetrahedronTerm r q be.1 g.1 al.1 0 al.1 g.1 =
      if triangleInv r q g.1 al.1 be.1 ≠ 0 then 1 else 0 := by
    rw [tetrahedronTerm_turn]
    exact triangleInv_mul_tetrahedronTerm_zero hr hz g al be
  rw [e₁, triangleInv_swap al.1 g.1 be.1]
  by_cases hadm : IsAdmissibleTriple r g.1 al.1 be.1
  · have hne := (triangleInv_ne_zero_iff (q := q) hr hz).2 hadm
    rw [if_pos hne] at e₂
    rw [if_pos hadm, eq_inv_of_mul_eq_one_right e₂]
    have hθ : triangleInv r q g.1 al.1 be.1 = (thetaCoefficient q g.1 al.1 be.1)⁻¹ := by
      rw [triangleInv, if_pos hadm]
    rw [hθ, inv_inv]
    have := thetaCoefficient_ne_zero (q := q) hr hz hadm
    have := ht g
    have := ht al
    have := ht (zeroColour : Colour r)
    field_simp
  · rw [if_neg hadm, triangleInv, if_neg hadm]
    simp

end TuraevViro.ShadowLink

end
