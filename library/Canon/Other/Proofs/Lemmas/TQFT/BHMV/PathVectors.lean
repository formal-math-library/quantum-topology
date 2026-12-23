import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StablePaths
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceDimension

/-!
# The vectors of coloured paths

A colouring of the petals with a path of colours from `0` to `0` gives a vector of the state space
of the standard handlebody: the bundles of the petals joined by forks along the path. At `A` a
primitive root of order `4 r` these vectors are independent: the bands separate the colourings and
the merges along a path pair with the forks along that path alone.

## Main definitions

* `Canon.BHMVPlanar.petalPathVector`

## Main results

* `Canon.BHMVPlanar.linearIndependent_petalPathVector`
-/

noncomputable section

open Finset Module CategoryTheory
open Canon.PlanarMatching (petalSize)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

namespace ColouredPath

variable {k m g : ℕ}

/-- The colours of the bundles of a coloured path, two to a petal, continued by zeros. -/
def bundles (x : ColouredPath k m g) (t : ℕ) : ℕ :=
  if h : t / 2 < g then (x.1.1 ⟨t / 2, h⟩ : ℕ) else 0

/-- The colours along a coloured path, continued by zeros. -/
def colours (x : ColouredPath k m g) (t : ℕ) : ℕ :=
  if h : t < 2 * g + 1 then (x.1.2 ⟨t, h⟩ : ℕ) else 0

theorem bundles_two_mul (x : ColouredPath k m g) (j : Fin g) :
    x.bundles (2 * (j : ℕ)) = (x.1.1 j : ℕ) ∧ x.bundles (2 * (j : ℕ) + 1) = (x.1.1 j : ℕ) := by
  have h₁ : 2 * (j : ℕ) / 2 = j := by omega
  have h₂ : (2 * (j : ℕ) + 1) / 2 = j := by omega
  simp [bundles, h₁, h₂]

theorem colours_zero (x : ColouredPath k m g) : x.colours 0 = 0 := by
  rw [colours, dif_pos (by omega)]
  exact (mem_filter.1 x.2).2.1

theorem colours_two_mul_self (x : ColouredPath k m g) : x.colours (2 * g) = 0 := by
  rw [colours, dif_pos (by omega)]
  exact (mem_filter.1 x.2).2.2.1

theorem truncatedCG_colours (x : ColouredPath k m g) {t : ℕ} (ht : t < 2 * g) :
    TL.truncatedCG k (x.colours t) (x.bundles t) (x.colours (t + 1)) = 1 := by
  rw [colours, dif_pos (by omega), bundles, dif_pos (by omega), colours, dif_pos (by omega)]
  exact (mem_filter.1 x.2).2.2.2 ⟨t, ht⟩

end ColouredPath

variable {k m g : ℕ}

/-- The loop value is minus the quantum two at the square of the parameter. -/
theorem neg_qInt_sq_two (A : ℂˣ) :
    -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) = -qInt (A ^ 2) 2 := by
  simp [qInt, qNat, Finset.sum_range_succ, inv_pow]

/-- The vector of a coloured path: the bundles of its petals joined by forks along the path. -/
def petalPathVector (A : ℂˣ) {δ : ℂ} (hδ : δ ≠ 0) (x : ColouredPath k m g) :
    bhmvStateSpace ℂ A [g] :=
  Submodule.mkQ _ (petalVector A δ (fun j => (x.1.1 j : ℕ))
    (TL.stableClose hδ (petalSize fun j => (x.1.1 j : ℕ))
      ((TL.stableStrands δ).forkPath (A ^ 2) x.bundles x.colours (2 * g))))

/-- At a primitive root of order `4 r` the vectors of the coloured paths are independent. -/
theorem linearIndependent_petalPathVector {r : ℕ} (hr : 3 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (4 * r)) {δ : ℂ} (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
    (hδ0 : δ ≠ 0) :
    LinearIndependent ℂ (petalPathVector A hδ0 : ColouredPath (r - 2) (r - 1) g → _) := by
  classical
  have hA' := IsPrimitiveRoot.coe_units_iff.2 hA
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) r := hA'.pow (by omega) (by ring)
  have hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * r) := hA'.pow (by omega) (by ring)
  have hq : ∀ d : ℕ, 0 < d → d < r - 2 + 2 → qInt (A ^ 2) (d : ℤ) ≠ 0 := fun d h1 h2 =>
    qInt_ne_zero_of_isPrimitiveRoot_sq (m := r) (by push_cast; rwa [← pow_mul]) h1 (by omega)
  have hδq : δ = -qInt (A ^ 2) 2 := hδ.trans (neg_qInt_sq_two A)
  have hu : ∀ j : ℕ, 1 ≤ j → j < r - 2 + 1 →
      (Polynomial.Chebyshev.S ℂ j).eval δ ≠ 0 := fun j _ hj => by
    rw [show δ = ((-A ^ 2 : ℂˣ) : ℂ) + (((-A ^ 2)⁻¹ : ℂˣ) : ℂ) by
      rw [hδ]; simp [inv_pow]; ring]
    exact chebyshevS_ne_zero_of_isPrimitiveRoot_sq (by push_cast; rwa [neg_sq, ← pow_mul])
      (by omega)
  have hG : ∀ n ≤ 2 * (r - 2), IsUnit (TL.gramMatrix δ n).det := fun n hn =>
    hδ ▸ isUnit_det_gramMatrix_of_pow_four (by omega) hA4 (by omega)
  obtain ⟨φ, hφ⟩ := exists_petalPairing (g := g) (m := r - 1) hr (by omega) (by omega) hA4 hA2 hδ
  have hle : ∀ (a : Fin g → Fin (r - 1)) j, (a j : ℕ) ≤ r - 2 := fun a j => by
    have := (a j).isLt; omega
  have hfix : ∀ z : ColouredPath (r - 2) (r - 1) g,
      TL.stableClose hδ0 (petalSize fun j => (z.1.1 j : ℕ))
          ((TL.stableStrands δ).forkPath (A ^ 2) z.bundles z.colours (2 * g)) ≫
          TL.petalIdem δ (fun j => (z.1.1 j : ℕ)) =
        TL.stableClose hδ0 (petalSize fun j => (z.1.1 j : ℕ))
          ((TL.stableStrands δ).forkPath (A ^ 2) z.bundles z.colours (2 * g)) := fun z =>
    TL.stableClose_forkPath_comp_petalIdem hδq hq hδ0 z.bundles_two_mul z.colours_zero
      fun t ht => z.truncatedCG_colours ht
  refine Fintype.linearIndependent_iff.2 fun c hc x => ?_
  obtain ⟨y, hy⟩ := TL.exists_closureTrace_forkPath (a := fun j => (x.1.1 j : ℕ)) hδq hq hδ0
    x.bundles_two_mul x.colours_zero (fun t ht => x.truncatedCG_colours ht)
    x.colours_two_mul_self
  have key := congrArg (φ x.1.1 (TL.petalIdem δ (fun j => (x.1.1 j : ℕ)) ≫ y)) hc
  have hval : ∀ z : ColouredPath (r - 2) (r - 1) g,
      φ x.1.1 (TL.petalIdem δ (fun j => (x.1.1 j : ℕ)) ≫ y) (petalPathVector A hδ0 z) =
        TL.closureTrace (TL.stableClose hδ0 (petalSize fun j => (z.1.1 j : ℕ))
          ((TL.stableStrands δ).forkPath (A ^ 2) z.bundles z.colours (2 * g)) ≫
          (TL.petalIdem δ (fun j => (z.1.1 j : ℕ)) ≫
            TL.petalBand δ (fun j => (z.1.1 j : ℕ)) (fun j => (x.1.1 j : ℕ)) ≫
              TL.petalIdem δ (fun j => (x.1.1 j : ℕ))) ≫ y) := fun z => by
    rw [petalPathVector, hφ]
    conv_lhs => rw [← hfix z]
    simp only [Category.assoc]
  rw [map_sum, map_zero, Finset.sum_eq_single x] at key
  · rw [map_smul, smul_eq_mul, mul_eq_zero] at key
    refine key.resolve_right ?_
    rw [hval, TL.petalIdem_comp_petalBand_comp hu (hle _) (hle _) hG, dif_pos rfl, eqToHom_refl,
      Category.comp_id, Linear.smul_comp, Linear.comp_smul, map_smul, ← Category.assoc, hfix,
      smul_eq_mul]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero
      (TL.closureTrace_jonesWenzl_ne_zero hu (Nat.lt_succ_of_le (hle _ j))))
      ((hy _ x.colours_zero (fun t ht => x.truncatedCG_colours ht) x.colours_two_mul_self).2
        fun t _ => rfl)
  · intro z _ hz
    rw [map_smul, hval, TL.petalIdem_comp_petalBand_comp hu (hle _) (hle _) hG]
    split_ifs with h
    · obtain ⟨⟨a, p⟩, hp⟩ := z
      obtain ⟨⟨a', p'⟩, hp'⟩ := x
      obtain rfl : a = a' := funext fun j => Fin.ext (congrFun h j)
      set z : ColouredPath (r - 2) (r - 1) g := ⟨(a, p), hp⟩ with hz'
      rw [eqToHom_refl, Category.comp_id, Linear.smul_comp, Linear.comp_smul, map_smul,
        ← Category.assoc, hfix]
      suffices h0 : TL.closureTrace (TL.stableClose hδ0 (petalSize fun j => (a j : ℕ))
          ((TL.stableStrands δ).forkPath (A ^ 2) z.bundles z.colours (2 * g)) ≫ y) = 0 by
        rw [h0, smul_zero, smul_zero]
      by_contra h0
      refine hz (Subtype.ext (Prod.ext rfl (funext fun t => Fin.ext ?_)))
      have h1 := (hy _ z.colours_zero (fun s hs => z.truncatedCG_colours hs)
        z.colours_two_mul_self).1 h0 t (by omega)
      simpa [ColouredPath.colours, hz', t.isLt] using h1
    · rw [Limits.zero_comp, Limits.comp_zero, map_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_univ x) h

end Canon.BHMVPlanar

end
