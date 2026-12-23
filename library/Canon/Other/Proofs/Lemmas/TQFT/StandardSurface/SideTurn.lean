import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HolesTurnDiffeo
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding

/-!
# Half turns of holes in the surface on one side of the chord

The disc in which the first `j` holes turn lies where the embedding of the surface without its
point furthest to the left translates the plane. So the embedding carries their turn to the turn of
the holes after the first one of the next surface.

## Main results

* `Canon.StandardSurface.sideEmbedding_holesTurn`: the embedding commutes with the turns;
* `Canon.StandardSurface.sideEmbedding_comp_puncturedMap`: the same for the turn as a
  diffeomorphism of the marked surface.

## Main definitions

* `Canon.StandardSurface.holesTurnMarked`: the turn of the first holes on the marked surface.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction QuantumRep

variable {g j : ℕ}

/-- Around the holes the planar map is the translation. -/
theorem sidePlane_of_le {w : ℝ × ℝ} (hg : 0 < g)
    (hr : (w.1 - 3) ^ 2 + w.2 ^ 2 ≤ (3 * g - 3 / 2) ^ 2) (hx : 153 / 100 ≤ w.1) :
    sidePlane g w = w + (3, 0) ∧ w ∈ sideDomain g := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hG : radialPush g w = (w.1 + 3, w.2) :=
    radialPush_of_le (Real.sqrt_le_iff.2 ⟨by linarith, hr⟩)
  refine ⟨?_, by simp only [sideDomain, mem_ofPred_eq, hG]; linarith⟩
  simp [sidePlane, hG, squeezeLeft_eq_self (g := g) (x := w.1 + 3) (by linarith), squeezeScale,
    show (113 : ℝ) / 25 ≤ w.1 + 3 by linarith, Prod.ext_iff]

/-- The disc of the first holes is translated. -/
theorem le_of_sqDist_le (hj₀ : 0 < j) (hj : j ≤ g) {w : ℝ × ℝ}
    (hw : sqDist 0 j w ≤ holesOuter 0 j ^ 2) :
    (w.1 - 3) ^ 2 + w.2 ^ 2 ≤ (3 * (g : ℝ) - 3 / 2) ^ 2 ∧ 153 / 100 ≤ w.1 := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj₀
  have hg : (j : ℝ) ≤ g := by exact_mod_cast hj
  simp only [sqDist, holesOuter, centreBetween, Nat.cast_zero] at hw
  obtain ⟨hl, hr⟩ := abs_le.1 (abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg w.2] :
      (w.1 - 3 * ((j : ℝ) + 1) / 2) ^ 2 ≤ (3 * ((j : ℝ) + 1) / 2 - 8 / 5) ^ 2) (by linarith))
  refine ⟨?_, by linarith⟩
  nlinarith

/-- The embedding carries the turn of the first holes to that of the holes after the first. -/
theorem sideEmbedding_holesTurn (hj₀ : 0 < j) (hj : j ≤ g) (n : ℤ)
    {p q : puncturedOpens ({base g} : Finset (Surface g))}
    (hq : q.1 = holesTurnDiffeo g hj₀ hj n p.1) :
    sideEmbedding g q = holesTurnDiffeo (g + 1) (Nat.succ_lt_succ hj₀) (Nat.succ_le_succ hj) n
      (sideEmbedding g p) := by
  have hg : 0 < g := hj₀.trans_le hj
  refine isEmbedding_incl.injective ?_
  rcases le_or_gt (sqDist 0 j (plane p.1)) (holesOuter 0 j ^ 2) with hd | hd
  · obtain ⟨hr, hx⟩ := le_of_sqDist_le hj₀ hj hd
    have he : incl q.1 = _ := congrArg incl hq
    rw [incl_holesTurnDiffeo] at he
    obtain ⟨hr', hx'⟩ := le_of_sqDist_le hj₀ hj (w := holesTurn 0 j n (plane p.1))
      (by rwa [sqDist_holesTurn])
    have hp := incl_sideEmbedding_of_le hg p hr hx
    rw [incl_sideEmbedding_of_le hg q (by simpa [he] using hr') (by simpa [he] using hx'),
      incl_holesTurnDiffeo, he]
    have hpl : plane (sideEmbedding g p) = plane p.1 + (3, 0) := by simp [plane, hp]
    rw [hpl, holesTurn_succ, hp]
    ext i
    fin_cases i <;> simp
  · rw [holesTurnDiffeo_eq_self _ _ _ hd.le] at hq
    rw [Subtype.ext hq, holesTurnDiffeo_eq_self]
    by_contra hlt
    set v : ℝ × ℝ := plane (sideEmbedding g p) - (3, 0)
    have hc : centreBetween (0 + 1) (j + 1) = centreBetween 0 j + 3 := by
      simp only [centreBetween]; push_cast; ring
    have hv : sqDist 0 j v < holesOuter 0 j ^ 2 := by
      simp only [holesOuter, sqDist, hc] at hlt ⊢
      simp only [v, Prod.fst_sub, Prod.snd_sub]
      push_cast at hlt ⊢
      ring_nf at hlt ⊢
      linarith
    obtain ⟨hvr, hvx⟩ := le_of_sqDist_le hj₀ hj hv.le
    obtain ⟨hev, hmv⟩ := sidePlane_of_le hg hvr hvx
    have : plane p.1 = v := injOn_sidePlane hg (plane_mem_sideDomain hg (ne_base p)) hmv
      (by rw [hev, ← plane_sideEmbedding hg]; simp [v])
    rw [this] at hd
    exact absurd hd hv.not_gt

variable (g) in
/-- The turn of the first holes on the surface marked at the point furthest to the left. -/
def holesTurnMarked (hj₀ : 0 < j) (hj : j ≤ g) (n : ℤ) :
    markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)) :=
  ⟨(holesTurnDiffeo g hj₀ hj n).toHomeomorph,
    ⟨(holesTurnDiffeo g hj₀ hj n).contMDiff, (holesTurnDiffeo g hj₀ hj n).symm.contMDiff⟩,
    isOrientationPreserving_holesTurnDiffeo _ hj₀ hj n,
    by simp [holesTurnDiffeo_base]⟩

/-- The embedding intertwines the turn of the marked surface with that of the next surface. -/
theorem sideEmbedding_comp_puncturedMap (hj₀ : 0 < j) (hj : j ≤ g) (n : ℤ) :
    sideEmbedding g ∘ puncturedMap (holesTurnMarked g hj₀ hj n) =
      (holesTurnSymmetry (g + 1) (Nat.succ_lt_succ hj₀) (Nat.succ_le_succ hj) n).surfaceDiffeo ∘
        sideEmbedding g :=
  funext fun _ => sideEmbedding_holesTurn hj₀ hj n rfl

end Canon.StandardSurface

end
