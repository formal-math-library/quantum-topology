import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.LetterWord
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CombPath
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PathVectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceModel
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceMonodromy

/-!
# The vectors of combs in the slice

In a petal model of the slice the vector of a comb well inside is the vector of its coloured path.
So these vectors are independent, and they lie in the slice as soon as the two curves of the handle
act on vectors of paths by the values of the colours.

## Main results

* `Canon.BHMVPlanar.sliceVector_comb_eq_petalPathVector`
* `Canon.BHMVPlanar.combVector_mem_petalSlice`, `Canon.BHMVPlanar.linearIndependent_combVector`
-/

noncomputable section

open Finset
open Canon.StrandShift
open Canon.Skein.Encircling (loopEigen)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g j r : ℕ} {A : ℂˣ} {δ : ℂ}

/-- Forks along a path see only the bundles and colours they pass. -/
lemma forkPath_congr {R : Type*} [Ring R] [Algebra ℂ R] (S : StrandShift δ R) (q : ℂˣ)
    {b b' p p' : ℕ → ℕ} : ∀ n, (∀ t < n, b t = b' t) → (∀ t ≤ n, p t = p' t) →
    S.forkPath q b p n = S.forkPath q b' p' n
  | 0, _, _ => rfl
  | n + 1, hb, hp => by
    rw [StrandShift.forkPath, StrandShift.forkPath,
      forkPath_congr S q n (fun t ht => hb t (by omega)) (fun t ht => hp t (by omega)),
      hb n (by omega), hp n (by omega), hp (n + 1) le_rfl]

/-- The vector of a comb is the vector of its path. -/
theorem sliceVector_comb_eq_petalPathVector (hδ : δ = -qInt (A ^ 2) 2) (hδ0 : δ ≠ 0)
    (hA : IsPrimitiveRoot A (4 * r)) (hg : 2 ≤ g) (hj : Even j) {w : ℕ} {σ : CombIndex g → ℤ}
    (hσ : IsInterior j r w σ) (l : Fin (j + 1)) :
    sliceVector A hδ0 j (petalColours σ)
        ((TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g)) =
      petalPathVector A hδ0 (combPath hg hj hσ l) := by
  have hjr : j < r := by
    have := hσ.1 ⟨0, by omega⟩
    omega
  have hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0 := fun d h0 hd =>
    qInt_sq_ne_zero hA (by omega) h0 hd
  have habs : (TL.stableStrands δ).projection (A ^ 2) j *
      (TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g) =
        (TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g) := by
    suffices H : ∀ t, (TL.stableStrands δ).projection (A ^ 2) j *
        (TL.stableStrands δ).comb (A ^ 2) j σ l t = (TL.stableStrands δ).comb (A ^ 2) j σ l t from
      H _
    intro t
    induction t with
    | zero => exact StrandShift.projection_mul_self _ hδ hq hjr
    | succ t ih => rw [StrandShift.comb, ← mul_assoc, ih]
  rw [sliceVector_apply, habs, comb_eq_forkPath _ hδ hq hj hjr l _ le_rfl]
  set x := combPath hg hj hσ l with hx
  have e : (TL.stableStrands δ).forkPath (A ^ 2) x.bundles x.colours (2 * (g + 1)) =
      (TL.stableStrands δ).forkPath (A ^ 2)
        (fun s => if h : s / 2 < g + 1 then combPetals j σ ⟨s / 2, h⟩ else 0)
        (combPathColour j σ l) (2 * g + 2) := by
    rw [show 2 * (g + 1) = 2 * g + 2 from rfl]
    refine forkPath_congr _ _ _ (fun t _ => ?_) fun t ht => ?_
    · simp only [ColouredPath.bundles, hx, combPath]
    · rw [ColouredPath.colours, dif_pos (by omega)]
      rfl
  have ea : (fun i => (x.1.1 i : ℕ)) = Fin.cons (j / 2) (petalColours σ) := rfl
  rw [petalPathVector, e, ea]

variable {M : (TL.stableStrands δ).PetalModel j g (bhmvStateSpace ℂ A [g + 1])}

/-- The vector of a comb lies in the slice. -/
theorem combVector_mem_petalSlice (hδ : δ = -qInt (A ^ 2) 2) (hδ0 : δ ≠ 0)
    (hM : M.v = sliceVector A hδ0 j) (hA : IsPrimitiveRoot A (4 * r)) (hg : 2 ≤ g) (hj : Even j)
    (hchord : ∀ x : ColouredPath (r - 2) (r - 1) (g + 1),
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ ℂ A (StandardSurface.chordCurve (g + 1) g.succ_pos).flatLift)
          (petalPathVector A hδ0 x) =
        loopEigen A (x.1.2 ⟨2, by omega⟩ : ℕ) • petalPathVector A hδ0 x)
    (harc : ∀ x : ColouredPath (r - 2) (r - 1) (g + 1),
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ ℂ A (StandardSurface.arcCurve (g + 1) true g.succ_pos).flatLift)
          (petalPathVector A hδ0 x) = loopEigen A (x.1.1 0 : ℕ) • petalPathVector A hδ0 x)
    {w : ℕ} {σ : CombIndex g → ℤ} (hσ : IsInterior j r w σ) (l : Fin (j + 1)) :
    combVector M A σ l ∈ petalSlice A g j := by
  rw [combVector, hM, sliceVector_comb_eq_petalPathVector hδ hδ0 hA hg hj hσ, mem_petalSlice,
    hchord, harc, combPath_zero hg hj hσ l, combPath_two hg hj hσ l]
  exact ⟨rfl, rfl⟩

/-- The vectors of combs well inside are independent. -/
theorem linearIndependent_combVector (hδ : δ = -qInt (A ^ 2) 2) (hδ0 : δ ≠ 0)
    (hM : M.v = sliceVector A hδ0 j) (hr : 3 ≤ r) (hA : IsPrimitiveRoot A (4 * r)) (hg : 2 ≤ g)
    (hj : Even j) (w : ℕ) :
    LinearIndependent ℂ
      (fun x : combPoints g j r w × Fin (j + 1) => combVector M A x.1 x.2) := by
  classical
  have hint : ∀ σ : combPoints g j r w, IsInterior j r w (σ : CombIndex g → ℤ) := fun σ =>
    (mem_filter.1 σ.2).2
  have hli := linearIndependent_petalPathVector (g := g + 1) hr hA
    (hδ.trans (by simp [qInt, qNat, Finset.sum_range_succ, inv_pow])) hδ0
  have hinj : Function.Injective fun x : combPoints g j r w × Fin (j + 1) =>
      combPath hg hj (hint x.1) x.2 := fun x y h => by
    obtain ⟨h1, h2⟩ := combPath_injective hg hj (hint x.1) (hint y.1) h
    exact Prod.ext (Subtype.ext h1) h2
  refine cast ?_ (hli.comp _ hinj)
  congr 1
  funext x
  rw [combVector, hM, sliceVector_comb_eq_petalPathVector hδ hδ0 hA hg hj (hint x.1)]
  rfl

end Canon.BHMVPlanar

end
