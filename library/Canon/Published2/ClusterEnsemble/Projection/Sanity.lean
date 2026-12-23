import Canon.Cluster.EnsembleMap.Sanity
import Canon.FockGoncharov.Atlas
import Canon.FockGoncharov.Flip.Sanity
import Canon.Published2.ClusterEnsemble.Projection
import Canon.Published2.TrivalentRibbonGraph.ExchangeMatrix
import Mathlib.Data.Matrix.Mul

/-!
# Tests for the projection of a cluster ensemble

On points the projection is the map of tori `Cluster.CoordinateSeed.ensembleMap`, and on tropical
points it is the linear map of the exchange matrix. For the moduli spaces of a surface the
`X`-coordinate of an edge is the cross-ratio of the four `A`-coordinates around it, and the
projection commutes with the changes of coordinates under a flip.
-/

namespace Published2.ProjectionSanity

open FockGoncharov Published2.ClusterEnsemble Published2.TrivalentRibbonGraph

/-- On points with values in a commutative ring the projection is the cluster ensemble map of the
seed tori. -/
theorem torusPoint_comp_ensembleMap {I : Type} [Fintype I] (s : Cluster.CoordinateSeed I)
    (ε : Matrix I I ℤ) (hε : ∀ i j, s.ε i j = ε i j) {R : Type} [CommRing R] (A : I → Rˣ) :
    CategoryTheory.CategoryStruct.comp (Cluster.EnsembleMapSanity.torusPoint A) s.ensembleMap =
      Cluster.EnsembleMapSanity.torusPoint (projection ε A) :=
  Cluster.EnsembleMapSanity.torusPoint_comp_ensembleMap s ε hε A

/-- On tropical points the projection is the linear map of the exchange matrix. -/
theorem toAdd_projection {I J : Type*} [Fintype J] (ε : Matrix I J ℤ) (a : J → ℤ) (i : I) :
    (projection ε (fun j => Multiplicative.ofAdd (a j)) i).toAdd = ε.mulVec a i := by
  simp [projection, Matrix.mulVec, dotProduct]

section Surface

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : FockGoncharov.TrivalentRibbonGraph E)
  {K : Type*} [Field K]

/-- The `X`-coordinate of an edge as a product over its two ends. -/
theorem projection_exchangeMatrix_eq_prod {a : E → K} (ha : ∀ e, a e ≠ 0) (e : E) :
    projection (exchangeMatrix Γ) a e =
      ∏ b, a (Γ.rot (e, b)).1 / a (Γ.rot (Γ.rot (e, b))).1 := by
  have h (n : E) : ∏ f, a f ^ (if n = f then 1 else 0 : ℤ) = a n := by
    rw [Finset.prod_eq_single n (by simp +contextual [eq_comm]) (by simp)]
    simp
  have hs (d : E × Bool) : Γ.rot.symm d = Γ.rot (Γ.rot d) := by
    rw [Equiv.symm_apply_eq, Γ.rot_rot_rot]
  simp only [projection, exchangeMatrix, Matrix.of_apply, Fintype.sum_bool, Fintype.prod_bool,
    zpow_add₀ (ha _), zpow_sub₀ (ha _), Finset.prod_mul_distrib, Finset.prod_div_distrib, h, hs,
    div_mul_div_comm]

/-- The `X`-coordinate of an edge is the cross-ratio of the `A`-coordinates of the four edges around
it: the product for the edges that follow its two ends, divided by the product for those that
precede them. -/
theorem projection_exchangeMatrix {a : E → K} (ha : ∀ e, a e ≠ 0) (e : E) :
    projection (exchangeMatrix Γ) a e =
      a (Γ.rot (e, false)).1 * a (Γ.rot (e, true)).1 /
        (a (Γ.rot (Γ.rot (e, false))).1 * a (Γ.rot (Γ.rot (e, true))).1) := by
  rw [projection_exchangeMatrix_eq_prod Γ ha, Fintype.prod_bool]
  ring

/-- The projection commutes with the changes of the coordinates under a flip. -/
theorem xFlip_projection {a : E → K} (ha : ∀ e, a e ≠ 0) (k : E) (hk : aFlip Γ k a k ≠ 0) :
    xFlip Γ k (projection (exchangeMatrix Γ) a) =
      projection (exchangeMatrix (Γ.flip k)) (aFlip Γ k a) := by
  by_cases hl : Γ.IsLoop k
  · rw [xFlip, if_pos hl, aFlip, if_pos hl, FlipSanity.flip_of_isLoop Γ k hl]
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ :=
    FlipSanity.ends_ne Γ k hl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := FlipSanity.flip_rot Γ k hl
  have hne {d : E × Bool} (h1 : (k, false) ≠ d) (h2 : (k, true) ≠ d) : d.1 ≠ k := by
    rintro rfl
    obtain ⟨e, _ | _⟩ := d
    · exact h1 rfl
    · exact h2 rfl
  have hx := projection_exchangeMatrix Γ ha k
  have hk' : aFlip Γ k a k = (a (Γ.rot (k, false)).1 * a (Γ.rot (k, true)).1 +
      a (Γ.rot (Γ.rot (k, false))).1 * a (Γ.rot (Γ.rot (k, true))).1) / a k := by
    rw [aFlip, if_neg hl, Function.update_self]
  have hother {e : E} (he : e ≠ k) : aFlip Γ k a e = a e := by
    rw [aFlip, if_neg hl, Function.update_of_ne he]
  have ha' (e : E) : aFlip Γ k a e ≠ 0 := by
    by_cases he : e = k
    · rwa [he]
    · rw [hother he]
      exact ha e
  set x := projection (exchangeMatrix Γ) a k with hxk
  have hp := ha (Γ.rot (k, false)).1
  have hq := ha (Γ.rot (Γ.rot (k, false))).1
  have hr := ha (Γ.rot (k, true)).1
  have hs := ha (Γ.rot (Γ.rot (k, true))).1
  have hk0 := ha k
  have hsum : a (Γ.rot (k, false)).1 * a (Γ.rot (k, true)).1 +
      a (Γ.rot (Γ.rot (k, false))).1 * a (Γ.rot (Γ.rot (k, true))).1 ≠ 0 := by
    intro h0
    rw [hk', h0, zero_div] at hk
    exact hk rfl
  have hcorner (d : E × Bool) (hd : d.1 ≠ k) :
      aFlip Γ k a ((Γ.flip k).rot d).1 / aFlip Γ k a ((Γ.flip k).rot ((Γ.flip k).rot d)).1 =
      a (Γ.rot d).1 / a (Γ.rot (Γ.rot d)).1 *
        ((if Γ.rot (k, false) = d then 1 + x else 1) * (if Γ.rot (k, true) = d then 1 + x else 1)) *
        ((if Γ.rot (Γ.rot (k, false)) = d then (1 + x⁻¹)⁻¹ else 1) *
          (if Γ.rot (Γ.rot (k, true)) = d then (1 + x⁻¹)⁻¹ else 1)) := by
    by_cases dp : Γ.rot (k, false) = d
    · rw [← dp, if_pos rfl, if_neg hpr.symm, if_neg hpq.symm, if_neg hps.symm, h6, h4, Γ.rot_rot_rot,
        hk', hother (hne has hbs), hx]
      field_simp
      ring
    by_cases dr : Γ.rot (k, true) = d
    · rw [← dr, if_pos rfl, if_neg hpr, if_neg hqr, if_neg hrs.symm, h3, h1, Γ.rot_rot_rot,
        hk', hother (hne haq hbq), hx]
      field_simp
      ring
    by_cases dq : Γ.rot (Γ.rot (k, false)) = d
    · rw [← dq, if_pos rfl, if_neg hpq, if_neg hqr.symm, if_neg hqs.symm, h2, h3, Γ.rot_rot_rot,
        hk', hother (hne har hbr), hx]
      field_simp
    by_cases ds : Γ.rot (Γ.rot (k, true)) = d
    · rw [← ds, if_pos rfl, if_neg hps, if_neg hrs, if_neg hqs, h5, h6, Γ.rot_rot_rot,
        hk', hother (hne hap hbp), hx]
      field_simp
    have hd1 : (k, false) ≠ d := fun h => hd (congrArg Prod.fst h).symm
    have hd2 : (k, true) ≠ d := fun h => hd (congrArg Prod.fst h).symm
    have e1 : (k, false) ≠ Γ.rot d := fun h => dq (by rw [h, Γ.rot_rot_rot])
    have e2 : (k, true) ≠ Γ.rot d := fun h => ds (by rw [h, Γ.rot_rot_rot])
    have e3 : (k, false) ≠ Γ.rot (Γ.rot d) := fun h => dp (by rw [h, Γ.rot_rot_rot])
    have e4 : (k, true) ≠ Γ.rot (Γ.rot d) := fun h => dr (by rw [h, Γ.rot_rot_rot])
    have f1 := FlipSanity.flip_rot_of_ne Γ k d hd1.symm hd2.symm (Ne.symm dp) (Ne.symm dq) (Ne.symm dr)
      (Ne.symm ds)
    have f2 := FlipSanity.flip_rot_of_ne Γ k (Γ.rot d) e1.symm e2.symm
      (fun h => hd1 (Γ.rot.injective h).symm) (fun h => dp (Γ.rot.injective h).symm)
      (fun h => hd2 (Γ.rot.injective h).symm) (fun h => dr (Γ.rot.injective h).symm)
    rw [if_neg dp, if_neg dr, if_neg dq, if_neg ds, f1, f2, hother (hne e1 e2), hother (hne e3 e4)]
    ring
  funext e
  rw [projection_exchangeMatrix_eq_prod _ ha', xFlip, if_neg hl]
  by_cases he : e = k
  · rw [if_pos he, he, ← hxk, hx, Fintype.prod_bool, h1, h2, h4, h5, hother (hne haq hbq),
      hother (hne har hbr), hother (hne has hbs), hother (hne hap hbp)]
    field_simp
  · have hone (d : E × Bool) (t : K) : (if d.1 = e then t else 1) = ∏ b, if d = (e, b) then t else 1 := by
      obtain ⟨f, b⟩ := d
      by_cases hf : f = e <;> cases b <;> simp [hf]
    rw [if_neg he, ← hxk, projection_exchangeMatrix_eq_prod Γ ha, hone, hone, hone, hone]
    simp only [hcorner _ (show ((e, _) : E × Bool).1 ≠ k from he), Finset.prod_mul_distrib]

end Surface

end Published2.ProjectionSanity
