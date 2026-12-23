/-
Tests for framed links on a surface.
-/
import Canon.Published2.SurfaceLink
import Canon.Lemmas.Links2.Surface.PlaneCollar

/-!
# Tests for framed links on a surface

The framing of a curve is tangent to its level of the thickened surface. In the plane, the unit
circle at any level has the framing number zero.
-/

namespace Published2.SurfaceLinkSanity

open scoped Manifold ContDiff
open PlaneCollar Knot Set Function

/-- Example. The unit circle of the plane, at the level `s`. -/
theorem surfaceLink_plane_apply : ∀ (hb) (s t : ℝ),
    (surfaceLink collar isSmoothEmbedding_collar (fun _ : Fin 1 => band) hb s).toFun 0 t =
      !₂[Real.cos t, Real.sin t, s] :=
  fun _ s t => collar_core t s

/-- Value. A curve in the plane has the framing number zero. -/
theorem isSelfLinkingNumber_surfaceLink_plane : ∀ hb,
    (surfaceLink collar isSmoothEmbedding_collar (fun _ : Fin 1 => band) hb 0).IsSelfLinkingNumber
      0 := fun hb =>
  isSelfLinkingNumber_of_framing 0 (surfaceLink_plane_apply hb 0) fun t => by
    change LayeredLink.framing collar band 0 0 t = _
    rw [LayeredLink.framing, deriv_across, deriv_up]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {n : ℕ} {c : S × ℝ → EuclideanSpace ℝ (Fin 3)}
  (hc : Manifold.IsSmoothEmbedding (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)

/-- Property. The framing is tangent to the surface at the level of the curves. -/
theorem exists_framing_eq_mfderiv (b : Fin n → DehnTwist.AnnularBand I S)
    (hb : Pairwise (Disjoint on fun i => range (b i).core)) (s : ℝ) (i : Fin n) (t : ℝ) :
    ∃ v, (surfaceLink c hc b hb s).framing i t =
      mfderiv I (𝓡 3) (fun p => c (p, s)) ((b i).core (Circle.exp t)) v := by
  let β : ℝ → S := fun x => b i (Circle.exp t, projIcc 0 1 zero_le_one (1 / 2 + x))
  have h0 : β 0 = (b i).core (Circle.exp t) :=
    congrArg Prod.fst (BandCoordinates.coords_core (b i) t s)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I β 0 := by
    have h2 := (BandCoordinates.isLocalDiffeomorphAt_coords (b i) (p := (t, 0, s))
      ⟨by norm_num, by norm_num⟩).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : ℝ => (t, x, s)) 0 :=
      DifferentiableAt.mdifferentiableAt (by fun_prop)
    exact mdifferentiableAt_fst.comp (0 : ℝ) (h2.comp (0 : ℝ) h3)
  have h4 : MDifferentiableAt I (𝓡 3) (fun p => c (p, s)) (β 0) :=
    (hc.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
  have h5 : (surfaceLink c hc b hb s).framing i t = deriv ((fun p => c (p, s)) ∘ β) 0 := by
    change LayeredLink.framing c (b i) s 0 t = _
    simp only [LayeredLink.framing, Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, add_zero]
    rfl
  rw [h5, ← h0, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp 0 h4 h1]
  exact ⟨_, rfl⟩

end Published2.SurfaceLinkSanity
