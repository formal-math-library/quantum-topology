import Canon.Other.Proofs.Lemmas.Knot.MarkedMobius
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopicLinks
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourTwist
import Canon.Other.Proofs.Skein.GraphKnot

/-!
# Coloured banded knots of homotopic loops

A homotopy of based loops carries the knot of one loop in the product with the circle to that of
the other through embedded knots, as each member follows the circle once round. So in any oriented
three-manifold in which the product sits, the two knots with any bandings differ, coloured, by a
power of the twist of the colour.

## Main results

* `Canon.IsGraphKnot.loopRepresents`
* `Canon.GraphKnot.exists_threadEach_colour_eq`
-/

noncomputable section

open Module Set Function
open scoped Manifold ContDiff Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] {x₀ : F} {γ : FundamentalGroup F x₀}

/-- A curve that runs along a based loop for one period represents its class. -/
theorem loopRepresents_fromPath {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x)
    {g : ℝ → X} (hp : ∀ t : unitInterval, p t = g t) :
    LoopRepresents g (FundamentalGroup.fromPath (.mk p)) := by
  obtain rfl : g 0 = x := (hp 0).symm.trans p.source
  exact ⟨p, Path.refl _, hp, by simp [Path.refl_symm]⟩

/-- The loop that a banded knot of a class follows represents the class. -/
theorem IsGraphKnot.loopRepresents {L : FramedLink (I.prod (𝓡 1)) (F × Circle)}
    (h : IsGraphKnot x₀ γ L) (i : Fin L.numComponents) :
    LoopRepresents (fun t => (L.curve i t).1) γ := by
  obtain ⟨-, g, p, hL, hp, rfl⟩ := h
  rw [show (fun t => (L.curve i t).1) = g from funext fun t => congrArg Prod.fst (hL i t)]
  exact loopRepresents_fromPath p hp

namespace GraphKnot

variable [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] (o : ManifoldOrientation J N)

/-- **Coloured knots of homotopic loops**: two knots following loops of one class in a copy of the
product with the circle differ by a power of the twist of the colour. -/
theorem exists_threadEach_colour_eq (hE : finrank ℝ E' = 3) {f : F × Circle → N}
    (hf : IsLocalDiffeomorph (I.prod (𝓡 1)) J ∞ f) (hfi : Injective f) {g g' : ℝ → F}
    (hg : LoopRepresents g γ) (hg' : LoopRepresents g' γ) (hgp : Periodic g 1)
    (hgp' : Periodic g' 1) (hgs : ContMDiff 𝓘(ℝ) I ∞ g) (hgs' : ContMDiff 𝓘(ℝ) I ∞ g')
    {L L' : FramedLink J N} (hn : L.numComponents = 1) (hn' : L'.numComponents = 1)
    (hL : ∀ i t, L.curve i t = f (g t, Circle.exp (2 * π * t)))
    (hL' : ∀ i t, L'.curve i t = f (g' t, Circle.exp (2 * π * t))) :
    ∃ k : ℤ, ∀ (R : Type) [CommRing R] (A : Rˣ) (m : ℤ),
      SkeinModule.threadEach o A L (fun _ => Polynomial.Chebyshev.S R m) =
        ((SkeinModule.colourTwist A m ^ k : Rˣ) : R) •
          SkeinModule.threadEach o A L' fun _ => Polynomial.Chebyshev.S R m := by
  obtain ⟨G, hG, hGp, hG₀, hG₁⟩ := Skein.exists_smooth_homotopy (I := I) hg hg' hgp hgp' hgs hgs'
  let c : ℝ × ℝ → F × Circle := fun q => ((G q).proj, Circle.exp (2 * π * q.2))
  have hexp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * π * t) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡 1)) ∞ c :=
    ((Bundle.contMDiff_proj (TangentSpace I : F → Type _)).comp hG).prodMk
      (hexp.comp contDiff_snd.contMDiff)
  let Φ : Fin 1 → ℝ × ℝ → TangentBundle J N := fun _ q => Bundle.zeroSection E' _ (f (c q))
  refine SkeinModule.exists_threadEach_colour_eq_of_forall_isEmbeddedAt o hE (Φ := Φ)
    (fun _ => (Bundle.contMDiff_zeroSection ℝ _).comp (hf.contMDiff.comp hc))
    (fun _ s t => congrArg (Bundle.zeroSection E' _) (congrArg f ?_)) (a := 0) (b := 1)
    (fun s _ i t => ⟨fun h0 => ?_, fun j u e => ?_⟩)
    ⟨finCongr hn, fun i t => (hL i t).trans ?_⟩ ⟨finCongr hn', fun i t => (hL' i t).trans ?_⟩
  · exact Prod.ext (congrArg Bundle.TotalSpace.proj (hGp s t))
      (show Circle.exp (2 * π * (t + 1)) = _ by rw [mul_add, mul_one, Circle.exp_add,
        Circle.exp_two_pi, mul_one])
  · have h1 : MDifferentiableAt 𝓘(ℝ) I (fun u => (G (s, u)).proj) t :=
      (((Bundle.contMDiff_proj (TangentSpace I : F → Type _)).comp hG).comp
        (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ) (I.prod (𝓡 1)) (fun u => c (s, u)) t :=
      (hc.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
    have h3 : mfderiv (I.prod (𝓡 1)) J f (c (s, t))
        (mfderiv 𝓘(ℝ) (I.prod (𝓡 1)) (fun u => c (s, u)) t (1 : ℝ)) = 0 := by
      have := mfderiv_comp t (hf.contMDiff.mdifferentiableAt (by simp)) h2
      exact (DFunLike.congr_fun this (1 : ℝ)).symm.trans h0
    have h4 := ((hf (c (s, t))).mfderivToContinuousLinearEquiv (by simp)).injective
      (h3.trans (map_zero _).symm)
    rw [show (fun u => c (s, u)) = fun u => ((G (s, u)).proj, Circle.exp (2 * π * u)) from rfl,
      mfderiv_prodMk h1 (hexp.mdifferentiableAt (by simp))] at h4
    exact MobiusBand.mfderiv_circleExp_ne_zero t (congrArg Prod.snd h4)
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd (hfi e))
    refine ⟨Subsingleton.elim _ _, -k, ?_⟩
    push_cast
    nlinarith [Real.two_pi_pos]
  · exact congrArg f (Prod.ext (hG₀ 0 (by norm_num) t).symm rfl)
  · exact congrArg f (Prod.ext (hG₁ 1 (by norm_num) t).symm rfl)

end GraphKnot

end Canon

end
