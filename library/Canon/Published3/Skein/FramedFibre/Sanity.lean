/-
Tests for the framed fibres of the product of a surface with the circle.
-/
import Canon.Published3.Skein.FramedFibre
import Canon.Lemmas.Links3.Skein.ArcTimesCircle
import Mathlib.Tactic

/-!
# Tests for framed fibres

* The fibre lies in the framed link (`mk_mem`), and the framing is not zero (`snd_ne_zero`).
* Every smooth embedded arc in the interior of a surface gives a framed fibre
  (`exists_isFramedFibre`), so in the plane every tangent vector that is not zero has one
  (`exists_isFramedFibre_plane`).
* The product of a segment with the circle is framed by the direction of the segment
  (`isFramedFibre_segment`) and by no other (`eq_mul_of_segment`).
-/

namespace Published3.IsFramedFibre.Sanity

open Set Real
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {p : Bundle.TotalSpace E (TangentSpace I : F → Type _)}
  {L : Skein.FramedLink (I.prod (𝓡 1)) (F × Circle)}

/-- The fibre over the base point lies in the framed fibre. -/
theorem mk_mem (h : IsFramedFibre p L) (z : Circle) : (p.1, z) ∈ L := by
  obtain ⟨c, -, rfl, -, -, hL⟩ := h
  rw [← SetLike.mem_coe, hL]
  exact ⟨⟨0, by norm_num, rfl⟩, trivial⟩

/-- The framing vector is not zero. -/
theorem snd_ne_zero (h : IsFramedFibre p L) : p.2 ≠ 0 := by
  obtain ⟨c, -, rfl, -, hc, -⟩ := h
  exact fun h0 => hc 0 (by norm_num) (ContinuousLinearMap.ext_ring h0)

/-- A smooth embedded arc in the interior of a surface gives a framed fibre. -/
theorem exists_isFramedFibre [IsManifold I ∞ F] [T2Space F] {c : ℝ → F}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hinj : InjOn c (Icc (-1) 1))
    (hne : ∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I c t ≠ 0)
    (hint : ∀ t ∈ Icc (-1 : ℝ) 1, I.IsInteriorPoint (c t)) :
    ∃ L : Skein.FramedLink (I.prod (𝓡 1)) (F × Circle),
      IsFramedFibre ⟨c 0, mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)⟩ L := by
  obtain ⟨L, hL⟩ := ArcTimesCircle.exists_framedLink hc hinj hne hint
  exact ⟨L, c, hc, rfl, hinj, hne, hL⟩

/-! ### The plane -/

/-- In the plane a tangent vector that is not zero frames the fibre by a segment. -/
theorem isFramedFibre_segment (x : ℂ) {v : ℂ} (hv : v ≠ 0)
    {L : Skein.FramedLink (𝓘(ℝ, ℂ).prod (𝓡 1)) (ℂ × Circle)}
    (hL : (L : Set (ℂ × Circle)) = ((fun t : ℝ => x + t * v) '' Icc (-1) 1) ×ˢ univ) :
    IsFramedFibre ⟨x, v⟩ L := by
  refine ⟨fun t => x + t * v,
    (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff, ?_,
    fun t _ t' _ h => by simpa [hv] using h,
    fun t _ => ArcTimesCircle.mfderiv_segment_ne_zero x hv t, hL⟩
  have key : ∀ y w : ℂ, y = x → w = v →
      (⟨y, w⟩ : Bundle.TotalSpace ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _)) = ⟨x, v⟩ := by
    rintro _ _ rfl rfl
    rfl
  rw [(ArcTimesCircle.hasMFDerivAt_segment x v 0).mfderiv]
  exact key _ _ (by simp) (one_smul ℝ v)

/-- In the plane every tangent vector that is not zero has a framed fibre. -/
theorem exists_isFramedFibre_plane (x : ℂ) {v : ℂ} (hv : v ≠ 0) :
    ∃ L : Skein.FramedLink (𝓘(ℝ, ℂ).prod (𝓡 1)) (ℂ × Circle), IsFramedFibre ⟨x, v⟩ L :=
  (ArcTimesCircle.exists_framedLink_segment x hv).imp fun _ => isFramedFibre_segment x hv

/-- The product of a segment with the circle is framed only by multiples of the direction of the
segment. -/
theorem eq_mul_of_segment {x v w : ℂ} (hv : v ≠ 0)
    {L : Skein.FramedLink (𝓘(ℝ, ℂ).prod (𝓡 1)) (ℂ × Circle)}
    (hL : (L : Set (ℂ × Circle)) = ((fun t : ℝ => x + t * v) '' Icc (-1) 1) ×ˢ univ)
    (h : IsFramedFibre ⟨x, w⟩ L) : ∃ r : ℝ, w = r * v := by
  obtain ⟨c, hc, hp, -, -, hcL⟩ := h
  have hw : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c 0 (1 : ℝ) = w :=
    congrArg (fun q : Bundle.TotalSpace ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _) => (q.2 : ℂ)) hp
  have hd : HasDerivAt c w 0 := by
    rw [← hw, mfderiv_eq_fderiv]
    exact ((hc.contDiff.differentiable (by simp)) 0).hasFDerivAt.hasDerivAt
  have him : ∀ t ∈ Icc (-1 : ℝ) 1, ((c t - x) / v).im = 0 := fun t ht => by
    have h1 : (c t, (1 : Circle)) ∈ (L : Set (ℂ × Circle)) := hcL ▸ ⟨⟨t, ht, rfl⟩, trivial⟩
    rw [hL] at h1
    obtain ⟨⟨s, -, hs⟩, -⟩ := h1
    rw [← show x + s * v = c t from hs, add_sub_cancel_left, mul_div_cancel_right₀ _ hv,
      Complex.ofReal_im]
  have h0 : HasDerivAt (fun t => ((c t - x) / v).im) (w / v).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ((hd.sub_const x).div_const v)
  have h1 : (w / v).im = 0 := by
    refine h0.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
    exact him t ht
  refine ⟨(w / v).re, ?_⟩
  rw [← div_eq_iff hv]
  exact Complex.ext rfl (by simpa using h1)

end Published3.IsFramedFibre.Sanity
