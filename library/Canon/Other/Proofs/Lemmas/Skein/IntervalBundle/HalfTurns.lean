import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Turn

/-!
# The half turns of a framed link over a surface

A framed link with immersed shadow has a number of half turns: the sum over the components of
the turning of the framing against the fibre. It depends only on the framed points and is kept by
isotopies through links with immersed shadows.
-/

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {w : TurnForms o} {L L' : FramedLink J M}

omit [FiniteDimensional ℝ E'] in
/-- The shadow velocity is the shadow of the velocity. -/
lemma shadowVelocity_eq_differential (hp : ContMDiff J I ∞ p) (i : Fin L.numComponents) (t : ℝ) :
    (L.shadowVelocity I p i t : E) =
      differential J I p (L.curve i t) (curveVelocity J (L.curve i) t) := by
  exact DFunLike.congr_fun (mfderiv_comp t (hp.mdifferentiableAt (by simp))
    ((L.contMDiff_curve i).mdifferentiableAt (by simp))) (1 : ℝ)

omit [FiniteDimensional ℝ E'] in
/-- A component is a shadow band where its shadow moves. -/
lemma isShadowBandAt_band (hp : ContMDiff J I ∞ p) {i : Fin L.numComponents} {t : ℝ}
    (h : L.shadowVelocity I p i t ≠ 0) : IsShadowBandAt I p (L.band i) t :=
  ⟨L.isFramedLinkBand.isBandAt i t, fun h0 => h ((shadowVelocity_eq_differential hp i t).trans h0)⟩

variable (I) in
/-- The half turns of a framed link: the sum of those of its components. -/
def halfTurns (w : TurnForms o) (p : M → F) (L : FramedLink J M) : ℤ :=
  ∑ i, round (framingTurn I w p (L.band i) 0 1)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (hp : IsLineFibred I J p)
include hp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] hp in
/-- The angle along a component has period one. -/
lemma periodic_bandTurn (i : Fin L.numComponents) : Periodic (bandTurn I w p (L.band i)) 1 :=
  fun t => by
    have h := bandTurn_comp (I := I) (w := w) (p := p) (P := L.band i) (h := fun τ => τ + 1)
      (t := t) (L.isFramedLinkBand.isBandAt i _) (by fun_prop) (by simp)
    rw [← h, show (L.band i ∘ fun τ : ℝ => τ + 1) = L.band i from
      funext (L.isFramedLinkBand.periodic i)]

/-- A component with immersed shadow makes a whole number of half turns. -/
lemma framingTurn_band_eq_round {i : Fin L.numComponents} (h : ∀ t, L.shadowVelocity I p i t ≠ 0) :
    (round (framingTurn I w p (L.band i) 0 1) : ℝ) = framingTurn I w p (L.band i) 0 1 := by
  obtain ⟨n, hn⟩ := exists_int_framingTurn_eq (w := w) hp
    (fun t _ => isShadowBandAt_band hp.contMDiff (h t))
    (by simpa using (periodic_bandTurn (w := w) i 0).symm : _ = bandTurn I w p (L.band i) 1)
  rw [hn, round_intCast]

/-- A component turns the same over every period. -/
lemma framingTurn_band_period {i : Fin L.numComponents} (h : ∀ t, L.shadowVelocity I p i t ≠ 0)
    (d : ℝ) :
    framingTurn I w p (L.band i) d (d + 1) = framingTurn I w p (L.band i) 0 1 := by
  refine angleChange_periodic (continuous_iff_continuousAt.2 fun t => ?_) (periodic_bandTurn i) d
  exact (continuousOn_bandTurn hp (a := t - 1) (b := t + 1)
    fun u _ => isShadowBandAt_band hp.contMDiff (h u)).continuousAt
    (by rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith))

/-- Families of links with immersed shadows, up to numbering and direction, keep the half
turns. -/
theorem halfTurns_eq_of_family (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (r : Fin L.numComponents → Bool) {Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (Φ i))
    (hb : ∀ s, IsFramedLinkBand fun i t => Φ i (s, t))
    (him : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t,
      (⟨_, _, hb s⟩ : FramedLink J M).shadowVelocity I p i t ≠ 0)
    (h0 : ∀ i t, Φ i (0, t) = L.band i t)
    (h1 : ∀ i t, Φ i (1, t) = L'.band (e i) (if r i then -t else t)) :
    halfTurns I w p L = halfTurns I w p L' := by
  refine Fintype.sum_equiv e _ _ fun i => congrArg _ ?_
  have hsb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, IsShadowBandAt I p (fun u => Φ i (s, u)) t := fun s hs t =>
    isShadowBandAt_band hp.contMDiff (L := ⟨_, _, hb s⟩) (him s hs i t)
  have key := framingTurn_eq_of_family (w := w) hp (a := 0) (b := 1) (fun q _ => hΦ i q)
    (fun s hs t _ => hsb s hs t) fun s _ => by
      have hs := periodic_bandTurn (I := I) (w := w) (p := p) (L := ⟨_, _, hb s⟩) i 0
      have hz := periodic_bandTurn (I := I) (w := w) (p := p) (L := ⟨_, _, hb 0⟩) i 0
      simp only [zero_add] at hs hz
      rw [show bandTurn I w p (fun u => Φ i (s, u)) 1 = _ from hs,
        show bandTurn I w p (fun u => Φ i (0, u)) 1 = _ from hz, div_self', div_self']
  rw [show (fun u => Φ i (0, u)) = L.band i from funext (h0 i)] at key
  rw [key]
  rcases hr : r i with _ | _
  · exact congrArg (fun P => framingTurn I w p P 0 1) (funext fun t => by simp [h1, hr])
  · have hP : ∀ t, IsShadowBandAt I p (L'.band (e i)) t := fun t => by
      have h := hsb 1 ⟨zero_le_one, le_rfl⟩ (-t)
      have hcomp : L'.band (e i) = (fun u => Φ i (1, u)) ∘ fun u => -u :=
        funext fun u => by simp [h1, hr]
      rw [hcomp]
      refine ⟨h.band.comp (u := fun u => -u) (by fun_prop) (by simp), fun h0 => h.shadow ?_⟩
      change differential J I p _
        (curveVelocity J ((fun u => (Φ i (1, u)).proj) ∘ fun u : ℝ => -u) t) = 0 at h0
      erw [curveVelocity_comp (h := fun u : ℝ => -u)
        (((Bundle.contMDiff_proj (IB := J) (TangentSpace J : M → Type _)) _).comp _
          h.band.smooth |>.mdifferentiableAt (by simp)) (by fun_prop)] at h0
      simp only [deriv_neg, neg_one_smul] at h0
      exact neg_eq_zero.1 ((map_neg _ _).symm.trans h0)
    rw [show (fun u => Φ i (1, u)) = L'.band (e i) ∘ fun u => -u from
      funext fun t => by simp [h1, hr],
      framingTurn_comp_of_neg hp (fun _ _ => by fun_prop) (fun _ _ => by simp)
        (fun t ht => by rw [mem_uIcc] at ht ⊢; grind) (fun t _ => hP t)]
    have hP' : ∀ t, L'.shadowVelocity I p (e i) t ≠ 0 := fun t h0 =>
      (hP t).shadow ((shadowVelocity_eq_differential hp.contMDiff _ t).symm.trans h0)
    simpa using framingTurn_band_period (w := w) hp hP' (-1)

/-- The half turns depend only on the framed points. -/
theorem halfTurns_eq_of_support_eq [T2Space M] (h : L.support = L'.support)
    (him : ∀ i t, L'.shadowVelocity I p i t ≠ 0) : halfTurns I w p L = halfTurns I w p L' := by
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1, hmem⟩ := FramedLink.exists_family_of_support_eq h
  refine halfTurns_eq_of_family hp e r hΦ hb (fun s _ i t => ?_) h0 h1
  obtain ⟨j, u, -, c, hc, he⟩ := FramedLink.exists_shadowVelocity_smul hp.contMDiff (L := L')
    (L' := ⟨_, _, hb s⟩) (i := i) (t := t)
    (.of_forall fun u => ⟨_, hmem i (s, u), rfl⟩)
  rw [he]
  exact smul_ne_zero hc (him j u)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] hp in
/-- The half turns of a disjoint union add. -/
theorem halfTurns_union (L₁ L₂ : FramedLink J M) (h : Disjoint L₁.image L₂.image) :
    halfTurns I w p (L₁.union L₂ h) = halfTurns I w p L₁ + halfTurns I w p L₂ := by
  show (∑ i : Fin (L₁.numComponents + L₂.numComponents),
    round (framingTurn I w p (Fin.append L₁.band L₂.band i) 0 1)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

end Canon.Skein
