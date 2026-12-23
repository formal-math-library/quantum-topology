import Canon.Other.Proofs.Lemmas.Skein.Height.Change
import Canon.Other.Proofs.Lemmas.Skein.Layers.DropHeight
import Canon.Other.Proofs.Lemmas.Skein.Layers.RadialPush

/-!
# Knots with one drop

A loop in the surface that runs along a short segment `ψ (t • e)`, `|t| ≤ s`, and stays away from
the disc of radius `s` around it otherwise is the projection of a knot that drops along the
segment and rises along the rest. Up to framing this knot only depends on the homotopy class of
the rest in the surface without the middle point, and every knot with this projection that rises
at each double point off the segment is such a knot.
-/

noncomputable section

open Set Function Bundle Module Metric Topology
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (I) in
/-- A loop that runs along the segment of half length `s` of an embedded vector space and avoids
the ball of radius `s` otherwise. -/
structure IsDropPath (ψ : V → F) (e : V) (s : ℝ) (P : ℝ → F) : Prop where
  smooth : ContMDiff 𝓘(ℝ) I ∞ P
  periodic : Periodic P 1
  pos : 0 < s
  lt_half : s < 1 / 2
  norm_eq : ‖e‖ = 1
  drop : ∀ t, |t| ≤ s → P t = ψ (t • e)
  bulk : ∀ t ∈ Icc s (1 - s), P t ∉ ψ '' ball 0 s
  regular : ∀ t, |t| < s → curveVelocity I P t ≠ 0

variable {ψ : V → F} {e : V} {s : ℝ} {P P' : ℝ → F}

/-- The knot over a drop path. -/
def IsDropKnot (s : ℝ) (P : ℝ → F) (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : Prop :=
  L.numComponents = 1 ∧ ∀ i t, L.curve i t = (P t, oneDropHeight s t)

namespace IsDropPath

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A drop path is one for every shorter segment. -/
lemma mono (h : IsDropPath I ψ e s P) (hψ : Injective ψ) {s' : ℝ} (h₀ : 0 < s') (hle : s' ≤ s) :
    IsDropPath I ψ e s' P where
  smooth := h.smooth
  periodic := h.periodic
  pos := h₀
  lt_half := hle.trans_lt h.lt_half
  norm_eq := h.norm_eq
  drop := fun t ht => h.drop t (ht.trans hle)
  regular := fun t ht => h.regular t (ht.trans_le hle)
  bulk := fun t ht => by
    rcases lt_or_ge t s with ht' | ht'
    · rw [h.drop t (abs_le.2 ⟨by linarith [ht.1, h.pos], ht'.le⟩)]
      rintro ⟨v, hv, he⟩
      rw [hψ he, mem_ball, dist_zero_right, norm_smul, h.norm_eq, mul_one, Real.norm_eq_abs] at hv
      linarith [le_abs_self t, ht.1]
    rcases le_or_gt t (1 - s) with ht'' | ht''
    · exact fun h' => h.bulk t ⟨ht', ht''⟩ (image_mono (ball_subset_ball hle) h')
    · rw [← h.periodic.sub_eq t, h.drop (t - 1) (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩)]
      rintro ⟨v, hv, he⟩
      rw [hψ he, mem_ball, dist_zero_right, norm_smul, h.norm_eq, mul_one, Real.norm_eq_abs] at hv
      linarith [neg_le_abs (t - 1), ht.2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- Every parameter is, up to a period, on the segment or on the rest. -/
lemma exists_sub_int (h : IsDropPath I ψ e s P) (t : ℝ) :
    ∃ k : ℤ, |t - k| < s ∨ t - k ∈ Icc s (1 - s) := by
  have h₁ := Int.floor_le (t + s)
  have h₂ := Int.lt_floor_add_one (t + s)
  rcases lt_or_ge (t - ⌊t + s⌋) s with hs | hs
  · rcases eq_or_lt_of_le h₁ with he | hl
    · exact ⟨⌊t + s⌋ - 1, .inr ⟨by push_cast; linarith [h.lt_half], by push_cast; linarith⟩⟩
    · exact ⟨⌊t + s⌋, .inl (abs_lt.2 ⟨by linarith, hs⟩)⟩
  · exact ⟨⌊t + s⌋, .inr ⟨hs, by linarith⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A point of the segment is met only there. -/
lemma eq_of_eq (h : IsDropPath I ψ e s P) (hψ : Injective ψ) {t u : ℝ} (ht : |t| < s)
    (hu : |u| < s ∨ u ∈ Icc s (1 - s)) (he : P t = P u) : t = u := by
  rw [h.drop t ht.le] at he
  rcases hu with hu | hu
  · rw [h.drop u hu.le] at he
    refine smul_left_injective ℝ (norm_ne_zero_iff.1 ?_) (hψ he)
    rw [h.norm_eq]; exact one_ne_zero
  · refine absurd ⟨t • e, ?_, he⟩ (h.bulk u hu)
    simpa [norm_smul, h.norm_eq] using ht

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- The curve over a drop path with the height of the drop is injective. -/
lemma injective_knot (h : IsDropPath I ψ e s P) (hψ : Injective ψ) {t u : ℝ}
    (heq : (P t, oneDropHeight s t) = (P u, oneDropHeight s u)) : ∃ k : ℤ, u = t + k := by
  have hs := h.pos; have hs' := h.lt_half
  obtain ⟨k, hk⟩ := h.exists_sub_int t
  obtain ⟨l, hl⟩ := h.exists_sub_int u
  obtain ⟨heP, heh⟩ := Prod.mk.inj heq
  rw [← h.periodic.sub_int_mul_eq (x := t) k, ← h.periodic.sub_int_mul_eq (x := u) l] at heP
  rw [← (periodic_oneDropHeight s).sub_int_mul_eq (x := t) k,
    ← (periodic_oneDropHeight s).sub_int_mul_eq (x := u) l] at heh
  simp only [mul_one] at heP heh
  suffices t - k = u - l from ⟨l - k, by push_cast; linarith⟩
  rcases hk with hk | hk
  · exact h.eq_of_eq hψ hk hl heP
  rcases hl with hl | hl
  · exact (h.eq_of_eq hψ hl (.inr hk) heP.symm).symm
  exact (strictMonoOn_oneDropHeight hs (by linarith)).injOn ⟨by linarith [hk.1], by linarith [hk.2]⟩
    ⟨by linarith [hl.1], by linarith [hl.2]⟩ heh

/-- A drop path carries a knot. -/
lemma exists_isDropKnot (hE : finrank ℝ E = 2) (h : IsDropPath I ψ e s P) (hψ : Injective ψ) :
    ∃ L, IsDropKnot (I := I) s P L := by
  have hs := h.pos; have hs' := h.lt_half
  let c : ℝ → F × openUnitInterval := fun t => (P t, oneDropHeight s t)
  have hc : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ)) ∞ c :=
    h.smooth.prodMk (contMDiff_oneDropHeight hs (by linarith))
  let Φ : Fin 1 → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) := fun _ p =>
    TotalSpace.mk' (E × ℝ) (c p.2) 0
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (Φ i) := fun _ =>
    (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (I.prod 𝓘(ℝ)) : F × openUnitInterval → Type _)).comp
      (hc.comp contDiff_snd.contMDiff)
  have hper : ∀ i r, Periodic (fun t => Φ i (r, t)) 1 := fun _ _ t =>
    congrArg (fun x => TotalSpace.mk' (E × ℝ) x 0)
      (Prod.ext (h.periodic t) (periodic_oneDropHeight s t))
  have hemb : ∀ i t, IsEmbeddedAt (I.prod 𝓘(ℝ)) Φ (i, 0, t) := by
    refine fun i t => ⟨?_, fun j u he => ⟨Subsingleton.elim i j, h.injective_knot hψ he⟩⟩
    show curveVelocity (I.prod 𝓘(ℝ)) c t ≠ 0
    have hd : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) c t := hc.mdifferentiableAt (by simp)
    obtain ⟨k, hk⟩ := h.exists_sub_int t
    rcases hk with hk | hk
    · refine curveVelocity_ne_zero_of_fst hd ?_
      have := h.regular _ hk
      rwa [← curveVelocity_add_intCast h.smooth h.periodic (t - k) k, sub_add_cancel] at this
    · refine curveVelocity_ne_zero_of_deriv_height hd ?_
      show deriv (oneDropProfile s) t ≠ 0
      rw [show oneDropProfile s = fun u => oneDropProfile s (u - k) from funext fun u => by
        simpa [oneDropHeight, Subtype.ext_iff] using
          ((periodic_oneDropHeight s).sub_int_mul_eq (x := u) k).symm, deriv_comp_sub_const]
      exact (deriv_oneDropProfile_pos hs (by linarith)
        ⟨by linarith [hk.1], by linarith [hk.2]⟩).ne'
  obtain ⟨L, e', he'⟩ := exists_isMemberAt (by rw [finrank_prod, hE, finrank_self]) hΦ hper hemb
  exact ⟨L, by simpa using Fintype.card_congr e', fun i t => he' i t⟩

variable {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}
  {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- Drop paths whose rests are homotopic, relative to the ends, in the surface without the middle
of the segment have the same knot up to a framing. -/
theorem mk_isFramingMultiple (hE : finrank ℝ E = 2) [FiniteDimensional ℝ V]
    (hψ : IsOpenEmbedding ψ) (h : IsDropPath I ψ e s P) (h' : IsDropPath I ψ e s P')
    (hL : IsDropKnot s P L) (hL' : IsDropKnot s P' L') (G : ℝ × ℝ → F)
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc s (1 - s)))
    (hG' : ∀ p ∈ Icc 0 1 ×ˢ Icc s (1 - s), G p ≠ ψ 0)
    (hG0 : ∀ t ∈ Icc s (1 - s), G (0, t) = P t) (hG1 : ∀ t ∈ Icc s (1 - s), G (1, t) = P' t)
    (hGa : ∀ r ∈ Icc (0 : ℝ) 1, G (r, s) = P s)
    (hGb : ∀ r ∈ Icc (0 : ℝ) 1, G (r, 1 - s) = P (1 - s)) :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinAlgebra.mk o R A L)
      (SkeinAlgebra.mk o R A L') := by
  have hs := h.pos; have hs' := h.lt_half
  obtain ⟨hn, hc⟩ := hL
  obtain ⟨hn', hc'⟩ := hL'
  have : Subsingleton (Fin L.numComponents) := by rw [hn]; infer_instance
  have hsame : ∀ t ∈ Icc (1 - s) (s + 1), P' t = P t := by
    intro t ht
    have ha : |t - 1| ≤ s := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← h'.periodic.sub_eq t, ← h.periodic.sub_eq t, h'.drop _ ha, h.drop _ ha]
  let W : Set F := (ψ '' closedBall 0 (s / 2))ᶜ
  have hW : IsOpen W :=
    ((isCompact_closedBall 0 (s / 2)).image hψ.continuous).isClosed.isOpen_compl
  have hnorm : ∀ t : ℝ, ψ (t • e) ∈ ψ '' closedBall 0 (s / 2) ↔ |t| ≤ s / 2 := fun t => by
    rw [hψ.injective.mem_set_image, mem_closedBall, dist_zero_right, norm_smul, h.norm_eq,
      mul_one, Real.norm_eq_abs]
  have hball : ∀ {x}, x ∉ ψ '' ball 0 s → x ∈ W := fun hx hx' =>
    hx (image_mono (closedBall_subset_ball (by linarith)) hx')
  let g : ℝ × ℝ → F := radialPush ψ s ∘ G
  have hgP : ∀ t ∈ Icc s (1 - s), radialPush ψ s (P t) = P t ∧ radialPush ψ s (P' t) = P' t :=
    fun t ht => ⟨radialPush_eq_self hψ (h.bulk t ht) hs, radialPush_eq_self hψ (h'.bulk t ht) hs⟩
  refine mk_isFramingMultiple_of_pieceHomotopy hE (finCongr (hn.trans hn'.symm)) ⟨0, by omega⟩
    (a := s) (b := 1 - s) (a' := 3 * s / 4) (b' := 1 - 3 * s / 4) (by linarith) (by linarith)
    (by linarith) (by linarith) (fun t ht => ?_) hW (fun t ht htb => ?_)
    (fun t ht j u hju hhu => ?_) (fun t => ?_) (fun t ht => ?_)
    (fun j hj => absurd (Subsingleton.elim j _) hj) g
    ((continuousOn_radialPush hψ hs).comp hG fun p hp => hG' p hp)
    (fun p hp => hball (radialPush_notMem hψ hs (hG' p hp))) (fun t ht => ?_) (fun t ht => ?_)
    (fun r hr => ?_) fun r hr => ?_
  · simp only [hc]
    exact (deriv_oneDropProfile_pos hs (by linarith)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  · rw [hc]
    rcases le_or_gt t s with hts | hts
    · refine fun hx => ?_
      rw [h.drop t (abs_le.2 ⟨by linarith [ht.1], hts⟩), hnorm] at hx
      linarith [le_abs_self t, ht.1]
    rcases lt_or_ge t (1 - s) with hts' | hts'
    · exact absurd ⟨hts, hts'⟩ htb
    · refine fun hx => ?_
      rw [← h.periodic.sub_eq t, h.drop (t - 1) (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩),
        hnorm] at hx
      linarith [neg_le_abs (t - 1), ht.2]
  · -- another point of the same height is near the middle of the segment
    have hk := hju (Subsingleton.elim _ _) ⌊u + 3 * s / 4⌋
    simp only [hc] at hhu ⊢
    set v := u - ⌊u + 3 * s / 4⌋ with hv
    have hPv : P v = P u := by simpa using h.periodic.sub_int_mul_eq (x := u) ⌊u + 3 * s / 4⌋
    have hhv : oneDropHeight s v = oneDropHeight s u := by
      simpa using (periodic_oneDropHeight s).sub_int_mul_eq (x := u) ⌊u + 3 * s / 4⌋
    have h₁ := Int.floor_le (u + 3 * s / 4)
    have h₂ := Int.lt_floor_add_one (u + 3 * s / 4)
    have hvl : -(3 * s / 4) ≤ v := by rw [hv]; linarith
    have hvr : v ≤ 3 * s / 4 := le_of_not_gt fun hlt => hk ⟨hlt, by rw [hv]; linarith⟩
    have hmono := (strictMonoOn_oneDropHeight hs (by linarith : s < 1)).injOn
    rcases lt_or_ge (s / 4) v with hv₁ | hv₁
    · have := hmono ⟨hv₁.le, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (hhv.trans hhu)
      linarith [ht.1]
    rcases lt_or_ge v (-(s / 4)) with hv₂ | hv₂
    · have := hmono (x₁ := v + 1) ⟨by linarith, by linarith⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ((periodic_oneDropHeight s v).trans (hhv.trans hhu))
      linarith [ht.2]
    · refine fun hW' => hW' ?_
      rw [← hPv, h.drop v (abs_le.2 ⟨by linarith, by linarith⟩), hnorm]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp only [hc, hc']
  · simp only [hc, hc', hsame t ht]
  · simp only [g, comp_apply, hG0 t ht, hc, (hgP t ht).1]
  · simp only [g, comp_apply, hG1 t ht, hc', (hgP t ht).2]
  · simp only [g, comp_apply, hGa r hr, hc, (hgP s ⟨le_rfl, by linarith⟩).1]
  · simp only [g, comp_apply, hGb r hr, hc, (hgP (1 - s) ⟨by linarith, le_rfl⟩).1]

/-- A knot over an immersed drop path that is higher at the later of any two parameters off the
segment with the same projection is the knot of the drop path, up to a framing. -/
theorem exists_isDropKnot_isFramingMultiple (hE : finrank ℝ E = 2) (h : IsDropPath I ψ e s P)
    (hψ : Injective ψ) (hn : L.numComponents = 1) (hP : ∀ i t, (L.curve i t).1 = P t)
    (himm : ∀ t, curveVelocity I P t ≠ 0)
    (hord : ∀ i, ∀ t ∈ Icc s (1 - s), ∀ u ∈ Icc s (1 - s), P t = P u → t < u →
      (L.curve i t).2 < (L.curve i u).2) :
    ∃ K, IsDropKnot (I := I) s P K ∧ IsFramingMultiple (thickeningOrientation o) R A
      (SkeinAlgebra.mk o R A L) (SkeinAlgebra.mk o R A K) := by
  obtain ⟨K, hn', hc⟩ := h.exists_isDropKnot hE hψ
  refine ⟨K, ⟨hn', hc⟩, mk_isFramingMultiple_of_heightChange hE (finCongr (hn.trans hn'.symm))
    (fun i t => by rw [hc, hP]) (fun i t => .inl ?_) fun i j t u he hlt => ?_⟩
  · rw [show (fun u => (L.curve i u).1) = P from funext (hP i)]
    exact himm t
  obtain rfl : i = j := by
    have : Subsingleton (Fin L.numComponents) := by rw [hn]; infer_instance
    exact Subsingleton.elim _ _
  simp only [hc]
  obtain ⟨k, hk⟩ := h.exists_sub_int t
  obtain ⟨l, hl⟩ := h.exists_sub_int u
  have hper : ∀ (x : ℝ) (m : ℤ), L.curve i (x - m) = L.curve i x := fun x m => by
    simpa using (FramedLink.periodic_curve L i).sub_int_mul_eq (x := x) m
  rw [← hper t k, ← hper u l] at he hlt
  rw [hP, hP] at he
  rw [← (periodic_oneDropHeight s).sub_int_mul_eq (x := t) k,
    ← (periodic_oneDropHeight s).sub_int_mul_eq (x := u) l, mul_one, mul_one]
  rcases hk with hk | hk
  · rw [h.eq_of_eq hψ hk hl he] at hlt
    exact absurd hlt (lt_irrefl _)
  rcases hl with hl | hl
  · rw [h.eq_of_eq hψ hl (.inr hk) he.symm] at hlt
    exact absurd hlt (lt_irrefl _)
  rcases lt_trichotomy (t - k : ℝ) (u - l) with htu | htu | htu
  · exact strictMonoOn_oneDropHeight h.pos (by linarith [h.lt_half])
      ⟨by linarith [hk.1, h.pos], by linarith [hk.2, h.pos]⟩
      ⟨by linarith [hl.1, h.pos], by linarith [hl.2, h.pos]⟩ htu
  · rw [htu] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (hord i _ hl _ hk he.symm htu).not_gt

end IsDropPath

end Canon.Skein
