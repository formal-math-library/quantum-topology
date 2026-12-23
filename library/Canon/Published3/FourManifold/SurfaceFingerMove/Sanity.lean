/-
Tests for finger moves of immersed surfaces.
-/
import Canon.Published3.FourManifold.SurfaceFingerMove
import Canon.Lemmas.Links3.FourManifold.FingerModel
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Tests for `Published3.FourManifold.IsFingerMove`

* Two disjoint planes of `ℂ²` with a cone pushed from the first across the second.
* A finger move makes exactly two new double points and keeps the others.
* It is a homotopy of each surface.
* The moved part of the surfaces and the rest are in a finger chart `IsFingerChart`.
* No finger moves: surfaces that stay, a finger with no second plane to cross, planes that are
  covered twice, a second plane that moves as well, a finger of height `0`, and a chart that is not
  injective.
-/

namespace Published3.FourManifold.SurfaceFingerMoveSanity

open Set Topology FingerModel

/-- Example: a cone is pushed from the plane `w = 0` across the plane `im z = 0`, `re w = 1`. -/
theorem isFingerMove_cone : IsFingerMove cone id sheets pushed := by
  refine ⟨.id, isFingerProfile_cone, bijOn_sheets fun _ _ => rfl, fun b s z h => ?_,
    fun b s h => ?_⟩
  · cases b
    · have hz : s = z := congrArg Prod.fst h
      simp [pushed, hz]
    · simpa [sheets] using congrArg (fun q : ℂ × ℂ => q.2.re) h
  · cases b
    · exact absurd rfl (h s)
    · rfl

section General

variable {ι : Type*} {S : ι → Type*} {M : Type*} [TopologicalSpace M] {φ : ℂ → ℝ} {e : ℂ × ℂ → M}
  {f f' : ∀ i, S i → M}

/-- A finger move makes exactly two new double points, at the height of the second surface. -/
theorem exists_doublePoints (h : IsFingerMove φ e f f') : ∃ a b : ℝ, a < b ∧ ∀ p,
    (∃ s t : Σ i, S i, s ≠ t ∧ f' s.1 s.2 = p ∧ f' t.1 t.2 = p) ↔
      (∃ s t : Σ i, S i, s ≠ t ∧ f s.1 s.2 = p ∧ f t.1 t.2 = p) ∨ p = e (a, 1) ∨ p = e (b, 1) := by
  obtain ⟨a, b, hab, h1⟩ := exists_eq_one_iff h.isFingerProfile
  have he := h.isOpenEmbedding.injective
  -- a moved point that meets a point which stays
  have key : ∀ (s t : Σ i, S i) (z : ℂ), f s.1 s.2 = e (z, 0) → (∀ z, f t.1 t.2 ≠ e (z, 0)) →
      f' s.1 s.2 = f' t.1 t.2 → f' s.1 s.2 = e (a, 1) ∨ f' s.1 s.2 = e (b, 1) := by
    intro s t z hs ht hst
    rw [h.apply_of_ne _ _ ht] at hst
    rw [h.apply_plane _ _ z hs] at hst ⊢
    obtain ⟨q, hq, hqt⟩ := h.bijOn.mapsTo (x := t) ⟨_, hst⟩
    have hq' : q = (z, (φ z : ℂ)) := he (hqt.trans hst.symm)
    rw [hq'] at hq
    rcases hq with hq | ⟨hz, hq⟩
    · have hq : (φ z : ℂ) = 0 := hq
      exact absurd (hst.symm.trans (by rw [hq])) (ht z)
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl hz.symm⟩
      have hx : φ x = 1 := by simpa using hq
      rw [hx]
      rcases (h1 x).1 hx with rfl | rfl <;> simp
  refine ⟨a, b, hab, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨s, t, hst, hs, ht⟩
    by_cases hs' : ∃ z, f s.1 s.2 = e (z, 0) <;> by_cases ht' : ∃ z, f t.1 t.2 = e (z, 0)
    · obtain ⟨z, hz⟩ := hs'
      obtain ⟨z', hz'⟩ := ht'
      rw [h.apply_plane _ _ z hz] at hs
      rw [h.apply_plane _ _ z' hz'] at ht
      have hzz : z = z' := congrArg Prod.fst (he (hs.trans ht.symm))
      subst hzz
      exact absurd (h.bijOn.injOn ⟨_, hz.symm⟩ ⟨_, hz'.symm⟩ (hz.trans hz'.symm)) hst
    · obtain ⟨z, hz⟩ := hs'
      exact Or.inr (hs ▸ key s t z hz (not_exists.1 ht') (hs.trans ht.symm))
    · obtain ⟨z, hz⟩ := ht'
      exact Or.inr (ht ▸ key t s z hz (not_exists.1 hs') (ht.trans hs.symm))
    · exact Or.inl ⟨s, t, hst, by rwa [← h.apply_of_ne _ _ (not_exists.1 hs')],
        by rwa [← h.apply_of_ne _ _ (not_exists.1 ht')]⟩
  · have hnew : ∀ x : ℝ, φ x = 1 →
        ∃ s t : Σ i, S i, s ≠ t ∧ f' s.1 s.2 = e (x, 1) ∧ f' t.1 t.2 = e (x, 1) := by
      intro x hx
      obtain ⟨s, -, hs⟩ := h.bijOn.surjOn ⟨((x : ℂ), 0), Or.inl rfl, rfl⟩
      obtain ⟨t, -, ht⟩ := h.bijOn.surjOn ⟨((x : ℂ), 1), Or.inr ⟨Complex.ofReal_im x, rfl⟩, rfl⟩
      have hs : f s.1 s.2 = e (x, 0) := hs
      have ht : f t.1 t.2 = e (x, 1) := ht
      refine ⟨s, t, ?_, ?_, ?_⟩
      · rintro rfl
        simpa using he (hs.symm.trans ht)
      · rw [h.apply_plane _ _ _ hs, hx, Complex.ofReal_one]
      · rw [h.apply_of_ne _ _ fun z hz => by simpa using he (ht.symm.trans hz), ht]
    rintro (⟨s, t, hst, hs, ht⟩ | rfl | rfl)
    · have hp : p ∉ range e := fun hp => hst <| h.bijOn.injOn (by simpa [hs] using hp)
        (by simpa [ht] using hp) (hs.trans ht.symm)
      exact ⟨s, t, hst, by rw [h.apply_of_ne _ _ fun z hz => hp ⟨_, hz.symm.trans hs⟩, hs],
        by rw [h.apply_of_ne _ _ fun z hz => hp ⟨_, hz.symm.trans ht⟩, ht]⟩
    · exact hnew a ((h1 a).2 (Or.inl rfl))
    · exact hnew b ((h1 b).2 (Or.inr rfl))

/-- A finger move is a homotopy of each surface. -/
theorem exists_homotopy [T2Space M] {i : ι} [TopologicalSpace (S i)] (h : IsFingerMove φ e f f')
    (hf : Continuous (f i)) :
    ∃ H : ℝ × S i → M, Continuous H ∧ (∀ s, H (0, s) = f i s) ∧ ∀ s, H (1, s) = f' i s := by
  classical
  have he := h.isOpenEmbedding.injective
  let E := h.isOpenEmbedding.toOpenPartialHomeomorph
  have hE : ∀ q, E.symm (e q) = q := fun q => E.left_inv (mem_univ q)
  let H : ℝ × S i → M := fun p => if ∃ z, f i p.2 = e (z, 0) then
    e ((E.symm (f i p.2)).1, (p.1 * φ (E.symm (f i p.2)).1 : ℝ)) else f i p.2
  have hH : ∀ t s z, f i s = e (z, 0) → H (t, s) = e (z, (t * φ z : ℝ)) := fun t s z hz => by
    have hs : ∃ z, f i s = e (z, 0) := ⟨z, hz⟩
    simp only [H, if_pos hs]
    rw [hz, hE]
  have hH' : ∀ t s, (∀ z, f i s ≠ e (z, 0)) → H (t, s) = f i s := fun t s hs => by
    simp only [H, if_neg (not_exists.2 hs)]
  refine ⟨H, continuous_iff_continuousAt.2 ?_, fun s => ?_, fun s => ?_⟩
  · rintro ⟨t, s⟩
    by_cases hs : ∃ z, f i s = e (z, 0)
    · obtain ⟨z, hz⟩ := hs
      have hU : IsOpen (e '' {q | q.2.re < 1}) :=
        h.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
      have hsU : ∀ᶠ p : ℝ × S i in 𝓝 (t, s), f i p.2 ∈ e '' {q | q.2.re < 1} :=
        (hf.comp continuous_snd).continuousAt.eventually_mem
          (hU.mem_nhds ⟨(z, 0), by simp, hz.symm⟩)
      have hcont : ContinuousAt (fun p : ℝ × S i => E.symm (f i p.2)) (t, s) :=
        (E.continuousAt_symm (by simpa [E] using ⟨_, _, hz.symm⟩)).comp
          (hf.comp continuous_snd).continuousAt
      have hφ := h.isFingerProfile.continuous
      refine ContinuousAt.congr (f := fun p : ℝ × S i =>
        e ((E.symm (f i p.2)).1, (p.1 * φ (E.symm (f i p.2)).1 : ℝ))) ?_ ?_
      · refine h.isOpenEmbedding.continuous.continuousAt.comp (hcont.fst.prodMk ?_)
        exact Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_fst.mul (hφ.continuousAt.comp hcont.fst))
      · filter_upwards [hsU] with p ⟨q, hq, hqp⟩
        obtain ⟨q', hq', hqs⟩ := h.bijOn.mapsTo (x := ⟨i, p.2⟩) ⟨_, hqp⟩
        have : q' = q := he (hqs.trans hqp.symm)
        subst this
        rcases hq' with hq' | hq'
        · have : f i p.2 = e (q'.1, 0) := by rw [← hqp]; exact congrArg e (Prod.ext rfl hq')
          rw [hH p.1 p.2 _ this, this, hE]
        · exact absurd hq'.2 (ne_of_lt hq)
    · have hK : IsClosed ((fun z => e (z, 0)) '' tsupport φ) :=
        (h.isFingerProfile.hasCompactSupport.isCompact.image
          (h.isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
      refine ContinuousAt.congr (hf.comp continuous_snd).continuousAt ?_
      filter_upwards [(hf.comp continuous_snd).continuousAt.eventually_mem
        (hK.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => hs ⟨z, hz.symm⟩)] with p hp
      by_cases hz : ∃ z, f i p.2 = e (z, 0)
      · obtain ⟨z, hz⟩ := hz
        have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hφ => hp ⟨z, hφ, hz.symm⟩
        rw [hH p.1 p.2 z hz, h0]
        simpa using hz
      · exact (hH' p.1 p.2 (not_exists.1 hz)).symm
  · by_cases hs : ∃ z, f i s = e (z, 0)
    · obtain ⟨z, hz⟩ := hs
      simp [hH 0 s z hz, hz]
    · exact hH' 0 s (not_exists.1 hs)
  · by_cases hs : ∃ z, f i s = e (z, 0)
    · obtain ⟨z, hz⟩ := hs
      rw [hH 1 s z hz, one_mul, h.apply_plane i s z hz]
    · rw [hH' 1 s (not_exists.1 hs), h.apply_of_ne i s (not_exists.1 hs)]

/-- The surfaces do not stay as they are in a finger move. -/
theorem not_isFingerMove_self : ¬ IsFingerMove φ e f f := by
  intro h
  obtain ⟨a, b, -, h1⟩ := exists_eq_one_iff h.isFingerProfile
  obtain ⟨s, -, hs⟩ := h.bijOn.surjOn ⟨((a : ℂ), 0), Or.inl rfl, rfl⟩
  have h2 := h.isOpenEmbedding.injective (hs.symm.trans (h.apply_plane s.1 s.2 a hs))
  simp [(h1 a).2 (Or.inl rfl)] at h2

/-- The moved part of the surfaces, before and after the move, and the part that stays are in a
finger chart. -/
theorem isFingerChart_of_isFingerMove (h : IsFingerMove φ e f f') :
    IsFingerChart {p | ∃ i s, f i s = p ∧ ∀ z, f i s ≠ e (z, 0)}
      {p | ∃ i s, f i s = p ∧ ∃ z, f i s = e (z, 0)}
      {p | ∃ i s, f' i s = p ∧ ∃ z, f i s = e (z, 0)} φ e := by
  have he := h.isOpenEmbedding.injective
  refine ⟨h.isOpenEmbedding, h.isFingerProfile, fun z w => ⟨?_, fun hzw => ?_⟩,
    fun z w => ⟨?_, ?_⟩, fun z w => ⟨?_, ?_⟩, fun p hp => iff_of_false ?_ ?_⟩
  · rintro ⟨i, s, hs, hne⟩
    obtain ⟨q, hq, hqs⟩ := h.bijOn.mapsTo (x := ⟨i, s⟩) ⟨_, hs.symm⟩
    have hq' : q = (z, w) := he (hqs.trans hs)
    subst hq'
    rcases hq with hq | hq
    · exact absurd (hs.trans (by rw [show w = 0 from hq])) (hne z)
    · exact hq
  · obtain ⟨s, -, hs⟩ := h.bijOn.surjOn ⟨(z, w), Or.inr hzw, rfl⟩
    have hs : f s.1 s.2 = e (z, w) := hs
    refine ⟨s.1, s.2, hs, fun z' hz' => ?_⟩
    have h2 : w = 0 := congrArg Prod.snd (he (hs.symm.trans hz'))
    simp [h2] at hzw
  · rintro ⟨i, s, hs, z', hz'⟩
    exact congrArg Prod.snd (he (hs.symm.trans hz'))
  · rintro rfl
    obtain ⟨s, -, hs⟩ := h.bijOn.surjOn ⟨(z, 0), Or.inl rfl, rfl⟩
    exact ⟨s.1, s.2, hs, z, hs⟩
  · rintro ⟨i, s, hs, z', hz'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he (hs.symm.trans (h.apply_plane i s z' hz')))
    rfl
  · rintro rfl
    obtain ⟨s, -, hs⟩ := h.bijOn.surjOn ⟨(z, 0), Or.inl rfl, rfl⟩
    exact ⟨s.1, s.2, h.apply_plane _ _ z hs, z, hs⟩
  · rintro ⟨i, s, hs, z, hz⟩
    exact hp ⟨_, (h.apply_plane i s z hz).symm.trans hs⟩
  · rintro ⟨i, s, hs, z, hz⟩
    exact hp ⟨_, hz.symm.trans hs⟩

end General

/-- Non-example: the planes stay. -/
theorem not_isFingerMove_stay : ¬ IsFingerMove cone id sheets sheets :=
  not_isFingerMove_self

/-- Non-example: the height of the finger is `0`. -/
theorem not_isFingerMove_zero : ¬ IsFingerMove 0 id sheets sheets :=
  not_isFingerMove_self

/-- Non-example: there is no second plane. -/
theorem not_isFingerMove_unit :
    ¬ IsFingerMove cone id (fun (_ : Unit) z => sheets false z) fun _ z => pushed false z := by
  intro h
  obtain ⟨s, -, hs⟩ := h.bijOn.surjOn ⟨((0 : ℂ), 1), Or.inr ⟨rfl, rfl⟩, rfl⟩
  simpa [sheets] using congrArg Prod.snd hs

/-- Non-example: each of the planes is covered twice. -/
theorem not_isFingerMove_twice :
    ¬ IsFingerMove cone id (fun b : Bool × Bool => sheets b.1) fun b => pushed b.1 := by
  intro h
  have h1 : (⟨(false, false), 0⟩ : Σ _ : Bool × Bool, ℂ) = ⟨(false, true), 0⟩ :=
    h.bijOn.injOn ⟨_, rfl⟩ ⟨_, rfl⟩ rfl
  simp at h1

/-- Non-example: the second plane moves to the first one. -/
theorem not_isFingerMove_both : ¬ IsFingerMove cone id sheets fun _ => pushed false := by
  intro h
  have h1 := h.apply_of_ne true 0 fun z hz => by
    simpa [sheets] using congrArg (fun q : ℂ × ℂ => q.2.re) hz
  have h2 : cone 0 = 2 := by simp [cone]
  have h3 := congrArg (fun q : ℂ × ℂ => q.2.re) h1
  norm_num [pushed, sheets, h2] at h3

/-- Non-example: the chart is not injective. -/
theorem not_isFingerMove_update :
    ¬ IsFingerMove cone (Function.update id (0, 5) (0, 6)) sheets pushed := by
  intro h
  have h1 : ((0 : ℂ), (5 : ℂ)) = (0, 6) := h.isOpenEmbedding.injective <| by
    rw [Function.update_self, Function.update_of_ne (by norm_num)]
    rfl
  norm_num at h1

end Published3.FourManifold.SurfaceFingerMoveSanity
