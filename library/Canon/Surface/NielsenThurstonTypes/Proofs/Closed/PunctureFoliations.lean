/-
A stretched pair of foliations restricts to the surface less finitely many further points.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Surface.MeasuredFoliationPair
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Further punctures of a pseudo-Anosov map

A transverse pair of measured foliations restricts to the surface less finitely many further
points: a regular point becomes a puncture with two prongs, a singular point one with three or
more, and the old punctures keep their prongs.  A stretched map that preserves the set stretches
the restricted pair.

## Main results

* `Surface.exists_restrict_foliations`: the restricted pair.
-/

open Set Filter Function Topology

noncomputable section

namespace Surface

/-- A transverse pair restricts along an open embedding with finite complement, with two or more
prongs at the new punctures. -/
theorem exists_restrict_foliations {T S Sbar : Type*} [TopologicalSpace T] [TopologicalSpace S]
    [TopologicalSpace Sbar] [Nonempty T] {ι : S → Sbar} (F : TransverseMeasuredFoliations ι)
    {k : T → S} (hk : IsOpenEmbedding k) (hfin : (range k)ᶜ.Finite) :
    ∃ F' : TransverseMeasuredFoliations (ι ∘ k),
      (∀ {φ : S ≃ₜ S} {φ' : T ≃ₜ T} {c : ℝ}, (∀ x, k (φ' x) = φ (k x)) →
        F.IsStretchedBy φ c → F'.IsStretchedBy φ' c) ∧
      (∀ (q : Sbar) (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ),
        (∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ h.source →
          ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p) → q ∈ h.source → h q = 0 →
        ∀ e ∈ F'.charts, ∀ x ∈ e.source, ι (k x) ∈ h.source →
          ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι (k w)) ^ p) ∧
      ∀ s ∉ range k, ∃ (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ), 2 ≤ p ∧
        ι s ∈ h.source ∧ h (ι s) = 0 ∧ ∀ e ∈ F'.charts, ∀ x ∈ e.source, ι (k x) ∈ h.source →
          ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι (k w)) ^ p := by
  have : Nonempty S := ⟨k (Classical.arbitrary T)⟩
  let K := hk.toOpenPartialHomeomorph k
  let lift : OpenPartialHomeomorph S ℂ → OpenPartialHomeomorph T ℂ := fun e => K.trans e
  have hsrc : ∀ (e : OpenPartialHomeomorph S ℂ) (x : T), x ∈ (lift e).source ↔ k x ∈ e.source :=
    fun e x => by simp [lift, K]
  have hwit : ∀ (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ),
      (∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ h.source →
        ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p) →
      ∀ e ∈ lift '' F.charts, ∀ x ∈ e.source, ι (k x) ∈ h.source →
        ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι (k w)) ^ p := by
    rintro p h hrel _ ⟨e, he, rfl⟩ x hx hxh
    obtain ⟨a, ha⟩ := hrel e he (k x) ((hsrc e x).1 hx) hxh
    exact ⟨a, hk.continuous.continuousAt.eventually ha⟩
  have hnew : ∀ s ∉ range k, ∃ (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ), 2 ≤ p ∧
      ι s ∈ h.source ∧ h (ι s) = 0 ∧ ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ h.source →
        ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p := by
    intro s _
    by_cases hs : s ∈ F.singular
    · obtain ⟨p, h, -, h3, hrest⟩ := F.prongs (ι s) (Or.inl ⟨s, hs, rfl⟩)
      exact ⟨p, h, le_trans (by omega) (h3 ⟨s, hs, rfl⟩), hrest⟩
    · obtain ⟨e₀, he₀, hs₀⟩ := F.exists_chart s hs
      let h := ((F.isOpenEmbedding.toOpenPartialHomeomorph ι).symm.trans e₀).transHomeomorph
        (Homeomorph.addRight (-e₀ s))
      have hι : ∀ x, (F.isOpenEmbedding.toOpenPartialHomeomorph ι).symm (ι x) = x :=
        fun x => F.isOpenEmbedding.toOpenPartialHomeomorph_left_inv ι
      have hh : ∀ x, h (ι x) = e₀ x - e₀ s := fun x => by
        simp [h, hι, sub_eq_add_neg]
      refine ⟨2, h, le_rfl, ?_, by rw [hh, sub_self], fun e he x hx hxh => ?_⟩
      · simp [h, hι, hs₀]
      · have hx₀ : x ∈ e₀.source := by simpa [h, hι] using hxh
        obtain ⟨σ, d, hd⟩ := F.compatible e₀ he₀ e he x ⟨hx₀, hx⟩
        refine ⟨((σ : ℤ) : ℂ) * e₀ s + d, hd.mono fun w hw => ?_⟩
        rw [hw, hh]
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
        ring
  let F' : TransverseMeasuredFoliations (ι ∘ k) :=
    { t2Space := F.t2Space
      isOpenEmbedding := F.isOpenEmbedding.comp hk
      finite_punctures := by
        refine (F.finite_punctures.union (hfin.image ι)).subset fun q hq => ?_
        by_cases h : q ∈ range ι
        · obtain ⟨s, rfl⟩ := h
          exact Or.inr ⟨s, fun ⟨x, hx⟩ => hq ⟨x, congrArg ι hx⟩, rfl⟩
        · exact Or.inl h
      singular := k ⁻¹' F.singular
      charts := lift '' F.charts
      finite_singular := F.finite_singular.preimage hk.injective.injOn
      disjoint_singular := by
        rintro _ ⟨e, he, rfl⟩
        exact disjoint_left.2 fun x hx hxs =>
          disjoint_left.1 (F.disjoint_singular e he) ((hsrc e x).1 hx) hxs
      exists_chart := fun x hx => by
        obtain ⟨e, he, hxe⟩ := F.exists_chart (k x) hx
        exact ⟨lift e, ⟨e, he, rfl⟩, (hsrc e x).2 hxe⟩
      compatible := by
        rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x ⟨hx, hx'⟩
        obtain ⟨σ, c, h⟩ := F.compatible e he e' he' (k x) ⟨(hsrc e x).1 hx, (hsrc e' x).1 hx'⟩
        exact ⟨σ, c, hk.continuous.continuousAt.eventually h⟩
      prongs := fun q hq => by
        rcases hq with ⟨x, hx, rfl⟩ | hq
        · obtain ⟨p, h, hp, h3, hxh, h0, hrel⟩ := F.prongs (ι (k x)) (Or.inl ⟨k x, hx, rfl⟩)
          exact ⟨p, h, hp, fun _ => h3 ⟨k x, hx, rfl⟩, hxh, h0, hwit p h hrel⟩
        · have hns : q ∉ (ι ∘ k) '' (k ⁻¹' F.singular) := fun ⟨x, _, hx⟩ => hq ⟨x, hx⟩
          by_cases hqι : q ∈ range ι
          · obtain ⟨s, rfl⟩ := hqι
            obtain ⟨p, h, hp, hsh, h0, hrel⟩ := hnew s fun ⟨x, hx⟩ => hq ⟨x, congrArg ι hx⟩
            exact ⟨p, h, by omega, fun h' => absurd h' hns, hsh, h0, hwit p h hrel⟩
          · obtain ⟨p, h, hp, -, hqh, h0, hrel⟩ := F.prongs q (Or.inr hqι)
            exact ⟨p, h, hp, fun h' => absurd h' hns, hqh, h0, hwit p h hrel⟩ }
  refine ⟨F', fun {φ φ' c} hφ hF => ⟨?_, ?_⟩, fun q p h hrel _ _ => hwit p h hrel, fun s hs => ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show k (φ' y) ∈ F.singular
      rw [hφ, ← hF.1]
      exact mem_image_of_mem φ hy
    · intro hx
      refine ⟨φ'.symm x, ?_, φ'.apply_symm_apply x⟩
      show k (φ'.symm x) ∈ F.singular
      obtain ⟨y, hy, hyx⟩ := hF.1.ge (show k x ∈ F.singular from hx)
      rw [← φ'.apply_symm_apply x, hφ] at hyx
      exact φ.injective hyx ▸ hy
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx hx'
    obtain ⟨σ, τ, a, b, h⟩ := hF.2 e he e' he' (k x) ((hsrc e x).1 hx)
      (by rw [← hφ]; exact (hsrc e' _).1 hx')
    refine ⟨σ, τ, a, b, (hk.continuous.continuousAt.eventually h).mono fun w hw => ?_⟩
    show (e' (k (φ' w))).re = _ ∧ (e' (k (φ' w))).im = _
    rw [hφ]
    exact hw
  · obtain ⟨p, h, hp, hsh, h0, hrel⟩ := hnew s hs
    exact ⟨p, h, hp, hsh, h0, hwit p h hrel⟩

end Surface
