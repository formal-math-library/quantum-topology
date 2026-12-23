/-
Homotopically aperiodic diffeomorphisms are isotopic to pseudo-Anosov homeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.PseudoAnosov
import Canon.Lemmas.Topology.Isotopy

/-!
# Homotopically aperiodic and pseudo-Anosov, by measured foliations

On a punctured surface of negative Euler characteristic a diffeomorphism is homotopically
aperiodic exactly when it is isotopic to a homeomorphism which stretches a transverse pair of
measured foliations.

Route: the class of an aperiodic diffeomorphism is neither periodic nor reducible, so by the
Nielsen–Thurston trichotomy it has a stretched representative; conversely stretched maps are
aperiodic.  Both are known for open parts of the standard surfaces, and are carried over.

## Main results

* `MixedLemmas.isPseudoAnosovMap_conjHomeo`: pseudo-Anosov maps on another copy of the surface.
* `MixedLemmas.isHomotopicallyAperiodic_iff_exists_isPseudoAnosovMap`: the equivalence.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace MixedLemmas

open Surface

section Transport

variable {S T Sbar Tbar : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Sbar]
  [TopologicalSpace Tbar] {ι : S → Sbar} {κ : T → Tbar}

/-- The presentation of a punctured surface, read on other copies of the two surfaces. -/
theorem isPuncturedSurface_of_homeomorph {g n : ℕ} (h : IsPuncturedSurface κ g n) (e : S ≃ₜ T)
    (E : Sbar ≃ₜ Tbar) (hE : ∀ x, E (ι x) = κ (e x)) : IsPuncturedSurface ι g n := by
  have hι : ι = E.symm ∘ κ ∘ e := funext fun x => by simp [← hE]
  have hr : (range ι)ᶜ = E.symm '' (range κ)ᶜ := by
    rw [image_compl_eq E.symm.bijective, hι, range_comp, range_comp, e.surjective.range_eq,
      image_univ]
  refine ⟨h.1.of_homeomorph E.symm, ?_, hr ▸ h.2.2.1.image _, ?_⟩
  · rw [hι]
    exact E.symm.isOpenEmbedding.comp (h.2.1.comp e.isOpenEmbedding)
  · rw [hr, ncard_image_of_injective _ E.symm.injective, h.2.2.2]

/-- A pseudo-Anosov homeomorphism, carried to another copy of the surface and of its completion,
is pseudo-Anosov. -/
theorem isPseudoAnosovMap_conjHomeo (e : S ≃ₜ T) (E : Sbar ≃ₜ Tbar)
    (hE : ∀ x, E (ι x) = κ (e x)) {θ : T ≃ₜ T} (hθ : IsPseudoAnosovMap κ θ) :
    IsPseudoAnosovMap ι (conjHomeo e θ) := by
  obtain ⟨⟨g, n, hκ⟩, c, F, hc, h1, h2⟩ := hθ
  have hι := isPuncturedSurface_of_homeomorph hκ e E hE
  have hs : ∀ q : Sbar, q ∈ ι '' (e ⁻¹' F.singular) → E q ∈ κ '' F.singular := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨e x, hx, (hE x).symm⟩
  have hp : ∀ q : Sbar, q ∈ (range ι)ᶜ → E q ∈ (range κ)ᶜ := by
    rintro q hq ⟨y, hy⟩
    exact hq ⟨e.symm y, E.injective (by rw [hE, e.apply_symm_apply, hy])⟩
  let F' : TransverseMeasuredFoliations ι :=
    { t2Space := have := F.t2Space; E.symm.t2Space
      isOpenEmbedding := hι.2.1
      finite_punctures := hι.2.2.1
      singular := e ⁻¹' F.singular
      charts := e.toOpenPartialHomeomorph.trans '' F.charts
      finite_singular := F.finite_singular.preimage e.injective.injOn
      disjoint_singular := by
        rintro _ ⟨a, ha, rfl⟩
        exact disjoint_left.2 fun x hx hx' =>
          disjoint_left.1 (F.disjoint_singular a ha) (by simpa using hx) hx'
      exists_chart := fun x hx => by
        obtain ⟨a, ha, hxa⟩ := F.exists_chart (e x) hx
        exact ⟨_, mem_image_of_mem _ ha, by simpa using hxa⟩
      compatible := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ x hx
        obtain ⟨σ, c, h⟩ := F.compatible a ha b hb (e x) (by simpa using hx)
        exact ⟨σ, c, (e.continuous.continuousAt.eventually h).mono fun w hw => by simpa using hw⟩
      prongs := fun q hq => by
        obtain ⟨p, h, h1, h3, hq, h0, hev⟩ := F.prongs (E q) (hq.imp (hs q) (hp q))
        refine ⟨p, E.toOpenPartialHomeomorph.trans h, h1, fun hq' => h3 (hs q hq'),
          by simpa using hq, by simpa using h0, ?_⟩
        rintro _ ⟨a, ha, rfl⟩ x hx hxh
        obtain ⟨c, hc⟩ := hev a ha (e x) (by simpa using hx) (by simpa [hE] using hxh)
        exact ⟨c, (e.continuous.continuousAt.eventually hc).mono fun w hw => by
          simpa [hE] using hw⟩ }
  refine ⟨⟨g, n, hι⟩, c, F', hc, ?_, ?_⟩
  · show (fun x => e.symm (θ (e x))) '' (e ⁻¹' F.singular) = e ⁻¹' F.singular
    rw [← e.image_symm]
    conv_rhs => rw [← h1]
    simp only [image_image, e.apply_symm_apply]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ x hx hx'
    obtain ⟨σ, τ, r, s, hev⟩ := h2 a ha b hb (e x) (by simpa using hx)
      (by simpa [conjHomeo_apply] using hx')
    exact ⟨σ, τ, r, s, (e.continuous.continuousAt.eventually hev).mono fun w hw => by
      simpa [conjHomeo_apply] using hw⟩

end Transport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace H S]
  [IsManifold I ∞ S] [BoundarylessManifold I S] {o : Manifold.Orientation I S}
  {ι : S → Sbar} {g n : ℕ}

/-- **Homotopically aperiodic means pseudo-Anosov, by measured foliations.**  On a surface with
punctures, of negative Euler characteristic, an orientation-preserving diffeomorphism is
homotopically aperiodic exactly when it is isotopic to a pseudo-Anosov homeomorphism. -/
theorem isHomotopicallyAperiodic_iff_exists_isPseudoAnosovMap (hS : IsPuncturedSurface ι g n)
    (hn : 0 < n) (hgn : 2 < 2 * g + n) (ψ : diffeoGroup o (∅ : Set S)) :
    (ψ : S ≃ₜ S).IsHomotopicallyAperiodic ↔
      ∃ θ : S ≃ₜ S, (ψ : S ≃ₜ S).IsotopicB θ ∧ IsPseudoAnosovMap ι θ := by
  obtain ⟨-, U, Φ, -, -, hΦ⟩ := hS.isOfType.exists_diffeomorph_opens_standard o
  obtain ⟨E⟩ : Nonempty (Sbar ≃ₜ standard g) := by
    obtain ⟨D, P, -, -, -, hP, ⟨f⟩⟩ := hS.1
    obtain rfl := Finset.card_eq_zero.1 hP
    exact ⟨f.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))⟩
  have := (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))).compactSpace
  let e : S ≃ₜ U := Φ.toHomeomorph
  let κ : U → standard g := E ∘ ι ∘ e.symm
  have hκ : IsPuncturedSurface κ g n :=
    isPuncturedSurface_of_homeomorph hS e.symm E.symm fun x => E.symm_apply_apply _
  let ψU := diffeoGroupCongr Φ hΦ ψ
  have hψ : conjHomeo e (ψU : U ≃ₜ U) = ψ := Homeomorph.ext fun x => by
    simp [ψU, e, conjHomeo_apply, diffeoGroupCongr_apply]
  have hap : (ψU : U ≃ₜ U).IsHomotopicallyAperiodic ↔ (ψ : S ≃ₜ S).IsHomotopicallyAperiodic :=
    Homeomorph.isHomotopicallyAperiodic_conjHomeo_iff e.symm (ψ : S ≃ₜ S)
  constructor
  · intro h
    obtain ⟨-, -, -, hred, hper⟩ :=
      hκ.isPseudoAnosov_of_isHomotopicallyAperiodic hn hgn ψU (hap.2 h)
    rcases isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass_proved _ κ g n hκ
      (toHomeoMod _ (QuotientGroup.mk ψU)) with h | h | ⟨-, θ, hθ, hpA⟩
    · exact absurd (hκ.isPeriodic_of_isPeriodicClass hgn ψU h) hper
    · exact absurd (isReducible_of_isReducibleClass _ ψU h) hred
    rw [toHomeoMod_mk] at hθ
    refine ⟨conjHomeo e θ.1, ?_, isPseudoAnosovMap_conjHomeo e E (fun x => ?_) hpA⟩
    · rw [← hψ]
      obtain ⟨F⟩ := (HomeoMod.mk_eq_mk_iff.1 hθ).symm
      have h : (ψU : U ≃ₜ U).IsotopicB θ :=
        ⟨⟨F.toHomotopy, fun t => (F.prop t).elim fun k hk =>
          (congrArg (fun f : C(U, U) => IsHomeomorph f) hk.2).mp k.isHomeomorph⟩⟩
      exact ((Homeomorph.IsotopicB.refl e).trans_homeomorph h).trans_homeomorph (.refl e.symm)
    · simp [κ]
  · rintro ⟨θ, hθ, hpA⟩
    obtain ⟨-, c, F, hc, hF⟩ := isPseudoAnosovMap_conjHomeo (ι := κ) e.symm E.symm
      (fun x => E.symm_apply_apply _) hpA
    have h := hκ.isHomotopicallyAperiodic_of_isStretchedBy hgn hc hF
    rw [Homeomorph.isHomotopicallyAperiodic_conjHomeo_iff] at h
    exact (Homeomorph.isHomotopicallyAperiodic_congr hθ.homotopic).2 h

end MixedLemmas
