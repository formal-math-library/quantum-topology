/-
The lift of twists along a multicurve and the ends of crossing lines.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandCover
import Canon.Surface.ConjugacyProblem.Proofs.Twist.DehnTwist
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Isotopic

/-!
# The lift of twists along a multicurve

Let the twists along disjoint bands be lifted so that they translate along a line `L` over one of
the cores.  Beside `L` the lift is joined off all lines over cores to a power of the translation
of `L` on one side and to the identity on the other.  So the end of a line across `L` and its
image are beyond one line over a core which is disjoint from `L`, after this translation.

## Main results

* `NormalSurfaces.Conjugacy.Line.eq_of_lift_zero`: lines through one point.
* `NormalSurfaces.Conjugacy.exists_bandLift`: lifts of bands and their lines.
* `NormalSurfaces.Conjugacy.eventually_beyond`: images of ends beyond a line.
* `NormalSurfaces.Conjugacy.exists_trackEnd`: the translation beside the twist.
* `NormalSurfaces.Conjugacy.exists_twistLift`: the lift and the lines between.
-/

noncomputable section

open Set Function Filter Topology Canon Surface
open scoped Manifold ContDiff Pointwise unitInterval

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {E : Type} [TopologicalSpace E] {p : E → F}

/-- Images of ends beyond a line are beyond the image line. -/
theorem eventually_beyond {A A' : C(ℝ, E)} {τ τ' : E → Bool} (hτ : IsSide p A τ)
    (hτ' : IsSide p A' τ') (Θ : E ≃ₜ E)
    (θ : Canon.deckTransformations p ≃* Canon.deckTransformations p)
    (hθ : ∀ (g : Canon.deckTransformations p) u, Θ (g • u) = θ g • Θ u)
    (hA : Θ '' range A = range A') {u₀ : E} (hu₀ : u₀ ∉ range A) {g : Canon.deckTransformations p}
    (hg : ∀ u, ∀ᶠ k : ℕ in atTop, g ^ k • u ∉ range A ∧ τ (g ^ k • u) = !τ u₀) (v : E) :
    ∀ᶠ k : ℕ in atTop, θ g ^ k • v ∉ range A' ∧ τ' (θ g ^ k • v) = !τ' (Θ u₀) := by
  filter_upwards [hg (Θ.symm v)] with k hk
  have heq : θ g ^ k • v = Θ (g ^ k • Θ.symm v) := by
    rw [hθ, map_pow, Θ.apply_symm_apply]
  have hoff : ∀ u, u ∉ range A → Θ u ∉ range A' := fun u hu h =>
    hu (Θ.injective.mem_set_image.1 (hA ▸ h))
  rw [heq]
  refine ⟨hoff _ hk.1, Bool.eq_not.2 fun hsame => ?_⟩
  obtain ⟨α, hα⟩ := hτ'.joinedIn (hoff _ hk.1) (hoff _ hu₀) hsame
  have hdis : Disjoint (range fun t => Θ.symm (α t)) (range A) :=
    disjoint_left.2 fun z ⟨t, ht⟩ hz => hα t (hA ▸ ⟨z, hz, ht ▸ Θ.apply_symm_apply _⟩)
  have := hτ.const (isPreconnected_range (Θ.symm.continuous.comp α.continuous)) hdis
    (u := g ^ k • Θ.symm v) (v := u₀) ⟨0, by simp⟩ ⟨1, by simp⟩
  rw [hk.2] at this
  simp at this

/-- The first positive time in a closed set of times which avoids a right neighbourhood of
zero. -/
theorem exists_first_meeting {S : Set ℝ} (hS : IsClosed S) (h1 : (1 : ℝ) ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hoff : ∀ s ∈ Ioo 0 δ, s ∉ S) : ∃ β, 0 < β ∧ β ∈ S ∧ ∀ s ∈ Ioo 0 β, s ∉ S := by
  set β := sInf (S ∩ Icc (min (δ / 2) 1) 1)
  obtain ⟨hβS, hβ⟩ := ((isCompact_Icc).inter_left hS).sInf_mem
    ⟨(1 : ℝ), h1, min_le_right _ _, le_rfl⟩
  refine ⟨β, (lt_min (by linarith) one_pos).trans_le hβ.1, hβS, fun s hs hsS => ?_⟩
  by_cases hsmall : s < min (δ / 2) 1
  · exact hoff s ⟨hs.1, by linarith [min_le_left (δ / 2) 1]⟩ hsS
  · exact (not_le.2 hs.2) (csInf_le ⟨min (δ / 2) 1, fun z hz => hz.2.1⟩
      ⟨hsS, not_lt.1 hsmall, hs.2.le.trans hβ.2⟩)

variable {ι : Type*} {e : ι → ℝ × ℝ → F} [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

/-- **A lift of a band and the line over its core.** -/
theorem exists_bandLift (hp : IsCoveringMap p) (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (i : ι)
    {u : E} {a : ℝ} (hu : e i (a, 0) = p u) :
    ∃ (B : C(ℝ × ℝ, E)) (D : Line p), D.curve = (he i).parallel 0 ∧ B (a, 0) = u ∧
      (∀ q, p (B q) = e i q) ∧ (∀ q, D.elt • B q = B (q + (1, 0))) ∧
      ∀ t, D.lift t = B (t, 0) := by
  obtain ⟨B, ⟨hB0, hB⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨e i, (he i).contMDiff.continuous⟩ (a, 0) u hu.symm
  have hBp : ∀ q, p (B q) = e i q := congrFun hB
  obtain ⟨δ, hδ⟩ := (he i).exists_deck hp B hBp
  exact ⟨B, ⟨(he i).parallel 0, B.comp ⟨fun t => (t, 0), by fun_prop⟩, δ,
    fun t => hBp (t, 0), fun t => by
      show B (t + 1, 0) = δ • B (t, 0)
      rw [hδ, Prod.mk_add_mk, add_zero]⟩, rfl, hB0, hBp, hδ, fun t => rfl⟩

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A side of a line is constant on each half of a lifted band about it. -/
theorem IsSide.apply_bandLift_eq {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {B : C(ℝ × ℝ, E)}
    (hB : ∀ q, p (B q) = e q) {A : C(ℝ, E)} {τ : E → Bool} (hτ : IsSide p A τ)
    (hA : ∀ t, A t = B (t, 0)) {q r : ℝ × ℝ} (hqr : 0 < q.2 * r.2) : τ (B q) = τ (B r) := by
  have hpre : IsPreconnected {w : ℝ × ℝ | 0 < w.2 * r.2} := by
    refine Convex.isPreconnected ?_
    exact convex_halfSpace_gt (f := fun w : ℝ × ℝ => w.2 * r.2)
      ⟨fun x y => add_mul _ _ _, fun c x => mul_assoc _ _ _⟩ 0
  refine hτ.const (hpre.image B B.continuous.continuousOn) (disjoint_left.2 ?_)
    ⟨q, hqr, rfl⟩ ⟨r, mul_self_pos.2 fun h => hqr.ne' (mul_eq_zero_of_right _ h), rfl⟩
  rintro _ ⟨w, hw, rfl⟩ ⟨t, ht⟩
  rw [hA] at ht
  have h2 : w.2 = 0 := (he.injective_mod (t, 0) w (by rw [← hB, ht, hB])).1.symm
  simp [h2] at hw

omit [LocallyPathConnectedSpace E] in
/-- A line is determined by its curve and its first point. -/
theorem Line.eq_of_lift_zero (hp : IsCoveringMap p) {L L' : Line p} (hc : L.curve = L'.curve)
    (h : L.lift 0 = L'.lift 0) : L = L' :=
  Line.ext_lift hp hc (ContinuousMap.ext (congrFun (hp.eq_of_comp_eq L.lift.continuous
    L'.lift.continuous (funext fun t => by
      show p (L.lift t) = p (L'.lift t)
      rw [L.proj, L'.proj, hc]) 0 h)))

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] [Finite ι]

omit [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] in
/-- **The end of the track** of a lifted twist on a connected family of points off the cores: a
translation, joined to the twist off all lines over cores, which the bands read. -/
theorem exists_trackEnd (hp : IsCoveringMap p) (hps : Surjective p)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hdis : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) (n : ι → ℤ)
    {Φ : F ≃ₜ F} (hband : ∀ i q, Φ (e i q) = e i (Band.shear (n i) q))
    (hout : ∀ x, (∀ i, x ∉ range (e i)) → Φ x = x) {Ψ : E ≃ₜ E}
    (hΨp : ∀ u, p (Ψ u) = Φ (p u)) {T : Set ℝ} [Nonempty T] [PreconnectedSpace T] (γ : C(T, E))
    (hcores : ∀ s i t, e i (t, 0) ≠ p (γ s)) :
    ∃ h : Canon.deckTransformations p,
      (∀ s, ∃ α : Path (Ψ (γ s)) (h • γ s), ∀ u i t, e i (t, 0) ≠ p (α u)) ∧
      ∀ (i : ι) (B : C(ℝ × ℝ, E)) (δ k : Canon.deckTransformations p),
        (∀ q, p (B q) = e i q) → (∀ q, δ • B q = B (q + (1, 0))) →
        (∀ q, Ψ (B q) = k • B (Band.shear (n i) q)) → ∀ s q, B q = γ s →
        h = k * δ ^ (if 0 < q.2 then n i else 0) := by
  obtain ⟨H, hHc, hH0, hH1, hHband, hHoff⟩ :=
    exists_twistTrack he hdis n (Φ := Φ) hband hout
  let K : C(I × T, F) := ⟨fun w => H (w.1, p (γ w.2)),
    hHc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (hp.continuous.comp (γ.continuous.comp continuous_snd)))
      fun w => ⟨trivial, hcores w.2⟩⟩
  let Γ := hp.liftHomotopy K ⟨fun s => Ψ (γ s), by fun_prop⟩ fun s => by
    show H (0, p (γ s)) = p (Ψ (γ s))
    rw [hH0, hΨp]
  have hΓ : ∀ u s, p (Γ (u, s)) = H ((u : ℝ), p (γ s)) := fun u s =>
    congrFun (hp.liftHomotopy_lifts K _ _) (u, s)
  have hΓ0 : ∀ s, Γ (0, s) = Ψ (γ s) := fun s => hp.liftHomotopy_zero K _ _ s
  obtain ⟨s₁⟩ := (inferInstance : Nonempty T)
  obtain ⟨h, hh⟩ := (isQuotientCoveringMap_deckTransformations hp hps).apply_eq_iff_mem_orbit.1
    (show p (Γ (1, s₁)) = p (γ s₁) by rw [hΓ, Icc.coe_one, hH1 _ (hcores s₁)])
  have hend : ∀ s, Γ (1, s) = h • γ s := congrFun (hp.eq_of_comp_eq
    (g₁ := fun s => Γ (1, s)) (g₂ := fun s => h • γ s) (by fun_prop)
    (h.1.continuous.comp γ.continuous) (funext fun s => by
      show p (Γ (1, s)) = p (h • γ s)
      rw [hΓ, Icc.coe_one, hH1 _ (hcores s), show p (h • γ s) = p (γ s) from h.2 _]) s₁ hh.symm)
  refine ⟨h, fun s => ⟨⟨⟨fun u => Γ (u, s), by fun_prop⟩, hΓ0 s, hend s⟩, fun u i t e0 => ?_⟩, ?_⟩
  · exact hHoff u _ (hcores s) i t (e0.trans (hΓ u s))
  -- read in a band
  intro i B δ k hB hδ hk s q hq
  have hne : q.2 ≠ 0 := fun e0 => hcores s i q.1 (by
    rw [← hq, hB]
    exact congrArg (e i) (Prod.ext rfl e0.symm))
  have hA : Continuous fun u : I => twistAmount u q.2 :=
    continuous_iff_continuousAt.2 fun u => ContinuousAt.comp
      (g := fun r : ℝ × ℝ => twistAmount r.1 r.2) (f := fun u : I => ((u : ℝ), q.2))
      (continuousAt_twistAmount hne) (by fun_prop)
  have hline := congrFun (hp.eq_of_comp_eq (g₁ := fun u : I => Γ (u, s))
    (g₂ := fun u : I => k • B (q.1 + n i * twistAmount u q.2, q.2)) (by fun_prop)
    (k.1.continuous.comp (B.continuous.comp (by fun_prop)))
    (funext fun u => by
      show p (Γ (u, s)) = p (k • B (q.1 + n i * twistAmount u q.2, q.2))
      rw [hΓ, ← hq, hB, hHband,
        show p (k • B (q.1 + n i * twistAmount u q.2, q.2)) = p (B _) from k.2 _, hB]) 0
    (by
      show Γ (0, s) = _
      rw [hΓ0, ← hq, hk, Band.shear, twistAmount]
      simp)) 1
  refine eq_of_smul_eq_smul hp (e := γ s) ?_
  rw [← hend, hline, mul_smul, ← hq, IsAnnularBand.zpow_deck_smul B hδ, twistAmount]
  refine congrArg (k • B ·) (Prod.ext ?_ (add_zero _).symm)
  by_cases hq2 : 0 < q.2 <;> simp [hq2]

omit [Finite ι] in
/-- The sides of the lines across `X`, read along `X` in the direction of one of its ends. -/
theorem Line.exists_ends_from (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p)
    (hps : Surjective p) (X : Line p) (a : ℝ) {g : Canon.deckTransformations p}
    (hg : g = X.elt ∨ g = X.elt⁻¹) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ (D : Line p) (τ₁ : E → Bool),
      InPosition D X → IsSide p D.lift τ₁ → ∀ c, X.lift (a + ε * c) ∈ D.range → ∃ b₁,
        (∀ s, s < c → X.lift (a + ε * s) ∉ D.range ∧ τ₁ (X.lift (a + ε * s)) = !b₁) ∧
        (∀ s, c < s → X.lift (a + ε * s) ∉ D.range ∧ τ₁ (X.lift (a + ε * s)) = b₁) ∧
        ∀ u, ∀ᶠ k : ℕ in atTop, g ^ k • u ∉ D.range ∧ τ₁ (g ^ k • u) = b₁ := by
  rcases hg with rfl | rfl
  · refine ⟨1, .inl rfl, fun D τ₁ hpos hτ₁ c hc => ?_⟩
    obtain ⟨b₁, h₁, h₂, h₃, -⟩ := hpos.exists_eventually o hp hps hτ₁ hc
    exact ⟨b₁, fun s hs => h₂ _ (by linarith), fun s hs => h₁ _ (by linarith), h₃⟩
  · refine ⟨-1, .inr rfl, fun D τ₁ hpos hτ₁ c hc => ?_⟩
    obtain ⟨b₁, h₁, h₂, -, h₄⟩ := hpos.exists_eventually o hp hps hτ₁ hc
    exact ⟨!b₁, fun s hs => by simpa using h₁ _ (by linarith), fun s hs => h₂ _ (by linarith),
      h₄⟩

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [T2Space F] [IsManifold (𝓡 2) ∞ F]
  [ConnectedSpace F] [Finite ι] in
/-- A path crossing the line of a lifted band at time zero is, shortly before and after, off all
lines over cores, and shortly after it is in the half of the band on its side. -/
theorem exists_bandMeeting (hp : IsCoveringMap p) (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hdis : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) {i₀ : ι} {B : C(ℝ × ℝ, E)}
    (hBp : ∀ q, p (B q) = e i₀ q) {L : Line p} (hLB : ∀ t, L.lift t = B (t, 0)) {τ : E → Bool}
    (hτ : IsSide p L.lift τ) {γ : C(ℝ, E)} (h0 : γ 0 ∈ L.range) {b : Bool}
    (hbef : ∀ s, s < 0 → γ s ∉ L.range ∧ τ (γ s) = !b)
    (haft : ∀ s, 0 < s → γ s ∉ L.range ∧ τ (γ s) = b) :
    ∃ δ, 0 < δ ∧ (∀ s, |s| < δ → s ≠ 0 → ∀ i t, e i (t, 0) ≠ p (γ s)) ∧
      ∀ s ∈ Ioo 0 δ, ∃ q : ℝ × ℝ, B q = γ s ∧ (0 < q.2 ↔ b = τ (B (0, 1 / 2))) := by
  -- near the meeting it is in the band, on the two halves
  have hnear0 : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ range B := γ.continuous.continuousAt.eventually
    (((he i₀).isOpenMap_lift hp B hBp).isOpen_range.mem_nhds (by
      obtain ⟨t, ht⟩ := h0
      exact ⟨(t, 0), by rw [← hLB, ht]⟩))
  have hheight : ∀ q : ℝ × ℝ, (∃ i t, e i (t, 0) = e i₀ q) → B q ∈ L.range :=
      fun q ⟨i, t, ht⟩ => by
    obtain rfl : i = i₀ := by
      by_contra hne
      exact disjoint_left.1 (hdis hne) (mem_range_self (t, 0)) (ht ▸ mem_range_self q)
    have h0 : q = (q.1, 0) := Prod.ext rfl ((he i).injective_mod _ _ ht).1.symm
    exact ⟨q.1, by rw [hLB, ← h0]⟩
  have hhalf := fun q r => hτ.apply_bandLift_eq (he i₀) hBp hLB (q := q) (r := r)
  have hup : ∀ q : ℝ × ℝ, 0 < q.2 → τ (B q) = τ (B (0, 1 / 2)) := fun q hq =>
    hhalf q _ (mul_pos hq (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear0
  have hpos : ∀ s, |s| < δ → s ≠ 0 → ∀ i t, e i (t, 0) ≠ p (γ s) := fun s hs hs0 i t ht => by
    obtain ⟨q, hq⟩ := hball (y := s) (by simpa using hs)
    have hmem : γ s ∈ L.range := by
      rw [← hq]
      refine hheight q ?_
      exact ⟨i, t, by rw [ht, ← hq, hBp]⟩
    rcases lt_or_gt_of_ne hs0 with h | h
    exacts [(hbef s h).1 hmem, (haft s h).1 hmem]
  refine ⟨δ, hδ, hpos, fun s hs => ?_⟩
  obtain ⟨q₀, hq₀⟩ := hball (y := s) (by simpa [abs_of_pos hs.1] using hs.2)
  refine ⟨q₀, hq₀, ?_⟩
  have hb' := (haft s hs.1).2
  rw [← hq₀] at hb'
  have hq0 : q₀.2 ≠ 0 := fun e0 =>
    hpos s (by rw [abs_of_pos hs.1]; exact hs.2) hs.1.ne' i₀ q₀.1 (by
      rw [← hq₀, hBp]
      exact congrArg (e i₀) (Prod.ext rfl e0.symm))
  rcases hq0.lt_or_gt with hneg | hp0
  · refine iff_of_false hneg.not_gt fun hbup => ?_
    have hsmall : |-(δ / 2)| < δ := by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith
    obtain ⟨q, hq⟩ := hball (y := -(δ / 2)) (by rwa [Real.dist_eq, sub_zero])
    have hb'' := (hbef (-(δ / 2)) (by linarith)).2
    rw [← hq] at hb''
    rcases lt_trichotomy q.2 0 with h1 | h1 | h1
    · rw [hhalf q q₀ (mul_pos_of_neg_of_neg h1 hneg), hb'] at hb''
      simp at hb''
    · refine hpos (-(δ / 2)) hsmall (by linarith) i₀ q.1 ?_
      rw [← hq, hBp]
      exact congrArg (e i₀) (Prod.ext rfl h1.symm)
    · rw [hup q h1, ← hbup] at hb''
      simp at hb''
  · exact iff_of_true hp0 (hb'.symm.trans (hup q₀ hp0))

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [T2Space F] [IsManifold (𝓡 2) ∞ F]
  [ConnectedSpace F] [Finite ι] in
/-- A lift of twists carries the line of a lifted band to the translated line. -/
theorem image_range_of_shear (n : ℤ) {Ψ : E ≃ₜ E} {B : C(ℝ × ℝ, E)} {D : Line p}
    (hDB : ∀ t, D.lift t = B (t, 0)) {k : Canon.deckTransformations p}
    (hk : ∀ q, Ψ (B q) = k • B (Band.shear n q)) : Ψ '' D.range = k • D.range := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [hDB, hk, Band.shear, ← hDB]
    exact smul_mem_smul_set (mem_range_self _)
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨D.lift (t - n * Band.step 0), mem_range_self _, by
      rw [hDB, hk, Band.shear, sub_add_cancel, ← hDB]⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
  [ConnectedSpace F] [Finite ι] in
/-- A lift of twists shears each lifted band, up to a translation. -/
theorem exists_smul_shear (hp : IsCoveringMap p) (hps : Surjective p) (n : ι → ℤ) {Φ : F → F}
    (hband : ∀ i q, Φ (e i q) = e i (Band.shear (n i) q)) {Ψ : E ≃ₜ E}
    (hΨp : ∀ u, p (Ψ u) = Φ (p u)) (i : ι) (B : C(ℝ × ℝ, E)) (hBp : ∀ q, p (B q) = e i q) :
    ∃ k : Canon.deckTransformations p, ∀ q, Ψ (B q) = k • B (Band.shear (n i) q) := by
  obtain ⟨k, hk⟩ := (isQuotientCoveringMap_deckTransformations hp hps).apply_eq_iff_mem_orbit.1
    (show p (Ψ (B (0, 0))) = p (B (Band.shear (n i) (0, 0))) by rw [hΨp, hBp, hBp, hband])
  exact ⟨k, congrFun (hp.eq_of_comp_eq (Ψ.continuous.comp B.continuous)
    (k.1.continuous.comp (B.continuous.comp (Band.contDiff_shear _).continuous))
    (funext fun q => by
      show p (Ψ (B q)) = p (k • B (Band.shear (n i) q))
      rw [hΨp, hBp, hband, show p (k • B (Band.shear (n i) q)) = p (B _) from k.2 _, hBp])
    (0, 0) hk.symm)⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] [ConnectedSpace F] [Finite ι] in
/-- **A lift of twists along a line** over a core shears its band and keeps the line. -/
theorem exists_normalisedLift (hp : IsCoveringMap p) (hps : Surjective p) (n : ι → ℤ)
    (Φ : F ≃ₜ F) (hband : ∀ i q, Φ (e i q) = e i (Band.shear (n i) q)) {L : Line p} {i₀ : ι}
    (B : C(ℝ × ℝ, E)) (hBp : ∀ q, p (B q) = e i₀ q) (hBδ : ∀ q, L.elt • B q = B (q + (1, 0)))
    (hLB : ∀ t, L.lift t = B (t, 0)) :
    ∃ (Ψ : E ≃ₜ E) (θ : Canon.deckTransformations p ≃* Canon.deckTransformations p),
      (∀ u, p (Ψ u) = Φ (p u)) ∧ (∀ (g : Canon.deckTransformations p) u, Ψ (g • u) = θ g • Ψ u) ∧
      (∀ q, Ψ (B q) = B (Band.shear (n i₀) q)) ∧ θ L.elt = L.elt ∧ Ψ '' L.range = L.range := by
  obtain ⟨Φ₀, θ₀, hΦ₀, hθ₀⟩ :=
    (isQuotientCoveringMap_deckTransformations hp hps).exists_lift_homeomorph Φ
  obtain ⟨d, hd⟩ := (isQuotientCoveringMap_deckTransformations hp hps).apply_eq_iff_mem_orbit.1
    (show p (B (Band.shear (n i₀) (0, 0))) = p (Φ₀ (B (0, 0))) by
      rw [hBp, hΦ₀, hBp, hband])
  let Ψ : E ≃ₜ E := Φ₀.trans d.1
  let θ : Canon.deckTransformations p ≃* Canon.deckTransformations p := θ₀.trans (MulAut.conj d)
  have hΨp : ∀ u, p (Ψ u) = Φ (p u) := fun u => (d.2 _).trans (hΦ₀ u)
  have hθ : ∀ (g : Canon.deckTransformations p) u, Ψ (g • u) = θ g • Ψ u := fun g u => by
    show d • Φ₀ (g • u) = (d * θ₀ g * d⁻¹) • d • Φ₀ u
    rw [hθ₀, mul_smul, mul_smul, inv_smul_smul]
  have hshear : Continuous (Band.shear (n i₀)) := (Band.contDiff_shear _).continuous
  have hΨB : ∀ q, Ψ (B q) = B (Band.shear (n i₀) q) := congrFun (hp.eq_of_comp_eq
    (Ψ.continuous.comp B.continuous) (B.continuous.comp hshear)
    (funext fun q => by
      show p (Ψ (B q)) = p (B (Band.shear (n i₀) q))
      rw [hΨp, hBp, hBp, hband]) (0, 0) hd)
  have hθL : θ L.elt = L.elt := eq_of_smul_eq_smul hp (e := Ψ (B (0, 0))) (by
    rw [← hθ, hBδ, hΨB, hΨB, hBδ]
    simp [Band.shear, add_comm])
  refine ⟨Ψ, θ, hΨp, hθ, hΨB, hθL, ?_⟩
  rw [image_range_of_shear (n i₀) hLB (k := 1) fun q => by rw [one_smul, hΨB], one_smul]

omit [ConnectedSpace F] [Finite ι] in
/-- **Ends beyond the next line.**  The end of a path from `L` which is off all lines over cores
until it meets `D`, and the image of this end, are beyond `h • D`. -/
theorem ends_beyond_of_segment (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p)
    {Ψ : E ≃ₜ E} {θ : Canon.deckTransformations p ≃* Canon.deckTransformations p}
    (hθ : ∀ (g : Canon.deckTransformations p) u, Ψ (g • u) = θ g • Ψ u)
    {L D : Line p} {j : ι} (hD : ∀ t, D.curve t = e j (t, 0)) (hDL : Disjoint D.range L.range)
    {h : Canon.deckTransformations p} (hhL : h • L.range = L.range)
    (hΨD : Ψ '' D.range = h • D.range) {γ : C(ℝ, E)} (h0 : γ 0 ∈ L.range) {β : ℝ} (hβ0 : 0 < β)
    {g : Canon.deckTransformations p}
    (hends : ∀ τD, IsSide p D.lift τD → ∃ bD,
      (∀ s, s < β → γ s ∉ D.range ∧ τD (γ s) = !bD) ∧
      ∀ u, ∀ᶠ k : ℕ in atTop, g ^ k • u ∉ D.range ∧ τD (g ^ k • u) = bD)
    (htrack : ∀ s : Ioo 0 β, ∃ α : Path (Ψ (γ s)) (h • γ s), ∀ u i t, e i (t, 0) ≠ p (α u))
    {τ' : E → Bool} (hτ' : IsSide p (h • D).lift τ') {v : E} (hv : v ∈ L.range) :
    (∀ w, ∀ᶠ k : ℕ in atTop, θ g ^ k • w ∉ (h • D).range ∧ τ' (θ g ^ k • w) = !τ' v) ∧
      ∀ w, ∀ᶠ k : ℕ in atTop,
        (h * g * h⁻¹) ^ k • w ∉ (h • D).range ∧ τ' ((h * g * h⁻¹) ^ k • w) = !τ' v := by
  obtain ⟨s₁⟩ : Nonempty (Ioo 0 β) := ⟨⟨β / 2, by linarith, by linarith⟩⟩
  obtain ⟨τD, hτD⟩ := exists_isSide o hp D
  obtain ⟨bD, hbefD, hevD⟩ := hends τD hτD
  -- a point before the meeting, its translate and its image
  have hv' : h⁻¹ • v ∈ L.range := by
    rw [← smul_mem_smul_set_iff (a := h), smul_inv_smul, hhL]
    exact hv
  have hsame : ∀ s : Ioo 0 β, τ' (h • γ s) = τ' v := fun s => by
    obtain ⟨t, ht⟩ := hv'
    have hconn : IsPreconnected ((fun u => h • u) '' (γ '' Ico 0 β ∪ L.range)) := by
      refine (IsPreconnected.union (s := γ '' Ico 0 β) (γ 0) ⟨0, ⟨le_rfl, hβ0⟩, rfl⟩
        h0
        (isPreconnected_Ico.image γ γ.continuous.continuousOn)
        (isPreconnected_range L.lift.continuous)).image _ h.1.continuous.continuousOn
    refine hτ'.const hconn ?_ ⟨_, .inl ⟨s, ⟨s.2.1.le, s.2.2⟩, rfl⟩, rfl⟩
      ⟨h⁻¹ • v, .inr ⟨t, ht⟩, smul_inv_smul h v⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ hmem
    have hu' : u ∈ D.range :=
      smul_mem_smul_set_iff.1 (show h • u ∈ h • D.range by rwa [← Line.smul_range])
    rcases hu with ⟨r, hr, rfl⟩ | hu
    · exact (hbefD r hr.2).1 hu'
    · exact disjoint_left.1 hDL hu' hu
  have hu₀ : γ s₁ ∉ D.range := (hbefD s₁ s₁.2.2).1
  have hbD : τD (γ s₁) = !bD := (hbefD s₁ s₁.2.2).2
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have hjoin : τ' (Ψ (γ s₁)) = τ' (h • γ s₁) := by
      obtain ⟨α, hα⟩ := htrack s₁
      refine hτ'.const (isPreconnected_range α.continuous)
        (disjoint_left.2 ?_) ⟨0, α.source⟩ ⟨1, α.target⟩
      rintro _ ⟨u, rfl⟩ ⟨t, ht⟩
      change (h • D).lift t = α u at ht
      refine hα u j t ?_
      rw [← ht, (h • D).proj, Line.smul_curve, hD]
    rw [← hsame s₁, ← hjoin]
    exact eventually_beyond hτD hτ' Ψ θ hθ (by rw [hΨD, ← Line.smul_range]) hu₀
      (by simpa [hbD] using hevD) w
  · rw [← hsame s₁]
    exact eventually_beyond hτD hτ' h.1 (MulAut.conj h)
      (fun x u => by
        show h • x • u = (h * x * h⁻¹) • h • u
        rw [smul_smul, smul_smul, inv_mul_cancel_right])
      (Line.smul_range h D).symm hu₀ (by simpa [hbD] using hevD) w

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [IsManifold (𝓡 2) ∞ F]
  [ConnectedSpace F] in
/-- **The next meeting with a core** along a period of a closed curve from a core. -/
theorem exists_next_core (hp : IsCoveringMap p) (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) {γ : C(ℝ, E)}
    (h1 : ∃ i t, e i (t, 0) = p (γ 1)) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ s, |s| < δ → s ≠ 0 → ∀ i t, e i (t, 0) ≠ p (γ s)) :
    ∃ β, 0 < β ∧ (∃ j c, e j (c, 0) = p (γ β)) ∧ ∀ s ∈ Ioo 0 β, ∀ i t, e i (t, 0) ≠ p (γ s) := by
  let S : Set ℝ := {s | ∃ i t, e i (t, 0) = p (γ s)}
  have hS : IsClosed S := by
    have : S = (fun s => p (γ s)) ⁻¹' ⋃ i, ((he i).parallel 0).range := by
      ext s
      simp only [S, mem_ofPred_eq, mem_preimage, mem_iUnion]
      rfl
    rw [this]
    exact (isClosed_iUnion_of_finite fun i => ((he i).parallel 0).isCompact_range.isClosed).preimage
      (hp.continuous.comp γ.continuous)
  obtain ⟨β, hβ0, hβS, hJ⟩ := exists_first_meeting hS h1 hδ fun s hs ⟨i, t, h⟩ =>
    hpos s (by rw [abs_of_pos hs.1]; exact hs.2) hs.1.ne' i t h
  exact ⟨β, hβ0, hβS, fun s hs i t h => hJ s hs ⟨i, t, h⟩⟩

/-- **The lift of the twists and the lines between.**  The lift `Ψ` translates along `L`, and the
end of a line `X` across `L` and its image lie beyond one line over a core which is disjoint from
`L`, after translation of the first by `L.elt ^ n` on the side of the upper half of the band `B`. -/
theorem exists_twistLift (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p)
    (hps : Surjective p) (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hdis : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) (n : ι → ℤ)
    (Φ : F ≃ₜ F) (hband : ∀ i q, Φ (e i q) = e i (Band.shear (n i) q))
    (hout : ∀ x, (∀ i, x ∉ range (e i)) → Φ x = x) {L : Line p} {i₀ : ι}
    (hL : L.curve = (he i₀).parallel 0) {τ : E → Bool} (hτ : IsSide p L.lift τ)
    (B : C(ℝ × ℝ, E)) (hB0 : B (0, 0) = L.lift 0) (hBp : ∀ q, p (B q) = e i₀ q) :
    ∃ (Ψ : E ≃ₜ E) (θ : Canon.deckTransformations p ≃* Canon.deckTransformations p),
      (∀ u, p (Ψ u) = Φ (p u)) ∧ (∀ (g : Canon.deckTransformations p) u, Ψ (g • u) = θ g • Ψ u) ∧
      θ L.elt = L.elt ∧ Ψ '' L.range = L.range ∧
      ∀ X : Line p, (∀ (D : Line p) j, D.curve = (he j).parallel 0 → InPosition D X) →
        (L.range ∩ X.range).Nonempty →
        ∀ g : Canon.deckTransformations p, (g = X.elt ∨ g = X.elt⁻¹) →
        ∀ b, (∀ u, ∀ᶠ k : ℕ in atTop, g ^ k • u ∉ L.range ∧ τ (g ^ k • u) = b) →
        ∃ D : Line p, (∃ j, D.curve = (he j).parallel 0) ∧ Disjoint D.range L.range ∧
          ∀ τ', IsSide p D.lift τ' → ∀ v ∈ L.range,
            (∀ w, ∀ᶠ k : ℕ in atTop, θ g ^ k • w ∉ D.range ∧ τ' (θ g ^ k • w) = !τ' v) ∧
            ∀ w, ∀ᶠ k : ℕ in atTop,
              (L.elt ^ (if b = τ (B (0, 1 / 2)) then n i₀ else 0) * g *
                (L.elt ^ (if b = τ (B (0, 1 / 2)) then n i₀ else 0))⁻¹) ^ k • w ∉ D.range ∧
              τ' ((L.elt ^ (if b = τ (B (0, 1 / 2)) then n i₀ else 0) * g *
                (L.elt ^ (if b = τ (B (0, 1 / 2)) then n i₀ else 0))⁻¹) ^ k • w) = !τ' v := by
  classical
  -- the lifted band about the line and the lift of the twists
  obtain ⟨B₁, D₀, hD₀, hB₁, hB₁p, hBδ, hD₀B⟩ := exists_bandLift hp he i₀ (u := L.lift 0) (a := 0)
    (by rw [L.proj, hL]; rfl)
  obtain rfl : D₀ = L := Line.eq_of_lift_zero hp (hD₀.trans hL.symm) (by rw [hD₀B, hB₁])
  obtain rfl : B = B₁ := ContinuousMap.ext (congrFun (hp.eq_of_comp_eq B.continuous B₁.continuous
    (funext fun q => (hBp q).trans (hB₁p q).symm) (0, 0) (hB0.trans hB₁.symm)))
  obtain ⟨Ψ, θ, hΨp, hθ, hΨB, hθL, hΨL⟩ :=
    exists_normalisedLift hp hps n Φ hband B hBp hBδ hD₀B
  refine ⟨Ψ, θ, hΨp, hθ, hθL, hΨL, fun X hX hXL g hg b hb => ?_⟩
  obtain ⟨_, hzL, a, rfl⟩ := hXL
  -- the part of the line after the meeting in the direction of the end
  obtain ⟨ε, hε, hends⟩ := X.exists_ends_from o hp hps a hg
  let γ : C(ℝ, E) := ⟨fun s => X.lift (a + ε * s), by fun_prop⟩
  obtain ⟨bL, hbef, haft, hev⟩ := hends D₀ τ (hX _ _ hL) hτ 0 (by simpa using hzL)
  obtain rfl : b = bL := by
    obtain ⟨k, hk, hk'⟩ := ((hb (B (0, 0))).and (hev (B (0, 0)))).exists
    exact hk.2.symm.trans hk'.2
  -- near the meeting it is in the band, on the half of the side of the end
  obtain ⟨δ, hδ, hpos, hhalves⟩ := exists_bandMeeting hp he hdis hBp hD₀B hτ
    (γ := γ) (by simpa [γ] using hzL) hbef haft
  -- the first meeting with another line
  have h1S : ∃ i t, e i (t, 0) = p (γ 1) := by
    obtain ⟨t, ht⟩ := hzL
    refine ⟨i₀, t, ?_⟩
    show e i₀ (t, 0) = p (X.lift (a + ε * 1))
    rw [X.proj, ← hBp, ← hD₀B, ht, X.proj]
    rcases hε with rfl | rfl
    · rw [one_mul]
      exact (X.curve.periodic a).symm
    · rw [mul_one, ← sub_eq_add_neg]
      exact (X.curve.periodic.sub_eq a).symm
  obtain ⟨β, hβ0, ⟨j, c, hjc⟩, hJ⟩ := exists_next_core hp he h1S hδ hpos
  obtain ⟨B', D, hD, hB'0, hB'p, hB'δ, hDB'⟩ := exists_bandLift hp he j hjc
  have hDX : InPosition D X := hX D j hD
  have hβD : γ β ∈ D.range := ⟨c, (hDB' c).trans hB'0⟩
  -- the track of the segment
  have : Nonempty (Ioo 0 β) := ⟨⟨β / 2, by linarith, by linarith⟩⟩
  have : PreconnectedSpace (Ioo 0 β) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hcores : ∀ s : Ioo 0 β, ∀ i t, e i (t, 0) ≠ p (γ s) := fun s => hJ s s.2
  obtain ⟨h, htrack, hread⟩ := exists_trackEnd hp hps he hdis n hband hout hΨp
    (T := Ioo 0 β) ⟨fun s => γ s, by fun_prop⟩ hcores
  -- the translation beside the line
  obtain ⟨s₀, q₀, hq₀, hhalf₀⟩ : ∃ (s : Ioo 0 β) (q : ℝ × ℝ),
      B q = γ s ∧ (0 < q.2 ↔ b = τ (B (0, 1 / 2))) := by
    obtain ⟨s, hs, hsβ⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT hδ)).and
      (Ioo_mem_nhdsGT hβ0)).exists
    obtain ⟨q, hq⟩ := hhalves s hs
    exact ⟨⟨s, hsβ⟩, q, hq⟩
  have hh₀ : h = D₀.elt ^ (if b = τ (B (0, 1 / 2)) then n i₀ else 0) := by
    rw [hread i₀ B D₀.elt 1 hBp hBδ (fun q => by rw [one_smul, hΨB]) s₀ q₀ hq₀, one_mul]
    simp only [hhalf₀]
  -- the image of the other line
  obtain ⟨k, hΨB'⟩ := exists_smul_shear hp hps n hband hΨp j B' hB'p
  obtain ⟨s₂, q₂, hq₂⟩ : ∃ (s : Ioo 0 β) (q : ℝ × ℝ), B' q = γ s := by
    have hnear : ∀ᶠ s in 𝓝[<] β, γ s ∈ range B' := (γ.continuous.continuousAt.eventually
      (((he j).isOpenMap_lift hp B' hB'p).isOpen_range.mem_nhds ⟨_, hB'0⟩)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨s, ⟨q, hq⟩, hs⟩ := (hnear.and (Ioo_mem_nhdsLT hβ0)).exists
    exact ⟨⟨s, hs⟩, q, hq⟩
  have hhk := hread j B' D.elt k hB'p hB'δ hΨB' s₂ q₂ hq₂
  have hΨD : Ψ '' D.range = h • D.range := by
    rw [hhk, mul_smul, D.zpow_smul_range]
    exact image_range_of_shear (n j) hDB' hΨB'
  have hDL : Disjoint D.range D₀.range := by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨t, ht⟩ := hz
    obtain ⟨t', ht'⟩ := hz'
    have hij : j = i₀ := by
      by_contra hne
      refine disjoint_left.1 (hdis hne) (mem_range_self (t, 0)) ?_
      rw [← hB'p, ← hDB', ht, ← ht', hD₀B, hBp]
      exact mem_range_self _
    subst hij
    have := Line.range_eq_of_mem hp (hD.trans hL.symm) (u := z) ⟨t', ht'⟩ ⟨t, ht⟩
    exact (haft β hβ0).1 (this ▸ hβD)
  refine ⟨h • D, ⟨j, hD⟩, ?_, fun τ' hτ' v hv => ?_⟩
  · rw [Line.smul_range, hh₀]
    conv_rhs => rw [← D₀.zpow_smul_range (if b = τ (B (0, 1 / 2)) then n i₀ else 0)]
    exact hDL.image (MulAction.injective _).injOn (subset_univ _) (subset_univ _)
  have hhL : h • D₀.range = D₀.range := by rw [hh₀, D₀.zpow_smul_range]
  rw [← hh₀]
  exact ends_beyond_of_segment o hp hθ (j := j) (fun t => by rw [hD]; rfl) hDL hhL hΨD (γ := γ)
    (by simpa [γ] using hzL) hβ0
    (fun τD hτD => by
      obtain ⟨bD, hbefD, -, hevD⟩ := hends D τD hDX hτD β hβD
      exact ⟨bD, hbefD, hevD⟩)
    htrack hτ' hv

end NormalSurfaces.Conjugacy

end
