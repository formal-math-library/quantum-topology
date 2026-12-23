import Canon.Published3.HigherTeichmuller.CuspFlag
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem.Sanity
import Canon.Lemmas.FockGoncharov.GaugeSystem
import Canon.Lemmas.Links3.FockGoncharov.ExpCover

/-!
# Tests of the flags at the cusps

* Every cusp has exactly one flag, and the map from the cusps to the flags is equivariant.
* Isomorphic framed local systems and other base points give the same map up to the group.
* The flags at the corners of a triangle of an ideal triangulation are of this kind.
* The plane less `0`, covered by the exponential map: with trivial transport the flag at the cusp is
  that of the puncture, and with a shift as monodromy it is the line that the shift fixes.
-/

namespace Published3

open Filter FockGoncharov FockGoncharov.FramedLocalSystemSanity Topology
open scoped MatrixGroups

variable {K : Type*} [Field K] {m : ℕ} {M : Type*} [TopologicalSpace M] {P : Finset M}
  {E : Type*} [TopologicalSpace E] {L : FramedLocalSystem K m P} {p : C(E, ↥((P : Set M)ᶜ))}
  {e₀ : E} {c : Filter E} {F F' : Flag K m}

/-- A cusp has at most one flag. -/
theorem IsCuspFlag.unique [T2Space M] [PathConnectedSpace E] [NeBot c]
    (h : IsCuspFlag L p e₀ c F) (h' : IsCuspFlag L p e₀ c F') : F = F' := by
  obtain ⟨q, hq, h⟩ := h
  obtain ⟨q', hq', h'⟩ := h'
  obtain rfl : q = q' := Subtype.ext (tendsto_nhds_unique hq hq')
  obtain ⟨e, he, he'⟩ := (h.and h').exists
  exact (he (PathConnectedSpace.somePath e e₀)).symm.trans (he' _)

/-- Transport along the images of homotopic paths is the same. -/
theorem transport_map_congr {e e' : E} {γ δ : Path e e'} (h : γ.Homotopic δ) :
    transport L.localSystem (γ.map p.continuous) =
      transport L.localSystem (δ.map p.continuous) := by
  have h : (⟦γ.map p.continuous⟧ : Path.Homotopic.Quotient (p e) (p e')) =
      ⟦δ.map p.continuous⟧ := Quotient.sound (h.map p)
  show L.localSystem.map (FundamentalGroupoid.fromPath _) = L.localSystem.map _
  rw [h]

/-- In a simply connected space it depends on the ends only. -/
theorem transport_map_eq [SimplyConnectedSpace E] {e e' : E} (γ δ : Path e e') :
    transport L.localSystem (γ.map p.continuous) = transport L.localSystem (δ.map p.continuous) :=
  transport_map_congr (SimplyConnectedSpace.paths_homotopic γ δ)

/-- Every cusp of the universal cover, with arbitrarily small path-connected neighbourhoods, has a
flag. -/
theorem exists_isCuspFlag [SimplyConnectedSpace E] [NeBot c] (q : P)
    (hq : Tendsto (fun e => (p e : M)) c (𝓝 (q : M)))
    (hc : ∀ s ∈ c, ∃ t ∈ c, t ⊆ s ∧ IsPathConnected t) : ∃ F, IsCuspFlag L p e₀ c F := by
  obtain ⟨U, hU, hflat⟩ := L.flag_flat q
  obtain ⟨t, ht, hts, htc⟩ := hc _ (hq hU)
  obtain ⟨e₁, he₁, h1⟩ := htc
  let γ₁ : Path e₁ e₀ := PathConnectedSpace.somePath e₁ e₀
  refine ⟨transport L.localSystem (γ₁.map p.continuous) • L.flag q (p e₁), q, hq, ?_⟩
  filter_upwards [ht] with e he γ
  obtain ⟨δ, hδ⟩ := h1 he
  have h2 := hflat _ _ (δ.map p.continuous) fun s => hts (hδ s)
  rw [h2, smul_smul, transport_map_eq γ₁ (δ.trans γ), Path.map_trans, transport_trans]

/-- **The flags at the cusps are equivariant**: a deck transformation acts by the monodromy. -/
theorem IsCuspFlag.deck [SimplyConnectedSpace E] (h : IsCuspFlag L p e₀ c F) (g : E ≃ₜ E)
    (hg : ∀ e, p (g e) = p e) (δ : Path (g e₀) e₀) :
    IsCuspFlag L p e₀ (map g c) (L.monodromy (p e₀) (FundamentalGroup.fromPath
      ⟦(δ.map p.continuous).cast (hg e₀).symm rfl⟧) • F) := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, tendsto_map'_iff.2 (hq.congr fun e => (congrArg Subtype.val (hg e)).symm),
    eventually_map.2 (h.mono fun e he γ => ?_)⟩
  let γ₀ : Path e e₀ := PathConnectedSpace.somePath e e₀
  have h1 : transport L.localSystem ((γ₀.map g.continuous).map p.continuous) =
      transport L.localSystem (γ₀.map p.continuous) := by
    rw [← transport_cast _ _ (hg e).symm (hg e₀).symm]
    exact congrArg _ (Path.ext (funext fun t => hg (γ₀ t)))
  rw [monodromy_fromPath, transport_cast, transport_map_eq γ ((γ₀.map g.continuous).trans δ),
    Path.map_trans, transport_trans, h1, mul_smul, hg e, he γ₀]

/-- Another base point gives the flags carried to its fibre. -/
theorem IsCuspFlag.transport {e₁ : E} (h : IsCuspFlag L p e₀ c F) (δ : Path e₀ e₁)
    [SimplyConnectedSpace E] :
    IsCuspFlag L p e₁ c (FockGoncharov.transport L.localSystem (δ.map p.continuous) • F) := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, h.mono fun e he γ => ?_⟩
  rw [← he (γ.trans δ.symm), smul_smul, ← transport_trans, ← Path.map_trans]
  exact congrArg (· • _) (transport_map_eq _ _)

/-- Isomorphic framed local systems have the same flags at the cusps, up to one element of the
group. -/
theorem IsCuspFlag.of_isIsomorphism {L' : FramedLocalSystem K m P}
    {η : ↥((P : Set M)ᶜ) → PGL(m, K)} (hη : L.IsIsomorphism L' η) (h : IsCuspFlag L p e₀ c F) :
    IsCuspFlag L' p e₀ c (η (p e₀) • F) := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, ?_⟩
  filter_upwards [h, (tendsto_comap_iff.2 hq).eventually (hη.2 q)] with e he he' γ
  rw [he', hη.1, mul_smul, mul_smul, inv_smul_smul, he]

/-- The flag at a corner of a triangle of an ideal triangulation is the flag at the cusp in which
the triangle ends. -/
theorem isCuspFlag_faceC_iff {A B : Type*}
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) A B) (f : A) (i : Fin 3)
    (y : Surface.idealTriangle) :
    IsCuspFlag L (T.faceC f) y (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) F ↔
      IsCornerFlag T L f i y F := by
  refine exists_congr fun q => and_congr_right fun _ => eventually_congr (.of_forall fun z => ?_)
  refine ⟨fun h => (h _).symm, fun h γ => (h.trans ?_).symm⟩
  exact congrArg (· • _) (transport_map_congr (p := T.faceC f)
    (Surface.homotopic_idealTriangle (Surface.trianglePath z y) γ))

/-- With trivial transport and several punctures, the flag at a cusp is that of the puncture under
it. -/
theorem isCuspFlag_constantSystem_iff {P : Finset ℂ} (Φ : P → Flag ℚ 2) (q : P)
    (z : ↥((P : Set ℂ)ᶜ)) (G : Flag ℚ 2) :
    IsCuspFlag (constantSystem Φ) (ContinuousMap.id _) z (comap Subtype.val (𝓝 (q : ℂ))) G ↔
      G = Φ q := by
  have h : IsCuspFlag (constantSystem Φ) (ContinuousMap.id _) z
      (comap Subtype.val (𝓝 (q : ℂ))) (Φ q) :=
    ⟨q, tendsto_comap, .of_forall fun _ _ => one_smul _ _⟩
  have : PathConnectedSpace ↥((P : Set ℂ)ᶜ) := isPathConnected_iff_pathConnectedSpace.1
    (P.countable_toSet.isPathConnected_compl_of_one_lt_rank (by simp))
  have : NeBot (comap (Subtype.val : ↥((P : Set ℂ)ᶜ) → ℂ) (𝓝 (q : ℂ))) :=
    mem_closure_iff_comap_neBot.1 (P.countable_toSet.dense_compl ℂ _)
  exact ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- Trivial transport in the plane less `0`, seen in the trivialisation `η`: the flag at the cusp of
the universal cover is the flag at the puncture, read in the fibre at the base point. -/
theorem isCuspFlag_gaugeSystem_iff (η : PuncturedPlane → PGL(2, ℚ)) (F G : Flag ℚ 2) (z : ℂ) :
    IsCuspFlag (gaugeSystem η fun _ => F) expCover z (comap Complex.re atBot) G ↔
      G = η (expCover z) • F := by
  have h : IsCuspFlag (gaugeSystem η fun _ => F) expCover z (comap Complex.re atBot)
      (η (expCover z) • F) := by
    refine ⟨⟨0, by simp⟩, tendsto_expCover, .of_forall fun e γ => ?_⟩
    show (η (expCover z) * (η (expCover e))⁻¹) • η (expCover e) • F = _
    rw [smul_smul, inv_mul_cancel_right]
  have := neBot_comap_re
  exact ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- The plane less `0` with a shift as monodromy: the flag at the cusp is the line that the shift
fixes, and no other. -/
theorem isCuspFlag_puncturedSystem_iff (z : ℂ) (G : Flag ℂ 2) :
    IsCuspFlag (puncturedSystem 1) expCover z (comap Complex.re atBot) G ↔ G = infinity := by
  have h : IsCuspFlag (puncturedSystem 1) expCover z (comap Complex.re atBot) infinity :=
    ⟨⟨0, by simp⟩, tendsto_expCover, .of_forall fun e γ => shift_smul_infinity _⟩
  have := neBot_comap_re
  exact ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩

end Published3
