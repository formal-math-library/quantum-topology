/-
The slowest efficient representative of a class of a closed surface.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.MonogonSaving
import Canon.Lemmas.Surface.FatGraph.Growth
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Candidate
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.PeriodicPoint
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.PunctureFoliations
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Stretched
import Canon.Surface.NielsenThurstonTypes.Proofs.Efficient
import Canon.Surface.NielsenThurstonTypes.Proofs.Gluing.Compose
import Canon.Surface.NielsenThurstonTypes.Proofs.Spine
import Canon.Surface.NielsenThurstonTypes.Proofs.SizeBound
import Canon.Surface.NielsenThurstonTypes.Proofs

/-!
# The classification on closed surfaces of genus two or more

Route: puncture the surface at a finite invariant set of one of the representatives of a class,
of at most `2 g` points, and take the efficient representative of least growth among all these
punctured classes.  Were one of the removed points one-pronged, it could be forgotten at a
saving, so the removed points are one orbit of one-pronged points.  Then a periodic point of the
stretched map is removed too, and every one-pronged point of the new representative can be
forgotten at a saving, against the choice of the least growth; so no removed point has one prong
and the stretched map fills in to a pseudo-Anosov one.

## Main results

* `Surface.exists_isEfficientAlong`: the descent.
* `Surface.isPseudoAnosovClass_of_not_periodic_of_not_reducible`: the classification.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold

noncomputable section

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {ι : S → Sbar} {g : ℕ}

open FatGraph

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- Off a nonempty finite set a closed surface of positive genus has negative Euler
characteristic. -/
theorem two_lt_of_compl_nonempty (hg : 1 ≤ g) {U : Opens S} (hfin : (U : Set S)ᶜ.Finite)
    (hne : (U : Set S)ᶜ.Nonempty) :
    1 ≤ 0 + (U : Set S)ᶜ.ncard ∧ 2 < 2 * g + (0 + (U : Set S)ᶜ.ncard) := by
  have := (ncard_pos hfin).2 hne
  omega

/-- Gluing data on a punctured surface give a representative stretched by the growth, the
completion of the surface by the glued panels and the prongs at the punctures. -/
theorem exists_stretched_restrict (hS : IsPuncturedSurface ι g 0) (hg : 1 ≤ g) {U : Opens S}
    (hfin : (U : Set S)ᶜ.Finite) {G : FatGraph} {gm : FatMap G G}
    (θ : G.blowUp.Thickening ≃ₜ U) (φ : homeoGroup (o.restrictOpens U) (∅ : Set U))
    {gb : WalkMap G.blowUp G.blowUp} {F : C(G.blowUp.Space, G.blowUp.Space)}
    (hw : gb.word = gm.blowUpWord) (hb : gb.base = gm.blowUpBase) (hF : gb.IsSpaceMap F)
    (hH : (((θ : C(_, _)).comp G.blowUp.toThickening).comp F).Homotopic
      (((φ.1 : C(U, U)).comp (θ : C(_, _))).comp G.blowUp.toThickening))
    (D : gm.GluingData) (hne : (U : Set S)ᶜ.Nonempty) :
    ∃ ψ : homeoGroup (o.restrictOpens U) (∅ : Set U),
      (QuotientGroup.mk ψ : HomeoMod (o.restrictOpens U) (∅ : Set U)) = QuotientGroup.mk φ ∧
      1 < gm.growth ∧
      ∃ (Fol : TransverseMeasuredFoliations fun x : U => ι x)
        (H : D.toFolding.panels.Space ≃ₜ Sbar),
        Fol.IsStretchedBy ψ.1 gm.growth ∧
        H '' D.toFolding.punctures = (range fun x : U => ι x)ᶜ ∧
        (∀ s : U, ι (ψ.1 s) = H (D.toFolding.stretch (H.symm (ι s)))) ∧
        ∀ q ∉ U, ∀ d, TendsTo (fun p => ι (θ p)) d (ι q) →
          ∃ (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ), (D.IsMonogon d → p = 1) ∧
            (¬ D.IsMonogon d → 2 ≤ p) ∧ ι q ∈ h.source ∧ h (ι q) = 0 ∧
            ∀ e ∈ Fol.charts, ∀ x ∈ e.source, ι x ∈ h.source →
              ∃ a : ℂ, ∀ᶠ w : U in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p := by
  obtain ⟨hn, hχ⟩ := two_lt_of_compl_nonempty hg hfin hne
  obtain ⟨ψ, hψ, Fol, H, hst, hHQ, hconj, hwit⟩ :=
    D.exists_stretched (hS.comp_val hfin) hχ θ φ hw hb hF hH
  refine ⟨ψ, hψ, D.toFolding.one_lt, Fol, H, hst, hHQ, hconj, fun q hq => hwit (ι q) ?_⟩
  rintro ⟨x, hx⟩
  exact hq (hS.2.1.injective hx ▸ x.2)

/-- Descent: a class which is neither periodic nor reducible has, off at most as many points, an
efficient representative which grows no faster. -/
theorem exists_isEfficientAlong (hS : IsPuncturedSurface ι g 0) (hg : 1 ≤ g)
    (φ : homeoGroup o (∅ : Set S)) (U : Opens S) (hfin : (U : Set S)ᶜ.Finite)
    (hne : (U : Set S)ᶜ.Nonempty) (φ' : homeoGroup (o.restrictOpens U) (∅ : Set U))
    (hφ : ∀ x : U, (φ'.1 x : S) = φ.1 x) :
    IsPeriodicClass (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) ∨
      IsReducibleClass (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) ∨
        ∃ (V : Opens S) (G : FatGraph) (gm : FatMap G G), (V : Set S)ᶜ.Finite ∧
          (V : Set S)ᶜ.Nonempty ∧ (V : Set S)ᶜ.ncard ≤ (U : Set S)ᶜ.ncard ∧
          IsEfficientAlong (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) V gm ∧
          ∀ r, φ'.1.LoopGrowthLE r → gm.growth ≤ r := by
  induction hm : (U : Set S)ᶜ.ncard using Nat.strong_induction_on generalizing φ U with
  | _ m ih => ?_
  subst hm
  obtain ⟨hn, hχ⟩ := two_lt_of_compl_nonempty hg hfin hne
  rcases exists_efficient (hS.comp_val hfin) hn hχ (QuotientGroup.mk φ') with
    h | h | ⟨G, gm, hrep, hG, hirr, -, -, -, hD⟩
  · exact Or.inl (isPeriodicClass_of_restrict hS hfin φ φ' hφ h)
  · rcases isReducibleClass_or_exists_fewer hS hg φ hfin hne (image_compl_eq_of_restrict hφ) φ'
      hφ h with h' | ⟨ψ, U₁, ψ', hψ, hne₁, hfin₁, hlt, -, hψ', hgr⟩
    · exact Or.inr (Or.inl h')
    rcases ih _ hlt ψ U₁ hfin₁ hne₁ ψ' hψ' rfl with h' | h' | ⟨V, G, gm, h1, h2, h3, h4, h5⟩
    · exact Or.inl (hψ ▸ h')
    · exact Or.inr (Or.inl (hψ ▸ h'))
    · exact Or.inr (Or.inr ⟨V, G, gm, h1, h2, h3.trans hlt.le, hψ ▸ h4,
        fun r hr => h5 r (hgr r hr)⟩)
  · obtain ⟨D⟩ := hD
    have := (pathConnectedSpace_and_fg hS hfin).1
    exact Or.inr (Or.inr ⟨U, G, gm, hfin, hne, le_rfl, ⟨φ, φ', rfl, hφ, hG, hrep, hirr, ⟨D⟩⟩,
      fun r hr => D.growth_le_of_loopGrowthLE hrep φ' rfl hr⟩)

/-- Filling in a one-pronged point saves growth. -/
theorem exists_loopGrowthLE_lt_of_monogon (hS : IsPuncturedSurface ι g 0) {U V : Opens S}
    (hfin : (U : Set S)ᶜ.Finite) (hUV : U ≤ V) (φ : homeoGroup o (∅ : Set S))
    (φU : homeoGroup (o.restrictOpens U) (∅ : Set U))
    (φV : homeoGroup (o.restrictOpens V) (∅ : Set V))
    (hφU : ∀ x : U, (φU.1 x : S) = φ.1 x) (hφV : ∀ x : V, (φV.1 x : S) = φ.1 x)
    {G : FatGraph} {gm : FatMap G G} {θ : G.blowUp.Thickening ≃ₜ U}
    {φ₀ : homeoGroup (o.restrictOpens U) (∅ : Set U)} {gb : WalkMap G.blowUp G.blowUp}
    {F : C(G.blowUp.Space, G.blowUp.Space)}
    (hφ₀ : (QuotientGroup.mk φ₀ : HomeoMod (o.restrictOpens U) (∅ : Set U)) = QuotientGroup.mk φU)
    (hw : gb.word = gm.blowUpWord) (hb : gb.base = gm.blowUpBase) (hF : gb.IsSpaceMap F)
    (hH : (((θ : C(_, _)).comp G.blowUp.toThickening).comp F).Homotopic
      (((φ₀.1 : C(U, U)).comp (θ : C(_, _))).comp G.blowUp.toThickening))
    (hirr : gm.IsIrreducible) (D : gm.GluingData) {q : S} (hqV : q ∈ V) {d : G.blowUp.Dart}
    (hd : TendsTo (fun p => ι (θ p)) d (ι q)) (hmono : D.IsMonogon d) :
    ∃ r < gm.growth, φV.1.LoopGrowthLE r := by
  have := hS.isOfType.t2Space
  have hfinV : (V : Set S)ᶜ.Finite := hfin.subset (compl_subset_compl.2 hUV)
  obtain ⟨ψ, hψU, hψP, -⟩ := exists_extension_of_mk_eq hS hfin φ φU φ₀ hφU hφ₀
  obtain ⟨ψV, hψV⟩ := exists_homeoGroup_restrict hS hfinV ψ
    ((image_congr fun x (hx : x ∈ (V : Set S)ᶜ) => hψP x fun hxU => hx (hUV hxU)).trans
      (image_compl_eq_of_restrict hφV))
  have := (pathConnectedSpace_and_fg hS hfin).1
  have := (pathConnectedSpace_and_fg hS hfinV).1
  obtain ⟨r, hr, hgr⟩ := D.exists_loopGrowthLE_lt_of_isMonogon θ φ₀.1 hw hb hF hH hirr
    (ContinuousMap.inclusion hUV) (fun w =>
      FundamentalGroup.surjective_map_inclusion_compl_finite hUV V.isOpen
        (hfin.subset fun x hx => hx.2) w)
    ψV.1 (fun w => Subtype.ext ((hψV _).trans (hψU w).symm)) hmono
    (homotopicRel_cycle_of_tendsTo hS hfin θ hqV hd (ContinuousMap.inclusion hUV) fun x => rfl)
  exact ⟨r, hr, loopGrowthLE_of_restrict_homotopic hS hfin hUV
    ((HomeoMod.mk_eq_mk_iff.1 hφ₀.symm).elim fun J => ⟨J.toHomotopy⟩)
    (fun x => (hφV _).trans (hφU x).symm)
    (fun x => (hψV _).trans (hψU x).symm) hgr⟩

/-- A class of a closed surface of genus two or more which is neither periodic nor reducible is
pseudo-Anosov. -/
theorem isPseudoAnosovClass_of_not_periodic_of_not_reducible
    (hS : IsPuncturedSurface ι g 0) (hg : 2 ≤ g) (f : HomeoMod o (∅ : Set S))
    (hper : ¬ IsPeriodicClass f) (hred : ¬ IsReducibleClass f) :
    IsPseudoAnosovClass ι f := by
  classical
  have := hS.isOfType.t2Space
  -- candidates
  let P : ∀ G : FatGraph, FatMap G G → Prop := fun G gm => ∃ U : Opens S,
    (U : Set S)ᶜ.Finite ∧ (U : Set S)ᶜ.Nonempty ∧ (U : Set S)ᶜ.ncard ≤ 2 * g ∧
      IsEfficientAlong f U gm
  have hcard : ∀ G gm, P G gm → Nat.card G.Dart ≤ 24 * g := by
    rintro G gm ⟨U, hfin, -, hle, φ, φ', -, -, hG, ⟨θ, -⟩, -⟩
    have h := FatGraph.card_dart_le (hS.comp_val hfin) θ hG
    omega
  have hdesc : ∀ (U : Opens S) (φ : homeoGroup o (∅ : Set S))
      (φ' : homeoGroup (o.restrictOpens U) (∅ : Set U)), (U : Set S)ᶜ.Finite →
      (U : Set S)ᶜ.Nonempty → (U : Set S)ᶜ.ncard ≤ 2 * g →
      (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f → (∀ x : U, (φ'.1 x : S) = φ.1 x) →
      ∃ G gm, P G gm ∧ ∀ r, φ'.1.LoopGrowthLE r → gm.growth ≤ r := by
    intro U φ φ' hfin hne hle hφ hφ'
    rcases exists_isEfficientAlong hS (by omega) φ U hfin hne φ' hφ' with
      h | h | ⟨V, G, gm, h1, h2, h3, h4, h5⟩
    · exact absurd (hφ ▸ h) hper
    · exact absurd (hφ ▸ h) hred
    · exact ⟨G, gm, ⟨V, h1, h2, h3.trans hle, hφ ▸ h4⟩, h5⟩
  obtain ⟨U₀, φ₀, φ₀', hf₀, hfin₀, hcard₀, hres₀⟩ :=
    exists_homeoGroup_restrict_singleton_compl hS f
  obtain ⟨G₀, gm₀, hP₀, -⟩ := hdesc U₀ φ₀ φ₀' hfin₀ (nonempty_of_ncard_ne_zero (by omega))
    (by omega) hf₀ hres₀
  obtain ⟨G, gm, hP, -, hmin⟩ :=
    FatGraph.exists_growth_min P ⟨G₀, gm₀, hP₀, hcard _ _ hP₀⟩
  have hlow : ∀ (V : Opens S) (φ : homeoGroup o (∅ : Set S))
      (φ' : homeoGroup (o.restrictOpens V) (∅ : Set V)) (r : ℝ), (V : Set S)ᶜ.Finite →
      (V : Set S)ᶜ.Nonempty → (V : Set S)ᶜ.ncard ≤ 2 * g →
      (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f → (∀ x : V, (φ'.1 x : S) = φ.1 x) →
      φ'.1.LoopGrowthLE r → gm.growth ≤ r := by
    intro V φ φ' r hfin hne hle hφ hφ' hr
    obtain ⟨G', gm', hP', h⟩ := hdesc V φ φ' hfin hne hle hφ hφ'
    exact (hmin G' gm' hP' (hcard _ _ hP')).trans (h r hr)
  obtain ⟨U, hfin, hne, hle, φ, φ', hφf, hφ, -, hrep, hirr, ⟨D⟩⟩ := hP
  obtain ⟨θ, χ, gb, F, hχ, hw, hb, hF, hH⟩ := hrep
  obtain ⟨ψ', hψ', hc, Fol, Hc, hst, hHQ, hconj, hwit⟩ :=
    exists_stretched_restrict hS (by omega) hfin θ χ hw hb hF hH D hne
  obtain ⟨φe, hψ, -, hφe⟩ :=
    exists_extension_of_mk_eq hS hfin φ φ' ψ' hφ (hψ'.trans hχ)
  replace hψ : ∀ x : U, (ψ'.1 x : S) = φe.1 x := hψ
  have hef : (QuotientGroup.mk φe : HomeoMod o (∅ : Set S)) = f := hφe.trans hφf
  by_cases hgood : ∀ q ∉ U, ∃ d, TendsTo (fun p => ι (θ p)) d (ι q) ∧ ¬ D.IsMonogon d
  · refine hef ▸ isPseudoAnosovClass_of_restrict hS hfin φe ψ' ψ' hψ rfl hc Fol hst fun q hq => ?_
    obtain ⟨d, hd, hnm⟩ := hgood q hq
    obtain ⟨p, h, -, h2, hrest⟩ := hwit q hq d hd
    exact ⟨p, h, h2 hnm, hrest⟩
  simp only [not_forall, not_exists, not_and, not_not] at hgood
  obtain ⟨q₀, hq₀, hmono⟩ := hgood
  -- the removed points are one orbit
  set O : Set S := range fun i => φe.1^[i] q₀
  obtain ⟨hOsub, hOinv, -⟩ :=
    image_orbit_eq φe.1 φe.1.injective hfin (image_compl_eq_of_restrict hψ) hq₀
  have hq₀O : q₀ ∈ O := ⟨0, rfl⟩
  have horb : (U : Set S)ᶜ = O := by
    by_contra hneq
    let V : Opens S := ⟨((U : Set S)ᶜ \ O)ᶜ, (hfin.sdiff).isClosed.isOpen_compl⟩
    have hV : (V : Set S)ᶜ = (U : Set S)ᶜ \ O := compl_compl _
    have hUV : U ≤ V := fun x hx h => h.1 hx
    have hfinV : (V : Set S)ᶜ.Finite := hV ▸ hfin.sdiff
    obtain ⟨φV, hφV⟩ := exists_homeoGroup_restrict hS hfinV φe (by
      rw [hV, image_sdiff φe.1.injective, image_compl_eq_of_restrict hψ, hOinv])
    obtain ⟨d, hd⟩ := exists_tendsTo_puncture hS hfin θ hq₀
    obtain ⟨r, hr, hgr⟩ := exists_loopGrowthLE_lt_of_monogon hS hfin hUV φe ψ' φV hψ hφV
      hψ'.symm hw hb hF hH hirr D (fun h => h.2 hq₀O : q₀ ∈ V) hd (hmono d hd)
    have hne' : (V : Set S)ᶜ.Nonempty := by
      rw [hV, sdiff_nonempty]
      exact fun h => hneq (h.antisymm hOsub)
    exact absurd (hlow V φe φV r hfinV hne'
      ((ncard_le_ncard (compl_subset_compl.2 hUV) hfin).trans hle) hef hφV hgr) hr.not_ge
  obtain ⟨x, k, hxU, hk1, hk2, hkx⟩ :=
    exists_periodicPoint_of_isMonogon hS hg U gm θ φe ψ' χ gb F q₀ hfin hψ hw hF hH D horb hmono
      Hc hHQ hconj
  -- the new orbit
  set P' : Set S := range fun i => φe.1^[i] x
  have hP'sub : P' ⊆ (fun i => φe.1^[i] x) '' Iio k := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i % k, Nat.mod_lt _ hk1, (IsPeriodicPt.iterate_mod_apply (f := φe.1) hkx i)⟩
  have hP'fin : P'.Finite := ((finite_Iio k).image _).subset hP'sub
  have hP'card : P'.ncard ≤ 2 * g :=
    ((ncard_le_ncard hP'sub ((finite_Iio k).image _)).trans (ncard_image_le (finite_Iio k))).trans
      (by simpa [← Nat.card_coe_set_eq] using hk2)
  have hP'inv : φe.1 '' P' = P' := image_eq_of_mapsTo_finite φe.1.injective hP'fin <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, iterate_succ_apply' _ i x⟩
  have hP'U : ∀ y ∈ P', y ∈ U := by
    rintro _ ⟨i, rfl⟩
    have hm : MapsTo φe.1 (U : Set S) U := fun y hy => (apply_mem_iff_of_restrict hψ y).2 hy
    exact hm.iterate i hxU
  let V : Opens S := ⟨(U : Set S) ∩ P'ᶜ, U.isOpen.inter (hP'fin).isClosed.isOpen_compl⟩
  have hVU : V ≤ U := fun y hy => hy.1
  have hVc : (V : Set S)ᶜ = (U : Set S)ᶜ ∪ P' := by
    rw [show (V : Set S) = (U : Set S) ∩ P'ᶜ from rfl, compl_inter, compl_compl]
  have hfinV : (V : Set S)ᶜ.Finite := hVc ▸ hfin.union hP'fin
  have hneV : (V : Set S)ᶜ.Nonempty := hne.mono (compl_subset_compl.2 hVU)
  obtain ⟨φ₂, hφ₂⟩ := exists_homeoGroup_restrict hS hfinV φe
    (by rw [hVc, image_union, image_compl_eq_of_restrict hψ, hP'inv])
  let incl : V → U := Opens.inclusion hVU
  have hopen : IsOpenEmbedding incl :=
    IsOpenEmbedding.of_comp incl U.isOpen.isOpenEmbedding_subtypeVal
      V.isOpen.isOpenEmbedding_subtypeVal
  have hrfin : (range incl)ᶜ.Finite :=
    (hfinV.preimage Subtype.val_injective.injOn).subset fun y hy hyV => hy ⟨⟨y, hyV⟩, rfl⟩
  have : Nonempty V := (pathConnectedSpace_and_fg hS hfinV).1.nonempty
  obtain ⟨Fol₂, hFol₂, -, -⟩ := exists_restrict_foliations Fol hopen hrfin
  have hst₂ : Fol₂.IsStretchedBy φ₂.1 gm.growth :=
    hFol₂ (fun y => Subtype.ext ((hφ₂ y).trans (hψ ⟨y, hVU y.2⟩).symm)) hst
  have hsurf₂ := hS.comp_val hfinV
  have hpA : IsPseudoAnosovClass (fun y : V => ι y)
      (QuotientGroup.mk φ₂ : HomeoMod (o.restrictOpens V) (∅ : Set V)) :=
    ⟨⟨g, _, hsurf₂⟩, φ₂, rfl, ⟨g, _, hsurf₂⟩, gm.growth, Fol₂, hc, hst₂⟩
  obtain ⟨hnV, hχV⟩ := two_lt_of_compl_nonempty (g := g) (by omega) hfinV hneV
  rcases exists_efficient hsurf₂ hnV hχV (QuotientGroup.mk φ₂) with
    h | h | ⟨G₁, gm₁, hrep₁, -, hirr₁, -, -, -, ⟨D₁⟩⟩
  · obtain ⟨ω, hω, m, hm, hpow⟩ := h
    exact absurd (by rw [← hω, ← QuotientGroup.mk_pow, hpow, QuotientGroup.mk_one])
      (pow_ne_one_of_isPseudoAnosovClass_proved _ _ _ _ hsurf₂ _ hpA m hm)
  · exact absurd h (not_isReducibleClass_of_isPseudoAnosovClass_proved _ _ _ _ hsurf₂ _ hpA)
  have := (pathConnectedSpace_and_fg hS hfinV).1
  have hle₁ : gm₁.growth ≤ gm.growth :=
    D₁.growth_le_of_loopGrowthLE hrep₁ φ₂ rfl (loopGrowthLE_of_isStretchedBy hsurf₂ Fol₂ hc hst₂)
  obtain ⟨θ₁, χ₁, gb₁, F₁, hχ₁, hw₁, hb₁, hF₁, hH₁⟩ := hrep₁
  obtain ⟨ψ₁, hψ₁, hc₁, Fol₁, -, hst₁, -, -, hwit₁⟩ :=
    exists_stretched_restrict hS (by omega) hfinV θ₁ χ₁ hw₁ hb₁ hF₁ hH₁ D₁ hneV
  by_cases hgood₁ : ∀ q ∉ V, ∃ d, TendsTo (fun p => ι (θ₁ p)) d (ι q) ∧ ¬ D₁.IsMonogon d
  · refine hef ▸ isPseudoAnosovClass_of_restrict hS hfinV φe φ₂ ψ₁ hφ₂ (hψ₁.trans hχ₁) hc₁ Fol₁
      hst₁ fun q hq => ?_
    obtain ⟨d, hd, hnm⟩ := hgood₁ q hq
    obtain ⟨p, h, -, h2, hrest⟩ := hwit₁ q hq d hd
    exact ⟨p, h, h2 hnm, hrest⟩
  simp only [not_forall, not_exists, not_and, not_not] at hgood₁
  obtain ⟨q, hq, hmono₁⟩ := hgood₁
  obtain ⟨d, hd⟩ := exists_tendsTo_puncture hS hfinV θ₁ hq
  by_cases hqU : q ∈ U
  · obtain ⟨r, hr, hgr⟩ := exists_loopGrowthLE_lt_of_monogon hS hfinV hVU φe φ₂ ψ' hφ₂ hψ
      hχ₁ hw₁ hb₁ hF₁ hH₁ hirr₁ D₁ hqU hd (hmono₁ d hd)
    exact absurd (hlow U φe ψ' r hfin hne hle hef hψ hgr) (hr.trans_le hle₁).not_ge
  · let W : Opens S := ⟨P'ᶜ, (hP'fin).isClosed.isOpen_compl⟩
    have hW : (W : Set S)ᶜ = P' := compl_compl _
    have hfinW : (W : Set S)ᶜ.Finite := hW ▸ hP'fin
    obtain ⟨φW, hφW⟩ := exists_homeoGroup_restrict hS hfinW φe (by rw [hW]; exact hP'inv)
    obtain ⟨r, hr, hgr⟩ := exists_loopGrowthLE_lt_of_monogon hS hfinV
      (show V ≤ W from fun y hy => hy.2) φe φ₂ φW hφ₂ hφW hχ₁ hw₁ hb₁ hF₁ hH₁ hirr₁ D₁
      (show q ∈ W from fun h => hqU (hP'U q h)) hd (hmono₁ d hd)
    exact absurd (hlow W φe φW r hfinW (hW ▸ ⟨x, 0, rfl⟩) (hW ▸ hP'card) hef hφW hgr)
      (hr.trans_le hle₁).not_ge

end Surface
