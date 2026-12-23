import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Sides
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CollarConnected
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscLifts
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionLifts
import Canon.Other.Proofs.Lemmas.Topology.HoleFilling

/-!
# The level of a boundary surface cut along a pants decomposition

A high level of the collar of a standard handlebody, cut along curves that bound meridian discs,
gives the data of `Canon.RegionLifts.LevelPieces`: the strips are bands about the curves, the
pieces the components off the curves. The loops of a piece are null-homotopic in the handlebody,
as its chart is a holed disc whose holes are filled by the discs.

## Main results

* `Canon.PantsLevel.loops_trivial`: loops of a region die in the handlebody;
* `Canon.PantsLevel.exists_levelPieces`: the level of a pants decomposition with at least two
  curves.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.PantsLevel

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {P : SimpleDiagram (𝓡 2) F} {b : Fin P.numComponents → ℝ × ℝ → F}

variable {X : Type*} [TopologicalSpace X] [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- The loops of a region off a pants decomposition are null-homotopic in any space in which the
curves lie on embedded planes. -/
theorem loops_trivial (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
    [ConnectedSpace F] (hn : 1 < P.numComponents)
    {f : Fin P.numComponents → C(RegionLifts.Plane, X)} (hf : ∀ i, IsEmbedding (f i))
    {lvl : C(F, X)} (hlvl : ∀ i, lvl '' (P.component i).range ⊆ range (f i)) {x : F}
    (hx : x ∉ P.support) {y : connectedComponentIn P.supportᶜ x} (ℓ : Path y y) :
    (ℓ.map (lvl.continuous.comp continuous_subtype_val)).Homotopic (Path.refl _) := by
  obtain ⟨e, outer, inner, hloc, hinj, himg, -, -, hinner, -⟩ := hP.exists_pantsChart o hn hx
  have hclosed : openHoledDisc pantsHoles (1 / 2) ⊆ holedDisc pantsHoles (1 / 2) := fun z hz =>
    ⟨ball_subset_closedBall hz.1, fun hu => hz.2 (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      exact mem_iUnion.2 ⟨i, ball_subset_closedBall hi⟩)⟩
  have hhom : IsLocalHomeomorphOn e (openHoledDisc pantsHoles (1 / 2)) :=
    IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 2) (J := 𝓡 2) (n := ∞) fun z =>
      hloc z.1 (hclosed z.2)
  choose l hl hle using fun t : unitInterval => himg.ge (ℓ t).2
  have hlc : Continuous l := by
    refine continuous_iff_continuousAt.2 fun t => tendsto_nhds.2 fun V hV hlV => ?_
    have hVo : IsOpen (e '' (V ∩ openHoledDisc pantsHoles (1 / 2))) :=
      isOpen_iff_mem_nhds.2 fun w hw => by
        obtain ⟨z, hz, rfl⟩ := hw
        rw [← hhom.map_nhds_eq hz.2]
        exact image_mem_map ((hV.inter (isOpen_openHoledDisc _ _)).mem_nhds hz)
    filter_upwards [(hVo.preimage (continuous_subtype_val.comp ℓ.continuous)).mem_nhds
      ⟨l t, ⟨hlV, hl t⟩, hle t⟩] with t' ⟨z, hz, hze⟩
    rw [mem_preimage, hinj (hl t') hz.2 ((hle t').trans hze.symm)]
    exact hz.1
  refine HoleFilling.homotopic_refl (q := pantsHoles) (R := 1 / 2) (g := fun z => lvl (e z))
    (f := fun i => f (inner i)) (c := 0) (S := 3) (by norm_num)
    (fun i j hij => (pantsHoles_separated.2 hij).mono (closedBall_subset_ball (by norm_num))
      (closedBall_subset_ball (by norm_num)))
    (lvl.continuous.comp_continuousOn fun z hz =>
      (hloc z hz).contMDiffAt.continuousAt.continuousWithinAt)
    (fun i => (closedBall_subset_ball (by norm_num)).trans
      ((pantsHoles_separated.1 i).trans ball_subset_closedBall))
    (fun i => hf _) (fun i => ?_) (l := ⟨l, hlc⟩) ?_ fun t => ⟨hclosed (hl t), ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hlvl _ ⟨e z, (hinner i).1.le ⟨z, hz, rfl⟩, rfl⟩
  · exact hinj (hl 0) (hl 1) (by rw [ContinuousMap.coe_mk, hle 0, hle 1, ℓ.source, ℓ.target])
  · show lvl (e (l t)) = lvl (ℓ t : F)
    rw [hle t]

/-- A high level of the collar cut along a pants decomposition whose regions have three sides. -/
theorem exists_levelPieces {g : ℕ} (o : ManifoldOrientation (𝓡 2) F)
    {oP : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar oP (standardHandlebodyOrientation [g]) c)
    (hP : P.IsPantsDecomposition) (hn : 1 < P.numComponents)
    {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion [g]}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i))
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
    [ConnectedSpace F] (hbd : Pairwise (Disjoint on fun i => range (b i))) :
    ∃ D : RegionLifts.LevelPieces F (standardHandlebodyUnion [g]) P.numComponents,
      (∀ i, range (D.disc i) = range (d i)) ∧ (∀ i q, D.strip i q = b i q) ∧
      ∀ s, D.region (D.sideRegion s) = P.sideRegion b s := by
  classical
  have i₀ : Fin P.numComponents := ⟨0, by omega⟩
  have : Nonempty (Fin P.numComponents) := ⟨i₀⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have := BHMVPlanar.pathConnectedSpace_of_collar hc
  choose hdd hdi hde t ht using hd
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : openUnitInterval, ∀ i, t i < h₀ := by
    obtain ⟨j, hj⟩ := Finite.exists_max t
    exact ⟨⟨((t j : ℝ) + 1) / 2, by linarith [(t j).2.1], by linarith [(t j).2.2]⟩,
      fun i => (hj i).trans_lt (show (t j : ℝ) < ((t j : ℝ) + 1) / 2 by linarith [(t j).2.2])⟩
  let lvl : C(F, standardHandlebodyUnion [g]) :=
    ⟨fun x => c (x, h₀), hc.contMDiff.continuous.comp (Continuous.prodMk_left h₀)⟩
  have hmem : ∀ i x (u : openUnitInterval), t i < u →
      (c (x, u) ∈ range (d i) ↔ x ∈ (P.component i).range) := fun i x u hu => by
    constructor
    · intro h
      obtain ⟨y, hy, he⟩ := (ht i).le ⟨h, (x, u), ⟨trivial, hu⟩, rfl⟩
      have h1 : y.1 = x := congrArg Prod.fst (hc.injective he)
      exact h1 ▸ hy.1
    · exact fun h => ((ht i).ge ⟨(x, u), ⟨h, hu⟩, rfl⟩).1
  have hcore : ∀ i x, x ∈ (P.component i).range ↔ ∃ s, b i (s, 0) = x := fun i x =>
    ⟨fun ⟨s, hs⟩ => ⟨s, ((hb i).2 s).trans hs⟩, fun ⟨s, hs⟩ => ⟨s, ((hb i).2 s).symm.trans hs⟩⟩
  have hop : IsOpen P.supportᶜ :=
    (isClosed_iUnion_of_finite fun i => (P.component i).isCompact_range.isClosed).isOpen_compl
  have hside : ∀ s : Fin P.numComponents × Bool,
      b s.1 (0, bif s.2 then 1 else -1) ∈ P.supportᶜ := fun s =>
    SimpleDiagram.band_notMem_support hb hbd _ (by cases s.2 <;> simp)
  set Reg := {R : Set F // ∃ s, P.sideRegion b s = R}
  have : Finite Reg := Finite.of_surjective (fun s => (⟨P.sideRegion b s, s, rfl⟩ : Reg))
    fun ⟨R, s, hs⟩ => ⟨s, Subtype.ext hs⟩
  have hcen : ∀ r : Reg, ∃ x, x ∈ r.1 ∧ x ∉ P.support ∧
      r.1 = connectedComponentIn P.supportᶜ x := fun r => by
    obtain ⟨R, s, rfl⟩ := r
    exact ⟨_, mem_connectedComponentIn (hside s), hside s, rfl⟩
  choose cen hcen hcenS hcenR using hcen
  let D : RegionLifts.LevelPieces F (standardHandlebodyUnion [g]) P.numComponents :=
    { lvl := lvl
      disc := fun i => DiscLifts.planeMap (hdd i).continuous
      strip := fun i => ⟨b i, (hb i).1.contMDiff.continuous⟩
      Region := Reg
      fintypeRegion := Fintype.ofFinite Reg
      region := fun r => r.1
      centre := cen
      sideRegion := fun s => ⟨P.sideRegion b s, s, rfl⟩
      lvl_injective := fun x y h => (Prod.ext_iff.1 (hc.injective h)).1
      isClosedEmbedding_disc := fun i => DiscLifts.isClosedEmbedding_planeMap (hde i)
      isFlat_disc := fun i => DiscLifts.isFlat_planeMap (hdd i) (hdi i) (hde i)
      strip_periodic := fun i s t => (hb i).1.periodic s t
      isLocalHomeomorph_strip := fun i => (hb i).1.isLocalDiffeomorph.isLocalHomeomorph
      eq_of_strip_eq := fun i j s s' h =>
        by_contra fun hij => disjoint_left.1 (hbd hij) (mem_range_self (s, 0)) ⟨(s', 0), h.symm⟩
      strip_notMem := fun i j s s' t ht h => SimpleDiagram.band_notMem_support hb hbd i
        (q := (s, t)) ht (mem_iUnion.2 ⟨j, s', ((hb j).2 s').symm.trans h.symm⟩)
      mem_disc_iff := fun i x => by
        rw [DiscLifts.range_planeMap]
        exact (hmem i x h₀ (hh₀ i)).trans (hcore i x)
      exists_crossing := fun i => by
        -- heights above the threshold of the disc
        let σ : ℝ → ℝ := fun u => OpenPartialHomeomorph.univUnitBall u
        have hσ : IsOpenEmbedding σ := OpenPartialHomeomorph.univUnitBall.isOpenEmbedding
          OpenPartialHomeomorph.univUnitBall_source
        have hσ1 : ∀ u, |σ u| < 1 := fun u => by
          have h := (OpenPartialHomeomorph.univUnitBall (E := ℝ)).map_source (x := u)
            (by simp [OpenPartialHomeomorph.univUnitBall_source])
          simpa [OpenPartialHomeomorph.univUnitBall_target] using h
        let up : ℝ → openUnitInterval := fun u => ⟨((t i : ℝ) + 1) / 2 + σ u * ((1 - t i) / 2), by
          have := abs_lt.1 (hσ1 u)
          constructor <;> nlinarith [(t i).2.1, (t i).2.2]⟩
        have hupe : IsOpenEmbedding up := by
          refine IsOpenEmbedding.of_comp _ openUnitInterval.isOpen.isOpenEmbedding_subtypeVal ?_
          exact ((Homeomorph.mulRight₀ _ (by linarith [(t i).2.2] : (1 - (t i : ℝ)) / 2 ≠ 0)).trans
            (Homeomorph.addLeft (((t i : ℝ) + 1) / 2))).isOpenEmbedding.comp hσ
        have hup : ∀ u, t i < up u := fun u =>
          show (t i : ℝ) < ((t i : ℝ) + 1) / 2 + σ u * ((1 - t i) / 2) by
            have := abs_lt.1 (hσ1 u)
            nlinarith [(t i).2.2]
        obtain ⟨a, ha⟩ : ∃ a, up a = h₀ := by
          set y : ℝ := ((h₀ : ℝ) - ((t i : ℝ) + 1) / 2) / ((1 - t i) / 2) with hy
          have hpos : 0 < (1 - (t i : ℝ)) / 2 := by linarith [(t i).2.2]
          have hy1 : y ∈ OpenPartialHomeomorph.univUnitBall.target := by
            have h1 : (t i : ℝ) < h₀ := hh₀ i
            rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff, Real.norm_eq_abs,
              abs_lt, hy, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
            constructor <;> linarith [h₀.2.2]
          refine ⟨OpenPartialHomeomorph.univUnitBall.symm y, Subtype.ext ?_⟩
          show _ + σ (OpenPartialHomeomorph.univUnitBall.symm y) * _ = _
          rw [show σ _ = y from OpenPartialHomeomorph.univUnitBall.right_inv hy1, hy,
            div_mul_cancel₀ _ hpos.ne']
          ring
        have hbo : IsOpenEmbedding fun q : ℝ × ℝ => b i (σ q.1 / 4, q.2) := by
          refine IsOpenEmbedding.of_continuous_injective_isOpenMap
            ((hb i).1.contMDiff.continuous.comp ((hσ.continuous.comp continuous_fst).div_const 4
              |>.prodMk continuous_snd)) (fun q q' h => ?_)
            ((hb i).1.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.comp ?_)
          · obtain ⟨h2, m, hm⟩ := (hb i).1.injective_mod _ _ h
            have h4 := abs_lt.1 (hσ1 q.1)
            have h5 := abs_lt.1 (hσ1 q'.1)
            have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by
              rify
              rw [abs_lt]
              constructor <;> linarith)
            refine Prod.ext (hσ.injective ?_) h2
            simp only [hm0, Int.cast_zero, add_zero] at hm
            linarith
          · convert ((Homeomorph.mulRight₀ _ (by norm_num : (1 / 4 : ℝ) ≠ 0)).isOpenEmbedding.comp
              hσ).isOpenMap.prodMap IsOpenMap.id using 1
            funext q
            simp [Prod.map, div_eq_mul_inv]
        let P2 : RegionLifts.Plane × ℝ → (ℝ × ℝ) × ℝ := fun q => ((q.1 0, q.2), q.1 1)
        have hP2 : IsOpenEmbedding P2 :=
          Homeomorph.isOpenEmbedding
            { toFun := P2
              invFun := fun w => (!₂[w.1.1, w.2], w.1.2)
              left_inv := fun q => Prod.ext (by ext j; fin_cases j <;> simp [P2]) rfl
              right_inv := fun w => by simp [P2]
              continuous_toFun := by fun_prop
              continuous_invFun := by fun_prop }
        have hψ : IsOpenEmbedding fun q : RegionLifts.Plane × ℝ =>
            c (b i (σ (q.1 0) / 4, q.2), up (q.1 1)) :=
          hc.isOpenEmbedding.comp ((hbo.prodMap hupe).comp hP2)
        refine ⟨⟨_, hψ.continuous⟩, !₂[0, a], hψ, fun q => ?_, fun u _ => ?_⟩
        · show c (b i _, up _) ∈ range (DiscLifts.planeMap (hdd i).continuous) ↔ _
          rw [DiscLifts.range_planeMap, hmem i _ _ (hup _), hcore]
          refine ⟨fun ⟨s, hs⟩ => ((hb i).1.injective_mod _ _ hs.symm).1.symm ▸ rfl, fun h =>
            ⟨σ (q.1 0) / 4, by rw [h]⟩⟩
        · show c (b i (σ _ / 4, u), up _) = c (b i (0, u), h₀)
          simp [σ, ha]
      isOpen_region := fun r => by rw [hcenR r]; exact hop.connectedComponentIn
      isPathConnected_region := fun r => by
        rw [hcenR r]
        exact hop.connectedComponentIn.isConnected_iff_isPathConnected.1
          (isConnected_connectedComponentIn_iff.2 (hcenS r))
      centre_mem := hcen
      eq_of_mem_region := fun {r r'} x hx hx' => Subtype.ext (by
        rw [hcenR r] at hx ⊢
        rw [hcenR r'] at hx' ⊢
        exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm)
      mem_region_iff := fun x => by
        constructor
        · rintro ⟨r, hr⟩ i s hs
          exact connectedComponentIn_subset _ _ ((hcenR r).le hr)
            (mem_iUnion.2 ⟨i, (hcore i x).2 ⟨s, hs⟩⟩)
        · intro h
          have hx : x ∉ P.support := fun hx => by
            obtain ⟨i, hi⟩ := mem_iUnion.1 hx
            obtain ⟨s, hs⟩ := (hcore i x).1 hi
            exact h i s hs
          obtain ⟨s, hs⟩ := hP.exists_sideRegion o hn hx hb hbd
          exact ⟨⟨_, s, rfl⟩, hs.ge (mem_connectedComponentIn hx)⟩
      side_mem := fun i β => mem_connectedComponentIn (hside (i, β))
      card_sides := fun ⟨R, s, hs⟩ => by
        subst hs
        rw [← hP.card_sideRegion o hn (hside s) hb hbd]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun s' => Subtype.ext_iff)
      loops_trivial := fun r y ℓ => by
        obtain ⟨R, hR⟩ := r
        obtain ⟨x, hx, rfl⟩ : ∃ x, x ∉ P.support ∧ R = connectedComponentIn P.supportᶜ x :=
          ⟨_, hcenS ⟨R, hR⟩, hcenR ⟨R, hR⟩⟩
        exact loops_trivial hP o hn (f := fun i => DiscLifts.planeMap (hdd i).continuous)
          (fun i => (DiscLifts.isClosedEmbedding_planeMap (hde i)).isEmbedding) (lvl := lvl)
          (fun i => by
            rintro _ ⟨z, hz, rfl⟩
            rw [DiscLifts.range_planeMap]
            exact (hmem i z h₀ (hh₀ i)).2 hz) hx ℓ
      level_paths := fun x y α => by
        obtain ⟨β, hβ⟩ := BHMVPlanar.exists_level_path hc h₀ α
        exact ⟨β, hβ⟩ }
  exact ⟨D, fun i => DiscLifts.range_planeMap (hdd i).continuous, fun i q => rfl, fun s => rfl⟩

end Canon.PantsLevel
