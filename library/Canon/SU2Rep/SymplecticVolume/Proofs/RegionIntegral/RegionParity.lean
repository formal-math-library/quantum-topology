/-
The parity of the Euler characteristics of the regions of a curve system.
-/
import Canon.CyclicExpansion.Proofs.Existence.RegionEuler
import Canon.CyclicExpansion.Proofs.Existence.RegionGraph
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.EulerChar

/-!
# The parity of the Euler characteristics of the regions

A region of a curve system on a closed oriented surface is a closed orientable surface without as
many points as sides of curves lie in it. So its Euler characteristic is congruent mod 2 to the
number of edge ends at it in the graph of regions and curves.

## Main statements

* `ConjectureProofs.SymplecticVolume.even_regionChar_add_ends`: the parity.
* `ConjectureProofs.SymplecticVolume.exists_regionGraph_parity`: a graph of the regions for
  which the parity holds.
-/

noncomputable section

open Set Function Filter Topology Module Canon
open scoped Manifold ContDiff

namespace ConjectureProofs.SymplecticVolume

/-- The Euler characteristic of a connected closed oriented surface is even. -/
theorem exists_hasEulerChar_even (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier] :
    ∃ χ : ℤ, HasEulerChar S.carrier χ ∧ Even χ := by
  obtain ⟨g, f, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  exact ⟨_, (StandardSurface.hasEulerChar_surface g).of_homeomorph f.toHomeomorph.symm,
    1 - (g : ℤ), by ring⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

variable {C : CurveSystem X}

/-- The side of the band about a curve. -/
def sideRegion {e : Fin C.numCurves → ℝ × ℝ → X} (k : Fin C.numCurves × Bool) : Set X :=
  connectedComponentIn C.supportᶜ (e k.1 (0, coreSide k.2))

/-- Every point of a band off its curve is in the region of that side. -/
theorem band_mem_sideRegion {e : Fin C.numCurves → ℝ × ℝ → X}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
    (hd : Pairwise (Disjoint on fun i => range (e i))) (i : Fin C.numCurves) {q : ℝ × ℝ}
    (hq : q.2 ≠ 0) : ∃ b, e i q ∈ sideRegion (e := e) (i, b) := by
  rcases hq.lt_or_gt with h | h
  · exact ⟨false, CurveSystem.side_subset_region he hd i isConnected_Iio self_notMem_Iio
      (show coreSide false < 0 by simp [coreSide]) ⟨q, ⟨trivial, h⟩, rfl⟩⟩
  · exact ⟨true, CurveSystem.side_subset_region he hd i isConnected_Ioi self_notMem_Ioi
      (show 0 < coreSide true by simp [coreSide]) ⟨q, ⟨trivial, h⟩, rfl⟩⟩

/-- The regions beside a curve in a graph are those on the two sides of its band. -/
theorem card_ends_eq [DecidableEq (Set X)] {e : Fin C.numCurves → ℝ × ℝ → X}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
    (hd : Pairwise (Disjoint on fun i => range (e i))) (i : Fin C.numCurves) {P Q V : C.regions}
    (hnhds : ∀ x ∈ (C.curve i).range, (P : Set X) ∪ Q ∪ (C.curve i).range ∈ 𝓝 x)
    (hP : ((C.curve i).range ∩ closure (P : Set X)).Nonempty)
    (hQ : ((C.curve i).range ∩ closure (Q : Set X)).Nonempty) :
    (if (P : Set X) = V then 1 else 0) + (if (Q : Set X) = V then 1 else 0) =
      (if sideRegion (e := e) (i, true) = (V : Set X) then 1 else 0) +
        if sideRegion (e := e) (i, false) = (V : Set X) then 1 else (0 : ℕ) := by
  have hside : ∀ b, sideRegion (e := e) (i, b) = (P : Set X) ∨
      sideRegion (e := e) (i, b) = (Q : Set X) := by
    intro b
    have hx : C.curve i 0 ∈ (C.curve i).range := ⟨0, rfl⟩
    have hcont : Tendsto (fun s : ℝ => e i (0, coreSide b * s)) (𝓝[>] 0) (𝓝 (C.curve i 0)) := by
      have hc : Continuous fun s : ℝ => e i (0, coreSide b * s) :=
        (he i).1.contMDiff.continuous.comp
          (continuous_const.prodMk (continuous_const.mul continuous_id))
      have := hc.tendsto 0
      rw [mul_zero, (he i).2] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ :=
      ((hcont.eventually (hnhds _ hx)).and self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    have hsupp : e i (0, coreSide b * s) ∉ C.support := fun h =>
      mul_ne_zero (coreSide_ne_zero b) hs0.ne' ((CurveSystem.band_mem_support_iff he hd).1 h)
    have hmem : e i (0, coreSide b * s) ∈ sideRegion (e := e) (i, b) := by
      cases b
      · exact CurveSystem.side_subset_region he hd i isConnected_Iio self_notMem_Iio
          (show coreSide false < 0 by simp [coreSide])
          ⟨(0, coreSide false * s), ⟨trivial, by simpa [coreSide] using hs0⟩, rfl⟩
      · exact CurveSystem.side_subset_region he hd i isConnected_Ioi self_notMem_Ioi
          (show 0 < coreSide true by simp [coreSide])
          ⟨(0, coreSide true * s), ⟨trivial, by simpa [coreSide] using hs0⟩, rfl⟩
    rcases hs with (h | h) | h
    · exact .inl ((connectedComponentIn_eq hmem).trans
        (CurveSystem.eq_connectedComponentIn P.2 h).symm)
    · exact .inr ((connectedComponentIn_eq hmem).trans
        (CurveSystem.eq_connectedComponentIn Q.2 h).symm)
    · exact absurd (mem_iUnion.2 ⟨i, h⟩) hsupp
  have hreg : ∀ {R : C.regions}, ((C.curve i).range ∩ closure (R : Set X)).Nonempty →
      ∃ b, sideRegion (e := e) (i, b) = (R : Set X) := by
    rintro R ⟨y, ⟨t, rfl⟩, hy⟩
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := mem_closure_iff.1 hy _ (he i).1.isLocalDiffeomorph.isOpen_range
      ⟨(t, 0), (he i).2 t⟩
    have h0 : q.2 ≠ 0 := fun h => (CurveSystem.isConnected_region R.2).2 hq
      ((CurveSystem.band_mem_support_iff he hd).2 h)
    obtain ⟨b, hb⟩ := band_mem_sideRegion he hd i h0
    exact ⟨b, (connectedComponentIn_eq hb).trans
      (CurveSystem.eq_connectedComponentIn R.2 hq).symm⟩
  obtain ⟨bP, hbP⟩ := hreg hP
  obtain ⟨bQ, hbQ⟩ := hreg hQ
  rcases hside true with ht | ht <;> rcases hside false with hf | hf
  all_goals first
    | (rw [ht, hf]; done)
    | (rw [ht, hf, add_comm]; done)
    | (cases bP <;> cases bQ <;> simp_all)

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]

/-- The Euler characteristic of a region and the number of edge ends at it in a graph of the
regions have an even sum. -/
theorem even_regionChar_add_ends (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X)
    {l rt : Fin C.numCurves → C.regions}
    (hnhds : ∀ i, ∀ x ∈ (C.curve i).range,
      (l i : Set X) ∪ rt i ∪ (C.curve i).range ∈ 𝓝 x)
    (hcl : ∀ i, ((C.curve i).range ∩ closure (l i : Set X)).Nonempty ∧
      ((C.curve i).range ∩ closure (rt i : Set X)).Nonempty)
    (V : C.regions) {χ : ℤ} (hχ : HasEulerChar (V : Set X) χ) :
    Even (χ + ({i | l i = V}.ncard + {i | rt i = V}.ncard : ℕ)) := by
  classical
  obtain ⟨e, he, hd⟩ := C.exists_bands o
  obtain ⟨D⟩ := nonempty_bandCapping
    (S := ({ carrier := X, orientation := o } : ClosedOrientedManifold 2)) e (fun i => (he i).1) hd
  obtain ⟨x, hx⟩ := (CurveSystem.isConnected_region V.2).1.nonempty
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) D.surface.carrier
  set W := connectedComponent (D.toFun x)
  let U : TopologicalSpace.Opens D.surface.carrier := ⟨W, isOpen_connectedComponent⟩
  have : CompactSpace U :=
    isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := D.toFun x)).isCompact
  let T : ClosedOrientedManifold 2 :=
    { carrier := U, orientation := D.surface.orientation.restrict U }
  have : ConnectedSpace T.carrier :=
    Subtype.connectedSpace (isConnected_connectedComponent (x := D.toFun x))
  obtain ⟨χW, hχW, a, ha⟩ := exists_hasEulerChar_even T
  set PW := D.centres.filter (· ∈ W)
  have hdiff : W \ (PW : Set D.surface.carrier) =
      W \ (D.centres : Set D.surface.carrier) := by
    ext y
    simp [PW]
    tauto
  have hVc : (V : Set X) ⊆ coreCompl e :=
    (CurveSystem.isConnected_region V.2).2.trans_eq (CurveSystem.coreCompl_eq he).symm
  have hval : χ = χW - PW.card := hχ.unique
    (((HasEulerChar.diff_finset isOpen_connectedComponent PW
      (fun y hy => (Finset.mem_filter.1 hy).2) hχW).of_homeomorph
        (Homeomorph.setCongr
          (hdiff.trans (CurveSystem.image_region D he V.2 hx).symm))).of_homeomorph
          (D.homeomorphImage hVc).symm)
  -- a centre lies in the component exactly when its side is the region
  have hiff : ∀ k : Fin C.numCurves × Bool,
      D.disc k 0 ∈ W ↔ sideRegion (e := e) k = (V : Set X) := by
    rintro ⟨i, b⟩
    have hne : e i (0, coreSide b) ∉ C.support := fun h =>
      coreSide_ne_zero b ((CurveSystem.band_mem_support_iff he hd).1 h)
    have hD : D.toFun (e i (0, coreSide b)) =
        D.disc (i, b) (turnPolar (0, coreSide b * coreSide b)) :=
      D.toFun_band i b (0, coreSide b) (by rw [coreSide_mul_self]; norm_num)
    have hcomp : connectedComponent (D.toFun (e i (0, coreSide b))) =
        connectedComponent (D.disc (i, b) 0) :=
      (connectedComponent_eq ((isPreconnected_range
        (D.isLocalDiffeomorph_disc (i, b)).contMDiff.continuous).subset_connectedComponent
          ⟨0, rfl⟩ ⟨_, hD.symm⟩)).symm
    constructor
    · intro h
      have hW : D.toFun (e i (0, coreSide b)) ∈ W := by
        change _ ∈ connectedComponent (D.toFun x)
        rw [connectedComponent_eq h, ← hcomp]
        exact mem_connectedComponent
      have hcc : e i (0, coreSide b) ∈ coreCompl e := CurveSystem.coreCompl_eq he ▸ hne
      have hnc : D.toFun (e i (0, coreSide b)) ∉ (D.centres : Set D.surface.carrier) := by
        rw [BandCapping.coe_centres]
        exact D.mapsTo_toFun hcc
      obtain ⟨z, hz, hze⟩ := (CurveSystem.image_region D he V.2 hx).ge ⟨hW, hnc⟩
      have hzeq : z = e i (0, coreSide b) := by
        rw [← D.leftInvOn (hVc hz), hze, D.leftInvOn hcc]
      exact (CurveSystem.eq_connectedComponentIn V.2 (hzeq ▸ hz)).symm
    · intro h
      have hmem : e i (0, coreSide b) ∈ (V : Set X) :=
        h ▸ mem_connectedComponentIn (show _ ∈ C.supportᶜ from hne)
      have hW : D.toFun (e i (0, coreSide b)) ∈ W :=
        ((CurveSystem.image_region D he V.2 hx).le ⟨_, hmem, rfl⟩).1
      change _ ∈ connectedComponent (D.toFun x)
      rw [connectedComponent_eq hW, hcomp]
      exact mem_connectedComponent
  have hcard : PW.card =
      (Finset.univ.filter fun k : Fin C.numCurves × Bool =>
        sideRegion (e := e) k = (V : Set X)).card := by
    refine (Finset.card_bij (fun k _ => D.disc k 0) (fun k hk => ?_) (fun k _ k' _ h => ?_)
      fun c hc => ?_).symm
    · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (hiff k).2 (Finset.mem_filter.1 hk).2⟩
    · exact by_contra fun hne => disjoint_left.1 (D.disjoint_disc hne) (mem_range_self 0)
        ⟨0, h.symm⟩
    · obtain ⟨hc, hcW⟩ := Finset.mem_filter.1 hc
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff k).1 hcW⟩, rfl⟩
  have hends : {i | l i = V}.ncard + {i | rt i = V}.ncard = PW.card := by
    rw [hcard, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [Fintype.sum_bool]
    rw [← Finset.sum_congr rfl fun i _ =>
      card_ends_eq he hd i (V := V) (hnhds i) (hcl i).1 (hcl i).2,
      Finset.sum_add_distrib]
    simp only [← Finset.card_filter, Subtype.coe_inj]
    congr 1 <;> rw [← Set.ncard_coe_finset] <;> simp
  rw [hends, hval, sub_add_cancel]
  exact ⟨a, ha⟩

/-- The regions and the curves of a system on a connected closed oriented surface form a connected
graph whose colourings are those of the system and in which every region has as many edge ends as
its Euler characteristic, mod 2. -/
theorem exists_regionGraph_parity [ConnectedSpace X] (o : ManifoldOrientation (𝓡 2) X)
    (C : CurveSystem X) : ∃ l rt : Fin C.numCurves → C.regions,
      (∀ i, ∀ x ∈ (C.curve i).range, (l i : Set X) ∪ rt i ∪ (C.curve i).range ∈ 𝓝 x) ∧
      (∀ i, ((C.curve i).range ∩ closure (l i : Set X)).Nonempty ∧
        ((C.curve i).range ∩ closure (rt i : Set X)).Nonempty) ∧
      (∀ σ, C.IsColouring σ → ∀ i, ∀ x ∈ (l i : Set X), ∀ y ∈ (rt i : Set X),
        C.IsSideColours o σ i (σ x) (σ y) ∧ |σ x - σ y| = 1) ∧
      (∀ σ : X → ℤ, (∀ x ∉ C.support, ∀ y ∈ connectedComponentIn C.supportᶜ x, σ y = σ x) →
        (∀ i, ∀ x ∈ (l i : Set X), ∀ y ∈ (rt i : Set X), |σ x - σ y| = 1) → C.IsColouring σ) ∧
      (∀ v w, Relation.EqvGen (fun p q => ∃ i, l i = p ∧ rt i = q) v w) ∧
      ∀ (V : C.regions) (χ : ℤ), HasEulerChar (V : Set X) χ →
        Even (χ + ({i | l i = V}.ncard + {i | rt i = V}.ncard : ℕ)) := by
  classical
  obtain ⟨e, he, hd⟩ := C.exists_bands o
  choose l rt hside hnhds hl hr using C.exists_sides o
  obtain ⟨l', rt', hcl', -, -, hconn⟩ := C.exists_regionGraph o
  have hcl : ∀ i, ((C.curve i).range ∩ closure (l i : Set X)).Nonempty ∧
      ((C.curve i).range ∩ closure (rt i : Set X)).Nonempty := fun i =>
    ⟨⟨_, ⟨0, rfl⟩, hl i ⟨0, rfl⟩⟩, ⟨_, ⟨0, rfl⟩, hr i ⟨0, rfl⟩⟩⟩
  have hsupp : ∀ {i y}, y ∈ (C.curve i).range → y ∈ C.support := fun hy => mem_iUnion.2 ⟨_, hy⟩
  refine ⟨l, rt, hnhds, hcl, fun σ hσ i x hx y hy => ⟨hside i σ hσ x hx y hy, ?_⟩,
    fun σ hconst hstep => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun v w => ?_,
    fun V χ hχ => even_regionChar_add_ends o C hnhds hcl V hχ⟩
  · exact hσ.abs_sub_eq_one (hsupp ⟨0, rfl⟩) (mem_of_superset (hnhds i _ ⟨0, rfl⟩)
      (union_subset_union_right _ fun z hz => hsupp hz)) (hl i ⟨0, rfl⟩) (hr i ⟨0, rfl⟩) hx hy
  · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
    filter_upwards [C.isOpen_compl_support.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hx)] with y hy using hconst x hx y hy
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp⟩ := (CurveSystem.isConnected_region (l i).2).1.nonempty
    obtain ⟨q, hq⟩ := (CurveSystem.isConnected_region (rt i).2).1.nonempty
    have hreg : ∀ (P : C.regions), ∀ z ∈ (P : Set X), ∀ w ∈ (P : Set X), σ w = σ z :=
      fun P z hz w hw => hconst z ((CurveSystem.isConnected_region P.2).2 hz) w
        (CurveSystem.eq_connectedComponentIn P.2 hz ▸ hw)
    have hev : ∀ᶠ y in 𝓝[C.supportᶜ] x, σ y = σ p ∨ σ y = σ q := by
      filter_upwards [nhdsWithin_le_nhds (hnhds i x hi), self_mem_nhdsWithin] with y hy hyC
      rcases hy with (hy | hy) | hy
      · exact .inl (hreg _ p hp y hy)
      · exact .inr (hreg _ q hq y hy)
      · exact absurd (hsupp hy) hyC
    have hfreq : ∀ (P : C.regions), x ∈ closure (P : Set X) → ∀ z ∈ (P : Set X),
        ∃ᶠ y in 𝓝[C.supportᶜ] x, σ y = σ z := fun P hP z hz => by
      rw [frequently_nhdsWithin_iff]
      exact (mem_closure_iff_frequently.1 hP).mono fun y hy =>
        ⟨hreg P z hz y hy, (CurveSystem.isConnected_region P.2).2 hy⟩
    have hfl := hfreq _ (hl i hi) p hp
    have hfr := hfreq _ (hr i hi) q hq
    rcases (abs_eq zero_le_one).1 (hstep i p hp q hq) with h | h
    · refine ⟨σ q, hev.mono fun y hy => by omega, hfr, ?_⟩
      rwa [show σ q + 1 = σ p by omega]
    · refine ⟨σ p, hev.mono fun y hy => by omega, hfl, ?_⟩
      rwa [show σ p + 1 = σ q by omega]
  · -- the edges of any graph of the regions are edges or loops of this one
    refine Relation.EqvGen.rec (fun p q ⟨i, hip, hiq⟩ => ?_) (fun p => .refl p)
      (fun p q _ h => .symm _ _ h) (fun p q s _ _ h h' => .trans _ _ _ h h') (hconn v w)
    have hone : ∀ R : C.regions, ((C.curve i).range ∩ closure (R : Set X)).Nonempty →
        R = l i ∨ R = rt i := by
      rintro R ⟨z, hz, hzR⟩
      obtain ⟨y, hy, hyR⟩ := mem_closure_iff_nhds.1 hzR _ (hnhds i z hz)
      rcases hy with (hy | hy) | hy
      · exact .inl (Subtype.ext ((CurveSystem.eq_connectedComponentIn R.2 hyR).trans
          (CurveSystem.eq_connectedComponentIn (l i).2 hy).symm))
      · exact .inr (Subtype.ext ((CurveSystem.eq_connectedComponentIn R.2 hyR).trans
          (CurveSystem.eq_connectedComponentIn (rt i).2 hy).symm))
      · exact absurd (hsupp hy) ((CurveSystem.isConnected_region R.2).2 hyR)
    subst hip hiq
    rcases hone _ (hcl' i).1 with h | h <;> rcases hone _ (hcl' i).2 with h' | h' <;> rw [h, h']
    exacts [.refl _, .rel _ _ ⟨i, rfl, rfl⟩, .symm _ _ (.rel _ _ ⟨i, rfl, rfl⟩), .refl _]

end ConjectureProofs.SymplecticVolume

end
