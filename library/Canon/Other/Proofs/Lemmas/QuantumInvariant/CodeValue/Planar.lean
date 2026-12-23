import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CutSystem
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Planar.Paths
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.Swap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarDrawing

/-!
# Codes of families with cut systems are planar pairs

When the lower curves contain a maximal cut system, the regions of their complement are planar,
so every even choice of segments of the upper curves borders a colouring, and the code is planar.
With cut systems in both families it is a planar pair.

## Main results

* `Canon.Kuperberg.IsCrossingCode.isPlanar`, `Canon.Kuperberg.IsCrossingCode.isPlanarPair`.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

open SurfaceLink (sideSign sideSign_ne_zero)
open StringNet.PlanarWords (parity exists_follows)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A Boolean that is constant on connected sets missing a closed set has one value just beside
a piece of a curve near which this set is on the curve. -/
theorem exists_sideColour {χ : F → Bool} {Bad : Set F}
    (hχ : ∀ K : Set F, IsPreconnected K → Disjoint K Bad → ∀ x ∈ K, ∀ x' ∈ K, χ x = χ x')
    {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f) {γ : SimpleClosedCurve (𝓡 2) F}
    (hfc : ∀ t, f (t, 0) = γ t) {l u : ℝ}
    (hV : ∀ t ∈ Ioo l u, ∀ᶠ y in 𝓝 (γ t), y ∈ Bad → y ∈ γ.range) (L : Bool) :
    ∃ v, ∀ t ∈ Ioo l u, ∀ᶠ s in 𝓝[>] (0 : ℝ), χ (f (t, sideSign L * s)) = v := by
  classical
  have key : ∀ t, t ∈ Ioo l u → ∃ v, ∀ᶠ t' in 𝓝 t,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), χ (f (t', sideSign L * s)) = v := by
    intro t ht
    obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1
      ((hf.contMDiff.continuous.tendsto' ((t, 0) : ℝ × ℝ) (γ t) (hfc t)).eventually (hV t ht))
    let H : Set (ℝ × ℝ) := ball (t, 0) ρ ∩ {w | 0 < sideSign L * w.2}
    have hH : IsPreconnected (f '' H) :=
      ((convex_ball _ _).inter (convex_halfSpace_gt
        (LinearMap.isLinear (sideSign L • LinearMap.snd ℝ ℝ ℝ)) 0)).isPreconnected.image f
          hf.contMDiff.continuous.continuousOn
    have hd : Disjoint (f '' H) Bad := disjoint_left.2 fun z ⟨w, hw, hwz⟩ hz => by
      subst hwz
      obtain ⟨t', ht'⟩ := hρV hw.1 hz
      rw [← hfc] at ht'
      have := (hf.injective_mod _ _ ht').1
      simp only at this
      simpa [← this] using hw.2
    refine ⟨χ (f (t, sideSign L * (ρ / 2))), ?_⟩
    filter_upwards [ball_mem_nhds t hρ] with t' ht'
    filter_upwards [Ioo_mem_nhdsGT hρ] with s hs
    refine hχ _ hH hd _ ⟨(t', sideSign L * s), ⟨?_, ?_⟩, rfl⟩ _
      ⟨(t, sideSign L * (ρ / 2)), ⟨?_, ?_⟩, rfl⟩
    · rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨ht', ?_⟩
      cases L <;> simp [sideSign, abs_of_pos hs.1, hs.2]
    · cases L <;> simp [sideSign, hs.1]
    · rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hρ, ?_⟩
      cases L <;> simp [sideSign, abs_of_pos hρ, hρ]
    · cases L <;> simp [sideSign, half_pos hρ]
  choose! φ hφ using key
  rcases (Ioo l u).eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
  · exact ⟨false, fun t ht => absurd ht (he ▸ notMem_empty t)⟩
  refine ⟨φ t₀, fun t ht => ?_⟩
  have hc : ContinuousOn φ (Ioo l u) := fun x hx => by
    refine (ContinuousAt.congr (f := fun _ => φ x) continuousAt_const ?_).continuousWithinAt
    filter_upwards [hφ x hx, isOpen_Ioo.mem_nhds hx] with x' hx' hxI
    obtain ⟨s, hs, hs'⟩ := ((hx'.and (hφ x' hxI).self_of_nhds)).exists
    exact hs.symm.trans hs'
  rw [isPreconnected_Ioo.constant hc ht₀ ht]
  exact (hφ t ht).self_of_nhds

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F]
  {o : ManifoldOrientation (𝓡 2) F} {m m' n : ℕ} {a : Fin m → SimpleClosedCurve (𝓡 2) F}
  {b : Fin m' → SimpleClosedCurve (𝓡 2) F} {c : CrossingCode m' m n} {tA tB : Fin n → ℝ}

namespace Kuperberg.IsCrossingCode

/-- A code of transverse families of disjoint curves, the lower one containing a maximal cut
system, is planar. -/
theorem isPlanar (h : IsCrossingCode o a b c.upper c.lower c.isPositive tA tB)
    (ha : Pairwise (Disjoint on fun j => (a j).range))
    (hb : Pairwise (Disjoint on fun i => (b i).range)) (htr : ∀ i j, (a j).IsTransverse (b i))
    (hca : ContainsCutSystem a) : c.IsPlanar := by
  classical
  obtain ⟨g, x, hx⟩ := hca
  choose e he using hx
  let y : CutVertex g F :=
    { curve := a ∘ e
      isCutSystem := by
        have h' := x.isCutSystem
        simp only [IsCutSystem, comp_apply, he] at h' ⊢
        exact h'
      maximal := fun γ hγ => by
        simp only [comp_apply, he] at hγ ⊢
        exact x.maximal γ hγ }
  refine h.isSimple.isPlanar fun E hE => ?_
  choose f hf hfc hfs using fun j => exists_sideBand o (a j)
  choose r hr hrc hrs using fun i => exists_sideBand (-o) (b i)
  obtain ⟨q, χ, hqa, hqb, hconst, hflip⟩ :=
    h.exists_colour ha hb htr y (e := e) (fun _ => rfl) hr hrc E hE
  set Bad : Set F := {q} ∪ (⋃ j, (a j).range) ∪ ⋃ i, (b i).range with hBad
  have hχ : ∀ K : Set F, IsPreconnected K → Disjoint K Bad → ∀ z ∈ K, ∀ z' ∈ K, χ z = χ z' := by
    intro K hK hd
    simp only [hBad, disjoint_union_right, disjoint_singleton_right, disjoint_iUnion_right] at hd
    exact hconst K hK hd.1.1 hd.1.2 fun i p _ _ =>
      (hd.2 i).mono_right (image_subset_range _ _)
  choose jl hjl using fun p => (h.existsUnique_lower p).exists
  choose iu hiu using fun p => (h.existsUnique_upper p).exists
  -- near a point of one curve the bad points are on it, if it is on no other one
  have hnear : ∀ (γ : SimpleClosedCurve (𝓡 2) F) (z : F), z ≠ q →
      (∀ j, (a j) ≠ γ → z ∉ (a j).range) → (∀ i, b i ≠ γ → z ∉ (b i).range) →
        ∀ᶠ w in 𝓝 z, w ∈ Bad → w ∈ γ.range := by
    intro γ z hzq hza hzb
    have h1 : ∀ j, ∀ᶠ w in 𝓝 z, w ∈ (a j).range → w ∈ γ.range := fun j => by
      rcases eq_or_ne (a j) γ with hj | hj
      · exact Eventually.of_forall fun w hw => hj ▸ hw
      · exact ((a j).isCompact_range.isClosed.isOpen_compl.eventually_mem (hza j hj)).mono
          fun w hw hw' => absurd hw' hw
    have h2 : ∀ i, ∀ᶠ w in 𝓝 z, w ∈ (b i).range → w ∈ γ.range := fun i => by
      rcases eq_or_ne (b i) γ with hi | hi
      · exact Eventually.of_forall fun w hw => hi ▸ hw
      · exact ((b i).isCompact_range.isClosed.isOpen_compl.eventually_mem (hzb i hi)).mono
          fun w hw hw' => absurd hw' hw
    filter_upwards [eventually_all.2 h1, eventually_all.2 h2,
      isOpen_compl_singleton.eventually_mem (show z ∈ ({q}ᶜ : Set F) from hzq)] with w h1 h2 h3 hw
    rcases hw with (hw | hw) | hw
    · exact absurd hw h3
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hw
      exact h1 j hj
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exact h2 i hi
  have hbne : ∀ {i k}, b k ≠ b i → k ≠ i := fun hk e' => hk (e' ▸ rfl)
  have hane : ∀ {j k}, a k ≠ a j → k ≠ j := fun hk e' => hk (e' ▸ rfl)
  -- the colours beside the segments
  choose segCol hsegCol using fun p R => exists_sideColour hχ (hr (iu p)) (hrc (iu p))
    (l := tB p) (u := c.segmentEnd tB p)
    (fun t ht => hnear _ _ (fun e' => hqb (iu p) ⟨t, e'⟩)
      (fun j _ => h.notMem_range_of_segment (hiu p) ht j)
      fun i hi => fun hm => disjoint_left.1 (hb (hbne hi)) hm ⟨t, rfl⟩) R
  have hmid : ∀ p, (tB p + c.segmentEnd tB p) / 2 ∈ Ioo (tB p) (c.segmentEnd tB p) := fun p => by
    have := (h.segment_spec (hiu p)).2.1
    constructor <;> linarith
  have hswitch : ∀ p, segCol p true = xor (segCol p false) (E p) := by
    intro p
    set u₀ := (tB p + c.segmentEnd tB p) / 2
    have h1 := hsegCol p true u₀ (hmid p)
    have h2 := hsegCol p false u₀ (hmid p)
    simp only [sideSign, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul] at h1 h2
    cases hEp : E p
    · -- an unchosen segment is in one region
      have hop : ∀ᶠ w in 𝓝 (r (iu p) (u₀, 0)), w ∈ Bad → w ∈ (b (iu p)).range := by
        rw [hrc]
        exact hnear _ _ (fun e' => hqb (iu p) ⟨u₀, e'⟩)
          (fun j _ => h.notMem_range_of_segment (hiu p) (hmid p) j)
          fun i hi => fun hm => disjoint_left.1 (hb (hbne hi)) hm ⟨u₀, rfl⟩
      have hout : r (iu p) (u₀, 0) ∈ ({q} ∪ ⋃ j, (a j).range)ᶜ := by
        rw [hrc]
        rintro (hm | hm)
        · exact hqb (iu p) ⟨u₀, hm⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
          exact h.notMem_range_of_segment (hiu p) (hmid p) j hj
      have hclosed : IsClosed ({q} ∪ ⋃ j, (a j).range) :=
        isClosed_singleton.union (isClosed_iUnion_of_finite fun j => (a j).isCompact_range.isClosed)
      obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1
        (((hr (iu p)).contMDiff.continuous.continuousAt (x := (u₀, (0 : ℝ)))).eventually
          (hop.and (hclosed.isOpen_compl.eventually_mem hout)))
      obtain ⟨d, hd, hdρ, hdm⟩ : ∃ d > 0, d < ρ ∧ d < (c.segmentEnd tB p - tB p) / 2 := by
        obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hρ (half_pos (sub_pos.2
          (h.segment_spec (hiu p)).2.1)))
        exact ⟨d, hd, lt_min_iff.1 hd'⟩
      set B := ball ((u₀, 0) : ℝ × ℝ) d
      have hB : ∀ w ∈ B, |w.1 - u₀| < d ∧ w ∈ ball ((u₀, 0) : ℝ × ℝ) ρ := fun w hw =>
        ⟨(le_max_left _ _).trans_lt hw, ball_subset_ball hdρ.le hw⟩
      have hsame : ∀ w ∈ B, ∀ w' ∈ B, χ (r (iu p) w) = χ (r (iu p) w') := fun w hw w' hw' => by
        refine hconst _ ((convex_ball _ _).isPreconnected.image _
          (hr (iu p)).contMDiff.continuous.continuousOn) ?_ (fun j => ?_) (fun i p' hp' hEp' => ?_)
          _ (mem_image_of_mem _ hw) _ (mem_image_of_mem _ hw')
        · rintro ⟨v, hv, e'⟩
          exact (hρV (hB v hv).2).2 (.inl e')
        · refine disjoint_left.2 ?_
          rintro _ ⟨v, hv, rfl⟩ hm
          exact (hρV (hB v hv).2).2 (.inr (mem_iUnion.2 ⟨j, hm⟩))
        · refine disjoint_left.2 ?_
          rintro _ ⟨v, hv, rfl⟩ ⟨t, ht, e'⟩
          have hbad : r (iu p) v ∈ (b (iu p)).range :=
            (hρV (hB v hv).2).1 (.inr (mem_iUnion.2 ⟨i, t, e'⟩))
          obtain rfl : i = iu p := by_contra fun hi => disjoint_left.1 (hb hi) ⟨t, e'⟩ hbad
          rw [← hrc] at e'
          obtain ⟨-, k, hk⟩ := (hr (iu p)).injective_mod _ _ e'
          have hv' := abs_lt.1 (hB v hv).1
          simp only [u₀] at hv'
          have hu : t + k ∈ Ioo (tB p) (c.segmentEnd tB p) := by
            simp only at hk
            rw [← hk]
            constructor <;> linarith
          obtain rfl := (h.eq_of_mem_segments hp' (hiu p) ht hu).1
          simp [hEp] at hEp'
      obtain ⟨s, hs1, hs2, hs⟩ := (h1.and (h2.and (Ioo_mem_nhdsGT hd))).exists
      rw [← hs1, ← hs2, Bool.xor_false]
      refine hsame _ ?_ _ ?_ <;>
        simp [B, mem_ball, Prod.dist_eq, abs_of_pos hs.1, hs.2, hd]
    · obtain ⟨s, hs1, hs2, hs⟩ := (h1.and (h2.and (hflip _ p (hiu p) hEp))).exists
      rw [← hs1, ← hs2]
      revert hs
      cases χ (r (iu p) (u₀, s)) <;> cases χ (r (iu p) (u₀, -s)) <;> simp
  -- the colour in each quarter at a crossing
  have hcorner : ∀ p j, p ∈ c.lower j → ∀ L R, ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
      χ (f j (tA p + sideSign (R == c.isPositive p) * v, sideSign L * s)) =
        segCol (c.sideEnd L p).1 R := by
    intro p j hj L R
    set i := iu p
    have hP : a j (tA p) = b i (tB p) := (h.eq_point i j p (hiu p) hj).symm
    have hspan := htr i j (tA p) (tB p) hP
    have hind : LinearIndependent ℝ ![(a j).velocity (tA p), (b i).velocity (tB p)] := by
      refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
      rw [Matrix.range_cons_cons_empty]
      exact hspan.ge
    have hfs' : ∀ᶠ v in 𝓝[≠] (0 : ℝ),
        (0 < bandHeight (f j) (b i (tB p + v)) ↔ (0 < v ↔ c.isPositive p = true)) := by
      filter_upwards [hfs j (b i) (htr i j) (tA p) (tB p) hP] with v hv
      rw [hv.2.2, h.isPositive_iff i j p (hiu p) hj]
    have hrs' : ∀ᶠ v in 𝓝[≠] (0 : ℝ),
        (0 < bandHeight (r i) (a j (tA p + v)) ↔ (0 < v ↔ c.isPositive p = true)) := by
      filter_upwards [hrs i (a j) (htr i j).symm (tB p) (tA p) hP.symm] with v hv
      rw [hv.2.2, h.isPositive_iff i j p (hiu p) hj, ManifoldOrientation.neg_orient, ← hP,
        isPositiveFrame_swap_neg]
    set C : Set F := {q} ∪ (⋃ k ∈ ({j}ᶜ : Set (Fin m)), (a k).range) ∪
      ⋃ k ∈ ({i}ᶜ : Set (Fin m')), (b k).range with hC
    have hCc : IsClosed C := (isClosed_singleton.union
      ((toFinite _).isClosed_biUnion fun k _ => (a k).isCompact_range.isClosed)).union
        ((toFinite _).isClosed_biUnion fun k _ => (b k).isCompact_range.isClosed)
    have hPC : a j (tA p) ∈ Cᶜ := by
      rintro ((hm | hm) | hm)
      · exact hqa j ⟨tA p, hm⟩
      · obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 (ha hk) hk' ⟨tA p, rfl⟩
      · obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 (hb hk) hk' ⟨tB p, hP.symm⟩
    obtain ⟨Q, hQ, hQev⟩ := exists_quadrants hP hind (hf j) (hfc j) (hr i) (hrc i)
      (c.isPositive p) hfs' hrs' hCc.isOpen_compl hPC
    have hQd : Disjoint (Q L R) Bad := disjoint_left.2 fun w hw hm => by
      obtain ⟨hwC, hwc⟩ := (hQ L R).2 hw
      simp only [hC, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hwC
      rcases hm with (hm | hm) | hm
      · exact hwC.1.1 hm
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
        exact (eq_or_ne k j).elim (fun e' => hwc (.inl (e' ▸ hk))) fun hne => hwC.1.2 k hne hk
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
        exact (eq_or_ne k i).elim (fun e' => hwc (.inr (e' ▸ hk))) fun hne => hwC.2 k hne hk
    have hseg : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
        χ (r i (tB p + sideSign (L == c.isPositive p) * v, sideSign R * s)) =
          segCol (c.sideEnd L p).1 R := by
      cases hτ : (L == c.isPositive p)
      · -- the segment that ends here
        set p₀ := c.nextUpper.symm p with hp₀
        have hnx : c.nextUpper p₀ = p := Equiv.apply_symm_apply _ _
        have hi₀ : iu p₀ = i :=
          ((h.existsUnique_upper p).unique (hiu p) (hnx ▸ (h.segment_spec (hiu p₀)).1)).symm
        have hend : c.segmentEnd tB p₀ = tB p + if tB p₀ < tB p then 0 else 1 := by
          rw [CrossingCode.segmentEnd, hnx]
        have hlt := (h.segment_spec (hiu p₀)).2.1
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with v hv
        filter_upwards [hsegCol p₀ R (c.segmentEnd tB p₀ - v)
          ⟨by linarith [hv.2], by linarith [hv.1]⟩] with s hs
        rw [CrossingCode.sideEnd, hτ, cond_false, ← hp₀, ← hs, hi₀, hend]
        split_ifs with hlt'
        · simp [sideSign]; ring_nf
        · rw [show tB p + 1 - v = tB p + sideSign false * v + 1 by simp [sideSign]; ring,
            (hr i).periodic]
      · have hlt := (h.segment_spec (hiu p)).2.1
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with v hv
        filter_upwards [hsegCol p R (tB p + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩] with s hs
        simpa [CrossingCode.sideEnd, hτ, sideSign] using hs
    filter_upwards [hQev, hseg] with v hv hv'
    obtain ⟨s', hs', hs''⟩ := ((hv L R).2.and hv').exists
    filter_upwards [(hv L R).1] with s hs
    rw [hχ _ (hQ L R).1 hQd _ hs _ hs']
    exact hs''
  -- neighbours along a lower curve
  have hgap : ∀ j L (k : ℕ) (hk : k + 1 < (c.lower j).length),
      segCol (c.sideEnd L (c.lower j)[k]).1 (c.isPositive (c.lower j)[k]) =
        segCol (c.sideEnd L (c.lower j)[k + 1]).1 (!c.isPositive (c.lower j)[k + 1]) := by
    intro j L k hk
    set p := (c.lower j)[k]
    set p' := (c.lower j)[k + 1]
    have hlt : tA p < tA p' :=
      List.pairwise_iff_getElem.1 (h.pairwise_lower j) k (k + 1) _ hk k.lt_succ_self
    obtain ⟨v, hv⟩ := exists_sideColour hχ (hf j) (hfc j) (l := tA p) (u := tA p')
      (fun t ht => hnear _ _ (fun e' => hqa j ⟨t, e'⟩)
        (fun j' hj' => fun hm => disjoint_left.1 (ha (hane hj')) hm ⟨t, rfl⟩)
        fun i _ => h.notMem_range_of_lowerGap hk ht i) L
    have hsp := hcorner p j (List.getElem_mem _) L (c.isPositive p)
    have hsp' := hcorner p' j (List.getElem_mem _) L (!c.isPositive p')
    obtain ⟨d, hd, hd', hdI⟩ := (hsp.and (hsp'.and (Ioo_mem_nhdsGT (sub_pos.2 hlt)))).exists
    have e1 : sideSign (c.isPositive p == c.isPositive p) = 1 := by simp [sideSign]
    have e2 : sideSign ((!c.isPositive p') == c.isPositive p') = -1 := by
      cases c.isPositive p' <;> simp [sideSign]
    rw [e1, one_mul] at hd
    rw [e2, neg_one_mul] at hd'
    obtain ⟨s, hs1, hs2⟩ :=
      (hd.and (hv (tA p + d) ⟨by linarith [hdI.1], by linarith [hdI.2]⟩)).exists
    obtain ⟨s', hs1', hs2'⟩ :=
      (hd'.and (hv (tA p' + -d) ⟨by linarith [hdI.2], by linarith [hdI.1]⟩)).exists
    rw [← hs1, hs2, ← hs2', hs1']
  refine ⟨fun d => segCol d.1 (!d.2), fun d => ?_, fun j L => ?_⟩
  · obtain ⟨p, _ | _⟩ := d <;>
      simp only [TangleEnd.flip, Bool.not_false, Bool.not_true, hswitch p] <;>
      cases segCol p false <;> cases E p <;> rfl
  · refine exists_follows (hE j L) fun k hk => ?_
    have hswitch' : ∀ p b, segCol p b = xor (segCol p (!b)) (E p) := fun p b => by
      cases b <;> simp only [Bool.not_false, Bool.not_true, hswitch p] <;> cases segCol p false <;>
        cases E p <;> rfl
    cases L
    · simp only [CrossingCode.sideWord, cond_false, List.length_map] at hk
      simp only [CrossingCode.sideWord, cond_false, List.getElem_map]
      rw [hswitch' _ (!(c.sideEnd false _).2)]
      congr 1
      have := hgap j false k hk
      generalize (c.lower j)[k] = p, (c.lower j)[k + 1] = p' at this ⊢
      revert this
      simp only [CrossingCode.sideEnd]
      cases c.isPositive p <;> cases c.isPositive p' <;> simp +contextual
    · simp only [CrossingCode.sideWord, cond_true, List.length_map, List.length_reverse] at hk
      simp only [CrossingCode.sideWord, cond_true, List.getElem_map, List.getElem_reverse]
      rw [hswitch' _ (!(c.sideEnd true _).2)]
      congr 1
      have := hgap j true ((c.lower j).length - 1 - (k + 1)) (by omega)
      simp only [show (c.lower j).length - 1 - (k + 1) + 1 = (c.lower j).length - 1 - k by omega]
        at this
      generalize (c.lower j)[(c.lower j).length - 1 - k] = p,
        (c.lower j)[(c.lower j).length - 1 - (k + 1)] = p' at this ⊢
      revert this
      simp only [CrossingCode.sideEnd]
      cases c.isPositive p <;> cases c.isPositive p' <;> simp +contextual

/-- A code of transverse families of disjoint curves, each containing a maximal cut system, is a
planar pair. -/
theorem isPlanarPair (h : IsCrossingCode o a b c.upper c.lower c.isPositive tA tB)
    (ha : Pairwise (Disjoint on fun j => (a j).range))
    (hb : Pairwise (Disjoint on fun i => (b i).range)) (htr : ∀ i j, (a j).IsTransverse (b i))
    (hca : ContainsCutSystem a) (hcb : ContainsCutSystem b) : c.IsPlanarPair :=
  ⟨h.isPlanar ha hb htr hca,
    h.swap.isPlanar (c := c.swap) hb ha (fun j i => (htr i j).symm) hcb⟩

end Kuperberg.IsCrossingCode

end Canon
