import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FlatBlocks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamFamily
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPicture
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.VertexSpan

/-!
# Diagrams with given numbers of crossings

With at least two curves, every transversal diagram is a combination of standard ones, and these
have in each region of the complement a picture in a plane with two punctures. So the diagrams with
given numbers of crossings and signs span a line modulo fewer crossings, and lie below it when the
numbers at the sides of some region are inadmissible.

## Main results

* `Canon.exists_line_of_standard`
* `Canon.SimpleDiagram.IsPantsDecomposition.exists_vector_span_of_one_lt`
* `Canon.SimpleDiagram.IsPantsDecomposition.mem_crossingSpan_of_not_isAdmissibleTriple`
-/

noncomputable section

open Set Function Complex
open scoped Manifold ContDiff Real

namespace Canon

open Skein (thickeningOrientation)

/-- A picture is one to any smaller depth. -/
lemma IsSlitPicture.mono {F : Type*} [TopologicalSpace F] {ψ : ℂ → F} {ρ ρ' : ℝ}
    {n : Fin 3 → ℕ} {a : ∀ l, Fin (n l) → ℝ} {X : Set F} (h : IsSlitPicture ψ ρ a X) (hρ : 0 < ρ')
    (hle : ρ' ≤ ρ) : IsSlitPicture ψ ρ' a X :=
  ⟨hρ, hle.trans h.le, h.isClosed, h.abs_lt, h.injective, h.mem_plane,
    fun l r t hr hr' => h.ends l r t hr (hr'.trans hle)⟩

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] {o : ManifoldOrientation (𝓡 2) F} {genera : List ℕ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (thickeningOrientation o) (standardHandlebodyOrientation genera) c)
  {K : Type*} [Field K] {A : Kˣ} {P : SimpleDiagram (𝓡 2) F}
  {b : Fin P.numComponents → ℝ × ℝ → F}
  (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
  {k : ℕ} {C : Fin k → PantsChart P b} {S : Fin (k * 2) → Seam P b}
  (hC : ∀ x ∉ P.support,
    ∃! j, P.sideRegion b ((C j).side 0) = connectedComponentIn P.supportᶜ x)
  (hax : ∀ j (i : Fin 2), (S (finProdFinEquiv (j, i))).axis =
    (C j).toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] i * z.re})

include hb hbd hC hax in
/-- **One class of standard diagrams.** Standard diagrams with given numbers of strands and signs
lie on a line modulo fewer crossings: outside discs about the regions they agree, and inside, if no
disc joins two strands of one end, they join the strands alike. -/
theorem exists_line_of_standard [Nonempty F] (hA : -(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 ≠ 0)
    (m : Fin P.numComponents → ℕ) (σ : BHMVPlanar.Hole genera → ℤˣ) :
    ∃ w, ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval),
      L.IsStandardAt P b (fun i => rowPositions (m i)) S → collarSigns c L = σ →
      collarVector hc K A (SkeinModule.mk _ K A L) ∈
        (K ∙ w) ⊔ crossingSpan hc K A P σ (· < m) := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  by_cases hall : ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval),
      L.IsStandardAt P b (fun i => rowPositions (m i)) S → collarSigns c L = σ →
      collarVector hc K A (SkeinModule.mk _ K A L) ∈ crossingSpan hc K A P σ (· < m)
  · exact ⟨0, fun L hL hs => Submodule.mem_sup_right (hall L hL hs)⟩
  simp only [not_forall] at hall
  obtain ⟨L₀, hL₀, hs₀, hout₀⟩ := hall
  refine ⟨collarVector hc K A (SkeinModule.mk _ K A L₀), fun L hL hs => ?_⟩
  by_cases hout : collarVector hc K A (SkeinModule.mk _ K A L) ∈ crossingSpan hc K A P σ (· < m)
  · exact Submodule.mem_sup_right hout
  have hx : ∀ i j, |rowPositions (m i) j| < 1 / 8 := fun i j =>
    abs_rowPositions_lt j (by norm_num)
  have hxi : ∀ i, Injective (rowPositions (m i)) := fun i => (strictMono_rowPositions _).injective
  obtain ⟨x₀⟩ := ‹Nonempty F›
  have hax' : ∀ {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)},
      L.IsStandardAt P b (fun i => rowPositions (m i)) S → ∀ j (i : Fin 2),
      Disjoint L.shadow ((C j).toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] i * z.re}) :=
    fun hL j i => hax j i ▸ hL.disjoint_axis _
  choose ρ hρw hpic using fun j => (C j).exists_isSlitPicture hx hL.isStraightAt one_pos hxi
    (hax' hL j)
  choose ρ₀ _ hpic₀ using fun j => (C j).exists_isSlitPicture hx hL₀.isStraightAt one_pos hxi
    (hax' hL₀ j)
  have hS : ∀ j, IsSlitPicture (C j).toFun (min (ρ j) (ρ₀ j))
      (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L.shadow := fun j =>
    (hpic j).mono (lt_min (hpic j).pos (hpic₀ j).pos) (min_le_left _ _)
  have hS₀ : ∀ j, IsSlitPicture (C j).toFun (min (ρ j) (ρ₀ j))
      (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L₀.shadow := fun j =>
    (hpic₀ j).mono (lt_min (hpic j).pos (hpic₀ j).pos) (min_le_right _ _)
  have hcont : ∀ j z, z ≠ -1 → z ≠ 1 → ContinuousAt (C j).toFun z := fun j z h h' =>
    ((C j).isLocalDiffeomorphAt z h h').contMDiffAt.continuousAt
  -- two radii that serve for both links in all regions
  obtain ⟨c', r, hc', hcr, hr1, hR', hR₀', hR, hR₀⟩ : ∃ c' r, 0 < c' ∧ c' < r ∧ r < 1 ∧
      (∀ j, IsSlitRadius (C j).toFun (min (ρ j) (ρ₀ j))
        (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L.shadow c') ∧
      (∀ j, IsSlitRadius (C j).toFun (min (ρ j) (ρ₀ j))
        (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L₀.shadow c') ∧
      (∀ j, IsSlitRadius (C j).toFun (min (ρ j) (ρ₀ j))
        (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L.shadow r) ∧
      ∀ j, IsSlitRadius (C j).toFun (min (ρ j) (ρ₀ j))
        (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L₀.shadow r := by
    choose a ha0 ha1 ha using fun j => (hS j).exists_isSlitRadius (hcont j)
    choose a₀ _ ha₀1 ha₀ using fun j => (hS₀ j).exists_isSlitRadius (hcont j)
    obtain ⟨u, hu0, hu1, hu⟩ : ∃ u, 0 < u ∧ u < 1 ∧ ∀ j, a j ≤ u ∧ a₀ j ≤ u := by
      rcases isEmpty_or_nonempty (Fin k) with h | h
      · exact ⟨1 / 2, by norm_num, by norm_num, fun j => h.elim j⟩
      · obtain ⟨j, hj⟩ := Finite.exists_max fun j => max (a j) (a₀ j)
        exact ⟨_, lt_max_of_lt_left (ha0 j), max_lt (ha1 j) (ha₀1 j), fun i =>
          ⟨(le_max_left _ _).trans (hj i), (le_max_right _ _).trans (hj i)⟩⟩
    refine ⟨(2 * u + 1) / 3, (u + 2) / 3, by linarith, by linarith, by linarith,
      fun j => ha j _ ?_ ?_, fun j => ha₀ j _ ?_ ?_, fun j => ha j _ ?_ ?_,
      fun j => ha₀ j _ ?_ ?_⟩ <;> linarith [(hu j).1, (hu j).2]
  choose ε W hW _ using fun j => exists_slitWindow finrank_euclideanSpace_fin o
    (C j).isLocalDiffeomorphAt (C j).injOn (hc'.trans hcr) hr1
  have hrange : ∀ j, range (W j).base ⊆ P.sideRegion b ((C j).side 0) := fun j => by
    rw [(hW j).range_base, ← (C j).image_eq]
    exact image_mono doubleSlitPlane_subset_compl
  have hregion : ∀ {j y}, y ∈ P.sideRegion b ((C j).side 0) →
      P.sideRegion b ((C j).side 0) = connectedComponentIn P.supportᶜ y := fun hy =>
    connectedComponentIn_eq hy
  have hdisj : Pairwise (Disjoint on fun j => (W j).closedDisc 1) := fun j j' hjj =>
    disjoint_left.2 fun y hy hy' => hjj <| by
      have h := hrange j ((W j).closedDisc_subset_range 1 hy)
      have h' := hrange j' ((W j').closedDisc_subset_range 1 hy')
      exact (hC y (connectedComponentIn_subset _ _ h)).unique (hregion h) (hregion h')
  set q := ballScale c' / ballScale r
  have hsub : ∀ {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)},
      L.IsStandardAt P b (fun i => rowPositions (m i)) S →
      L'.IsStandardAt P b (fun i => rowPositions (m i)) S →
      (∀ j, IsSlitPicture (C j).toFun (min (ρ j) (ρ₀ j))
        (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L.shadow) →
      (∀ j, IsSlitPicture (C j).toFun (min (ρ j) (ρ₀ j))
        (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L'.shadow) →
      (∀ j, IsSlitRadius (C j).toFun (min (ρ j) (ρ₀ j))
        (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L.shadow c') →
      L.shadow \ ⋃ j, (W j).closedDisc q ⊆ L'.shadow := by
    rintro L L' hL hL' hS hS' hR' y ⟨hy, hyn⟩
    by_cases hP : y ∈ P.support
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hP
      rw [← (hb i).2] at hy ⊢
      exact (hL'.isStraightAt i t 0 (by simp)).2 ((hL.isStraightAt i t 0 (by simp)).1 hy)
    obtain ⟨j, hj, -⟩ := hC y hP
    obtain ⟨z, hz, rfl⟩ := (C j).image_eq.ge (hj ▸ mem_connectedComponentIn hP)
    have hz' : z ≠ -1 ∧ z ≠ 1 := by simpa [not_or] using hz
    refine (hW j).sdiff_closedDisc_subset (hS' j) (hR' j) ⟨⟨hy, ?_⟩, fun h => hyn
      (mem_iUnion.2 ⟨j, h⟩)⟩
    rw [(hW j).range_base]
    exact ⟨z, (hS j).mem_plane z hz'.1 hz'.2 hy, rfl⟩
  have hblk : ∀ {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)},
      L.IsStandardAt P b (fun i => rowPositions (m i)) S → collarSigns c L = σ →
      collarVector hc K A (SkeinModule.mk _ K A L) ∉ crossingSpan hc K A P σ (· < m) →
      ∀ {j}, IsSlitPicture (C j).toFun (min (ρ j) (ρ₀ j))
        (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L.shadow →
      IsSlitRadius (C j).toFun (min (ρ j) (ρ₀ j))
        (fun l i => (C j).turn l * rowPositions (m ((C j).side l).1) i) L.shadow r →
      ∀ y ∈ (W j).rim L, ∀ z ∈ (W j).rim L, (W j).IsJoined L y z →
        slitBlock ((W j).rimPlace y) = slitBlock ((W j).rimPlace z) → z = y :=
    fun {L} hL hs hout {j} hS hR => (((C j).mem_crossingSpan_or_blocks hx hL.isStraightAt hc hA
      hb hbd hxi hL.isTransverseFlat.1 one_pos ((min_le_left _ _).trans (hρw j)) hS hR
      (hW j)).resolve_left (hs.symm ▸ hout))
  have hflat := hL.isTransverseFlat.1
  have hflat₀ := hL₀.isTransverseFlat.1
  obtain ⟨t, -, ht⟩ := hflat.exists_smul_mk_eq_of_blocks (K := K) (A := A)
    finrank_euclideanSpace_fin hA hdisj (ballScale_div_sq_lt_one hc'.le hcr hr1)
    (fun _ => monotone_slitBlock) x₀ hflat₀
    (Subset.antisymm (fun y hy => ⟨hsub hL hL₀ hS hS₀ hR' hy, hy.2⟩)
      fun y hy => ⟨hsub hL₀ hL hS₀ hS hR₀' hy, hy.2⟩)
    (fun j => (hW j).isTransverseToRim (hS j) (hR j) hflat.isRegularShadow.immersed)
    (fun j => (hW j).isTransverseToRim (hS₀ j) (hR₀ j) hflat₀.isRegularShadow.immersed)
    (fun j y hy => (hW j).invFun_ne_pole (hS j) (hR j) hy)
    (fun j => hblk hL hs hout (hS j) (hR j)) fun j => hblk hL₀ hs₀ hout₀ (hS₀ j) (hR₀ j)
  rw [ht, map_smul]
  exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

include hc in
/-- **One class for given numbers of crossings.** With at least two curves, the transversal diagrams
with given numbers of crossings and signs span a line modulo fewer crossings. -/
theorem SimpleDiagram.IsPantsDecomposition.exists_vector_span_of_one_lt [ConnectedSpace F]
    (hP : P.IsPantsDecomposition) (hn : 1 < P.numComponents)
    {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion genera}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i))
    (hA : -(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 ≠ 0) (m : Fin P.numComponents → ℕ)
    (σ : BHMVPlanar.Hole genera → ℤˣ) :
    ∃ w, ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval), L.IsTransverseFlat P →
      collarSigns c L = σ → crossingNumbers P L = m →
        collarVector hc K A (SkeinModule.mk _ K A L) ∈
          (K ∙ w) ⊔ crossingSpan hc K A P σ (· < m) := by
  obtain ⟨b₀, hb₀, hbd₀⟩ := P.exists_bands o
  obtain ⟨b, hb, hbd, -, -, k, C, S, hS, hC, hax⟩ := hP.exists_seamFamily o hn hb₀ hbd₀
  obtain ⟨w, hw⟩ :=
    exists_line_of_standard hc hb hbd hC (fun j i => (hax j i).2.2.1) hA m σ (K := K) (A := A)
  exact ⟨w, fun L hL hσ hm => collarVector_mem_of_standard finrank_euclideanSpace_fin
    (fun i => (hb i).1) (fun i => (hb i).2) hbd hd hS hL hm fun L' hL' hs =>
      hw L' hL' (hs.trans hσ)⟩

include hc in
/-- **An inadmissible region.** A transversal diagram whose numbers of crossings at the three
sides of a region are not admissible is a combination of diagrams with fewer crossings. -/
theorem SimpleDiagram.IsPantsDecomposition.mem_crossingSpan_of_not_isAdmissibleTriple
    [ConnectedSpace F] (hP : P.IsPantsDecomposition) (hn : 1 < P.numComponents)
    {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion genera}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i)) {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : K) N) {b₀ : Fin P.numComponents → ℝ × ℝ → F}
    (hb₀ : ∀ i, IsAnnularBand (𝓡 2) (b₀ i) ∧ ∀ t, b₀ i (t, 0) = P.component i t)
    (hbd₀ : Pairwise (Disjoint on fun i => Set.range (b₀ i)))
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsTransverseFlat P)
    (hm : ∀ i, Even (crossingNumbers P L i) ∧ crossingNumbers P L i ≤ N - 2)
    {q : Fin 3 → Fin P.numComponents × Bool} (hq : Injective q)
    (hqs : ∀ l, P.sideRegion b₀ (q l) = P.sideRegion b₀ (q 0))
    (hadm : ¬ IsAdmissibleTriple N (crossingNumbers P L (q 0).1) (crossingNumbers P L (q 1).1)
      (crossingNumbers P L (q 2).1)) :
    collarVector hc K A (SkeinModule.mk _ K A L) ∈
      crossingSpan hc K A P (collarSigns c L) (· < crossingNumbers P L) := by
  obtain ⟨b, hb, hbd, -, hreg, k, C, S, hS, hC, hax⟩ := hP.exists_seamFamily o hn hb₀ hbd₀
  have hmem : b (q 0).1 (0, bif (q 0).2 then 1 else -1) ∉ P.support :=
    band_notMem_support hb hbd (q 0).1 (by cases (q 0).2 <;> simp)
  obtain ⟨j, hj, -⟩ := hC _ hmem
  change P.sideRegion b ((C j).side 0) = P.sideRegion b (q 0) at hj
  have hside : ∀ l, ∃ l', (C j).side l' = q l := fun l => (C j).range_side.ge
    (show P.sideRegion b (q l) = P.sideRegion b ((C j).side 0) by
      rw [hreg, hqs, ← hreg, hj])
  choose τ hτ using hside
  have hτi : Injective τ := fun l l' h => hq (by rw [← hτ, h, hτ])
  refine collarVector_mem_of_standard finrank_euclideanSpace_fin (fun i => (hb i).1)
    (fun i => (hb i).2) hbd hd hS hL rfl fun L' hL' hs => hs ▸
      collarVector_mem_crossingSpan_of_vertex hc hb hbd (fun j i => (hax j i).2.2.1) hN hN3 hA
        hm hL' j fun h => hadm ?_
  simp only [← hτ]
  obtain ⟨⟨h0, h1, h2⟩, ⟨t0, t1, t2⟩, he, hs'⟩ := h
  have h01 := hτi.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := hτi.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := hτi.ne (show (1 : Fin 3) ≠ 2 by decide)
  revert h01 h02 h12
  generalize τ 0 = i, τ 1 = i', τ 2 = i''
  rw [Nat.even_iff] at he
  fin_cases i <;> fin_cases i' <;> fin_cases i'' <;> intro h01 h02 h12 <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | (refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, Nat.even_iff.2 ?_, ?_⟩ <;> simp <;> omega)

end Canon

end
