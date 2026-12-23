import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.PantsCharts
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.LiftWindow
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.VertexReduction
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FlatBlocks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.BigCrossing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CollarSignsDisc
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTriangular
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RimRow
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamRemoval
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SlitBlocks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPicture
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardReduction
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Admissible

/-!
# An inadmissible vertex reduces to fewer crossings

In the state space of a handlebody at a primitive root of odd order a diagram in standard position
whose numbers of crossings with the three curves round a region are no admissible triple is a
combination of diagrams with fewer crossings. Where no pair of the rim over the region lies in one
block, the triangle inequalities hold and the strands are too many, so the algebra of negligible
elements turns the vertex back; a link turned back has a pair in one block, hence fewer crossings.

## Main results

* `Canon.PantsChart.collarVector_mem_crossingSpan_of_pair`
* `Canon.collarVector_mem_crossingSpan_of_vertex`
-/

noncomputable section

open Set Function Filter Topology Complex Bundle
open scoped Manifold ContDiff Real

namespace Canon

open Skein (thickeningOrientation liftPoint)
open Skein.BoxAlgebra (IsFlatRow Realises outsideBox)
open TL

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
  {genera : List ℕ} {o : ManifoldOrientation (𝓡 2) F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  {K : Type*} [Field K] {A : Kˣ}
  {P : SimpleDiagram (𝓡 2) F} {b : Fin P.numComponents → ℝ × ℝ → F}
  {m : Fin P.numComponents → ℕ} {x : (i : Fin P.numComponents) → Fin (m i) → ℝ}
  {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}

namespace PantsChart

variable (C : PantsChart P b) (hc : IsBoundaryCollar (thickeningOrientation o)
    (standardHandlebodyOrientation genera) c)
  (hb : ∀ i, IsAnnularBand (𝓡 2) (b i)) (hcore : ∀ i t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => range (b i)))
  (hx : ∀ i j, |x i j| < 1 / 8) (hxi : ∀ i, Injective (x i))
include hb hcore hbd hx hxi

/-- A flat link changed inside a disc over a region that has a pair in one block of the rim has
fewer crossings. -/
theorem collarVector_mem_crossingSpan_of_pair (hA : -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 ≠ 0)
    {L₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)} (hL₁ : L₁.IsFlat)
    (hst : ∀ i, L₁.IsStraightAt (b i) (x i))
    (hax : ∀ k : Fin 2, Disjoint L₁.shadow (C.toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re}))
    {ρ c₁ ε : ℝ}
    (hpict : IsSlitPicture C.toFun ρ (fun l j => C.turn l * x (C.side l).1 j) L₁.shadow)
    (hR : IsSlitRadius C.toFun ρ (fun l j => C.turn l * x (C.side l).1 j) L₁.shadow c₁)
    {W : FibreWindow (𝓡 2) (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F)}
    (hW : IsSlitWindow C.toFun c₁ ε W) {r : ℝ} (hr : r ^ 2 < 1) (hflat' : L'.IsFlat)
    (hsh' : L₁.shadow \ W.closedDisc r = L'.shadow \ W.closedDisc r) {y₁ z₁ : F × openUnitInterval}
    (hy₁ : y₁ ∈ W.rim L') (hz₁ : z₁ ∈ W.rim L') (hjoin : W.IsJoined L' y₁ z₁) (hne : z₁ ≠ y₁)
    (hbl : slitBlock (W.rimPlace y₁) = slitBlock (W.rimPlace z₁)) :
    collarVector hc K A (SkeinModule.mk _ K A L') ∈
      crossingSpan hc K A P (collarSigns c L₁) (· < m) := by
  have hcont : ∀ z, z ≠ -1 → z ≠ 1 → ContinuousAt C.toFun z := fun z h1 h2 =>
    (C.isLocalDiffeomorphAt z h1 h2).contMDiffAt.continuousAt
  have hdisc : W.closedDisc r ⊆ C.toFun '' doubleSlitPlane :=
    (image_subset_range _ _).trans hW.range_base.subset
  have hWo : IsOpen (W.closedDisc r)ᶜ := (W.isCompact_closedDisc r).isClosed.isOpen_compl
  have hinter : L'.shadow ∩ (W.closedDisc r)ᶜ = L₁.shadow ∩ (W.closedDisc r)ᶜ := hsh'.symm
  have hPW : P.support ⊆ (W.closedDisc r)ᶜ := fun w hw hwd => by
    obtain ⟨z, hz, rfl⟩ := hdisc hwd
    have : C.toFun z ∈ P.sideRegion b (C.side 0) :=
      C.image_eq ▸ mem_image_of_mem _ (doubleSlitPlane_subset_compl hz)
    exact connectedComponentIn_subset _ _ this hw
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  have hb' := fun i => And.intro (hb i) (hcore i)
  obtain ⟨δ', hδ', -, hst'⟩ :=
    exists_straight_of_inter_eq hb hcore (fun i t s hs => hst i t s hs) hWo hPW hinter
  have hax' : ∀ k : Fin 2,
      Disjoint L'.shadow (C.toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re}) := fun k =>
    disjoint_left.2 fun w hw hwa => by
      by_cases hwd : w ∈ W.closedDisc r
      · obtain ⟨z, hz, rfl⟩ := hdisc hwd
        obtain ⟨v, ⟨hv, hv1⟩, e⟩ := hwa
        have hv' : v ∈ ({-1, 1}ᶜ : Set ℂ) := by
          rintro (rfl | rfl) <;> fin_cases k <;> norm_num at hv1
        obtain rfl := C.injOn hv' (doubleSlitPlane_subset_compl hz) e
        rcases (mem_doubleSlitPlane.1 hz) with h | h
        · exact h hv
        · fin_cases k <;> simp at hv1 <;> linarith [abs_lt.1 h]
      · exact disjoint_left.1 (hax k) ((Set.ext_iff.1 hinter w).1 ⟨hw, hwd⟩).1 hwa
  obtain ⟨ρ', hρ', hpict'⟩ := C.exists_isSlitPicture hx hst' hδ' hxi hax'
  obtain ⟨c', hc', hc'1, hrad'⟩ := hpict'.exists_isSlitRadius hcont
  set c₂ := (max c₁ c' + 1) / 2
  have hmax : max c₁ c' < 1 := max_lt hR.lt_one hc'1
  have hR₂ := hrad' c₂ (by simp only [c₂]; linarith [le_max_right c₁ c'])
    (by simp only [c₂]; linarith)
  obtain ⟨ε₂, W₂, hW₂, hW₂s⟩ := exists_slitWindow finrank_euclideanSpace_fin o
    C.isLocalDiffeomorphAt C.injOn hR₂.pos hR₂.lt_one
  have hsign' := collarSigns_eq_of_shadow_sdiff_eq hc hL₁ hflat' W hr hsh'
  rcases C.mem_crossingSpan_or_blocks hx hst' hc hA hb' hbd hxi hflat' hδ' hρ' hpict' hR₂ hW₂
    with h | h
  · rwa [← hsign'] at h
  exfalso
  have hX : ∀ z ∈ doubleSlitPlane, c₁ ≤ ‖slitMap.symm z‖ →
      (C.toFun z ∈ Prod.fst '' L'.image ↔ C.toFun z ∈ Prod.fst '' L₁.image) := fun z hz hzc => by
    have hnd : C.toFun z ∉ W.closedDisc r := by
      rintro ⟨u, hu, e⟩
      rw [hW.base_eq] at e
      obtain rfl := C.injOn (doubleSlitPlane_subset_compl (slitCoord_mem _ _ _))
        (doubleSlitPlane_subset_compl hz) e
      have hu1 : u.1 ^ 2 + u.2 ^ 2 < 1 := lt_of_le_of_lt hu hr
      rcases hzc.lt_or_eq with hlt | heq
      · refine hlt.not_ge ((norm_slitMap_symm_slitCoord_le_iff hW.pos hW.lt_one hW.pos.le
          hW.lt_one hW.sq_eq u).1.2 ?_)
        rw [div_self (ballScale_pos hW.pos hW.lt_one).ne']
        linarith
      · have := (norm_slitMap_symm_slitCoord_eq_iff hW.pos hW.lt_one hW.sq_eq u).1 heq.symm
        linarith
    exact ⟨fun h => ((Set.ext_iff.1 hinter _).1 ⟨h, hnd⟩).1,
      fun h => ((Set.ext_iff.1 hinter _).2 ⟨h, hnd⟩).1⟩
  obtain ⟨y₂, hy₂, z₂, hz₂, hj₂, hne₂, hbl₂⟩ := hW.exists_pair_of_le continuous_fst hW₂
    (by simp only [c₂]; linarith [le_max_left c₁ c']) hcont hpict hR hX hpict' hR₂
    hflat'.injOn_fst hy₁ hz₁ hjoin hne hbl
  exact hne₂ (h y₂ hy₂ z₂ hz₂ hj₂ hbl₂)

/-- **An inadmissible vertex.** A link straight in the bands that misses the axes of a region and
crosses its three curves in no admissible triple has fewer crossings. -/
theorem collarVector_mem_crossingSpan {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : K) N) (hL : L.IsFlat) (hst : ∀ i, L.IsStraightAt (b i) (x i))
    (hax : ∀ k : Fin 2, Disjoint L.shadow (C.toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re}))
    (hm : ∀ i, Even (m i) ∧ m i ≤ N - 2)
    (hadm : ¬ IsAdmissibleTriple N (m (C.side 0).1) (m (C.side 1).1) (m (C.side 2).1)) :
    collarVector hc K A (SkeinModule.mk _ K A L) ∈
      crossingSpan hc K A P (collarSigns c L) (· < m) := by
  obtain ⟨L₁, hiso, hsup⟩ := hL.exists_isIsotopic_support_eq middleHeight one_pos
  obtain ⟨hL₁, hsh, -⟩ := FramedLink.isFlat_of_support_eq one_pos hsup
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, collarSigns_eq_of_isIsotopic hc hiso]
  replace hst : ∀ i t s, |s| ≤ (1 : ℝ) →
      (b i (t, s) ∈ L₁.shadow ↔ ∃ j, ∃ n : ℤ, t = x i j + n) := hsh.symm ▸ hst
  replace hax : ∀ k : Fin 2,
      Disjoint L₁.shadow (C.toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re}) := hsh.symm ▸ hax
  rw [← hsh] at hsup
  clear hiso hsh hL
  set n : Fin 3 → ℕ := fun l => m (C.side l).1
  have hcont : ∀ z, z ≠ -1 → z ≠ 1 → ContinuousAt C.toFun z := fun z h1 h2 =>
    (C.isLocalDiffeomorphAt z h1 h2).contMDiffAt.continuousAt
  set δ : K := -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 with hδA
  have hord : orderOf (A ^ 4) = N := orderOf_pow_four_of_isPrimitiveRoot hN hA
  have hNK : (N : K) ≠ 0 := by
    have : NeZero N := ⟨by omega⟩
    exact (hA.neZero').out
  have hδ : δ ≠ 0 := by
    have h := Skein.BoxAlgebra.eval_S_ne_zero hord hδA (j := 1) (by omega)
    rwa [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X] at h
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  have hb' := fun i => And.intro (hb i) (hcore i)
  -- a picture, a radius and a window
  obtain ⟨ρ, hρ, hpict⟩ := C.exists_isSlitPicture hx hst one_pos hxi hax
  obtain ⟨c₀, hc₀, hc₀1, hrad⟩ := hpict.exists_isSlitRadius hcont
  set c₁ := (c₀ + 1) / 2
  have hR := hrad c₁ (by simp only [c₁]; linarith) (by simp only [c₁]; linarith)
  obtain ⟨ε, W, hW, hWs⟩ := exists_slitWindow finrank_euclideanSpace_fin o C.isLocalDiffeomorphAt
    C.injOn hR.pos hR.lt_one
  rcases C.mem_crossingSpan_or_blocks hx hst hc hδ hb' hbd hxi hL₁ one_pos hρ hpict hR hW
    with h | hblk
  · exact h
  have hp := (isIntervalBundleWithZeroSection_prod (𝓡 2) F).isLineFibred
  have ht : W.IsTransverseToRim L₁ := hW.isTransverseToRim hpict hR fun i u =>
    hL₁.isVerticallyFramed.curveVelocity_fst_ne_zero i u
  have hsimple : W.IsSimpleOverDisc L₁ := hL₁.injOn_fst.mono inter_subset_left
  have htri := hW.two_mul_le_of_blocks hpict hR continuous_fst ht hsimple hblk
  -- so there are more than `2 (N - 2)` strands
  have hsum : 2 * (N - 2) < n 0 + n 1 + n 2 := by
    by_contra h
    have h0 := htri 0
    have h1 := htri 1
    have h2 := htri 2
    exact hadm ⟨⟨(hm _).2, (hm _).2, (hm _).2⟩, ⟨by omega, by omega, by omega⟩,
      ((hm _).1.add (hm _).1).add (hm _).1, not_lt.1 h⟩
  have hle : ∀ l, n l ≤ N - 2 := fun l => (hm _).2
  have hpos : ∀ l, 0 < n l := fun l => by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by revert l; decide) with rfl | rfl | rfl <;>
      linarith [hle 0, hle 1, hle 2]
  obtain ⟨σ, hσ⟩ := hW.exists_equiv_blocks hpict hR hsimple hpos
  have hcount : ∀ v, {y ∈ W.rim L₁ | slitBlock (W.rimPlace y) = v}.ncard = n (σ.symm v) :=
    fun v => by simpa using hσ (σ.symm v)
  have hframe := Skein.BoxAlgebra.framed_flatPt_eq_liftPoint hWs
  have hover := Skein.BoxAlgebra.isFlatOver_of_support_eq hframe hsup
  have hpole : ∀ y ∈ W.rim L₁, invFun W.base y.1 ≠ (0, -1) := fun y hy =>
    hW.invFun_ne_pole hpict hR hy
  obtain ⟨i, hi, -, -, F₀, T, W', P', y, v, r, hRW, hfr, hreal⟩ := hover.exists_rimRow hp
    hL₁.isRegularShadow ht hpole monotone_slitBlock hblk (hcount 0) (hcount 1) (hcount 2)
  have hr := hRW.sq_lt_one
  -- a realised link
  have hfacts : ∀ {D e L'}, Realises W' (outsideBox W' L₁) y D e L' →
      L'.IsFlat ∧ L₁.shadow \ W.closedDisc r = L'.shadow \ W.closedDisc r := fun h => by
    obtain ⟨X', hX', hsd, hflat⟩ :=
      hRW.exists_support_eq hframe hsup hp hL₁.isRegularShadow h
    exact ⟨hflat, by rw [(FramedLink.isFlat_of_support_eq one_pos hX').2.1, hsd]⟩
  obtain ⟨e₀, L₀, hL₀⟩ := hfr.exists_realises hp (F₀.comp T)
  obtain ⟨hflat₀, hsh₀⟩ := hfacts hL₀
  obtain ⟨ha₀, -, ht₀, -, hsame⟩ := hreal _ _ _ hL₀
  have hrim₀ : W.rim L₁ = W.rim L₀ := FibreWindow.AgreesOutside.rim_eq W hr ha₀
  obtain ⟨s, -, hs⟩ := hL₁.exists_smul_mk_eq_of_blocks (W := fun _ : Fin 1 => W)
    (blk := fun _ => slitBlock) finrank_euclideanSpace_fin (o := thickeningOrientation o) hδ
    (fun j j' h => absurd (Subsingleton.elim j j') h) hr (fun _ => monotone_slitBlock)
    (C.toFun 0) hflat₀ (by simpa [iUnion_const] using hsh₀) (fun _ => ht) (fun _ => ht₀)
    (fun _ => hpole) (fun _ => hblk) fun _ y hy z hz hyz hbl => by
      rw [← hrim₀] at hy hz
      exact hblk y hy z hz ((hsame rfl y hy z hz).2 hyz) hbl
  rw [hs, map_smul]
  refine Submodule.smul_mem _ s ?_
  have hcg : truncatedCG (N - 2) (n (σ.symm 0)) (n (σ.symm 1)) (n (σ.symm 2)) = 0 := by
    rw [truncatedCG, if_neg]
    rintro ⟨-, -, -, h, -⟩
    have := Equiv.sum_comp σ.symm n
    simp only [Fin.sum_univ_three] at this
    omega
  refine Submodule.span_le.2 ?_ (Skein.BoxAlgebra.mem_span_hasTopTurn_of_orderOf
    (q := collarVector hc K A) finrank_euclideanSpace_fin
    (isIntervalBundleWithZeroSection_prod (𝓡 2) F) hδA hN3 hord hNK
    (fun G i Q hQ => collarVector_threadEach_eq_zero hc (by omega) hord hNK G Q i hQ)
    (hm _).2 (hm _).2 (hm _).2 hcg hi hfr F₀ T hL₀)
  rintro _ ⟨D', e', L', hD', hL', rfl⟩
  -- the turned link has a pair in a block, so fewer crossings
  obtain ⟨hflat', hsh'⟩ := hfacts hL'
  obtain ⟨y₁, hy₁, z₁, hz₁, hjoin, hbl, hne⟩ := (hreal _ _ _ hL').2.2.2.1 hD'
  exact C.collarVector_mem_crossingSpan_of_pair hc hb hcore hbd hx hxi hδ hL₁ hst hax hpict hR hW
    hr hflat' hsh' hy₁ hz₁ hjoin hne hbl

end PantsChart

/-- A diagram in standard position with an inadmissible vertex is a combination of diagrams with
fewer crossings. -/
theorem collarVector_mem_crossingSpan_of_vertex
    (hc : IsBoundaryCollar (thickeningOrientation o) (standardHandlebodyOrientation genera) c)
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
    (hbd : Pairwise (Disjoint on fun i => range (b i))) {k : ℕ} {C : Fin k → PantsChart P b}
    {S : Fin (k * 2) → Seam P b}
    (hax : ∀ j i, (S (finProdFinEquiv (j, i))).axis =
      (C j).toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] i * z.re})
    {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N)
    (hm : ∀ i, Even (m i) ∧ m i ≤ N - 2)
    (hL : L.IsStandardAt P b (fun i => rowPositions (m i)) S) (j : Fin k)
    (hadm : ¬ IsAdmissibleTriple N (m ((C j).side 0).1) (m ((C j).side 1).1) (m ((C j).side 2).1)) :
    collarVector hc K A (SkeinModule.mk _ K A L) ∈
      crossingSpan hc K A P (collarSigns c L) (· < m) :=
  (C j).collarVector_mem_crossingSpan hc (fun i => (hb i).1) (fun i => (hb i).2) hbd
    (fun _ l => abs_rowPositions_lt l (by norm_num))
    (fun i => (strictMono_rowPositions (m i)).injective) hN hN3 hA hL.isTransverseFlat.1
    hL.isStraightAt (fun i => hax j i ▸ hL.disjoint_axis _) hm hadm

end Canon

end
