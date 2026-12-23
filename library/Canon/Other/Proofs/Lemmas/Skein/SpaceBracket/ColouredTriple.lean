import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.ColouredSmoothings
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.NormalForm
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.TrivialCircle

/-!
# The crossing relation for coloured links in space

A value of coloured links in space that is read from coloured codes satisfies the skein relation
at every Kauffman triple whose ball has the colour of the unoriented components, when the three
links run through their common components of other colours in the same directions.

## Main result

* `Canon.Skein.SpaceBracket.IsDiagrammaticValue.eq_of_triple`
-/

noncomputable section

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

variable {κ : Type} {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  {χ : E3 → κ} {k₀ : κ} {G : (L : FramedLink (𝓡 3) E3) → (Fin L.numComponents → κ) → W}
  {g : (D : LinkDiagram) → D.Colouring κ → W} {t : Rˣ} {a a' d : R}

open scoped Classical in
/-- Coloured links whose components of other colours than `k₀` have the same framed points have
the same total framing number of these components. -/
lemma sum_linkingMatrix_eq_of_support_eq {L L' : FramedLink (𝓡 3) E3}
    (hL : (toSpatial L).toLink.IsColouredBy χ) (hL' : (toSpatial L').toLink.IsColouredBy χ)
    (h : {p ∈ L.support | χ p.proj ≠ k₀} = {p ∈ L'.support | χ p.proj ≠ k₀}) :
    (∑ i : Fin L.numComponents with χ (L.curve i 0) ≠ k₀, (toSpatial L).linkingMatrix i i) =
      ∑ i : Fin L'.numComponents with χ (L'.curve i 0) ≠ k₀,
        (toSpatial L').linkingMatrix i i := by
  let part (N : FramedLink (𝓡 3) E3) : Finset (Fin N.numComponents) :=
    Finset.univ.filter fun i => χ (N.curve i 0) ≠ k₀
  let emb (N : FramedLink (𝓡 3) E3) : Fin (part N).card ↪ Fin N.numComponents :=
    ((part N).orderEmbOfFin rfl).toEmbedding
  have hsupp : ∀ N : FramedLink (𝓡 3) E3, (toSpatial N).toLink.IsColouredBy χ →
      (N.sublink (emb N)).support = {p ∈ N.support | χ p.proj ≠ k₀} := fun N hN => by
    have hN' : ∀ i u, χ (N.band i u).proj = χ (N.curve i 0) := hN
    ext p
    simp only [FramedLink.support, mem_iUnion, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨k, u, rfl⟩
      refine ⟨⟨emb N k, u, rfl⟩, ?_⟩
      show χ (N.band (emb N k) u).proj ≠ k₀
      rw [hN']
      exact (Finset.mem_filter.1 ((part N).orderEmbOfFin_mem rfl k)).2
    · rintro ⟨⟨i, u, rfl⟩, hi⟩
      rw [hN'] at hi
      have hmem : i ∈ part N := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
      obtain ⟨k, -, hk⟩ := Finset.mem_map.1
        ((Finset.map_orderEmbOfFin_univ (part N) rfl).symm ▸ hmem)
      exact ⟨k, u, by show N.band (emb N k) u = _; rw [show emb N k = i from hk]⟩
  have hsum : ∀ N : FramedLink (𝓡 3) E3, (∑ i ∈ part N, (toSpatial N).linkingMatrix i i) =
      ∑ k : Fin (part N).card, (toSpatial (N.sublink (emb N))).linkingMatrix k k := fun N => by
    refine (Finset.sum_congr (Finset.map_orderEmbOfFin_univ (part N) rfl).symm
      fun _ _ => rfl).trans ((Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_))
    exact linkingMatrix_congr (A := N) (B := N.sublink (emb N)) rfl rfl (iff_of_true rfl rfl)
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1, -⟩ := FramedLink.exists_family_of_support_eq
    ((hsupp L hL).trans (h.trans (hsupp L' hL').symm))
  obtain ⟨e', s, hs⟩ :=
    exists_linkingMatrix_eq_of_isotopyStep ⟨e, r, Φ, hΦ, hb, h0, h1⟩
  refine (hsum L).trans ((Fintype.sum_equiv e' _ _ fun k => ?_).trans (hsum L').symm)
  rw [hs k k, Int.units_coe_mul_self, one_mul]

/-- At some small scale both smoothings of the crossing of a vertical link over a square of the
colour `k₀` have flat links with the values of the skein relation. -/
theorem IsDiagrammaticValue.exists_flatSmoothings (hV : IsDiagrammaticValue k₀ G g t a a' d)
    {L : Link} (hg : L.IsGeneric) {ε : ℝ} (hε : 0 < ε) (hL : IsCrossingOverSquare L ε)
    (hLc : L.IsColouredBy χ) (hχ : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → χ x = k₀) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ ε / 2 ∧
      ∃ (NA NB : Link) (hA : ∀ i u, deriv (NA.shadow i) u ≠ 0)
        (hB : ∀ i u, deriv (NB.shadow i) u ≠ 0),
        IsFlatSmoothing ε ρ 1 {x | ∃ i u, L.curve i u = x} NA ∧
        IsFlatSmoothing ε ρ (-1) {x | ∃ i u, L.curve i u = x} NB ∧
        (NA.IsColouredBy χ ∧ L.KeepsColours NA χ k₀) ∧
        (NB.IsColouredBy χ ∧ L.KeepsColours NB χ k₀) ∧
        G (verticalLink L hg.immersed hε.ne') (fun i => χ (L.curve i 0)) =
          a • G (verticalLink NA hA hε.ne') (fun i => χ (NA.curve i 0)) +
            a' • G (verticalLink NB hB hε.ne') (fun i => χ (NB.curve i 0)) := by
  obtain ⟨M, e, h, hM, H, himage, hu⟩ := exists_hasUnitSpeed hg
  have hZ : {x | ∃ i u, M.curve i u = x} = {x | ∃ i u, L.curve i u = x} := by
    refine Set.ext fun x => ?_
    simpa using Set.ext_iff.1 himage x
  have hLM : L.KeepsColours M χ k₀ := fun i _ => ⟨e i, h i, H i⟩
  obtain ⟨hMc, -⟩ := hLM.isColouredBy hLc fun j u _ =>
    (Set.ext_iff.1 hZ (M.curve j u)).1 ⟨j, u, rfl⟩
  have hL' : IsCrossingOverSquare M ε := fun x h0 h1 => by
    refine Iff.trans ?_ (hL x h0 h1)
    exact Set.ext_iff.1 hZ x
  obtain ⟨D, inst, c, hD, hck, hc⟩ := eventually_hasFlatValue_smooth hV hM hε hL' hu hMc hχ
  have hlim : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ ε / 2 :=
    (eventually_le_nhds (half_pos hε)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, ⟨⟨NA, hA, hεA, hfA, hAc, hkA, EA, instA, eA, rA, hBA, hvA⟩,
      NB, hB, hεB, hfB, hBc, hkB, EB, instB, eB, rB, hBB, hvB⟩, hρε, hρ : 0 < ρ⟩ :=
    (((hc false).and (hc true)).and (hlim.and self_mem_nhdsWithin)).exists
  simp only [Bool.false_eq_true, if_false, if_true, hZ] at hfA hfB
  refine ⟨ρ, hρ, hρε, NA, NB, hA, hB, hfA, hfB, ⟨hAc, hLM.trans hMc hkA⟩,
    ⟨hBc, hLM.trans hMc hkB⟩, ?_⟩
  refine (hV.step (isColouredStep_verticalLink_of_image_eq hLc hMc hLM
    (h' := hM.immersed) (hc := hε.ne')
    (by rw [image_verticalLink, image_verticalLink, himage]))).trans
    ((hV.code hM.immersed hε.ne' hD).trans ?_)
  rw [hvA, hvB]
  exact hV.skein c hD.1.isPlanar hck hBA hBB

variable {ε : ℝ} {K : Set (TangentBundle (𝓡 3) E3)} {S S' : Set E3}
  {X N : FramedLink (𝓡 3) E3}

/-- A point of another colour than `k₀` lies on a link in normal position exactly if it lies
outside the chart. -/
lemma mem_image_iff_of_ne (hε : 0 < ε) (hN : AgreesWith (ε • · : E3 → E3) K S N)
    (hχ : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → χ x = k₀) {x : E3} (hx : χ x ≠ k₀) :
    x ∈ N.image ↔ x ∈ TotalSpace.proj '' K := by
  rw [image_eq_of_agreesWith hN, mem_union]
  refine or_iff_left ?_
  rintro ⟨q, hq, rfl⟩
  have hq' : (ε • q : E3) ∈ (ε • ·) '' modelBox := mem_image_of_mem _ hq.2
  exact hx (hχ _ (((mem_smul_modelBox hε).1 hq' 0).trans (by linarith))
    (((mem_smul_modelBox hε).1 hq' 1).trans (by linarith)))

/-- Links in normal position about one common part, whose squares have the colour `k₀` and whose
changes of framing to the vertical agree, change the framings of that colour alike. -/
lemma colourShift_eq_of_normalPosition (hε : 0 < ε) (hX : IsNormalPosition ε K S' X)
    (hN : IsNormalPosition ε K S N)
    (hχ : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → χ x = k₀)
    (cX : (toSpatial X).toLink.IsColouredBy χ) (cN : (toSpatial N).toLink.IsColouredBy χ)
    (htot : framingShift hN.isGeneric.immersed hε.ne' =
      framingShift hX.isGeneric.immersed hε.ne') :
    colourShift k₀ N.isFramedLinkBand
        (isFramedLinkBand_vertical (L := (toSpatial N).toLink) hN.isGeneric.immersed hε.ne')
        (fun i => χ (N.curve i 0)) =
      colourShift k₀ X.isFramedLinkBand
        (isFramedLinkBand_vertical (L := (toSpatial X).toLink) hX.isGeneric.immersed hε.ne')
        (fun i => χ (X.curve i 0)) := by
  classical
  have key : ∀ {N' : FramedLink (𝓡 3) E3}
      (h' : ∀ i u, deriv ((toSpatial N').toLink.shadow i) u ≠ 0),
      colourShift k₀ N'.isFramedLinkBand
          (isFramedLinkBand_vertical (L := (toSpatial N').toLink) h' hε.ne')
          (fun i => χ (N'.curve i 0)) =
        framingShift h' hε.ne' -
          ((∑ i : Fin N'.numComponents with χ (N'.curve i 0) ≠ k₀,
              (toSpatial N').linkingMatrix i i) -
            ∑ i : Fin N'.numComponents with χ (N'.curve i 0) ≠ k₀,
              (toSpatial (verticalVersion h' hε.ne')).linkingMatrix i i) := by
    intro N' h'
    rw [framingShift_eq_sum, ← Finset.sum_sub_distrib, eq_sub_iff_add_eq]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hin : ∀ {T : Set E3} {N' : FramedLink (𝓡 3) E3},
      AgreesWith (ε • · : E3 → E3) K T N' →
      ∀ p : TangentBundle (𝓡 3) E3, χ p.proj ≠ k₀ → (p ∈ N'.support ↔ p ∈ K) := by
    intro T N' h' p hp
    rw [h'.2, mem_union]
    refine or_iff_left ?_
    rintro ⟨q, hq, rfl⟩
    have hq' : (ε • q : E3) ∈ (ε • ·) '' modelBox := mem_image_of_mem _ hq.2
    exact hp (hχ _ (((mem_smul_modelBox hε).1 hq' 0).trans (by linarith))
      (((mem_smul_modelBox hε).1 hq' 1).trans (by linarith)))
  have hsame := sum_linkingMatrix_eq_of_support_eq (k₀ := k₀) cN cX (Set.ext fun p =>
    and_congr_left fun hp => (hin hN.agreesWith p hp).trans (hin hX.agreesWith p hp).symm)
  have hsame' := sum_linkingMatrix_eq_of_support_eq (k₀ := k₀)
    (L := verticalVersion hN.isGeneric.immersed hε.ne')
    (L' := verticalVersion hX.isGeneric.immersed hε.ne') cN cX (Set.ext fun p => by
    simp only [verticalVersion, support_verticalLink, mem_ofPred_eq]
    refine and_congr_left fun hp => ?_
    suffices ∀ x : E3, χ x ≠ k₀ → (x ∈ ⋃ i, range ((toSpatial N).toLink.curve i) ↔
        x ∈ ⋃ i, range ((toSpatial X).toLink.curve i)) by
      constructor <;> rintro ⟨x, hx, rfl⟩
      · exact ⟨x, (this x hp).1 hx, rfl⟩
      · exact ⟨x, (this x hp).2 hx, rfl⟩
    intro x hx
    have hI : ∀ N' : FramedLink (𝓡 3) E3,
        x ∈ N'.image ↔ x ∈ ⋃ i, range ((toSpatial N').toLink.curve i) := fun N' => by
      rw [FramedLink.mem_image, mem_iUnion]
      rfl
    rw [← hI N, ← hI X, mem_image_iff_of_ne hε hN.agreesWith hχ hx,
      mem_image_iff_of_ne hε hX.agreesWith hχ hx])
  rw [key hN.isGeneric.immersed, key hX.isGeneric.immersed, htot, hsame]
  congr 2

/-- A flat smoothing with the points outside the square of a link in normal position has the
value of the vertical version of that link. -/
theorem IsDiagrammaticValue.eq_flatSmoothing (hV : IsDiagrammaticValue k₀ G g t a a' d)
    (hε : 0 < ε) (hX : IsNormalPosition ε K S' X) (hN : IsNormalPosition ε K S N)
    (hχ : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → χ x = k₀)
    {σ : ℝ} (hσ : smoothingModel σ = S) (hS : HasTail S axes) {ρ : ℝ} (hρ : 0 < ρ)
    (hρε : ρ ≤ ε / 2) (cX : (toSpatial X).toLink.IsColouredBy χ)
    (cN : (toSpatial N).toLink.IsColouredBy χ)
    (hk : (toSpatial X).toLink.KeepsColours (toSpatial N).toLink χ k₀)
    {N' : Link} (hN' : ∀ i u, deriv (N'.shadow i) u ≠ 0)
    (hf : IsFlatSmoothing ε ρ σ {x | ∃ i u, (toSpatial X).toLink.curve i u = x} N')
    (cN' : N'.IsColouredBy χ) (hk' : (toSpatial X).toLink.KeepsColours N' χ k₀) :
    G (verticalVersion hN.isGeneric.immersed hε.ne') (fun i => χ (N.curve i 0)) =
      G (verticalLink N' hN' hε.ne') (fun i => χ (N'.curve i 0)) := by
  obtain ⟨H, N₁, hN₁, e, hstep, hkeep, himg⟩ :=
    exists_rescaled hε hN hS (fun q hq => (hσ ▸ hq : q ∈ smoothingModel σ).2) hρ hρε hχ
  obtain ⟨hN₁c, hk₁⟩ := keepsColours_of_curve_eq cN e hkeep
  have hpts : ∀ x : E3, (∃ i u, N₁.curve i u = x) ↔ ∃ i u, N'.curve i u = x := fun x => by
    refine (himg x).trans (Iff.trans ?_ (hf x).symm)
    rw [hσ]
    split_ifs with hx
    · rfl
    · -- outside the square the links are those outside the chart
      have hout : x ∉ (ε • ·) '' modelBox := fun h' => by
        have h'' := (mem_smul_modelBox hε).1 h'
        exact hx ⟨(h'' 0).trans (by linarith), (h'' 1).trans (by linarith)⟩
      have hmem : x ∈ X.image ↔ ∃ i u, (toSpatial X).toLink.curve i u = x := by
        rw [FramedLink.mem_image]
        rfl
      show x ∈ N.image ↔ ∃ i u, (toSpatial X).toLink.curve i u = x
      rw [← hmem, image_eq_of_agreesWith hN.agreesWith, image_eq_of_agreesWith hX.agreesWith]
      exact (or_iff_left fun h' => hout (image_mono inter_subset_right h')).trans
        (or_iff_left fun h' => hout (image_mono inter_subset_right h')).symm
  -- the other colours run forwards from each to the other
  have hback : N'.KeepsColours (toSpatial X).toLink χ k₀ :=
    (hk'.isColouredBy cX fun j u hj => by
      have hx := (hf (N'.curve j u)).1 ⟨j, u, rfl⟩
      rw [if_neg fun h' => hj (hχ _ h'.1 h'.2)] at hx
      exact hx).2
  refine (hV.step (isColouredStep_moved k₀ H (verticalVersion hN.isGeneric.immersed hε.ne')
    fun i => χ (N.curve i 0))).trans ((hV.step hstep).trans ?_)
  exact (hV.step (isColouredStep_verticalLink_of_image_eq cN' hN₁c
    (hback.trans cX (hk.trans cN hk₁)) (Set.ext fun x => by
      rw [image_verticalLink, image_verticalLink, mem_iUnion, mem_iUnion]
      exact (hpts x).symm))).symm

/-- A coloured triple in normal position, the square having the colour `k₀`: the values satisfy
the skein relation. -/
theorem IsDiagrammaticValue.eq_of_normalPosition (hV : IsDiagrammaticValue k₀ G g t a a' d)
    (hε : 0 < ε) {A B : FramedLink (𝓡 3) E3}
    (hX : IsNormalPosition ε K crossingModel X) (hA : IsNormalPosition ε K smoothingModelA A)
    (hB : IsNormalPosition ε K smoothingModelB B)
    (hχ : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → χ x = k₀)
    (cX : (toSpatial X).toLink.IsColouredBy χ) (cA : (toSpatial A).toLink.IsColouredBy χ)
    (cB : (toSpatial B).toLink.IsColouredBy χ)
    (kA : (toSpatial X).toLink.KeepsColours (toSpatial A).toLink χ k₀)
    (kB : (toSpatial X).toLink.KeepsColours (toSpatial B).toLink χ k₀) :
    G X (fun i => χ (X.curve i 0)) =
      a • G A (fun i => χ (A.curve i 0)) + a' • G B (fun i => χ (B.curve i 0)) := by
  have hM : IsCrossingOverSquare (toSpatial X).toLink ε := fun x h h' =>
    (show (∃ i u, (toSpatial X).toLink.curve i u = x) ↔ x ∈ X.image from
      (by rw [FramedLink.mem_image]; rfl)).trans (hX.mem_image_iff x h h')
  obtain ⟨ρ, hρ, hρε, NA, NB, hA', hB', hfA, hfB, ⟨cNA, kNA⟩, ⟨cNB, kNB⟩, hval⟩ :=
    hV.exists_flatSmoothings hX.isGeneric hε hM cX hχ
  obtain ⟨eA, eB⟩ := framingShift_eq_of_triple hX.isGeneric.immersed hA.isGeneric.immersed
    hB.isGeneric.immersed hε hX.agreesWith hA.agreesWith hB.agreesWith
  rw [show G X (fun i => χ (X.curve i 0)) = _ from hV.frame X.isFramedLinkBand
      (isFramedLinkBand_vertical (L := (toSpatial X).toLink) hX.isGeneric.immersed hε.ne')
      (fun _ _ => rfl) _,
    show G A (fun i => χ (A.curve i 0)) = _ from hV.frame A.isFramedLinkBand
      (isFramedLinkBand_vertical (L := (toSpatial A).toLink) hA.isGeneric.immersed hε.ne')
      (fun _ _ => rfl) _,
    show G B (fun i => χ (B.curve i 0)) = _ from hV.frame B.isFramedLinkBand
      (isFramedLinkBand_vertical (L := (toSpatial B).toLink) hB.isGeneric.immersed hε.ne')
      (fun _ _ => rfl) _,
    colourShift_eq_of_normalPosition hε hX hA hχ cX cA eA,
    colourShift_eq_of_normalPosition hε hX hB hχ cX cB eB, smul_comm a, smul_comm a',
    ← smul_add]
  refine congrArg _ (hval.trans (congrArg₂ (· + ·) (congrArg (a • ·) ?_) (congrArg (a' • ·) ?_)))
  · exact (hV.eq_flatSmoothing hε hX hA hχ smoothingModel_one hasTail_smoothingA hρ hρε cX cA kA
      hA' hfA cNA kNA).symm
  · exact (hV.eq_flatSmoothing hε hX hB hχ smoothingModel_neg_one hasTail_smoothingB hρ hρε cX cB
      kB hB' hfB cNB kNB).symm

/-- The value satisfies the skein relation at every Kauffman triple whose ball has the colour
`k₀`, the links coloured by points running forwards along their common components of other
colours. -/
theorem IsDiagrammaticValue.eq_of_triple (hV : IsDiagrammaticValue k₀ G g t a a' d)
    {φ : E3 → E3} {K : Set (TangentBundle (𝓡 3) E3)} {L LA LB : FramedLink (𝓡 3) E3}
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ) (hX : AgreesWith φ K crossingModel L)
    (hXA : AgreesWith φ K smoothingModelA LA) (hXB : AgreesWith φ K smoothingModelB LB)
    (hχ : ∀ q, χ (φ q) = k₀) (cL : (toSpatial L).toLink.IsColouredBy χ)
    (cA : (toSpatial LA).toLink.IsColouredBy χ) (cB : (toSpatial LB).toLink.IsColouredBy χ)
    (kA : (toSpatial L).toLink.KeepsColours (toSpatial LA).toLink χ k₀)
    (kB : (toSpatial L).toLink.KeepsColours (toSpatial LB).toLink χ k₀) :
    G L (fun i => χ (L.curve i 0)) =
      a • G LA (fun i => χ (LA.curve i 0)) + a' • G LB (fun i => χ (LB.curve i 0)) := by
  classical
  obtain ⟨ε, hε, Θ, K', Ψ, -, hN⟩ := exists_normalPosition hφ
    (S := ![crossingModel, smoothingModelA, smoothingModelB]) (L := ![L, LA, LB]) (T := axes)
    (fun i => by
      fin_cases i
      exacts [hasTail_crossing, hasTail_smoothingA, hasTail_smoothingB])
    (fun i => by
      fin_cases i
      exacts [.inl rfl, .inr fun q hq => hq.2, .inr fun q hq => hq.2])
    (fun i => by fin_cases i; exacts [hX, hXA, hXB])
  obtain ⟨hψX, havoid, hNX⟩ := hN 0
  obtain ⟨hψA, -, hNA⟩ := hN 1
  obtain ⟨hψB, -, hNB⟩ := hN 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hNX hNA hNB
  -- the colours after the isotopies
  let χ' : E3 → κ := fun x =>
    if x ∈ Θ.toFun 1 '' (TotalSpace.proj '' K) then χ (Θ.invFun 1 x) else k₀
  have hcol : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → χ' x = k₀ := fun x h0 h1 =>
    if_neg fun ⟨_, ⟨p, hp, hpy⟩, hx⟩ => havoid p hp (by
      rw [proj_push, hpy, hx]
      exact ⟨h0, h1⟩)
  have hmove : ∀ {S : Set E3} {N : FramedLink (𝓡 3) E3}, AgreesWith φ K S N →
      ∀ Ψ : AmbientIsotopy, (∀ p ∈ K, push Ψ p = push Θ p) →
        ∀ i u, χ' (Ψ.toFun 1 (N.curve i u)) = χ (N.curve i u) := by
    intro S N hN Ψ hΨ i u
    have hΨ' : ∀ x ∈ TotalSpace.proj '' K, Ψ.toFun 1 x = Θ.toFun 1 x := by
      rintro _ ⟨p, hp, rfl⟩
      exact congrArg TotalSpace.proj (hΨ p hp)
    by_cases hq : N.curve i u ∈ TotalSpace.proj '' K
    · show (if _ then _ else _) = _
      rw [if_pos ⟨_, hq, (hΨ' _ hq).symm⟩, hΨ' _ hq, Θ.left_inv]
    · obtain h | ⟨y, -, hy⟩ : N.curve i u ∈ TotalSpace.proj '' K ∪ φ '' _ :=
        image_eq_of_agreesWith hN ▸ N.proj_band_mem_image i u
      · exact absurd h hq
      rw [← hy, hχ]
      exact if_neg fun ⟨z, hz, hzx⟩ => hq (by
        rw [← hy, ← Ψ.injective_toFun 1 ((hΨ' z hz).trans hzx)]
        exact hz)
  have hprep : ∀ {S : Set E3} {N : FramedLink (𝓡 3) E3}, AgreesWith φ K S N →
      (toSpatial N).toLink.IsColouredBy χ → ∀ Ψ : AmbientIsotopy,
      (∀ p ∈ K, push Ψ p = push Θ p) →
      (toSpatial (moved Ψ N)).toLink.IsColouredBy χ' ∧
        G N (fun i => χ (N.curve i 0)) =
          G (moved Ψ N) (fun i => χ' ((moved Ψ N).curve i 0)) := by
    intro S N hN hc Ψ hΨ
    refine ⟨fun (i : Fin N.numComponents) u =>
      (hmove hN Ψ hΨ i u).trans ((hc i u).trans (hmove hN Ψ hΨ i 0).symm), ?_⟩
    rw [hV.step (isColouredStep_moved k₀ Ψ N fun i => χ (N.curve i 0))]
    exact congrArg (G (moved Ψ N)) (funext fun i => (hmove hN Ψ hΨ i 0).symm)
  have hkeep : ∀ {S : Set E3} {N : FramedLink (𝓡 3) E3}, AgreesWith φ K S N →
      (toSpatial L).toLink.KeepsColours (toSpatial N).toLink χ k₀ → ∀ Ψ' : AmbientIsotopy,
      (∀ p ∈ K, push Ψ' p = push Θ p) →
      (toSpatial (moved (Ψ 0) L)).toLink.KeepsColours (toSpatial (moved Ψ' N)).toLink χ' k₀ := by
    intro S N hN hk Ψ' hΨ' (i : Fin L.numComponents) hi
    have hi' : χ (L.curve i 0) ≠ k₀ := fun h => hi ((hmove hX (Ψ 0) hψX i 0).trans h)
    obtain ⟨j, q, hq⟩ := hk i hi'
    refine ⟨j, q, fun u => ?_⟩
    have hmem : L.curve i u ∈ TotalSpace.proj '' K := by
      refine ((image_eq_of_agreesWith hX ▸ L.proj_band_mem_image i u :
        L.curve i u ∈ TotalSpace.proj '' K ∪ φ '' _)).resolve_right fun ⟨y, _, hy⟩ => ?_
      exact hi' ((cL i u).symm.trans ((congrArg χ hy).symm.trans (hχ y)))
    obtain ⟨p, hp, hpx⟩ := hmem
    show Ψ'.toFun 1 (N.curve j (q.toFun u)) = (Ψ 0).toFun 1 (L.curve i u)
    rw [show N.curve j (q.toFun u) = L.curve i u from hq u, ← hpx, ← proj_push, ← proj_push,
      hψX p hp, hΨ' p hp]
  obtain ⟨cX', eX⟩ := hprep hX cL (Ψ 0) hψX
  obtain ⟨cA', eA⟩ := hprep hXA cA (Ψ 1) hψA
  obtain ⟨cB', eB⟩ := hprep hXB cB (Ψ 2) hψB
  rw [eX, eA, eB]
  exact hV.eq_of_normalPosition hε hNX hNA hNB hcol cX' cA' cB'
    (hkeep hXA kA (Ψ 1) hψA) (hkeep hXB kB (Ψ 2) hψB)

end Canon.Skein.SpaceBracket
