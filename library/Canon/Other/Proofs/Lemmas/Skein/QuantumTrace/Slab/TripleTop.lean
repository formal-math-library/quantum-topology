import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabShave
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.TopFace

/-!
# The band of a turnback at the top

When a boundary triple is at an edge over the top face, the slab band of the tangle with the
turnback is, cut just below the face, that of the tangle with two strands followed by a layer with
a maximum and a curl. The other ends at the face leave free the interval of the two strands.

## Main results

* `Canon.QuantumTrace.slabValue_boundaryTriple_top`
-/

noncomputable section

open scoped Topology Manifold
open Set Filter Function Sum

namespace Canon.QuantumTrace

open Skein StripModel PlanarMatching

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {c r : ℝ}
  {K : Set (FramedPoint (surface false).punctured)}
  {α β : StatedTangle (surface false).punctured} {n m : ℕ} {i : Fin (m + 1)}
  {R : Type*} [CommRing R] (ω : Rˣ)

/-- **A turnback on the top.** The matrix of its band is that of the band with two strands
followed by a maximum with a curl. -/
theorem slabValue_boundaryTriple_top
    {Ends : Set (((surface false).punctured × ℝ) × ℤˣ)}
    (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
    (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (hag : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K Ends strandsModel
      {(strandHighEnd, -1), (strandLowEnd, 1)} α)
    (hagβ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K Ends turnbackModel ∅ β)
    {e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m}
    {e' : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin (m + 2)}
    (he : IsTangleNumbering β.toTangle e) (he' : IsTangleNumbering α.toTangle e')
    (hpos : ∀ k, endCoord α.toTangle (e'.symm (inr (skipEquiv i (inl k)))) =
      coordAt false (strandPoint ψ c r k)) :
    slabValue ω e (tangleSlab β.toTangle) = (curlFactor ω : R) •
      (slabValue ω e' (tangleSlab α.toTangle) *
        weightMatrix (cupWeight ω) (capWeight ω) (capAt i)) := by
  have hP : ∀ k, (![strandLowEnd, strandHighEnd] k) 0 = 0 ∧
      |(![strandLowEnd, strandHighEnd] k) 2| ≤ 1 / 4 :=
    fun k => by fin_cases k <;> simp [strandLowEnd, strandHighEnd] <;> norm_num
  have h0 : edgeLevel true (edgeCoord ψ 0) = 0 := edgeLevel_zero_of_top hψ he' (hP 0).1 (hpos 0)
  -- the turnback is away from the top
  obtain ⟨μ, hμ0, hμ⟩ := exists_pos_le_edgeLevel hψ (top := true) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hβ : ∀ x ∈ slabFramed '' β.support, x ∈ slabFramed '' K ∨
      (x.2 2 = 0 ∧ x.1 2 ≤ 1 - μ) := fun x hx => by
    rw [hagβ.1, image_union, slabFramed_image_edgePiece] at hx
    refine hx.imp id ?_
    rintro ⟨p, ⟨⟨θ, h1, -, -⟩, -, hbox⟩, rfl⟩
    refine ⟨by simp [columnField], ?_⟩
    have hp0 : 1 / 2 ≤ p 0 := by rw [h1]; linarith [Real.cos_le_one θ]
    have := hμ (Skein.planePoint p) (by simpa [Skein.planePoint] using hp0)
      (by simpa [Skein.planePoint] using (abs_lt.1 (hbox 0)).2.le)
      (by simpa [Skein.planePoint] using (hbox 1).le)
    rw [← faceLevel_edgeSlab (ψ := ψ) (c := c) (r := r)] at this
    simp [faceLevel, edgeLevel] at this ⊢
    linarith
  have hKα : slabFramed '' K ⊆ slabFramed '' α.support := image_mono (hag.1 ▸ subset_union_left)
  obtain ⟨w, hw, q₀, V₀, Φ, hΦ, -, -, hq₀, -, -, hV₀, himg⟩ := he'.isSlabBand.exists_flatFace_top
  rw [slabFramedPoints_tangleSlab] at hΦ himg
  obtain ⟨Wα, hWα, homα, hptsα⟩ := hΦ.2.2 he'.isSlabBand fun x hx =>
    .inr (slabFramedPoints_tangleSlab α.toTangle ▸ hx)
  rw [slabFramedPoints_tangleSlab] at hptsα
  obtain ⟨Wβ, hWβ, -, hptsβ⟩ := hΦ.2.2 he.isSlabBand fun x hx =>
    (hβ x (slabFramedPoints_tangleSlab β.toTangle ▸ hx)).elim (fun h => .inr (hKα h))
      fun h => .inl h.1
  rw [slabFramedPoints_tangleSlab] at hptsβ
  have hflat : ∀ δ ≤ w, ∀ x ∈ Φ '' (slabFramed '' α.support),
      1 - δ ≤ x.1 2 → x.2 2 = 0 := fun δ hδ x hx hz => by
    have : x ∈ ⋃ j, (fun z => (q₀ j z, V₀ j z)) '' Icc (1 - δ) 1 := by
      rw [← himg δ hδ]
      exact ⟨hx, (inter_levels hWα (1 - δ)).2.symm.subset ⟨hptsα ▸ hx, hz⟩ |>.2⟩
    obtain ⟨j, z, hz', rfl⟩ := mem_iUnion.1 this
    exact hV₀ j z ⟨by linarith [hz'.1], hz'.2⟩
  obtain ⟨q, V, hgraphs⟩ := exists_gapGraphs_top hψ hcol hgap
    (show K ⊆ β.support from hagβ.1 ▸ subset_union_left)
    (by rw [hagβ.2, hag.2, columnEnds, image_empty, union_empty]; exact subset_union_left)
    he he' h0 hP hpos rfl hWβ
    ((eventually_le_nhds hw).filter_mono nhdsWithin_le_nhds |>.mono fun δ hδ x hx hz => by
      rw [hptsβ] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rcases hβ y hy with hK | ⟨h2, -⟩
      · exact hflat δ hδ _ (mem_image_of_mem Φ (hKα hK)) hz
      · rw [hΦ.2.1 y h2]; exact h2)
    fun x hx h1 => by
      rw [hptsβ] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hΦ.1] at h1 ⊢
      rcases hβ y hy with ⟨f, hf, rfl⟩ | ⟨-, hle⟩
      · exact ⟨f, hf, rfl⟩
      · linarith
  obtain ⟨δ, ⟨⟨⟨⟨hfront, hgr⟩, hδw⟩, hδμ⟩, hshave⟩, hδ0, hδ1⟩ :=
    ((((((eventually_exists_turnFront hψ hcol hag hagβ he h0).and hgraphs).and
      ((eventually_le_nhds hw).filter_mono nhdsWithin_le_nhds)).and
      ((eventually_lt_nhds hμ0).filter_mono nhdsWithin_le_nhds)).and
      hWα.eventually_slabPiece_top).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨γ, W, κ, hband, hom, hhi, hlo, hκ, hκb, -⟩ := hfront
  obtain ⟨hgap', hlev, hside⟩ := hκ.top_bounds
  obtain ⟨hgraph, hVh, hgimg⟩ := hgr
  have hface : ∀ x : E, faceLevel true x = 1 - x 2 := fun x => by simp [faceLevel, edgeLevel]
  have hbelow : slabFramedPoints γ W ∩ {x | x.1 2 ≤ 1 - δ} =
      slabFramed '' α.support ∩ {x | x.1 2 ≤ 1 - δ} := by
    have : ({x | δ ≤ faceLevel true x.1} : Set (E × E)) = {x | x.1 2 ≤ 1 - δ} :=
      Set.ext fun x => by simp only [mem_ofPred_eq, hface]; constructor <;> intro h <;> linarith
    rwa [this] at hhi
  have habove : slabFramedPoints γ W ∩ {x | 1 - δ ≤ x.1 2} =
      slabFramed '' K ∩ {x | 1 - δ ≤ x.1 2} ∪
        (fun t => (κ t, columnField r)) '' Icc (0 : ℝ) 1 := by
    have : ({x | faceLevel true x.1 ≤ δ} : Set (E × E)) = {x | 1 - δ ≤ x.1 2} :=
      Set.ext fun x => by simp only [mem_ofPred_eq, hface]; constructor <;> intro h <;> linarith
    rwa [this] at hlo
  obtain ⟨W', hW', hom', hpts'⟩ := hΦ.2.2 hband fun x hx => by
    rcases le_total (x.1 2) (1 - δ) with h | h
    · exact .inr (hbelow ▸ ⟨hx, h⟩ : x ∈ slabFramed '' α.support ∩ {x | x.1 2 ≤ 1 - δ}).1
    · have : x ∈ slabFramed '' K ∩ {x | 1 - δ ≤ x.1 2} ∪
          (fun t => (κ t, columnField r)) '' Icc (0 : ℝ) 1 := habove ▸ ⟨hx, h⟩
      rcases this with hK | ⟨t, -, rfl⟩
      · exact .inr (hKα hK.1)
      · exact .inl (by simp [columnField])
  -- the band below
  obtain ⟨γT, WT, hT, homT⟩ := hshave fun cc t ht hz =>
    hflat δ hδw _ (hptsα ▸ mem_slabFramedPoints.2 ⟨cc, t, ht, rfl⟩) hz.ge
  have hT' : IsSlabPiece 0 (1 - δ) (slabFramedPoints γ W') e' γT WT := by
    refine ⟨hT.band, hT.framedPoints_eq.trans (slabPiece_congr ?_)⟩
    rw [(inter_levels hW' _).1, (inter_levels hWα _).1, hpts', hptsα]
    show Φ '' _ ∩ {x | x.1 2 ∈ Iic (1 - δ)} = Φ '' _ ∩ {x | x.1 2 ∈ Iic (1 - δ)}
    rw [hΦ.image_inter, hΦ.image_inter]
    exact congrArg (Φ '' ·) hbelow.symm
  -- the layer above
  have hends : ∀ b : Fin 2, κ ((b : ℕ) : ℝ) 2 = 1 - δ := fun b => by
    have := (hκb b).2
    rw [hface] at this
    linarith
  obtain ⟨eX, γX, WX, hX, hval⟩ := exists_capPiece ω (show 1 - δ < 1 by linarith) hgraph
    (fun j => (hVh j).1) (fun j => (hVh j).2) hκ.smooth hκ.front_injOn hκ.front_immersed hgap'
    hlev hends hκ.transverse (show 0 < r / 2 from half_pos hcol.1) (.inr rfl) hside
  have hKtop : Φ '' (slabFramed '' K ∩ {x | 1 - δ ≤ x.1 2}) =
      slabFramedPoints (tangleSlab β.toTangle).1 Wβ ∩ {x | 1 - δ ≤ x.1 2} := by
    rw [hptsβ]
    refine Eq.trans ?_ (hΦ.image_inter _ (Ici (1 - δ))).symm
    refine congrArg (Φ '' ·) (Set.ext fun x => ⟨fun h => ?_, fun h => ?_⟩)
    · exact ⟨image_mono (hagβ.1 ▸ subset_union_left) h.1, h.2⟩
    · refine ⟨(hβ x h.1).resolve_right fun h' => ?_, h.2⟩
      have : 1 - δ ≤ x.1 2 := h.2
      linarith [h'.2]
  have hX' : IsSlabPiece (1 - δ) 1 (slabFramedPoints γ W') eX γX WX := by
    refine ⟨hX.band, hX.framedPoints_eq.trans (slabPiece_congr ?_)⟩
    rw [(inter_levels hW' _).2, hpts']
    show _ = Φ '' _ ∩ {x | x.1 2 ∈ Ici (1 - δ)}
    rw [hΦ.image_inter]
    show _ = Φ '' (slabFramedPoints γ W ∩ {x | 1 - δ ≤ x.1 2})
    rw [habove, image_union, hKtop, hgimg, image_image Φ,
      image_congr fun t (_ : t ∈ Icc (0 : ℝ) 1) =>
      hΦ.2.1 (κ t, columnField r) (by simp [columnField])]
    refine inter_eq_left.2 (union_subset (iUnion_subset fun j => ?_) ?_)
    · rintro _ ⟨z, hz, rfl⟩; simpa [hgraph.apply_two] using hz
    · rintro _ ⟨t, ht, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      · have := hends 0; simp at this; simp [this]; linarith
      · have := hends 1; simp at this; simp [this]; linarith
      · exact Ioo_subset_Icc_self (hlev t ht')
  rw [show tangleSlab β.toTangle = ((tangleSlab β.toTangle).1, (tangleSlab β.toTangle).2) from rfl,
    slabValue_eq_of_homotopic ω hom, slabValue_eq_of_homotopic ω hom',
    slabValue_eq_mul_of_pieces ω ⟨by linarith, by linarith⟩ hW' hT' hX', hval, Matrix.mul_smul,
    slabValue_eq_of_homotopic ω homα, slabValue_eq_of_homotopic ω homT]
  simp

end Canon.QuantumTrace

end
