import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CapBottom
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.StrandFront

/-!
# A boundary triple at the bottom

When the edge of a boundary triple over the model triangle is at the bottom of the slab, the slab
band of the tangle with a turnback is, cut near the bottom, a minimum followed by the slab band of
the tangle with two strands.

## Main results

* `Canon.QuantumTrace.slabValue_turnback_bottom`
-/

noncomputable section

open Set Filter Function Sum
open scoped Manifold Topology

namespace Canon.QuantumTrace

open Skein StripModel PlanarMatching

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] (ω : Rˣ) {α β : StatedTangle (surface false).punctured}
  {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {c r : ℝ}
  {K : Set (FramedPoint (surface false).punctured)}
  {Ends : Set (((surface false).punctured × ℝ) × ℤˣ)} {Mα Mβ : Set (E × ℤˣ)}

/-- **The turnback at the bottom.** The slab band of the tangle with the turnback of a boundary
triple at the bottom has the value of a minimum followed by that of the tangle with the two
strands. -/
theorem slabValue_turnback_bottom
    (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
    (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (hag : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K Ends strandsModel Mα α)
    (hagβ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K Ends turnbackModel Mβ β)
    {n m : ℕ} (i : Fin (n + 1)) {e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m}
    {e' : Fin α.numArcs × Fin 2 ≃ Fin (n + 2) ⊕ Fin m} (he : IsTangleNumbering β.toTangle e)
    (he' : IsTangleNumbering α.toTangle e')
    (hpos : ∀ k, endCoord α.toTangle (e'.symm (inl (skipEquiv i (inl k)))) =
      coordAt false (strandPoint ψ c r k)) :
    slabValue ω e (tangleSlab β.toTangle) = weightMatrix (cupWeight ω) (capWeight ω) (cupAt i) *
      slabValue ω e' (tangleSlab α.toTangle) := by
  have hr := hcol.1
  have hA := he'.isSlabBand
  set M := c + slabShift (edgeCoord ψ 0) with hM
  -- the edge is at the bottom
  have hlow : ∀ j, (endCoord α.toTangle (e'.symm (inl j))).1 = 0 := fun j =>
    endCoord_fst_eq_zero he' (e'.apply_symm_apply (inl j))
  have hv : ∀ k, (![strandLowEnd, strandHighEnd] k : E) 0 = 0 := fun k => by
    fin_cases k <;> simp [strandLowEnd, strandHighEnd]
  have h0 : edgeLevel false (edgeCoord ψ 0) = 0 := by
    have h := hlow (skipEquiv i (inl 0))
    rw [hpos] at h
    refine edgeLevel_center hψ (v := Skein.planePoint (strandLowEnd : E))
      (by simp [Skein.planePoint, strandLowEnd]) ?_
    simpa [coordAt_edgeColumn, edgeLevel] using h
  -- the graphs near the bottom
  obtain ⟨w, hw, q, V, Φ, hΦ, hq, hV, hq2, hqend, hVh, hV2, hqpts⟩ := hA.exists_flatFace_bottom
  obtain ⟨Wα, hbα, homα, hptα⟩ := hΦ.2.2 hA fun x hx => .inr hx
  rw [slabFramedPoints_tangleSlab] at hΦ hqpts hptα
  have hqx : ∀ j, q j 0 0 = slabPoint (endCoord α.toTangle (e'.symm (inl j))) 0 := fun j => by
    rw [hqend j, ← slabKey_eq_slabPoint]
    rfl
  have hX : StrictMono fun j => q j 0 0 := fun j k hjk => by
    simpa [hqend] using hA.bottom_strictMono hjk
  have hk : ∀ k, 2 * q (skipEquiv i (inl k)) 0 0 = M + r * ![-(1 / 4), 1 / 4] k := fun k => by
    rw [hqx, hpos]
    refine ((edgeSlab_edge hψ c r h0 (hv k)).2).trans ?_
    fin_cases k <;> simp [strandLowEnd, strandHighEnd, hM] <;> ring
  have hside := strand_gap hψ h0 hcol hgap hag hX (fun j => ?_) hk
  swap
  · have hf := α.toTangle.endPoint_mem_support
      ((e'.symm (inl j)).1, finTwoEquiv (e'.symm (inl j)).2)
    refine ⟨_, hf, Ioo_subset_Icc_self (α.height_mem_of_mem_support hf), ?_, (hqx j).symm⟩
    simpa [faceLevel, edgeLevel, slabFramed, frameCoord, slabPoint, endCoord] using hlow j
  have hgap' := eventually_isGapGraphs (i := i) (Q := fun j => q (skipEquiv i (inr j)))
    (V := fun j => V (skipEquiv i (inr j))) (c := 0) (u := (M - r / 2) / 2)
    (w := (M + r / 2) / 2) (fun j => hq _) (fun j => hV _) (fun j => hq2 _)
    (fun j k hjk => hX (Fin.lt_def.2 (by
      have := Fin.lt_def.1 hjk
      simp only [skipEquiv_inr]
      split_ifs <;> omega)))
    (fun j hj => by linarith [(hside j).1 hj]) (fun j hj => by linarith [(hside j).2 hj])
    fun j => ⟨hV2 _ 0 ⟨le_rfl, hw.le⟩, hVh _⟩
  have hrest := eventually_rest_graphs hψ h0 hcol hag (i := i) hΦ.1
    (fun j => (hq j).continuous) hq2 hw
    (by simp only [faceLevel, edgeLevel, Bool.false_eq_true, if_false]; exact hqpts w le_rfl) hk
    fun j => by
      by_cases hj : (j : ℕ) < i
      · have := (hside j).1 hj
        rw [le_abs]; right
        simp; linarith
      · have := (hside j).2 hj
        rw [le_abs]; left
        simp; linarith
  -- the level of the cut
  obtain ⟨δ, ⟨⟨⟨⟨γ, W, κ, hband, hom, habove, hbelow, hκ, hends, -, -⟩, hrest⟩, hgap'⟩,
    hshave⟩, hδ⟩ := (((((eventually_exists_turnFront hψ hcol hag hagβ he h0).and hrest).and
      hgap').and hbα.eventually_slabPiece_bottom).and
        (Ioo_mem_nhdsGT (lt_min hw one_pos))).exists
  have hδw : δ ≤ w := hδ.2.le.trans (min_le_left _ _)
  simp only [faceLevel, edgeLevel, Bool.false_eq_true, if_false] at habove hbelow hrest
  replace hrest : Φ '' (slabFramed '' K) ∩ {x | x.1 2 ∈ Icc 0 δ} =
      ⋃ j, (fun z => (q (skipEquiv i (inr j)) z, V (skipEquiv i (inr j)) z)) '' Icc 0 δ := hrest
  rw [zero_sub, zero_add] at hgap'
  -- the flattened band of the tangle with the turnback
  obtain ⟨Wβ, hbβ, homβ, hptβ⟩ := hΦ.2.2 hband fun x hx => by
    rcases le_total δ (x.1 2) with h | h
    · exact .inr (habove ▸ ⟨hx, h⟩ : x ∈ slabFramed '' α.support ∩ {x | δ ≤ x.1 2}).1
    · rcases (hbelow ▸ ⟨hx, h⟩ : x ∈ slabFramed '' K ∩ {x | x.1 2 ≤ δ} ∪
        (fun t => (κ t, columnField r)) '' Icc (0 : ℝ) 1) with hK | ⟨t, -, rfl⟩
      · exact .inr (image_mono (hag.1 ▸ subset_union_left) hK.1)
      · exact .inl (by simp [columnField])
  -- the part above
  obtain ⟨γX, WX, hpX, homX⟩ := hshave fun d t ht hz => by
    have hmem : ((tangleSlab α.toTangle).1 d t, Wα d t) ∈
        ⋃ j, (fun z => (q j z, V j z)) '' Icc 0 δ := by
      rw [← hqpts δ hδw, ← hptα]
      exact ⟨mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩, by simp [hz, hδ.1.le]⟩
    obtain ⟨j, z, hz', he⟩ := mem_iUnion.1 hmem
    rw [← show V j z = Wα d t from congrArg Prod.snd he]
    exact hV2 j z ⟨hz'.1, hz'.2.trans hδw⟩
  have hpX' : IsSlabPiece δ 1 (slabFramedPoints γ Wβ) e' γX WX := ⟨hpX.band, by
    rw [hpX.framedPoints_eq, slabPiece, slabPiece, hptα, hptβ, hΦ.image_inter, hΦ.image_inter]
    congr 2
    ext x
    constructor <;> rintro ⟨hx, hl⟩
    · exact ⟨(habove.symm ▸ ⟨hx, hl.1⟩ : x ∈ slabFramedPoints γ W ∩ {x | δ ≤ x.1 2}).1, hl⟩
    · exact ⟨(habove ▸ ⟨hx, hl.1⟩ : x ∈ slabFramed '' α.support ∩ {x | δ ≤ x.1 2}).1, hl⟩⟩
  -- the layer
  have hlev : ∀ t ∈ Ioo (0 : ℝ) 1, κ t 2 ∈ Ioo 0 δ := fun t ht => by
    simpa [edgeLevel] using hκ.level_mem t ht
  have hend : ∀ b : Fin 2, κ ((b : ℕ) : ℝ) 2 = δ := fun b => by
    simpa [faceLevel, edgeLevel] using (hends b).2
  obtain ⟨eT, γT, WT, hpT, hvalT⟩ := exists_cupPiece ω (k := 0) (ρ := r / 2) (g := κ) hδ.1
    (hgap'.mono (Icc_subset_Icc_left (by linarith [hδ.1])))
    (fun j => hV2 _ 0 ⟨le_rfl, hw.le⟩) (fun j => hV2 _ δ ⟨hδ.1.le, hδw⟩) hκ.smooth
    hκ.front_injOn hκ.front_immersed (fun t ht => by
      have := abs_lt.1 (hκ.near_mid t ht)
      constructor <;> linarith)
    hlev hend hκ.transverse (by positivity) (.inl rfl) fun t ht hz => by
      simpa using hκ.level_dir t ht hz
  have hpT' : IsSlabPiece 0 δ (slabFramedPoints γ Wβ) eT γT WT := ⟨hpT.band, by
    have harc : (fun t => (κ t, (!₂[r / 2, 0, 0] : E))) '' Icc 0 1 =
        Φ '' ((fun t => (κ t, columnField r)) '' Icc (0 : ℝ) 1) := by
      rw [image_image]
      exact image_congr fun t _ => (hΦ.2.1 (κ t, columnField r) (by simp [columnField])).symm
    rw [hpT.framedPoints_eq, slabPiece, slabPiece, ← hrest, harc, hptβ,
      union_inter_distrib_right, inter_assoc, inter_self, hΦ.image_inter, hΦ.image_inter,
      hΦ.image_inter, ← image_union, ← union_inter_distrib_right]
    congr 2
    ext x
    constructor
    · rintro ⟨hx | hx, hl⟩
      · exact ⟨(hbelow.symm ▸ Or.inl ⟨hx, hl.2⟩ :
          x ∈ slabFramedPoints γ W ∩ {x | x.1 2 ≤ δ}).1, hl⟩
      · exact ⟨(hbelow.symm ▸ Or.inr hx : x ∈ slabFramedPoints γ W ∩ {x | x.1 2 ≤ δ}).1, hl⟩
    · rintro ⟨hx, hl⟩
      exact ⟨(hbelow ▸ ⟨hx, hl.2⟩ : x ∈ slabFramed '' K ∩ {x | x.1 2 ≤ δ} ∪
        (fun t => (κ t, columnField r)) '' Icc (0 : ℝ) 1).imp And.left id, hl⟩⟩
  rw [slabValue_eq_of_homotopic ω hom, slabValue_eq_of_homotopic ω homβ,
    slabValue_eq_mul_of_pieces ω ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ hbβ hpT' hpX', hvalT,
    ← slabValue_eq_of_homotopic ω homX, ← slabValue_eq_of_homotopic ω homα]
  simp

end Canon.QuantumTrace

end
