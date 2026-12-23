import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabShave
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.TopFace

/-!
# The band of a small arc added at the top

When a small arc is added at an edge over the top face, the slab band of the tangle is, cut just
below the face, that of the other tangle and a layer with a minimum and a negative curl.

## Main results

* `Canon.QuantumTrace.slabValue_capExtension_top`
-/

noncomputable section

open scoped Topology Manifold
open Set Filter Function Sum

namespace Canon.QuantumTrace

open Skein StripModel PlanarMatching

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {c r : ℝ}
  {α β : StatedTangle (surface false).punctured} {ε ε' : ℤˣ} {n m : ℕ} {i : Fin (m + 1)}
  {e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m} {e' : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin (m + 2)}
  {R : Type*} [CommRing R] (ω : Rˣ)

/-- **A small arc added at the top.** Its slab band has the value of that of the other tangle times
that of a minimum, with a negative curl. -/
theorem slabValue_capExtension_top
    (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
    (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r β.support)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r β.support)
    (hag : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r β.support β.statedEnds capModel
      {(capHighEnd, ε), (capLowEnd, ε')} α)
    (he : IsTangleNumbering β.toTangle e) (he' : IsTangleNumbering α.toTangle e')
    (hpos : ∀ k, endCoord α.toTangle (e'.symm (inr (skipEquiv i (inl k)))) =
      coordAt false (capPoint ψ c r k)) :
    slabValue ω e' (tangleSlab α.toTangle) = (((curlFactor ω)⁻¹ : Rˣ) : R) •
      (slabValue ω e (tangleSlab β.toTangle) *
        weightMatrix (cupWeight ω) (capWeight ω) (cupAt i)) := by
  have hP : ∀ k, (![capLowEnd, capHighEnd] k) 0 = 0 ∧ |(![capLowEnd, capHighEnd] k) 2| ≤ 1 / 4 :=
    fun k => by fin_cases k <;> simp [capLowEnd, capHighEnd] <;> norm_num
  have h0 : edgeLevel true (edgeCoord ψ 0) = 0 := edgeLevel_zero_of_top hψ he' (hP 0).1 (hpos 0)
  obtain ⟨w, hw, q₀, V₀, Φ, hΦ, -, -, -, -, -, hV₀, himg⟩ := he.isSlabBand.exists_flatFace_top
  obtain ⟨Wβ, hWβ, homβ, hptsβ⟩ := hΦ.2.2 he.isSlabBand fun x hx => .inr hx
  have hflat : ∀ δ ≤ w, ∀ x ∈ slabFramedPoints (tangleSlab β.toTangle).1 Wβ,
      1 - δ ≤ x.1 2 → x.2 2 = 0 := fun δ hδ x hx hz => by
    have hx' := (inter_levels hWβ (1 - δ)).2.symm.subset ⟨hx, hz⟩
    rw [hptsβ, himg δ hδ] at hx'
    obtain ⟨j, z, hz', rfl⟩ := mem_iUnion.1 hx'
    exact hV₀ j z ⟨by linarith [hz'.1], hz'.2⟩
  obtain ⟨q, V, hgraphs⟩ := exists_gapGraphs_top hψ hcol hgap Subset.rfl
    (hag.2 ▸ subset_union_left) he he' h0 hP hpos rfl hWβ
    ((eventually_le_nhds hw).filter_mono nhdsWithin_le_nhds |>.mono hflat)
    fun x hx _ => by
      rw [hptsβ, slabFramedPoints_tangleSlab] at hx
      obtain ⟨-, ⟨f, hf, rfl⟩, rfl⟩ := hx
      exact ⟨f, hf, (hΦ.1 _).symm⟩
  obtain ⟨δ, ⟨⟨⟨hfront, hgr⟩, hδw⟩, hshave⟩, hδ0, hδ1⟩ :=
    (((((eventually_exists_capFront hψ hcol hag he' h0).and hgraphs).and
      ((eventually_le_nhds hw).filter_mono nhdsWithin_le_nhds)).and
      hWβ.eventually_slabPiece_top).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨γ, W, κ, hA, homA, hptsA, hκ, hκ0, hκ1⟩ := hfront
  obtain ⟨hgap', hlev, hside⟩ := hκ.top_bounds
  obtain ⟨hgraph, hVh, hgimg⟩ := hgr
  obtain ⟨W', hW', hom', hpts'⟩ := hΦ.2.2 hA fun x hx => by
    rw [hptsA] at hx
    rcases hx with hx | ⟨t, -, rfl⟩
    · exact .inr (slabFramedPoints_tangleSlab β.toTangle ▸ hx)
    · exact .inl (by simp [columnField])
  rw [hptsA, ← slabFramedPoints_tangleSlab, image_union, ← hptsβ, image_image,
    image_congr fun t (_ : t ∈ Icc (0 : ℝ) 1) =>
      hΦ.2.1 (κ t, columnField r) (by simp [columnField])] at hpts'
  have hends : ∀ b : Fin 2, κ ((b : ℕ) : ℝ) 2 = 1 := fun b => by
    have hval : ∀ v : E, v 0 = 0 → edgeSlab ψ c r v 2 = 1 := fun v hv => by
      have := edgeLevel_edgeCoord_zero hψ h0 (v := Skein.planePoint v)
        (by simp [Skein.planePoint, hv])
      simp [edgeLevel] at this
      simp [edgeSlab_eq]
      linarith
    fin_cases b
    · simpa [hκ0] using hval _ (hP 0).1
    · simpa [hκ1] using hval _ (hP 1).1
  have hκI : ∀ t ∈ Icc (0 : ℝ) 1, κ t 2 ∈ Ioc (1 - δ) 1 := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · have := hends 0; simp at this; simp [this, hδ0]
    · have := hends 1; simp at this; simp [this, hδ0]
    · exact Ioo_subset_Ioc_self (hlev t ht')
  -- the band below
  obtain ⟨γX, WX, hX, homX⟩ := hshave fun d t ht hz =>
    hflat δ hδw _ (mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩) hz.ge
  have hX' : IsSlabPiece 0 (1 - δ) (slabFramedPoints γ W') e γX WX :=
    ⟨hX.band, hX.framedPoints_eq.trans (slabPiece_congr (by
      rw [hpts', union_inter_distrib_right, show (fun t => (κ t, columnField r)) '' Icc 0 1 ∩
        {x | x.1 2 ∈ Icc 0 (1 - δ)} = ∅ from subset_empty_iff.1 fun _ ⟨⟨t, ht, e⟩, hx⟩ =>
          (hκI t ht).1.not_ge (e ▸ hx).2, union_empty]))⟩
  -- the layer above
  obtain ⟨eT, γT, WT, hT, hval⟩ := exists_cupPiece ω (k := 1) (show 1 - δ < 1 by linarith) hgraph
    (fun j => (hVh j).1) (fun j => (hVh j).2) hκ.smooth hκ.front_injOn hκ.front_immersed hgap'
    hlev hends hκ.transverse (show 0 < r / 2 from half_pos hcol.1) (.inr rfl) hside
  have hT' : IsSlabPiece (1 - δ) 1 (slabFramedPoints γ W') eT γT WT := by
    refine ⟨hT.band, hT.framedPoints_eq.trans (slabPiece_congr ?_)⟩
    rw [hpts', union_inter_distrib_right (slabFramedPoints (tangleSlab β.toTangle).1 Wβ),
      (inter_levels hWβ _).2, hgimg, union_inter_distrib_right]
    congr 1
    refine inter_eq_left.2 (iUnion_subset fun j => ?_)
    rintro _ ⟨z, hz, rfl⟩
    simpa [hgraph.apply_two] using hz
  rw [slabValue_eq_of_homotopic ω homA, slabValue_eq_of_homotopic ω hom',
    slabValue_eq_mul_of_pieces ω ⟨by linarith, by linarith⟩ hW' hX' hT', hval, Matrix.mul_smul,
    zpow_neg, zpow_one, ← slabValue_eq_of_homotopic ω homX, ← slabValue_eq_of_homotopic ω homβ]

end Canon.QuantumTrace

end
