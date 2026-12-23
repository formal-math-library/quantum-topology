/-
A subdivision adapted to a reversing low extension of the identity.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.OffRefinement
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.LowMove
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.JunctionCone
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ReflectedBlocks

/-!
# The subdivision of a reflection

A low extension of the identity to the opposite orientation carries the block of each vertex and
edge of the polyhedron onto itself, fixed on the polyhedron, and so keeps the cells of the chains
with such a face off the polyhedron.  Subdividing edges of the second derived subdivision gives one
that makes it a reflection.

## Main results

* `ShadowSignature.bijOn_block`, `ShadowSignature.hasSign_block`,
  `ShadowSignature.image_junction`: the map on the blocks and on the shared cells.
* `ShadowSignature.exists_reflectedSubdivision`: the subdivision.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet)
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E}
  {hc : IsCentreMap K c} {X : Set E} {ω : K.Orientation 4} {H : E → E} {τ σ : Finset E}

omit [FiniteDimensional ℝ E] in
/-- The blocks of vertices and edges lie in their union. -/
theorem block_subset_lowUnion (hτ : τ ∈ (restrict K X).faces) (hτ2 : τ.card ≤ 2) :
    dualCell (derived K c hc) c₁ {c τ} ⊆ lowUnion hc c₁ X :=
  subset_biUnion_of_mem (u := fun τ => dualCell (derived K c hc) c₁ {c τ})
    (show τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2} from ⟨hτ, hτ2⟩)

omit [FiniteDimensional ℝ E] in
/-- The union of the blocks is a chain set. -/
theorem lowUnion_eq_chainSet :
    lowUnion hc c₁ X = chainSet (derived K c hc) c₁
      {d | ∃ τ ∈ (restrict K X).faces, τ.card ≤ 2 ∧ c τ ∈ d} := by
  ext x
  constructor
  · intro hx
    obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
    obtain ⟨C, hC, -, hCs, hxC⟩ := mem_dualCell.1 hxτ
    exact mem_iUnion₂.2 ⟨C, ⟨hC, fun d hd =>
      ⟨τ, hτ.1, hτ.2, Finset.singleton_subset_iff.1 (hCs d hd)⟩⟩, hxC⟩
  · intro hx
    obtain ⟨C, ⟨hC, hCS⟩, hxC⟩ := mem_iUnion₂.1 hx
    have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by simp [h] at hxC
    obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
    obtain ⟨τ, hτ, hτ2, hτm⟩ := hCS hm
    refine block_subset_lowUnion hτ hτ2 (convexHull_subset_dualCell hC hne (fun d hd => ?_) hxC)
    exact Finset.singleton_subset_iff.2 ((hC.2 m hm d hd).elim (fun h => h hτm) fun h =>
      (Finset.eq_of_subset_of_card_le h (hmin d hd)).symm ▸ hτm)

variable (hH : IsLowExtension hc hc c₁ c₁ ω ω.reverse X id H)
include hH

omit [FiniteDimensional ℝ E] in
/-- The map carries each block of a vertex or an edge onto itself. -/
theorem bijOn_block (hτ : τ ∈ (restrict K X).faces) (hτ2 : τ.card ≤ 2) :
    IsPiecewiseAffineBijOn H (dualCell (derived K c hc) c₁ {c τ})
      (dualCell (derived K c hc) c₁ {c τ}) := by
  refine ⟨hH.bijOn.isPiecewiseAffineOn.mono (block_subset_lowUnion hτ hτ2), ?_⟩
  have h := (hH.bijOn.bijOn.injOn.mono (block_subset_lowUnion hτ hτ2)).bijOn_image
  rwa [hH.block τ hτ hτ2] at h

omit [FiniteDimensional ℝ E] in
/-- It is fixed on the polyhedron there. -/
theorem eqOn_block (hτ : τ ∈ (restrict K X).faces) (hτ2 : τ.card ≤ 2) :
    EqOn H id (X ∩ dualCell (derived K c hc) c₁ {c τ}) :=
  hH.eqOn.mono (inter_subset_inter_right _ (block_subset_lowUnion hτ hτ2))

omit [FiniteDimensional ℝ E] in
/-- It reverses the orientation there. -/
theorem hasSign_block (hτ : τ ∈ (restrict K X).faces) (hτ2 : τ.card ≤ 2) :
    HasSign ω ω H (dualCell (derived K c hc) c₁ {c τ}) (-1) :=
  fun p d d' hp haff hd hd' => by
    have := hH.sign p d (-d') (hp.trans (block_subset_lowUnion hτ hτ2)) haff hd
      (hasSignedVolume_reverse.2 (by rwa [neg_neg]))
    linarith

omit [FiniteDimensional ℝ E] in
/-- It carries the cells shared with the blocks of triangles onto themselves. -/
theorem image_junction (hτ : τ ∈ K.faces) (hτσ : τ ⊂ σ) (hσ : σ ∈ (restrict K X).faces)
    (hσ3 : σ.card = 3) :
    H '' dualCell (derived K c hc) c₁ {c τ, c σ} = dualCell (derived K c hc) c₁ {c τ, c σ} :=
  hH.image τ ⟨hτ, (Finset.coe_subset.2 hτσ.subset).trans hσ.2⟩ σ hσ
    (by have := Finset.card_lt_card hτσ; omega) hσ3 hτσ.subset

variable (hc₁ : IsCentreMap (derived K c hc) c₁) (h3 : ∀ t ∈ (restrict K X).faces, t.card ≤ 3)
include hc₁ h3

omit [FiniteDimensional ℝ E] in
/-- It keeps the cells of the chains with a vertex or an edge, off the polyhedron. -/
theorem mapsTo_cell {C₀ : Finset (Finset E)} (hC₀ : IsFaceChain K C₀)
    (hX : ∀ t ∈ C₀, ↑t ⊆ X) (hlow : ∃ t ∈ C₀, t.card ≤ 2) :
    MapsTo H (dualCell (derived K c hc) c₁ (C₀.image c) \ X)
      (dualCell (derived K c hc) c₁ (C₀.image c) \ X) := by
  obtain ⟨τ, hτ, hτ2⟩ := hlow
  intro x hx
  have hlow : ∀ t ∈ C₀, t ∈ (restrict K X).faces := fun t ht => ⟨hC₀.1 t ht, hX t ht⟩
  have hxB : ∀ {t}, t ∈ C₀ → x ∈ dualCell (derived K c hc) c₁ {c t} := fun {t} ht =>
    dualCell_anti (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem c ht)) hx.1
  have hcell : ∀ z ∈ C₀.image c, H x ∈ dualCell (derived K c hc) c₁ {z} := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    by_cases ht2 : t.card ≤ 2
    · exact (bijOn_block hH (hlow t ht) ht2).bijOn.mapsTo (hxB ht)
    · have ht3 : t.card = 3 := by have := h3 t (hlow t ht); omega
      have hτt : τ ⊂ t := ((hC₀.2 τ hτ t ht).resolve_right fun h => by
        have := Finset.card_le_card h; omega).ssubset_of_ne fun h => by rw [h] at hτ2; omega
      refine dualCell_anti (t := {c τ, c t}) (by simp) ((image_junction hH (hC₀.1 τ hτ) hτt
        (hlow t ht) ht3).subset (mem_image_of_mem H (dualCell_anti ?_ hx.1)))
      simp [Finset.insert_subset_iff, Finset.mem_image_of_mem c hτ, Finset.mem_image_of_mem c ht]
  have hHx : H x ∈ lowUnion hc c₁ X :=
    block_subset_lowUnion (hlow τ hτ) hτ2 ((bijOn_block hH (hlow τ hτ) hτ2).bijOn.mapsTo (hxB hτ))
  refine ⟨?_, fun h => hx.2 ?_⟩
  · obtain ⟨hA, hne, hxA⟩ := chainAt_spec hc₁
      (dualCell_subset_space hc₁ (hcell _ (Finset.mem_image_of_mem c hτ)))
    refine convexHull_subset_dualCell hA hne (fun d hd z hz => ?_)
      (openFace_subset_convexHull _ hxA)
    have := (GluingSpines.mem_chainSet_iff hc₁ hA hne hxA).1
      (dualCell_eq_chainSet.subset (hcell z hz)) (Finset.mem_coe.2 hd)
    exact Finset.singleton_subset_iff.1 this
  · exact hH.bijOn.bijOn.injOn hHx (block_subset_lowUnion (hlow τ hτ) hτ2 (hxB hτ))
      (hH.eqOn ⟨h, hHx⟩) ▸ h

/-- **The subdivision of a reflection.** -/
theorem exists_reflectedSubdivision (hK : K.faces.Finite) (hfull : fullSet K X = X) :
    ∃ (M : SimplicialComplex ℝ E) (r : E → E),
      IsReflectedSubdivision hc₁ X H M r ∧ M.faces.Finite ∧ M.space = K.space := by
  obtain ⟨⟨P, hP, hPs⟩, hU⟩ := isCompactPolyhedron_lowUnion (X := X) hK hc₁
  have hD := finite_derived (hc := hc) hK
  have hXfull : IsFullIn (derived (derived K c hc) c₁ hc₁) X :=
    isFullIn_of_fullSet (GluingSpines.fullSet_derived hc₁ (GluingSpines.fullSet_derived hc hfull))
  set 𝒮 : Set (Set E) := insert (lowUnion hc c₁ X)
    {S | ∃ C₀, IsFaceChain K C₀ ∧ S = dualCell (derived K c hc) c₁ (C₀.image c)}
  have h𝒮 : ∀ S ∈ 𝒮, IsFullIn (derived (derived K c hc) c₁ hc₁) S := by
    rintro S (rfl | ⟨C₀, -, rfl⟩)
    · rw [lowUnion_eq_chainSet]
      exact isFullIn_chainSet hc₁ _
    · rw [dualCell_eq_chainSet]
      exact isFullIn_chainSet hc₁ _
  obtain ⟨M, r, hM, hMs, hkeep, hoff, hadapt⟩ := exists_offRefinement (finite_derived hD) hXfull
    h𝒮 hP (R := P) (hPs ▸ mem_insert _ _) (H := H) (hPs ▸ hH.bijOn.isPiecewiseAffineOn) hD
    (fun x hx => by
      obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 (hH.bijOn.bijOn.mapsTo (hPs.subset hx))
      exact dualCell_subset_space hc₁ hxτ)
  refine ⟨M, r, ⟨fun C₀ hC₀ => hoff _ (mem_insert_of_mem _ ⟨C₀, hC₀, rfl⟩), hkeep,
    fun C₀ hC₀ hX hlow => mapsTo_cell hH hc₁ h3 hC₀ hX hlow,
    fun τ hτ hτX hτ2 s hs hsB => hadapt s hs
      (hPs ▸ hsB.trans (block_subset_lowUnion ⟨hτ, hτX⟩ hτ2))⟩, hM, ?_⟩
  rw [hMs, (isSubdivision_derived hc₁).space_eq, (isSubdivision_derived hc).space_eq]

end ShadowSignature

end
