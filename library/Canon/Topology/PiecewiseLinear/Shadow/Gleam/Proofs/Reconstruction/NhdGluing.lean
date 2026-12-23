/-
The bijection of derived neighbourhoods from those of the blocks.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GraphImage
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Blocks
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Gluing
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Labels
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Levels
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Centres

/-!
# Bijections of derived neighbourhoods from blocks

Let `K` and `K'` contain corresponding full subcomplexes.  A bijection of the union of the blocks
of their faces with at most two vertices, exact on the common cells, and for every triangle a
bijection of its block that agrees with it on the common part make a bijection of the derived
neighbourhoods.  It keeps the orientation as soon as the first does, because every component of
the neighbourhood contains a block of a vertex.

## Main results

* `HandleCalculus.derivedNhd_eq_blocks`: the neighbourhood is the union of the blocks.
* `HandleCalculus.exists_bijOn_derivedNhd_of_blocks`: the bijection.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon
  Canon.Ends Canon.GluingSpines Filter Topology

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F}

omit [FiniteDimensional ℝ E] in
/-- The dual cell of a vertex is a neighbourhood of it. -/
theorem dualCell_mem_nhdsWithin {T : SimplicialComplex ℝ E} (hT : T.faces.Finite)
    {c : Finset E → E} (hc : IsCentreMap T c) {w : E} (hw : ({w} : Finset E) ∈ T.faces) :
    dualCell T c {w} ∈ 𝓝[T.space] w := by
  classical
  have hD : (derived T c hc).faces.Finite := finite_derived hT
  have := hD.to_subtype
  filter_upwards [nhdsWithin_le_nhds (eventually_mem_iff_of_finite
    (s := fun x : (derived T c hc).faces ↦ convexHull ℝ ((x : Finset E) : Set E))
    (fun x ↦ (x.1.finite_toSet.isClosed_convexHull (𝕜 := ℝ))) w), self_mem_nhdsWithin] with z hz hzT
  obtain ⟨x, hx, hzx⟩ := mem_space_iff.1 ((isSubdivision_derived hc).space_eq.symm ▸ hzT :
    z ∈ (derived T c hc).space)
  have hwx := hz ⟨x, hx⟩ hzx
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hx
  refine convexHull_subset_dualCell hC hne (fun r hr ↦ ?_) hzx
  have hwD : ({w} : Finset E) ∈ (derived T c hc).faces :=
    singleton_mem_derived.2 ⟨{w}, hw, hc.apply_singleton hw⟩
  have hmem : w ∈ C.image c := Finset.singleton_subset_iff.1 (face_subset_of_mem hwD hx
    (openFace_singleton w ▸ mem_singleton w) hwx)
  obtain ⟨r', hr', he⟩ := Finset.mem_image.1 hmem
  obtain rfl : r' = {w} := hc.injOn (hC.1 r' hr') hw (he.trans (hc.apply_singleton hw).symm)
  rcases hC.2 r hr {w} hr' with h | h
  · rcases Finset.subset_singleton_iff.1 h with h | h
    · exact absurd h (T.nonempty_of_mem_faces (hC.1 r hr)).ne_empty
    · exact h ▸ subset_rfl
  · exact h

variable {c c₁ : Finset E → E} {X : Set E} (hc : IsCentreMap K c)

omit [FiniteDimensional ℝ E] in
/-- The derived neighbourhood of a full subcomplex is the union of the blocks of its faces. -/
theorem derivedNhd_eq_blocks (hX : fullSet K X = X) :
    derivedNhd (derived K c hc) c₁ X =
      ⋃ τ ∈ (restrict K X).faces, dualCell (derived K c hc) c₁ {c τ} := by
  ext x
  simp only [derivedNhd, mem_iUnion₂]
  constructor
  · rintro ⟨v, hv, hx⟩
    obtain ⟨C, hC, ⟨r, hr⟩, hCv, -⟩ := mem_dualCell.1 hx
    obtain ⟨τ, hτ, rfl⟩ := singleton_mem_derived.1
      ((derived K c hc).down_closed (hC.1 r hr) (hCv r hr) (Finset.singleton_nonempty v))
    exact ⟨τ, ⟨hτ, (centre_mem_iff hc hX hτ).1 hv⟩, hx⟩
  · rintro ⟨τ, hτ, hx⟩
    exact ⟨c τ, (centre_mem_iff hc hX hτ.1).2 hτ.2, hx⟩

omit [FiniteDimensional ℝ E] in
/-- The derived neighbourhood contains its full subcomplex. -/
theorem subset_derivedNhd_of_full (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hX : fullSet (derived K c hc) X = X) : X ⊆ derivedNhd (derived K c hc) c₁ X := by
  classical
  intro x hx
  rw [← hX] at hx
  obtain ⟨t, ⟨ht, htX⟩, hxt⟩ := mem_iUnion₂.1 hx
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace _
    ((derived K c hc).convexHull_subset_space ht hxt)
  obtain ⟨C, hC, hne, hCu, hxC⟩ := exists_chain_mem_convexHull hc₁ hu hxu
  have hut := face_subset_of_mem hu ht hxu hxt
  obtain ⟨r, hr, hmin⟩ := C.exists_min_image Finset.card hne
  obtain ⟨v, hv⟩ := (derived K c hc).nonempty_of_mem_faces (hC.1 r hr)
  refine mem_derivedNhd.2 ⟨C, hC, hne, ⟨v, htX (hut (hCu r hr hv)), fun r' hr' ↦ ?_⟩, hxC⟩
  rcases hC.2 r hr r' hr' with h | h
  · exact h hv
  · exact (Finset.eq_of_subset_of_card_le h (hmin r' hr')).symm ▸ hv

omit [FiniteDimensional ℝ E] in
/-- Blocks of two faces meet in their common cell, and only if the faces are comparable. -/
theorem block_inter (hc₁ : IsCentreMap (derived K c hc) c₁) {σ τ : Finset E} (hσ : σ ∈ K.faces)
    (hτ : τ ∈ K.faces) :
    dualCell (derived K c hc) c₁ {c σ} ∩ dualCell (derived K c hc) c₁ {c τ} =
        dualCell (derived K c hc) c₁ {c σ, c τ} ∧
      ((dualCell (derived K c hc) c₁ {c σ} ∩ dualCell (derived K c hc) c₁ {c τ}).Nonempty →
        τ ⊆ σ ∨ σ ⊆ τ) := by
  have h : dualCell (derived K c hc) c₁ {c σ} ∩ dualCell (derived K c hc) c₁ {c τ} =
      dualCell (derived K c hc) c₁ {c σ, c τ} := by
    rw [dualCell_inter hc₁, ← Finset.insert_eq]
  refine ⟨h, fun ⟨x, hx⟩ ↦ ?_⟩
  by_contra! hne
  rw [h, dualCell_pair_eq_empty hσ hτ hne.1 hne.2] at hx
  exact hx

variable {c' c₁' : Finset F → F} (hc' : IsCentreMap K' c') {X' : Set F} {f : E → F}

/-- **The bijection of derived neighbourhoods from those of the blocks.** -/
theorem exists_bijOn_derivedNhd_of_blocks (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ 5) (hK'c : ∀ s ∈ K'.faces, s.card ≤ 5)
    (ω : K.Orientation 4) (ω' : K'.Orientation 4)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hX : fullSet K X = X) (hX₁ : fullSet (derived K c hc) X = X) (hX' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hdim : ∀ s ∈ (restrict K X).faces, s.card ≤ 3)
    {P : SimplicialComplex ℝ E} (hP : P.IsCombinatorialManifoldWithBoundary 4)
    (hPN : P.space = derivedNhd (derived K c hc) c₁ X) {H₀ : E → F}
    (hH₀ : IsPiecewiseAffineBijOn H₀
      (⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2}, dualCell (derived K c hc) c₁ {c τ})
      (⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2},
        dualCell (derived K' c' hc') c₁' {f (c τ)}))
    (hH₀f : EqOn H₀ f (X ∩
      ⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2}, dualCell (derived K c hc) c₁ {c τ}))
    (hH₀s : HasSign ω ω' H₀
      (⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2}, dualCell (derived K c hc) c₁ {c τ}) 1)
    (hH₀j : ∀ ρ ∈ (restrict K X).faces, ∀ σ ∈ (restrict K X).faces, ρ.card ≤ 2 → σ.card = 3 →
      ρ ⊆ σ → H₀ '' dualCell (derived K c hc) c₁ {c ρ, c σ} =
        dualCell (derived K' c' hc') c₁' {f (c ρ), f (c σ)})
    {H₂ : Finset E → E → F}
    (hH₂ : ∀ σ ∈ (restrict K X).faces, σ.card = 3 →
      IsPiecewiseAffineBijOn (H₂ σ) (dualCell (derived K c hc) c₁ {c σ})
          (dualCell (derived K' c' hc') c₁' {f (c σ)}) ∧
        EqOn (H₂ σ) f (X ∩ dualCell (derived K c hc) c₁ {c σ}) ∧
        ∀ ρ ∈ (restrict K X).faces, ρ.card ≤ 2 → ρ ⊆ σ →
          EqOn (H₂ σ) H₀ (dualCell (derived K c hc) c₁ {c ρ, c σ})) :
    ∃ H : E → F, IsPiecewiseAffineBijOn H (derivedNhd (derived K c hc) c₁ X)
        (derivedNhd (derived K' c' hc') c₁' X') ∧
      HasSign ω ω' H (derivedNhd (derived K c hc) c₁ X) 1 ∧ EqOn H f X := by
  classical
  set T := derived K c hc
  set T' := derived K' c' hc'
  have hT : T.faces.Finite := finite_derived hK
  have hT' : T'.faces.Finite := finite_derived hK'
  set Low := {τ ∈ (restrict K X).faces | τ.card ≤ 2}
  set Hi := {σ ∈ (restrict K X).faces | σ.card = 3}
  set U := ⋃ τ ∈ Low, dualCell T c₁ {c τ}
  set U' := ⋃ τ ∈ Low, dualCell T' c₁' {f (c τ)}
  have hRf : (restrict K X).faces.Finite := hK.subset fun s hs ↦ hs.1
  have : Finite Low := (hRf.subset fun s hs ↦ hs.1).to_subtype
  have : Finite Hi := (hRf.subset fun s hs ↦ hs.1).to_subtype
  let B : Option Hi → Set E := fun i ↦ i.elim U fun σ ↦ dualCell T c₁ {c σ}
  let B' : Option Hi → Set F := fun i ↦ i.elim U' fun σ ↦ dualCell T' c₁' {f (c σ)}
  let h : Option Hi → E → F := fun i ↦ i.elim H₀ fun σ ↦ H₂ σ
  have hBp : ∀ i, IsCompactPolyhedron (B i) := by
    rintro (_ | σ)
    · show IsCompactPolyhedron U
      rw [show U = ⋃ τ : Low, dualCell T c₁ {c τ} from biUnion_eq_iUnion _ _]
      exact isCompactPolyhedron_iUnion fun τ ↦ isCompactPolyhedron_dualCell hT
    · exact isCompactPolyhedron_dualCell hT
  -- common parts
  have hlo : ∀ σ ∈ Hi, ∀ x ∈ U ∩ dualCell T c₁ {c σ},
      ∃ ρ ∈ Low, ρ ⊆ σ ∧ x ∈ dualCell T c₁ {c ρ, c σ} := fun σ hσ x ⟨hxU, hxσ⟩ ↦ by
    obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.1 hxU
    obtain ⟨he, hor⟩ := block_inter hc hc₁ hρ.1.1 hσ.1.1
    refine ⟨ρ, hρ, (hor ⟨x, hxρ, hxσ⟩).resolve_left fun hle ↦ ?_, he ▸ ⟨hxρ, hxσ⟩⟩
    have h1 := Finset.card_le_card hle
    have h2 := hρ.2
    have h3 := hσ.2
    omega
  have hlo' : ∀ σ ∈ Hi, U' ∩ dualCell T' c₁' {f (c σ)} ⊆ H₀ '' (U ∩ dualCell T c₁ {c σ}) := by
    rintro σ hσ z ⟨hzU, hzσ⟩
    obtain ⟨ρ, hρ, hzρ⟩ := mem_iUnion₂.1 hzU
    have hρ' := (hiso.image_mem hρ.1).1
    have hσ' := (hiso.image_mem hσ.1).1
    rw [← hcc ρ hρ.1] at hzρ
    rw [← hcc σ hσ.1] at hzσ
    obtain ⟨he, hor⟩ := block_inter hc' hc₁' hρ' hσ'
    have hsub : ρ ⊆ σ := by
      rcases hor ⟨z, hzρ, hzσ⟩ with h | h
      · have h1 := Finset.card_le_card ((hiso.image_subset_iff hσ.1 hρ.1).1 h)
        have h2 := hρ.2
        have h3 := hσ.2
        omega
      · exact (hiso.image_subset_iff hρ.1 hσ.1).1 h
    have hz : z ∈ dualCell T' c₁' {f (c ρ), f (c σ)} := by
      rw [← hcc ρ hρ.1, ← hcc σ hσ.1, ← he]
      exact ⟨hzρ, hzσ⟩
    rw [← hH₀j ρ hρ.1 σ hσ.1 hρ.2 hσ.2 hsub] at hz
    refine image_mono (fun x hx ↦ ?_) hz
    rw [← (block_inter hc hc₁ hρ.1.1 hσ.1.1).1] at hx
    exact ⟨mem_biUnion hρ hx.1, hx.2⟩
  have hagree : ∀ σ ∈ Hi, EqOn (H₂ σ) H₀ (U ∩ dualCell T c₁ {c σ}) := fun σ hσ x hx ↦ by
    obtain ⟨ρ, hρ, hρσ, hxρ⟩ := hlo σ hσ x hx
    exact (hH₂ σ hσ.1 hσ.2).2.2 ρ hρ.1 hρ.2 hρσ hxρ
  have hhi : ∀ σ ∈ Hi, ∀ τ ∈ Hi,
      (dualCell T c₁ {c σ} ∩ dualCell T c₁ {c τ}).Nonempty → σ = τ := fun σ hσ τ hτ hne ↦ by
    rcases (block_inter hc hc₁ hσ.1.1 hτ.1.1).2 hne with h | h
    · exact (Finset.eq_of_subset_of_card_le h (by rw [hσ.2, hτ.2])).symm
    · exact Finset.eq_of_subset_of_card_le h (by rw [hσ.2, hτ.2])
  have hhi' : ∀ σ ∈ Hi, ∀ τ ∈ Hi,
      (dualCell T' c₁' {f (c σ)} ∩ dualCell T' c₁' {f (c τ)}).Nonempty → σ = τ :=
    fun σ hσ τ hτ hne ↦ by
    rw [← hcc σ hσ.1, ← hcc τ hτ.1] at hne
    rcases (block_inter hc' hc₁' (hiso.image_mem hσ.1).1 (hiso.image_mem hτ.1).1).2 hne with h | h
    · exact (Finset.eq_of_subset_of_card_le ((hiso.image_subset_iff hτ.1 hσ.1).1 h)
        (by rw [hσ.2, hτ.2])).symm
    · exact Finset.eq_of_subset_of_card_le ((hiso.image_subset_iff hσ.1 hτ.1).1 h)
        (by rw [hσ.2, hτ.2])
  obtain ⟨H, hH, hHi⟩ := exists_bijOn_glue (B := B) (B' := B') (h := h) hBp (by
      rintro (_ | σ)
      · exact hH₀
      · exact (hH₂ σ σ.2.1 σ.2.2).1) (by
      rintro (_ | σ) (_ | τ) x hx
      · rfl
      · exact (hagree τ τ.2 hx).symm
      · exact hagree σ σ.2 ⟨hx.2, hx.1⟩
      · obtain rfl := Subtype.ext (hhi σ σ.2 τ τ.2 ⟨x, hx⟩)
        rfl) (by
      rintro (_ | σ) (_ | τ) z hz
      · obtain ⟨x, hx, rfl⟩ := hH₀.bijOn.surjOn hz.1
        exact mem_image_of_mem _ ⟨hx, hx⟩
      · exact hlo' τ τ.2 hz
      · obtain ⟨x, hx, rfl⟩ := hlo' σ σ.2 ⟨hz.2, hz.1⟩
        exact ⟨x, ⟨hx.2, hx.1⟩, hagree σ σ.2 hx⟩
      · obtain rfl := Subtype.ext (hhi' σ σ.2 τ τ.2 ⟨z, hz⟩)
        obtain ⟨x, hx, rfl⟩ := (hH₂ σ σ.2.1 σ.2.2).1.bijOn.surjOn hz.1
        exact mem_image_of_mem _ ⟨hx, hx⟩)
  -- the unions are the neighbourhoods
  have hcases : ∀ τ ∈ (restrict K X).faces, τ ∈ Low ∨ τ ∈ Hi := fun τ hτ ↦ by
    rcases (hdim τ hτ).lt_or_eq with h | h
    exacts [.inl ⟨hτ, by omega⟩, .inr ⟨hτ, h⟩]
  have hN : ⋃ i, B i = derivedNhd T c₁ X := by
    rw [derivedNhd_eq_blocks hc hX]
    refine Subset.antisymm (iUnion_subset ?_) (iUnion₂_subset fun τ hτ ↦ ?_)
    · rintro (_ | σ)
      · exact biUnion_subset_biUnion_left fun τ hτ ↦ hτ.1
      · exact subset_biUnion_of_mem (u := fun τ ↦ dualCell T c₁ {c τ}) σ.2.1
    · rcases hcases τ hτ with h | h
      · exact (subset_biUnion_of_mem (u := fun τ ↦ dualCell T c₁ {c τ}) h).trans
          (subset_iUnion B none)
      · exact subset_iUnion B (some ⟨τ, h⟩)
  have hN' : ⋃ i, B' i = derivedNhd T' c₁' X' := by
    rw [derivedNhd_eq_blocks hc' hX']
    refine Subset.antisymm (iUnion_subset ?_) (iUnion₂_subset fun τ' hτ' ↦ ?_)
    · rintro (_ | σ)
      · refine iUnion₂_subset fun τ hτ ↦ ?_
        rw [← hcc τ hτ.1]
        exact subset_biUnion_of_mem (u := fun τ ↦ dualCell T' c₁' {c' τ}) (hiso.image_mem hτ.1)
      · show dualCell T' c₁' {f (c σ)} ⊆ _
        rw [← hcc σ σ.2.1]
        exact subset_biUnion_of_mem (u := fun τ ↦ dualCell T' c₁' {c' τ}) (hiso.image_mem σ.2.1)
    · rw [hiso.faces_eq] at hτ'
      obtain ⟨τ, hτ, rfl⟩ := hτ'
      rw [hcc τ hτ]
      rcases hcases τ hτ with h | h
      · exact (subset_biUnion_of_mem (u := fun τ ↦ dualCell T' c₁' {f (c τ)}) h).trans
          (subset_iUnion B' none)
      · exact subset_iUnion B' (some ⟨τ, h⟩)
  rw [hN, hN'] at hH
  have hXN : X ⊆ derivedNhd T c₁ X := subset_derivedNhd_of_full hc hc₁ hX₁
  refine ⟨H, hH, ?_, fun x hx ↦ ?_⟩
  swap
  · obtain ⟨_ | σ, hi⟩ := mem_iUnion.1 (hN.symm ▸ hXN hx : x ∈ ⋃ i, B i)
    · exact (hHi none hi).trans (hH₀f ⟨hx, hi⟩)
    · exact (hHi (some σ) hi).trans ((hH₂ σ σ.2.1 σ.2.2).2.1 ⟨hx, hi⟩)
  -- each component contains a vertex of the subcomplex
  have hNK : derivedNhd T c₁ X ⊆ K.space :=
    (derivedNhd_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.subset
  have hNK' : derivedNhd T' c₁' X' ⊆ K'.space :=
    (derivedNhd_subset_space hc₁').trans (isSubdivision_derived hc').space_eq.subset
  have hcomp : ∀ x ∈ P.space,
      HasSign ω ω' H (restrict P (connectedComponentIn P.space x)).space 1 := by
    intro x hx
    obtain ⟨hPx, hPxs⟩ := isCombinatorialManifoldWithBoundary_component (m := 3) hP x
    set P₀ := restrict P (connectedComponentIn P.space x)
    have hP₀P : P₀.space ⊆ P.space := hPxs.trans_subset (connectedComponentIn_subset _ _)
    have hP₀N : P₀.space ⊆ derivedNhd T c₁ X := hP₀P.trans hPN.subset
    obtain ⟨Q, hQ, hQs⟩ := isCompactPolyhedron_image ⟨P₀, hPx.1, rfl⟩ (hH.1.mono hP₀N)
    have hxN := hPN.subset hx
    rw [derivedNhd_eq_blocks hc hX] at hxN
    obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hxN
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hτ.1
    have hvK : ({v} : Finset E) ∈ K.faces :=
      K.down_closed hτ.1 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have hvL : ({v} : Finset E) ∈ Low :=
      ⟨⟨hvK, by simpa using hτ.2 hv⟩, by simp⟩
    have hvT : ({v} : Finset E) ∈ T.faces :=
      singleton_mem_derived.2 ⟨{v}, hvK, hc.apply_singleton hvK⟩
    have hcτ : ({c τ} : Finset E) ∈ T.faces := singleton_mem_derived.2 ⟨τ, hτ.1, rfl⟩
    have hcell : dualCell T c₁ {c τ} ⊆ P.space := by
      rw [hPN, derivedNhd_eq_blocks hc hX]
      exact subset_biUnion_of_mem (u := fun τ ↦ dualCell T c₁ {c τ}) hτ
    have hcτmem : c τ ∈ dualCell T c₁ {c τ} := by
      have h := centre_mem_dualCell (c := c₁) hcτ
      rwa [hc₁.apply_singleton hcτ] at h
    have htau : convexHull ℝ (τ : Set E) ⊆ P.space := fun z hz ↦ hPN ▸
      hXN (hX.subset (mem_iUnion₂.2 ⟨τ, hτ, hz⟩))
    have hmid : c τ ∈ connectedComponentIn P.space x :=
      ((starConvex_dualCell (c := c₁) hcτ).isPathConnected
        (centre_mem_dualCell hcτ)).isConnected.isPreconnected.subset_connectedComponentIn
          hxτ hcell hcτmem
    have hvx : v ∈ connectedComponentIn P.space x := by
      rw [connectedComponentIn_eq hmid]
      exact (convex_convexHull ℝ (τ : Set E)).isPreconnected.subset_connectedComponentIn
        (openFace_subset_convexHull τ (hc τ hτ.1)) htau (subset_convexHull ℝ _ hv)
    have hvP : v ∈ P₀.space := hPxs.symm ▸ hvx
    have hnhds : dualCell T c₁ {v} ∈ 𝓝[P₀.space] v :=
      nhdsWithin_mono v (hP₀N.trans (derivedNhd_subset_space hc₁))
        (dualCell_mem_nhdsWithin hT hc₁ hvT)
    have hvU : dualCell T c₁ {v} ⊆ U := by
      have := subset_biUnion_of_mem (u := fun τ ↦ dualCell T c₁ {c τ}) hvL
      rwa [hc.apply_singleton hvK] at this
    exact hasSign_one_of_germ (m := 3) hK hK' hKc hK'c ω ω' hPx
      (hPxs ▸ isConnected_connectedComponentIn_iff.2 hx) (hP₀N.trans hNK) hQ
      (hQs ▸ (image_mono hP₀N).trans (hH.bijOn.image_eq.trans_subset hNK'))
      ⟨hH.1.mono hP₀N, hQs ▸ (hH.bijOn.injOn.mono hP₀N).bijOn_image⟩ hvP hnhds
      ((hH₀s.mono hvU).congr fun z hz ↦ hHi none (hvU hz))
  have := hP.1.to_subtype
  rw [← hPN]
  refine (HasSign.of_iUnion hK hKc
    (fun s : P.faces ↦ restrict P (connectedComponentIn P.space
      (P.nonempty_of_mem_faces s.2).choose))
    (fun s ↦ hP.1.subset fun u hu ↦ hu.1) (fun s ↦ ?_) fun s ↦ hcomp _ ?_).mono fun z hz ↦ ?_
  · rw [(isCombinatorialManifoldWithBoundary_component hP _).2]
    exact (connectedComponentIn_subset _ _).trans (hPN ▸ hNK)
  · exact P.convexHull_subset_space s.2
      (subset_convexHull ℝ _ (P.nonempty_of_mem_faces s.2).choose_spec)
  obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz
  refine mem_iUnion.2 ⟨⟨s, hs⟩, ?_⟩
  rw [(isCombinatorialManifoldWithBoundary_component hP _).2]
  exact (convex_convexHull ℝ (s : Set E)).isPreconnected.subset_connectedComponentIn
    (subset_convexHull ℝ _ (P.nonempty_of_mem_faces hs).choose_spec)
    (P.convexHull_subset_space hs) hzs

end HandleCalculus
