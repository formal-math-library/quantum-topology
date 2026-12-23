/-
The bijection around a region less one of its triangles.
-/
import Canon.Lemmas.HandleCalculus.LineField.PlaneGerm
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurface
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.BlockImages
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.LowExtension
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Gluing

/-!
# A region less one triangle

If a low extension extends over the blocks of all triangles of a region but one, it makes with
these extensions a bijection of the union of these blocks and of those of vertices and edges.
This union and the block of the missing triangle surround the closure of the region.

## Main results

* `HandleCalculus.mem_openFace_of_mem_dualCell`: the polyhedron in the block of a triangle.
* `HandleCalculus.mem_regionAt_of_mem_closure`: the triangles that reach the closure of a region.
* `HandleCalculus.IsLowExtension.exists_puncturedMap`: the bijection.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Filter Topology
open Canon.GluingSpines (chainSet restrict fullSet space_restrict IsVertexIso fullSet_derived
  faces_restrict_derived centre_mem_iff isCompactPolyhedron_iUnion)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X : Set E}
  {X' : Set F} {f : E → F} {ω : K.Orientation 4} {ω' : K'.Orientation 4} {σ : Finset E}

omit [FiniteDimensional ℝ E] in
/-- The points of the polyhedron in the block of a largest face of it are inner to the face. -/
theorem mem_openFace_of_mem_dualCell (hfull : fullSet K X = X)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hσ : σ ∈ K.faces)
    (hmax : ∀ τ ∈ K.faces, σ ⊆ τ → (τ : Set E) ⊆ X → τ = σ) {x : E} (hxX : x ∈ X)
    (hx : x ∈ dualCell (derived K c hc) c₁ {c σ}) : x ∈ openFace σ := by
  have hx' : x ∈ chainSet (derived K c hc) c₁ {r | (r : Set E) ⊆ X ∧ c σ ∈ r} :=
    (inter_dualCell_eq_chainSet hfull hc₁ (c σ)).subset ⟨hxX, hx⟩
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx'
  refine (convex_openFace σ).sum_mem (fun r _ ↦ hl r) hl1 fun r hr ↦ ?_
  obtain ⟨hrX, hσr⟩ := hCS hr
  have hhull : ∀ z ∈ r, z ∈ convexHull ℝ (σ : Set E) := fun z hz ↦ by
    obtain ⟨τ, hτ, rfl, hor⟩ := exists_eq_centre hc hσ (hC.1 r hr) hσr hz
    have hsub : τ ⊆ σ := hor.elim id fun h ↦
      (hmax τ hτ h ((centre_mem_iff hc hfull hτ).1 (hrX (Finset.mem_coe.2 hz)))).le
    exact convexHull_mono (Finset.coe_subset.2 hsub) (openFace_subset_convexHull τ (hc τ hτ))
  obtain ⟨a, ha, ha1, hae⟩ := hc₁ r (hC.1 r hr)
  rw [← hae, ← Finset.add_sum_erase r _ hσr]
  rw [← Finset.add_sum_erase r _ hσr] at ha1
  rcases (r.erase (c σ)).eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, add_zero] at ha1 ⊢
    rw [ha1, one_smul]
    exact hc σ hσ
  have hpos : 0 < ∑ z ∈ r.erase (c σ), a z :=
    Finset.sum_pos (fun z hz ↦ ha z (Finset.mem_of_mem_erase hz)) h
  have hy : (r.erase (c σ)).centerMass a id ∈ convexHull ℝ (σ : Set E) :=
    (convex_convexHull ℝ _).centerMass_mem (fun z hz ↦ (ha z (Finset.mem_of_mem_erase hz)).le) hpos
      fun z hz ↦ hhull z (Finset.mem_of_mem_erase hz)
  convert combo_mem_openFace hy (hc σ hσ) (ha (c σ) hσr) (by linarith) using 1
  rw [Finset.centerMass, smul_smul, show (1 - a (c σ)) = ∑ z ∈ r.erase (c σ), a z by linarith,
    mul_inv_cancel₀ hpos.ne', one_smul, add_comm]
  rfl

/-- A triangle whose open face reaches the closure of a region is in it. -/
theorem mem_regionAt_of_mem_closure (hK : K.faces.Finite) (hfull : fullSet K X = X)
    (hX : IsClosedPLSimplePolyhedron X) (hσ : σ ∈ (restrict K X).faces) (hσ3 : σ.card = 3)
    {y₀ y : E} (hy : y ∈ closure (regionAt X y₀)) (hyσ : y ∈ openFace σ) {z : E}
    (hz : z ∈ openFace σ) : z ∈ regionAt X y₀ := by
  set L := restrict K X
  have hL : L.faces.Finite := hK.subset fun s hs ↦ hs.1
  have hLs : L.space = X := space_restrict.trans hfull
  have hS : Canon.GluingSpines.IsSpineComplex L := LineField.isSpineComplex hL (hLs.symm ▸ hX)
  have hdisc : openFace σ ⊆ discPoints X := fun p hp ↦ by
    rw [← hLs, LineField.discPoints_eq hL (hLs.symm ▸ hX)]
    exact ⟨L.convexHull_subset_space hσ (openFace_subset_convexHull σ hp),
      LineField.notMem_singularSet_of_mem_triangle hS hσ hσ3 hp⟩
  have hcomp := (convex_openFace σ).isPreconnected.subset_connectedComponentIn hyσ hdisc
  obtain ⟨p, hp, hpy⟩ : ∃ p ∈ regionAt X y, p ∈ regionAt X y₀ := by
    obtain ⟨O, hO, hyO, hOX⟩ := mem_nhdsWithin.1
      (LineField.regionAt_mem_nhdsWithin (x := y) (mem_connectedComponentIn (hdisc hyσ)))
    obtain ⟨p, hpO, hp⟩ := mem_closure_iff.1 hy O hO hyO
    exact ⟨p, hOX ⟨hpO, (connectedComponentIn_subset _ _ hp).1⟩, hp⟩
  show z ∈ connectedComponentIn (discPoints X) y₀
  rw [connectedComponentIn_eq hpy, ← connectedComponentIn_eq hp]
  exact hcomp hz

/-- **A region less one triangle.**  A low extension that extends over the blocks of the other
triangles of a region makes with them a bijection that extends the isomorphism and keeps the
polyhedra apart, on a set that with the missing block surrounds the closure of the region. -/
theorem IsLowExtension.exists_puncturedMap {H : E → F}
    (h : IsLowExtension hc hc' c₁ c₁' ω ω' X f H) (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hK' : K'.IsCombinatorialManifoldWithBoundary 4) (hX : IsFlatSimpleSubpolyhedron X K.space)
    (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X')) (hf : IsPiecewiseAffineBijOn f X X')
    (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    (hσ : σ ∈ (restrict K X).faces) (hσ3 : σ.card = 3)
    (hext : ∀ τ ∈ (restrict K X).faces, τ.card = 3 → τ ≠ σ → c τ ∈ regionAt X (c σ) →
      BlockExtends hc hc' c₁ c₁' X f τ H) :
    ∃ (M : Set E) (M' : Set F) (G : E → F), IsCompactPolyhedron M ∧ M ⊆ K.space ∧
      M' ⊆ K'.space ∧ IsPiecewiseAffineBijOn G M M' ∧ (∀ a ∈ M, G a ∈ X' ↔ a ∈ X) ∧
      EqOn G f (X ∩ M) ∧ lowUnion hc c₁ X ⊆ M ∧ EqOn G H (lowUnion hc c₁ X) ∧
      M ∩ dualCell (derived K c hc) c₁ {c σ} =
        ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ} ∧
      M' ∩ dualCell (derived K' c' hc') c₁' {f (c σ)} =
        ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K' c' hc') c₁' {f (c σ), f (c τ)} ∧
      ∀ y ∈ closure (regionAt X (c σ)),
        M ∪ dualCell (derived K c hc) c₁ {c σ} ∈ 𝓝[K.space] y ∧
        M' ∪ dualCell (derived K' c' hc') c₁' {f (c σ)} ∈ 𝓝[K'.space] f y := by
  classical
  set T := derived K c hc
  set T' := derived K' c' hc'
  set Low := {τ ∈ (restrict K X).faces | τ.card ≤ 2}
  set S := {τ ∈ (restrict K X).faces | τ.card = 3 ∧ τ ≠ σ ∧ c τ ∈ regionAt X (c σ)}
  have : Finite S := (hK.1.subset fun τ (hτ : τ ∈ S) ↦ hτ.1.1).to_subtype
  have hTK : T.space = K.space := (isSubdivision_derived hc).space_eq
  have hTK' : T'.space = K'.space := (isSubdivision_derived hc').space_eq
  have hT : T.faces.Finite := finite_derived hK.1
  have hdim : ∀ τ ∈ (restrict K X).faces, τ.card ≤ 3 := fun τ hτ ↦
    card_le_three_of_subset hfull hX.1 hτ.1 hτ.2
  choose H₂ hH₂ hH₂f hH₂H using fun τ : S ↦ hext τ τ.2.1 τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2
  have hLowc : IsCompactPolyhedron (lowUnion hc c₁ X) := by
    have : Finite Low := (hK.1.subset fun τ (hτ : τ ∈ Low) ↦ hτ.1.1).to_subtype
    rw [lowUnion, biUnion_eq_iUnion]
    exact isCompactPolyhedron_iUnion fun τ ↦ isCompactPolyhedron_dualCell hT
  set U' := ⋃ τ ∈ Low, dualCell T' c₁' {f (c τ)}
  let B : Option S → Set E := fun i ↦ i.elim (lowUnion hc c₁ X) fun τ ↦ dualCell T c₁ {c τ}
  let B' : Option S → Set F := fun i ↦ i.elim U' fun τ ↦ dualCell T' c₁' {f (c τ)}
  let g : Option S → E → F := fun i ↦ i.elim H fun τ ↦ H₂ τ
  -- the meets of a triangle with a low face
  have hmeet : ∀ τ ∈ (restrict K X).faces, τ.card = 3 → ∀ ρ ∈ Low,
      (dualCell T c₁ {c ρ} ∩ dualCell T c₁ {c τ} = dualCell T c₁ {c ρ, c τ} ∧
        ((dualCell T c₁ {c ρ} ∩ dualCell T c₁ {c τ}).Nonempty → ρ ⊆ τ)) ∧
      (dualCell T' c₁' {f (c ρ)} ∩ dualCell T' c₁' {f (c τ)} =
          dualCell T' c₁' {f (c ρ), f (c τ)} ∧
        ((dualCell T' c₁' {f (c ρ)} ∩ dualCell T' c₁' {f (c τ)}).Nonempty → ρ ⊆ τ)) := by
    intro τ hτ hτ3 ρ hρ
    have hne : ¬ τ ⊆ ρ := fun h ↦ by
      have h1 := Finset.card_le_card h
      have h2 := hρ.2
      omega
    obtain ⟨he, hor⟩ := block_inter hc hc₁ hρ.1.1 hτ.1
    refine ⟨⟨he, fun h ↦ (hor h).resolve_left hne⟩, ?_⟩
    obtain ⟨he', hor'⟩ := block_inter hc' hc₁' (hiso.image_mem hρ.1).1 (hiso.image_mem hτ).1
    rw [hcc ρ hρ.1, hcc τ hτ] at he' hor'
    exact ⟨he', fun h ↦ (hiso.image_subset_iff hρ.1 hτ).1
      ((hor' h).resolve_left fun h' ↦ hne ((hiso.image_subset_iff hτ hρ.1).1 h'))⟩
  have hhi : ∀ τ ∈ (restrict K X).faces, τ.card = 3 → ∀ υ ∈ (restrict K X).faces, υ.card = 3 →
      ((dualCell T c₁ {c τ} ∩ dualCell T c₁ {c υ}).Nonempty → τ = υ) ∧
      ((dualCell T' c₁' {f (c τ)} ∩ dualCell T' c₁' {f (c υ)}).Nonempty → τ = υ) := by
    intro τ hτ hτ3 υ hυ hυ3
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases (block_inter hc hc₁ hτ.1 hυ.1).2 h with h | h
      · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
      · exact Finset.eq_of_subset_of_card_le h (by omega)
    · rw [← hcc τ hτ, ← hcc υ hυ] at h
      rcases (block_inter hc' hc₁' (hiso.image_mem hτ).1 (hiso.image_mem hυ).1).2 h with h | h
      · exact (Finset.eq_of_subset_of_card_le ((hiso.image_subset_iff hυ hτ).1 h) (by omega)).symm
      · exact Finset.eq_of_subset_of_card_le ((hiso.image_subset_iff hτ hυ).1 h) (by omega)
  have hagree : ∀ τ : S, EqOn (H₂ τ) H (lowUnion hc c₁ X ∩ dualCell T c₁ {c τ}) := by
    rintro τ x ⟨hxU, hxτ⟩
    obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.1 hxU
    obtain ⟨⟨he, hsub⟩, -⟩ := hmeet τ τ.2.1 τ.2.2.1 ρ hρ
    exact hH₂H τ ρ hρ.1 hρ.2 (hsub ⟨x, hxρ, hxτ⟩) (he.subset ⟨hxρ, hxτ⟩)
  have hlo' : ∀ τ : S, U' ∩ dualCell T' c₁' {f (c τ)} ⊆
      H '' (lowUnion hc c₁ X ∩ dualCell T c₁ {c τ}) := by
    rintro τ z ⟨hzU, hzτ⟩
    obtain ⟨ρ, hρ, hzρ⟩ := mem_iUnion₂.1 hzU
    obtain ⟨⟨he, -⟩, he', hsub'⟩ := hmeet τ τ.2.1 τ.2.2.1 ρ hρ
    have hz := he'.subset ⟨hzρ, hzτ⟩
    rw [← h.image ρ hρ.1 τ τ.2.1 hρ.2 τ.2.2.1 (hsub' ⟨z, hzρ, hzτ⟩), ← he] at hz
    exact image_mono (inter_subset_inter_left _ (subset_biUnion_of_mem
      (u := fun ρ ↦ dualCell T c₁ {c ρ}) hρ)) hz
  obtain ⟨G, hG, hGi⟩ := exists_bijOn_glue (B := B) (B' := B') (h := g) (by
      rintro (_ | τ)
      · exact hLowc
      · exact isCompactPolyhedron_dualCell hT) (by
      rintro (_ | τ)
      · exact h.bijOn
      · exact hH₂ τ) (by
      rintro (_ | τ) (_ | υ) x hx
      · rfl
      · exact (hagree υ hx).symm
      · exact hagree τ ⟨hx.2, hx.1⟩
      · obtain rfl := Subtype.ext ((hhi τ τ.2.1 τ.2.2.1 υ υ.2.1 υ.2.2.1).1 ⟨x, hx⟩)
        rfl) (by
      rintro (_ | τ) (_ | υ) z hz
      · obtain ⟨x, hx, rfl⟩ := h.bijOn.bijOn.surjOn hz.1
        exact mem_image_of_mem _ ⟨hx, hx⟩
      · exact hlo' υ hz
      · obtain ⟨x, hx, rfl⟩ := hlo' τ ⟨hz.2, hz.1⟩
        exact ⟨x, ⟨hx.2, hx.1⟩, hagree τ hx⟩
      · obtain rfl := Subtype.ext ((hhi τ τ.2.1 τ.2.2.1 υ υ.2.1 υ.2.2.1).2 ⟨z, hz⟩)
        obtain ⟨x, hx, rfl⟩ := (hH₂ τ).bijOn.surjOn hz.1
        exact mem_image_of_mem _ ⟨hx, hx⟩)
  have hBK : ∀ i, B i ⊆ K.space := by
    rintro (_ | τ)
    · exact iUnion₂_subset fun τ _ ↦ (dualCell_subset_space hc₁).trans hTK.le
    · exact (dualCell_subset_space hc₁).trans hTK.le
  have hBK' : ∀ i, B' i ⊆ K'.space := by
    rintro (_ | τ)
    · exact iUnion₂_subset fun τ _ ↦ (dualCell_subset_space hc₁').trans hTK'.le
    · exact (dualCell_subset_space hc₁').trans hTK'.le
  have hLowM : lowUnion hc c₁ X ⊆ ⋃ i, B i := subset_iUnion B none
  have hGf : EqOn G f (X ∩ ⋃ i, B i) := by
    rintro x ⟨hxX, hx⟩
    obtain ⟨_ | τ, hi⟩ := mem_iUnion.1 hx
    · exact (hGi none hi).trans (h.eqOn ⟨hxX, hi⟩)
    · exact (hGi (some τ) hi).trans (hH₂f τ ⟨hxX, hi⟩)
  have hiso₁ : IsVertexIso f (restrict T X) (restrict T' X') := by
    rw [SimplicialComplex.ext (faces_restrict_derived hc hfull),
      SimplicialComplex.ext (faces_restrict_derived hc' hfull')]
    exact hiso.derived _ _ hcc
  have haff₁ : ∀ r ∈ (restrict T X).faces,
      ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)) := fun r hr ↦ by
    rw [faces_restrict_derived hc hfull] at hr
    obtain ⟨s, hs, hrs⟩ := (isSubdivision_derived _).exists_face r hr
    obtain ⟨g, hg⟩ := haff s hs
    exact ⟨g, hg.mono (convexHull_min hrs (convex_convexHull ℝ _))⟩
  refine ⟨⋃ i, B i, ⋃ i, B' i, G, isCompactPolyhedron_iUnion (by
      rintro (_ | τ)
      · exact hLowc
      · exact isCompactPolyhedron_dualCell hT), iUnion_subset hBK, iUnion_subset hBK', hG,
    fun x hx ↦ ?_, hGf, hLowM, hGi none, ?_, ?_, fun y hy ↦ ?_⟩
  · -- the polyhedra apart
    refine ⟨fun hxX ↦ ?_, fun hxX ↦ by rw [hGf ⟨hxX, hx⟩]; exact hf.bijOn.mapsTo hxX⟩
    obtain ⟨τ, hτ, hzτ, hsub⟩ : ∃ τ ∈ (restrict K X).faces, G x ∈ dualCell T' c₁' {f (c τ)} ∧
        dualCell T c₁ {c τ} ⊆ ⋃ i, B i := by
      obtain ⟨_ | τ, hi⟩ := mem_iUnion.1 (hG.bijOn.mapsTo hx)
      · obtain ⟨τ, hτ, hzτ⟩ := mem_iUnion₂.1 hi
        exact ⟨τ, hτ.1, hzτ,
          (subset_biUnion_of_mem (u := fun τ ↦ dualCell T c₁ {c τ}) hτ).trans hLowM⟩
      · exact ⟨τ, τ.2.1, hi, subset_iUnion B (some τ)⟩
    obtain ⟨a, ha, hax⟩ := (image_inter_dualCell hK.1 hfull hfull' hc₁ hc₁' hf.bijOn.injOn
      hf.bijOn.mapsTo hiso₁ haff₁ hcent ((centre_mem_iff hc hfull hτ.1).2 hτ.2)).superset
      ⟨hxX, hzτ⟩
    exact hG.bijOn.injOn hx (hsub ha.2) (hax.symm.trans (hGf ⟨ha.1, hsub ha.2⟩).symm) ▸ ha.1
  · refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun τ hτ ↦ subset_inter
      ((junction_subset_lowUnion hσ hσ3 hτ.1 hτ.2).trans hLowM) (dualCell_anti (by simp)))
    obtain ⟨_ | τ, hi⟩ := mem_iUnion.1 hx.1
    · obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.1 hi
      obtain ⟨⟨he, hsub⟩, -⟩ := hmeet σ hσ hσ3 ρ hρ
      have hne : ρ ≠ σ := fun h ↦ by
        have := hρ.2
        rw [h, hσ3] at this
        omega
      rw [Finset.pair_comm] at he
      exact mem_iUnion₂.2
        ⟨ρ, ⟨hρ.1.1, (hsub ⟨x, hxρ, hx.2⟩).ssubset_of_ne hne⟩, he.subset ⟨hxρ, hx.2⟩⟩
    · exact (τ.2.2.2.1 ((hhi τ τ.2.1 τ.2.2.1 σ hσ hσ3).1 ⟨x, hi, hx.2⟩)).elim
  · refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun τ hτ ↦ ?_)
    · obtain ⟨_ | τ, hi⟩ := mem_iUnion.1 hx.1
      · obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.1 hi
        obtain ⟨-, he, hsub⟩ := hmeet σ hσ hσ3 ρ hρ
        have hne : ρ ≠ σ := fun h ↦ by
          have := hρ.2
          rw [h, hσ3] at this
          omega
        rw [Finset.pair_comm] at he
        exact mem_iUnion₂.2
          ⟨ρ, ⟨hρ.1.1, (hsub ⟨x, hxρ, hx.2⟩).ssubset_of_ne hne⟩, he.subset ⟨hxρ, hx.2⟩⟩
      · exact (τ.2.2.2.1 ((hhi τ τ.2.1 τ.2.2.1 σ hσ hσ3).2 ⟨x, hi, hx.2⟩)).elim
    · have hτr : τ ∈ Low := ⟨⟨hτ.1, (Finset.coe_subset.2 hτ.2.subset).trans hσ.2⟩, by
        have := Finset.card_lt_card hτ.2
        omega⟩
      exact subset_inter ((dualCell_anti (by simp)).trans
        ((subset_biUnion_of_mem (u := fun ρ ↦ dualCell T' c₁' {f (c ρ)}) hτr).trans
          (subset_iUnion B' none))) (dualCell_anti (by simp))
  -- around the closure
  have hyX : y ∈ X := by
    have hXc : IsClosed X := by
      rw [← hfull, ← space_restrict]
      exact (isCompact_space_of_finite_faces (K := restrict K X)
        (hK.1.subset fun s hs ↦ hs.1)).isClosed
    exact hXc.closure_subset_iff.2 (fun z hz ↦ (connectedComponentIn_subset _ _ hz).1) hy
  set Rest := {τ ∈ (restrict K X).faces | τ.card = 3 ∧ c τ ∉ regionAt X (c σ)}
  have hRf : Rest.Finite := hK.1.subset fun τ hτ ↦ hτ.1.1
  have hmiss : ∀ τ ∈ Rest, y ∉ dualCell T c₁ {c τ} := fun τ hτ hyτ ↦ hτ.2.2
    (mem_regionAt_of_mem_closure hK.1 hfull hX.1 hτ.1 hτ.2.1 hy
      (mem_openFace_of_mem_dualCell hfull hc₁ hτ.1.1 (fun q hq h hqX ↦
        (Finset.eq_of_subset_of_card_le h
          (by have := hdim q ⟨hq, hqX⟩; have := hτ.2.1; omega)).symm) hyX hyτ)
      (hc τ hτ.1.1))
  have hmiss' : ∀ τ ∈ Rest, f y ∉ dualCell T' c₁' {f (c τ)} := fun τ hτ hyτ ↦ by
    obtain ⟨x, hx, hxy⟩ := (image_inter_dualCell hK.1 hfull hfull' hc₁ hc₁' hf.bijOn.injOn
      hf.bijOn.mapsTo hiso₁ haff₁ hcent ((centre_mem_iff hc hfull hτ.1.1).2 hτ.1.2)).superset
      ⟨hf.bijOn.mapsTo hyX, hyτ⟩
    exact hmiss τ hτ (hf.bijOn.injOn hx.1 hyX hxy ▸ hx.2)
  have hsplit : ∀ τ ∈ (restrict K X).faces, τ ∈ Low ∨ τ = σ ∨ τ ∈ Rest ∨ τ ∈ S := fun τ hτ ↦ by
    rcases (hdim τ hτ).lt_or_eq with h | h
    · exact .inl ⟨hτ, by omega⟩
    rcases eq_or_ne τ σ with rfl | hne
    · exact .inr (.inl rfl)
    by_cases hmem : c τ ∈ regionAt X (c σ)
    exacts [.inr (.inr (.inr ⟨hτ, h, hne, hmem⟩)), .inr (.inr (.inl ⟨hτ, h, hmem⟩))]
  constructor
  · have hclosed : ∀ {T₀ : SimplicialComplex ℝ E}, T₀.faces.Finite → ∀ s,
        IsClosed (dualCell T₀ c₁ s) := fun hT₀ s ↦ by
      obtain ⟨P, hP, hPs⟩ := isCompactPolyhedron_dualCell (c := c₁) (s := s) hT₀
      exact hPs ▸ (isCompact_space_of_finite_faces hP).isClosed
    have hN := derivedNhd_mem_nhdsWithin hT hc₁ (fullSet_derived hc hfull) hyX
    rw [hTK] at hN
    filter_upwards [hN, nhdsWithin_le_nhds ((hRf.isClosed_biUnion fun τ _ ↦
      hclosed hT {c τ}).isOpen_compl.mem_nhds (by simpa using hmiss))] with z hz hzR
    rw [derivedNhd_eq_blocks hc hfull] at hz
    obtain ⟨τ, hτ, hzτ⟩ := mem_iUnion₂.1 hz
    rcases hsplit τ hτ with h | rfl | h | h
    · exact .inl (hLowM (mem_biUnion h hzτ))
    · exact .inr hzτ
    · exact (hzR (mem_biUnion h hzτ)).elim
    · exact .inl (mem_iUnion.2 ⟨some ⟨τ, h⟩, hzτ⟩)
  · have hclosed : ∀ {T₀ : SimplicialComplex ℝ F}, T₀.faces.Finite → ∀ s,
        IsClosed (dualCell T₀ c₁' s) := fun hT₀ s ↦ by
      obtain ⟨P, hP, hPs⟩ := isCompactPolyhedron_dualCell (c := c₁') (s := s) hT₀
      exact hPs ▸ (isCompact_space_of_finite_faces hP).isClosed
    have hN := derivedNhd_mem_nhdsWithin (finite_derived hK'.1) hc₁' (fullSet_derived hc' hfull')
      (hf.bijOn.mapsTo hyX)
    rw [hTK'] at hN
    filter_upwards [hN, nhdsWithin_le_nhds ((hRf.isClosed_biUnion fun τ _ ↦
      hclosed (finite_derived hK'.1) {f (c τ)}).isOpen_compl.mem_nhds
        (by simpa using hmiss'))] with z hz hzR
    rw [derivedNhd_eq_blocks hc' hfull'] at hz
    obtain ⟨τ', hτ', hzτ⟩ := mem_iUnion₂.1 hz
    rw [hiso.faces_eq] at hτ'
    obtain ⟨τ, hτ, rfl⟩ := hτ'
    rw [hcc τ hτ] at hzτ
    rcases hsplit τ hτ with h | rfl | h | h
    · exact .inl (mem_iUnion.2 ⟨none, mem_biUnion h hzτ⟩)
    · exact .inr hzτ
    · exact (hzR (mem_biUnion h hzτ)).elim
    · exact .inl (mem_iUnion.2 ⟨some ⟨τ, h⟩, hzτ⟩)

end HandleCalculus
