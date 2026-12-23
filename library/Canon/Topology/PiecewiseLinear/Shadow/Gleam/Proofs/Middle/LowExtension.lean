/-
Extensions of the isomorphism of the shadows to the blocks of vertices and edges.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.TriangleBlocks
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexGraph
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.CellImage
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.RimTurning
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Sign

/-!
# Low extensions

A low extension is a bijection of the unions of the blocks of the vertices and edges of two
shadows that extends their isomorphism, keeps orientations and carries the blocks and the cells shared
with the blocks of triangles exactly.  Where it does not turn along the rim of a triangle it extends over
the block of that triangle.

## Main definitions

* `HandleCalculus.lowUnion`, `HandleCalculus.IsLowExtension`, `HandleCalculus.BlockExtends`.

## Main results

* `HandleCalculus.IsLowExtension.junction_spec`: the shared cells of the block of a triangle.
* `HandleCalculus.exists_rimData`: a parallel of the rim and a function around the image centre.
* `HandleCalculus.blockExtends_of_rimTurning_eq_zero`: the extension.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet IsVertexIso fullSet_derived
  faces_restrict_derived centre_mem_iff)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c : Finset E → E}
  {c' : Finset F → F}

/-- The union of the blocks of the vertices and edges of a full subcomplex. -/
def lowUnion (hc : IsCentreMap K c) (c₁ : Finset E → E) (X : Set E) : Set E :=
  ⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2}, dualCell (derived K c hc) c₁ {c τ}

variable (hc : IsCentreMap K c) (hc' : IsCentreMap K' c') (c₁ : Finset E → E)
  (c₁' : Finset F → F) (ω : K.Orientation 4) (ω' : K'.Orientation 4) (X : Set E) (f : E → F)

/-- A bijection of the low unions over the isomorphism, exact on the shared cells. -/
structure IsLowExtension (H : E → F) : Prop where
  /-- It is a piecewise affine bijection of the low unions. -/
  bijOn : IsPiecewiseAffineBijOn H (lowUnion hc c₁ X)
    (⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2},
      dualCell (derived K' c' hc') c₁' {f (c τ)})
  /-- It extends the isomorphism. -/
  eqOn : EqOn H f (X ∩ lowUnion hc c₁ X)
  /-- It keeps orientations. -/
  sign : HasSign ω ω' H (lowUnion hc c₁ X) 1
  /-- It carries the blocks of vertices and edges exactly. -/
  block : ∀ ρ ∈ (restrict K X).faces, ρ.card ≤ 2 →
    H '' dualCell (derived K c hc) c₁ {c ρ} = dualCell (derived K' c' hc') c₁' {f (c ρ)}
  /-- It carries the shared cells exactly. -/
  image : ∀ ρ ∈ (restrict K X).faces, ∀ σ ∈ (restrict K X).faces, ρ.card ≤ 2 → σ.card = 3 →
    ρ ⊆ σ → H '' dualCell (derived K c hc) c₁ {c ρ, c σ} =
      dualCell (derived K' c' hc') c₁' {f (c ρ), f (c σ)}

/-- A low extension extends over the block of a triangle. -/
def BlockExtends (σ : Finset E) (H : E → F) : Prop :=
  ∃ H₂ : E → F, IsPiecewiseAffineBijOn H₂ (dualCell (derived K c hc) c₁ {c σ})
      (dualCell (derived K' c' hc') c₁' {f (c σ)}) ∧
    EqOn H₂ f (X ∩ dualCell (derived K c hc) c₁ {c σ}) ∧
    ∀ ρ ∈ (restrict K X).faces, ρ.card ≤ 2 → ρ ⊆ σ →
      EqOn H₂ H (dualCell (derived K c hc) c₁ {c ρ, c σ})

variable {hc hc' c₁ c₁' ω ω' X f} {X' : Set F} {σ τ : Finset E} {H : E → F}

omit [FiniteDimensional ℝ E] in
/-- The cells that a block of a triangle shares with those of its proper faces are low. -/
theorem junction_subset_lowUnion (hσ : σ ∈ (restrict K X).faces) (hσ3 : σ.card = 3)
    (hτ : τ ∈ K.faces) (hτσ : τ ⊂ σ) :
    dualCell (derived K c hc) c₁ {c σ, c τ} ⊆ lowUnion hc c₁ X :=
  (dualCell_anti (by simp)).trans (subset_biUnion_of_mem
    (u := fun τ ↦ dualCell (derived K c hc) c₁ {c τ})
    (show τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2} from
      ⟨⟨hτ, (Finset.coe_subset.2 hτσ.subset).trans hσ.2⟩,
        by have := Finset.card_lt_card hτσ; omega⟩))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- On a shared cell a low extension goes onto the cell and keeps the subpolyhedra apart. -/
theorem IsLowExtension.junction_spec (h : IsLowExtension hc hc' c₁ c₁' ω ω' X f H)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X')) (hfX : MapsTo f X X')
    (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    (hσ : σ ∈ (restrict K X).faces) (hσ3 : σ.card = 3) (hτ : τ ∈ K.faces) (hτσ : τ ⊂ σ) :
    H '' dualCell (derived K c hc) c₁ {c σ, c τ} =
        dualCell (derived K' c' hc') c₁' {c' (σ.image f), c' (τ.image f)} ∧
      ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c τ}, H x ∈ X' ↔ x ∈ X := by
  have hτr : τ ∈ (restrict K X).faces := ⟨hτ, (Finset.coe_subset.2 hτσ.subset).trans hσ.2⟩
  have himg : H '' dualCell (derived K c hc) c₁ {c σ, c τ} =
      dualCell (derived K' c' hc') c₁' {f (c σ), f (c τ)} := by
    rw [Finset.pair_comm, h.image τ hτr σ hσ (by have := Finset.card_lt_card hτσ; omega) hσ3
      hτσ.subset, Finset.pair_comm]
  refine ⟨by rw [himg, hcc σ hσ, hcc τ hτr], fun x hx ↦ ?_⟩
  have hiso₁ : IsVertexIso f (restrict (derived K c hc) X) (restrict (derived K' c' hc') X') := by
    rw [SimplicialComplex.ext (faces_restrict_derived hc hfull),
      SimplicialComplex.ext (faces_restrict_derived hc' hfull')]
    exact hiso.derived _ _ hcc
  have haff₁ : ∀ r ∈ (restrict (derived K c hc) X).faces,
      ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)) := fun r hr ↦ by
    rw [faces_restrict_derived hc hfull] at hr
    obtain ⟨s, hs, hrs⟩ := (isSubdivision_derived _).exists_face r hr
    obtain ⟨g, hg⟩ := haff s hs
    exact ⟨g, hg.mono (convexHull_min hrs (convex_convexHull ℝ _))⟩
  have hsub := junction_subset_lowUnion (hc := hc) (c₁ := c₁) hσ hσ3 hτ hτσ
  refine mem_iff_of_image_dualCell hc₁ hc₁' (fullSet_derived hc hfull)
    (fullSet_derived hc' hfull') hiso₁ haff₁ hcent (s := {c σ, c τ}) ?_ hfX (H := H)
    (by rw [himg, Finset.image_insert, Finset.image_singleton]) (h.bijOn.bijOn.injOn.mono hsub)
    (h.eqOn.mono (inter_subset_inter_right _ hsub)) hx
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact ⟨singleton_mem_derived.2 ⟨σ, hσ.1, rfl⟩,
      by simpa using (centre_mem_iff hc hfull hσ.1).2 hσ.2⟩
  · exact ⟨singleton_mem_derived.2 ⟨τ, hτ, rfl⟩,
      by simpa using (centre_mem_iff hc hfull hτ).2 hτr.2⟩

/-- A parallel of the rim and a function around the image centre. -/
theorem exists_rimData (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hK' : K'.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hX' : IsFlatSimpleSubpolyhedron X' K'.space)
    (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hσ : σ ∈ (restrict K X).faces) (hσ3 : σ.card = 3) :
    ∃ (γ : ℝ → E) (p : E) (ν : F → ℂ),
      MarkedSphere.IsLoopParam γ (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})) ∧
      p ∈ chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}) ∧
      ContinuousOn ν (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))) ∧
      InjOn ν (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))) ∧
      ν (c' (σ.image f)) = 0 := by
  obtain ⟨hσ', hσX'⟩ := hiso.image_mem hσ
  have hσ3' : (σ.image f).card = 3 := (hiso.card_image hσ).trans hσ3
  obtain ⟨γ, hγ⟩ :=
    MarkedSphere.exists_loopParam_of_cell (isPLCell_lowChains hK.1 hσ.1 hσ3 hc₁)
  obtain ⟨δ, hδ⟩ :=
    MarkedSphere.exists_loopParam_of_cell (isPLCell_upChains_triangle hK hX hσ.1 hσ3 hσ.2 hc₁)
  have hD := isPLCell_upChains_triangle hK' hX' hσ' hσ3' hσX' hc₁'
  have hcD : c' (σ.image f) ∈ chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f)) ∧
      c' (σ.image f) ∉ chainSet (derived K' c' hc') c₁'
        (upChains K' c' (σ.image f) \ {{c' (σ.image f)}}) := by
    have hs : ({c' (σ.image f)} : Finset F) ∈ (derived K' c' hc').faces :=
      singleton_mem_derived.2 ⟨_, hσ', rfl⟩
    rw [← hc₁'.apply_singleton hs, centre_mem_chainSet_iff hc₁' hs,
      centre_mem_chainSet_iff hc₁' hs, hc₁'.apply_singleton hs]
    exact ⟨singleton_mem_upChains hc' hσ', fun h ↦ h.2 rfl⟩
  obtain ⟨j₀, -, -, -, -, hjs, -⟩ := hD.exists_chart
  have hball : IsPLCell 1 (plBall 2) (plSphere 1) :=
    ⟨id, .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _), image_id _⟩
  obtain ⟨j, hj, -, hj0⟩ := hball.exists_extend hD hjs (zero_mem_plBall_sdiff 1).1
    (zero_mem_plBall_sdiff 1).2 hcD.1 hcD.2
  have hback := hj.bijOn.invOn_invFunOn
  have hinj : InjOn (invFunOn j (plBall 2))
      (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))) :=
    fun a ha b hb e ↦ by rw [← hback.2 ha, ← hback.2 hb, e]
  refine ⟨γ, δ 0, fun z ↦ MarkedSphere.toComplex (invFunOn j (plBall 2) z), hγ,
    hδ.image ▸ mem_image_of_mem δ (left_mem_Icc.2 zero_le_one), ?_, ?_, ?_⟩
  · refine MarkedSphere.toComplex.continuous.comp_continuousOn ?_
    rw [← hj.bijOn.image_eq]
    exact Jordan.continuousOn_invFunOn (hball.isCompact) hj.isPiecewiseAffineOn.1 hj.bijOn.injOn
  · exact fun a ha b hb e ↦ hinj ha hb (MarkedSphere.toComplex.injective e)
  · show MarkedSphere.toComplex (invFunOn j (plBall 2) (c' (σ.image f))) = 0
    rw [← hj0, hback.1 (zero_mem_plBall_sdiff 1).1, map_zero]

/-- **The extension.**  Without turning along the rim a low extension extends over the block. -/
theorem blockExtends_of_rimTurning_eq_zero (h : IsLowExtension hc hc' c₁ c₁' ω ω' X f H)
    (hK : K.IsCombinatorialManifoldWithBoundary 4) (hK' : K'.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hX' : IsFlatSimpleSubpolyhedron X' K'.space)
    (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X')) (hf : IsPiecewiseAffineBijOn f X X')
    (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    (hσ : σ ∈ (restrict K X).faces) (hσ3 : σ.card = 3)
    {γ : ℝ → E} (hγ : MarkedSphere.IsLoopParam γ
      (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})))
    {p : E} (hp : p ∈ chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}})) {ν : F → ℂ}
    (hν : ContinuousOn ν (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))))
    (hνi : InjOn ν (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))))
    (hν0 : ν (c' (σ.image f)) = 0)
    (hturn : rimTurning hc₁ hc₁' σ (σ.image f) ν H γ p = 0) :
    BlockExtends hc hc' c₁ c₁' X f σ H := by
  obtain ⟨hσ', hσX'⟩ := hiso.image_mem hσ
  have hσ3' : (σ.image f).card = 3 := (hiso.card_image hσ).trans hσ3
  have hspec := fun τ (hτ : τ ∈ K.faces) (hτσ : τ ⊂ σ) ↦
    h.junction_spec hc₁ hc₁' hfull hfull' hiso hf.bijOn.mapsTo haff hcc hcent hσ hσ3 hτ hτσ
  have hsub : ∀ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ} ⊆
      lowUnion hc c₁ X := fun τ hτ ↦ junction_subset_lowUnion hσ hσ3 hτ.1 hτ.2
  set W := ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ}
  have hWU : W ⊆ lowUnion hc c₁ X := iUnion₂_subset hsub
  have himg : ∀ τ ∈ K.faces, τ ⊂ σ → H '' dualCell (derived K c hc) c₁ {c σ, c τ} =
      dualCell (derived K' c' hc') c₁' {f (c σ), f (c τ)} := fun τ hτ hτσ ↦ by
    rw [(hspec τ hτ hτσ).1, hcc σ hσ,
      hcc τ ⟨hτ, (Finset.coe_subset.2 hτσ.subset).trans hσ.2⟩]
  have hu : IsPiecewiseAffineBijOn H W (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ},
      dualCell (derived K' c' hc') c₁' {f (c σ), f (c τ)}) := by
    refine ⟨h.bijOn.isPiecewiseAffineOn.mono hWU, ?_⟩
    rw [← iUnion₂_congr (fun τ (hτ : τ ∈ {τ ∈ K.faces | τ ⊂ σ}) ↦ himg τ hτ.1 hτ.2),
      ← image_iUnion₂]
    exact (h.bijOn.bijOn.injOn.mono hWU).bijOn_image
  have hturn' : ∀ x : unitInterval → E, (∀ t, x t ∈ W) →
      (∀ t : unitInterval, splitMap σ hc₁ (x t) = (γ t, p)) →
      Complex.logChange (fun t ↦ ν (splitMap (σ.image f) hc₁' (H (x t))).2) = 0 := by
    intro x hxW hxs
    have hfun : (fun t ↦ ν (splitMap (σ.image f) hc₁' (H (x t))).2) =
        fun t : unitInterval ↦ rimValue hc₁ hc₁' σ (σ.image f) ν H (γ t, p) := funext fun t ↦ by
      obtain ⟨τ, -, hxτ⟩ := mem_iUnion₂.1 (hxW t)
      simp only [rimValue]
      rw [← hxs t, invFunOn_splitMap hc₁ hσ.1 (dualCell_anti (by simp) hxτ)]
    have hmax : ∀ τ ∈ K.faces, σ ⊆ τ → (τ : Set E) ⊆ X → τ = σ := fun τ hτ hστ hτX ↦
      (Finset.eq_of_subset_of_card_le hστ
        (by have := card_le_three_of_subset hfull hX.1 hτ hτX; omega)).symm
    have hmax' : ∀ τ ∈ K'.faces, σ.image f ⊆ τ → (τ : Set F) ⊆ X' → τ = σ.image f :=
      fun τ hτ hστ hτX ↦ (Finset.eq_of_subset_of_card_le hστ
        (by have := card_le_three_of_subset hfull' hX'.1 hτ hτX; omega)).symm
    have hcD : c' (σ.image f) ∈
        chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f)) :=
      chainSet_mono (sep_subset _ _)
        ((chainSet_upChains_of_maximal hσ' hc₁' hσX' hmax').symm.subset rfl)
    obtain ⟨hcont, hne⟩ := rimValue_spec hc₁ hc₁' ν H hσ.1 hK.1 hK'.1 hσ' hfull hσ.2 hmax hfull'
      hσX' hmax' (h.bijOn.isPiecewiseAffineOn.1)
      (fun τ hτ hτσ ↦ ⟨hsub τ ⟨hτ, hτσ⟩,
        fun x hx ↦ dualCell_anti (by simp) ((hspec τ hτ hτσ).1 ▸ mem_image_of_mem H hx),
        fun x hx ↦ ((hspec τ hτ hτσ).2 x hx).1⟩)
      hν (fun z hz h0 ↦ hνi hz hcD (h0.trans hν0.symm))
    have hmem : ∀ t : unitInterval, ((γ t, p) : E × E) ∈
        chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}) ×ˢ
          chainSet (derived K c hc) c₁ (upChains K c σ) := fun t ↦
      ⟨hγ.image ▸ mem_image_of_mem γ t.2, chainSet_mono sdiff_subset hp⟩
    have hpc : p ≠ c σ := fun he ↦ by
      have hs : ({c σ} : Finset E) ∈ (derived K c hc).faces :=
        singleton_mem_derived.2 ⟨σ, hσ.1, rfl⟩
      rw [he, ← hc₁.apply_singleton hs, centre_mem_chainSet_iff hc₁ hs] at hp
      exact hp.2 (by rw [hc₁.apply_singleton hs]; rfl)
    obtain ⟨n, hn⟩ := Complex.exists_int_logChange
      (hcont.comp_continuous ((hγ.pl.1.comp_continuous continuous_subtype_val
        fun s ↦ s.2).prodMk continuous_const) hmem)
      (fun t ht ↦ hpc (hne _ (hmem t) ht)) (by
        show rimValue hc₁ hc₁' σ (σ.image f) ν H (γ ((0 : unitInterval) : ℝ), p) = _
        rw [Set.Icc.coe_zero, hγ.closed]
        rfl)
    have h0 : n = 0 := (Complex.logTurns_eq hn).symm.trans hturn
    rw [hfun]
    refine hn.trans ?_
    rw [h0, Int.cast_zero, zero_mul]
  obtain ⟨H₂, hH₂, hH₂u, hH₂f⟩ := exists_triangleBlock hK hK' hX hX' hfull hfull' hiso hf haff hcc
    hc₁ hc₁' hcent hσ.1 hσ3 hσ.2 hu (h.eqOn.mono (inter_subset_inter_right _ hWU)) himg hγ hp
    hν hνi ((hcc σ hσ).symm ▸ hν0) hturn'
  refine ⟨H₂, hH₂, hH₂f, fun ρ hρ hρc hρσ ↦ ?_⟩
  rw [Finset.pair_comm]
  exact hH₂u.mono (subset_biUnion_of_mem (u := fun τ ↦ dualCell (derived K c hc) c₁ {c σ, c τ})
    (show ρ ∈ {τ ∈ K.faces | τ ⊂ σ} from
      ⟨hρ.1, hρσ.ssubset_of_ne fun he ↦ by rw [he] at hρc; omega⟩))

end HandleCalculus
