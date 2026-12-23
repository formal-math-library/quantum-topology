/-
The signature is that of the gleams on the weights of the regions with flux zero.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.GleamIndependence
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.Regions
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.CycleSignature
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ReflectionSubdivision
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.TriangleTurning
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.TurningReflection

/-!
# The signature of the gleams

When an oriented 4-manifold collapses onto a shadow, a reflection of the blocks of its vertices
and edges turns over each region twice the gleam, so the value of a dual cocycle on the cycle of a
weight of the regions is the sum of the gleams times the squares of the weight: the signature is
that of this form.

## Main results

* `ShadowSignature.exists_lineField_refinement`: line fields for oriented refinements.
* `ShadowSignature.signature_eq_of_gleams`: the signature.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet)
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W K T : SimplicialComplex ℝ E} {oW : W.Orientation 4}
  {oK : K.Orientation 4} {c : Finset E → E} {hc : IsCentreMap K c} {X D : Set E}

/-- Positive cubes of a manifold are positive in its oriented refinements. -/
theorem isPositiveCube_refinement (h : IsOrientedRefinement oW oK)
    (hKm : K.IsCombinatorialManifoldWithBoundary 4) {g : (Fin 4 → ℝ) → E}
    (hg : oW.IsPositiveCube g) : oK.IsPositiveCube g := by
  refine ⟨hg.1, (exists_cover_iff hKm.1 _).2 ?_, fun p a hp haff ha => ?_⟩
  · rw [simplexUnion_eq_space_of_manifold hKm, h.space_eq]
    obtain ⟨S, hS, hgS⟩ := hg.2.1
    exact fun y hy => by
      obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 (hgS hy)
      exact convexHull_subset_space' (hS u hu) hyu
  obtain ⟨u, M, hu, h0, h1, hgp, rfl⟩ := ha
  obtain ⟨a, ha, hpos⟩ := h.volume_pos u hu
  have hvol := ha.combination (Q := M) fun i => ⟨h0 i, h1 i⟩
  rw [← funext hgp] at hvol
  have := hg.2.2 p _ hp haff hvol
  rcases oK.toFun_eq_one_or u hu with e | e <;> rw [e] at hpos ⊢ <;> push_cast at hpos ⊢ <;>
    nlinarith

/-- **Line fields for oriented refinements.** -/
theorem exists_lineField_refinement (h : IsOrientedRefinement oW oK)
    (hKm : K.IsCombinatorialManifoldWithBoundary 4) (L : RegionLineField oW X D) :
    ∃ L' : RegionLineField oK X D, L'.gleam = L.gleam :=
  ⟨{ ambientDim := L.ambientDim
     surface := L.surface
     map := L.map
     singular := L.singular
     pair := L.pair
     index := L.index
     surface_manifold := L.surface_manifold
     map_isPL := L.map_isPL
     map_immersive := L.map_immersive
     map_interior := L.map_interior
     map_boundary := L.map_boundary
     singular_interior := L.singular_interior
     isPushOffAt := fun y hy hyS => h.space_eq.symm ▸ L.isPushOffAt y hy hyS
     hasIndexAt := fun y hy => by
       obtain ⟨g, N, r, hgN, hg, hrest⟩ := L.hasIndexAt y hy
       exact ⟨g, N, r, h.space_eq.symm ▸ hgN, isPositiveCube_refinement h hKm hg, hrest⟩ }, rfl⟩

/-- Disc points in one triangle lie in one region. -/
theorem regionAt_eq_of_mem_hull (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    {t : Finset E} (ht : t ∈ T.faces) (ht3 : t.card = 3) {x y : E} (hx : x ∈ discPoints T.space)
    (hxt : x ∈ convexHull ℝ (t : Set E)) (hy : y ∈ discPoints T.space)
    (hyt : y ∈ convexHull ℝ (t : Set E)) : regionAt T.space x = regionAt T.space y := by
  have hS := LineField.isSpineComplex hT hX
  simp only [regionAt, LineField.discPoints_eq hT hX] at hx hy ⊢
  rw [LineField.connectedComponentIn_diff_singularSet hS ht ht3 ⟨hxt, hx.2⟩,
    LineField.connectedComponentIn_diff_singularSet hS ht ht3 ⟨hyt, hy.2⟩]

/-- At each flag of a triangle in the polyhedron the second derived subdivision has a vertex off
the polyhedron in the cell of the flag. -/
theorem exists_point_of_front (hKm : K.IsCombinatorialManifoldWithBoundary 4)
    (hfull : fullSet K X = X) (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) {c₁ : Finset E → E}
    (hc₁ : IsCentreMap (derived K c hc) c₁) {hD : (derived K c hc).faces.Finite} {t : Fin 3 → E}
    (ht : t ∈ fronts hD (centreColour K c) (centresIn K c X)) :
    ∃ p, {p} ∈ (derived (derived K c hc) c₁ hc₁).faces ∧
      p ∈ dualCell (derived K c hc) c₁ {t 0, t 1, t 2} \ X := by
  obtain ⟨v, e, σ, hv, he, hσ, hve, heσ, hσX, -, hσ3, rfl⟩ := exists_faces_of_front hc ht
  obtain ⟨ρ, hρ, hσρ, hρ5⟩ := exists_topFace (m := 3) hKm hσ
  have hCh : IsFaceChain K {{v}, e, σ, ρ} := by
    refine ⟨by simp [hv, he, hσ, hρ], ?_⟩
    simp [hve.subset (Finset.mem_singleton_self v), heσ.subset, heσ.subset.trans hσρ, hσρ,
      heσ.subset (hve.subset (Finset.mem_singleton_self v)),
      hσρ (heσ.subset (hve.subset (Finset.mem_singleton_self v)))]
  set d := ({{v}, e, σ, ρ} : Finset (Finset E)).image c
  have hd : d ∈ (derived K c hc).faces := mem_derived.2 ⟨_, hCh, Finset.insert_nonempty _ _, rfl⟩
  refine ⟨c₁ d, singleton_mem_derived.2 ⟨d, hd, rfl⟩,
    dualCell_anti ?_ (centre_mem_dualCell hd), fun hX => ?_⟩
  · simp [d, Finset.insert_subset_iff]
  · have hdX := (GluingSpines.centre_mem_iff hc₁ (GluingSpines.fullSet_derived hc hfull) hd).1 hX
    have hρX := (GluingSpines.centre_mem_iff hc hfull hρ).1
      (hdX (show c ρ ∈ (d : Set E) by simp [d]))
    have := h3 ρ ⟨hρ, hρX⟩
    omega

/-- **The signature of the gleams.** -/
theorem signature_eq_of_gleams (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hcol : PolyhedronCollapses W.space X)
    (hT : T.faces.Finite) (hTX : T.space = X) (ε : T.RegionOrientation)
    (region : Finset E → Regions X)
    (hreg : ∀ t ∈ T.faces, t.card = 3 → (region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    (L : ∀ Y : Regions X, RegionLineField oW X Y.1) [Fintype (Regions X)]
    (q : QuadraticForm ℝ (fluxFree hT ε region))
    (hq : ∀ z, q z = ∑ Y, (L Y).gleam * z.1 Y ^ 2) :
    oW.signature = (sigPos q : ℤ) - sigNeg q := by
  classical
  refine signature_eq_of_pairing hW hX hcol hT hTX ε region hreg q
    fun K oK c hc href hKm hfull hdisj hsub hedge hdim hD z φ hφ hsupp hd => ?_
  have hXK : IsFlatSimpleSubpolyhedron X K.space := href.space_eq.symm ▸ hX
  obtain ⟨c₁, hc₁⟩ := GluingSpines.exists_isCentreMap (derived K c hc)
  have h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3 :=
    fun r hr => card_le_three_of_subset hfull hXK.1 hr.1 hr.2
  have hbd : ((derived K c hc).boundary 4).space = (K.boundary 4).space :=
    (isCombinatorialManifoldWithBoundary_of_isSubdivision hKm hD (isSubdivision_derived hc)).2
  have hbdry : ∀ s ∈ ((derived K c hc).boundary 4).faces, ∀ x ∈ s, x ∉ centresIn K c X :=
    fun s hs x hx hA => Set.disjoint_left.1 hdisj (centresIn_subset hc hfull hA)
      (hbd ▸ ((derived K c hc).boundary 4).subset_space hs (Finset.mem_coe.2 hx))
  -- the reflection
  obtain ⟨H, hH, n, hchart, hsum⟩ := exists_turningReflection hKm oK hXK hfull hc₁ hedge
    fun x _ L L' => LineField.gleam_eq hKm hXK L L'
  obtain ⟨M, r, hM, hMfin, hMsp⟩ := exists_reflectedSubdivision hH hc₁ h3 hKm.1 hfull
  choose! u huc hgen hex hturn using fun σ (hσ : σ ∈ K.faces) (hσX : (σ : Set E) ⊆ X)
      (hσ3 : σ.card = 3) =>
    exists_generator_turning hKm hdim oK hXK hfull h3 hbdry hD hM hMfin hMsp
      (fun t ht htX ht2 => bijOn_block hH ⟨ht, htX⟩ ht2)
      (fun t ht htX ht2 => eqOn_block hH ⟨ht, htX⟩ ht2)
      (fun t ht htX ht2 => hasSign_block hH ⟨ht, htX⟩ ht2)
      hσ hσX hσ3 (fun t ht htσ => image_junction hH ht htσ ⟨hσ, hσX⟩ hσ3)
  choose! h hh using hex
  choose! p hp using fun t (ht : t ∈ fronts hD (centreColour K c) (centresIn K c X)) =>
    exists_point_of_front hKm hfull h3 hc₁ ht
  set S := fronts hD (centreColour K c) (centresIn K c X)
  set w := weightChain hT ε region z
  have hwn : IsFrontCycle S
      (dualChain hD (derivedOrientation hc hdim oK).toFun (centreColour K c) φ) :=
    isFrontCycle_dualChain (fun s hs x hx y hy => centresIn_down hc hs hx hy) hsupp
      (fun s hs => injOn_centreColour hdim hs) hφ
  have key := two_mul_sum_eq_neg_turn hdim hbdry h3 hM hfull hKm.1 hXK hφ hsupp hgen
    (h := fun τ σ => h σ τ) (fun τ hτ σ hσ hτσ hσX hσ3 => hh σ hσ hσX hσ3 τ hτ hτσ) hwn
    (fun _ _ => rfl) (p := p) fun t ht => ⟨hM.vertices_mem _ (hp t ht).1, (hp t ht).2⟩
  set F := fun t => flagTurn hD (derivedOrientation hc hdim oK).toFun K c u
    (fun τ σ => h σ τ) (p t) t
  rw [Finset.sum_congr rfl fun t ht =>
      congrArg (fun a => φ t * a) (hd t ht),
    Finset.sum_congr rfl (f := fun t => dualChain hD (derivedOrientation hc hdim oK).toFun
      (centreColour K c) φ t ^ 2 * F t) fun t ht =>
      congrArg (fun a => a ^ 2 * F t) (hd t ht)] at key
  -- the regions of the triangles of `K`
  have hsp : (restrict K X).space = X := GluingSpines.space_restrict.trans hfull
  have hKfin : (restrict K X).faces.Finite := hKm.1.subset fun _ h => h.1
  let Tri : Finset (Finset E) := {σ ∈ hKfin.toFinset | σ.card = 3}
  have hTri : ∀ σ, σ ∈ Tri ↔ σ ∈ (restrict K X).faces ∧ σ.card = 3 := fun σ => by simp [Tri]
  have hdisc : ∀ σ ∈ Tri, c σ ∈ discPoints X := fun σ hσ =>
    centre_mem_discPoints hKm.1 hfull hXK.1 hc ((hTri σ).1 hσ).1 ((hTri σ).1 hσ).2
  have : Nonempty (Regions X) := ⟨region ∅⟩
  choose! reg hregσ using fun σ (hσ : σ ∈ Tri) =>
    (⟨⟨_, c σ, hdisc σ hσ, rfl⟩, rfl⟩ : ∃ Y : Regions X, Y.1 = regionAt X (c σ))
  have hflag : ∀ t ∈ S, faceAt K c (t 2) ∈ Tri ∧ t 2 = c (faceAt K c (t 2)) := fun t ht => by
    obtain ⟨v, e, σ, -, -, hσ, -, -, hσX, -, hσ3, rfl⟩ := exists_faces_of_front hc ht
    simp only [Matrix.cons_val, faceAt_centre hc hσ, hTri]
    exact ⟨⟨⟨hσ, hσX⟩, hσ3⟩, trivial⟩
  -- a weight squares to that of its region
  have hw : ∀ t ∈ S, w t ^ 2 = z.1 (reg (faceAt K c (t 2))) ^ 2 := by
    intro t ht
    obtain ⟨hσ, htσ⟩ := hflag t ht
    have htR : (restrict (derived K c hc) X).IsOrderedFace t :=
      (isOrderedFace_restrict_derived hc hfull).2
        ⟨(mem_fronts.1 ht).1, fun i => ((mem_fronts.1 ht).2 i).1⟩
    have hXT : IsClosedPLSimplePolyhedron T.space := hTX.symm ▸ hX.1
    have hT3 := (Shadow.triangles_of_isClosedPLSimplePolyhedron hT hXT).1
    obtain ⟨P, hP, htp⟩ := exists_listing_around (isSubdivision_restrict_derived hc hfull hsub)
      hT3 htR
    have hP3 : (Finset.univ.image P).card = 3 := by
      rw [Finset.card_image_of_injective _ hP.1]; simp
    have hreg' : region (Finset.univ.image P) = reg (faceAt K c (t 2)) := by
      refine Subtype.ext ((hreg _ hP.2 hP3).trans ?_)
      rw [hregσ _ hσ]
      subst hTX
      exact regionAt_eq_of_mem_hull hT hX.1 hP.2 hP3 (centroid_mem_discPoints hT hX.1 hP.2 hP3)
        (openFace_subset_convexHull _ (centre_mem_openFace hP3)) (hdisc _ hσ) (htσ ▸ htp 2)
    show regionChain T ε (fun t => z.1 (region t)) t ^ 2 = _
    rw [regionChain_eq hT3 hP htR htp, hreg', mul_pow]
    refine mul_left_eq_self₀.2 (.inl ?_)
    rcases ε.toFun_eq_one_or P hP with e | e <;>
      rcases Shadow.unitSign_eq_one_or (Shadow.baryDet T P t) with e' | e' <;>
      simp [e, e']
  -- the turnings round a triangle
  have hround : ∀ σ ∈ Tri, ∑ t ∈ S with faceAt K c (t 2) = σ, flagTurn hD
      (derivedOrientation hc hdim oK).toFun K c u (fun τ σ => h σ τ) (p t) t = -n σ := by
    intro σ hσ
    obtain ⟨⟨hσK, hσX⟩, hσ3⟩ := (hTri σ).1 hσ
    obtain ⟨g, α, β, hg, hpos, hturnσ⟩ := hchart σ ⟨hσK, hσX⟩ hσ3
    rw [← hturn σ hσK hσX hσ3 (h σ) (hh σ hσK hσX hσ3) g α β (n σ) hg hpos hturnσ p
      fun t ht _ => ⟨hM.vertices_mem _ (hp t ht).1, (hp t ht).2⟩]
    refine Finset.sum_congr (Finset.filter_congr fun t ht => ⟨fun e => e ▸ (hflag t ht).2,
      fun e => by rw [e, faceAt_centre hc hσK]⟩) fun t ht => ?_
    simp only [flagTurn, (Finset.mem_filter.1 ht).2, faceAt_centre hc hσK]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Tri) (fun t ht => (hflag t ht).1)
      fun t => w t ^ 2 * flagTurn hD (derivedOrientation hc hdim oK).toFun K c u
        (fun τ σ => h σ τ) (p t) t,
    Finset.sum_congr rfl (g := fun σ => -(z.1 (reg σ) ^ 2 * n σ)) fun σ hσ => by
      rw [Finset.sum_congr rfl fun t ht => by
          rw [hw t (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2],
        ← Finset.mul_sum, hround σ hσ, mul_neg],
    Finset.sum_neg_distrib, neg_neg, ← Finset.sum_fiberwise Tri reg] at key
  -- each region
  have hY : ∀ Y : Regions X, ∑ σ ∈ Tri with reg σ = Y, z.1 (reg σ) ^ 2 * n σ =
      2 * ((L Y).gleam * z.1 Y ^ 2) := by
    intro Y
    obtain ⟨σ₀, hσ₀, hY₀⟩ : ∃ σ₀ ∈ Tri, reg σ₀ = Y := by
      obtain ⟨D, x, hx, rfl⟩ := Y
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hsp.symm ▸ hx.1 : x ∈ (restrict K X).space)
      have hXr : IsClosedPLSimplePolyhedron (restrict K X).space := hsp.symm ▸ hXK.1
      obtain ⟨σ, hσ, hsσ, hσ3⟩ := (LineField.isSpineComplex hKfin hXr).exists_triangle s hs
      have hσT := (hTri σ).2 ⟨hσ, hσ3⟩
      refine ⟨σ, hσT, Subtype.ext ?_⟩
      rw [hregσ σ hσT]
      have := regionAt_eq_of_mem_hull hKfin hXr hσ hσ3 (hsp.symm ▸ hdisc σ hσT)
        (openFace_subset_convexHull σ (hc σ hσ.1)) (hsp.symm ▸ hx)
        (convexHull_mono (Finset.coe_subset.2 hsσ) hxs)
      rwa [hsp] at this
    subst hY₀
    obtain ⟨hσ₀f, hσ₀3⟩ := (hTri σ₀).1 hσ₀
    obtain ⟨L', hL'⟩ := exists_lineField_refinement href hKm (L (reg σ₀))
    have key : ∀ D, D = regionAt X (c σ₀) → ∀ L' : RegionLineField oK X D,
        ∑ σ ∈ Tri with reg σ = reg σ₀, n σ = 2 * L'.gleam := by
      rintro _ rfl L'
      refine hsum σ₀ hσ₀f hσ₀3 L' _ fun s => ?_
      rw [Finset.mem_filter, hTri, and_assoc]
      refine and_congr_right fun hs => and_congr_right fun hs3 => ?_
      have hsT := (hTri s).2 ⟨hs, hs3⟩
      rw [← Subtype.val_inj, hregσ s hsT, hregσ σ₀ hσ₀]
      exact ⟨fun e => e ▸ mem_connectedComponentIn (hdisc s hsT),
        fun e => (connectedComponentIn_eq e).symm⟩
    rw [Finset.sum_congr rfl (g := fun σ => z.1 (reg σ₀) ^ 2 * n σ) fun σ hσ => by
      rw [(Finset.mem_filter.1 hσ).2], ← Finset.mul_sum, key _ (hregσ σ₀ hσ₀) L', hL']
    ring
  rw [Finset.sum_congr rfl fun Y _ => hY Y, ← Finset.mul_sum, ← hq z] at key
  linarith

end ShadowSignature

end
