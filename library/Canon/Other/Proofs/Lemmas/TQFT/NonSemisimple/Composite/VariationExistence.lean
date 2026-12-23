import Canon.Other.Proofs.FiniteType.SurfaceCylinder
import Canon.Other.Proofs.Lemmas.Manifold.Graph.InteriorStrand
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.SharedRegion
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingStrips
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.SpanClass
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ReplaceInCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShownClass
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.SignedSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedEndsRegion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.CubeVariation

/-!
# Cobordisms that show given diagrams in a cube exist

A decorated cobordism that shows a diagram with a projective end in the cube of a chart can be
varied in the cube so that it shows any diagram with the same ends whose coupons are balanced by
degrees of the colours. The class of the new cobordism is that of the old one off the cube and
gives the degrees in the cube. Collars that miss the cube stay adapted.

## Main results

* `Canon.DecoratedCobordism.exists_isVariation_of_showsInCube`: the new graph is given;
* `Canon.DecoratedCobordism.exists_isCubeFamily`: the diagrams are given.
-/

noncomputable section

open CategoryTheory Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open Skein (RibbonPicture SpacePicture ShowsInCube IsPositiveEmbedding closedBox columnBox)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Balance

variable {κ : Type*} (deg : κ → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The lifted weight of a list of ends. -/
private def lift (l : List (TangleEnd κ)) : ℂ :=
  (l.map fun e => if e.2 then (deg e.1).out else -(deg e.1).out).sum

private lemma mk_lift (l : List (TangleEnd κ)) :
    (QuotientAddGroup.mk (lift deg l) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      (l.map fun e => if e.2 then deg e.1 else -deg e.1).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [lift, List.map_cons, List.sum_cons] at ih ⊢
    rw [QuotientAddGroup.mk_add, ih]
    congr 1
    cases e.2 <;> simp

private lemma exists_two_mul {l l' : List (TangleEnd κ)}
    (h : (l.map fun e => if e.2 then deg e.1 else -deg e.1).sum =
      (l'.map fun e => if e.2 then deg e.1 else -deg e.1).sum) :
    ∃ n : ℤ, lift deg l - lift deg l' = 2 * n := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1
    (show ((lift deg l - lift deg l' : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 by
      rw [QuotientAddGroup.mk_sub, mk_lift, mk_lift, h, sub_self]))
  exact ⟨n, by rw [← hn, zsmul_eq_mul, mul_comm]⟩

private lemma lift_flip (l : List (TangleEnd κ)) :
    lift deg (l.map TangleEnd.flip) = -lift deg l := by
  induction l with
  | nil => simp [lift]
  | cons e l ih =>
    simp only [lift, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases h : e.2 <;> simp [TangleEnd.flip, h] <;> ring

private lemma lift_append (l l' : List (TangleEnd κ)) :
    lift deg (l ++ l') = lift deg l + lift deg l' := by
  simp [lift]

end Balance

/-- The boxes of coupons coloured by weight modules. -/
private abbrev Box (r : ℕ) [r.AtLeastTwo] := CouponColour (UnrolledWeightModule r)

/-- Degrees of colours. -/
private abbrev Degree : Type := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}
  {s t : List (TangleEnd (UnrolledWeightModule r))}


variable {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}

/-- The span under a picture gives a graph in space with a class of the degrees on the slab. -/
private lemma exists_spanGraph {d : SlicedTangle (UnrolledWeightModule r) (Box r) s t}
    {P : SpacePicture (UnrolledWeightModule r) (Box r)} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
    [IsManifold (collarModel 2) ∞ M] {φ : E3 → M}
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (Box r) (collarModel 2) M}
    (h : ShowsInCube φ G d δ x x' P) (hφ : Injective φ) (hδ : 0 < δ)
    {A : Skein.RibbonArrangement (UnrolledWeightModule r) (Box r) (𝓡 3) E3}
    (hA : Skein.RibbonLevel.IsSpan A s t x x' (-(1 + δ)) (1 + δ))
    (hcores : P.cores = A.picture.cores) (hcoupons : P.coupons = A.picture.coupons)
    (deg : UnrolledWeightModule r → Degree)
    (hbal : ∀ c ∈ d.slices, (c.gen.src.map fun e => if e.2 then deg e.1 else -deg e.1).sum =
      (c.gen.tgt.map fun e => if e.2 then deg e.1 else -deg e.1).sum) :
    ∃ G₀ : Skein.RibbonTangle.Tangle (UnrolledWeightModule r) (Box r),
      P.cores = (RibbonPicture.ofGraph G₀).cores ∧
      P.coupons = (RibbonPicture.ofGraph G₀).coupons ∧
      (∀ i b e, G₀.endpoint (i, b) = Sum.inr e →
        (G₀.edge i ((b : ℕ) : ℝ)).proj ∉ {z | z 1 ∈ Ioo (-(1 + δ)) (1 + δ)}) ∧
      ∃ θ : singularHomology 1 ↥(G₀.image ∪ {z | z 1 ∉ Ioo (-(1 + δ)) (1 + δ)})ᶜ →+ Degree,
        ∀ (e : G₀.Strand) (D : Set ℝ)
          (μ : C(Circle, ↥(G₀.image ∪ {z | z 1 ∉ Ioo (-(1 + δ)) (1 + δ)})ᶜ)),
          D ⊆ G₀.domain e → IsMeridianLoop (standardOrientation 3)
            (G₀.image ∪ {z | z 1 ∉ Ioo (-(1 + δ)) (1 + δ)}) (G₀.curve e) D μ →
          θ (loopHomologyClass μ) = deg (G₀.strandColour e) := by
  obtain ⟨G₀, hG₀, hfree⟩ := hA.joinable.exists_graph hA.paired
  refine ⟨G₀, hG₀ ▸ hcores, hG₀ ▸ hcoupons, hfree, ?_⟩
  have hst : (s.map fun e => if e.2 then deg e.1 else -deg e.1).sum =
      (t.map fun e => if e.2 then deg e.1 else -deg e.1).sum :=
    d.isPath.signedSum_eq deg fun y hy a b box hbox => by
      have := hbal y hy
      rwa [hbox] at this
  obtain ⟨θ, hθ⟩ := hA.exists_class (by linarith) h.below.strictMono h.below.abs_lt
    h.above.strictMono h.above.abs_lt G₀ hG₀ (s' := s.map TangleEnd.flip) 0 0
    (fun e => (deg e).out) fun l hl => by
      show ∃ n : ℤ, lift deg l.top - lift deg l.bottom = 2 * n
      rcases hl with rfl | rfl | ⟨q, hq, rfl⟩
      · refine ⟨0, ?_⟩
        show lift deg (s ++ s.map TangleEnd.flip) - 0 = _
        rw [lift_append, lift_flip]
        simp
      · obtain ⟨n, hn⟩ := exists_two_mul deg hst
        refine ⟨n, ?_⟩
        show 0 - lift deg (t ++ s.map TangleEnd.flip) = _
        rw [lift_append, lift_flip, ← hn]
        ring
      · obtain ⟨h0, h1, h2⟩ := h.coupon_mem hφ (hcoupons.symm.subset hq) ⟨0, by simp⟩
        have hbox : q.1 ⟨0, by simp⟩ ∈ closedBox := fun j => by
          fin_cases j
          exacts [h0.le, h1, h2.le]
        obtain ⟨xl, xr, src, tgt, box, lo, hi, -, -, hy, he⟩ :=
          Skein.RibbonLevel.exists_slice_of_coupon h.isDrawing.2.1 q
            ⟨hcoupons.symm.subset hq, _, hbox⟩ ⟨0, by simp⟩ (abs_le.1 h1)
        rw [he]
        exact exists_two_mul deg (hbal _ hy).symm
  exact ⟨θ, fun e D μ hD hμ => (hθ e D μ hD hμ).trans (Quotient.out_eq' _)⟩

variable (M₀ : DecoratedCobordism S T) {φ : E3 → M₀.Carrier}
  (hφ : IsPositiveEmbedding M₀.bordism.orientation φ) (hδ : 0 < δ)
  {d₀ : SlicedTangle (UnrolledWeightModule r) (Box r) s t}
  {P₀ : SpacePicture (UnrolledWeightModule r) (Box r)}
  (h₀ : ShowsInCube φ M₀.graph d₀ δ x x' P₀)

include hφ hδ h₀

/-- **A graph that shows a diagram in a cube is that of a variation**, when it has the picture of
the old one off the cube and its diagram the degrees of the ends and balanced coupons. One end is
to be projective, as the new cobordism is to be admissible. -/
theorem exists_isVariation_of_showsInCube (hP : ∃ e ∈ s ++ t, Projective e.1)
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (Box r) (collarModel 2) M₀.Carrier}
    {d : SlicedTangle (UnrolledWeightModule r) (Box r) s t}
    {P : SpacePicture (UnrolledWeightModule r) (Box r)} (h : ShowsInCube φ G d δ x x' P)
    (hoff : (RibbonPicture.ofGraph G).restrict (φ '' closedBox)ᶜ =
      (RibbonPicture.ofGraph M₀.graph).restrict (φ '' closedBox)ᶜ)
    (hfree : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      (G.edge i ((b : ℕ) : ℝ)).proj ∈ (collarModel 2).boundary M₀.Carrier)
    {A : Skein.RibbonArrangement (UnrolledWeightModule r) (Box r) (𝓡 3) E3}
    (hA : Skein.RibbonLevel.IsSpan A s t x x' (-(1 + δ)) (1 + δ))
    (hcores : P.cores = A.picture.cores) (hcoupons : P.coupons = A.picture.coupons)
    (deg : UnrolledWeightModule r → Degree)
    (hends : ∀ e ∈ s ++ t, ∀ g, UnrolledWeightModule.weightDegree g e.1 → g = deg e.1)
    (hdeg : ∀ c ∈ d.slices, ∀ e ∈ c.gen.src ++ c.gen.tgt,
      UnrolledWeightModule.weightDegree (deg e.1) e.1)
    (hbal : ∀ c ∈ d.slices, (c.gen.src.map fun e => if e.2 then deg e.1 else -deg e.1).sum =
      (c.gen.tgt.map fun e => if e.2 then deg e.1 else -deg e.1).sum) :
    ∃ (M : DecoratedCobordism S T)
      (ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier),
      M₀.IsVariation M ψ (φ '' closedBox) ∧ ShowsInCube (ψ.symm ∘ φ) M.graph d δ x x' P ∧
      (Disjoint (φ '' closedBox) (range M₀.bordism.outCollar) → M₀.HasAdaptedCollar →
        M.HasAdaptedCollar) ∧
      (Disjoint (φ '' closedBox) (range M₀.bordism.inCollar) → M₀.HasAdaptedInCollar →
        M.HasAdaptedInCollar) := by
  classical
  set K := φ '' closedBox
  have hKc : IsClosed K := (Skein.RibbonTangle.isCompact_closedBox.image hφ.1.continuous).isClosed
  have hbd : ∀ {p}, p ∈ (collarModel 2).boundary M₀.Carrier → p ∉ range φ := fun hp ⟨z, hz⟩ =>
    IsCubeFamily.notMem_boundary hφ z (hz ▸ hp)
  have hbK : ∀ {p}, p ∈ (collarModel 2).boundary M₀.Carrier → p ∉ K := fun hp hm =>
    hbd hp (image_subset_range _ _ hm)
  obtain ⟨σ, hσ⟩ := EmbeddedRibbonGraph.exists_endEquiv_of_restrict_eq hoff hKc.isOpen_compl
    (fun i b k hk => hbK (hfree i b k hk)) fun i b k hk => hbK (M₀.free_mem_boundary hk)
  have hbase : ∀ {p}, p ∈ M₀.basePoints → p ∈ (collarModel 2).boundary M₀.Carrier := fun hp =>
    hp.elim (fun ⟨y, _, hy⟩ => hy ▸ M₀.bordism.inFace_mem_boundary y)
      fun ⟨y, _, hy⟩ => hy ▸ M₀.bordism.outFace_mem_boundary y
  have himg : ∀ {z}, z ∉ K → (z ∈ G.image ↔ z ∈ M₀.graph.image) := fun hz =>
    ⟨fun h' => EmbeddedRibbonGraph.mem_image_of_restrict_eq hoff h' hz,
      fun h' => EmbeddedRibbonGraph.mem_image_of_restrict_eq hoff.symm h' hz⟩
  -- the degrees of the ends
  have hend₀ : ∀ i k m, M₀.graph.endpoint (i, k) = Sum.inr m →
      M₀.graph.curve (Sum.inr i) ((k : ℕ) : ℝ) ∉ φ '' columnBox (-(1 + δ)) (1 + δ) :=
    fun i k m hk hm => hbd (M₀.free_mem_boundary hk) (image_subset_range _ _ hm)
  have hrow : ∀ e ∈ s ++ t, UnrolledWeightModule.weightDegree (deg e.1) e.1 := fun e he => by
    obtain ⟨z, i, u, -, -, -, hu, hcur, hcol⟩ :=
      h₀.exists_strand_mem_interior hφ.1.injective hend₀ hδ.le he le_rfl (by linarith)
    obtain ⟨γ, hγ⟩ := M₀.graph.exists_isMeridianLoop_of_mem_interior planeLineEquiv
      M₀.bordism.orientation hu (by
        rw [hcur, ← (collarModel 2).compl_boundary]
        exact IsCubeFamily.notMem_boundary hφ z)
    have hg := hcol ▸ M₀.omega_meridian i γ hγ
    rwa [← hends e he _ hg]
  -- the old class off the cube
  have hsub : M₀.graph.image ⊆ G.image ∪ K := fun z hz => by
    by_cases hzK : z ∈ K
    exacts [.inr hzK, .inl ((himg hzK).2 hz)]
  let j : C(↥(G.image ∪ K)ᶜ, M₀.Complement) :=
    ContinuousMap.inclusion (compl_subset_compl.2 hsub)
  have hj : MapsTo j (Subtype.val ⁻¹' M₀.basePoints) (Subtype.val ⁻¹' M₀.basePoints) :=
    fun _ hp => hp
  let c : RelativeCohomologyOne ↥(G.image ∪ K)ᶜ Degree (Subtype.val ⁻¹' M₀.basePoints) :=
    RelativeCohomologyOne.map j hj M₀.omega
  have hval : ∀ (e : G.Strand) (γ : C(Circle, ↥(G.image ∪ K)ᶜ)),
      IsMeridianLoop M₀.bordism.orientation (G.image ∪ K) (G.curve e)
        {u | u ∈ G.domain e ∧ G.curve e u ∉ K} γ →
      UnrolledWeightModule.weightDegree
        (RelativeCohomologyOne.toHomologyHom c (loopHomologyClass γ)) (G.strandColour e) := by
    intro e γ hγ
    obtain ⟨e', hcol, hγ'⟩ := IsMeridianLoop.exists_strand_covering (G := G) (T := M₀.graph)
      (fun u hu => hu.1) (fun u hu => by
        obtain ⟨e', t', ht', -, hc, hcol, hv⟩ :=
          EmbeddedRibbonGraph.exists_strand_of_restrict_eq hoff e hu.1 hu.2
        exact ⟨e', t', ht', hc, hcol, hv⟩) hγ
    have hm := M₀.omega_meridian e' (j.comp γ) (hγ'.restrict hsub
      (fun u hu => .inl (mem_iUnion.2 ⟨e', u, hu, rfl⟩)) j fun _ => rfl)
    rw [← hcol, RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
    exact hm
  have hB : IsTotallyDisconnected (Subtype.val ⁻¹' M₀.basePoints : Set ↥G.imageᶜ) :=
    have : Finite ↥(Subtype.val ⁻¹' M₀.basePoints : Set ↥G.imageᶜ) :=
      ((((finite_range _).image _).union ((finite_range _).image _)).preimage
        Subtype.val_injective.injOn).to_subtype
    totallyDisconnectedSpace_subtype_iff.1 inferInstance
  -- the class of the diagram
  obtain ⟨G₀, hc₀, hk₀, hf₀, θ, hθ⟩ :=
    exists_spanGraph h hφ.1.injective hδ hA hcores hcoupons deg hbal
  obtain ⟨ωG, hωG, hmer⟩ := h.exists_class_extension hφ hδ G₀ hc₀ hk₀ hf₀ deg hθ hB c
    fun e γ hγ ⟨a, ha, hac⟩ => by
      have := hends a ha _ (hac.symm ▸ hval e γ hγ)
      rwa [hac] at this
  let a : C(↥(G.image ∪ K)ᶜ, ↥G.imageᶜ) :=
    ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)
  have ha : MapsTo a (Subtype.val ⁻¹' M₀.basePoints) (Subtype.val ⁻¹' M₀.basePoints) :=
    fun _ hp => hp
  replace hωG : RelativeCohomologyOne.map a ha ωG = RelativeCohomologyOne.map j hj M₀.omega := hωG
  have hpull : ∀ {X : Type} [TopologicalSpace X] {s' : Set X} (g : C(X, ↥G.imageᶜ))
      (hg : MapsTo g s' (Subtype.val ⁻¹' M₀.basePoints)) (hK : ∀ p, (g p : M₀.Carrier) ∉ K),
      ∃ (g' : C(X, M₀.Complement)) (hg' : MapsTo g' s' (Subtype.val ⁻¹' M₀.basePoints)),
        (∀ p, (g' p : M₀.Carrier) = g p) ∧
        RelativeCohomologyOne.map g hg ωG = RelativeCohomologyOne.map g' hg' M₀.omega := by
    intro X _ s' g hg hK
    let g₁ : C(X, ↥(G.image ∪ K)ᶜ) := ⟨fun p => ⟨g p, fun hm => hm.elim (g p).2 (hK p)⟩,
      (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
    have hg₁ : MapsTo g₁ s' (Subtype.val ⁻¹' M₀.basePoints) := fun _ hp => hg hp
    refine ⟨j.comp g₁, hj.comp hg₁, fun p => rfl, ?_⟩
    exact (RelativeCohomologyOne.map_map g₁ hg₁ a ha ωG).symm.trans
      ((congrArg (RelativeCohomologyOne.map g₁ hg₁) hωG).trans
        (RelativeCohomologyOne.map_map g₁ hg₁ j hj M₀.omega))
  -- what makes admissible
  have hadm : ∀ x, Disjoint (connectedComponent x) M₀.bordism.inBoundary →
      (∃ e, Projective (G.strandColour e) ∧ G.curve e 0 ∈ connectedComponent x) ∨
      ∃ γ : C(Circle, ↥G.imageᶜ), (γ 1 : M₀.Carrier) ∈ connectedComponent x ∧
        ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom ωG (loopHomologyClass γ) ≠
          QuotientAddGroup.mk (m : ℂ) := by
    intro y hy
    have h0 : ∀ e : G.Strand, _root_.IsPreconnected (G.domain e) ∧ (0 : ℝ) ∈ G.domain e := by
      rintro (i | i)
      exacts [⟨isPreconnected_univ, trivial⟩, ⟨isPreconnected_Icc, left_mem_Icc.2 zero_le_one⟩]
    have hzero : ∀ (e : G.Strand) {u : ℝ}, u ∈ G.domain e →
        G.curve e u ∈ connectedComponent y → G.curve e 0 ∈ connectedComponent y := by
      intro e u hu hm
      rw [connectedComponent_eq hm]
      exact ((h0 e).1.image _ (G.contMDiffOn_curve e).continuousOn).subset_connectedComponent
        (mem_image_of_mem _ hu) (mem_image_of_mem _ (h0 e).2)
    by_cases hmeet : ∃ z, φ z ∈ connectedComponent y
    · obtain ⟨z₀, hz₀⟩ := hmeet
      obtain ⟨a, ha, hproj⟩ := hP
      obtain ⟨z, i, u, -, -, -, hu, hcur, hcol⟩ := h.exists_strand_mem_interior hφ.1.injective
        (fun i k m hk hm => hbd (hfree i k m hk) (image_subset_range _ _ hm)) hδ.le ha le_rfl
        (by linarith)
      refine .inl ⟨i, hcol.symm ▸ hproj, hzero i (interior_subset hu) ?_⟩
      rw [hcur, connectedComponent_eq hz₀]
      exact (isPreconnected_range hφ.1.continuous).subset_connectedComponent ⟨z₀, rfl⟩ ⟨z, rfl⟩
    have hfar : ∀ {p}, p ∈ connectedComponent y → p ∉ K := fun hp ⟨z, _, hz⟩ =>
      hmeet ⟨z, hz.symm ▸ hp⟩
    rcases M₀.admissible y hy with ⟨e, he, hm⟩ | ⟨γ, hγ, hn⟩
    · have h0' : (0 : ℝ) ∈ M₀.graph.domain e := by
        rcases e with i | i
        exacts [trivial, left_mem_Icc.2 zero_le_one]
      obtain ⟨e', u, hu, -, hc', hcol, -⟩ :=
        EmbeddedRibbonGraph.exists_strand_of_restrict_eq hoff.symm e h0' (hfar hm)
      exact .inl ⟨e', hcol.symm ▸ he, hzero e' hu (hc'.symm ▸ hm)⟩
    · have hγc : ∀ w, (γ w : M₀.Carrier) ∈ connectedComponent y := fun w => by
        rw [connectedComponent_eq hγ]
        exact (continuous_subtype_val.comp γ.continuous).image_connectedComponent_subset 1
          ⟨w, (preconnectedSpace_iff_connectedComponent.1 inferInstance 1).ge (mem_univ w), rfl⟩
      let γ' : C(Circle, ↥(G.image ∪ K)ᶜ) := ⟨fun w => ⟨γ w, fun hw =>
          hw.elim (fun hw => (γ w).2 ((himg (hfar (hγc w))).1 hw)) (hfar (hγc w))⟩,
        (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
      refine .inr ⟨a.comp γ', hγ, fun m => ?_⟩
      have h1 := congrArg
        (fun w => RelativeCohomologyOne.toHomologyHom w (loopHomologyClass γ')) hωG
      simp only [RelativeCohomologyOne.toHomologyHom_map,
        singularHomologyMap_loopHomologyClass] at h1
      rw [h1]
      exact hn m
  have hnin : ∀ y, M₀.bordism.inFace y ∉ K := fun y => hbK (M₀.bordism.inFace_mem_boundary y)
  have hnout : ∀ y, M₀.bordism.outFace y ∉ K := fun y => hbK (M₀.bordism.outFace_mem_boundary y)
  let M : DecoratedCobordism S T :=
    { toWeightedBordism := M₀.toWeightedBordism
      graph := G
      endEquiv := σ.trans M₀.endEquiv
      isMarkedEnd := fun i b k hk => by
        obtain ⟨i', hi', hedge, hcol, a, ha, hv⟩ := hσ i b k hk
        have hm := M₀.isMarkedEnd i' b _ hi'
        have key : ∀ {X : Type} [TopologicalSpace X]
            [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {face : X → M₀.Carrier}
            {p : TangentBundle (𝓡 2) X} {sg : Bool} {col : UnrolledWeightModule r},
            IsMarkedEnd M₀.graph face p sg col i' b → IsMarkedEnd G face p sg col i b := by
          intro X _ _ face p sg col hk'
          obtain ⟨h1, h2, h3, a', ha', h4⟩ := hk'
          refine ⟨hcol.symm.trans h1, hedge ▸ h2, fun ⟨w, hw⟩ => h3 ⟨a⁻¹ • w, ?_⟩, a', ha',
            hedge ▸ h4⟩
          rw [map_smul]
          exact (congrArg (a⁻¹ • ·) (hw.trans hv)).trans (inv_smul_smul₀ ha.ne' _)
        rw [Equiv.trans_apply]
        revert hm
        rcases M₀.endEquiv (σ k) with p | p <;> exact fun hm => ⟨key hm.1, hm.2⟩
      image_inter_boundary := (Set.ext fun z =>
        and_congr_left fun hz => himg (hbK hz)).trans M₀.image_inter_boundary
      omega := ωG
      omega_inFace := fun f hf hfv => by
        obtain ⟨f', hf', hfv', hmap⟩ := hpull f hf fun p => (hfv p).symm ▸ hnin p
        exact hmap.trans (M₀.omega_inFace f' hf' fun p => (hfv' p).trans (hfv p))
      omega_outFace := fun f hf hfv => by
        obtain ⟨f', hf', hfv', hmap⟩ := hpull f hf fun p => (hfv p).symm ▸ hnout p
        exact hmap.trans (M₀.omega_outFace f' hf' fun p => (hfv' p).trans (hfv p))
      omega_meridian := fun e γ hγ => by
        rcases hmer e γ hγ with ⟨γ', hγ', hv⟩ | ⟨hv, a, ha, hac⟩
        · exact hv ▸ hval e γ' hγ'
        · rw [hv, ← hac]
          rcases ha with ha | ⟨y, hy, ha⟩
          exacts [hrow a ha, hdeg y hy a ha]
      admissible := hadm }
  refine ⟨M, Diffeomorph.refl (collarModel 2) M₀.Carrier ∞,
    ⟨isOrientationPreserving_id _, rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩, h,
    fun hd ha => ha.of_restrict_eq M.hasGraphEnds hd hoff,
    fun hd ha => ha.of_restrict_eq M.hasGraphEnds_reverse hd hoff⟩
  · refine Eq.trans ?_ hoff
    congr 1
    simp [M, RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id]
  · have hsub' : (M₀.graph.image ∪ K)ᶜ ⊆ G.imageᶜ := fun z hz hz' =>
      hz (.inl ((himg fun hK => hz (.inr hK)).1 hz'))
    obtain ⟨g', hg', hgv, hmap⟩ :=
      hpull (ContinuousMap.inclusion hsub') (fun _ hp => hp) fun p hm => p.2 (.inr hm)
    exact ⟨ContinuousMap.inclusion hsub', fun _ hp => hp, g', hg', fun _ => rfl, hgv, hmap⟩

/-- **Cobordisms that show given diagrams in a cube exist.** The diagrams have the ends of one
that is shown, of which one is projective, and balanced degrees. -/
theorem exists_isCubeFamily (hP : ∃ e ∈ s ++ t, Projective e.1) {n : ℕ}
    (d : Fin n → SlicedTangle (UnrolledWeightModule r) (Box r) s t)
    (deg : UnrolledWeightModule r → Degree)
    (hends : ∀ e ∈ s ++ t, ∀ g, UnrolledWeightModule.weightDegree g e.1 → g = deg e.1)
    (hdeg : ∀ i, ∀ c ∈ (d i).slices, ∀ e ∈ c.gen.src ++ c.gen.tgt,
      UnrolledWeightModule.weightDegree (deg e.1) e.1)
    (hbal : ∀ i, ∀ c ∈ (d i).slices,
      (c.gen.src.map fun e => if e.2 then deg e.1 else -deg e.1).sum =
        (c.gen.tgt.map fun e => if e.2 then deg e.1 else -deg e.1).sum) :
    ∃ (M : Fin n → DecoratedCobordism S T)
      (ψ : ∀ i, (M i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier)
      (P : Fin n → SpacePicture (UnrolledWeightModule r) (Box r)),
      IsCubeFamily M₀ M ψ φ d δ x x' P ∧
      (Disjoint (φ '' closedBox) (range M₀.bordism.outCollar) → M₀.HasAdaptedCollar →
        ∀ i, (M i).HasAdaptedCollar) ∧
      (Disjoint (φ '' closedBox) (range M₀.bordism.inCollar) → M₀.HasAdaptedInCollar →
        ∀ i, (M i).HasAdaptedInCollar) := by
  have hend : ∀ i k m, M₀.graph.endpoint (i, k) = Sum.inr m →
      M₀.graph.curve (Sum.inr i) ((k : ℕ) : ℝ) ∉ φ '' columnBox (-(1 + δ)) (1 + δ) :=
    fun i k m hk ⟨z, _, hz⟩ =>
      IsCubeFamily.notMem_boundary hφ z (hz ▸ M₀.free_mem_boundary hk)
  obtain ⟨W, hW, hW2, hW0, hWP⟩ :=
    h₀.below.exists_framing hφ h₀.restrict_eq (Skein.columnBox_subset le_rfl (by linarith)) hend
      (by linarith)
  obtain ⟨W', hW', hW2', hW0', hWP'⟩ :=
    h₀.above.exists_framing hφ h₀.restrict_eq (Skein.columnBox_subset (by linarith) le_rfl) hend
      (by linarith)
  choose G₁ hG₁ hbox hG₁e hGW hGW' A hA hcores hcoupons using fun i =>
    Skein.exists_framed_realisation (d i) hδ h₀.below.strictMono h₀.below.abs_lt
      h₀.above.strictMono h₀.above.abs_lt W hW hW2 hW0 W' hW' hW2' hW0'
  choose G hG hoff hfree using fun i => h₀.exists_replace_of_tangle hφ hδ hend hWP hWP' (hG₁ i)
    (hG₁e i) (hGW i) (hGW' i)
  choose M ψ hM hshow hout hin using fun i =>
    M₀.exists_isVariation_of_showsInCube hφ hδ h₀ hP (hG i) (hoff i)
      (fun k b m hk => by
        obtain ⟨k', b', m', hk', he⟩ := hfree i k b m hk
        exact (show ((G i).edge k ((b : ℕ) : ℝ)).proj = _ from he) ▸ M₀.free_mem_boundary hk')
      (hA i) (hcores i) (hcoupons i) deg hends (hdeg i) (hbal i)
  exact ⟨M, ψ, fun i => RibbonPicture.ofGraph (G₁ i), ⟨hφ, hM, hshow⟩,
    fun hd ha i => hout i hd ha, fun hd ha i => hin i hd ha⟩

end DecoratedCobordism

end Canon

end
