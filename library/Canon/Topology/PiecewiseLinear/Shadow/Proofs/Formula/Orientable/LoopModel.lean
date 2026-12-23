/-
The closed model in a four-cell over a graph cut into directed arcs.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.Hairpin
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopCube
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopDiagram
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopModelGerms
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopPieces
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.VertexModel

/-!
# The loop model

Over a flow on a graph in the open top of the four-cube there is a polyhedron in the cube that is
a product with the graph near the top, has no boundary below it and is made of convex pieces
oriented coherently with each other and, at the top, with the arcs.

* `HandleCalculus.Shadow.exists_loopModel`: the model.
-/

noncomputable section

open Set Function Topology Filter Canon Geometry Geometry.SimplicialComplex
open Canon.Link (planeCross)

namespace HandleCalculus.Shadow

/-- Pieces of the plane mapped to `ℝ⁴` as convex pieces of `X` that lie across each of their common
segments on opposite sides and at the top grow with the arcs of `𝒜`. -/
structure IsOrientedPieces (X : Set (Fin 4 → ℝ))
    (𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))) {ι : Type} (C : ι → Set (ℝ × ℝ))
    (G : ι → ℝ × ℝ → Fin 4 → ℝ) : Prop where
  /-- A piece is a convex polygon. -/
  polygon : ∀ i, IsCompactPolyhedron (C i) ∧ Convex ℝ (C i) ∧ (interior (C i)).Nonempty
  /-- It is embedded. -/
  embedded : ∀ i, IsPiecewiseAffineOn (G i) (C i) ∧ InjOn (G i) (C i)
  /-- The pieces fill the set. -/
  iUnion_eq : ⋃ i, G i '' C i = X
  /-- The interiors are apart. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (G i '' interior (C i)) (G j '' C j)
  /-- Across a common segment two pieces are on opposite sides. -/
  seam : ∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C i, ∀ u' ∈ C j, ∀ v' ∈ C j,
    G i u = G j u' → G i v = G j v' → u ≠ v →
    ∀ J : Set (Fin 4 → ℝ), IsPreconnected J → J ⊆ G i '' C i ∩ G j '' C j →
      G i u ∈ closure J → G i v ∈ closure J →
      (∀ k, k ≠ i → k ≠ j → Disjoint J (G k '' C k)) →
      (∀ z ∈ C i, 0 ≤ planeCross (v - u) (z - u)) →
        ∀ z ∈ C j, planeCross (v' - u') (z - u') ≤ 0
  /-- The top is where the second coordinate is one. -/
  top : ∀ i, ∀ u ∈ C i, u.2 ≤ 1 ∧ (G i u 3 = 1 ↔ u.2 = 1)
  /-- There the pieces grow with the arcs. -/
  grows : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, u.2 = 1 → v.2 = 1 → u.1 < v.1 → ∀ a ∈ 𝒜,
    (Fin.init (G i u) : Fin 3 → ℝ) ∈ a.1 → (Fin.init (G i v) : Fin 3 → ℝ) ∈ a.1 →
      a.2 (Fin.init (G i u)) < a.2 (Fin.init (G i v))

/-- Over a flow on a graph in the open top of the cube there is a model without boundary below
the top, made of oriented pieces. -/
theorem exists_loopModel {T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hT : T.faces.Finite) (hne : T.space.Nonempty) (hdim : ∀ s ∈ T.faces, s.card ≤ 2)
    (hval : ∀ x, {x} ∈ T.faces → 2 ≤ {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
      {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ≤ 3)
    (hcube : ∀ x ∈ T.space, ∀ i, |x i| < 1)
    {𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))} (h𝒜 : IsFlow T.space ∅ 0 𝒜) :
    ∃ (X : Set (Fin 4 → ℝ)) (ι : Type) (_ : Finite ι) (C : ι → Set (ℝ × ℝ))
      (G : ι → ℝ × ℝ → Fin 4 → ℝ),
      IsCompactPolyhedron X ∧ X.Nonempty ∧ X ⊆ Icc (-1) 1 ∧
      (∀ x ∈ X, (∀ i : Fin 3, |x i.castSucc| < 1) ∧ -1 < x 3) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - δ ≤ p 3 →
        (p ∈ X ↔ Fin.init p ∈ T.space)) ∧
      (∀ x ∈ X, x 3 < 1 → ∃ m ∈ closedModels, IsLocalModel X (Icc (-1) 1) m x) ∧
      (∀ A : Set (Fin 3 → ℝ), A ⊆ Icc (-1) 1 → PolyhedronCollapses A T.space →
        PolyhedronCollapses (Icc (-1 : Fin 4 → ℝ) 1) (X ∪ {p | p 3 = 1 ∧ Fin.init p ∈ A})) ∧
      IsOrientedPieces X 𝒜 C G := by
  classical
  obtain ⟨H₁, T', a, ha, hH₁, hH₁', hH₁c, hH₁o, hT', hT's, hdim', hval', hchain, hrest⟩ :=
    exists_looped_graph hT hne hdim hval hcube h𝒜
  have hH₁cont : Continuous H₁ := continuousOn_univ.1 hH₁.1
  have h𝒜' : IsFlow T'.space ∅ 0 (𝒜.image fun b => (H₁ '' b.1, b.2 ∘ H₁.symm)) := by
    have := h𝒜.image (empty_subset _) hH₁cont.continuousOn
      (fun x _ => H₁.symm_apply_apply x)
    rw [image_empty, ← hT's] at this
    exact this
  have hcube' : ∀ x ∈ T'.space, ∀ i, |x i| < 1 := by
    rw [hT's]
    rintro _ ⟨x, hx, rfl⟩
    exact (hH₁o x).2 (hcube x hx)
  obtain ⟨σ, ρ, c, S, g, H₂, hσ, hρ, hS, hg, hg1, hS1, hH₂, hH₂', hfix, hgraph, hdir⟩ :=
    exists_loopDiagram hT' hdim' hval' hcube' (fun k => (hchain k).1) hrest h𝒜'
      (Finset.mem_image_of_mem _ ha) fun k => (hchain k).2
  set K : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) := H₁.trans H₂.toEquiv with hK
  have hKPA : IsPiecewiseAffineOn K univ := hH₂.comp hH₁ (mapsTo_univ _ _)
  have hKPA' : IsPiecewiseAffineOn K.symm univ := hH₁'.comp hH₂' (mapsTo_univ _ _)
  have hKcube : ∀ x, K x ∈ Icc (-1 : Fin 3 → ℝ) 1 ↔ x ∈ Icc (-1 : Fin 3 → ℝ) 1 := fun x =>
    (apply_mem_cube_iff (H := H₂.toEquiv) hfix (H₁ x)).trans (hH₁c x)
  have hKopen : ∀ {x}, (∀ i, |K x i| < 1) → ∀ i, |x i| < 1 := fun {x} h =>
    (hH₁o x).1 (forall_abs_lt_of_apply (H := H₂.toEquiv) hfix h)
  have hgraph' : highGraph S g = K '' T.space := by
    rw [hgraph, hT's, image_image]
    rfl
  set 𝒜K := 𝒜.image fun b => (K '' b.1, b.2 ∘ K.symm) with h𝒜K
  have h𝒜K' : IsFlow (highGraph S g) ∅ 0 𝒜K := by
    have := h𝒜.image (empty_subset _) (continuousOn_univ.1 hKPA.1).continuousOn
      (fun x _ => K.symm_apply_apply x)
    rw [image_empty, ← hgraph'] at this
    exact this
  have hdirK : ∀ k : Fin 6, k ≠ 0 → ∀ e ∈ S,
      segment ℝ e.1.1.1 e.1.2.1 ⊆ segment ℝ (c k.castSucc) (c k.succ) →
      ∀ b ∈ 𝒜K, ∀ p ∈ liftedEdge e, ∀ p' ∈ liftedEdge e, graphPoint g p ∈ b.1 →
        graphPoint g p' ∈ b.1 → ∀ t : ℝ, 0 < t → p'.1 = p.1 + t • (c k.succ - c k.castSucc) →
          b.2 (graphPoint g p) < b.2 (graphPoint g p') := by
    intro k hk e he hek b hb p hp p' hp' hpb hpb' t ht hpp
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hb
    have himg : K '' b₀.1 = H₂ '' (H₁ '' b₀.1) := (image_image H₂ H₁ b₀.1).symm
    exact hdir k hk e he hek _ (Finset.mem_image_of_mem _ hb₀) p hp p' hp' (himg ▸ hpb)
      (himg ▸ hpb') t ht hpp
  obtain ⟨ι, hι, C, G, hC, hG, hGU, hGd, hseam, hGtop, hgrows⟩ :=
    hS.exists_loopPieces hg h𝒜K' hdirK
  set L := liftSpace K
  have hL : IsPLAut L := isPLAut_liftSpace hKPA hKPA'
  have hLi := init_liftSpace K
  have hLc : Continuous L := continuousOn_univ.1 hL.1.1
  set Y := heightShear g '' loopSpace c S with hY
  set X := L ⁻¹' Y with hX
  have hXimg : X = L.symm '' Y := (Equiv.image_symm_eq_preimage L Y).symm
  have hYsub : Y ⊆ heightShear g '' diagramSpace σ ρ S := image_mono hS.loopSpace_subset
  have hbd : ∀ x ∈ X, (∀ i : Fin 3, |x i.castSucc| < 1) ∧ 0 ≤ x 3 ∧ x 3 ≤ 1 := fun x hx => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hS.diagram.sheared_bounds hσ hρ hg1 hS1 (hYsub hx)
    rw [(hLi x).2] at h3 h4
    refine ⟨hKopen (x := Fin.init x) fun i => ?_, h3, h4⟩
    rw [← (hLi x).1]
    fin_cases i <;> simpa
  have hcube4 : ∀ y : Fin 4 → ℝ,
      y ∈ Icc (-1 : Fin 4 → ℝ) 1 ↔ Fin.init y ∈ Icc (-1 : Fin 3 → ℝ) 1 ∧ y 3 ∈ Icc (-1) 1 := by
    intro y
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, init_eq]
    simp
    grind
  have hLcube : L.symm '' Icc (-1 : Fin 4 → ℝ) 1 = Icc (-1 : Fin 4 → ℝ) 1 := by
    ext y
    rw [Equiv.image_symm_eq_preimage, mem_preimage, hcube4, hcube4 y, (hLi y).1, (hLi y).2,
      hKcube]
  have hnhds : ∀ x ∈ X, x 3 < 1 → Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 x := fun x hx hx3 => by
    obtain ⟨h1, h2, -⟩ := hbd x hx
    refine pi_Icc_mem_nhds ?_ ?_ <;> intro i <;> induction i using Fin.lastCases with
    | last =>
      simp only [Pi.neg_apply, Pi.one_apply]
      show _ < _
      linarith [show x (Fin.last 3) = x 3 from rfl]
    | cast i => simp only [Pi.neg_apply, Pi.one_apply]; linarith [abs_lt.1 (h1 i)]
  have hG4 : ∀ i u, L.symm (G i u) 3 = G i u 3 ∧
      K (Fin.init (L.symm (G i u))) = Fin.init (G i u) := fun i u => by
    constructor
    · rw [← (hLi (L.symm (G i u))).2, L.apply_symm_apply]
    · rw [← (hLi (L.symm (G i u))).1, L.apply_symm_apply]
  refine ⟨X, ι, hι, C, fun i => L.symm ∘ G i, ?_, ?_, fun x hx => ?_,
    fun x hx => ⟨(hbd x hx).1, by linarith [(hbd x hx).2.1]⟩,
    ⟨1 / 4, by norm_num, fun p hp hp3 => ?_⟩, fun x hx hx3 => ?_, fun A hA hcol => ?_,
    ⟨hC, fun i => ⟨?_, fun u hu v hv e => (hG i).2 hu hv (L.symm.injective e)⟩, ?_, ?_, ?_,
      fun i u hu => ?_, ?_⟩⟩
  · exact hXimg ▸ GluingSpines.isCompactPolyhedron_image (hS.isCompactPolyhedron hg)
      (hL.2.mono (subset_univ _))
  · refine ⟨L.symm (heightShear g 0), ?_⟩
    rw [hX, mem_preimage, L.apply_symm_apply]
    refine mem_image_of_mem _ (Or.inl ⟨?_, rfl, rfl⟩)
    have h0 : planePos (0 : Fin 4 → ℝ) = 0 := rfl
    exact h0 ▸ interior_subset (hS.shape.square_subset (by norm_num)).2
  · obtain ⟨h1, h2, h3⟩ := hbd x hx
    exact (hcube4 x).2 ⟨⟨fun i => (abs_lt.1 (h1 i)).1.le, fun i => (abs_lt.1 (h1 i)).2.le⟩,
      by linarith, h3⟩
  · -- near the top
    have hkey : L p ∈ Y ↔ L p ∈ heightShear g '' diagramSpace σ ρ S := by
      refine ⟨fun h => hYsub h, ?_⟩
      rintro ⟨y, hy, hyp⟩
      have hy3 : y 3 = p 3 := by
        have := congrFun hyp 3
        rw [(hLi p).2] at this
        simpa [heightShear_apply] using this
      refine ⟨y, ?_, hyp⟩
      rcases hy with ⟨-, -, -, h3⟩ | hy
      · linarith
      · exact Or.inr hy
    rw [hX, mem_preimage, hkey, mem_sheared_iff_of_lt (by rw [(hLi p).2]; linarith), (hLi p).1,
      (hLi p).2, hgraph', and_iff_right ((hcube4 p).1 hp).2.2]
    exact K.injective.mem_set_image
  · -- the chart at a point below the top
    set z := (heightShear g).symm (L x)
    have hz : z ∈ loopSpace c S := by
      obtain ⟨w, hw, hwx⟩ := (hx : L x ∈ Y)
      simpa [z, ← hwx] using hw
    have hz3 : z 3 < 1 := by
      simp only [z, heightShear_symm_apply, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
      rwa [(hLi x).2]
    obtain ⟨C', m, hm, hC', hgerm⟩ :=
      HasGermIn.comap (hL.trans (isPLAut_heightShear hg).symm) (hS.hasClosedGerm hz hz3)
        (X := X) (Eventually.of_forall fun y => by
          rw [hX, mem_preimage, Equiv.trans_apply, hY, Equiv.image_eq_preimage_symm,
            mem_preimage])
    exact ⟨m, hm, hC'.isLocalModel hgerm (hnhds x hx hx3)⟩
  · -- the collapse
    have hAc : IsCompactPolyhedron A := (isCompactPolyhedron_of_collapse hcol).1
    have hA' : K '' A ⊆ Icc (-1) 1 := image_subset_iff.2 fun x hxA => (hKcube x).2 (hA hxA)
    have hcol' : PolyhedronCollapses (K '' A) (highGraph S g) := by
      rw [hgraph']
      exact polyhedronCollapses_image (GluingSpines.isPLEmbeddingOn_of_injOn hAc
        (hKPA.mono (subset_univ _)) K.injective.injOn) subset_rfl hcol
    have := polyhedronCollapses_image (GluingSpines.isPLEmbeddingOn_of_injOn
      (isCompactPolyhedron_Icc _ _) (hL.2.mono (subset_univ _)) L.symm.injective.injOn)
      subset_rfl (hS.polyhedronCollapses_cube hσ hρ hg hg1 hS1 hA' hcol')
    rw [hLcube, image_union, ← hXimg] at this
    rwa [show {p : Fin 4 → ℝ | p 3 = 1 ∧ Fin.init p ∈ A} =
        L.symm '' {p | p 3 = 1 ∧ Fin.init p ∈ K '' A} from Set.ext fun p => by
      rw [Equiv.image_symm_eq_preimage, mem_preimage, mem_ofPred_eq, mem_ofPred_eq, (hLi p).1,
        (hLi p).2, K.injective.mem_set_image]]
  · exact hL.2.comp (hG i).1 (mapsTo_univ _ _)
  · simp only [image_comp, ← image_iUnion, hGU, hXimg, hY]
  · intro i j hij
    rw [image_comp, image_comp]
    exact disjoint_image_of_injective L.symm.injective (hGd i j hij)
  · intro i j hij u hu v hv u' hu' v' hv' e e' huv J hJ hJsub hJu hJv hJk hside
    have hback : ∀ k, L '' ((L.symm ∘ G k) '' C k) = G k '' C k := fun k => by
      rw [image_comp, Equiv.image_symm_image]
    refine hseam i j hij u hu v hv u' hu' v' hv' (L.symm.injective e) (L.symm.injective e') huv
      (L '' J) (hJ.image L hLc.continuousOn) ?_ ?_ ?_ (fun k hki hkj => ?_) hside
    · rw [← hback i, ← hback j, ← image_inter L.injective]
      exact image_mono hJsub
    · simpa using (image_closure_subset_closure_image hLc) (mem_image_of_mem L hJu)
    · simpa using (image_closure_subset_closure_image hLc) (mem_image_of_mem L hJv)
    · rw [← hback k]
      exact disjoint_image_of_injective L.injective (hJk k hki hkj)
  · show u.2 ≤ 1 ∧ (L.symm (G i u) 3 = 1 ↔ u.2 = 1)
    rw [(hG4 i u).1]
    exact hGtop i u hu
  · intro i u hu v hv hu2 hv2 huv b hb hub hvb
    have := hgrows i u hu v hv hu2 hv2 huv _ (Finset.mem_image_of_mem _ hb)
      ((hG4 i u).2 ▸ mem_image_of_mem K hub) ((hG4 i v).2 ▸ mem_image_of_mem K hvb)
    simpa only [comp_apply, ← (hG4 i u).2, ← (hG4 i v).2, K.symm_apply_apply] using this

end HandleCalculus.Shadow
