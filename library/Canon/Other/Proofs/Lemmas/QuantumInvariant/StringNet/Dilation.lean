import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.EmbeddedSquare
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StarMap
import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph

/-!
# Shrinking the disc at a vertex

The disc at a vertex of a coloured graph may be replaced by a concentric one as small as wished,
so by one that avoids a given closed set not containing the vertex.
-/

open CategoryTheory MonoidalCategory Set Metric Filter Topology

noncomputable section

namespace Canon.StringNet

universe s v u

variable {S : Type s} [TopologicalSpace S] {o : SurfaceOrientation S} {U : Set S}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {B : BoundaryValue S C}

/-- The dilation by `ε` about the point `c` of the plane. -/
def dilation (c : ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  c + (ε : ℂ) * (z - c)

/-- A dilation about the place of a single vertex keeps the square in itself. -/
theorem dilation_mem_unitSquare (n : ℕ) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ unitSquare) : dilation (SlicedNet.eventPoint 0 0 0 n) ε z ∈ unitSquare := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rw [eventPoint_single]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [dilation] <;> nlinarith [hε.1, hε.2]

/-- A dilation by a positive factor keeps the open square in itself. -/
theorem dilation_mem_openUnitSquare (n : ℕ) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ openUnitSquare) : dilation (SlicedNet.eventPoint 0 0 0 n) ε z ∈ openUnitSquare := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rw [eventPoint_single]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [dilation] <;> nlinarith [hε.1, hε.2]

/-- The open square is in the square. -/
theorem openUnitSquare_subset_unitSquare : openUnitSquare ⊆ unitSquare := fun _ hz =>
  ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

omit [MonoidalCategory C] [Category.{v} C] [RightRigidCategory C] in
/-- The points of a segment between two points of the square lie in the square. -/
theorem path_mem_unitSquare {s : SlicedNet.Segment C} (hs : s.start ∈ unitSquare)
    (hf : s.finish ∈ unitSquare) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : s.path t ∈ unitSquare := by
  have h : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc 0 1
  constructor
  · show (s.path t).re ∈ Icc (0 : ℝ) 1
    have := h hs.1 hf.1 (a := 1 - t) (b := t) (sub_nonneg.2 ht.2) ht.1 (by ring)
    simpa [SlicedNet.Segment.path] using this
  · show (s.path t).im ∈ Icc (0 : ℝ) 1
    have := h hs.2 hf.2 (a := 1 - t) (b := t) (sub_nonneg.2 ht.2) ht.1 (by ring)
    simpa [SlicedNet.Segment.path] using this

/-- The bottom points of a picture lie in the square. -/
theorem bottomPoint_mem_unitSquare {n i : ℕ} (hi : i < n) :
    SlicedNet.bottomPoint n i ∈ unitSquare := by
  have h0 : (0 : ℝ) < n + 1 := by positivity
  have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  refine ⟨⟨?_, ?_⟩, by simp [SlicedNet.bottomPoint], by simp [SlicedNet.bottomPoint]⟩
  · show 0 ≤ SlicedNet.abscissa n i
    unfold SlicedNet.abscissa
    positivity
  · show SlicedNet.abscissa n i ≤ 1
    rw [SlicedNet.abscissa, div_le_one h0]
    linarith

omit [TopologicalSpace S] in
/-- A graph presented by the picture of a single vertex is presented by it in every smaller
concentric disc. -/
theorem GraphData.presents_vertex_dilation {G : GraphData B} {h : ℂ → S} {L : List (TangleEnd C)}
    {φ : 𝟙_ C ⟶ endsObject id L} (hh : InjOn h unitSquare)
    (hp : G.Presents h (.vertex [] [] .empty L φ)) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    G.Presents (h ∘ dilation (SlicedNet.eventPoint 0 0 0 L.length) ε)
      (.vertex [] [] .empty L φ) := by
  set c := SlicedNet.eventPoint 0 0 0 L.length with hc
  have hcm : c ∈ unitSquare := by
    rw [hc, eventPoint_single]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hfix : dilation c ε c = c := by simp [dilation]
  have hout : ∀ i : Fin L.length, SlicedNet.outgoing [] [] L i =
      SlicedNet.endSegment c (SlicedNet.bottomPoint L.length i) (L.get i) := by
    intro i
    simp [SlicedNet.outgoing, hc]
  -- a dilated segment is the part of the segment next to the vertex
  let θ : Bool → ℝ → ℝ := fun b t => cond b (t * ε) (1 - (1 - t) * ε)
  have hθ : ∀ (b : Bool) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → θ b t ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _) t ⟨h1, h2⟩ <;> constructor <;> simp only [θ, cond_true, cond_false] <;>
      nlinarith [hε.1, hε.2]
  have hseg : ∀ (i : Fin L.length) (t : ℝ), dilation c ε ((SlicedNet.outgoing [] [] L i).path t) =
      (SlicedNet.outgoing [] [] L i).path (θ (L.get i).2 t) := by
    intro i t
    rw [hout]
    cases hb : (L.get i).2 <;>
      simp only [SlicedNet.endSegment, hb, cond_false, cond_true, SlicedNet.Segment.path,
        dilation, θ] <;> push_cast <;> ring
  have run : ∀ (i : Fin L.length) e ψ, G.RunsAlong h (SlicedNet.outgoing [] [] L i) e ψ →
      G.RunsAlong (h ∘ dilation c ε) (SlicedNet.outgoing [] [] L i) e (ψ ∘ θ (L.get i).2) := by
    intro i e ψ ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2.comp ?_ fun t ht => hθ _ ht, h3.comp ?_ fun t ht => hθ _ ht,
      h4.comp fun t ht => hθ _ ht, fun t ht => ?_⟩
    · intro a _ b _ hab
      cases (L.get i).2 <;> simp only [θ, cond_true, cond_false] <;> nlinarith [hε.1]
    · cases (L.get i).2 <;> simp only [θ, cond_true, cond_false] <;> fun_prop
    · rw [Function.comp_apply, Function.comp_apply, hseg, h5 _ (hθ _ ht)]
  refine ⟨fun s hs => ?_, fun e t ht hmem => ?_, fun w hw => ?_, fun v hv => ?_⟩
  · simp only [SlicedNet.segments, SlicedNet.passing, List.mapIdx_nil, List.map_nil,
      List.nil_append, List.mem_ofFn] at hs
    obtain ⟨i, rfl⟩ := hs
    obtain ⟨e, ψ, hψ⟩ := hp.segment _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))
    exact ⟨e, _, run i e ψ hψ⟩
  · obtain ⟨z, hz, hze⟩ := hmem
    have hz' := dilation_mem_unitSquare L.length (Ioc_subset_Icc_self hε) hz
    obtain ⟨s, hs, u, hu, hsu⟩ := hp.edge_mem e t ht ⟨_, hz', hze⟩
    simp only [SlicedNet.segments, SlicedNet.passing, List.mapIdx_nil, List.map_nil,
      List.nil_append, List.mem_ofFn] at hs
    obtain ⟨i, rfl⟩ := hs
    refine ⟨_, List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩), ?_⟩
    have hbi := bottomPoint_mem_unitSquare i.isLt
    have hmemseg : (SlicedNet.outgoing [] [] L i).path u ∈ unitSquare := by
      refine path_mem_unitSquare ?_ ?_ hu <;> rw [hout] <;>
        cases hb : (L.get i).2 <;> simp only [SlicedNet.endSegment, hb, cond_true, cond_false] <;>
        assumption
    have heq : dilation c ε z = (SlicedNet.outgoing [] [] L i).path u :=
      hh hz' hmemseg (hze.trans hsu)
    have him := congrArg Complex.im heq
    cases hb : (L.get i).2 with
    | true =>
      refine ⟨u / ε, ⟨div_nonneg hu.1 hε.1.le, ?_⟩, ?_⟩
      · rw [div_le_one hε.1]
        simp only [hout, SlicedNet.endSegment, hb, cond_true] at him
        simp [SlicedNet.Segment.path, dilation, hc, eventPoint_single,
          SlicedNet.bottomPoint] at him
        nlinarith [mul_nonneg hε.1.le hz.2.1]
      · rw [Function.comp_apply, hseg, hb]
        simp only [θ, cond_true, div_mul_cancel₀ u hε.1.ne']
        exact hsu
    | false =>
      refine ⟨1 - (1 - u) / ε, ⟨?_, sub_le_self _ (div_nonneg (sub_nonneg.2 hu.2) hε.1.le)⟩, ?_⟩
      · rw [sub_nonneg, div_le_one hε.1]
        simp only [hout, SlicedNet.endSegment, hb, cond_false] at him
        simp [SlicedNet.Segment.path, dilation, hc, eventPoint_single,
          SlicedNet.bottomPoint] at him
        nlinarith [mul_nonneg hε.1.le hz.2.1]
      · rw [Function.comp_apply, hseg, hb]
        simp only [θ, cond_false, sub_sub_cancel, div_mul_cancel₀ (1 - u) hε.1.ne']
        exact hsu
  · simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton] at hw
    subst hw
    obtain ⟨v, hv, he, hcol, hsegs⟩ := hp.vertex
      ⟨c, L, φ, SlicedNet.outgoing [] [] L⟩ (by simp [SlicedNet.vertices, hc])
    refine ⟨v, ?_, he, hcol, fun i => ?_⟩
    · show G.vertex v = h (dilation c ε c)
      rw [hfix, hv]
    · obtain ⟨a, ψ, ha, hψ, hend⟩ := hsegs i
      refine ⟨a, _, ha, run i a.1 ψ hψ, ?_⟩
      have hget : G.ends v = L := he
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
      have hb : (L.get i).2 = (G.halfEdges v)[i.1].2 := by
        simp [← List.getElem_of_eq hget (by simpa using hi), GraphData.ends]
      rw [hb]
      cases hd : (G.halfEdges v)[i.1].2 <;> simp [hd, θ] at hend ⊢ <;> exact hend
  · obtain ⟨z, hz, hze⟩ := hv
    have hz' := dilation_mem_unitSquare L.length (Ioc_subset_Icc_self hε) hz
    obtain ⟨w, hw, hvw⟩ := hp.vertex_mem v ⟨_, hz', hze⟩
    simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton] at hw
    subst hw
    refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
    show G.vertex v = h (dilation c ε c)
    rw [hfix, hvw]
    rfl

/-- Around each vertex of a coloured graph there are arbitrarily small discs presenting that
vertex alone. -/
theorem ColouredGraph.exists_star_avoiding (G : ColouredGraph o U B) (v : Fin G.numVertices)
    {K : Set S} (hK : IsClosed K) (hv : G.vertex v ∉ K) :
    ∃ h : ℂ → S, IsEmbeddedSquare o (U \ range B.point) h ∧
      G.vertex v ∈ h '' unitSquare ∧ Disjoint (h '' unitSquare) K ∧
      G.Presents h (.vertex [] [] .empty (G.ends v) (G.vertexColour v)) := by
  obtain ⟨h, hh, hvm, hp⟩ := G.star v
  set c := SlicedNet.eventPoint 0 0 0 (G.ends v).length with hc
  have hcm : c ∈ openUnitSquare := by
    rw [hc, eventPoint_single]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hv' : h c = G.vertex v := by
    obtain ⟨w, hw, hvw⟩ := hp.vertex_mem v hvm
    simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton] at hw
    subst hw
    exact hvw.symm
  have hnhds : h ⁻¹' Kᶜ ∈ 𝓝[unitSquare] c :=
    (hh.continuousOn c
      ⟨Ioo_subset_Icc_self hcm.1, Ioo_subset_Icc_self hcm.2⟩).preimage_mem_nhdsWithin
      (hK.isOpen_compl.mem_nhds (hv' ▸ hv))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  set ε := min 1 (δ / 4)
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hd : MapsTo (dilation c ε) unitSquare unitSquare := fun z hz =>
    dilation_mem_unitSquare _ (Ioc_subset_Icc_self hε) hz
  refine ⟨h ∘ dilation c ε, ⟨hh.isEmbedding_comp (by unfold dilation; fun_prop)
    (fun z _ w _ e => ?_) hd, fun z hz => hh.mapsTo (hd hz), fun z hz => ?_⟩, ⟨c,
      ⟨Ioo_subset_Icc_self hcm.1, Ioo_subset_Icc_self hcm.2⟩, by simp [dilation, hv']⟩, ?_,
    GraphData.presents_vertex_dilation hh.injOn hp hε⟩
  · simpa [dilation, hε.1.ne'] using e
  · have hz' := dilation_mem_openUnitSquare (G.ends v).length hε hz
    refine SurfaceOrientation.IsPositiveAt.comp (hh.positive _ hz') ?_
      (by unfold dilation; fun_prop)
      ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz')
      (hh.continuousOn.mono openUnitSquare_subset_unitSquare)
      (hh.injOn.mono openUnitSquare_subset_unitSquare)
    exact (isPlaneOrientationPreservingAt_affine (a := (ε : ℂ))
      (Complex.ofReal_ne_zero.2 hε.1.ne') (c - ε * c) z).congr
        (Eventually.of_forall fun w => by simp only [dilation]; ring)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩
    refine hball ⟨?_, hd hz⟩
    rw [mem_ball, dilation, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.1.le]
    have h2 : ‖z - c‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hc, eventPoint_single]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
      simp only [Complex.sub_re, Complex.sub_im]
      linarith [
        abs_le.2 ⟨show -(1 : ℝ) ≤ z.re - 1 / 2 by linarith, show z.re - 1 / 2 ≤ 1 by linarith⟩,
        abs_le.2 ⟨show -(1 : ℝ) ≤ z.im - 1 / 4 by linarith, show z.im - 1 / 4 ≤ 1 by linarith⟩]
    calc ε * ‖z - c‖ ≤ δ / 4 * 2 :=
          mul_le_mul (min_le_right _ _) h2 (norm_nonneg _) (by positivity)
      _ < δ := by linarith

end Canon.StringNet
