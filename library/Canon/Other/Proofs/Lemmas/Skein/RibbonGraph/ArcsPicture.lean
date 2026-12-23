import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.FramedCurve
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# Pictures of framed arcs

A picture made of finitely many smooth framed arcs, with one framing vector at each point, keeps
this property under injective smooth maps. Pictures of graphs are of this kind, a closed strand
being one arc over a period.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonPicture

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A finite family of smooth arcs with one framing vector at each point gives a picture of arcs. -/
theorem isOfArcs_of_finite {ι : Type*} [Finite ι] {P : RibbonPicture κ Coupon I M}
    {b : ι → ℝ → TangentBundle I M} {x : ι → κ}
    (hb : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (b i) (Icc 0 1))
    (hone : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (b i s).proj = (b j t).proj → b i s = b j t)
    (hP : P.ribbons = ⋃ i, strandRibbon (b i) (Icc 0 1) (x i)) : P.IsOfArcs := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, b ∘ e.symm, x ∘ e.symm, fun i => hb _, fun i j => hone _ _, hP.trans ?_⟩
  exact (e.symm.surjective.iUnion_comp fun i => strandRibbon (b i) (Icc 0 1) (x i)).symm

/-- A picture without ribbons is one of arcs. -/
theorem isOfArcs_of_ribbons_eq_empty {P : RibbonPicture κ Coupon I M} (h : P.ribbons = ∅) :
    P.IsOfArcs :=
  isOfArcs_of_finite (ι := Empty) (b := Empty.elim) (x := Empty.elim) (fun i => i.elim)
    (fun i => i.elim) (h.trans (iUnion_of_empty _).symm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

omit [IsManifold J ∞ N] in
/-- The image of what a band puts into a picture. -/
lemma image_strandRibbon {f : M → N} (hf : ContMDiff I J ∞ f) {b : ℝ → TangentBundle I M}
    (hb : ContMDiffOn 𝓘(ℝ) I.tangent ∞ b (Icc 0 1)) (k : κ) :
    (fun d : RibbonPoint κ I M =>
        (tangentMap I J f d.framed, tangentMap I J f d.direction, d.colour)) ''
      strandRibbon b (Icc 0 1) k = strandRibbon (tangentMap I J f ∘ b) (Icc 0 1) k := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (tangentMap I J f (b t), tangentMap I J f ⟨(b t).proj,
          r • (mfderivWithin 𝓘(ℝ) I (fun u => (b u).proj) (Icc 0 1) t (1 : ℝ) : E)⟩, k) =
        (((tangentMap I J f ∘ b) t, ⟨((tangentMap I J f ∘ b) t).proj,
          r • (mfderivWithin 𝓘(ℝ) J (fun u => ((tangentMap I J f ∘ b) u).proj) (Icc 0 1) t
            (1 : ℝ) : E')⟩, k) : RibbonPoint κ J N) := fun t ht r => by
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    show mfderiv I J f (b t).proj _ = _
    rw [map_smul]
    refine congrArg (r • ·) (EmbeddedRibbonGraph.mfderivWithin_comp_curve
      (hf.mdifferentiable (by simp))
      ((((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp_contMDiffOn hb)
        t ht).mdifferentiableWithinAt (by simp)) (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Icc zero_lt_one t ht))).symm
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, ht, r, hr, rfl⟩, rfl⟩
    exact ⟨t, ht, r, hr, key t ht r⟩
  · rintro _ ⟨t, ht, r, hr, rfl⟩
    exact ⟨_, ⟨t, ht, r, hr, rfl⟩, key t ht r⟩

/-- An injective smooth map takes pictures of arcs to such. -/
theorem IsOfArcs.map {P : RibbonPicture κ Coupon I M} (h : P.IsOfArcs) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) :
    (P.map f : RibbonPicture κ Coupon J N).IsOfArcs := by
  obtain ⟨n, b, x, hb, hone, hP⟩ := h
  refine ⟨n, fun i => tangentMap I J f ∘ b i, x,
    fun i => (hf.contMDiff_tangentMap le_rfl).comp_contMDiffOn (hb i),
    fun i j s hs t ht e => congrArg (tangentMap I J f) (hone i j s hs t ht (hinj e)), ?_⟩
  show _ '' P.ribbons = _
  rw [hP, image_iUnion]
  exact iUnion_congr fun i => image_strandRibbon hf (hb i) (x i)

/-- The picture of a graph is a picture of arcs. -/
theorem isOfArcs_ofGraph (T : EmbeddedRibbonGraph κ Coupon I M) : (ofGraph T).IsOfArcs := by
  refine isOfArcs_of_finite (ι := T.Strand) (b := T.band) (x := T.strandColour) ?_ ?_ ?_
  · rintro (i | i)
    exacts [(T.isFramedLinkBand.smooth i).contMDiffOn, T.smooth_edge i]
  · rintro (i | i) (j | j) s hs t ht e
    · obtain ⟨rfl, m, rfl⟩ := T.isFramedLinkBand.injective i j s t e
      have := ((T.isFramedLinkBand.periodic i).int_mul m s).symm
      rwa [mul_one] at this
    · exact absurd e (T.loop_ne_edge i j s t ht)
    · exact absurd e.symm (T.loop_ne_edge j i t s hs)
    · cases T.injOn_edge (x₁ := (i, s)) hs (x₂ := (j, t)) ht e
      rfl
  · rw [ribbons_ofGraph]
    refine iUnion_congr fun a => ?_
    rcases a with i | i
    exacts [framedPoints_univ (c := T.loopColour i) ⟨T.contMDiffOn_band (Sum.inl i),
      fun t _ => T.linearIndependent_band (Sum.inl i) (mem_univ t)⟩
      (T.isFramedLinkBand.periodic i), rfl]

end Canon.Skein.RibbonPicture

end
