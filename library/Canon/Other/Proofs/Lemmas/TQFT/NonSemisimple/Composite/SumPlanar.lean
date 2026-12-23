import Canon.Other.Proofs.Lemmas.Manifold.Relative.PathValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# Two planar cobordisms side by side are planar

Two decorated cobordisms that lie planar in disjoint regions of space lie planar side by side in
the union of the regions: a path in the complement of their graphs stays in one of the two parts.

## Main results

* `Canon.DecoratedCobordism.IsPlanarIn.disjointSum`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T S' T' : DecoratedSurface r}
  {M : DecoratedCobordism S T} {N : DecoratedCobordism S' T'}
  {D D' : Set (EuclideanSpace ℝ (Fin 3))} {f : M.Carrier → EuclideanSpace ℝ (Fin 3)}
  {g : N.Carrier → EuclideanSpace ℝ (Fin 3)}

/-- The differential of a map out of a disjoint union on the first part. -/
theorem differential_sumElim_inl {f : M.Carrier → EuclideanSpace ℝ (Fin 3)}
    {g : N.Carrier → EuclideanSpace ℝ (Fin 3)}
    (hf : MDifferentiable (collarModel 2) (𝓡 3) f) (hg : MDifferentiable (collarModel 2) (𝓡 3) g)
    (x : M.Carrier) (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (𝓡 3) (Sum.elim f g) (Sum.inl x : M.Carrier ⊕ N.Carrier) v =
      differential (collarModel 2) (𝓡 3) f x v := by
  have h := mfderiv_comp x (mdifferentiable_sumElim hf hg (Sum.inl x))
    (mdifferentiableAt_inl (I := collarModel 2) (M' := N.Carrier) x)
  rw [Sum.elim_comp_inl, mfderiv_sumInl (q := x) (p := Sum.inl x)] at h
  exact (DFunLike.congr_fun h v).symm

/-- The differential of a map out of a disjoint union on the second part. -/
theorem differential_sumElim_inr {f : M.Carrier → EuclideanSpace ℝ (Fin 3)}
    {g : N.Carrier → EuclideanSpace ℝ (Fin 3)}
    (hf : MDifferentiable (collarModel 2) (𝓡 3) f) (hg : MDifferentiable (collarModel 2) (𝓡 3) g)
    (x : N.Carrier) (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (𝓡 3) (Sum.elim f g) (Sum.inr x : M.Carrier ⊕ N.Carrier) v =
      differential (collarModel 2) (𝓡 3) g x v := by
  have h := mfderiv_comp x (mdifferentiable_sumElim hf hg (Sum.inr x))
    (mdifferentiableAt_inr (I := collarModel 2) (M := M.Carrier) x)
  rw [Sum.elim_comp_inr, mfderiv_sumInr (q' := x)] at h
  exact (DFunLike.congr_fun h v).symm

/-- Two cobordisms planar in disjoint regions are planar side by side in the union. -/
theorem IsPlanarIn.disjointSum (hM : M.IsPlanarIn D f) (hN : N.IsPlanarIn D' g)
    (hd : Disjoint D D') : (M.disjointSum N).IsPlanarIn (D ∪ D') (Sum.elim f g) := by
  obtain ⟨hf, hfi, hfd, hfo, hfr, hfim, hfb, hfz⟩ := hM
  obtain ⟨hg, hgi, hgd, hgo, hgr, hgim, hgb, hgz⟩ := hN
  have hf' := hf.mdifferentiable (by simp)
  have hg' := hg.mdifferentiable (by simp)
  have hne : ∀ x y, f x ≠ g y := fun x y e ↦
    hd.ne_of_mem (hfr.subset ⟨x, rfl⟩) (hgr.subset ⟨y, rfl⟩) e
  refine ⟨hf.sumElim hg, hfi.sumElim hgi hne, ?_,
    hfo.sumElim hgo hf' hg', ?_, fun x hx ↦ ?_, fun e t ht ↦ ?_,
    fun p q γ hp hq hγ ↦ ?_⟩
  · rintro (x | x) v w e
    · exact hfd x ((differential_sumElim_inl hf' hg' x v).symm.trans
        (e.trans (differential_sumElim_inl hf' hg' x w)))
    · exact hgd x ((differential_sumElim_inr hf' hg' x v).symm.trans
        (e.trans (differential_sumElim_inr hf' hg' x w)))
  · exact (Sum.elim_range f g).trans (by rw [hfr, hgr])
  · rcases (M.graph.image_disjointSum N.graph).subset hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    exacts [hfim y hy, hgim y hy]
  · rcases M.graph.strand_cases N.graph e with ⟨e₁, -, hb, hdo, -⟩ | ⟨e₂, -, hb, hdo, -⟩
    · have ht₁ : t ∈ M.graph.domain e₁ := hdo ▸ ht
      obtain ⟨a, ha, he⟩ := hfb e₁ t ht₁
      refine ⟨a, ha, ?_⟩
      have hv := M.graph.velocity_of_band N.graph hb hdo ht₁
      have hc : (M.sumGraph N).curve e t = Sum.inl (M.graph.curve e₁ t) :=
        congrFun (M.graph.curve_of_band N.graph hb) t
      have hbd : ((M.sumGraph N).band e t).2 = (M.graph.band e₁ t).2 := by
        refine (congrArg (fun z : TangentBundle (collarModel 2) (M.Carrier ⊕ N.Carrier) ↦
          (z.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
            ((congrFun hb t).trans (M.graph.band_map _ _ _ e₁ t))).trans ?_
        show mfderiv _ _ Sum.inl _ _ = _
        rw [mfderiv_sumInl (q := (M.graph.band e₁ t).proj)
          (p := Sum.inl (M.graph.band e₁ t).proj)]
        rfl
      show differential (collarModel 2) (𝓡 3) (Sum.elim f g) ((M.sumGraph N).curve e t)
          ((M.sumGraph N).band e t).2 = a • planeFraming (differential (collarModel 2) (𝓡 3)
            (Sum.elim f g) ((M.sumGraph N).curve e t) ((M.sumGraph N).velocity e t))
      rw [mfderiv_sumInl (q := M.graph.curve e₁ t) (p := Sum.inl (M.graph.curve e₁ t))] at hv
      rw [hc, hbd]
      refine (differential_sumElim_inl hf' hg' _ _).trans (he.trans ?_)
      refine congrArg (fun v ↦ a • planeFraming v) ?_
      exact ((congrArg (differential (collarModel 2) (𝓡 3) (Sum.elim f g) _) hv).trans
        (differential_sumElim_inl hf' hg' _ _)).symm
    · have ht₁ : t ∈ N.graph.domain e₂ := hdo ▸ ht
      obtain ⟨a, ha, he⟩ := hgb e₂ t ht₁
      refine ⟨a, ha, ?_⟩
      have hv := M.graph.velocity_of_band_inr N.graph hb hdo ht₁
      have hc : (M.sumGraph N).curve e t = Sum.inr (N.graph.curve e₂ t) :=
        congrFun (M.graph.curve_of_band_inr N.graph hb) t
      have hbd : ((M.sumGraph N).band e t).2 = (N.graph.band e₂ t).2 := by
        refine (congrArg (fun z : TangentBundle (collarModel 2) (M.Carrier ⊕ N.Carrier) ↦
          (z.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
            ((congrFun hb t).trans (N.graph.band_map _ _ _ e₂ t))).trans ?_
        show mfderiv _ _ Sum.inr _ _ = _
        rw [mfderiv_sumInr (q' := (N.graph.band e₂ t).proj)]
        rfl
      show differential (collarModel 2) (𝓡 3) (Sum.elim f g) ((M.sumGraph N).curve e t)
          ((M.sumGraph N).band e t).2 = a • planeFraming (differential (collarModel 2) (𝓡 3)
            (Sum.elim f g) ((M.sumGraph N).curve e t) ((M.sumGraph N).velocity e t))
      rw [mfderiv_sumInr (q' := N.graph.curve e₂ t)] at hv
      rw [hc, hbd]
      refine (differential_sumElim_inr hf' hg' _ _).trans (he.trans ?_)
      refine congrArg (fun v ↦ a • planeFraming v) ?_
      exact ((congrArg (differential (collarModel 2) (𝓡 3) (Sum.elim f g) _) hv).trans
        (differential_sumElim_inr hf' hg' _ _)).symm
  · -- the path stays in one part
    have hc : Continuous fun t ↦ ((γ t).1 : M.Carrier ⊕ N.Carrier) :=
      continuous_subtype_val.comp γ.continuous
    let C := M.complementSplit N
    rcases hC : C p with a | a <;> rcases hC' : C q with b | b
    all_goals
      have hclop : IsClopen {s : unitInterval | (C (γ s)).isLeft} :=
        (Set.ext fun s ↦ ⟨fun h ↦ (Sum.isLeft_iff.1 h).imp fun z hz ↦ hz.symm,
            fun ⟨z, hz⟩ ↦ Sum.isLeft_iff.2 ⟨z, hz.symm⟩⟩ :
            {s : unitInterval | (C (γ s)).isLeft} = C ∘ γ ⁻¹' range Sum.inl) ▸
          isClopen_range_inl.preimage (C.continuous.comp γ.continuous)
    · have hall := hclop.eq_univ ⟨0, by simp [hC, C]⟩
      have h : ∀ s, ∃ z, C (γ s) = Sum.inl z := fun s ↦
        Sum.isLeft_iff.1 (hall.ge (mem_univ s))
      choose z hz using h
      let δ : Path a b :=
        { toFun := z
          continuous_toFun := by
            refine (IsEmbedding.inl (Y := N.Complement)).continuous_iff.2 ?_
            exact (C.continuous.comp γ.continuous).congr hz
          source' := Sum.inl_injective ((hz 0).symm.trans ((congrArg C γ.source).trans hC))
          target' := Sum.inl_injective ((hz 1).symm.trans ((congrArg C γ.target).trans hC')) }
      have hval : ∀ s, (γ s).1 = Sum.inl (z s).1 := fun s ↦ by
        have := M.map_complementSplit N (γ s)
        rw [show M.complementSplit N (γ s) = Sum.inl (z s) from hz s] at this
        exact this.symm
      have ha : a.1 ∈ M.basePoints := (M.inl_mem_sumBase N).1 (by
        rw [← show z 0 = a from δ.source, ← hval 0, γ.source]; exact hp)
      have hb : b.1 ∈ M.basePoints := (M.inl_mem_sumBase N).1 (by
        rw [← show z 1 = b from δ.target, ← hval 1, γ.target]; exact hq)
      have h0 := hfz a b δ ha hb fun s ↦ by
        have := hγ s
        rwa [hval s] at this
      rw [← M.map_complementInl_sumClass N] at h0
      refine Eq.trans ?_ h0
      refine Eq.trans ?_ (RelativeCohomologyOne.pathValue_map _ _ δ ha hb _).symm
      refine RelativeCohomologyOne.pathValue_congr_apply (X := (M.disjointSum N).Complement) γ
        (δ.map (M.complementInl N).continuous) hp hq _ _ (fun s ↦ ?_) (M.disjointSum N).omega
      exact Subtype.ext (hval s)
    · have hall := hclop.eq_univ ⟨0, by simp [hC, C]⟩
      simpa [hC', C] using hall.ge (mem_univ 1)
    · have hall := hclop.eq_univ ⟨1, by simp [hC', C]⟩
      simpa [hC, C] using hall.ge (mem_univ 0)
    · have hnone : {s : unitInterval | (C (γ s)).isLeft} = ∅ :=
        (isClopen_iff.1 hclop).resolve_right fun h ↦ by
          simpa [hC, C] using h.ge (mem_univ 0)
      have h : ∀ s, ∃ z, C (γ s) = Sum.inr z := fun s ↦ Sum.isRight_iff.1 (by
        have : s ∉ {s : unitInterval | (C (γ s)).isLeft} := hnone ▸ notMem_empty s
        simpa using this)
      choose z hz using h
      let δ : Path a b :=
        { toFun := z
          continuous_toFun := by
            refine (IsEmbedding.inr (X := M.Complement)).continuous_iff.2 ?_
            exact (C.continuous.comp γ.continuous).congr hz
          source' := Sum.inr_injective ((hz 0).symm.trans ((congrArg C γ.source).trans hC))
          target' := Sum.inr_injective ((hz 1).symm.trans ((congrArg C γ.target).trans hC')) }
      have hval : ∀ s, (γ s).1 = Sum.inr (z s).1 := fun s ↦ by
        have := M.map_complementSplit N (γ s)
        rw [show M.complementSplit N (γ s) = Sum.inr (z s) from hz s] at this
        exact this.symm
      have ha : a.1 ∈ N.basePoints := (M.inr_mem_sumBase N).1 (by
        rw [← show z 0 = a from δ.source, ← hval 0, γ.source]; exact hp)
      have hb : b.1 ∈ N.basePoints := (M.inr_mem_sumBase N).1 (by
        rw [← show z 1 = b from δ.target, ← hval 1, γ.target]; exact hq)
      have h0 := hgz a b δ ha hb fun s ↦ by
        have := hγ s
        rwa [hval s] at this
      rw [← M.map_complementInr_sumClass N] at h0
      refine Eq.trans ?_ h0
      refine Eq.trans ?_ (RelativeCohomologyOne.pathValue_map _ _ δ ha hb _).symm
      refine RelativeCohomologyOne.pathValue_congr_apply (X := (M.disjointSum N).Complement) γ
        (δ.map (M.complementInr N).continuous) hp hq _ _ (fun s ↦ ?_) (M.disjointSum N).omega
      exact Subtype.ext (hval s)

end Canon.DecoratedCobordism

end
