import Canon.Other.Proofs.Lemmas.Skein.MarkedArcCount
import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Coordinates
import Canon.Other.Proofs.Lemmas.Skein.PlaneLoops
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.Embedded
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcValue
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Vertical
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.GeneralPosition

/-!
# One arc in a free column

Moving tangles over the half plane into a free column is linear on the stated skein algebra of the
half plane. Over the half plane a tangle with one arc, its ends at distinct points, is a combination
of upright arcs, as every loop without double points bounds a disc there. So in a free column such
a tangle changes a class only by a factor, which is zero if its two signs agree.

## Main results

* `Canon.Skein.IsFreeColumn.exists_linearMap_insert`
* `Canon.Skein.IsFreeColumn.exists_smul_insert`
* `Canon.Skein.exists_isFreeColumn`
* `Canon.Skein.StatedSkeinAlgebra.exists_smul_of_arc_in_column_chart`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Skein

open BigonSkeinAlgebra (capValue)

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- The open half plane is a plane. -/
private lemma exists_plane_isEmbedding :
    ∃ e : ℂ → EuclideanHalfSpace 2, IsEmbedding e ∧
      ∀ x, (𝓡∂ 2).IsInteriorPoint x → x ∈ range e := by
  have hexp : IsEmbedding Real.exp :=
    IsEmbedding.subtypeVal.comp Real.expOrderIso.toHomeomorph.isEmbedding
  have hc : Continuous fun z : ℂ => (WithLp.toLp 2 ![Real.exp z.re, z.im] :
      EuclideanSpace ℝ (Fin 2)) := by fun_prop
  refine ⟨fun z => ⟨WithLp.toLp 2 ![Real.exp z.re, z.im], (Real.exp_pos _).le⟩, ?_,
    fun x hx => ?_⟩
  · refine IsEmbedding.of_comp (g := fun x : EuclideanHalfSpace 2 => (x.1 0, x.1 1))
      (hc.subtype_mk _) (by fun_prop) ?_
    exact (hexp.prodMap .id).comp Complex.equivRealProdCLM.toHomeomorph.isEmbedding
  · have h0 : 0 < x.1 0 := (isInteriorPoint_halfPlane x).1 hx
    refine ⟨⟨Real.log (x.1 0), x.1 1⟩, Subtype.ext ?_⟩
    ext k
    fin_cases k <;> simp [Real.exp_log h0]

namespace IsFreeColumn

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}
  {f : EuclideanHalfSpace 2 → F} {c r : ℝ} {β : StatedTangle F}

/-- Moving tangles of the half plane into a free column is linear on the stated skein algebra. -/
theorem exists_linearMap_insert (h : IsFreeColumn o f c r β) :
    ∃ L : StatedSkeinAlgebra (ManifoldOrientation.halfSpace 2) u →ₗ[R] StatedSkeinAlgebra o u,
      ∀ γ, L (StatedSkeinAlgebra.mk _ u γ) = StatedSkeinAlgebra.mk o u (h.insert γ) := by
  let g : TangleClass (EuclideanHalfSpace 2) → StatedSkeinAlgebra o u :=
    Quotient.lift (fun γ => StatedSkeinAlgebra.mk o u (h.insert γ))
      fun _ _ hγ => StatedSkeinAlgebra.mk_congr (h.insert_isIsotopic hγ)
  let G : TangleModule (EuclideanHalfSpace 2) R →ₗ[R] StatedSkeinAlgebra o u :=
    (Finsupp.lift _ R _ g).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have hG : ∀ γ, G (freeClass R γ) = StatedSkeinAlgebra.mk o u (h.insert γ) := fun γ => by
    show Finsupp.lift (StatedSkeinAlgebra o u) R _ g
      (Finsupp.single (TangleClass.mk γ) (1 : R)) = _
    erw [Finsupp.lift_apply, Finsupp.sum_single_index] <;> simp [g, TangleClass.mk]
  let q : TangleModule (EuclideanHalfSpace 2) R →ₐ[R]
      StatedSkeinAlgebra (ManifoldOrientation.halfSpace 2) u := Ideal.Quotient.mkₐ R _
  have hq : Surjective q.toLinearMap := Ideal.Quotient.mk_surjective
  have hker : LinearMap.ker q.toLinearMap ≤ LinearMap.ker G := by
    intro x hx
    have hx' : x ∈ Submodule.span R
        (kauffmanRelators (ManifoldOrientation.halfSpace 2) (u ^ 2) ∪
          boundaryRelators (ManifoldOrientation.halfSpace 2) u) :=
      Ideal.Quotient.eq_zero_iff_mem.1 hx
    refine Submodule.span_le.2 ?_ hx'
    rintro x ((⟨α, αA, αB, ha, rfl⟩ | ⟨δ, α, ha, rfl⟩) |
      ((⟨δ, α, ha, rfl⟩ | ⟨ε, δ, α, ha, rfl⟩) | ⟨α, α', δ, ha, rfl⟩))
    · simp [hG, StatedSkeinAlgebra.mk_kauffman (h.isStatedKauffmanTriple_insert ha)]
    · simp [hG, StatedSkeinAlgebra.mk_trivialLoop (h.isStatedTrivialLoop_insert ha)]
      module
    · simp [hG, StatedSkeinAlgebra.mk_capExtension (h.isCapExtension_insert ha)]
    · simp [hG, StatedSkeinAlgebra.mk_capExtension_self (h.isCapExtension_insert ha)]
    · simp [hG, StatedSkeinAlgebra.mk_boundaryTriple (h.isBoundaryTriple_insert ha)]
  refine ⟨(Submodule.liftQ _ G hker).comp
    (LinearMap.quotKerEquivOfSurjective _ hq).symm.toLinearMap, fun γ => ?_⟩
  have e : (LinearMap.quotKerEquivOfSurjective _ hq).symm (q (freeClass R γ)) =
      Submodule.Quotient.mk (freeClass R γ) := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  refine Eq.trans ?_ (hG γ)
  show Submodule.liftQ _ G hker
    ((LinearMap.quotKerEquivOfSurjective _ hq).symm (q (freeClass R γ))) = _
  rw [e, Submodule.liftQ_apply]

variable [T2Space F]

/-- A tangle of one arc, with ends at distinct points, moved into a free column changes a class
only by a factor, which is zero if the signs of the ends agree. -/
theorem exists_smul_insert (h : IsFreeColumn o f c r β)
    {γ : StatedTangle (EuclideanHalfSpace 2)} (hγ : γ.numArcs = 1)
    (hinj : Injective fun p : γ.End => (γ.endPoint p).proj.1) :
    ∃ x : R, StatedSkeinAlgebra.mk o u (h.insert γ) = x • StatedSkeinAlgebra.mk o u β ∧
      ((∀ p q : γ.End, γ.state p = γ.state q) → x = 0) := by
  have : T2Space (EuclideanHalfSpace 2) := IsEmbedding.subtypeVal.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓡∂ 2).locallyCompactSpace
  obtain ⟨L, hL⟩ := h.exists_linearMap_insert (u := u)
  suffices hW : ∀ W : Submodule R (StatedSkeinAlgebra o u),
      (∀ p q, capValue u (γ.state p) (γ.state q) • StatedSkeinAlgebra.mk o u β ∈ W) →
        StatedSkeinAlgebra.mk o u (h.insert γ) ∈ W by
    by_cases he : ∀ p q : γ.End, γ.state p = γ.state q
    · refine ⟨0, ?_, fun _ => rfl⟩
      rw [zero_smul]
      exact (Submodule.mem_bot R).1 (hW ⊥ fun p q => by simp [capValue, he p q])
    · obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1
        (hW (Submodule.span R {StatedSkeinAlgebra.mk o u β})
          fun p q => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      exact ⟨x, hx.symm, fun e => absurd e he⟩
  intro W hW
  obtain ⟨γ₁, hiso, hends, himm, hfin, htr⟩ := γ.exists_isIsotopic_general_position hinj
  obtain ⟨γ₂, hiso₂, hreg, hends₂⟩ := himm.exists_isRegular_isIsotopic
    (ManifoldOrientation.halfSpace 2) hfin htr γ₁.state
  rw [← hL, StatedSkeinAlgebra.mk_congr hiso, StatedSkeinAlgebra.mk_congr (α := γ₁) hiso₂]
  change _ ∈ W.comap L
  refine Submodule.span_le.2 ?_ (StatedSkeinAlgebra.mk_mem_span_embeddedClasses _ u hreg)
  rintro _ ⟨δ, hδ, hδe, rfl⟩
  have hδ1 : δ.numArcs = 1 := by
    have e : δ.numArcs * 2 = γ.numArcs * 2 := by
      rw [← MarkedSurface.ncard_statedEnds, ← MarkedSurface.ncard_statedEnds,
        hδe.trans (hends₂.trans hends)]
    omega
  have hst : ∀ p : δ.End, ∃ p' : γ.End, δ.state p = γ.state p' := fun p => by
    obtain ⟨p', e⟩ : _ ∈ range _ := (hδe.trans (hends₂.trans hends)).subset (mem_range_self p)
    exact ⟨p', (congrArg Prod.snd e).symm⟩
  clear hδe
  induction hn : δ.numLoops using Nat.strong_induction_on generalizing δ with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hup : δ.toTangle.IsUprightArc :=
      ⟨hn, hδ1, hδ.2.1, fun i s hs t ht e => (hδ.2.2.2.2 i i s hs t ht e).2⟩
    obtain ⟨p, q, hpq⟩ : ∃ p q : δ.End, (δ.endPoint q).height < (δ.endPoint p).height := by
      set i : Fin δ.numArcs := Fin.cast hδ1.symm 0
      rcases lt_or_gt_of_ne (δ.isTangleBand.heights_ne (i, false) (i, true) (by simp)
        (sameBoundaryEdge_halfPlane
          ((isBoundaryPoint_halfPlane _).1 (δ.isTangleBand.end_boundary i false))
          ((isBoundaryPoint_halfPlane _).1 (δ.isTangleBand.end_boundary i true)))) with hlt | hlt
      exacts [⟨_, _, hlt⟩, ⟨_, _, hlt⟩]
    show L _ ∈ W
    rw [hL, h.mk_insert_uprightArc hup hpq]
    obtain ⟨p', hp'⟩ := hst p
    obtain ⟨q', hq'⟩ := hst q
    rw [hp', hq']
    split_ifs
    · exact hW p' q'
    · rw [mul_smul]
      exact W.smul_mem _ (hW p' q')
  obtain ⟨e, he, hrange⟩ := exists_plane_isEmbedding
  set i : Fin δ.numLoops := ⟨0, hn ▸ hpos⟩
  have hi := Tangle.isTrivialLoop_of_isEmbedding he hδ i fun t =>
    hrange _ (δ.isTangleBand.loop_interior i t)
  obtain ⟨ℓ, δ', k, h0, h1, hℓ, hk, hδ', hlt, hends', -, -, hsplit⟩ := exists_loopSplit hδ i
  obtain ⟨f', hf', hrim⟩ := hi
  obtain ⟨z, hz⟩ := exists_smul_one_of_trivial_loopsLink (ManifoldOrientation.halfSpace 2) R
    (u ^ 2) h0 h1 hℓ (k := k) ⟨f', hf', by rw [hk]; exact hrim⟩
  obtain ⟨θ, hθ⟩ := exists_algHom_skeinAlgebra_stated (ManifoldOrientation.halfSpace 2) u
  have hval := hθ _ ℓ (Tangle.isClosedLinkOf_loopsLink h0)
  rw [hz, map_smul, map_one] at hval
  show L _ ∈ W
  rw [StatedSkeinAlgebra.mk_congr hsplit, ← StatedSkeinAlgebra.mk_mul_mk, ← hval, smul_one_mul,
    map_smul]
  refine Submodule.smul_mem _ _ (ih _ (hn ▸ hlt) δ' hδ' ?_ (fun p => ?_) rfl)
  rotate_left
  · obtain ⟨p', e⟩ := (hends'.subset (mem_range_self p) : _ ∈ range _)
    obtain ⟨p'', e'⟩ := hst p'
    exact ⟨p'', (congrArg Prod.snd e).symm.trans e'⟩
  have e' : δ'.numArcs * 2 = δ.numArcs * 2 := by
    rw [← MarkedSurface.ncard_statedEnds, ← MarkedSurface.ncard_statedEnds, hends']
  omega

end IsFreeColumn

section Column

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {f : EuclideanHalfSpace 2 → F}

/-- A tangle that does not lie over the range of a chart leaves a free column over it around any
interval of heights that contains no height of an end on its edge. -/
theorem exists_isFreeColumn (hf : IsPositiveHalfPlaneChart o f) {β : StatedTangle F}
    (hout : ∀ k ∈ β.support, k.proj.1 ∉ range f) {m M : ℝ} (hm : 0 < m) (hM : M < 1) (hmM : m ≤ M)
    (hgap : ∀ p : β.End, SameBoundaryEdge (f (halfPlanePoint 0)) (β.endPoint p).proj.1 →
      (β.endPoint p).height ∉ Icc m M) :
    ∃ c r, IsFreeColumn o f c r β ∧ c - r < m ∧ M < c + r := by
  obtain ⟨ε, ⟨hε, hεm, hεM⟩, hεp⟩ : ∃ ε, (0 < ε ∧ ε < m ∧ M + ε < 1) ∧
      ∀ p : β.End, SameBoundaryEdge (f (halfPlanePoint 0)) (β.endPoint p).proj.1 →
        (β.endPoint p).height ≤ m - ε ∨ M + ε ≤ (β.endPoint p).height := by
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ p : β.End,
        SameBoundaryEdge (f (halfPlanePoint 0)) (β.endPoint p).proj.1 →
        (β.endPoint p).height ≤ m - ε ∨ M + ε ≤ (β.endPoint p).height := by
      refine Filter.eventually_all.2 fun p => ?_
      by_cases hp : SameBoundaryEdge (f (halfPlanePoint 0)) (β.endPoint p).proj.1
      · have := hgap p hp
        rw [mem_Icc, not_and_or, not_le, not_le] at this
        rcases this with h | h <;>
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with ε hε _
        · exact .inl (by linarith [hε.2])
        · exact .inr (by linarith [hε.2])
      · exact .of_forall fun _ h => absurd h hp
    have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε ∧ ε < m ∧ M + ε < 1 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hm (sub_pos.2 hM))] with ε hε
      exact ⟨hε.1, hε.2.trans_le (min_le_left _ _),
        by linarith [hε.2.trans_le (min_le_right m (1 - M))]⟩
    exact (h2.and h1).exists
  refine ⟨(m + M) / 2, (M - m) / 2 + ε, ⟨hf, by linarith, by linarith, by linarith,
    fun x z _ hk => ?_, fun k hk hs hh => ?_⟩, by linarith, by linarith⟩
  · obtain ⟨k, hk, e⟩ := hk
    exact hout k hk ⟨x, (congrArg Prod.fst e).symm⟩
  · have hbd := connectedComponentIn_subset _ _ hs
    obtain ⟨p, rfl⟩ : ∃ p, β.endPoint p = k := by
      rcases hk with hk | hk
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hk
        exact absurd hbd ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
          (β.isTangleBand.loop_interior j t))
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hk
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
        · exact ⟨(j, false), rfl⟩
        · exact ⟨(j, true), rfl⟩
        · exact absurd hbd ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
            (β.isTangleBand.arc_interior j t ht'))
    rcases hεp p hs with h | h <;> linarith [hh.1, hh.2]

/-- A framed point over a chart is moved into a column over it and read in the half plane. -/
private def columnPullback (f : EuclideanHalfSpace 2 → F) (c r : ℝ) (k : FramedPoint F) :
    FramedPoint (EuclideanHalfSpace 2) :=
  heightMap (2 * r)⁻¹ (-((c - r) * (2 * r)⁻¹)) (chartPullback f k)

private lemma insertPoint_columnPullback {c r : ℝ} {β : StatedTangle F}
    (h : IsFreeColumn o f c r β) {k : FramedPoint F} (hk : k.proj.1 ∈ range f) :
    insertPoint f c r (columnPullback f c r k) = k := by
  have := h.pos
  conv_rhs => rw [← insertPoint_chartPullback h.chart hk]
  refine framedPoint_ext ?_ ?_
  · rw [IsFreeColumn.proj_insertPoint, IsFreeColumn.proj_insertPoint, insertMap_half]
    refine Prod.ext rfl ?_
    simp [insertMap, columnPullback, heightMap]
    field_simp
    ring
  · rw [h.vector_insertPoint, (isFreeColumn_empty F h.chart).vector_insertPoint]
    refine Prod.ext rfl ?_
    simp [columnPullback, heightMap, FramedPoint.vector]
    field_simp

/-- A band over a free column comes from one over the half plane. -/
private lemma isTangleBand_columnPullback {c r : ℝ} {β : StatedTangle F}
    (h : IsFreeColumn o f c r β) {g : ℝ → FramedPoint F}
    (hg : IsTangleBand (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => g)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, (g t).proj.1 ∈ range f)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, (g t).height ∈ Ioo (c - r) (c + r)) :
    IsTangleBand (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => fun t =>
      columnPullback f c r (g t) := by
  set γ : ℝ → FramedPoint (EuclideanHalfSpace 2) := fun t => columnPullback f c r (g t)
  have he : ∀ t ∈ Icc (0 : ℝ) 1, insertPoint f c r (γ t) = g t := fun t ht =>
    insertPoint_columnPullback h (hr t ht)
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, insertMap f c r (γ t).proj = (g t).proj := fun t ht =>
    congrArg Bundle.TotalSpace.proj (he t ht)
  have hsm : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ (Icc 0 1) :=
    contMDiffOn_heightMap (contMDiffOn_chartPullback h.chart (hg.smooth 0) hr) contMDiffOn_const
      contMDiffOn_const
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (g u).proj) t =
      mfderiv thickeningModel thickeningModel (insertMap f c r) (γ t).proj
        (arcVelocity (fun u => (γ u).proj) t) := fun t ht => by
    have hcurve : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun u => (γ u).proj)
        (Icc 0 1) t :=
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : EuclideanHalfSpace 2 × ℝ → Type _)).comp_contMDiffOn
          hsm) t ht).mdifferentiableWithinAt (by simp)
    have := mfderiv_comp_mfderivWithin t (h.contMDiff_insertMap.mdifferentiableAt (by simp)) hcurve
      ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)
    rw [arcVelocity, mfderivWithin_congr (f := insertMap f c r ∘ fun u => (γ u).proj)
      (fun u hu => (hp u hu).symm) (hp t ht).symm, this]
    rfl
  have hbd : ∀ d, (𝓡∂ 2).IsBoundaryPoint (γ (endTime d)).proj.1 := fun d =>
    h.chart.isBoundaryPoint_iff.1 (by
      rw [show f (γ (endTime d)).proj.1 = (g (endTime d)).proj.1 from
        congrArg Prod.fst (hp _ (endTime_mem d))]
      exact hg.end_boundary 0 d)
  have hzeq : ∀ t ∈ Icc (0 : ℝ) 1, 2 * r * (γ t).height + (c - r) = (g t).height := fun t ht =>
    congrArg Prod.snd (hp t ht)
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    fun _ => hsm,
    fun i j s hs t ht e => hg.injective i j s hs t ht (by
      rw [← hp s hs, ← hp t ht]; exact congrArg _ e),
    fun i => i.elim0, fun i => i.elim0, fun _ t ht => ?_, fun i => i.elim0, fun _ t ht => ?_,
    fun _ d => hbd d, fun _ d hd => ?_, fun _ t ht => ?_, fun _ d => ?_, fun p q hpq _ e => ?_⟩
  · have := hz t ht
    rw [← hzeq t ht] at this
    constructor <;> nlinarith [this.1, this.2, h.pos]
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, ← h.chart.isBoundaryPoint_iff,
      show f (γ t).proj.1 = (g t).proj.1 from
        congrArg Prod.fst (hp _ (Ioo_subset_Icc_self ht)),
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hg.arc_interior 0 t ht
  · refine hg.transverse 0 d ?_
    rw [hvel _ (endTime_mem d), h.mfderiv_insertMap]
    exact mfderiv_apply_zero_of_isBoundaryPoint (h.chart.2.1.mdifferentiableAt (by simp))
      (hbd d) (h.chart.isBoundaryPoint_iff.2 (hbd d)) _ hd
  · have hli := hg.independent 0 t ht
    have hv : (g t).vector = mfderiv thickeningModel thickeningModel (insertMap f c r)
        (γ t).proj (γ t).vector := by
      rw [← he t ht]
      rfl
    rw [hvel t ht, hv] at hli
    refine LinearIndependent.pair_iff.2 fun x y hxy => LinearIndependent.pair_iff.1 hli x y ?_
    exact (congrArg₂ (· + ·) (map_smul _ x _).symm (map_smul _ y _).symm).trans
      ((map_add _ _ _).symm.trans ((congrArg _ hxy).trans (map_zero _)))
  · obtain ⟨l, hl, e⟩ := hg.vertical 0 d
    rw [← he _ (endTime_mem d), h.vector_insertPoint] at e
    obtain ⟨e1, e2⟩ := Prod.mk_inj.1 e
    have hw : (γ (endTime d)).vector.1 = 0 :=
      (h.chart.bijective_differential _).injective (e1.trans (map_zero _).symm)
    exact ⟨_, pos_of_mul_pos_right (e2 ▸ hl) (by linarith [h.pos]),
      Prod.ext hw rfl⟩
  · refine hg.heights_ne p q hpq ?_ ?_
    · show SameBoundaryEdge (g (endTime p.2)).proj.1 (g (endTime q.2)).proj.1
      rw [← hp _ (endTime_mem p.2), ← hp _ (endTime_mem q.2)]
      exact h.chart.sameBoundaryEdge ((isBoundaryPoint_halfPlane _).1 (hbd p.2))
        ((isBoundaryPoint_halfPlane _).1 (hbd q.2))
    · show (g (endTime p.2)).height = (g (endTime q.2)).height
      rw [← hzeq _ (endTime_mem p.2), ← hzeq _ (endTime_mem q.2)]
      exact congrArg (fun z => 2 * r * z + (c - r)) e

end Column

namespace StatedSkeinAlgebra

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}
  {f : EuclideanHalfSpace 2 → F}

/-- An arc over a chart that no other component meets, with ends at distinct points and heights
between those of its ends, where no other end of its edge has one, is removed at the cost of a
factor, which is zero if the signs of its ends agree. Neither framing nor shadow is restricted. -/
theorem exists_smul_of_arc_in_column_chart (hf : IsPositiveHalfPlaneChart o f)
    {α : StatedTangle F} (i : Fin α.numArcs)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ range f)
    (hloop : ∀ j t, (α.loop j t).proj.1 ∉ range f)
    (harc : ∀ j, j ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj.1 ∉ range f)
    (hne : (α.endPoint (i, false)).proj.1 ≠ (α.endPoint (i, true)).proj.1)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).height ∈
      uIcc (α.endPoint (i, false)).height (α.endPoint (i, true)).height)
    (hgap : ∀ s : α.End, s.1 ≠ i →
      SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint s).proj.1 →
      (α.endPoint s).height ∉
        uIcc (α.endPoint (i, false)).height (α.endPoint (i, true)).height) :
    ∃ (g : Fin (Fintype.card {j // j ≠ i}) → Fin α.numArcs) (hg : Injective g) (c : R),
      (∀ k, g k ≠ i) ∧
      mk o u α = c • mk o u ⟨α.toTangle.restrict id g injective_id hg,
        fun p => α.state (g p.1, p.2)⟩ ∧
      (α.state (i, false) = α.state (i, true) → c = 0) := by
  classical
  set g : Fin (Fintype.card {j // j ≠ i}) → Fin α.numArcs :=
    fun k => ((Fintype.equivFin {j // j ≠ i}).symm k).1 with hgdef
  have hg : Injective g := Subtype.val_injective.comp (Equiv.injective _)
  have hgi : ∀ k, g k ≠ i := fun k => ((Fintype.equivFin {j // j ≠ i}).symm k).2
  have hgs : ∀ j, j ≠ i → ∃ k, g k = j := fun j hj =>
    ⟨Fintype.equivFin {j // j ≠ i} ⟨j, hj⟩, by simp [hgdef]⟩
  set β : StatedTangle F :=
    ⟨α.toTangle.restrict id g injective_id hg, fun p => α.state (g p.1, p.2)⟩
  set a := (α.endPoint (i, false)).height
  set b := (α.endPoint (i, true)).height
  have hmem : ∀ d, (α.endPoint (i, d)).height ∈ Ioo (0 : ℝ) 1 := fun d =>
    α.isTangleBand.arc_height i _ (endTime_mem d)
  have hz0 : SameBoundaryEdge (f (halfPlanePoint 0)) (α.endPoint (i, false)).proj.1 := by
    obtain ⟨v, hv⟩ := hr (endTime false) (endTime_mem false)
    show SameBoundaryEdge _ (α.arc i (endTime false)).proj.1
    rw [← hv]
    exact hf.sameBoundaryEdge (by simp [halfPlanePoint])
      ((isBoundaryPoint_halfPlane _).1
        (hf.isBoundaryPoint_iff.1 (hv ▸ α.isTangleBand.end_boundary i false)))
  obtain ⟨c, r, h, hca, hcb⟩ := exists_isFreeColumn (m := min a b) (M := max a b) hf (β := β) (by
      rintro k (hk | hk)
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hk
        exact hloop j t
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hk
        exact harc (g j) (hgi j) t ht)
    (lt_min (hmem false).1 (hmem true).1) (max_lt (hmem false).2 (hmem true).2) min_le_max
    fun p hp => hgap (g p.1, p.2) (hgi p.1) (hz0.symm.trans hp)
  have hband : IsTangleBand (fun j : Fin 0 => j.elim0) fun _ : Fin 1 => α.arc i := by
    have e := (α.toTangle.restrict (fun j : Fin 0 => j.elim0) (fun _ : Fin 1 => i)
      (fun j => j.elim0) (fun _ _ _ => Subsingleton.elim _ _)).isTangleBand
    convert e using 1
  have hzmem : ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).height ∈ Ioo (c - r) (c + r) := fun t ht =>
    ⟨hca.trans_le (hh t ht).1, (hh t ht).2.trans_lt hcb⟩
  set γ : StatedTangle (EuclideanHalfSpace 2) :=
    { numLoops := 0
      numArcs := 1
      loop := fun j => j.elim0
      arc := fun _ t => columnPullback f c r (α.arc i t)
      isTangleBand := isTangleBand_columnPullback h hband hr hzmem
      state := fun p => α.state (i, p.2) }
  have hins : ∀ t ∈ Icc (0 : ℝ) 1, insertPoint f c r (γ.arc 0 t) = α.arc i t := fun t ht =>
    insertPoint_columnPullback h (hr t ht)
  have hiso : α.IsIsotopic (h.insert γ) := by
    refine StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_
    · rw [h.support_insert]
      refine subset_antisymm ?_ ?_
      · rintro k (hk | hk)
        · exact .inl (.inl hk)
        · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hk
          by_cases hj : j = i
          · rw [hj]
            exact .inr ⟨γ.arc 0 t, .inr (mem_iUnion.2 ⟨0, t, ht, rfl⟩), hins t ht⟩
          · obtain ⟨l, rfl⟩ := hgs j hj
            exact .inl (.inr (mem_iUnion.2 ⟨l, t, ht, rfl⟩))
      · rintro k ((hk | hk) | ⟨k, hk, rfl⟩)
        · exact .inl hk
        · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hk
          exact .inr (mem_iUnion.2 ⟨g j, t, ht, rfl⟩)
        · rcases hk with hk | hk
          · obtain ⟨j, -⟩ := mem_iUnion.1 hk
            exact j.elim0
          · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hk
            exact .inr (mem_iUnion.2 ⟨i, t, ht, (hins t ht).symm⟩)
    · rw [h.statedEnds_insert]
      have key : ∀ d, ((α.endPoint (i, d)).proj, α.state (i, d)) =
          ((insertMap f c r (γ.endPoint ((0 : Fin 1), d)).proj), γ.state ((0 : Fin 1), d)) :=
        fun d => Prod.ext (congrArg Bundle.TotalSpace.proj (hins _ (endTime_mem d))).symm rfl
      ext x
      constructor
      · rintro ⟨⟨j, d⟩, rfl⟩
        by_cases hj : j = i
        · rw [hj]
          exact .inr ⟨_, ⟨((0 : Fin 1), d), rfl⟩, (key d).symm⟩
        · obtain ⟨l, rfl⟩ := hgs j hj
          exact .inl ⟨(l, d), rfl⟩
      · rintro (⟨⟨l, d⟩, rfl⟩ | ⟨_, ⟨⟨j, d⟩, rfl⟩, rfl⟩)
        · exact ⟨(g l, d), rfl⟩
        · exact ⟨(i, d), key d⟩
  have hinj : Injective fun p : γ.End => (γ.endPoint p).proj.1 := by
    rintro ⟨j, d⟩ ⟨j', d'⟩ e
    have e' : (α.endPoint (i, d)).proj.1 = (α.endPoint (i, d')).proj.1 := by
      show (α.arc i (endTime d)).proj.1 = (α.arc i (endTime d')).proj.1
      have := congrArg f e
      rw [← congrArg Prod.fst (congrArg Bundle.TotalSpace.proj (hins _ (endTime_mem d))),
        ← congrArg Prod.fst (congrArg Bundle.TotalSpace.proj (hins _ (endTime_mem d')))]
      exact this
    cases d <;> cases d'
    · exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl
    · exact absurd e' hne
    · exact absurd e'.symm hne
    · exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl
  obtain ⟨x, hx, hx0⟩ := h.exists_smul_insert (u := u) (γ := γ) rfl hinj
  refine ⟨g, hg, x, hgi, (mk_congr hiso).trans hx, fun e => hx0 ?_⟩
  rintro ⟨_, d⟩ ⟨_, d'⟩
  show α.state (i, d) = α.state (i, d')
  cases d <;> cases d' <;> simp [e]

end StatedSkeinAlgebra

end Canon.Skein

end
