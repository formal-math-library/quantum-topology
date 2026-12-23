import Canon.Other.Proofs.Lemmas.Manifold.Relative.Homotopy
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedHalves
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CollarMove
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.GluedDiffeomorphism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.SeamCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphRefl

/-!
# Composites of decorated cobordisms are unique

Two gluings of diffeomorphic pairs of cobordisms are diffeomorphic. In each half the given
diffeomorphism is followed by a move supported near the common surface that takes the collar on
the one side of the seam to that on the other; the maps of the halves then fit smoothly, carry the
graph to the graph, and agree on the classes as these are determined by the halves.

## Main results

* `Canon.DecoratedCobordism.IsGluing.isDiffeomorphic`;
* `Canon.DecoratedCobordism.IsComposite.isDiffeomorphic`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}

/-- A diffeomorphism joined to the identity by maps that fix the boundary and keep the graph fixes
the class, and so does its inverse. -/
private lemma exists_class_fixed (M : DecoratedCobordism S T)
    {h : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.Carrier}
    {H : ℝ → M.Carrier → M.Carrier} (hH : Continuous (uncurry H)) (hH0 : ∀ x, H 0 x = x)
    (hH1 : ∀ x, H 1 x = h x) (hfix : ∀ u, ∀ x ∈ (collarModel 2).boundary M.Carrier, H u x = x)
    (himg : ∀ u x, H u x ∈ M.graph.image ↔ x ∈ M.graph.image) :
    ∃ (f : C(M.Complement, M.Complement))
      (hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M.basePoints))
      (g : C(M.Complement, M.Complement))
      (hg : MapsTo g (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M.basePoints)),
      (∀ p, (f p : M.Carrier) = h p) ∧ (∀ p, (g p : M.Carrier) = h.symm p) ∧
      RelativeCohomologyOne.map f hf M.omega = M.omega ∧
      RelativeCohomologyOne.map g hg M.omega = M.omega := by
  have hbd : ∀ x ∈ M.basePoints, x ∈ (collarModel 2).boundary M.Carrier := by
    rintro _ (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩)
    exacts [M.bordism.inFace_mem_boundary y, M.bordism.outFace_mem_boundary y]
  have hh : ∀ x ∈ M.basePoints, h x = x := fun x hx ↦ (hH1 x).symm.trans (hfix 1 x (hbd x hx))
  let f : C(M.Complement, M.Complement) :=
    ⟨fun p ↦ ⟨h p.1, fun hp ↦ p.2 ((himg 1 _).1 (by rw [hH1]; exact hp))⟩,
      (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(M.Complement, M.Complement) :=
    ⟨fun p ↦ ⟨h.symm p.1, fun hp ↦ p.2 (by
        have := (himg 1 _).2 hp
        rwa [hH1, h.apply_symm_apply] at this)⟩,
      (h.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M.basePoints) :=
    fun p hp ↦ show h p.1 ∈ M.basePoints by rw [hh _ hp]; exact hp
  have hg : MapsTo g (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M.basePoints) :=
    fun p hp ↦ show h.symm p.1 ∈ M.basePoints by
      rw [show h.symm p.1 = p.1 from h.injective ((h.apply_symm_apply _).trans (hh _ hp).symm)]
      exact hp
  let Hc : (ContinuousMap.id M.Complement).Homotopy f :=
    { toFun := fun p ↦ ⟨H p.1 p.2.1, fun hp ↦ p.2.2 ((himg _ _).1 hp)⟩
      continuous_toFun :=
        (hH.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
      map_zero_left := fun p ↦ Subtype.ext (hH0 p.1)
      map_one_left := fun p ↦ Subtype.ext (hH1 p.1) }
  have hfω : RelativeCohomologyOne.map f hf M.omega = M.omega :=
    (RelativeCohomologyOne.map_eq_of_homotopy (mapsTo_id _) hf Hc
      (fun u x hx ↦ show H u x.1 ∈ M.basePoints by rw [hfix _ _ (hbd _ hx)]; exact hx)
      M.omega).symm.trans (RelativeCohomologyOne.map_id _)
  refine ⟨f, hf, g, hg, fun _ ↦ rfl, fun _ ↦ rfl, hfω, ?_⟩
  have hid : f.comp g = ContinuousMap.id M.Complement :=
    ContinuousMap.ext fun p ↦ Subtype.ext (h.apply_symm_apply p.1)
  conv_lhs => rw [← hfω, RelativeCohomologyOne.map_map]
  simp only [hid]
  exact RelativeCohomologyOne.map_id _

/-- Enlarging the base sets commutes with pulling back. -/
private lemma map_map_id {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {G : Type}
    [AddCommGroup G] {s s' : Set A} {t t' : Set B} (F : C(A, B)) (h : MapsTo F s t)
    (h' : MapsTo F s' t') (i : MapsTo (ContinuousMap.id A) s s')
    (i' : MapsTo (ContinuousMap.id B) t t') (c : RelativeCohomologyOne B G t') :
    RelativeCohomologyOne.map F h (RelativeCohomologyOne.map (ContinuousMap.id B) i' c) =
      RelativeCohomologyOne.map (ContinuousMap.id A) i (RelativeCohomologyOne.map F h' c) := by
  rw [RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_map]
  rfl

/-- A diffeomorphism of cobordisms followed by two moves of the target near the boundary. -/
private lemma exists_moved {M M' : DecoratedCobordism S T}
    {φ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M'.Carrier}
    (ho : IsOrientationPreserving M.bordism.orientation M'.bordism.orientation φ)
    (hin : ∀ x, φ (M.bordism.inFace x) = M'.bordism.inFace x)
    (hout : ∀ y, φ (M.bordism.outFace y) = M'.bordism.outFace y)
    (hφ : EmbeddedRibbonGraph.IsCarriedBy φ M.graph M'.graph)
    {fφ : C(M.Complement, M'.Complement)}
    {hfφ : MapsTo fφ (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M'.basePoints)}
    (hφf : ∀ p, (fφ p : M'.Carrier) = φ p)
    (hφω : RelativeCohomologyOne.map fφ hfφ M'.omega = M.omega)
    {h h' : M'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M'.Carrier}
    (hho : IsOrientationPreserving M'.bordism.orientation M'.bordism.orientation h)
    (hho' : IsOrientationPreserving M'.bordism.orientation M'.bordism.orientation h')
    (hc : EmbeddedRibbonGraph.IsCarriedBy h M'.graph M'.graph)
    (hc' : EmbeddedRibbonGraph.IsCarriedBy h' M'.graph M'.graph)
    {H H' : ℝ → M'.Carrier → M'.Carrier} (hH : Continuous (uncurry H))
    (hH' : Continuous (uncurry H')) (hH0 : ∀ x, H 0 x = x) (hH0' : ∀ x, H' 0 x = x)
    (hH1 : ∀ x, H 1 x = h x) (hH1' : ∀ x, H' 1 x = h' x)
    (hfix : ∀ u, ∀ x ∈ (collarModel 2).boundary M'.Carrier, H u x = x)
    (hfix' : ∀ u, ∀ x ∈ (collarModel 2).boundary M'.Carrier, H' u x = x)
    (himg : ∀ u x, H u x ∈ M'.graph.image ↔ x ∈ M'.graph.image)
    (himg' : ∀ u x, H' u x ∈ M'.graph.image ↔ x ∈ M'.graph.image) :
    ∃ ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M'.Carrier,
      IsOrientationPreserving M.bordism.orientation M'.bordism.orientation ψ ∧
      (∀ x, ψ (M.bordism.inFace x) = M'.bordism.inFace x) ∧
      (∀ y, ψ (M.bordism.outFace y) = M'.bordism.outFace y) ∧
      EmbeddedRibbonGraph.IsCarriedBy ψ M.graph M'.graph ∧
      (∃ (f : C(M.Complement, M'.Complement))
        (hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M'.basePoints)),
        (∀ p, (f p : M'.Carrier) = ψ p) ∧ RelativeCohomologyOne.map f hf M'.omega = M.omega) ∧
      ∀ x y, φ x = h y → ψ x = h' y := by
  obtain ⟨-, -, g, hg, -, hgh, -, hgω⟩ := M'.exists_class_fixed hH hH0 hH1 hfix himg
  obtain ⟨f, hf, -, -, hfh, -, hfω, -⟩ := M'.exists_class_fixed hH' hH0' hH1' hfix' himg'
  have hb : ∀ x ∈ (collarModel 2).boundary M'.Carrier, h' (h.symm x) = x := fun x hx ↦ by
    rw [show h.symm x = x from h.injective ((h.apply_symm_apply x).trans
      ((hfix 1 x hx).symm.trans (hH1 x))), ← hH1']
    exact hfix' 1 x hx
  refine ⟨φ.trans (h.symm.trans h'),
    (hho'.comp hho.symm_diffeomorph (h'.mdifferentiable (by simp))
      (h.symm.mdifferentiable (by simp))).comp ho
      ((h.symm.trans h').mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
    fun x ↦ ?_, fun y ↦ ?_,
    EmbeddedRibbonGraph.IsCarriedBy.trans (g := h.symm.trans h') φ.contMDiff
      (h.symm.trans h').contMDiff
      (fun x ↦ ((h.symm.trans h').mfderivToContinuousLinearEquiv (by simp) x).injective) hφ
      (EmbeddedRibbonGraph.IsCarriedBy.trans (g := h') h.symm.contMDiff h'.contMDiff
        (fun x ↦ (h'.mfderivToContinuousLinearEquiv (by simp) x).injective) hc.symm hc'),
    ⟨(f.comp g).comp fφ, (hf.comp hg).comp hfφ, fun p ↦ ?_, ?_⟩, fun x y e ↦ ?_⟩
  · show h' (h.symm (φ (M.bordism.inFace x))) = _
    rw [hin]
    exact hb _ (M'.bordism.inFace_mem_boundary x)
  · show h' (h.symm (φ (M.bordism.outFace y))) = _
    rw [hout]
    exact hb _ (M'.bordism.outFace_mem_boundary y)
  · exact (hfh _).trans (congrArg h' ((hgh _).trans (congrArg h.symm (hφf p))))
  · rw [← RelativeCohomologyOne.map_map fφ hfφ (f.comp g) (hf.comp hg),
      ← RelativeCohomologyOne.map_map g hg f hf, hfω, hgω, hφω]
  · exact congrArg h' (h.symm_apply_eq.2 e)

/-- Collars of the outgoing surface that follow the graphs are taken to each other, near it, by a
diffeomorphism of diffeomorphic cobordisms. -/
private lemma IsDiffeomorphic.exists_move_outCollar {M M' : DecoratedCobordism S T}
    (h : M.IsDiffeomorphic M') {c : T.surface.Collar → M.Carrier}
    (hc : ContMDiff (collarModel 2) (collarModel 2) ∞ c ∧
      (∀ y, Injective (differential (collarModel 2) (collarModel 2) c (y, 0))) ∧
      (∀ y, c (y, 0) = M.bordism.outFace y) ∧
      ∀ j, ∀ᶠ z in 𝓝 0, c ((T.point j).proj, z) ∈ M.graph.image)
    {c' : T.surface.Collar → M'.Carrier}
    (hc' : ContMDiff (collarModel 2) (collarModel 2) ∞ c' ∧
      (∀ y, Injective (differential (collarModel 2) (collarModel 2) c' (y, 0))) ∧
      (∀ y, c' (y, 0) = M'.bordism.outFace y) ∧
      ∀ j, ∀ᶠ z in 𝓝 0, c' ((T.point j).proj, z) ∈ M'.graph.image) :
    ∃ ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M'.Carrier,
      IsOrientationPreserving M.bordism.orientation M'.bordism.orientation ψ ∧
      (∀ x, ψ (M.bordism.inFace x) = M'.bordism.inFace x) ∧
      (∀ y, ψ (M.bordism.outFace y) = M'.bordism.outFace y) ∧
      EmbeddedRibbonGraph.IsCarriedBy ψ M.graph M'.graph ∧
      (∃ (f : C(M.Complement, M'.Complement))
        (hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M'.basePoints)),
        (∀ p, (f p : M'.Carrier) = ψ p) ∧ RelativeCohomologyOne.map f hf M'.omega = M.omega) ∧
      ∃ b > 0, ∀ q, halfLineCoord q.2 ≤ b → ψ (c q) = c' q := by
  obtain ⟨-, φ, ho, hin, hout, hφ, fφ, hfφ, hφf, hφω⟩ := h
  obtain ⟨hcs, hcd, hc0, hcl⟩ := hc
  obtain ⟨hcs', hcd', hc0', hcl'⟩ := hc'
  have hG := M'.hasGraphEnds
  obtain ⟨k, hk⟩ := hG.exists_straightEnds
  obtain ⟨g, H, hgo, hgc, hH, hH0, hH1, hfix, himg, a, ha, hga⟩ :=
    hk.exists_collarMove hG (k := φ ∘ c) (φ.contMDiff.comp hcs)
      (fun y ↦ by
        rw [differential_comp (φ.mdifferentiable (by simp) _) (hcs.mdifferentiable (by simp) _)]
        exact ((φ.mfderivToContinuousLinearEquiv (by simp) _).injective).comp (hcd y))
      (fun y ↦ (congrArg φ (hc0 y)).trans (hout y))
      (fun j ↦ (hcl j).mono fun z hz ↦ hφ.image_eq.subset ⟨_, hz, rfl⟩)
  obtain ⟨g', H', hgo', hgc', hH', hH0', hH1', hfix', himg', a', ha', hga'⟩ :=
    hk.exists_collarMove hG hcs' hcd' hc0' hcl'
  obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_moved ho hin hout hφ hφf hφω hgo hgo' hgc hgc'
    hH hH' hH0 hH0' hH1 hH1' hfix hfix' himg himg'
  exact ⟨ψ, h₁, h₂, h₃, h₄, h₅, min a a', lt_min ha ha', fun q hq ↦
    (h₆ _ _ (hga q (hq.trans (min_le_left _ _))).symm).trans
      (hga' q (hq.trans (min_le_right _ _)))⟩

/-- Collars of the incoming surface that follow the graphs are taken to each other, near it, by a
diffeomorphism of diffeomorphic cobordisms. -/
private lemma IsDiffeomorphic.exists_move_inCollar {M M' : DecoratedCobordism T U}
    (h : M.IsDiffeomorphic M') {c : T.surface.Collar → M.Carrier}
    (hc : ContMDiff (collarModel 2) (collarModel 2) ∞ c ∧
      (∀ y, Injective (differential (collarModel 2) (collarModel 2) c (y, 0))) ∧
      (∀ y, c (y, 0) = M.bordism.inFace y) ∧
      ∀ j, ∀ᶠ z in 𝓝 0, c ((T.point j).proj, z) ∈ M.graph.image)
    {c' : T.surface.Collar → M'.Carrier}
    (hc' : ContMDiff (collarModel 2) (collarModel 2) ∞ c' ∧
      (∀ y, Injective (differential (collarModel 2) (collarModel 2) c' (y, 0))) ∧
      (∀ y, c' (y, 0) = M'.bordism.inFace y) ∧
      ∀ j, ∀ᶠ z in 𝓝 0, c' ((T.point j).proj, z) ∈ M'.graph.image) :
    ∃ ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M'.Carrier,
      IsOrientationPreserving M.bordism.orientation M'.bordism.orientation ψ ∧
      (∀ x, ψ (M.bordism.inFace x) = M'.bordism.inFace x) ∧
      (∀ y, ψ (M.bordism.outFace y) = M'.bordism.outFace y) ∧
      EmbeddedRibbonGraph.IsCarriedBy ψ M.graph M'.graph ∧
      (∃ (f : C(M.Complement, M'.Complement))
        (hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M'.basePoints)),
        (∀ p, (f p : M'.Carrier) = ψ p) ∧ RelativeCohomologyOne.map f hf M'.omega = M.omega) ∧
      ∃ b > 0, ∀ q, halfLineCoord q.2 ≤ b → ψ (c q) = c' q := by
  obtain ⟨-, φ, ho, hin, hout, hφ, fφ, hfφ, hφf, hφω⟩ := h
  obtain ⟨hcs, hcd, hc0, hcl⟩ := hc
  obtain ⟨hcs', hcd', hc0', hcl'⟩ := hc'
  have hG := M'.hasGraphEnds_reverse
  obtain ⟨k, hk⟩ := hG.exists_straightEnds
  obtain ⟨g, H, hgo, hgc, hH, hH0, hH1, hfix, himg, a, ha, hga⟩ :=
    hk.exists_collarMove hG (k := φ ∘ c) (φ.contMDiff.comp hcs)
      (fun y ↦ by
        show Injective (differential (collarModel 2) (collarModel 2) (φ ∘ c) (y, 0))
        rw [differential_comp (φ.mdifferentiable (by simp) _) (hcs.mdifferentiable (by simp) _)]
        exact ((φ.mfderivToContinuousLinearEquiv (by simp) _).injective).comp (hcd y))
      (fun y ↦ (congrArg φ (hc0 y)).trans (hin y))
      (fun j ↦ (hcl j).mono fun z hz ↦ hφ.image_eq.subset ⟨_, hz, rfl⟩)
  obtain ⟨g', H', hgo', hgc', hH', hH0', hH1', hfix', himg', a', ha', hga'⟩ :=
    hk.exists_collarMove hG hcs' hcd' hc0' hcl'
  obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_moved ho hin hout hφ hφf hφω
    (fun x ↦ preservesOrientationAt_neg_neg_iff.1 (hgo x))
    (fun x ↦ preservesOrientationAt_neg_neg_iff.1 (hgo' x)) hgc hgc'
    hH hH' hH0 hH0' hH1 hH1' hfix hfix' himg himg'
  exact ⟨ψ, h₁, h₂, h₃, h₄, h₅, min a a', lt_min ha ha', fun q hq ↦
    (h₆ _ _ (hga q (hq.trans (min_le_left _ _))).symm).trans
      (hga' q (hq.trans (min_le_right _ _)))⟩

/-- A strand of a cobordism meets the outgoing surface only in an end of an arc. -/
private lemma exists_end_of_outFace {M : DecoratedCobordism S T} {e : M.graph.Strand} {t : ℝ}
    (ht : t ∈ M.graph.domain e) {y : T.surface.carrier}
    (h : M.graph.curve e t = M.bordism.outFace y) :
    ∃ i, e = Sum.inr i ∧ (t = 0 ∨ t = 1) := by
  obtain ⟨j, rfl⟩ := (M.outFace_mem_image_iff y).1
    (h ▸ Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
  obtain ⟨i, b, -, -, -, hp, -⟩ := M.hasGraphEnds.marked j
  obtain ⟨rfl, k, rfl, hk, -⟩ := M.graph.exists_shift_of_curve_eq (e := Sum.inr i) (e' := e)
    (t := ((b : ℕ) : ℝ)) (arcEnd_mem_Icc b) ht (hp.trans h.symm)
  refine ⟨i, rfl, ?_⟩
  rw [hk i rfl]
  fin_cases b <;> simp

/-- A strand of a cobordism meets the incoming surface only in an end of an arc. -/
private lemma exists_end_of_inFace {M : DecoratedCobordism T U} {e : M.graph.Strand} {t : ℝ}
    (ht : t ∈ M.graph.domain e) {y : T.surface.carrier}
    (h : M.graph.curve e t = M.bordism.inFace y) :
    ∃ i, e = Sum.inr i ∧ (t = 0 ∨ t = 1) := by
  obtain ⟨j, rfl⟩ := (M.inFace_mem_image_iff y).1
    (h ▸ Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
  obtain ⟨i, b, -, -, -, hp, -⟩ := M.hasGraphEnds_reverse.marked j
  obtain ⟨rfl, k, rfl, hk, -⟩ := M.graph.exists_shift_of_curve_eq (e := Sum.inr i) (e' := e)
    (t := ((b : ℕ) : ℝ)) (arcEnd_mem_Icc b) ht (hp.trans h.symm)
  refine ⟨i, rfl, ?_⟩
  rw [hk i rfl]
  fin_cases b <;> simp

/-- Gluings of diffeomorphic pairs of cobordisms are diffeomorphic. -/
theorem IsGluing.isDiffeomorphic {M₁ M₁' : DecoratedCobordism S T}
    {M₂ M₂' : DecoratedCobordism T U} {N N' : DecoratedCobordism S U}
    (h₁ : M₁.IsDiffeomorphic M₁') (h₂ : M₂.IsDiffeomorphic M₂') (hg : IsGluing M₁ M₂ N)
    (hg' : IsGluing M₁' M₂' N') : N.IsDiffeomorphic N' := by
  obtain ⟨hw, j₁, j₂, ⟨hj₁, hi₁, hd₁, ho₁⟩, ⟨hj₂, hi₂, hd₂, ho₂⟩, hu, hn, hface, hin, hout,
    himg, hcp, hstr, cl, ⟨f₁, hf₁, hf₁j, hcl₁⟩, ⟨f₂, hf₂, hf₂j, hcl₂⟩, hclω⟩ := hg
  obtain ⟨hw', j₁', j₂', ⟨hj₁', hi₁', hd₁', ho₁'⟩, ⟨hj₂', hi₂', hd₂', ho₂'⟩, hu', hn', hface',
    hin', hout', himg', hcp', hstr', cl', ⟨f₁', hf₁', hf₁j', hcl₁'⟩,
    ⟨f₂', hf₂', hf₂j', hcl₂'⟩, hclω'⟩ := hg'
  obtain ⟨c₁, c₂, σ, hc₁, hc₂, a, ha, -, hσ, hrel⟩ := exists_seamCollars hj₁ hd₁ hj₂ hd₂ hi₁ hi₂
    hn hface hin hout himg hcp (hstr ▸ subset_union_left)
  obtain ⟨c₁', c₂', σ', hc₁', hc₂', a', ha', -, hσ', hrel'⟩ := exists_seamCollars hj₁' hd₁' hj₂'
    hd₂' hi₁' hi₂' hn' hface' hin' hout' himg' hcp' (hstr' ▸ subset_union_left)
  obtain ⟨ψ₁, hψo₁, hψi₁, hψf₁, hψc₁, ⟨g₁, hg₁, hg₁ψ, hψω₁⟩, b₁, hb₁, hψg₁⟩ :=
    h₁.exists_move_outCollar hc₁ hc₁'
  obtain ⟨ψ₂, hψo₂, hψf₂, hψi₂, hψc₂, ⟨g₂, hg₂, hg₂ψ, hψω₂⟩, b₂, hb₂, hψg₂⟩ :=
    h₂.exists_move_inCollar hc₂ hc₂'
  obtain ⟨Ψ, hΨo, hΨ₁, hΨ₂⟩ := IsSeamed.exists_glued_diffeomorph
    ⟨hj₁, hj₂, hi₁, hi₂, ho₁, ho₂, hu, hn, hface, hc₁.2.2.1, hc₂.2.2.1, ha, hσ, hrel⟩
    ⟨hj₁', hj₂', hi₁', hi₂', ho₁', ho₂', hu', hn', hface', hc₁'.2.2.1, hc₂'.2.2.1, ha', hσ',
      hrel'⟩ hψo₁ hψo₂ (lt_min hb₁ hb₂) (fun q hq ↦ hψg₁ q (hq.trans (min_le_left _ _)))
    (fun q hq ↦ hψg₂ q (hq.trans (min_le_right _ _)))
  have hΨi : ∀ x, Ψ (N.bordism.inFace x) = N'.bordism.inFace x := fun x ↦ by
    rw [← hin, hΨ₁, hψi₁, hin']
  have hΨf : ∀ z, Ψ (N.bordism.outFace z) = N'.bordism.outFace z := fun z ↦ by
    rw [← hout, hΨ₂, hψi₂, hout']
  have hcar : EmbeddedRibbonGraph.IsCarriedBy Ψ N.graph N'.graph :=
    EmbeddedRibbonGraph.IsCarriedBy.of_halves Ψ.contMDiff Ψ.injective
      (fun x ↦ (Ψ.mfderivToContinuousLinearEquiv (by simp) x).injective)
      hj₁ hi₁ hd₁ hj₁' hd₁' hj₂ hi₂ hd₂ hj₂' hd₂' ψ₁.contMDiff hΨ₁ ψ₂.contMDiff hΨ₂
      hstr hstr' hcp hcp' (fun e s e' s' hs hs' h ↦ by
        obtain ⟨y, hy₁, hy₂⟩ := eq_faces_of_eq hi₁ hi₂ hn hface h
        exact ⟨exists_end_of_outFace hs hy₁, exists_end_of_inFace hs' hy₂⟩) hψc₁ hψc₂
  obtain ⟨hw₁, φ₁, -, hφi₁, hφf₁, -⟩ := h₁
  obtain ⟨hw₂, φ₂, -, hφi₂, hφf₂, -⟩ := h₂
  refine ⟨?_, Ψ, hΨo, hΨi, hΨf, hcar, ?_⟩
  · rw [hw, hw', hw₁, hw₂,
      Bordism.pushLagrangian_eq_of_homeomorph φ₁.toHomeomorph hφi₁ hφf₁ S.lagrangian,
      Bordism.pullLagrangian_eq_of_homeomorph φ₂.toHomeomorph hφi₂ hφf₂ U.lagrangian]
  let F : C(N.Complement, N'.Complement) :=
    ⟨fun p ↦ ⟨Ψ p.1, fun hp ↦ p.2 (by
        obtain ⟨x, hx, e⟩ := hcar.image_eq.superset hp
        rwa [← Ψ.injective e])⟩,
      (Ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hF : MapsTo F (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' N'.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨z, hz, e⟩)
    · exact Or.inl ⟨x, hx, (hΨi x).symm.trans (congrArg Ψ e)⟩
    · exact Or.inr ⟨z, hz, (hΨf z).symm.trans (congrArg Ψ e)⟩
  have hF' : MapsTo F (Subtype.val ⁻¹' (N.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range
      T.basePoint))) (Subtype.val ⁻¹' (N'.basePoints ∪ j₁' '' (M₁'.bordism.outFace '' range
      T.basePoint))) := by
    rintro p (hp | ⟨_, ⟨y, hy, rfl⟩, e⟩)
    · exact Or.inl (hF hp)
    · exact Or.inr ⟨_, ⟨y, hy, rfl⟩,
        ((congrArg j₁' (hψf₁ y)).symm.trans (hΨ₁ _).symm).trans (congrArg Ψ e)⟩
  refine ⟨F, hF, fun _ ↦ rfl, ?_⟩
  have hcl : RelativeCohomologyOne.map F hF' cl' = cl := by
    refine eq_of_restrict_halves hj₁.continuous hi₁ hj₂.continuous hi₂ hu hn hface hin hout himg
      _ _ f₁ hf₁j hf₁ f₂ hf₂j hf₂ ?_ ?_
    · have e : F.comp f₁ = f₁'.comp g₁ := ContinuousMap.ext fun p ↦ Subtype.ext <| by
        show Ψ (f₁ p).1 = (f₁' (g₁ p)).1
        rw [hf₁j, hf₁j', hg₁ψ, hΨ₁]
      rw [hcl₁, RelativeCohomologyOne.map_map, ← hψω₁, ← hcl₁', RelativeCohomologyOne.map_map]
      simp only [e]
    · have e : F.comp f₂ = f₂'.comp g₂ := ContinuousMap.ext fun p ↦ Subtype.ext <| by
        show Ψ (f₂ p).1 = (f₂' (g₂ p)).1
        rw [hf₂j, hf₂j', hg₂ψ, hΨ₂]
      rw [hcl₂, RelativeCohomologyOne.map_map, ← hψω₂, ← hcl₂', RelativeCohomologyOne.map_map]
      simp only [e]
  rw [← hclω', ← hclω, ← hcl]
  exact map_map_id F hF hF' _ _ cl'

/-- Any two composites of decorated cobordisms are diffeomorphic. -/
theorem IsComposite.isDiffeomorphic {M₁ : DecoratedCobordism S T}
    {M₂ : DecoratedCobordism T U} {C C' : DecoratedCobordism S U} (h : IsComposite M₁ M₂ C)
    (h' : IsComposite M₁ M₂ C') : C.IsDiffeomorphic C' := by
  obtain ⟨N₁, N₂, N, k₁, k₂, k, hg⟩ := h
  obtain ⟨N₁', N₂', N', k₁', k₂', k', hg'⟩ := h'
  exact k.trans ((hg.isDiffeomorphic (k₁.symm.trans k₁') (k₂.symm.trans k₂') hg').trans k'.symm)

end DecoratedCobordism

end Canon

end
