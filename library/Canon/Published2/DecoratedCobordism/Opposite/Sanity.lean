import Canon.CGP.Cylinder
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.MappingCylinder
import Canon.Lemmas.CGP.IdentityCylinder
import Canon.Lemmas.CGP.VoidGraph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Published2.DecoratedCobordism.Opposite

/-!
# The opposite of a decorated cobordism: examples and first properties
-/

noncomputable section

namespace Published2.DecoratedCobordism.OppositeSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP DecoratedSurface Set

variable {r : ℕ} {S S' : CGP.DecoratedSurface r}

theorem neg_smul_sign {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Bool) (a : ℝ) (v : V) :
    -((a * if e then 1 else -1) • v) = (a * if !e then 1 else -1) • v := by
  cases e <;> simp

/-- The vertical ribbons over the opposite surface are those over the surface, with the same framings
and the opposite directions. -/
theorem verticalFigure_opposite {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → S.surface.carrier → X) :
    verticalFigure (opposite S) j =
      ((fun z ↦ ⟨z.1, -z.2.1, z.2.2.1, z.2.2.2⟩) '' (verticalFigure S j).1, ∅) := by
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩,
      MarkDiscs.figurePoint_ext rfl (neg_smul_sign _ _ _) rfl _⟩
  · rintro ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨oppositePoint p, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c,
      MarkDiscs.figurePoint_ext rfl (neg_smul_sign _ _ _) rfl _⟩

/-- The class of the opposite surface is the class of the surface. -/
theorem isPullbackOn_opposite (S : CGP.DecoratedSurface r) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (id : S.surface.carrier → S.surface.carrier) S.cohomologyClass
      (opposite S).cohomologyClass := by
  have h := pt_image_oppositePoint S.marks
  let i : C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥(MarkedPoint.pt '' (opposite S).marks)ᶜ) :=
    .inclusion (compl_subset_compl.2 h.subset)
  let k : C(↥(MarkedPoint.pt '' (opposite S).marks)ᶜ, ↥(MarkedPoint.pt '' S.marks)ᶜ) :=
    .inclusion (compl_subset_compl.2 h.superset)
  have hi : MapsTo i (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S.base) := fun _ h => h
  have hk : MapsTo k (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S.base) := fun _ h => h
  have hki : MapsTo (k.comp i) (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S.base) :=
    fun _ h => h
  have e := relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 k i hk hi
    S.cohomologyClass hki
  exact ⟨i, hi, fun _ => rfl, e.trans
    (LinearMap.congr_fun (relativeCohomology.map_id ℤ _ _ 1 fun _ h => h) S.cohomologyClass)⟩

variable [NeZero r]

/-- Example: the opposite of the identity cylinder of a decorated surface is the identity cylinder
of the opposite surface. -/
theorem isOpposite_cylinder {M : CGP.DecoratedCobordism S S}
    {N : CGP.DecoratedCobordism (opposite S) (opposite S)}
    (hM : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (hN : N.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (opposite S).surface.carrier ∞)) :
    IsOpposite M N := by
  obtain ⟨ψ, hψ, hfig, hcl, hw⟩ := hM
  obtain ⟨ψ', hψ', hfig', hcl', hw'⟩ := hN
  have hrev : IsCylinderMap (M := (opposite S).surface) (N := (opposite S).surface)
      (Bordism.orientationReversal M.toBordismB) id ψ := by
    refine ⟨?_, hψ.2⟩
    have h := Manifold.Orientation.preserves_neg_neg_iff.2 hψ.1
    rw [← Manifold.Orientation.prod_neg] at h
    exact h
  let χ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier :=
    Diffeomorph.trans ψ ψ'.symm
  let j : ℝ → S.surface.carrier → M.toBordismB.carrier :=
    fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)
  let j' : ℝ → S.surface.carrier → N.toBordismB.carrier :=
    fun t x => ψ'.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)
  have hχ : ∀ t x, χ (j t x) = j' t x := fun t x =>
    congrArg ψ'.symm (ψ.apply_symm_apply (projIcc (0 : ℝ) 1 zero_le_one t, x))
  have h1 : (verticalFigure S j).map χ = verticalFigure S j' := by
    refine (verticalFigure_map S j χ ?_ ?_ ?_).trans
      (congrArg (verticalFigure S) (funext fun t => funext fun x => hχ t x))
    · intro p _ t _
      exact χ.mdifferentiable (by simp) _
    · intro p _ t ht
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun s : ℝ => (s, p.pt)) t :=
        contMDiffAt_id.prodMk contMDiffAt_const
      have h2 := ContMDiffAt.comp t (contMDiffAt_projIcc_prodMk ht p.pt) h1
      have h3 := ContMDiffAt.comp t ψ.symm.contMDiff.contMDiffAt h2
      exact h3.mdifferentiableAt (by simp)
    · intro p _ t ht
      have h1 : ContMDiffAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
          (fun x : S.surface.carrier => (t, x)) p.pt :=
        contMDiffAt_const.prodMk contMDiffAt_id
      have h2 := ContMDiffAt.comp p.pt (contMDiffAt_projIcc_prodMk ht p.pt) h1
      have h3 := ContMDiffAt.comp p.pt ψ.symm.contMDiff.contMDiffAt h2
      exact h3.mdifferentiableAt (by simp)
  refine ⟨by rw [hfig]; rfl, χ, hrev.isBordismEquiv hψ', ?_, ?_, ?_⟩
  · have h2 : N.graph.figure = verticalFigure (opposite S) j' := hfig'
    have h3 : M.graph.figure = verticalFigure S j := hfig
    rw [h2, verticalFigure_opposite, ← h1, h3]
    exact Prod.ext (image_image _ _ _) rfl
  · have hin : ∀ y, χ (M.toBordismB.inEnd y) = N.toBordismB.inEnd y := fun y =>
      ψ'.injective ((ψ'.apply_symm_apply _).trans
        ((hψ.apply_inEnd_eq y).trans (hψ'.apply_inEnd_eq y).symm))
    have hout : ∀ y, χ (M.toBordismB.outEnd y) = N.toBordismB.outEnd y := fun y =>
      ψ'.injective ((ψ'.apply_symm_apply _).trans
        ((hψ.apply_outEnd_eq y).trans (hψ'.apply_outEnd_eq y).symm))
    have hsupp : ∀ x, x ∉ M.graph.support → χ x ∉ N.graph.support := fun x hx h => hx <|
      (CGP.DecoratedCobordism.mem_support_iff_of_isCylinderMap hψ hfig (image_id _) x).2 <|
        (pt_image_oppositePoint S.marks).subset <|
          (congrArg Prod.snd (ψ'.apply_symm_apply (ψ x))).subst
            (motive := fun y => y ∈ MarkedPoint.pt (S := S.surface.reverse) '' (opposite S).marks)
            ((CGP.DecoratedCobordism.mem_support_iff_of_isCylinderMap hψ' hfig' (image_id _)
              (χ x)).1 h)
    refine relativeCohomology.IsPullbackOn.of_comp (hcl.trans (isPullbackOn_opposite S)) hcl'
      (fun x _ => congrArg Prod.snd (ψ'.apply_symm_apply (ψ x))) χ.continuous hsupp ?_
    rintro ⟨x, hx⟩ (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
    · exact Or.inl ⟨y, hy, (hin y).symm.trans (congrArg χ hyx)⟩
    · exact Or.inr ⟨y, hy, (hout y).symm.trans (congrArg χ hyx)⟩
  · rw [hw, hw', neg_zero]

/-- Every decorated surface has an identity cylinder with an opposite. -/
theorem exists_isOpposite (S : CGP.DecoratedSurface r) :
    ∃ (M : CGP.DecoratedCobordism S S) (N : CGP.DecoratedCobordism (opposite S) (opposite S)),
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧ IsOpposite M N := by
  have key : ∀ T : CGP.DecoratedSurface r, ∃ M : CGP.DecoratedCobordism T T,
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞) := fun T =>
    CGP.DecoratedCobordism.exists_isMappingCylinder _ (MarkDiscs.preserves_refl T)
      (fun i => ⟨i, rfl⟩) (MarkDiscs.map_refl_image_marks T) T.isPullbackOn_refl
  obtain ⟨M, hM⟩ := key S
  obtain ⟨N, hN⟩ := key (opposite S)
  exact ⟨M, N, hM, isOpposite_cylinder hM hN⟩

/-- Example: a bordism without ribbons, between surfaces without marked points, with the integer
`n`. Its opposite is the bordism with the opposite orientation and the integer `-n`. -/
theorem isOpposite_ofVoid_iff (hS : S.marks = ∅) (hS' : S'.marks = ∅) (hω : S.cohomologyClass = 0)
    (hω' : S'.cohomologyClass = 0) (W : BordismB S.surface S'.surface)
    (hW : ∀ x : W.carrier, ¬ Disjoint (connectedComponent x) (range W.inEnd)) (n k : ℤ)
    (hR : (opposite S).marks = ∅) (hR' : (opposite S').marks = ∅)
    (hρ : (opposite S).cohomologyClass = 0) (hρ' : (opposite S').cohomologyClass = 0) :
    IsOpposite (.ofVoid hS hS' hω hω' W hW n)
      (.ofVoid hR hR' hρ hρ' (Bordism.orientationReversal W) hW k) ↔ k = -n := by
  have hfig : (CobordismGraph.void hS hS' W).figure = (∅, ∅) := CobordismGraph.figure_void hS hS' W
  refine ⟨fun ⟨_, _, _, _, _, h⟩ => h, fun h => ⟨congrArg Prod.snd hfig, Diffeomorph.refl _ _ _,
    ⟨Manifold.Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩⟩, ?_, ?_, h⟩⟩
  · refine (CobordismGraph.figure_void hR hR' (Bordism.orientationReversal W)).trans ?_
    refine Prod.ext (Eq.symm ?_) rfl
    exact (congrArg (image _) (congrArg Prod.fst hfig)).trans (image_empty _)
  · have h0 := CobordismGraph.support_void hR hR' (Bordism.orientationReversal W)
    exact ⟨⟨fun x => ⟨x.1, fun hx => notMem_empty _ (h0.subset hx)⟩,
      continuous_subtype_val.subtype_mk _⟩, fun _ hx => hx, fun _ => rfl, map_zero _⟩

/-- The ribbons of the opposite are at the places of the ribbons. -/
theorem image_support {M : CGP.DecoratedCobordism S S'}
    {N : CGP.DecoratedCobordism (opposite S) (opposite S')}
    {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ N.toBordismB.carrier}
    (h0 : M.graph.figure.2 = ∅)
    (hψ : IsBordismEquiv (Bordism.orientationReversal M.toBordismB) N.toBordismB ψ)
    (hfig : N.graph.figure = ((fun z ↦ ⟨ψ z.1, -mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 z.2.2.1, z.2.2.2⟩) '' M.graph.figure.1, ∅)) :
    ψ '' M.graph.support = N.graph.support := by
  have hN : N.graph.figure.2 = ∅ := congrArg Prod.snd hfig
  rw [CobordismGraph.support, CobordismGraph.support, M.graph.iUnion_chart_image_support h0,
    N.graph.iUnion_chart_image_support hN, image_union, image_union]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [hfig, image_image, image_image]
  · exact ((image_image _ _ _).trans (image_congr fun x _ => hψ.apply_inEnd x)).trans
      (congrArg (image N.toBordismB.inEnd) (pt_image_oppositePoint S.marks).symm)
  · exact ((image_image _ _ _).trans (image_congr fun x _ => hψ.apply_outEnd x)).trans
      (congrArg (image N.toBordismB.outEnd) (pt_image_oppositePoint S'.marks).symm)

/-- Two opposites of one decorated cobordism are diffeomorphic. -/
theorem isDiffeomorphic {M : CGP.DecoratedCobordism S S'}
    {N N' : CGP.DecoratedCobordism (opposite S) (opposite S')} (h : IsOpposite M N)
    (h' : IsOpposite M N') : N.IsDiffeomorphic N' := by
  obtain ⟨h0, ψ, hψ, hfig, hcl, hw⟩ := h
  obtain ⟨-, ψ', hψ', hfig', hcl', hw'⟩ := h'
  have hsupp := image_support h0 hψ hfig
  refine ⟨ψ.symm.trans ψ', hψ.symm.trans hψ', .of_eq ?_, ?_, hw.trans hw'.symm⟩
  · rw [hfig, hfig']
    refine Prod.ext ((image_image _ _ _).trans (image_congr fun z _ => ?_)) (image_empty _)
    let χ : N.toBordismB.carrier → N'.toBordismB.carrier := ψ.symm.trans ψ'
    have hχ : χ ∘ ψ = ψ' := funext fun x => congrArg ψ' (ψ.symm_apply_apply x)
    have hd := mfderiv_comp z.1 (g := χ) ((ψ.symm.trans ψ').mdifferentiable (by simp) _)
      (ψ.mdifferentiable (by simp) z.1)
    rw [hχ] at hd
    refine MarkDiscs.figurePoint_ext (congrFun hχ z.1) ?_ ?_ _
    · exact (map_neg (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) χ (ψ z.1)) _).trans
        (congrArg Neg.neg (DFunLike.congr_fun hd z.2.1).symm)
    · exact (DFunLike.congr_fun hd z.2.2.1).symm
  · refine (hcl.symm ψ.symm.continuous ψ.apply_symm_apply (fun y hy hx => hy ?_) ?_).trans hcl'
    · exact hsupp.subset ⟨_, hx, ψ.apply_symm_apply y⟩
    · rintro ⟨y, hy⟩ (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩)
      · exact Or.inl ⟨x, hx, (ψ.symm_apply_apply _).symm.trans
          (congrArg ψ.symm ((hψ.apply_inEnd x).trans hxy))⟩
      · exact Or.inr ⟨x, hx, (ψ.symm_apply_apply _).symm.trans
          (congrArg ψ.symm ((hψ.apply_outEnd x).trans hxy))⟩

end Published2.DecoratedCobordism.OppositeSanity

end
