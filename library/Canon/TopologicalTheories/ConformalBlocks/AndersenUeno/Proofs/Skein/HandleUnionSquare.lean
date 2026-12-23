/-
A handle cobordism beside an identity cylinder.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleUnion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.CylinderSquare
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.HandleTransport

/-!
# A handle cobordism in a disjoint union

A handle cobordism of `G` and the identity cylinder of a surface `T` give a handle cobordism of
the glueing of the disjoint union.  In a graph functor its map is the tensor product of the map of
the handle and the identity, read through the cylinders of the disjoint unions.

## Main results

* `FarTopology.ConformalBlocks.exists_reframed_square`: a cobordism read between the same surfaces
  with framings changed by positive factors.
* `FarTopology.ConformalBlocks.exists_isHandleCobordism_sumInl`,
  `FarTopology.ConformalBlocks.exists_isHandleCobordism_sumInr`: the handle of the union.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A handle of weight `0` read between the surfaces with framings changed by positive factors
commutes with the identity cylinders. -/
theorem exists_reframed_square {k : Type} [Field k] {obj : DecoratedSurface C → ModuleCat.{0} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {ε : 𝟙_ (ModuleCat.{0} k) ≅ obj DecoratedSurface.empty} (hZ : IsGraphFunctor obj map μ ε)
    {D D' : DecoratedSurface C} (V : DecoratedCobordism D D') (hV : V.weight = 0)
    {L : Submodule ℝ (singularCohomologyB ℝ D.surface.carrier ℝ 1)} {hL : D.surface.IsLagrangianB L}
    {L' : Submodule ℝ (singularCohomologyB ℝ D'.surface.carrier ℝ 1)}
    {hL' : D'.surface.IsLagrangianB L'} {m : Set (MarkedPoint C D.surface)} {hm : m.Finite}
    {hinj : InjOn MarkedPoint.pt m} {m' : Set (MarkedPoint C D'.surface)} {hm' : m'.Finite}
    {hinj' : InjOn MarkedPoint.pt m'} (eL : L = D.lagrangian) (eL' : L' = D'.lagrangian)
    (hr : SameRays D.marks m) (hr' : SameRays D'.marks m') :
    ∃ G : CobordismGraph (S := withMarks (D.withLagrangian L hL) m hm hinj)
        (S' := (withMarks (D'.withLagrangian L' hL') m' hm' hinj')) V.toBordismB,
      G.figure = V.graph.figure ∧
      ∀ (K : DecoratedCobordism D (withMarks (D.withLagrangian L hL) m hm hinj))
        (U : DecoratedCobordism D' (withMarks (D'.withLagrangian L' hL') m' hm' hinj')),
        DecoratedCobordism.IsMappingCylinder (S := D)
            (S' := withMarks (D.withLagrangian L hL) m hm hinj)
            (Diffeomorph.refl _ D.surface.carrier _) K →
        DecoratedCobordism.IsMappingCylinder (S := D')
            (S' := withMarks (D'.withLagrangian L' hL') m' hm' hinj')
            (Diffeomorph.refl _ D'.surface.carrier _) U →
        map K ≫ map (⟨V.toBordismB, G, 0⟩ : DecoratedCobordism
          (withMarks (D.withLagrangian L hL) m hm hinj)
          (withMarks (D'.withLagrangian L' hL') m' hm' hinj')) =
          map V ≫ map U := by
  subst eL eL'
  let V₁ := reframeIn (S := D) V hm hinj hr
  let V₂ := reframeOut (T := D') V₁ hm' hinj' hr'
  have hfig : V₂.graph.figure = V.graph.figure :=
    (figure_reframeOut (T := D') V₁ hm' hinj' hr').trans (figure_reframeIn V hm hinj hr)
  refine ⟨V₂.graph, hfig, fun K U hK hU => ?_⟩
  obtain ⟨χ, hχ, hKfig, hKw⟩ := id hK
  obtain ⟨χ', hχ', hUfig, hUw⟩ := id hU
  refine Skein.map_square_of_diffeomorph (R := D) (S := D')
    (R' := withMarks (D.withLagrangian D.lagrangian hL) m hm hinj)
    (S' := withMarks (D'.withLagrangian D'.lagrangian hL') m' hm' hinj')
    (f := Diffeomorph.refl _ D.surface.carrier _) (g := Diffeomorph.refl _ D'.surface.carrier _)
    hZ (Manifold.Orientation.Preserves.id _) (Manifold.Orientation.Preserves.id _) hr.map_refl
    hr'.map_refl (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ ?_ ⟨χ, hχ, hKfig, rfl⟩
    ⟨χ', hχ', hUfig, rfl⟩ ?_
  · refine Eq.trans (Prod.ext ?_ ?_) hfig.symm
    · refine (image_congr fun z _ => ?_).trans (image_id _)
      simp only [Diffeomorph.coe_refl, mfderiv_id, id]
      rfl
    · exact (image_congr fun w _ => rfl).trans (image_id _)
  · intro X Y hX hY
    obtain ⟨_, _, -, -, -, -, γ, hγ, hwX⟩ := hX
    obtain ⟨_, _, -, -, -, -, γ', hγ', hwY⟩ := hY
    obtain ⟨β, hβ, hlag⟩ := D.isLagrangian
    obtain ⟨β', hβ', hlag'⟩ := D'.isLagrangian
    obtain rfl : γ = β' := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hγ hβ'
    obtain rfl : γ' = β := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hγ' hβ
    have hpull : U.toBordismB.pullLagrangian D'.lagrangian = D'.lagrangian :=
      (hχ'.pullLagrangian_eq D'.lagrangian).trans (by
        show D'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) = _
        rw [singularCohomologyB.map_id, Submodule.map_id])
    have hpush : K.toBordismB.pushLagrangian D.lagrangian = D.lagrangian :=
      (hχ.pushLagrangian_eq D.lagrangian).trans (comap_map_refl _)
    have hX₀ : X.weight = 0 := by
      refine hwX.trans ((congrArg (fun n => V.weight + U.weight - n)
        ((congrArg (γ.maslovIndexB _ D'.lagrangian) hpull).trans
          (LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right γ _ hlag'.1))).trans ?_)
      omega
    have hY₀ : Y.weight = 0 := by
      refine hwY.trans ((congrArg (fun n => K.weight + 0 - n)
        (LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem γ' hlag.1
          fun x hx _ _ _ => hpush.le hx)).trans ?_)
      omega
    exact hX₀.trans hY₀.symm

section Left

variable {S S' T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
  {G : S.Glueing p q c S'}
  (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T))
  {δ : SurfaceDecoration S} {δ' : SurfaceDecoration S'} {δT : SurfaceDecoration T}
  {δU : SurfaceDecoration (S.union T)} {δU' : SurfaceDecoration (S'.union T)}
  {col : S.points → C} {col' : S'.points → C} {colT : T.points → C}
  {colU : (S.union T).points → C} {colU' : (S'.union T).points → C}
  {k : Type} [Field k] {obj : DecoratedSurface C → ModuleCat.{0} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} k) ≅ obj DecoratedSurface.empty}

/-- **A handle cobordism beside an identity cylinder is one of the disjoint union**, with the
tensor product of the map of the handle and the identity. -/
theorem exists_isHandleCobordism_sumInl (hZ : IsGraphFunctor obj map μ ε)
    (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)
    (hl : ∀ x, colU (S.sumInl T x) = col x) (hr : ∀ y, colU (S.sumInr T y) = colT y)
    (hl' : ∀ x, colU' (S'.sumInl T x) = col' x) (hr' : ∀ y, colU' (S'.sumInr T y) = colT y)
    {φ : col p ⟶ (col q)ᘁ} {φU : colU (S.sumInl T p) ⟶ (colU (S.sumInl T q))ᘁ}
    (hφ : φU = eqToHom (hl p) ≫ φ ≫ eqToHom (congrArg (fun X : C => Xᘁ) (hl q).symm))
    {M : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ)}
    (hM : IsHandleCobordism G φ M)
    (K : DecoratedCobordism ((δ.decorate col univ).sum (δT.decorate colT univ))
      (δU.decorate colU univ))
    (hK : K.IsMappingCylinder (Diffeomorph.refl _ (S.union T).surface.carrier _))
    (U : DecoratedCobordism ((δ'.decorate col' univ).sum (δT.decorate colT univ))
      (δU'.decorate colU' univ))
    (hU : U.IsMappingCylinder (Diffeomorph.refl _ (S'.union T).surface.carrier _)) :
    ∃ M'' : DecoratedCobordism (δU.decorate colU univ) (δU'.decorate colU' univ),
      IsHandleCobordism G' φU M'' ∧
        (map M ▷ obj (δT.decorate colT univ)) ≫ (μ _ _).hom ≫ map U =
          (μ _ _).hom ≫ map K ≫ map M'' := by
  obtain ⟨hw, P, Q, j, hj, hfig⟩ := hM
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (δT.decorate colT univ)
  obtain ⟨kI, hkI, hIfig⟩ := exists_isCylinderCoordinates hI
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  let V : DecoratedCobordism ((δ.decorate col univ).sum (δT.decorate colT univ))
      ((δ'.decorate col' univ).sum (δT.decorate colT univ)) :=
    ⟨M.toBordismB.sum I.toBordismB, M.graph.juxtapose I.graph hδ, M.weight + I.weight⟩
  have hV : M.IsDisjointUnion I V := ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
    M.graph.figure_juxtapose_fst I.graph hδ, M.graph.figure_juxtapose_snd I.graph hδ, rfl⟩
  have hVw : V.weight = 0 := by
    obtain ⟨_, -, -, hIw⟩ := id hI
    show M.weight + I.weight = 0
    rw [hw, hIw, add_zero]
  obtain ⟨Γ, hΓ, hsq⟩ := exists_reframed_square hZ V hVw
    (hL := (δU.decorate colU univ).isLagrangian) (hm := (δU.decorate colU univ).finite_marks)
    (hinj := (δU.decorate colU univ).injOn_pt) (hL' := (δU'.decorate colU' univ).isLagrangian)
    (hm' := (δU'.decorate colU' univ).finite_marks)
    (hinj' := (δU'.decorate colU' univ).injOn_pt) (span_intClassMap_union S T)
    (span_intClassMap_union S' T)
    (sameRays_sum_decorate δ δT δU (fun x _ => hl x) (fun y _ => hr y)
      (fun x => Iff.rfl) (fun y => Iff.rfl))
    (sameRays_sum_decorate δ' δT δU' (fun x _ => hl' x) (fun y _ => hr' y)
      (fun x => Iff.rfl) (fun y => Iff.rfl))
  refine ⟨⟨V.toBordismB, Γ, 0⟩, ⟨rfl, Sum.inl ∘ P, Sum.inl ∘ Q,
    fun t => Sum.map (j t) (kI t), hj.sumInl G' hG hkI, ?_⟩, ?_⟩
  · refine hΓ.trans ?_
    show (M.graph.juxtapose I.graph hδ).figure = _
    refine Eq.trans ?_ (Eq.trans ((congrArg (handleFigure _ _ _ _) hφ).trans
      (handleFigure_eqToHom _ _ _ φ (hl p) (hl q).symm))
      (handleFigure_sumInl (δ := δ) (δT := δT) (δU := δU) hj hkI hl hr φ)).symm
    rw [← hfig, ← hIfig]
    exact Prod.ext (M.graph.figure_juxtapose_fst I.graph hδ)
      (M.graph.figure_juxtapose_snd I.graph hδ)
  · have h := hZ.μ_natural M I V hV
    rw [hZ.map_id (δT.decorate colT univ) I hI, tensorHom_id] at h
    rw [← Category.assoc, h, Category.assoc]
    exact congrArg (fun f => (μ (δ.decorate col univ) (δT.decorate colT univ)).hom ≫ f)
      (hsq K U hK hU).symm

end Left

section Right

variable {S S' T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
  {G : S.Glueing p q c S'}
  (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S'))
  {δ : SurfaceDecoration S} {δ' : SurfaceDecoration S'} {δT : SurfaceDecoration T}
  {δU : SurfaceDecoration (T.union S)} {δU' : SurfaceDecoration (T.union S')}
  {col : S.points → C} {col' : S'.points → C} {colT : T.points → C}
  {colU : (T.union S).points → C} {colU' : (T.union S').points → C}
  {k : Type} [Field k] {obj : DecoratedSurface C → ModuleCat.{0} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} k) ≅ obj DecoratedSurface.empty}

/-- **A handle cobordism beside an identity cylinder is one of the disjoint union**, with the
tensor product of the map of the handle and the identity. -/
theorem exists_isHandleCobordism_sumInr (hZ : IsGraphFunctor obj map μ ε)
    (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y)
    (hl : ∀ x, colU (T.sumInr S x) = col x) (hr : ∀ y, colU (T.sumInl S y) = colT y)
    (hl' : ∀ x, colU' (T.sumInr S' x) = col' x) (hr' : ∀ y, colU' (T.sumInl S' y) = colT y)
    {φ : col p ⟶ (col q)ᘁ} {φU : colU (T.sumInr S p) ⟶ (colU (T.sumInr S q))ᘁ}
    (hφ : φU = eqToHom (hl p) ≫ φ ≫ eqToHom (congrArg (fun X : C => Xᘁ) (hl q).symm))
    {M : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ)}
    (hM : IsHandleCobordism G φ M)
    (K : DecoratedCobordism ((δT.decorate colT univ).sum (δ.decorate col univ))
      (δU.decorate colU univ))
    (hK : K.IsMappingCylinder (Diffeomorph.refl _ (T.union S).surface.carrier _))
    (U : DecoratedCobordism ((δT.decorate colT univ).sum (δ'.decorate col' univ))
      (δU'.decorate colU' univ))
    (hU : U.IsMappingCylinder (Diffeomorph.refl _ (T.union S').surface.carrier _)) :
    ∃ M'' : DecoratedCobordism (δU.decorate colU univ) (δU'.decorate colU' univ),
      IsHandleCobordism G' φU M'' ∧
        (obj (δT.decorate colT univ) ◁ map M) ≫ (μ _ _).hom ≫ map U =
          (μ _ _).hom ≫ map K ≫ map M'' := by
  obtain ⟨hw, P, Q, j, hj, hfig⟩ := hM
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (δT.decorate colT univ)
  obtain ⟨kI, hkI, hIfig⟩ := exists_isCylinderCoordinates hI
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  let V : DecoratedCobordism ((δT.decorate colT univ).sum (δ.decorate col univ))
      ((δT.decorate colT univ).sum (δ'.decorate col' univ)) :=
    ⟨I.toBordismB.sum M.toBordismB, I.graph.juxtapose M.graph hδ, I.weight + M.weight⟩
  have hV : I.IsDisjointUnion M V := ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
    I.graph.figure_juxtapose_fst M.graph hδ, I.graph.figure_juxtapose_snd M.graph hδ, rfl⟩
  have hVw : V.weight = 0 := by
    obtain ⟨_, -, -, hIw⟩ := id hI
    show I.weight + M.weight = 0
    rw [hw, hIw, add_zero]
  obtain ⟨Γ, hΓ, hsq⟩ := exists_reframed_square hZ V hVw
    (hL := (δU.decorate colU univ).isLagrangian) (hm := (δU.decorate colU univ).finite_marks)
    (hinj := (δU.decorate colU univ).injOn_pt) (hL' := (δU'.decorate colU' univ).isLagrangian)
    (hm' := (δU'.decorate colU' univ).finite_marks)
    (hinj' := (δU'.decorate colU' univ).injOn_pt) (span_intClassMap_union T S)
    (span_intClassMap_union T S')
    (sameRays_sum_decorate δT δ δU (fun y _ => hr y) (fun x _ => hl x)
      (fun x => Iff.rfl) (fun y => Iff.rfl))
    (sameRays_sum_decorate δT δ' δU' (fun y _ => hr' y) (fun x _ => hl' x)
      (fun x => Iff.rfl) (fun y => Iff.rfl))
  refine ⟨⟨V.toBordismB, Γ, 0⟩, ⟨rfl, Sum.inr ∘ P, Sum.inr ∘ Q,
    fun t => Sum.map (kI t) (j t), hj.sumInr G' hG hkI, ?_⟩, ?_⟩
  · refine hΓ.trans ?_
    show (I.graph.juxtapose M.graph hδ).figure = _
    refine Eq.trans ?_ (Eq.trans ((congrArg (handleFigure _ _ _ _) hφ).trans
      (handleFigure_eqToHom _ _ _ φ (hl p) (hl q).symm))
      (handleFigure_sumInr (δ := δ) (δT := δT) (δU := δU) hj hkI hl hr φ)).symm
    rw [← hfig, ← hIfig]
    exact Prod.ext ((I.graph.figure_juxtapose_fst M.graph hδ).trans (union_comm _ _))
      ((I.graph.figure_juxtapose_snd M.graph hδ).trans (union_comm _ _))
  · have h := hZ.μ_natural I M V hV
    rw [hZ.map_id (δT.decorate colT univ) I hI, id_tensorHom] at h
    rw [← Category.assoc, h, Category.assoc]
    exact congrArg (fun f => (μ (δT.decorate colT univ) (δ.decorate col univ)).hom ≫ f)
      (hsq K U hK hU).symm

end Right

end FarTopology.ConformalBlocks

end
