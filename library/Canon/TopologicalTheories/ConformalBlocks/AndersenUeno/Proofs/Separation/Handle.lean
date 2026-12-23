/-
A handle cobordism of marked surfaces as the gluing morphism of parametrised surfaces.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.HandleMotion
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Sphere
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.HandleClass
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Isotopy
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Pairing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueSwapMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Change

/-!
# Handle cobordisms as gluing morphisms

Through the cylinders over the identity the map of a handle cobordism of a glueing, for any
discs, is that of the gluing morphism of some pairing, for every family of discs which fits the
glueing.  The discs of the handle are carried to the family by a motion along the glueing map,
and the pairing is the mate of the coupon turned round by the braiding and the twist.

## Main results

* `FarTopology.ConformalBlocks.IsHandleMap.congr_discs`: discs count on radius `2` only.
* `FarTopology.ConformalBlocks.Separation.exists_map_glueClass_eq_glueMor`: a coupon as a pairing.
* `FarTopology.ConformalBlocks.Separation.exists_map_handle_eq_glueMor`: the comparison.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory
open BordismPresentation.ModularFunctor DefectTQFT.MappingCylinder
open Filter Function Metric Set
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

section Congr

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {P Q P₀ Q₀ : ℂ → S.surface.carrier}

/-- The coordinates about the arc see the discs at their parameters. -/
theorem arcMap_congr_discs {X Z : Type} {j : ℝ → X → Z} {P Q P₀ Q₀ : ℂ → X}
    (h : ∀ z ∈ closedBall (0 : ℂ) 2, P₀ z = P z ∧ Q₀ z = Q z) {v : ℝ × ℂ}
    (hv : v.2 ∈ closedBall (0 : ℂ) 2) : arcMap j P₀ Q₀ v = arcMap j P Q v := by
  unfold arcMap
  rw [(h _ hv).1, (h (starRingEnd ℂ v.2) (by simpa using hv)).2]

/-- Near short parameters the coordinates about the arc agree. -/
theorem arcMap_eventuallyEq_discs {X Z : Type} {j : ℝ → X → Z} {P Q P₀ Q₀ : ℂ → X}
    (h : ∀ z ∈ closedBall (0 : ℂ) 2, P₀ z = P z ∧ Q₀ z = Q z) {v : ℝ × ℂ}
    (hv : v.2 ∈ ball (0 : ℂ) 2) : arcMap j P₀ Q₀ =ᶠ[𝓝 v] arcMap j P Q :=
  eventually_of_mem (continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hv))
    fun _ hw => arcMap_congr_discs h (ball_subset_closedBall hw)

/-- **A handle map is one for glueing discs which agree with its own on the closed discs of
radius `2`.** -/
theorem IsHandleMap.congr_discs {W : BordismB S.surface S'.surface}
    {j : ℝ → S.surface.carrier → W.carrier} (hj : IsHandleMap G W P Q j)
    (hd : IsGlueingDiscs c P₀ Q₀) (h : ∀ z ∈ closedBall (0 : ℂ) 2, P₀ z = P z ∧ Q₀ z = Q z) :
    IsHandleMap G W P₀ Q₀ j := by
  obtain ⟨-, hc, hs, hiff, hreg, harc, hin, hout, hopen⟩ := hj
  have hball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 2 → P₀ z = P z ∧ Q₀ z = Q z := fun hz =>
    h _ (ball_subset_closedBall hz)
  refine ⟨hd, hc, hs, fun t ht t' ht' x x' => (hiff t ht t' ht' x x').trans (or_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun z => and_congr_right fun hz => ?_)))),
    hreg, fun v hv => ?_, hin, ?_, fun y hy z hz hz0 => ?_⟩
  · have hz2 := closedBall_subset_closedBall one_le_two hz
    have hz2' : starRingEnd ℂ z ∈ closedBall (0 : ℂ) 2 := by simpa using hz2
    rw [(h _ hz2).1, (h _ hz2').2]
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (harc v hv)
      (arcMap_eventuallyEq_discs h (ball_subset_ball one_le_two hv.2)).symm
  · rw [show P₀ '' ball 0 2 = P '' ball 0 2 from image_congr fun z hz => (hball hz).1,
      show Q₀ '' ball 0 2 = Q '' ball 0 2 from image_congr fun z hz => (hball hz).2]
    exact hout
  · have ho : openDisc z ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff, openDisc, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz0)]
      linarith [mem_ball_zero_iff.1 hz]
    rw [(hball hz).1, (hball hz).2, (h _ ho).1, (h _ ho).2]
    exact hopen y hy z hz hz0

/-- The figure of a handle sees its discs on radius `2` only. -/
theorem handleFigure_congr_discs {C : Type u} [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] (R : DecoratedSurface C)
    (j : ℝ → R.surface.carrier → Z) {P Q P₀ Q₀ : ℂ → R.surface.carrier}
    (h : ∀ z ∈ closedBall (0 : ℂ) 2, P₀ z = P z ∧ Q₀ z = Q z) {V V' : C} (φ : V ⟶ V'ᘁ) :
    handleFigure R j P₀ Q₀ φ = handleFigure R j P Q φ := by
  have hd : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P₀ Q₀) (t, 0) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) := fun t =>
    (arcMap_eventuallyEq_discs h (mem_ball_self two_pos)).mfderiv_eq
  have hv : ∀ t : ℝ, arcMap j P₀ Q₀ (t, 0) = arcMap j P Q (t, 0) := fun t =>
    arcMap_congr_discs h (mem_closedBall_self two_pos.le)
  have hu : (fun u : RibbonGraphB.unitSquare => arcMap j P₀ Q₀
      ((1 + (u : ℝ × ℝ).2) / 3, ((u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I)) =
      fun u : RibbonGraphB.unitSquare => arcMap j P Q
      ((1 + (u : ℝ × ℝ).2) / 3, ((u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I) := by
    funext u
    refine arcMap_congr_discs h ?_
    rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_le]
    obtain ⟨h₁, h₂⟩ := u.2.1
    constructor <;> linarith
  simp only [handleFigure, hd, hu]
  refine Prod.ext (Set.ext fun z => ?_) rfl
  simp only [mem_union, mem_ofPred_eq]
  refine or_congr (or_congr Iff.rfl ?_) ?_ <;>
    refine exists_congr fun t => and_congr_right fun _ => exists_congr fun a =>
      and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ =>
        exists_congr fun e => ⟨fun hz => hz.trans (Sigma.ext (hv t) HEq.rfl),
          fun hz => hz.trans (Sigma.ext (hv t).symm HEq.rfl)⟩

end Congr

namespace Separation

open FarTopology.ConformalBlocks.Skein

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

section Moved

variable {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

/-- A cylinder over the identity followed by one of a diffeomorphism between the models of two
families, homotopic to the identity, has the map of a cylinder of that diffeomorphism. -/
theorem exists_cylinder_comp (hZ : IsGraphFunctor obj map μ η) {S : MarkedSurface}
    {D₀ D : DiscFamily S} {δ : SurfaceDecoration S} {col : S.points → C}
    {h : ParametrizedSurface.DiscHomeo (S := D₀.parametrized) (T := D.parametrized)
      (_root_.Equiv.refl _)}
    {d : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hd : D₀.model.Represents D.model h d)
    (hid : (ContinuousMap.id S.surface.carrier).Homotopic ⟨d, d.continuous⟩)
    {A₀ : DecoratedCobordism (δ.decorate col univ) (D₀.model.decorate col)}
    (hA₀ : A₀.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    {N : DecoratedCobordism (D₀.model.decorate col) (D.model.decorate col)}
    (hN : N.IsMappingCylinder d) :
    ∃ X : DecoratedCobordism (δ.decorate col univ) (D.model.decorate col),
      X.IsMappingCylinder d ∧ map X = map A₀ ≫ map N := by
  obtain ⟨X, hX, hXe⟩ := comp_of_sameRays (R := δ.decorate col univ)
    (S := D₀.model.decorate col) (T := D.model.decorate col) (g := d) hd.preserves
    (by
      show D₀.model.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        (⟨d, d.continuous⟩ : C(S.surface.carrier, S.surface.carrier))) = D.model.lagrangian
      rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hid, singularCohomologyB.map_id,
        D₀.lagrangian_model, D.lagrangian_model]
      exact Submodule.comap_id _)
    ((hd.image_marks col).symm ▸
      ⟨fun m hm => ⟨m, hm, rfl, rfl, rfl, 1, one_pos, (one_smul ℝ _).symm⟩,
        fun m hm => ⟨m, hm, rfl, rfl, rfl, 1, one_pos, (one_smul ℝ _).symm⟩⟩)
    hZ (f := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (φ := map A₀) (ψ := map N)
    ⟨A₀, hA₀, rfl⟩ ⟨N, hN, rfl⟩
  exact ⟨X, hX, hXe⟩

end Moved

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}

omit [MonoidalLinear ℂ C] in
/-- **A coupon as a pairing.**  In a theory which respects evaluations, handle cobordisms of a
gluing with a coupon give the gluing morphism of some pairing. -/
theorem exists_map_glueClass_eq_glueMor (hθ : TensorCat.IsRibbon θ) (hev : RespectsEval θ Th)
    {S T : ParametrizedSurface} {a b : S.index} (G : ParametrizedSurface.Gluing S a b T)
    {lS : S.index → C} {l : T.index → C} (hl : ∀ j, lS (G.keep j) = l j)
    (f : lS a ⟶ (lS b)ᘁ) {X : SmoothModel S} {Y : SmoothModel T}
    {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}
    (hW : IsHandle G X Y
      (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f) W) :
    ∃ c : lS b ⊗ lS a ⟶ 𝟙_ C, ∀ x : Th.functor.obj ⟨(model S).decorate lS⟩,
      Th.functor.map (glueClass (model S) (model T) hW) x =
        Th.functor.map (glueMor G rfl rfl hl c) x := by
  obtain ⟨c', rfl⟩ := mate_surjective (lS b) (lS a) f
  have hW' : IsHandle (swapGluing (swapGluing G)) X Y
      (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) (mate c')) W :=
    hW.congr_gluing (fun _ _ => rfl) rfl
  obtain ⟨R, Φ, K, -, hR, hK, hKc, hfix, hdet, hfig⟩ := exists_turned hθ (mate c')
  replace hfig := columnFigure_turned _ R Φ hK hKc hfix hfig
  refine ⟨(θ.hom.app (lS b) ▷ lS a) ≫ (β_ (lS b) (lS a)).hom ≫ c', fun x => ?_⟩
  have e : glueClass (model S) (model T) hW = glueMor (swapGluing G) rfl rfl hl c' :=
    glueMor_eq (swapGluing G) rfl rfl hl c' hW'
  rw [e]
  exact hev.map_glueMor_swap G (swapGluing G) (fun _ _ => rfl) rfl rfl rfl hl hl c'
    (eval_turnedExpr θ c' hR) Φ hK hKc hfix hdet hfig x

variable {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {D : DiscFamily S} {D' : DiscFamily S'}

omit [MonoidalLinear ℂ C] in
/-- **A handle cobordism is a gluing morphism.**  Conjugated by cylinders over the identity and
changes of model, the map of a handle cobordism of a glueing is that of the gluing morphism of
some pairing of the colours, for any family of discs which fits the glueing. -/
theorem exists_map_handle_eq_glueMor (hθ : TensorCat.IsRibbon θ)
    (hZ : IsGraphFunctor obj map μ η)
    (e : ∀ S : DecoratedSurface C, Th.functor.obj ⟨S⟩ ≃ₗ[ℂ] obj S)
    (he : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible) x,
      e T (Th.functor.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x) = (map M).hom (e S x))
    (hev : RespectsEval θ Th) (hD : IsGlueingFamily G D D')
    {δ : SurfaceDecoration S} {δ' : SurfaceDecoration S'} {col : S.points → C}
    {col' : S'.points → C} (hcol : ∀ y, col (G.keep y) = col' y) (f : col p ⟶ (col q)ᘁ)
    {M : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ)}
    (hM : IsHandleCobordism G f M)
    {A : DecoratedCobordism (D.model.decorate col) (δ.decorate col univ)}
    (hA : A.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    {B : DecoratedCobordism (D'.model.decorate col') (δ'.decorate col' univ)}
    (hB : B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞)) :
    ∃ k : col q ⊗ col p ⟶ 𝟙_ C,
      ∀ x : Th.functor.obj ⟨(model D.parametrized).decorate col⟩,
        (map M).hom ((map A).hom (e _ (Th.functor.map (cylinderMor (model D.parametrized) D.model
          (ParametrizedSurface.Morphism.id _) col) x))) =
        (map B).hom (e _ (Th.functor.map (glueMor hD.gluing (lS := col) rfl rfl hcol k ≫
          cylinderMor (model D'.parametrized) D'.model
            (ParametrizedSurface.Morphism.id _) col') x)) := by
  obtain ⟨hw, P, Q, j, hj, hfigM⟩ := hM
  obtain ⟨D₀, D₀', H, hH, hD₀, hagree, hdisc, hdisc'⟩ := exists_movedFamily hD hj.1
  obtain ⟨W₀, hW₀, hsq⟩ := hD₀.exists_isHandle hcol f hw (hj.congr_discs hD₀.discs hagree)
    (hfigM.trans (handleFigure_congr_discs (δ.decorate col {p, q}ᶜ) j (P := P) (Q := Q)
      (P₀ := D₀.disc p) (Q₀ := D₀.disc q) hagree f).symm)
  -- the stage at time one on the surface
  obtain ⟨Φ, hΦ⟩ := hH.exists_stages G.isGlueingMap
  set d := (Φ 1).1
  let hd : ParametrizedSurface.DiscHomeo (S := D₀.parametrized) (T := D.parametrized)
      (_root_.Equiv.refl _) :=
    ⟨d.toHomeomorph, (preserves_iff_homeomorphPreserves d).1 (Φ 1).2.1,
      fun x z _ => (hΦ 1 _).trans (hdisc x _)⟩
  have hrep : D₀.model.Represents D.model hd d :=
    ⟨⟨fun a => d a.2, d.continuous.comp continuous_snd⟩, fun _ => d.bijective, fun _ => rfl,
      fun _ => rfl, fun _ => Eventually.of_forall fun _ _ => rfl⟩
  have hidd : (ContinuousMap.id S.surface.carrier).Homotopic ⟨d, d.continuous⟩ :=
    ⟨⟨⟨fun a => H (a.1 : ℝ) a.2, hH.contMDiff.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
      fun x => hH.zero x, fun x => (hΦ 1 x).symm⟩⟩
  -- its lift to the glued surface
  obtain ⟨K, hK, hinv⟩ := hH.exists_symm
  have hbij : ∀ t : ℝ, Bijective (hH.lift G t) := fun t => bijective_iff_has_inverse.2
    ⟨hK.lift G t, hH.lift_leftInverse G (fun t x => (hinv t x).1) t,
      hK.lift_leftInverse G (fun t x => (hinv t x).2) t⟩
  let g : S'.surface.carrier ≃ₜ S'.surface.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := _root_.Equiv.ofBijective _ (hbij 1))
      ((hH.continuous_lift G).comp (continuous_const.prodMk continuous_id))
  let F₁ : C(I × S'.surface.carrier, S'.surface.carrier) :=
    ⟨fun a => hH.lift G (a.1 : ℝ) a.2, (hH.continuous_lift G).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  let hg : ParametrizedSurface.DiscHomeo (S := D₀'.parametrized) (T := D'.parametrized)
      (_root_.Equiv.refl _) :=
    ⟨g, homeomorphPreserves_of_path (b := Homeomorph.refl _)
        (Manifold.Orientation.homeomorphPreserves_id _) F₁ (fun t => hbij (t : ℝ))
        (hH.lift_zero G) (fun _ => rfl), fun y z _ => hdisc' y _⟩
  obtain ⟨d', N', hrep', hN'⟩ := exists_cylinder_represents D₀'.model D'.model hg 0 col'
  obtain ⟨F₂, hF₂, h20, h21, h2fix⟩ := id hrep'
  let Fh₁ : ContinuousMap.Homotopy (ContinuousMap.id S'.surface.carrier)
      (g : C(S'.surface.carrier, S'.surface.carrier)) :=
    ⟨F₁, hH.lift_zero G, fun _ => rfl⟩
  let Fh₂ : ContinuousMap.Homotopy (g : C(S'.surface.carrier, S'.surface.carrier))
      (⟨d', d'.continuous⟩ : C(S'.surface.carrier, S'.surface.carrier)) :=
    ⟨F₂, h20, h21⟩
  -- the morphisms of the parametrised surfaces and their cylinders
  let mf : ParametrizedSurface.Morphism D₀.parametrized D.parametrized :=
    ⟨_root_.Equiv.refl _, Quot.mk _ hd, 0⟩
  let mg : ParametrizedSurface.Morphism D₀'.parametrized D'.parametrized :=
    ⟨_root_.Equiv.refl _, Quot.mk _ hg, 0⟩
  obtain ⟨N, hN⟩ := IsWeightedCylinder.exists_of_image_marks
    (S := D₀.model.decorate col) (T := D.model.decorate col) hrep.preserves
    (hrep.image_marks col) 0
  have hNc : N.IsMappingCylinder d := by
    obtain ⟨hc, hw⟩ := hN
    cases N; cases hw; exact hc
  have hN'c : N'.IsMappingCylinder d' := by
    obtain ⟨hc, hw⟩ := hN'
    cases N'; cases hw; exact hc
  obtain ⟨Y, W', hW'⟩ := exists_handle hD.gluing D.model (lS := col) rfl rfl hcol f
  have hnat := glueClass_natural (f := mf) (g := mg) (G := hD₀.gluing) (G' := hD.gluing)
    (X := D₀.model) (Y := D₀'.model) (X' := D.model) (Y' := Y) (lS' := col) (l' := col')
    (hf := hd.1) (hg := hg.1) ⟨hd.2, rfl⟩ ⟨hg.2, rfl⟩
    (fun x hx => (hH.lift_gluingMap hD₀.discs hD.discs hdisc
      (IsGlueingFamily.notMem_of_body hx)).trans
        (congrArg (G.gluingMap (D.disc p) (D.disc q)) (hΦ 1 x).symm))
    rfl rfl (fun _ => rfl) rfl hW₀ hW' hW₀.carriesLagrangians hW'.carriesLagrangians
    D₀.model D₀'.model D.model D'.model
  rw [cylinderMor_eq_homMk mf col rfl hrep hN, cylinderMor_eq_homMk mg col' rfl hrep' hN'] at hnat
  have hW₀e : glueClass D₀.model D₀'.model hW₀ = Cob.homMk
      (S := (⟨D₀.model.decorate col⟩ : Cob (cobordismLaws C)))
      (T := ⟨D₀'.model.decorate col'⟩) W₀ hW₀.isAdmissible := by
    refine (congrArg₂ (fun a b => a ≫ Cob.homMk
      (S := (⟨D₀.model.decorate col⟩ : Cob (cobordismLaws C)))
      (T := ⟨D₀'.model.decorate col'⟩) W₀ hW₀.isAdmissible ≫ b)
      (cylinderMor_id D₀.model col) (cylinderMor_id D₀'.model col')).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  replace hnat := hnat.trans (congrArg (fun m => m ≫ Cob.homMk
    (S := (⟨D₀'.model.decorate col'⟩ : Cob (cobordismLaws C))) (T := ⟨D'.model.decorate col'⟩) N'
    hN'.isAdmissible) hW₀e)
  -- cylinders of the moved families are those of the given one
  obtain ⟨A₀, hA₀⟩ := D₀.exists_cylinder δ col
  obtain ⟨B₀, hB₀⟩ := D₀'.exists_cylinder δ' col'
  obtain ⟨A₁, hA₁⟩ := D.exists_cylinder δ col
  obtain ⟨B₁, hB₁⟩ := D'.exists_cylinder δ' col'
  obtain ⟨X, hX, hXe⟩ := exists_cylinder_comp hZ hrep hidd hA₀ hNc
  obtain ⟨X', hX', hXe'⟩ := exists_cylinder_comp hZ hrep' ⟨Fh₁.trans Fh₂⟩ hB₀ hN'c
  have hA₁X : map A₁ = map X := by
    have h1 : A₁.IsMappingCylinder d := by
      have := trans_isotopy hA₁ (fun t => (Φ t).1)
        (hH.contMDiff.congr fun a => hΦ a.1 a.2) (fun x => (hΦ 0 x).trans (hH.zero x))
        (fun t m hm => ?_) fun t m hm => ?_
      · exact this
      all_goals obtain ⟨x, rfl⟩ : ∃ x : S.points, D.model.mark x (col x) = m := hm
      · show (Φ t).1 (D.disc x (Complex.I * 0)) = D.disc x (Complex.I * 0)
        rw [mul_zero, (D.isMarkedDisc x).1, hΦ, hH.apply_point]
      · obtain ⟨hne, hray⟩ := (D.isMarkedDisc x).2.2.2.2.1
        obtain ⟨a, ha, ea⟩ := hH.exists_pos_pushAt G.isGlueingMap t x hne hray
        refine ⟨a, ha, ?_⟩
        show (mfderiv (𝓡 2) (𝓡 2) (Φ t).1 (D.disc x (Complex.I * 0)) (D.model.framing x) :
          EuclideanSpace ℝ (Fin 2)) = a • (D.model.framing x : EuclideanSpace ℝ (Fin 2))
        rw [D.framing_model, mul_zero, (D.isMarkedDisc x).1,
          show (⇑(Φ t).1 : S.surface.carrier → S.surface.carrier) = H t from funext (hΦ t)]
        exact ea
    exact hZ.map_congr _ _ (h1.isDiffeomorphic hX)
  have hB₁X : map B₁ = map X' := by
    obtain ⟨U, hU, hUP, hUfix⟩ := hH.exists_lift_fixed G
    refine hZ.map_congr _ _ (isDiffeomorphic_of_isotopy hB₁ hX' (Fh₁.trans Fh₂).toContinuousMap
      (fun t => ?_) (fun x => (Fh₁.trans Fh₂).map_zero_left x)
      (fun x => (Fh₁.trans Fh₂).map_one_left x)
      (U := U ∩ interior {x | ∀ t, F₂ (t, x) = x}) (hU.inter isOpen_interior) ?_ fun t x hx => ?_)
    · show Bijective fun x => (Fh₁.trans Fh₂) (t, x)
      simp only [ContinuousMap.Homotopy.trans_apply]
      split_ifs with ht
      · exact hbij _
      · exact hF₂ ⟨2 * (t : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨y, rfl⟩ : ∃ y : S'.points, D'.model.mark y (col' y) = m := hm
      have hy : D'.disc y (Complex.I * 0) = y := by rw [mul_zero]; exact (D'.isMarkedDisc y).1
      have hy₀ : D₀'.disc y (Complex.I * 0) = y := by rw [mul_zero]; exact (D₀'.isMarkedDisc y).1
      show D'.disc y (Complex.I * 0) ∈ _
      rw [hy]
      refine ⟨hUP y, mem_interior_iff_mem_nhds.2 ?_⟩
      have hev' : ∀ᶠ x in 𝓝 (D₀'.disc y (Complex.I * 0)), ∀ t, F₂ (t, x) = F₂ (0, x) := h2fix y
      rw [hy₀] at hev'
      filter_upwards [hev', hU.mem_nhds (hUP y)] with x hx hxU t
      exact (hx t).trans ((h20 x).trans (hUfix 1 x hxU))
    · show (Fh₁.trans Fh₂) (t, x) = x
      simp only [ContinuousMap.Homotopy.trans_apply]
      split_ifs with ht
      · exact hUfix _ x hx.1
      · exact (interior_subset hx.2 _ : _)
  obtain ⟨k, hk⟩ := exists_map_glueClass_eq_glueMor hθ hev hD.gluing (lS := col) hcol f hW'
  refine ⟨k, fun x => ?_⟩
  -- changes of model
  have hid := glueClass_natural (f := ParametrizedSurface.Morphism.id D.parametrized)
    (g := ParametrizedSurface.Morphism.id D'.parametrized) (G := hD.gluing) (G' := hD.gluing)
    (hf := Homeomorph.refl _) (hg := Homeomorph.refl _) ⟨ParametrizedSurface.isDiscHomeo_refl, rfl⟩
    ⟨ParametrizedSurface.isDiscHomeo_refl, rfl⟩ (fun _ _ => rfl) rfl rfl (fun _ => rfl) rfl
    (lS' := col) (l' := col') hW' hW' hW'.carriesLagrangians hW'.carriesLagrangians
    (model D.parametrized) (model D'.parametrized) D.model D'.model
  have hcomp : ∀ {X₁ X₂ X₃ : Cob (cobordismLaws C)} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃)
      (z : Th.functor.obj X₁),
      Th.functor.map (a ≫ b) z = Th.functor.map b (Th.functor.map a z) := fun a b z => by
    rw [Functor.map_comp]
    rfl
  refine Eq.trans ?_ (congrArg (fun z => (map B).hom (e _ z)) ((hcomp _ _ x).trans
    ((congrArg _ (hk x).symm).trans (((hcomp _ _ x).symm.trans (congrArg
      (fun m => Th.functor.map m x) hid.symm)).trans (hcomp _ _ x))))).symm
  suffices key : ∀ v : Th.functor.obj ⟨D.model.decorate col⟩, (map M).hom ((map A).hom (e _ v)) =
      (map B).hom (e _ (Th.functor.map (glueClass D.model D'.model hW') v)) from key _
  intro v
  -- the value through the moved family
  obtain ⟨hA₁A, hAA₁⟩ := D.map_comp_cylinders hZ δ col hA₁ hA
  obtain ⟨hB₁B, -⟩ := D'.map_comp_cylinders hZ δ' col' hB₁ hB
  set v₀ := (map A).hom (e _ v)
  have hv : v = Th.functor.map (Cob.homMk (S := (⟨D₀.model.decorate col⟩ : Cob (cobordismLaws C)))
      (T := ⟨D.model.decorate col⟩) N hN.isAdmissible) ((e _).symm ((map A₀).hom v₀)) := by
    refine (e _).injective ?_
    rw [he, LinearEquiv.apply_symm_apply]
    show _ = (map A₀ ≫ map N).hom v₀
    rw [← hXe, ← hA₁X]
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hAA₁) (e _ v)).symm
  rw [hv]
  have hnat' := congrArg (fun m => Th.functor.map m ((e _).symm ((map A₀).hom v₀))) hnat
  refine Eq.trans ?_ (congrArg (fun z => (map B).hom (e _ z))
    (((hcomp _ _ _).symm.trans hnat').trans (hcomp _ _ _))).symm
  refine Eq.trans ?_ (congrArg (map B).hom ((he N' hN'.isAdmissible _).trans
    (congrArg (map N').hom ((he W₀ hW₀.isAdmissible _).trans
      (congrArg (map W₀).hom ((e _).apply_symm_apply _)))))).symm
  show _ = (map B).hom ((map N').hom ((map A₀ ≫ map W₀).hom v₀))
  rw [hsq hZ hA₀ hB₀]
  show _ = (map B).hom ((map B₀ ≫ map N').hom ((map M).hom v₀))
  rw [← hXe', ← hB₁X]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hB₁B) _).symm

end Separation

end FarTopology.ConformalBlocks

end
