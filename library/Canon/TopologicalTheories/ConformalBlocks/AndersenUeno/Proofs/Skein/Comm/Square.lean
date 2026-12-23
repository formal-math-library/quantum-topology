/-
The square of the handle cobordisms of two commuting glueings.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.HandleClass
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Transfer
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Sphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Comm

/-!
# Handle cobordisms of commuting glueings in a field theory

Let two glueings at disjoint pairs of points be made in either order, with families of discs
which fit all four of them and whose gluing maps compose to one.  Handle cobordisms along these
discs, with one morphism for each of the two arcs, have the same composite map in the field
theory of a modular category in either order.

## Main results

* `FarTopology.ConformalBlocks.Skein.map_handle_comp_comm`.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR
open BordismPresentation.ModularFunctor RibbonGraphB
open Set
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : ParametrizedSurface} {a b : S.index}

/-- A handle cobordism with a coupon, the colours of the feet written otherwise. -/
theorem IsHandle.coupon_eqToHom {G : ParametrizedSurface.Gluing S a b T} {X : SmoothModel S}
    {Y : SmoothModel T} {lS : S.index → C} {l : T.index → C} {V V' U U' : C}
    {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)} (e : V = U) (e' : U' = V')
    {g : U ⟶ U'ᘁ}
    (h : IsHandle G X Y (RibbonDiagramB.coupon (.of (V, true)) (.of (V', false))
      (eqToHom e ≫ g ≫ eqToHom (congrArg (fun Z : C => Zᘁ) e'))) W) :
    IsHandle G X Y (RibbonDiagramB.coupon (.of (U, true)) (.of (U', false)) g) W := by
  subst e e'
  simpa using h

end BordismPresentation.ModularFunctor

namespace FarTopology.ConformalBlocks.Skein

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {r : ℂ}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points} {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
  {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
  {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂}
  {D : DiscFamily S} {D₁ : DiscFamily S₁} {D₂ : DiscFamily S₂} {D₁₂ : DiscFamily S₁₂}
  {δ : SurfaceDecoration S} {δ₁ : SurfaceDecoration S₁} {δ₂ : SurfaceDecoration S₂}
  {δ₁₂ : SurfaceDecoration S₁₂} {col : S.points → C} {col₁ : S₁.points → C}
  {col₂ : S₂.points → C} {col₁₂ : S₁₂.points → C}

/-- **Two handles along one set of discs compose to one map in either order.** -/
theorem map_handle_comp_comm (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hZ : ReshetikhinTuraev.IsGraphTQFT ℂ θ r obj map μ η)
    (hp : IsGlueingFamily G₁ D D₁) (hpa : IsGlueingFamily G₁₂ D₁ D₁₂)
    (ha : IsGlueingFamily G₂ D D₂) (hap : IsGlueingFamily G₂₁ D₂ D₁₂)
    (hka : G₁.keep a₁ = a) (hkb : G₁.keep b₁ = b) (hkp : G₂.keep p₂ = p) (hkq : G₂.keep q₂ = q)
    (hkeep : ∀ y, G₁.keep (G₁₂.keep y) = G₂.keep (G₂₁.keep y))
    (hfun : ∀ x ∈ D.parametrized.body,
      hpa.gluing.toFun (hp.gluing.toFun x) = hap.gluing.toFun (ha.gluing.toFun x))
    (h₁ : ∀ y, col (G₁.keep y) = col₁ y) (h₁₂ : ∀ y, col₁ (G₁₂.keep y) = col₁₂ y)
    (h₂ : ∀ y, col (G₂.keep y) = col₂ y) (h₂₁ : ∀ y, col₂ (G₂₁.keep y) = col₁₂ y)
    (f : col p ⟶ (col q)ᘁ) (g : col a ⟶ (col b)ᘁ)
    (ea : col₁ a₁ = col a) (eb : col b = col₁ b₁) (ep : col₂ p₂ = col p) (eq : col q = col₂ q₂)
    {M₁ : DecoratedCobordism (δ.decorate col univ) (δ₁.decorate col₁ univ)}
    (hM₁ : M₁.weight = 0 ∧ ∃ j, IsHandleMap G₁ M₁.toBordismB (D.disc p) (D.disc q) j ∧
      M₁.graph.figure =
        ConformalBlocks.handleFigure (δ.decorate col {p, q}ᶜ) j (D.disc p) (D.disc q) f)
    {M₁₂ : DecoratedCobordism (δ₁.decorate col₁ univ) (δ₁₂.decorate col₁₂ univ)}
    (hM₁₂ : M₁₂.weight = 0 ∧ ∃ j, IsHandleMap G₁₂ M₁₂.toBordismB (D₁.disc a₁) (D₁.disc b₁) j ∧
      M₁₂.graph.figure = ConformalBlocks.handleFigure (δ₁.decorate col₁ {a₁, b₁}ᶜ) j (D₁.disc a₁)
        (D₁.disc b₁) (eqToHom ea ≫ g ≫ eqToHom (congrArg (fun Z : C => Zᘁ) eb)))
    {M₂ : DecoratedCobordism (δ.decorate col univ) (δ₂.decorate col₂ univ)}
    (hM₂ : M₂.weight = 0 ∧ ∃ j, IsHandleMap G₂ M₂.toBordismB (D.disc a) (D.disc b) j ∧
      M₂.graph.figure =
        ConformalBlocks.handleFigure (δ.decorate col {a, b}ᶜ) j (D.disc a) (D.disc b) g)
    {M₂₁ : DecoratedCobordism (δ₂.decorate col₂ univ) (δ₁₂.decorate col₁₂ univ)}
    (hM₂₁ : M₂₁.weight = 0 ∧ ∃ j, IsHandleMap G₂₁ M₂₁.toBordismB (D₂.disc p₂) (D₂.disc q₂) j ∧
      M₂₁.graph.figure = ConformalBlocks.handleFigure (δ₂.decorate col₂ {p₂, q₂}ᶜ) j (D₂.disc p₂)
        (D₂.disc q₂) (eqToHom ep ≫ f ≫ eqToHom (congrArg (fun Z : C => Zᘁ) eq))) :
    map M₁ ≫ map M₁₂ = map M₂ ≫ map M₂₁ := by
  obtain ⟨w₁, j₁, hj₁, f₁⟩ := hM₁
  obtain ⟨w₁₂, j₁₂, hj₁₂, f₁₂⟩ := hM₁₂
  obtain ⟨w₂, j₂, hj₂, f₂⟩ := hM₂
  obtain ⟨w₂₁, j₂₁, hj₂₁, f₂₁⟩ := hM₂₁
  obtain ⟨W₁, hW₁, q₁⟩ := hp.exists_isHandle h₁ f w₁ hj₁ f₁
  obtain ⟨W₁₂, hW₁₂, q₁₂⟩ := hpa.exists_isHandle h₁₂ _ w₁₂ hj₁₂ f₁₂
  obtain ⟨W₂, hW₂, q₂'⟩ := ha.exists_isHandle h₂ g w₂ hj₂ f₂
  obtain ⟨W₂₁, hW₂₁, q₂₁⟩ := hap.exists_isHandle h₂₁ _ w₂₁ hj₂₁ f₂₁
  obtain ⟨A, hA⟩ := D.exists_cylinder δ col
  obtain ⟨B₁, hB₁⟩ := D₁.exists_cylinder δ₁ col₁
  obtain ⟨B₂, hB₂⟩ := D₂.exists_cylinder δ₂ col₂
  obtain ⟨B, hB⟩ := D₁₂.exists_cylinder δ₁₂ col₁₂
  obtain ⟨B', hB'⟩ := D₁₂.exists_cylinder_symm δ₁₂ col₁₂
  -- the composites of the handles between the models
  have hC := hW₁.comm hka hkb hkp hkq hkeep hfun (hW₁₂.coupon_eqToHom ea eb) hW₂
    (hW₂₁.coupon_eqToHom ep eq) hW₁.carriesLagrangians hW₂.carriesLagrangians
  replace hC := ((Category.comp_id _).symm.trans
    (congrArg (CategoryStruct.comp _) (cylinderMor_id (X := D₁₂.model) col₁₂).symm)).trans hC
  obtain ⟨Th, I, e, -, he, -, -⟩ := exists_graphTheory_of_isGraphTQFT hθ hr hZ
  have hW : map W₁ ≫ map W₁₂ = map W₂ ≫ map W₂₁ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := (e _).surjective x
    have key := congrArg (fun φ => e _ (Th.functor.map φ y)) hC
    rw [Functor.map_comp, Functor.map_comp] at key
    show (map W₁₂).hom ((map W₁).hom (e _ y)) = (map W₂₁).hom ((map W₂).hom (e _ y))
    refine Eq.trans ?_ (key.trans ?_)
    · rw [← he W₁ hW₁.isAdmissible, ← he W₁₂ hW₁₂.isAdmissible]
      rfl
    · rw [← he W₂ hW₂.isAdmissible, ← he W₂₁ hW₂₁.isAdmissible]
      rfl
  obtain ⟨hBB', -⟩ := D₁₂.map_comp_cylinders hZ.1 δ₁₂ col₁₂ hB hB'
  have hsq : (map M₁ ≫ map M₁₂) ≫ map B = (map M₂ ≫ map M₂₁) ≫ map B := by
    rw [Category.assoc, ← q₁₂ hZ.1 hB₁ hB, ← Category.assoc, ← q₁ hZ.1 hA hB₁, Category.assoc, hW,
      ← Category.assoc, q₂' hZ.1 hA hB₂, Category.assoc, q₂₁ hZ.1 hB₂ hB, ← Category.assoc]
  have h := congrArg (· ≫ map B') hsq
  simpa only [Category.assoc, hBB', Category.comp_id] using h

end FarTopology.ConformalBlocks.Skein

end
