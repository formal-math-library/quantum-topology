/-
Two handles may be added in either order.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Comm.Existence
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Comm.Families
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Comm.Square
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Natural

/-!
# Handle cobordisms of commuting glueings

For two glueings at disjoint pairs of points made in either order any handle cobordisms have, in
the field theory of a modular category, one composite map in either order: handle cobordisms of
one glueing have one map, so they may be taken along one set of discs.

## Main results

* `FarTopology.ConformalBlocks.Skein.map_handle_comm`.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR
open Set
open scoped Manifold ContDiff

noncomputable section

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

/-- **Handle cobordisms of commuting glueings for given colours**: the two orders give one map,
up to a cylinder over the identity. -/
theorem map_handle_comm_colours (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hZ : ReshetikhinTuraev.IsGraphTQFT ℂ θ r obj map μ η)
    (h : Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁) {δ : SurfaceDecoration S} {δ₁ : SurfaceDecoration S₁}
    {δ₂ : SurfaceDecoration S₂} {δ₁₂ : SurfaceDecoration S₁₂} {col col' : S.points → C}
    {col₁ : S₁.points → C} {col₂ : S₂.points → C} {col₁₂ : S₁₂.points → C} (hcol : col = col')
    (h₁ : ∀ y, col (G₁.keep y) = col₁ y) (h₁₂ : ∀ y, col₁ (G₁₂.keep y) = col₁₂ y)
    (h₂ : ∀ y, col' (G₂.keep y) = col₂ y) (h₂₁ : ∀ y, col₂ (G₂₁.keep y) = col₁₂ y)
    {V V' U U' : C} (f : V ⟶ V'ᘁ) (g : U ⟶ U'ᘁ) (ep : col p = V) (eq : V' = col q)
    (ea₁ : col₁ a₁ = U) (eb₁ : U' = col₁ b₁) (ea : col' a = U) (eb : U' = col' b)
    (ep₂ : col₂ p₂ = V) (eq₂ : V' = col₂ q₂)
    {M₁ : DecoratedCobordism (δ.decorate col univ) (δ₁.decorate col₁ univ)}
    (hM₁ : IsHandleCobordism G₁ (eqToHom ep ≫ f ≫ eqToHom (congrArg (fun Z : C => Zᘁ) eq)) M₁)
    {M₁₂ : DecoratedCobordism (δ₁.decorate col₁ univ) (δ₁₂.decorate col₁₂ univ)}
    (hM₁₂ : IsHandleCobordism G₁₂
      (eqToHom ea₁ ≫ g ≫ eqToHom (congrArg (fun Z : C => Zᘁ) eb₁)) M₁₂)
    {M₂ : DecoratedCobordism (δ.decorate col' univ) (δ₂.decorate col₂ univ)}
    (hM₂ : IsHandleCobordism G₂ (eqToHom ea ≫ g ≫ eqToHom (congrArg (fun Z : C => Zᘁ) eb)) M₂)
    {M₂₁ : DecoratedCobordism (δ₂.decorate col₂ univ) (δ₁₂.decorate col₁₂ univ)}
    (hM₂₁ : IsHandleCobordism G₂₁
      (eqToHom ep₂ ≫ f ≫ eqToHom (congrArg (fun Z : C => Zᘁ) eq₂)) M₂₁)
    {A : DecoratedCobordism (δ.decorate col univ) (δ.decorate col' univ)}
    (hA : A.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    map M₁ ≫ map M₁₂ = map A ≫ map M₂ ≫ map M₂₁ := by
  subst hcol ep eq ea eb
  rw [show map A = 𝟙 _ from hZ.1.map_id _ A hA, Category.id_comp]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hM₁ hM₂
  obtain ⟨D, D₁, D₂, D₁₂, hp, hpa, ha, hap, ⟨K₁, eP, eQ⟩, ⟨K₁₂, eA₁, eB₁⟩, ⟨K₂, eA, eB⟩,
    ⟨K₂₁, eP₂, eQ₂⟩, hfun⟩ := exists_commutingFamilies h
  obtain ⟨N₁, hN₁⟩ := hp.exists_handleCobordism (δ := δ) (δ' := δ₁) h₁ f (eP ▸ eQ ▸ K₁.isHandleMap)
  obtain ⟨N₁₂, hN₁₂⟩ := hpa.exists_handleCobordism (δ := δ₁) (δ' := δ₁₂) h₁₂
    (eqToHom ea₁ ≫ g ≫ eqToHom (congrArg (fun Z : C => Zᘁ) eb₁)) (eA₁ ▸ eB₁ ▸ K₁₂.isHandleMap)
  obtain ⟨N₂, hN₂⟩ := ha.exists_handleCobordism (δ := δ) (δ' := δ₂) h₂ g (eA ▸ eB ▸ K₂.isHandleMap)
  obtain ⟨N₂₁, hN₂₁⟩ := hap.exists_handleCobordism (δ := δ₂) (δ' := δ₁₂) h₂₁
    (eqToHom ep₂ ≫ f ≫ eqToHom (congrArg (fun Z : C => Zᘁ) eq₂)) (eP₂ ▸ eQ₂ ▸ K₂₁.isHandleMap)
  rw [hM₁.map_eq hZ.1 ⟨hN₁.1, _, _, hN₁.2⟩, hM₁₂.map_eq hZ.1 ⟨hN₁₂.1, _, _, hN₁₂.2⟩,
    hM₂.map_eq hZ.1 ⟨hN₂.1, _, _, hN₂.2⟩, hM₂₁.map_eq hZ.1 ⟨hN₂₁.1, _, _, hN₂₁.2⟩]
  exact map_handle_comp_comm hθ hr hZ hp hpa ha hap (Subtype.ext h.collapse_a)
    (Subtype.ext h.collapse_b) (Subtype.ext h.collapse_p) (Subtype.ext h.collapse_q)
    (keep_keep_eq h) hfun h₁ h₁₂ h₂ h₂₁ f g ea₁ eb₁ ep₂ eq₂ hN₁ hN₁₂ hN₂ hN₂₁

variable {Λ : Type} [ModularFunctor.LabelSet Λ] [Finite Λ] {col : Λ → C}
  {δ : ∀ S, SurfaceDecoration S}
  {φ : ∀ a : Λ, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ}

omit [Finite Λ] in
/-- **Two handles may be added in either order**, on the summand of two labels. -/
theorem map_handle_comm (hθ : TensorCat.IsModular ℂ θ) (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hZ : ReshetikhinTuraev.IsGraphTQFT ℂ θ r obj map μ η)
    (h : Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁) {l : S₁₂.points → Λ} {i j : Λ}
    {ι : Labeled.mk S (G₁.label (G₁₂.label l j) i) ⟶ Labeled.mk S (G₂.label (G₂₁.label l i) j)}
    (hι : ι.toMorphism = Morphism.id S)
    {M₁ : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G₁.label (G₁₂.label l j) i)))
      (decorationOf δ col (Labeled.mk S₁ (G₁₂.label l j)))}
    (hM₁ : IsHandleCobordism G₁ (δ := δ S) (δ' := δ S₁)
      (col := fun x => col (G₁.label (G₁₂.label l j) i x))
      (col' := fun y => col (G₁₂.label l j y))
      (eqToHom (congrArg col (G₁.label_left (G₁₂.label l j) i)) ≫ (φ i).hom ≫
        eqToHom (congrArg (fun b => (col b)ᘁ) (G₁.label_right (G₁₂.label l j) i).symm)) M₁)
    {M₁₂ : DecoratedCobordism (decorationOf δ col (Labeled.mk S₁ (G₁₂.label l j)))
      (decorationOf δ col (Labeled.mk S₁₂ l))}
    (hM₁₂ : IsHandleCobordism G₁₂ (δ := δ S₁) (δ' := δ S₁₂)
      (col := fun x => col (G₁₂.label l j x)) (col' := fun y => col (l y))
      (eqToHom (congrArg col (G₁₂.label_left l j)) ≫ (φ j).hom ≫
        eqToHom (congrArg (fun b => (col b)ᘁ) (G₁₂.label_right l j).symm)) M₁₂)
    {M₂ : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G₂.label (G₂₁.label l i) j)))
      (decorationOf δ col (Labeled.mk S₂ (G₂₁.label l i)))}
    (hM₂ : IsHandleCobordism G₂ (δ := δ S) (δ' := δ S₂)
      (col := fun x => col (G₂.label (G₂₁.label l i) j x))
      (col' := fun y => col (G₂₁.label l i y))
      (eqToHom (congrArg col (G₂.label_left (G₂₁.label l i) j)) ≫ (φ j).hom ≫
        eqToHom (congrArg (fun b => (col b)ᘁ) (G₂.label_right (G₂₁.label l i) j).symm)) M₂)
    {M₂₁ : DecoratedCobordism (decorationOf δ col (Labeled.mk S₂ (G₂₁.label l i)))
      (decorationOf δ col (Labeled.mk S₁₂ l))}
    (hM₂₁ : IsHandleCobordism G₂₁ (δ := δ S₂) (δ' := δ S₁₂)
      (col := fun x => col (G₂₁.label l i x)) (col' := fun y => col (l y))
      (eqToHom (congrArg col (G₂₁.label_left l i)) ≫ (φ i).hom ≫
        eqToHom (congrArg (fun b => (col b)ᘁ) (G₂₁.label_right l i).symm)) M₂₁)
    {A : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G₁.label (G₁₂.label l j) i)))
      (decorationOf δ col (Labeled.mk S (G₂.label (G₂₁.label l i) j)))}
    (hA : IsMorphismCobordism δ col ι A) :
    map M₁ ≫ map M₁₂ = map A ≫ map M₂ ≫ map M₂₁ := by
  let h₀ : Morphism.MarkedDiffeo S S :=
    ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Morphism.isMarkedDiffeo_refl S⟩
  have hc : Quot.mk _ h₀ = ι.toMorphism.isotopyClass := by rw [hι]; rfl
  have hl := ι.preservesLabels h₀ hc
  obtain ⟨hwA, k, hk, hcyl⟩ := hA
  have hw : A.weight = 0 := by rw [hwA, hι]; rfl
  have hcyl' := isMappingCylinder_of_isotopic (Morphism.mk_eq_mk_iff.1 (hk.trans hc.symm)) hcyl
  rw [show ({ A with weight := 0 } : DecoratedCobordism _ _) = A by rw [← hw]] at hcyl'
  exact map_handle_comm_colours hθ hr hZ h (funext fun x => congrArg col (hl x).symm)
    (fun y => congrArg col (G₁.label_collapse _ i y (G₁.keep y) rfl))
    (fun y => congrArg col (G₁₂.label_collapse _ j y (G₁₂.keep y) rfl))
    (fun y => congrArg col (G₂.label_collapse _ j y (G₂.keep y) rfl))
    (fun y => congrArg col (G₂₁.label_collapse _ i y (G₂₁.keep y) rfl)) (φ i).hom (φ j).hom
    _ (congrArg col (G₁.label_right (G₁₂.label l j) i).symm)
    _ (congrArg col (G₁₂.label_right l j).symm)
    _ (congrArg col (G₂.label_right (G₂₁.label l i) j).symm)
    _ (congrArg col (G₂₁.label_right l i).symm) hM₁ hM₁₂ hM₂ hM₂₁ hcyl'

end FarTopology.ConformalBlocks.Skein

end
