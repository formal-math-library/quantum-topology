/-
The spaces of the standard marked spheres in Turaev's construction.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Transfer
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.DiscModel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.SphereIso
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.RespectsEval

/-!
# The spaces of the standard spheres

The standard marked sphere with `n` points has discs which make it a standard sphere with `n`
holes, the point numbered `n - 1 - k` at the hole `k`.  The balls with a coupon then identify the
morphisms from the unit into the product of the colours, read in this order, with the space of
the decorated sphere of any graph theory with the values of the surgery invariant, and so with the
space of a Turaev theory, for colours of any kind.

## Main definitions

* `FarTopology.ConformalBlocks.Skein.DiscFamily.readVec`: the vector of a morphism in the model.

## Main results

* `FarTopology.ConformalBlocks.Skein.DiscFamily.bijective_readVec`: it is bijective.
* `FarTopology.ConformalBlocks.Skein.DiscFamily.map_readVec`: it follows morphisms as the balls do.
* `FarTopology.ConformalBlocks.Skein.nonempty_readout`: the spaces of the standard spheres.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR Set
open BordismPresentation.ModularFunctor
open TensorCat (tensorWord)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.Skein

namespace DiscFamily

open ParametrizedSurface (StandardSphere Morphism)

section General

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}
  {S T : MarkedSurface} {n : ℕ} (D : DiscFamily S)

/-- **The vector of a morphism into the word** in the model of a family of discs: the ball with
the coupon, read in the discs. -/
def readVec (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th) (hproj : AllProjective C)
    (P : StandardSphere D.parametrized n) (l : S.points → C) :
    (𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k))) →ₗ[ℂ]
      Th.functor.obj ⟨D.model.decorate l⟩ :=
  (Th.functor.map
      (cylinderMor (BordismPresentation.ModularFunctor.model D.parametrized) D.model
        (Morphism.id D.parametrized) l)).hom.hom ∘ₗ
    sphereVec M hθ hproj P l

variable {D} in
/-- The vectors follow a morphism as the balls at the words do. -/
theorem map_readVec {D' : DiscFamily T} (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere D.parametrized n)
    (Q : StandardSphere D'.parametrized n) (f : Morphism D.parametrized D'.parametrized)
    (l : T.points → C) {u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (f.perm (P.order k)))}
    {v : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (Q.order k))}
    (key : Th.functor.map (cylinderMor (wordModel P) (wordModel Q) f l)
        (placedVec M hθ hproj P (fun i => l (f.perm i)) _
          (boundary_wordRow_ofFn P fun i => l (f.perm i)) u) =
      placedVec M hθ hproj Q l _ (boundary_wordRow_ofFn Q l) v) :
    Th.functor.map (cylinderMor D.model D'.model f l)
        (D.readVec M hθ hproj P (fun i => l (f.perm i)) u) = D'.readVec M hθ hproj Q l v := by
  show Th.functor.map _ (Th.functor.map _ _) = Th.functor.map _ _
  refine Eq.trans ?_
    (congrArg (Th.functor.map _) (map_cylinderMor_sphereVec M hθ hproj P Q f l key))
  exact (map_map_apply Th _ _ _).trans ((congrArg (fun φ => Th.functor.map φ _)
    ((cylinderMor_id_comp _ _ _ f l).trans (cylinderMor_comp_id _ _ _ f l).symm)).trans
      (map_map_apply Th _ _ _).symm)

end General

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {r : ℂ}
  {Th : GraphTheory C} {S : MarkedSurface} {n : ℕ} (D : DiscFamily S)

/-- **The balls are a basis** of the space of the model. -/
theorem bijective_readVec (h : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ) (hT : HasInvariantValue I r Th)
    (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th) (hproj : AllProjective C)
    (P : StandardSphere D.parametrized n) (l : S.points → C) :
    Function.Bijective (D.readVec M hθ hproj P l) := by
  have := isIso_cylinderMor (BordismPresentation.ModularFunctor.model D.parametrized) D.model
    (Morphism.id D.parametrized) l
  exact (FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (asIso
    (cylinderMor (BordismPresentation.ModularFunctor.model D.parametrized) D.model
      (Morphism.id D.parametrized) l)))).bijective.comp
    (hT.bijective_sphereVec h hr M hθ hproj P l)

section Cylinders

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

/-- **The cylinders over the identity** between the marked surface and the model act by inverse
maps. -/
theorem map_comp_cylinders {S : MarkedSurface} (D : DiscFamily S)
    (hZ : IsGraphFunctor obj map μ η) (δ : SurfaceDecoration S) (c : S.points → C)
    {A : DecoratedCobordism (δ.decorate c univ) (D.model.decorate c)}
    (hA : A.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    {B : DecoratedCobordism (D.model.decorate c) (δ.decorate c univ)}
    (hB : B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    map A ≫ map B = 𝟙 _ ∧ map B ≫ map A = 𝟙 _ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨K, hK, hKe⟩ := DefectTQFT.MappingCylinder.comp_of_sameRays
      (R := δ.decorate c univ) (S := D.model.decorate c) (T := δ.decorate c univ)
      (g := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (Manifold.Orientation.Preserves.id _)
      ((DefectTQFT.MappingCylinder.comap_map_refl _).trans D.lagrangian_model)
      (D.sameRays_model δ c).map_refl hZ (f := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (φ := map A) (ψ := map B) ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact hKe.symm.trans (hZ.map_id _ K hK)
  · obtain ⟨K, hK, hKe⟩ := DefectTQFT.MappingCylinder.comp_of_sameRays
      (R := D.model.decorate c) (S := δ.decorate c univ) (T := D.model.decorate c)
      (g := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (Manifold.Orientation.Preserves.id _)
      ((DefectTQFT.MappingCylinder.comap_map_refl _).trans D.lagrangian_model.symm)
      (D.sameRays_model δ c).symm.map_refl hZ (f := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (φ := map B) (ψ := map A) ⟨B, hB, rfl⟩ ⟨A, hA, rfl⟩
    exact hKe.symm.trans (hZ.map_id _ K hK)

end Cylinders

end DiscFamily

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty} {Λ : Type}

/-- **The spaces of the standard spheres**: the morphisms from the unit into the product of the
colours of the points, taken from the last to the first. -/
theorem nonempty_readout (hθ : TensorCat.IsModular ℂ θ) {D : ℂ}
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ)
    (hG : ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map μ η) (δ : ∀ S, SurfaceDecoration S)
    (col : Λ → C) {n : ℕ} (l : Fin n → Λ) :
    Nonempty (obj (decorationOf δ col (standardLabeled l)) ≃ₗ[ℂ]
      (𝟙_ C ⟶ tensorWord (List.ofFn fun k : Fin n => col (l k.rev)))) := by
  obtain ⟨Th, I, e, hT, -, -, -⟩ := exists_graphTheory_of_isGraphTQFT hθ hD hG
  obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
  obtain ⟨F, P, hP, -⟩ := exists_standardStructure n
  let c : (standardSphere n).points → C := fun p => col ((standardLabeled l).label p)
  obtain ⟨A, hA⟩ := F.exists_cylinder (δ (standardSphere n)) c
  obtain ⟨B, hB⟩ := F.exists_cylinder_symm (δ (standardSphere n)) c
  obtain ⟨hAB, hBA⟩ := F.map_comp_cylinders hG.1 (δ (standardSphere n)) c hA hB
  let iA : obj (decorationOf δ col (standardLabeled l)) ≅ obj (F.model.decorate c) :=
    ⟨map A, map B, hAB, hBA⟩
  have hl : (List.ofFn fun k => c (P.order k)) = List.ofFn fun k : Fin n => col (l k.rev) := by
    refine congrArg List.ofFn (funext fun k => congrArg col ?_)
    show l ((standardNumbering n).symm _) = _
    rw [hP, Equiv.symm_apply_apply]
  exact ⟨iA.toLinearEquiv.trans ((e _).symm.trans
    ((LinearEquiv.ofBijective _ (F.bijective_readVec hθ hD hT M (hT.respectsEval hθ)
      (allProjective hθ) P c)).symm.trans
      (Linear.homCongr ℂ (Iso.refl _) (eqToIso (congrArg tensorWord hl)))))⟩

end FarTopology.ConformalBlocks.Skein

end
