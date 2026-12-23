/-
The exchange of the two surfaces of a disjoint union in a Turaev modular functor.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Rays
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Weight
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.MorphismCylinder
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealSpan

/-!
# The exchange of a disjoint union in a Turaev modular functor

The cylinders of the identity and of the exchange of two surfaces compose with no anomaly, as
they carry the Lagrangian subspaces.  So by the symmetry of the theory the exchange of the two
surfaces of a disjoint union acts as the exchange of tensor factors.

## Main results

* `FarTopology.ConformalBlocks.Skein.sameRays_decorationOf_sum`: the marks of a disjoint union.
* `FarTopology.ConformalBlocks.Skein.hasSymmetricUnion`: the exchange acts as the exchange.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory
open DefectTQFT.MappingCylinder
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.Skein

section Marks

variable {C : Type u} {Λ : Type} {δ : ∀ S, SurfaceDecoration S} {col : Λ → C}

/-- The marks of a decorated disjoint union are those of the two decorated surfaces, up to
positive factors of the framing vectors. -/
theorem sameRays_decorationOf_sum (X Y : Labeled Λ) :
    SameRays (MarkedPoint.map (Diffeomorph.refl (𝓡 2) (X.sum Y).toMarkedSurface.surface.carrier ∞)
        '' ((decorationOf δ col X).sum (decorationOf δ col Y)).marks)
      (decorationOf δ col (X.sum Y)).marks := by
  have hmap : ∀ r : MarkedPoint C (X.sum Y).toMarkedSurface.surface,
      ((MarkedPoint.map (Diffeomorph.refl (𝓡 2) (X.sum Y).toMarkedSurface.surface.carrier ∞)
        r).vec : EuclideanSpace ℝ (Fin 2)) = r.vec := fun r => by
    change mfderiv (𝓡 2) (𝓡 2) id r.pt r.vec = r.vec
    rw [mfderiv_id]
    rfl
  have hl : ∀ a : X.toMarkedSurface.points,
      let q : (X.sum Y).toMarkedSurface.points := ⟨Sum.inl a.1, Finset.inl_mem_disjSum.2 a.2⟩
      ∃ c > (0 : ℝ), ((δ (X.sum Y).toMarkedSurface q).1 : EuclideanSpace ℝ (Fin 2)) =
        c • ((δ X.toMarkedSurface a).1 : EuclideanSpace ℝ (Fin 2)) := fun a =>
    exists_pos_smul_of_ray_eq _ _
      ((δ (X.sum Y).toMarkedSurface ⟨Sum.inl a.1, Finset.inl_mem_disjSum.2 a.2⟩).2.choose_spec.trans
        (δ X.toMarkedSurface a).2.choose_spec.symm)
  have hr : ∀ b : Y.toMarkedSurface.points,
      let q : (X.sum Y).toMarkedSurface.points := ⟨Sum.inr b.1, Finset.inr_mem_disjSum.2 b.2⟩
      ∃ c > (0 : ℝ), ((δ (X.sum Y).toMarkedSurface q).1 : EuclideanSpace ℝ (Fin 2)) =
        c • ((δ Y.toMarkedSurface b).1 : EuclideanSpace ℝ (Fin 2)) := fun b =>
    exists_pos_smul_of_ray_eq _ _
      ((δ (X.sum Y).toMarkedSurface ⟨Sum.inr b.1, Finset.inr_mem_disjSum.2 b.2⟩).2.choose_spec.trans
        (δ Y.toMarkedSurface b).2.choose_spec.symm)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨a, -, rfl⟩, rfl⟩ | ⟨_, ⟨b, -, rfl⟩, rfl⟩, rfl⟩
    · obtain ⟨c, hc, hcv⟩ := hl a
      exact ⟨_, ⟨⟨Sum.inl a.1, Finset.inl_mem_disjSum.2 a.2⟩, trivial, rfl⟩, rfl, rfl, rfl, c, hc,
        hcv.trans (congrArg (c • ·)
          (hmap (MarkedPoint.inl ((δ X.toMarkedSurface).mark (fun p => col (X.label p)) a))).symm)⟩
    · obtain ⟨c, hc, hcv⟩ := hr b
      exact ⟨_, ⟨⟨Sum.inr b.1, Finset.inr_mem_disjSum.2 b.2⟩, trivial, rfl⟩, rfl, rfl, rfl, c, hc,
        hcv.trans (congrArg (c • ·)
          (hmap (MarkedPoint.inr ((δ Y.toMarkedSurface).mark (fun p => col (Y.label p)) b))).symm)⟩
  · rintro _ ⟨⟨a | b, h⟩, -, rfl⟩
    · obtain ⟨c, hc, hcv⟩ := hl ⟨a, Finset.inl_mem_disjSum.1 h⟩
      exact ⟨_, ⟨_, .inl ⟨_, ⟨⟨a, Finset.inl_mem_disjSum.1 h⟩, trivial, rfl⟩, rfl⟩, rfl⟩, rfl, rfl,
        rfl, c⁻¹, inv_pos.2 hc, (hmap _).trans
          ((congrArg (c⁻¹ • ·) hcv).trans (inv_smul_smul₀ hc.ne' _)).symm⟩
    · obtain ⟨c, hc, hcv⟩ := hr ⟨b, Finset.inr_mem_disjSum.1 h⟩
      exact ⟨_, ⟨_, .inr ⟨_, ⟨⟨b, Finset.inr_mem_disjSum.1 h⟩, trivial, rfl⟩, rfl⟩, rfl⟩, rfl, rfl,
        rfl, c⁻¹, inv_pos.2 hc, (hmap _).trans
          ((congrArg (c⁻¹ • ·) hcv).trans (inv_smul_smul₀ hc.ne' _)).symm⟩

end Marks

section Cylinders

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {m : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {Λ : Type} {δ : ∀ S, SurfaceDecoration S} {col : Λ → C}

/-- The cylinders of the identity and of the exchange compose to the cylinder of the exchange. -/
theorem map_cylinder_swap (hZ : IsGraphFunctor obj map m η) {X Y : Labeled Λ}
    (φ : Morphism.MarkedDiffeo (X.sum Y).toMarkedSurface (Y.sum X).toMarkedSurface)
    (hφ : ∀ x, φ.1 x =
      ClosedOrientedManifold.sumComm X.toMarkedSurface.surface Y.toMarkedSurface.surface x)
    (hl : ∀ p : (X.sum Y).toMarkedSurface.points,
      (Y.sum X).label ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = (X.sum Y).label p)
    {A : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col Y))
      (decorationOf δ col (X.sum Y))}
    (hA : A.IsMappingCylinder (Diffeomorph.refl _ (X.sum Y).toMarkedSurface.surface.carrier _))
    {A' : DecoratedCobordism ((decorationOf δ col Y).sum (decorationOf δ col X))
      (decorationOf δ col (Y.sum X))}
    (hA' : A'.IsMappingCylinder (Diffeomorph.refl _ (Y.sum X).toMarkedSurface.surface.carrier _))
    {M : DecoratedCobordism (decorationOf δ col (X.sum Y)) (decorationOf δ col (Y.sum X))}
    (hM : M.IsMappingCylinder φ.1) :
    (m (decorationOf δ col X) (decorationOf δ col Y)).hom ≫ map A ≫ map M =
      (β_ (obj (decorationOf δ col X)) (obj (decorationOf δ col Y))).hom ≫
        (m (decorationOf δ col Y) (decorationOf δ col X)).hom ≫ map A' := by
  have hlag : ∀ P Q : Labeled Λ, (decorationOf δ col (P.sum Q)).lagrangian =
      ((decorationOf δ col P).sum (decorationOf δ col Q)).lagrangian :=
    fun P Q => span_intClassMap_union P.toMarkedSurface Q.toMarkedSurface
  obtain ⟨B, -, hB⟩ := DecoratedCobordism.exists_isMappingCylinder
    (SurfaceIso.sumComm (decorationOf δ col X) (decorationOf δ col Y))
  have hLφ : (decorationOf δ col (X.sum Y)).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      ⟨φ.1, φ.1.continuous⟩) = (decorationOf δ col (Y.sum X)).lagrangian := by
    rw [hlag, hlag]
    have hc : (⟨φ.1, φ.1.continuous⟩ : C((X.sum Y).toMarkedSurface.surface.carrier,
        (Y.sum X).toMarkedSurface.surface.carrier)) = ⟨ClosedOrientedManifold.sumComm
          X.toMarkedSurface.surface Y.toMarkedSurface.surface,
        (ClosedOrientedManifold.sumComm _ _).continuous⟩ := ContinuousMap.ext hφ
    rw [hc]
    exact sumLagrangian_comap_sumComm _ _
  have hLr : ((decorationOf δ col Y).sum (decorationOf δ col X)).lagrangian.comap
      (singularCohomologyB.map ℝ ℝ 1 ⟨Diffeomorph.refl (𝓡 2) _ ∞,
        (Diffeomorph.refl (𝓡 2) (Y.sum X).toMarkedSurface.surface.carrier ∞).continuous⟩) =
      (decorationOf δ col (Y.sum X)).lagrangian := by
    rw [hlag]
    exact (congrArg (fun L => Submodule.comap L _) (singularCohomologyB.map_id ℝ ℝ 1)).trans
      (Submodule.comap_id _)
  have hrφ := sameRays_decorationOf (δ := δ) (col := col) φ hl
  have hrr := sameRays_decorationOf_sum (δ := δ) (col := col) Y X
  obtain ⟨P, hP, hPe⟩ := comp_of_sameRays
    (R := (decorationOf δ col X).sum (decorationOf δ col Y))
    (S := decorationOf δ col (X.sum Y)) (T := decorationOf δ col (Y.sum X)) (g := φ.1)
    (f := Diffeomorph.refl (𝓡 2) (X.sum Y).toMarkedSurface.surface.carrier ∞)
    φ.2.1 hLφ hrφ hZ (φ := map A) (ψ := map M) ⟨A, hA, rfl⟩ ⟨M, hM, rfl⟩
  obtain ⟨Q, hQ, hQe⟩ := comp_of_sameRays
    (R := (decorationOf δ col X).sum (decorationOf δ col Y))
    (S := (decorationOf δ col Y).sum (decorationOf δ col X))
    (T := decorationOf δ col (Y.sum X))
    (f := (SurfaceIso.sumComm (decorationOf δ col X) (decorationOf δ col Y)).toDiffeomorph)
    (g := Diffeomorph.refl (𝓡 2) (Y.sum X).toMarkedSurface.surface.carrier ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _) hLr hrr hZ
    (φ := map B) (ψ := map A') ⟨B, hB, rfl⟩ ⟨A', hA', rfl⟩
  have he : (Diffeomorph.refl (𝓡 2) (X.sum Y).toMarkedSurface.surface.carrier ∞).trans φ.1 =
      (SurfaceIso.sumComm (decorationOf δ col X) (decorationOf δ col Y)).toDiffeomorph.trans
        (Diffeomorph.refl (𝓡 2) (Y.sum X).toMarkedSurface.surface.carrier ∞) :=
    Diffeomorph.ext hφ
  have h1 : map A ≫ map M = map B ≫ map A' :=
    hPe.symm.trans ((map_eq_of_isMappingCylinder hZ hP (he ▸ hQ)).trans hQe)
  rw [h1, ← Category.assoc]
  exact (congrArg (· ≫ map A') (hZ.braided _ _ B hB)).trans (Category.assoc _ _ _)

end Cylinders

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ} {Λ : Type} [LabelSet Λ]
  [Finite Λ] {col : Λ → C} {V : BordismB.ModularFunctor Λ}

/-- **The exchange of the two surfaces of a disjoint union** acts in a Turaev modular functor as
the exchange of tensor factors. -/
theorem hasSymmetricUnion (hV : IsTuraevModularFunctor θ D col V) : HasSymmetricUnion V := by
  intro X Y f φ hf hφl hφr z
  obtain ⟨obj, map, m, η, hG, δ, e, ψ, hmor, hunion, -⟩ := hV
  obtain ⟨M, ⟨hw, h, hh, hcyl⟩, hMe⟩ := hmor _ _ f
  obtain ⟨A, hA, hAe⟩ := hunion X Y
  obtain ⟨A', hA', hAe'⟩ := hunion Y X
  have hw0 : M.weight = 0 := by rw [hw, hf]; rfl
  have hM : M.IsMappingCylinder φ.1 := by
    obtain ⟨a, ha, hfig, -⟩ := isMappingCylinder_of_isotopic
      (Morphism.mk_eq_mk_iff.1 (hh.trans (congrArg Morphism.isotopyClass hf))) hcyl
    exact ⟨a, ha, hfig, hw0⟩
  have key := map_cylinder_swap hG.1 φ (fun x => Sum.rec hφl hφr x)
    (fun p => f.preservesLabels φ (congrArg Morphism.isotopyClass hf).symm p) hA hA' hM
  obtain ⟨w, rfl⟩ := (V.unionIso X Y).symm.surjective z
  rw [LinearEquiv.apply_symm_apply]
  refine (LinearEquiv.eq_symm_apply (V.unionIso Y X)).1 ((e _).injective ?_)
  rw [hMe]
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    rw [TensorProduct.comm_tmul, hAe, hAe']
    exact congrArg (fun a => a.hom (e X x ⊗ₜ[ℂ] e Y y)) key

/-- **At level `K`** the exchange of the two surfaces of a disjoint union acts in a skein modular
functor as the exchange of tensor factors. -/
theorem hasSymmetricUnion_level {N K : ℕ} {hN : 2 ≤ N}
    {V : BordismB.ModularFunctor (LevelLabel hN K)} (hV : IsSkeinModularFunctor hN K V) :
    HasSymmetricUnion V :=
  hasSymmetricUnion hV

end FarTopology.ConformalBlocks.Skein

end
