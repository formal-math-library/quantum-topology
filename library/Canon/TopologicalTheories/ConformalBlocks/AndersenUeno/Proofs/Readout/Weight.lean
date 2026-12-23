/-
The integer of a morphism in the modular functor of Turaev's construction.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Isotopy
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightFactor
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.TensorCat.GaussSum

/-!
# The integer of a morphism in a Turaev modular functor

Isotopic diffeomorphisms of marked surfaces have the same mapping cylinders, and the weight of a
cobordism only scales its map.  So two morphisms with one isotopy class differ by a power of the
anomaly `δ = D / Δ₋`, and `(id, s)` acts by `δ^(-s)`.

## Main results

* `FarTopology.ConformalBlocks.Skein.isMappingCylinder_of_isotopic`: isotopic diffeomorphisms of
  marked surfaces have the same mapping cylinders.
* `FarTopology.ConformalBlocks.Skein.map_eq_zpow_smul`: morphisms of one isotopy class.
* `FarTopology.ConformalBlocks.Skein.map_eq_zpow_smul_of_class_id`: the morphisms `(id, s)`.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.Skein

section Isotopy

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {Λ : Type}

/-- A diffeomorphism of marked surfaces which fixes a marked point turns a framing vector there by
a positive factor. -/
theorem exists_pos_mfderiv_vec_eq {S : MarkedSurface} (δ : SurfaceDecoration S)
    (g : Morphism.MarkedDiffeo S S) (y : S.points) (hy : g.1 y = y) :
    ∃ c : ℝ, 0 < c ∧ mfderiv (𝓡 2) (𝓡 2) g.1 y (δ y).1 = c • (δ y).1 := by
  obtain ⟨hv, hray⟩ := (δ y).2
  obtain ⟨hgy, e⟩ := g.2.ray_eq y
  have h2 : (S.ray ⟨g.1 y, hgy⟩ : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) = S.ray y :=
    Morphism.ray_congr S hy hgy y.2
  rw [← hray] at e h2
  have h3 : SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) g.1 y (δ y).1 : EuclideanSpace ℝ (Fin 2)) (δ y).1 :=
    (Manifold.map_mfderiv_rayOfNeZero_eq_iff g.1 Morphism.infty_ne_zero (y : S.surface.carrier)
      hv (w := (δ y).1) hv).1 (e.symm.trans h2)
  have hne : mfderiv (𝓡 2) (𝓡 2) g.1 y (δ y).1 ≠ 0 := fun h0 =>
    hv ((g.1.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
      (y : S.surface.carrier)).map_eq_zero_iff.1 h0)
  exact h3.exists_pos_right hne hv

/-- **Isotopic diffeomorphisms of marked surfaces have the same mapping cylinders** between
decorated surfaces. -/
theorem isMappingCylinder_of_isotopic {δ : ∀ S, SurfaceDecoration S} {col : Λ → C}
    {X Y : Labeled Λ} {h h' : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface}
    (hiso : Morphism.Isotopic h h')
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    (hM : M.IsMappingCylinder h.1) : M.IsMappingCylinder h'.1 := by
  obtain ⟨F, hF, rfl, rfl⟩ := hiso
  let H : ℝ → Morphism.MarkedDiffeo Y.toMarkedSurface Y.toMarkedSurface := fun t =>
    ⟨(F 0).1.symm.trans (F t).1, (F 0).2.symm.trans (F t).2⟩
  have hfix : ∀ (t : ℝ) (y : Y.toMarkedSurface.points), (H t).1 y = y := fun t y => by
    have hiso : Morphism.Isotopic (F 0) (F t) :=
      ⟨fun u => F (u * t), hF.comp ((((contDiff_id.mul contDiff_const).contMDiff).comp
        contMDiff_fst).prodMk contMDiff_snd), congrArg F (zero_mul t), congrArg F (one_mul t)⟩
    have hx : (F 0).1.symm y ∈ X.toMarkedSurface.points :=
      ((F 0).2.symm.apply_mem_points_iff _).2 y.2
    exact (hiso.apply_eq hx).symm.trans ((F 0).1.apply_symm_apply _)
  have key := DefectTQFT.MappingCylinder.trans_isotopy hM (fun t => (H t).1)
    (hF.comp (contMDiff_fst.prodMk ((F 0).1.symm.contMDiff.comp contMDiff_snd)))
    (fun x => (F 0).1.apply_symm_apply x) ?_ ?_
  · have e : (F 0).1.trans (H 1).1 = (F 1).1 :=
      Diffeomorph.ext fun x => congrArg (F 1).1 ((F 0).1.symm_apply_apply x)
    exact e ▸ key
  · rintro t q ⟨y, -, rfl⟩
    exact hfix t y
  · rintro t q ⟨y, -, rfl⟩
    exact exists_pos_mfderiv_vec_eq (δ Y.toMarkedSurface) (H t) y (hfix t y)

end Isotopy

section Turaev

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ} {Λ : Type} [LabelSet Λ]
  [Finite Λ] {col : Λ → C} {V : BordismB.ModularFunctor Λ}

omit [ModularFunctor.LabelSet Λ] [Finite Λ] in
/-- The morphism cobordisms of two morphisms with one isotopy class have maps that differ by a
power of the anomaly. -/
theorem map_morphismCobordism_eq_smul (hθ : TensorCat.IsModular ℂ θ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) (Z : DefectTQFT.RTTheory ℂ θ D)
    {δ : ∀ S, SurfaceDecoration S} {X Y : Labeled Λ} {f g : X ⟶ Y}
    (hfg : f.toMorphism.isotopyClass = g.toMorphism.isotopyClass)
    {M N : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    (hM : IsMorphismCobordism δ col f M) (hN : IsMorphismCobordism δ col g N) :
    Z.map M = (D / TensorCat.gaussSum ℂ θ (-1)) ^ (g.toMorphism.weight - f.toMorphism.weight) •
      Z.map N := by
  obtain ⟨hwM, h, hh, hcylM⟩ := hM
  obtain ⟨hwN, h', hh', hcylN⟩ := hN
  have hiso : Morphism.Isotopic h h' := Morphism.mk_eq_mk_iff.1 (hh.trans (hfg.trans hh'.symm))
  have e : Z.map (DefectTQFT.MappingCylinder.reweight M 0) =
      Z.map (DefectTQFT.MappingCylinder.reweight N 0) :=
    DefectTQFT.MappingCylinder.map_eq_of_isMappingCylinder Z.isGraphTQFT.1
      (isMappingCylinder_of_isotopic hiso hcylM) hcylN
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨a, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  have hM' := DefectTQFT.RT.map_reweight hθ hD Z (DefectTQFT.MappingCylinder.reweight M 0) M.weight
  have hN' := DefectTQFT.RT.map_reweight hθ hD Z (DefectTQFT.MappingCylinder.reweight N 0) N.weight
  have hM₀ : DefectTQFT.MappingCylinder.reweight (DefectTQFT.MappingCylinder.reweight M 0)
      M.weight = M := rfl
  have hN₀ : DefectTQFT.MappingCylinder.reweight (DefectTQFT.MappingCylinder.reweight N 0)
      N.weight = N := rfl
  rw [hM₀] at hM'
  rw [hN₀] at hN'
  have hδ : D / TensorCat.gaussSum ℂ θ (-1) ≠ 0 := by
    obtain ⟨d⟩ := DefectTQFT.RT.nonempty_surgeryData ℂ hθ
    exact div_ne_zero (d.ne_zero hD) (right_ne_zero_of_mul (d.hd ▸ d.hd0))
  rw [hM', hN', e, smul_smul, ← zpow_add₀ hδ]
  congr 2
  simp only [DefectTQFT.MappingCylinder.reweight, hwM, hwN]
  ring

/-- **Morphisms of one isotopy class** act in a Turaev modular functor by maps which differ by
the power of `δ = D / Δ₋` to the difference of the integers. -/
theorem map_eq_zpow_smul (hθ : TensorCat.IsModular ℂ θ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) (hV : IsTuraevModularFunctor θ D col V)
    {X Y : Labeled Λ} (f g : X ⟶ Y)
    (hfg : f.toMorphism.isotopyClass = g.toMorphism.isotopyClass) (x : V.obj X) :
    V.map f x = (D / TensorCat.gaussSum ℂ θ (-1)) ^ (g.toMorphism.weight - f.toMorphism.weight) •
      V.map g x := by
  obtain ⟨obj, map, m, η, hG, δ, e, φ, hmor, -, -⟩ := hV
  obtain ⟨M, hM, hMe⟩ := hmor X Y f
  obtain ⟨N, hN, hNe⟩ := hmor X Y g
  apply (e Y).injective
  rw [map_smul, hMe, hNe]
  exact congrArg (fun a => a.hom (e X x))
    (map_morphismCobordism_eq_smul hθ hD ⟨obj, map, m, η, hG⟩ hfg hM hN)

/-- **The morphism `(id, s)`** acts in a Turaev modular functor as the scalar `δ^(-s)`. -/
theorem map_eq_zpow_smul_of_class_id (hθ : TensorCat.IsModular ℂ θ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) (hV : IsTuraevModularFunctor θ D col V)
    {X : Labeled Λ} (f : X ⟶ X)
    (hf : f.toMorphism.isotopyClass = (Morphism.id X.toMarkedSurface).isotopyClass)
    (x : V.obj X) :
    V.map f x = (D / TensorCat.gaussSum ℂ θ (-1)) ^ (-f.toMorphism.weight) • x := by
  have h := map_eq_zpow_smul hθ hD hV f (𝟙 X) hf x
  rw [show (𝟙 X : X ⟶ X).toMorphism.weight = 0 from rfl, zero_sub, V.map_id] at h
  exact h

end Turaev

end FarTopology.ConformalBlocks.Skein

end
