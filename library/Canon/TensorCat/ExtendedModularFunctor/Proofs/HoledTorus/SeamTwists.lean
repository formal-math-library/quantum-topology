/-
The twists about the two seams of a surface act alike when the label of the hole is transparent.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.GluedSphere
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.FurtherTheory.SMoveTorus.SeamAction
import Canon.Lemmas.TensorCat.Centralizer
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Labels

/-!
# Twists about two seams

The twist about a seam multiplies the component of a label by the twist of the label. Let a surface
be glued from two spheres with three holes along two seams, with a transparent label `k` on one of
the holes. Where a component at the labels `i` and `j` of the seams is not zero, the twist of `j` is
that of `i` times that of `k`. So the twists about the two seams act by proportional operators.

## Main results

* `StatementNotions.HoledTorus.glueIso_map_twist`: the twist about a seam.
* `StatementNotions.HoledTorus.exists_map_twist_eq`: the two twists are proportional.
-/

open CategoryTheory MonoidalCategory TensorCat
open AlgebraicTopology BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open FarTopology.ConformalBlocks.Separation (exists_standardSphere_of_gluing)
open FurtherTheory.SMoveTorus (map_turnAt_out)
open scoped Manifold

universe v u

noncomputable section

namespace StatementNotions.HoledTorus

variable {S S' T : ParametrizedSurface}

/-! ### The surface cut along one seam is a standard sphere -/

/-- The direct sum of two subspaces, carried to one more space, in the other order. -/
theorem map_sumLagrangian_swap {Y : Type} [TopologicalSpace Y] {m : ℕ}
    {M M' : BordismB.ClosedOrientedManifold m} (h : C(Y, (M.sum M').carrier))
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ M'.carrier ℝ 1)) :
    (sumLagrangian L L').map (singularCohomologyB.map ℝ ℝ 1 h) =
      (sumLagrangian L' L).map (singularCohomologyB.map ℝ ℝ 1
        ((⟨ClosedOrientedManifold.sumComm M M', (ClosedOrientedManifold.sumComm M M').continuous⟩ :
          C((M.sum M').carrier, (M'.sum M).carrier)).comp h)) := by
  have hs : Function.Surjective (singularCohomologyB.map ℝ ℝ 1
      (⟨ClosedOrientedManifold.sumComm M M', (ClosedOrientedManifold.sumComm M M').continuous⟩ :
        C((M.sum M').carrier, (M'.sum M).carrier))) := fun a =>
    ⟨singularCohomologyB.map ℝ ℝ 1 ⟨ClosedOrientedManifold.sumComm M' M,
      (ClosedOrientedManifold.sumComm M' M).continuous⟩ a, by
        rw [map_map_singularCohomology, show (⟨ClosedOrientedManifold.sumComm M' M,
          (ClosedOrientedManifold.sumComm M' M).continuous⟩ :
            C((M'.sum M).carrier, (M.sum M').carrier)).comp ⟨ClosedOrientedManifold.sumComm M M',
              (ClosedOrientedManifold.sumComm M M').continuous⟩ = ContinuousMap.id _ from
                ContinuousMap.ext fun x => Sum.swap_swap x, singularCohomologyB.map_id]
        rfl⟩
  rw [singularCohomologyB.map_comp, Submodule.map_comp, ← sumLagrangian_comap_sumComm L L',
    Submodule.map_comap_eq_of_surjective hs]

/-- The disjoint union with the two parts exchanged. -/
def swapUnion (U : Union S S' T) : Union S' S T where
  homeo := U.homeo.trans (ClosedOrientedManifold.sumComm S.surface S'.surface).toHomeomorph
  preserves := U.preserves.trans_of_isInteriorPoint
    ((preserves_iff_homeomorphPreserves _).1 (ClosedOrientedManifold.preserves_sumComm _ _))
    fun _ _ => BoundarylessManifold.isInteriorPoint
  indexEquiv := U.indexEquiv.trans (_root_.Equiv.sumComm _ _)
  disc_inl i z hz := congrArg Sum.swap (U.disc_inr i z hz)
  disc_inr i z hz := congrArg Sum.swap (U.disc_inl i z hz)
  lagrangian_eq := U.lagrangian_eq.trans (map_sumLagrangian_swap _ _ _)

/-- What is left of the surface after a cut along one seam is a standard sphere. -/
theorem nonempty_standardSphere (X : TwoSeams T) :
    Nonempty (StandardSphere X.first 4) ∧ Nonempty (StandardSphere X.second 4) := by
  obtain ⟨P, -⟩ := exists_standardSphere_of_gluing (n := 2) X.leftStandard X.rightStandard X.union
    X.closeSecond
  obtain ⟨Q, -⟩ := exists_standardSphere_of_gluing (n := 2) X.rightStandard X.leftStandard
    (swapUnion X.union) X.closeFirst
  exact ⟨⟨P⟩, ⟨Q⟩⟩

/-! ### The twist about a seam -/

/-- **The twist along a seam** of a glued sphere comes from a turn of the sphere. -/
theorem exists_turn {n : ℕ} (P : StandardSphere S n) {i j : Fin n}
    (G : Gluing S (P.order i) (P.order j) T) {t : DiscHomeo (_root_.Equiv.refl T.index)}
    (ht : T.IsTwistAlong (G.toFun '' (S.disc (P.order i) '' Metric.sphere 0 1)) t.1) :
    ∃ (f : DiscHomeo (_root_.Equiv.refl S.index)) (g : DiscHomeo (_root_.Equiv.refl T.index)),
      P.IsTurnAt i f.1 ∧ Isotopic t g ∧ ∀ x ∈ S.body, g.1 (G.toFun x) = G.toFun (f.1 x) := by
  obtain ⟨f, hturn, hf, hcollar, hfix⟩ := exists_turn_sphere P i
  obtain ⟨p, g, hp, hg, hcomm⟩ := exists_turn_gluing P G hcollar hfix
  obtain ⟨φ, q, hφ, hq, hat⟩ := exists_band_of_isTwistAlong ht
  have hband := isTwistBand_seamBand P G
  exact ⟨⟨f, hf⟩, ⟨g, isDiscHomeo_of_isTurnOn hband hp hg⟩, hturn,
    isotopic_of_bands hφ hband hq hp hat hg, hcomm⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (TensorCat.SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)

/-- **The twist about a seam** of a glued sphere multiplies the component of a simple object by its
twist. -/
theorem glueIso_map_twist [IsFusion ℂ C] {n : ℕ} (P : StandardSphere S n) {a b : S.index}
    (G : Gluing S a b T) {t : DiscHomeo (_root_.Equiv.refl T.index)}
    (ht : T.IsTwistAlong (G.toFun '' (S.disc a '' Metric.sphere 0 1)) t.1) {l : T.index → C}
    (x : (τ.space T).obj l) (i : TensorCat.SimpleClass C) :
    τ.glueIso G l (τ.map (ofHomeo t) l x) i = twistScalar ℂ θ i.out • τ.glueIso G l x i := by
  obtain ⟨p, rfl⟩ := P.order.surjective a
  obtain ⟨q, rfl⟩ := P.order.surjective b
  obtain ⟨f, g, hturn, htg, hbody⟩ := exists_turn P G ht
  let m : S.index → C := G.labels i.out (i.out)ᘁ l
  let L := List.ofFn fun k => m (P.order k)
  have hp : (p : ℕ) < L.length := by simp [L]
  have hL : L = L.take p ++ i.out :: L.drop (p + 1) := by
    have h1 : L[(p : ℕ)] = i.out := by simp [L, m, Labels.labels_fst]
    rw [← h1, List.cons_getElem_drop_succ, List.take_append_drop]
  have hA : (L.take p).length = p := by rw [List.length_take, min_eq_left hp.le]
  have e1 : τ.map (ofHomeo t) l x = τ.map (ofHomeo g) l x :=
    congrArg (fun c => τ.map ⟨_, c, 0⟩ l x) (Quot.sound htg)
  have e2 := τ.glueIso_map G G (ofHomeo f) (ofHomeo g) f.1 g.1 ⟨f.2, rfl⟩ ⟨g.2, rfl⟩ hbody rfl rfl
    (fun _ => rfl) rfl l i rfl x
  have e3 : (τ.space S).map (eqToHom (rfl : m = m)) (τ.glueIso G l x i) = τ.glueIso G l x i := by
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    rfl
  exact (congrArg (fun y => τ.glueIso G l y i) e1).trans (e2.trans ((congrArg
    (fun y : (τ.space S).obj m => τ.map (ofHomeo f) m y) e3).trans
      (map_turnAt_out τ P (L.take p) i (L.drop (p + 1)) ⟨f.2, rfl⟩ (hA.symm ▸ hturn) m hL _)))

/-! ### Two seams -/

/-- **A transparent label.**  If there is a morphism from `𝟙` to `i ⊗ k ⊗ jᘁ` for simple objects
`i`, `k` and `j`, with `k` transparent, then the twist of `j` is that of `i` times that of `k`. -/
theorem twistScalar_eq_mul [IsFusion ℂ C] (hθ : IsTwist θ) {i k j : C} [Simple i]
    [Simple k] [Simple j] (hk : mugerCenter C k) {f : 𝟙_ C ⟶ tensorWord [i, k, jᘁ]} (hf : f ≠ 0) :
    twistScalar ℂ θ j = twistScalar ℂ θ i * twistScalar ℂ θ k := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hs : ∀ (X : C) [Simple X], θ.hom.app X = twistScalar ℂ θ X • 𝟙 X := fun X _ =>
    (twistScalar_smul_id ℂ θ (IsLocallyFinite.bijective_algebraMap_end ℂ X)).symm
  let e : tensorWord [i, k, jᘁ] ≅ (i ⊗ k) ⊗ jᘁ :=
    whiskerLeftIso i (whiskerLeftIso k (ρ_ (jᘁ : C))) ≪≫ (α_ i k (jᘁ : C)).symm
  let g : 𝟙_ C ⊗ j ⟶ i ⊗ k := (tensorRightHomEquiv (𝟙_ C) j jᘁ (i ⊗ k)).symm (f ≫ e.hom)
  have hg : (λ_ j).inv ≫ g ≠ 0 := fun h => by
    have h1 : g = 0 := (cancel_epi (λ_ j).inv).1 (h.trans Limits.comp_zero.symm)
    have h2 : f ≫ e.hom = 0 := by
      rw [← (tensorRightHomEquiv (𝟙_ C) j jᘁ (i ⊗ k)).apply_symm_apply (f ≫ e.hom)]
      refine (congrArg _ h1).trans ?_
      simp [tensorRightHomEquiv]
    exact hf ((cancel_mono e.hom).1 (h2.trans Limits.zero_comp.symm))
  have h3 : θ.hom.app (i ⊗ k) = (twistScalar ℂ θ i * twistScalar ℂ θ k) • 𝟙 (i ⊗ k) := by
    rw [hθ i k, ← Category.assoc, Centralize.symm (hk i trivial), Category.id_comp, hs i, hs k]
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
  have h4 := θ.hom.naturality ((λ_ j).inv ≫ g)
  rw [h3, hs j] at h4
  refine smul_left_injective ℂ hg ?_
  simpa using h4.symm

variable (X : TwoSeams T) {l : T.index → C}

/-- The components are homogeneous. -/
theorem component_smul (c : ℂ) (x : (τ.space T).obj l) (i j : TensorCat.SimpleClass C) :
    component X τ (c • x) i j = c • component X τ x i j := by
  rw [component, map_smul, DirectSum.smul_apply, map_smul, DirectSum.smul_apply]
  rfl

/-- The twists about the two seams multiply a component by the twists of its two labels. -/
theorem component_map_twist [IsFusion ℂ C] {s t : DiscHomeo (_root_.Equiv.refl T.index)}
    (hs : T.IsTwistAlong X.firstSeam s.1) (ht : T.IsTwistAlong X.secondSeam t.1)
    (x : (τ.space T).obj l) (i j : TensorCat.SimpleClass C) :
    component X τ (τ.map (ofHomeo s) l x) i j = twistScalar ℂ θ i.out • component X τ x i j ∧
      component X τ (τ.map (ofHomeo t) l x) i j = twistScalar ℂ θ j.out • component X τ x i j := by
  obtain ⟨⟨P⟩, ⟨Q⟩⟩ := nonempty_standardSphere X
  constructor
  · rw [component, glueIso_map_twist τ P X.glueFirst hs x i, map_smul, DirectSum.smul_apply]
    rfl
  · refine (FGModuleCat.isoToLinearEquiv ((τ.space X.both).mapIso (eqToIso
      (labels_comm X i.out (i.out)ᘁ j.out (j.out)ᘁ l)))).injective ?_
    refine (component_comm X τ _ i j).trans ?_
    rw [glueIso_map_twist τ Q X.glueSecond ht x j, map_smul, DirectSum.smul_apply, map_smul]
    exact congrArg (twistScalar ℂ θ j.out • ·) (component_comm X τ x i j).symm

/-- **The twists about the two seams** act by proportional operators when the label of the hole of
the left sphere is transparent. -/
theorem exists_map_twist_eq [IsFusion ℂ C] {k : C} (hk : Simple k) (hkc : mugerCenter C k)
    (hl : l X.leftHole = k) {s t : DiscHomeo (_root_.Equiv.refl T.index)}
    (hs : T.IsTwistAlong X.firstSeam s.1) (ht : T.IsTwistAlong X.secondSeam t.1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x : (τ.space T).obj l,
      τ.map (ofHomeo s) l x = c • τ.map (ofHomeo t) l x := by
  have hθk := twistScalar_ne_zero ℂ θ (IsLocallyFinite.bijective_algebraMap_end ℂ k)
  refine ⟨_, inv_ne_zero hθk, fun x => ext_component X τ fun i j => ?_⟩
  obtain ⟨h1, h2⟩ := component_map_twist τ X hs ht x i j
  rw [component_smul, h1, h2]
  by_cases hz : component X τ x i j = 0
  · rw [hz, smul_zero, smul_zero, smul_zero]
  obtain ⟨e⟩ := nonempty_component_equiv X τ l i j
  rw [hl] at e
  obtain ⟨f, hf⟩ : ∃ f : 𝟙_ C ⟶ tensorWord [i.out, k, (j.out)ᘁ], f ≠ 0 := by
    by_contra! h
    have : Subsingleton (𝟙_ C ⟶ tensorWord [i.out, k, (j.out)ᘁ]) := ⟨fun f g => by rw [h f, h g]⟩
    exact hz (e.injective (Subsingleton.elim _ _))
  rw [twistScalar_eq_mul hθ.1 hkc hf, smul_smul, mul_comm, mul_assoc, mul_inv_cancel₀ hθk, mul_one]

end StatementNotions.HoledTorus

end
