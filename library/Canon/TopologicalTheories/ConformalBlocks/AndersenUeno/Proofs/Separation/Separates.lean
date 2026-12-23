/-
Loops separate the labels of a modular functor of Turaev's construction.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Sides
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.Fusion
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.Handle
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.Loop
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.TwoSpheres
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.SkeinInputs.BoxInputs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Transport

/-!
# Loops separate the labels

The sphere with four points, glued from two with three, has in each summand the words glued at one
colour.  The contraction of the last pair kills all summands but that of the unit, where it is
faithful and turns the double half turn of `ν` and `b` into the scalar `s(ν, b) / (d ν d b)`.  For
colours which list the simple objects these scalars separate the labels when the S-matrix is
invertible, as it is at level `K`.

## Main results

* `FarTopology.ConformalBlocks.Separation.exists_glueing_reading_mem_span`: the summands in the
  readings.
* `FarTopology.ConformalBlocks.Separation.separatesLabels_of_isTuraevModularFunctor`: separation
  from the scalars of the loops.
* `FarTopology.ConformalBlocks.Separation.separatesLabels_of_isSkeinModularFunctor`: the skein
  modular functor.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR Set
open BordismPresentation.ModularFunctor
open TensorCat (tensorWord braidAt)
open BordismB.ParametrizedSurface (StandardSphere)
open scoped Manifold ContDiff DirectSum TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks.Separation

open FarTopology.ConformalBlocks.Skein

section Span

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {r : ℂ}
  {Th : GraphTheory C} {Inv : InvariantData θ}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {e₁ : ∀ S : DecoratedSurface C, Th.functor.obj ⟨S⟩ ≃ₗ[ℂ] obj S}

omit [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- Four letters from the last to the first. -/
theorem ofFn_rev_four (f : Fin 4 → C) :
    (List.ofFn fun k : Fin 4 => f k.rev) = [f 3, f 2, f 1, f 0] :=
  rfl

variable {Λ : Type} [ModularFunctor.LabelSet Λ] [Finite Λ] [DecidableEq Λ] {col : Λ → C}
  {V : BordismB.ModularFunctor Λ}
  {δ : ∀ S, SurfaceDecoration S}
  {e : ∀ X : Labeled Λ, V.obj X ≃ₗ[ℂ] obj (decorationOf δ col X)}
  {φ : ∀ a : Λ, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ}

/-- The vectors of two spheres generate the space of their union. -/
theorem span_union_sphereVec_eq_top (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hT : HasInvariantValue Inv r Th) (M₀ : CGP.UnitBall.Model) (hev : RespectsEval θ Th)
    {S S' X : ParametrizedSurface} {n m : ℕ} (P : StandardSphere S n) (P' : StandardSphere S' m)
    (U : ParametrizedSurface.Union S S' X) {lS : S.index → C} {lS' : S'.index → C}
    {lX : X.index → C} (hn : lX = unionLab U lS lS') :
    Submodule.span ℂ {x | ∃ u v, Th.functor.map (unionCob U
      (BordismPresentation.ModularFunctor.model S) (BordismPresentation.ModularFunctor.model S')
      (BordismPresentation.ModularFunctor.model X) hn).inv ((Th.monoidal.μIso _ _).hom
        (sphereVec M₀ hev (allProjective hθ) P lS u ⊗ₜ[ℂ]
          sphereVec M₀ hev (allProjective hθ) P' lS' v)) = x} = ⊤ := by
  set T := (Th.functor.map (unionCob U (BordismPresentation.ModularFunctor.model S)
    (BordismPresentation.ModularFunctor.model S') (BordismPresentation.ModularFunctor.model X)
    hn).inv).hom.hom
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ : ∃ y, T y = x :=
    (FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (unionCob U
    (BordismPresentation.ModularFunctor.model S) (BordismPresentation.ModularFunctor.model S')
    (BordismPresentation.ModularFunctor.model X) hn).symm)).surjective x
  obtain ⟨z, rfl⟩ := (FGModuleCat.isoToLinearEquiv (Th.monoidal.μIso _ _)).surjective y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    obtain ⟨u, rfl⟩ := (hT.bijective_sphereVec hθ hr M₀ hev (allProjective hθ) P lS).2 a
    obtain ⟨v, rfl⟩ := (hT.bijective_sphereVec hθ hr M₀ hev (allProjective hθ) P' lS').2 b
    exact Submodule.subset_span ⟨u, v, rfl⟩
  | add a b ha hb =>
    rw [map_add, map_add]
    exact add_mem (ha trivial) (hb trivial)

/-- The summands of a glueing of two spheres read as glued words. -/
theorem exists_glueing_reading_mem_span (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ)
    (hG : ReshetikhinTuraev.IsGraphTQFT ℂ θ r obj map μ η)
    (hglue : ∀ {S S' : MarkedSurface} {p q : S.points}
        {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
          Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
        (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ),
        ∃ M : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l μ)))
            (decorationOf δ col (Labeled.mk S' l)),
          IsHandleCobordism G (δ := δ S) (δ' := δ S') (col := fun x => col (G.label l μ x))
            (col' := fun y => col (l y))
            (eqToHom (congrArg col (G.label_left l μ)) ≫ (φ μ).hom ≫
              eqToHom (congrArg (fun a => (col a)ᘁ) (G.label_right l μ).symm)) M ∧
          ∀ y : V.obj (Labeled.mk S (G.label l μ)),
            e (Labeled.mk S' l) ((V.glueIso G l).symm
                (DirectSum.lof ℂ Λ (fun ν => V.obj (Labeled.mk S (G.label l ν))) μ y)) =
              (map M).hom (e (Labeled.mk S (G.label l μ)) y))
    (hT : HasInvariantValue Inv r Th)
    (he : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible) x,
      e₁ T (Th.functor.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x) = (map M).hom (e₁ S x))
    (hev : RespectsEval θ Th) (M₀ : CGP.UnitBall.Model)
    {F : DiscFamily (standardSphere 4)} {P : StandardSphere F.parametrized 4}
    (hP : ∀ k, P.order k = standardNumbering 4 k.rev)
    (hlo : P.lower = {x | 0 ≤ x.1 0}) (hup : P.upper = {x | x.1 0 ≤ 0})
    {R : ∀ l : Fin 4 → Λ, V.obj (standardLabeled l) ≃ₗ[ℂ]
        (𝟙_ C ⟶ tensorWord (List.ofFn fun k : Fin 4 => col (l k.rev)))}
    (hR : ∀ (l : Fin 4 → Λ)
        (B : DecoratedCobordism (F.model.decorate fun x => col ((standardLabeled l).label x))
          (decorationOf δ col (standardLabeled l))),
        B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (standardSphere 4).surface.carrier ∞) →
        ∀ u, e (standardLabeled l) ((R l).symm
            (u ≫ eqToHom (congrArg tensorWord (ofFn_label_order hP l)))) =
          (map B).hom (e₁ _
            (F.readVec M₀ hev (allProjective hθ) P
              (fun x => col ((standardLabeled l).label x)) u))) :
    ∃ G : twoSpheres.Glueing glueFirst glueSecond glueMap (standardSphere 4),
      (∀ y, G.collapse ((rigidStep 4).1 y) = glueing.collapse y) ∧
      ∀ (l : Fin 4 → Λ) (a : Λ) y,
        R l ((V.glueIso G (standardLabeled l).label).symm (DirectSum.lof ℂ Λ
            (fun ν => V.obj (Labeled.mk twoSpheres (G.label (standardLabeled l).label ν))) a y)) ≫
          eqToHom (congrArg tensorWord (ofFn_rev_four fun j => col (l j))) ∈
          Submodule.span ℂ {z : 𝟙_ C ⟶ tensorWord [col (l 3), col (l 2), col (l 1), col (l 0)] |
            ∃ (c : col (G.label (standardLabeled l).label a glueSecond) ⊗
                col (G.label (standardLabeled l).label a glueFirst) ⟶ 𝟙_ C)
              (u : 𝟙_ C ⟶ tensorWord [col (l 3), col (l 2),
                col (G.label (standardLabeled l).label a glueSecond)])
              (v : 𝟙_ C ⟶ tensorWord [col (G.label (standardLabeled l).label a glueFirst),
                col (l 1), col (l 0)]),
              (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫
                contractPair [col (l 3), col (l 2)] c [col (l 1), col (l 0)] = z} := by
  obtain ⟨G, D, D', hD, S, S', P₁, P₂, U, Q, hrigid, hfst, hsnd, hlow, hupp, hleft, hright, hQ,
    hQlo, hQup⟩ := exists_twoSpheres_data
  refine ⟨G, hrigid, fun l a y => ?_⟩
  -- the colours of the parts
  let L := (standardLabeled l).label
  let lX : twoSpheres.points → C := fun x => col (G.label L a x)
  let lS : S.index → C := fun i => lX (U.indexEquiv.symm (.inl i))
  let lS' : S'.index → C := fun i => lX (U.indexEquiv.symm (.inr i))
  have hn : lX = unionLab U lS lS' := funext fun x => by
    show lX x = Sum.elim lS lS' (U.indexEquiv x)
    obtain ⟨z, rfl⟩ := U.indexEquiv.symm.surjective x
    cases z <;> simp [lS, lS']
  have hl : ∀ j, lX (hD.gluing.keep j) = col (L j) := fun j =>
    congrArg col (G.label_collapse L a j (G.keep j) rfl)
  have hQl : ∀ k, col (L (Q.order k)) = col (l k.rev) := fun k =>
    congrArg col ((congrArg L (hQ k)).trans (standardLabeled_label l _))
  have hleft' : ∀ k : Fin 2, lS (P₁.order k.castSucc) = col (l (Fin.castAdd 2 k).rev) :=
    fun k =>
    ((congrArg lX ((Equiv.symm_apply_eq _).2 (hleft k).symm)).trans (hl _)).trans (hQl _)
  have hright' : ∀ k : Fin 2, lS' (P₂.order k.succ) = col (l (Fin.natAdd 2 k).rev) := fun k =>
    ((congrArg lX ((Equiv.symm_apply_eq _).2 (hright k).symm)).trans (hl _)).trans (hQl _)
  have hS : [col (l 3), col (l 2)] ++ [lX glueSecond] = List.ofFn fun k => lS (P₁.order k) := by
    show _ = [lS (P₁.order (0 : Fin 2).castSucc), lS (P₁.order (1 : Fin 2).castSucc),
      lS (P₁.order (Fin.last 2))]
    rw [hleft', hleft', show lS (P₁.order (Fin.last 2)) = lX glueSecond from
      congrArg lX ((Equiv.symm_apply_eq _).2 hsnd.symm)]
    rfl
  have hS' : lX glueFirst :: [col (l 1), col (l 0)] = List.ofFn fun k => lS' (P₂.order k) := by
    show _ = [lS' (P₂.order 0), lS' (P₂.order (0 : Fin 2).succ), lS' (P₂.order (1 : Fin 2).succ)]
    rw [hright', hright', show lS' (P₂.order 0) = lX glueFirst from
      congrArg lX ((Equiv.symm_apply_eq _).2 hfst.symm)]
    rfl
  have hAB : [col (l 3), col (l 2)] ++ [col (l 1), col (l 0)] =
      List.ofFn fun k => col (L (Q.order k)) :=
    (congrArg List.ofFn (funext hQl)).symm
  -- the vector of the parts
  obtain ⟨M, hM, hMe⟩ := hglue G L a
  obtain ⟨A, hA⟩ := D.exists_cylinder_symm (δ twoSpheres) lX
  obtain ⟨A', hA'⟩ := D.exists_cylinder (δ twoSpheres) lX
  obtain ⟨B, hB⟩ := D'.exists_cylinder_symm (δ (standardSphere 4)) fun j => col (L j)
  obtain ⟨B₀, hB₀⟩ := F.exists_cylinder_symm (δ (standardSphere 4)) fun j => col (L j)
  obtain ⟨k, hk⟩ := exists_map_handle_eq_glueMor hθ.1.2 hG.1 e₁ he hev hD hl _ hM hA hB
  have hiso := isIso_cylinderMor (BordismPresentation.ModularFunctor.model D.parametrized) D.model
    (ParametrizedSurface.Morphism.id D.parametrized) lX
  obtain ⟨x, hx⟩ : ∃ x, Th.functor.map
      (cylinderMor (BordismPresentation.ModularFunctor.model D.parametrized) D.model
        (ParametrizedSurface.Morphism.id D.parametrized) lX) x =
      (e₁ _).symm ((map A').hom (e _ y)) :=
    (FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (@asIso _ _ _ _ _ hiso))).surjective _
  have hy : e _ y = (map A).hom (e₁ _ (Th.functor.map
      (cylinderMor (BordismPresentation.ModularFunctor.model D.parametrized) D.model
        (ParametrizedSurface.Morphism.id D.parametrized) lX) x)) := by
    rw [hx, LinearEquiv.apply_symm_apply]
    exact (congrArg (fun f => f.hom (e _ y))
      (D.map_comp_cylinders hG.1 (δ twoSpheres) lX hA' hA).1).symm
  -- reading is linear in the vector of the parts
  let Φ : Th.functor.obj ⟨(BordismPresentation.ModularFunctor.model D.parametrized).decorate lX⟩
      →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [col (l 3), col (l 2), col (l 1), col (l 0)]) :=
    Linear.rightComp ℂ (𝟙_ C) (eqToHom (congrArg tensorWord (ofFn_rev_four fun j => col (l j)))) ∘ₗ
      (R l).toLinearMap ∘ₗ (e (standardLabeled l)).symm.toLinearMap ∘ₗ (map B).hom ∘ₗ
      (e₁ _).toLinearMap ∘ₗ (Th.functor.map (glueMor hD.gluing rfl rfl hl k ≫
        cylinderMor (BordismPresentation.ModularFunctor.model D'.parametrized) D'.model
          (ParametrizedSurface.Morphism.id D'.parametrized) fun j => col (L j))).hom.hom
  have hΦ : R l ((V.glueIso G L).symm (DirectSum.lof ℂ Λ
      (fun ν => V.obj (Labeled.mk twoSpheres (G.label L ν))) a y)) ≫
        eqToHom (congrArg tensorWord (ofFn_rev_four fun j => col (l j))) = Φ x := by
    show _ = R l ((e (standardLabeled l)).symm ((map B).hom (e₁ _ _))) ≫ _
    refine congrArg (fun v => R l v ≫ _) ((LinearEquiv.eq_symm_apply _).2 ?_)
    exact ((hMe y).trans (congrArg (map M).hom hy)).trans (hk x)
  refine hΦ.symm ▸ ?_
  -- the vectors of the parts go to the glued words
  have htop := span_union_sphereVec_eq_top hθ hr hT M₀ hev P₁ P₂ U hn
  refine (Submodule.span_le (p := Submodule.comap Φ (Submodule.span ℂ _))).2 ?_
    (htop.symm ▸ Submodule.mem_top (x := x))
  rintro _ ⟨u, v, rfl⟩
  refine Submodule.subset_span ⟨k, u ≫ eqToHom (congrArg tensorWord hS.symm),
    v ≫ eqToHom (congrArg tensorWord hS'.symm), ?_⟩
  have hfus := map_glueMor_sphereVec hθ hr hT M₀ hev P₁ P₂ U hfst hsnd hD.gluing Q hlow hupp hleft
    hright hn rfl rfl hl k hS hS' hAB (u ≫ eqToHom (congrArg tensorWord hS.symm))
    (v ≫ eqToHom (congrArg tensorWord hS'.symm))
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hfus
  generalize hz : (λ_ (𝟙_ C)).inv ≫ ((u ≫ eqToHom (congrArg tensorWord hS.symm)) ⊗ₘ
    (v ≫ eqToHom (congrArg tensorWord hS'.symm))) ≫
      contractPair [col (l 3), col (l 2)] k [col (l 1), col (l 0)] = z
  have hw : [col (l 3), col (l 2), col (l 1), col (l 0)] =
      List.ofFn fun j : Fin 4 => col (L (P.order j)) :=
    ((ofFn_label_order hP l).trans (ofFn_rev_four fun j => col (l j))).symm
  have hc : (List.ofFn fun j => col (L (P.order j))) = List.ofFn fun j => col (L (Q.order j)) :=
    congrArg List.ofFn (funext fun j => by rw [hP, hQ])
  have hs := DiscFamily.map_readVec_eq_of_sides (D := F) (D' := D') hG.1 he M₀ hev
    (allProjective hθ) P Q (fun j => (hQ j).trans (hP j).symm) (hQlo.trans hlo.symm)
    (hQup.trans hup.symm) (δ (standardSphere 4)) (fun j => col (L j)) hB₀ hB hc
    (z ≫ eqToHom (congrArg tensorWord hw))
  have h₀ := hR l B₀ hB₀ (z ≫ eqToHom (congrArg tensorWord hw))
  simp only [Category.assoc, eqToHom_trans] at h₀ hs
  symm
  show CategoryStruct.comp (R l ((e (standardLabeled l)).symm ((map B).hom (e₁ _
    ((Th.functor.map (glueMor hD.gluing rfl rfl hl k ≫ _)) _))))) _ = z
  refine (congrArg (fun w => R l ((e (standardLabeled l)).symm ((map B).hom (e₁ _ w))) ≫ _)
    ((BordismPresentation.ModularFunctor.map_map_apply Th _ _ _).symm.trans
      (congrArg (Th.functor.map _) (hfus.trans (congrArg _
        (show _ = z ≫ eqToHom (congrArg tensorWord hAB) by
          rw [← hz]; simp only [Category.assoc])))))).trans ?_
  have key : R l ((e (standardLabeled l)).symm ((map B).hom (e₁ _
      (D'.readVec M₀ hev (allProjective hθ) Q (fun j => col (L j))
        (z ≫ eqToHom (congrArg tensorWord hAB)))))) =
      z ≫ eqToHom (congrArg tensorWord (hw.trans (ofFn_label_order hP l))) := by
    rw [← hs]
    refine (congrArg (fun w => R l ((e (standardLabeled l)).symm w)) h₀.symm).trans ?_
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  refine (congrArg (fun w => CategoryStruct.comp w _) key).trans ?_
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Span

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}
  {Λ : Type} [ModularFunctor.LabelSet Λ] [Finite Λ] {col : Λ → C} {V : BordismB.ModularFunctor Λ}

/-- **Loops separate the labels of a Turaev functor** whose colours list the simple objects, when
the loop scalars do. -/
theorem separatesLabels_of_isTuraevModularFunctor (hθ : TensorCat.IsModular ℂ θ)
    (hr : r ^ 2 = TensorCat.premodularDim ℂ θ) (hV : IsTuraevModularFunctor θ r col V)
    (σ : Λ ≃ TensorCat.SimpleClass C) (hσ : ∀ a, Nonempty (col a ≅ (σ a).out))
    (hone : Nonempty (col ModularFunctor.LabelSet.one ≅ 𝟙_ C))
    (hne : ∀ a a', a ≠ a' → ∃ b,
      TensorCat.endScalar ℂ (TensorCat.sPairing θ (col a) (col b)) /
          (TensorCat.ribbonScalarDim ℂ θ (col a) * TensorCat.ribbonScalarDim ℂ θ (col b)) ≠
        TensorCat.endScalar ℂ (TensorCat.sPairing θ (col a') (col b)) /
          (TensorCat.ribbonScalarDim ℂ θ (col a') * TensorCat.ribbonScalarDim ℂ θ (col b))) :
    SeparatesLabels V := by
  classical
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨ab, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let _ := @Fintype.ofFinite _ hθ.2.1
  obtain ⟨obj, map, μ, η, hG, δ, e, φ, hmor, -, hglue⟩ := hV
  obtain ⟨Th, Inv, e₁, hT, he, -, -⟩ := exists_graphTheory_of_isGraphTQFT hθ hr hG
  obtain ⟨M₀⟩ := CGP.UnitBall.nonempty_model
  obtain ⟨F, P, hP, hsign, hinf, hloc, f, hf, hfd, hfk, hΦ⟩ := exists_standardStructure 4
  obtain ⟨hlo, hup⟩ := lower_upper_eq_of_sign P hsign hinf
  obtain ⟨R, key, hR⟩ := exists_readings (m := 3) hθ hr hG hmor hT he (hT.respectsEval hθ)
    (allProjective hθ) M₀ hP
  obtain ⟨G, hrigid, hspan⟩ := exists_glueing_reading_mem_span hθ hr hG hglue hT he
    (hT.respectsEval hθ) M₀ hP hlo hup hR
  have hsimple : ∀ a, Simple (col a) := fun a =>
    let ⟨i⟩ := hσ a
    Simple.of_iso i
  have hnot : ∀ a, a ≠ ModularFunctor.LabelSet.one → IsEmpty (col a ≅ 𝟙_ C) := fun a ha =>
    ⟨fun i => by
    obtain ⟨i₁⟩ := hσ a
    obtain ⟨i₂⟩ := hσ (ModularFunctor.LabelSet.one : Λ)
    obtain ⟨i₀⟩ := hone
    exact ha (σ.injective (Quotient.out_equiv_out.1 ⟨i₁.symm ≪≫ i ≪≫ i₀.symm ≪≫ i₂⟩))⟩
  refine ⟨glueFirst, glueSecond, glueMap, glueing, range_seam_glueing, exists_collapse_eq_inl_iff,
    fun a a' ha => ?_⟩
  obtain ⟨b, hb⟩ := hne a a' ha
  refine ⟨b, fun g hg => ⟨fun ν =>
    TensorCat.endScalar ℂ (TensorCat.sPairing θ (col ν) (col b)) /
      (TensorCat.ribbonScalarDim ℂ θ (col ν) * TensorCat.ribbonScalarDim ℂ θ (col b)),
    fun ν x hx => ?_, hb⟩⟩
  -- the labels after the rotation
  let l : Fin 4 → Λ := loopLabels ν b
  let l₁ : Fin 4 → Λ := ![b, ν, ModularFunctor.LabelSet.dual b, ModularFunctor.LabelSet.dual ν]
  let l' : Fin 4 → Λ := ![ModularFunctor.LabelSet.dual ν, ν, b, ModularFunctor.LabelSet.dual b]
  let l₁' : Fin 4 → Λ := ![ModularFunctor.LabelSet.dual ν, b, ν, ModularFunctor.LabelSet.dual b]
  have hr0 : ∀ j : Fin 4, l' (j + 1) = l j := fun j => by fin_cases j <;> rfl
  have hr1 : ∀ j : Fin 4, l₁' (j + 1) = l₁ j := fun j => by fin_cases j <;> rfl
  have hs0 : ∀ j : Fin 4, l₁ (_root_.Equiv.swap 0 (0 + 1) j) = l j := fun j => by
    fin_cases j <;> rfl
  have hs1 : ∀ j : Fin 4, l (_root_.Equiv.swap 0 (0 + 1) j) = l₁ j := fun j => by
    fin_cases j <;> rfl
  have ht0 : ∀ j : Fin 4, l₁' (_root_.Equiv.swap (leftMark (0 : Fin (3 - 1))).succ
      ((leftMark (0 : Fin (3 - 1))).succ + 1) j) = l' j := fun j => by fin_cases j <;> rfl
  have ht1 : ∀ j : Fin 4, l' (_root_.Equiv.swap (leftMark (0 : Fin (3 - 1))).succ
      ((leftMark (0 : Fin (3 - 1))).succ + 1) j) = l₁' j := fun j => by fin_cases j <;> rfl
  let H₀ := standardHom (halfTurn 4 (by norm_num) 0) _ (halfTurn_apply 4 (by norm_num) 0) hs0 0
  let H₁ := standardHom (halfTurn 4 (by norm_num) 0) _ (halfTurn_apply 4 (by norm_num) 0) hs1 0
  let K₀ := standardHom (halfTurn (3 + 1) (by norm_num) (leftMark (0 : Fin (3 - 1))).succ) _
    (halfTurn_apply (3 + 1) (by norm_num) (leftMark (0 : Fin (3 - 1))).succ) ht0 0
  let K₁ := standardHom (halfTurn (3 + 1) (by norm_num) (leftMark (0 : Fin (3 - 1))).succ) _
    (halfTurn_apply (3 + 1) (by norm_num) (leftMark (0 : Fin (3 - 1))).succ) ht1 0
  have hg' : g ν = H₀ ≫ H₁ := by
    refine Labeled.Hom.ext ((hg ν).trans ?_)
    rw [standardHom_comp]
    rfl
  -- the glueing carried by the rotation
  have hglued : ∀ κ, glueing.IsGluedMorphism G (MarkedSurface.Morphism.id twoSpheres)
      (rigidStepHom hr0 0).toMorphism ∧
      (MarkedSurface.Morphism.id twoSpheres).PreservesLabels
        (glueing.label (standardLabeled l).label κ) (G.label (standardLabeled l').label κ) := by
    intro κ
    have h : glueing.IsGluedMorphism G (MarkedSurface.Morphism.id twoSpheres)
        (rigidStepHom hr0 0).toMorphism :=
      ⟨rfl, ⟨_, Morphism.isMarkedDiffeo_refl twoSpheres⟩, rigidStep 4, rfl, rfl, rfl, rfl,
        fun y _ => hrigid y⟩
    exact ⟨h, preservesLabels_of_isGluedMorphism h (rigidStepHom hr0 0).preservesLabels κ⟩
  let ι : ∀ κ, Labeled.mk twoSpheres (glueing.label (standardLabeled l).label κ) ⟶
      Labeled.mk twoSpheres (G.label (standardLabeled l').label κ) := fun κ =>
    ⟨MarkedSurface.Morphism.id twoSpheres, (hglued κ).2⟩
  have hmove : ∀ z κ, V.glueIso G (standardLabeled l').label (V.map (rigidStepHom hr0 0) z) κ =
      V.map (ι κ) (V.glueIso glueing (standardLabeled l).label z κ) :=
    V.glueIso_map glueing G _ _ (rigidStepHom hr0 0) ι fun κ => (hglued κ).1
  have hconj : V.map (rigidStepHom hr0 0) (V.map (g ν) x) =
      V.map K₁ (V.map K₀ (V.map (rigidStepHom hr0 0) x)) := by
    simp only [← map_comp_apply, hg']
    refine congrArg (fun h => V.map h x) ?_
    rw [Category.assoc, SkeinInputs.halfTurnHom_comp_rigidStepHom (by norm_num) hr1 hr0 0
      (leftMark (0 : Fin (3 - 1))).succ (by decide) hs1 ht1, ← Category.assoc,
      SkeinInputs.halfTurnHom_comp_rigidStepHom (by norm_num) hr0 hr1 0
      (leftMark (0 : Fin (3 - 1))).succ (by decide) hs0 ht0, Category.assoc]
  -- the functional
  have := hsimple ν
  have := hsimple b
  obtain ⟨Ψ, hkill, hloop⟩ := exists_loop_functional hθ (col ν)
    (col (ModularFunctor.LabelSet.dual ν)) (col b) (col (ModularFunctor.LabelSet.dual b))
    ⟨φ (ModularFunctor.LabelSet.dual ν) ≪≫
      eqToIso (congrArg (fun a => (col a)ᘁ) (ModularFunctor.LabelSet.dual_dual ν))⟩
  let word : V.obj (standardLabeled l') →ₗ[ℂ]
      (𝟙_ C ⟶ tensorWord [col (l' 3), col (l' 2), col (l' 1), col (l' 0)]) :=
    Linear.rightComp ℂ (𝟙_ C) (eqToHom (congrArg tensorWord (ofFn_rev_four fun j => col (l' j)))) ∘ₗ
      (R l').toLinearMap
  let inc : ∀ κ, V.obj (Labeled.mk twoSpheres (G.label (standardLabeled l').label κ)) →ₗ[ℂ]
      (𝟙_ C ⟶ tensorWord [col (l' 3), col (l' 2), col (l' 1), col (l' 0)]) := fun κ =>
    word ∘ₗ (V.glueIso G (standardLabeled l').label).symm.toLinearMap ∘ₗ
      DirectSum.lof ℂ Λ
        (fun ν => V.obj (Labeled.mk twoSpheres (G.label (standardLabeled l').label ν))) κ
  have hW : ∀ κ, (κ ≠ ModularFunctor.LabelSet.one → ∀ y, Ψ (inc κ y) = 0) ∧
      (κ = ModularFunctor.LabelSet.one → ∀ y,
        Ψ (inc κ y ≫ braidAt [col (l' 3)] (col (l' 2)) (col (l' 1)) [col (l' 0)] ≫
          braidAt [col (l' 3)] (col (l' 1)) (col (l' 2)) [col (l' 0)]) =
        (TensorCat.endScalar ℂ (TensorCat.sPairing θ (col ν) (col b)) /
          (TensorCat.ribbonScalarDim ℂ θ (col ν) * TensorCat.ribbonScalarDim ℂ θ (col b))) •
            Ψ (inc κ y) ∧ (Ψ (inc κ y) = 0 → inc κ y = 0)) := by
    intro κ
    have hlab : G.label (standardLabeled l').label κ glueSecond = ModularFunctor.LabelSet.dual κ :=
      G.label_right _ _
    constructor
    · intro hκ y
      refine (Submodule.span_le (p := LinearMap.ker Ψ)).2 ?_ (hspan l' κ y)
      rintro _ ⟨c, u, v, rfl⟩
      refine hkill _ _ (hsimple _) ?_ c u v
      rw [hlab]
      refine hnot _ fun h => hκ ?_
      rw [← ModularFunctor.LabelSet.dual_dual κ, h, ModularFunctor.LabelSet.dual_one]
    · rintro rfl y
      refine hloop _ _ ?_ (inc _ y) (hspan l' _ y)
      rw [hlab, ModularFunctor.LabelSet.dual_one]
      exact hone
  -- read the double half turn
  let w := V.map (rigidStepHom hr0 0) x
  have hturn : word (V.map K₁ (V.map K₀ w)) = word w ≫
      braidAt [col (l' 3)] (col (l' 2)) (col (l' 1)) [col (l' 0)] ≫
        braidAt [col (l' 3)] (col (l' 1)) (col (l' 2)) [col (l' 0)] := by
    have e₀ := key.map_halfTurn hf hfd hfk hΦ hloc (by norm_num) l' l₁' (0 : Fin (3 - 1))
      [col (l' 3)] (col (l' 2)) (col (l' 1)) [col (l' 0)] ht0 rfl rfl rfl w
    have e₁ := key.map_halfTurn hf hfd hfk hΦ hloc (by norm_num) l₁' l' (0 : Fin (3 - 1))
      [col (l' 3)] (col (l' 1)) (col (l' 2)) [col (l' 0)] ht1 rfl rfl rfl (V.map K₀ w)
    show R l' (V.map K₁ (V.map K₀ w)) ≫ _ = (R l' w ≫ _) ≫ _
    rw [e₁, e₀]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    simp
  let one' : Λ := ModularFunctor.LabelSet.one
  have hfix : ∀ z,
      Ψ (word z) = Ψ (inc one' (V.glueIso G (standardLabeled l').label z one')) := by
    intro z
    have h : Ψ ∘ₗ word ∘ₗ (V.glueIso G (standardLabeled l').label).symm.toLinearMap =
        Ψ ∘ₗ inc one' ∘ₗ DirectSum.component ℂ Λ
          (fun ν => V.obj (Labeled.mk twoSpheres (G.label (standardLabeled l').label ν))) one' := by
      refine DirectSum.linearMap_ext ℂ fun κ => LinearMap.ext fun y => ?_
      show Ψ (inc κ y) = Ψ (inc one' (DirectSum.component ℂ Λ
        (fun ν => V.obj (Labeled.mk twoSpheres (G.label (standardLabeled l').label ν))) _
        (DirectSum.lof ℂ Λ
          (fun ν => V.obj (Labeled.mk twoSpheres (G.label (standardLabeled l').label ν))) κ y)))
      by_cases hκ : κ = one'
      · subst hκ
        rw [DirectSum.component.lof_self]
      · rw [DirectSum.component.of, dif_neg hκ]
        exact ((hW κ).1 hκ y).trans ((congrArg Ψ (map_zero _)).trans (map_zero Ψ)).symm
    have h' := LinearMap.congr_fun h (V.glueIso G (standardLabeled l').label z)
    refine (congrArg (fun v => Ψ (word v)) (LinearEquiv.symm_apply_apply _ z).symm).trans
      (h'.trans rfl)
  have hw1 : word w = inc one' (V.glueIso G (standardLabeled l').label w one') := by
    show word w = word ((V.glueIso G (standardLabeled l').label).symm _)
    refine congrArg word ((LinearEquiv.eq_symm_apply _).2 (DFinsupp.ext fun κ => ?_))
    by_cases hκ : κ = one'
    · subst hκ
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      rfl
    · refine (hmove x κ).trans (((congrArg (V.map (ι κ)) (hx κ hκ)).trans (map_zero _)).trans ?_)
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hκ]
  have hzero : ∀ y, inc one' y = 0 → y = 0 := fun y hy => by
    have h1 : (V.glueIso G (standardLabeled l').label).symm (DirectSum.lof ℂ Λ
        (fun ν => V.obj (Labeled.mk twoSpheres (G.label (standardLabeled l').label ν)))
        ModularFunctor.LabelSet.one y) = 0 :=
      (R l').map_eq_zero_iff.1 (Limits.zero_of_comp_mono _ hy)
    refine DirectSum.of_injective (β := fun ν => V.obj (Labeled.mk twoSpheres
      (G.label (standardLabeled l').label ν))) _ ?_
    rw [map_zero, ← DirectSum.lof_eq_of ℂ]
    exact ((V.glueIso G (standardLabeled l').label).symm.map_eq_zero_iff).1 h1
  refine (bijective_map V (ι one')).injective ?_
  refine ((hmove _ _).symm.trans ?_).trans ((map_smul _ _ _).trans
    (congrArg (_ • ·) (hmove x _).symm)).symm
  rw [hconj]
  refine sub_eq_zero.1 (hzero _ (((hW _).2 rfl _).2 ?_))
  refine ((congrArg Ψ (map_sub _ _ _)).trans (map_sub Ψ _ _)).trans (sub_eq_zero.2 ?_)
  refine ((hfix _).symm.trans ?_).trans
    (((congrArg Ψ (map_smul _ _ _)).trans (map_smul Ψ _ _)).symm)
  exact (congrArg Ψ (hturn.trans (congrArg (fun v => CategoryStruct.comp v _) hw1))).trans
    ((hW _).2 rfl _).1

open Homfly in
/-- **Loops separate the labels of the skein modular functor.** -/
theorem separatesLabels_of_isSkeinModularFunctor {N K : ℕ} {hN : 2 ≤ N} (hK : 1 ≤ K)
    {V : BordismB.ModularFunctor (LevelLabel hN K)} (hV : IsSkeinModularFunctor hN K V) :
    SeparatesLabels V := by
  have hmod := QuantisationTheory.SkeinFunctor.isModular_levelTwist hN hK
  obtain ⟨e, he⟩ := QuantisationTheory.SkeinFunctor.exists_simpleClassEquiv_levelColour hN hK
  refine separatesLabels_of_isTuraevModularFunctor hmod
    (QuantisationTheory.SkeinFunctor.sq_positiveRoot_levelTwist hN hK).2 hV e
    (fun a => (he a).map Iso.symm) ?_ fun a a' ha => ?_
  · exact QuantisationTheory.SkeinFunctor.nonempty_levelColour_one_iso_unit hK
  · obtain ⟨b, hb⟩ := QuantisationTheory.SkeinFunctor.exists_loopRatio_ne hK ha
    refine ⟨b, fun h => hb ?_⟩
    have := hmod.1.1
    obtain ⟨i⟩ := he b
    have : Simple (QuantisationTheory.SkeinFunctor.levelColour b) := Simple.of_iso i.symm
    let _ := @Fintype.ofFinite _ hmod.2.1
    have hd := TensorCat.ribbonScalarDim_ne_zero ℂ (QuantisationTheory.SkeinFunctor.levelTwist N K)
      (QuantisationTheory.SkeinFunctor.levelColour b)
    rw [← div_div, ← div_div] at h
    exact (div_left_inj' hd).1 h

end FarTopology.ConformalBlocks.Separation

end
