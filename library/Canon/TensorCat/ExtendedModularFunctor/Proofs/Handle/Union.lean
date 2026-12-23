/-
Handle cobordisms commute with disjoint union.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueClass
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Lagrangian
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.UnionMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Relabel

/-!
# Gluing commutes with disjoint union

When a gluing is made in the first part of a disjoint union, the class of a handle of the gluing
of the union is the tensor product of the class of a handle of the gluing with the identity of
the second part, read through the isomorphisms of the models of the unions.

## Main results

* `BordismPresentation.ModularFunctor.IsHandle.exists_union`.
* `BordismPresentation.ModularFunctor.glueClass_union`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {S S' R U U' : ParametrizedSurface} {a b : S.index} {G : Gluing S a b S'}
  {P : Union S R U} {P' : Union S' R U'}
  {G' : Gluing U (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) U'}
  {X : SmoothModel S} {Y : SmoothModel S'} {V V' : C}
  {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))} {lS : S.index → C} {l : S'.index → C}
  {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}
  (hfun : ∀ x ∈ U.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
  (hkeep : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))

include hfun hkeep

/-- **A handle and a cylinder together are a handle of the union.** -/
theorem IsHandle.exists_union (hW : IsHandle G X Y E W) (Z : SmoothModel R) (m : R.index → C)
    {n : U.index → C} {n' : U'.index → C} (hn : n = unionLab P lS m)
    (hn' : n' = unionLab P' l m) :
    ∃ (W' : DecoratedCobordism ((unionModel P X Z).decorate n) ((unionModel P' Y Z).decorate n'))
      (hW' : IsHandle G' (unionModel P X Z) (unionModel P' Y Z) E W'),
      Cob.homMk (S := (⟨(unionModel P X Z).decorate n⟩ : Cob (cobordismLaws C)))
          (T := ⟨(unionModel P' Y Z).decorate n'⟩) W' hW'.isAdmissible ≫
          Cob.ofIso (L := cobordismLaws C) (S := ⟨(unionModel P' Y Z).decorate n'⟩)
            (T := ⟨(Y.decorate l).sum (Z.decorate m)⟩) (unionModelIso P' Y Z hn') =
        Cob.ofIso (L := cobordismLaws C) (S := ⟨(unionModel P X Z).decorate n⟩)
            (T := ⟨(X.decorate lS).sum (Z.decorate m)⟩) (unionModelIso P X Z hn) ≫
          (Cob.homMk (S := (⟨X.decorate lS⟩ : Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) W
              hW.isAdmissible ⊗ₘ 𝟙 (⟨Z.decorate m⟩ : Cob (cobordismLaws C))) := by
  obtain ⟨N, hN, hcyl⟩ := (cobordismLaws C).exists_cylinder (SurfaceIso.refl (Z.decorate m))
  obtain ⟨c, hc, hcfig⟩ := exists_isCylinderLine Z hcyl
  have had := hW.isAdmissible
  obtain ⟨M, hM, hU⟩ := (cobordismLaws C).exists_union W N had hN
  obtain ⟨hV, hV', hl, hw, q, hq, hfig⟩ := hW
  obtain ⟨Φ, ⟨-, hin, hout⟩, hf₁, hf₂, hMw⟩ := id hU
  have hmap : IsHandleMap G' (unionModel P X Z) (unionModel P' Y Z)
      ((M.relabelIn (unionModelIso P X Z hn)).relabelOut
        (unionModelIso P' Y Z hn').symm).toBordismB
      (unionMap Φ q c) (1 / 4) :=
    IsHandleMap.union Φ hfun hkeep hq hc hin hout
  have hW' : IsHandle G' (unionModel P X Z) (unionModel P' Y Z) E
      ((M.relabelIn (unionModelIso P X Z hn)).relabelOut (unionModelIso P' Y Z hn').symm) := by
    refine ⟨?_, ?_, fun k => ?_, ?_, unionMap Φ q c, hmap, ?_⟩
    · simp [hn, unionLab, hV]
    · simp [hn, unionLab, hV']
    · obtain ⟨j | i, rfl⟩ := P'.indexEquiv.symm.surjective k
      · simp [hn, hn', unionLab, keep_union_inl hkeep, hl]
      · simp [hn, hn', unionLab, keep_union_inr hkeep]
    · show M.weight = 0
      rw [hMw, hw, hcyl.choose_spec.2.2]
      rfl
    · refine Eq.trans ?_
        (IsHandleMap.figure_union Φ hkeep hq hc (m := m) E hV hV' hn).symm
      show M.graph.figure = _
      rw [← hfig, ← hcfig]
      exact Prod.ext hf₁ hf₂
  refine ⟨_, hW', (homMk_comp_ofIso_eq_relabelOut _ _).trans ?_⟩
  rw [show 𝟙 (⟨Z.decorate m⟩ : Cob (cobordismLaws C)) = Cob.homMk
      (S := (⟨Z.decorate m⟩ : Cob (cobordismLaws C))) (T := ⟨Z.decorate m⟩) N hN from
    (Cob.ofIso_refl _).symm.trans (Cob.ofIso_eq_homMk _ hN hcyl)]
  refine Eq.trans ?_ (congrArg₂ CategoryStruct.comp rfl (Cob.homMk_tensor had hN hM hU)).symm
  refine Eq.trans ?_ (ofIso_comp_homMk_eq_relabelIn hM _).symm
  refine Cob.homMk_congr _ _ ?_
  have h := DecoratedCobordism.relabelOut_relabelOut_symm (M.relabelIn (unionModelIso P X Z hn))
    (unionModelIso P' Y Z hn').symm
  exact h ▸ DecoratedCobordism.isDiffeomorphic_refl _

/-- **The classes of gluings commute with disjoint union.** -/
theorem glueClass_union {n : U.index → C} {n' : U'.index → C} (m : R.index → C)
    (hn : n = unionLab P lS m) (hn' : n' = unionLab P' l m) (hW : IsHandle G X Y E W)
    {X' : SmoothModel U} {Y' : SmoothModel U'}
    {W' : DecoratedCobordism (X'.decorate n) (Y'.decorate n')} (hW' : IsHandle G' X' Y' E W')
    (X₀ : SmoothModel S) (Y₀ : SmoothModel S') (Z : SmoothModel R) :
    glueClass (unionModel P X₀ Z) (unionModel P' Y₀ Z) hW' ≫
        Cob.ofIso (L := cobordismLaws C) (S := ⟨(unionModel P' Y₀ Z).decorate n'⟩)
          (T := ⟨(Y₀.decorate l).sum (Z.decorate m)⟩) (unionModelIso P' Y₀ Z hn') =
      Cob.ofIso (L := cobordismLaws C) (S := ⟨(unionModel P X₀ Z).decorate n⟩)
          (T := ⟨(X₀.decorate lS).sum (Z.decorate m)⟩) (unionModelIso P X₀ Z hn) ≫
        (glueClass X₀ Y₀ hW ⊗ₘ 𝟙 (⟨Z.decorate m⟩ : Cob (cobordismLaws C))) := by
  obtain ⟨W'', hW'', h⟩ := hW.exists_union hfun hkeep Z m hn hn'
  rw [glueClass_eq hW'' hW' hW''.carriesLagrangians hW'.carriesLagrangians]
  subst hn hn'
  have hin := cylinderMor_union (C := C) P P X₀ Z X Z (Morphism.id S) (Morphism.id R)
    (Morphism.id U) (hf := Homeomorph.refl _) (hg := Homeomorph.refl _) (hk := Homeomorph.refl _)
    ⟨isDiscHomeo_refl, rfl⟩ ⟨isDiscHomeo_refl, rfl⟩ ⟨isDiscHomeo_refl, rfl⟩
    (fun x => by cases h : P.homeo x <;> exact h.trans rfl) rfl lS m rfl
  have hout := cylinderMor_union (C := C) P' P' Y Z Y₀ Z (Morphism.id S') (Morphism.id R)
    (Morphism.id U') (hf := Homeomorph.refl _) (hg := Homeomorph.refl _) (hk := Homeomorph.refl _)
    ⟨isDiscHomeo_refl, rfl⟩ ⟨isDiscHomeo_refl, rfl⟩ ⟨isDiscHomeo_refl, rfl⟩
    (fun x => by cases h : P'.homeo x <;> exact h.trans rfl) rfl l m rfl
  rw [cylinderMor_id] at hin hout
  have key : ∀ {D : Type _} [Category D] {A B B' E E' F F' H : D} {p : A ⟶ B} {w : B ⟶ B'}
      {r : B' ⟶ E} {j : E ⟶ E'} {i₁ : B' ⟶ F'} {r' : F' ⟶ E'} {i₀ : B ⟶ F} {w' : F ⟶ F'}
      {i : A ⟶ H} {p' : H ⟶ F}, p ≫ i₀ = i ≫ p' → w ≫ i₁ = i₀ ≫ w' → r ≫ j = i₁ ≫ r' →
      (p ≫ w ≫ r) ≫ j = i ≫ p' ≫ w' ≫ r' := fun {D} _ {A B B' E E' F F' H p w r j i₁ r' i₀ w' i p'}
      e₁ e₂ e₃ => by
    rw [Category.assoc, Category.assoc, e₃, ← Category.assoc w, e₂, Category.assoc,
      ← Category.assoc, e₁, Category.assoc]
  refine (key hin h hout).trans ?_
  refine congrArg₂ CategoryStruct.comp rfl ((congrArg₂ CategoryStruct.comp rfl
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _)).trans
    ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans ?_))
  exact congrArg₂ MonoidalCategoryStruct.tensorHom rfl
    ((congrArg₂ CategoryStruct.comp rfl (Category.id_comp _)).trans (Category.id_comp _))

end BordismPresentation.ModularFunctor

end
