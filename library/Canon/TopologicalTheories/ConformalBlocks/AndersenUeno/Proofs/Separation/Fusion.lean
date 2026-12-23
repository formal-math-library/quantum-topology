/-
The fusion of two spheres on vectors, for colours of any kind.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Field

/-!
# The fusion of two spheres, for all colours

The vectors of two spheres, glued along the last circle of the first and the first circle of the
second by a pairing of their colours, give the vector of the contraction of the two morphisms.
This is `BordismPresentation.ModularFunctor.HasInvariantValue.sphereEquiv_fusion` without the
restriction to representatives of simple classes.

## Main results

* `FarTopology.ConformalBlocks.Separation.map_glueMor_sphereVec`: the equation.
-/

open BordismB BordismB.ParametrizedSurface RibbonGraphB CategoryTheory MonoidalCategory
open BordismPresentation.ModularFunctor DGGPR DGGPR.Spanning TensorCat
open scoped TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks.Separation

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {r : ℂ}
  {Th : GraphTheory C}

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [Fintype (TensorCat.SimpleClass C)] in
/-- The vectors of two fillings of the parts, read in the union. -/
theorem map_unionCob_inv_vector {S S' X : ParametrizedSurface} (U : Union S S' X)
    {lS : S.index → C} {lS' : S'.index → C} {lX : X.index → C} (hn : lX = unionLab U lS lS')
    (a : 𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨(model S).decorate lS⟩)
    (b : 𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨(model S').decorate lS'⟩) :
    Th.functor.map (unionCob U (model S) (model S') (model X) hn).inv
        ((Th.monoidal.μIso _ _).hom (Th.vector a ⊗ₜ[ℂ] Th.vector b)) =
      Th.vector ((λ_ (𝟙_ (Cob (cobordismLaws C)))).inv ≫ (a ⊗ₘ b) ≫
        (unionCob U (model S) (model S') (model X) hn).inv) := by
  rw [GraphTheory.μIso_hom_vector, GraphTheory.map_vector, Category.assoc]

/-- **The fusion of two spheres on vectors**, for all colours. -/
theorem map_glueMor_sphereVec (h : IsModular ℂ θ) (hr : r ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I r Th) (M : CGP.UnitBall.Model) (hev : RespectsEval θ Th)
    {S S' X T : ParametrizedSurface} {n m : ℕ} (P : StandardSphere S (n + 1))
    (P' : StandardSphere S' (m + 1)) (U : Union S S' X) {a b : X.index}
    (hfa : U.indexEquiv a = .inr (P'.order 0))
    (hfb : U.indexEquiv b = .inl (P.order (Fin.last n))) (G : Gluing X a b T)
    (Q : StandardSphere T (n + m))
    (hlow : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (hupp : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (hleft : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (hright : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    {lS : S.index → C} {lS' : S'.index → C} {l : T.index → C} {lX : X.index → C} {p q : C}
    (hn : lX = unionLab U lS lS') (ha : lX a = p) (hb : lX b = q)
    (hl : ∀ j, lX (G.keep j) = l j) (c : q ⊗ p ⟶ 𝟙_ C) {A B : List C}
    (hS : A ++ [q] = List.ofFn fun k => lS (P.order k))
    (hS' : p :: B = List.ofFn fun k => lS' (P'.order k))
    (hAB : A ++ B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (A ++ [q])) (v : 𝟙_ C ⟶ tensorWord (p :: B)) :
    Th.functor.map (glueMor G ha hb hl c)
        (Th.functor.map (unionCob U (model S) (model S') (model X) hn).inv
          ((Th.monoidal.μIso _ _).hom
            (sphereVec M hev (allProjective h) P lS (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
              sphereVec M hev (allProjective h) P' lS'
                (v ≫ eqToHom (congrArg tensorWord hS'))))) =
      sphereVec M hev (allProjective h) Q l
        ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractPair A c B ≫
          eqToHom (congrArg tensorWord hAB)) := by
  obtain rfl : a = U.indexEquiv.symm (.inr (P'.order 0)) :=
    (Equiv.eq_symm_apply _).2 hfa
  obtain rfl : b = U.indexEquiv.symm (.inl (P.order (Fin.last n))) :=
    (Equiv.eq_symm_apply _).2 hfb
  have hproj := allProjective h
  have hlenA : A.length = n := by simpa using congrArg List.length hS
  have hP : IsPlacedRow (leftPlacement n) (fun k => lS (P.order k)) (leftRow A q) :=
    isPlacedRow_leftRow hlenA hS
  have hP' : IsPlacedRow (wordPlacement (m + 1)) (fun k => lS' (P'.order k))
      (wordRow (p :: B)) :=
    isPlacedRow_wordRow hS'
  have hQ : IsPlacedRow (fusedPlacement n m) (fun k => l (Q.order k)) (fusedRow A B) :=
    isPlacedRow_fusedRow hlenA hAB
  set u' := u ≫ (lastIso A q).hom ≫ eqToHom (obj_leftRow A q).symm with hu'
  set g := bentCoupon v ≫ eqToHom (obj_wordRow B).symm with hg
  obtain ⟨D₁, hD₁⟩ := RibbonDiagramB.isDrawn
    (ballExpr (leftExpr u') (RibbonDiagramB.id (leftRow A q)))
  obtain ⟨D₂, hD₂⟩ := RibbonDiagramB.isDrawn
    (ballExpr (rightExpr g) (RibbonDiagramB.id (wordRow (p :: B))))
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn
    (ballExpr (fusedExpr u' (mate c) g) (RibbonDiagramB.id (fusedRow A B)))
  have hA₁ := isAdmissible_of_ballExpr hproj (hP.ends_ne_nil (Nat.succ_ne_zero n)) M D₁ hD₁
  have hA₂ := isAdmissible_of_ballExpr hproj (hP'.ends_ne_nil (Nat.succ_ne_zero m)) M D₂ hD₂
  have hA : (drawnBall M D).IsAdmissible := by
    by_cases hnm : n + m = 0
    · obtain rfl : A = [] := List.length_eq_zero_iff.1 (by omega)
      obtain rfl : B = [] := List.length_eq_zero_iff.1 (by
        have := congrArg List.length hAB
        simp only [List.length_ofFn, List.nil_append] at this
        omega)
      obtain ⟨F, k, hfig, -⟩ := exists_closed_fusedExpr (θ := θ) u' (mate c) g
      exact isAdmissible_of_comp hproj (Y := leftRow [] q) (List.cons_ne_nil _ _) M F k
        (h₀ := 7 / 16) (d := 1 / 4) (by norm_num) (by norm_num) (by norm_num) D (hD.trans hfig)
    · exact isAdmissible_of_ballExpr hproj (hQ.ends_ne_nil hnm) M D hD
  have e₁ := sphereVec_eq_vector M hev hproj P lS hS hP (Nat.succ_ne_zero n)
    (inv (toLeftRow A q)) (leftExpr u') (u := u) (by
      have hinv : RibbonDiagramB.rowMap (toLeftRow A q) ≫
          RibbonDiagramB.rowMap (inv (toLeftRow A q)) = 𝟙 _ := by
        rw [← RibbonDiagramB.rowMap_comp, IsIso.hom_inv_id, RibbonDiagramB.rowMap_id]
      have key : ∀ {W X Y W' Y' : C} (u : W ⟶ X) (e : X = W') (e' : Y = Y') (t : W' ⟶ Y)
          (ti : Y ⟶ W') (l : X ⟶ Y'), eqToHom e ≫ t ≫ eqToHom e' = l → t ≫ ti = 𝟙 W' →
          (u ≫ l ≫ eqToHom e'.symm) ≫ ti ≫ eqToHom e.symm = u := by
        rintro W X Y _ _ u rfl rfl t ti l rfl hti
        simp [hti]
      rw [eval_leftExpr, hu']
      exact key u _ (obj_leftRow A q) _ _ _ (rowMap_toLeftRow A q) hinv) D₁ hD₁ hA₁
  have e₂ := sphereVec_eq_vector M hev hproj P' lS' hS' hP' (Nat.succ_ne_zero m)
    (𝟙 _) (rightExpr g) (u := v) (by
      rw [hg, eval_rightExpr, RibbonDiagramB.rowMap_id, Category.id_comp]
      exact (Category.assoc _ _ _).trans
        ((whisker_eq v (eqToHom_trans _ _)).trans (Category.comp_id v))) D₂ hD₂ hA₂
  rw [e₁, e₂, map_unionCob_inv_vector, GraphTheory.map_vector]
  refine (congrArg Th.vector (Eq.trans ?_ (homMk_fusion M P P' U G Q hlow hupp hleft hright hn
    ha hb hl c hP.boundary_pts hP'.boundary_pts hQ.boundary_pts u' g D₁ hD₁ D₂ hD₂ D hD hA₁ hA₂
    hA))).trans ((hT.sphereVec_eq_vector_fused h hr M hev Q l hlenA hAB u' (mate c) g D hD
      hA).symm.trans (congrArg (sphereVec M hev hproj Q l) ?_))
  · rw [← modelIso_tensor_comp_unionCob_inv U ((leftPlacement n).model P) (model S)
      (wordModel P') (model S') (model X) hn hn rfl, eqToHom_refl, Category.comp_id]
    have key : ∀ {K a a' b b' z w : Cob (cobordismLaws C)} (L : K ⟶ 𝟙_ _ ⊗ 𝟙_ _)
        (f : 𝟙_ _ ⟶ a) (f' : a ⟶ a') (f₂ : 𝟙_ _ ⟶ b) (f₂' : b ⟶ b') (i : a' ⊗ b' ⟶ z) (g : z ⟶ w),
        (L ≫ ((f ≫ f') ⊗ₘ (f₂ ≫ f₂')) ≫ i) ≫ g = L ≫ (f ⊗ₘ f₂) ≫ ((f' ⊗ₘ f₂') ≫ i) ≫ g := by
      intros
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    exact key _ _ _ _ _ _ _
  · rw [hu', hg]
    refine (congrArg (· ≫ eqToHom (congrArg tensorWord hAB))
      (eval_fusedExpr (θ := θ) c u v)).trans ?_
    exact (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

end FarTopology.ConformalBlocks.Separation

end
