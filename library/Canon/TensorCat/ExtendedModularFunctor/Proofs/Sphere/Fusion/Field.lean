/-
The fusion move of the theory of a modular category.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueLinear
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Equation
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Values
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Vectors

/-!
# The fusion move

The product of the vectors of two spheres, glued along the last circle of the first and the first
circle of the second, is the vector of the contraction of the two morphisms by the pairing, as
the two balls and the handle are the fused ball.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.sphereEquiv_fusion`.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function BordismB BordismB.ParametrizedSurface RibbonGraphB CategoryTheory
  MonoidalCategory
open DGGPR DGGPR.Spanning TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The disjoint union of changes of models, with equal colours identified. -/
theorem modelIso_tensor_comp_unionCob_inv {S T X : ParametrizedSurface} (P : Union S T X)
    (A A' : SmoothModel S) (B B' : SmoothModel T) (Z : SmoothModel X) {n n' : X.index → C}
    {l : S.index → C} {m : T.index → C} (hn : n = unionLab P l m) (hn' : n' = unionLab P l m)
    (h : (⟨Z.decorate n'⟩ : Cob (cobordismLaws C)) = ⟨Z.decorate n⟩) :
    ((cylinderMor A A' (Morphism.id S) l :
          (⟨A.decorate l⟩ : Cob (cobordismLaws C)) ⟶ ⟨A'.decorate l⟩) ⊗ₘ
        (cylinderMor B B' (Morphism.id T) m :
          (⟨B.decorate m⟩ : Cob (cobordismLaws C)) ⟶ ⟨B'.decorate m⟩)) ≫
        (unionCob P A' B' Z hn').inv ≫ eqToHom h =
      (unionCob P A B Z hn).inv := by
  subst hn hn'
  refine (whisker_eq _ (Category.comp_id _)).trans ?_
  exact (Iso.comp_inv_eq _).2 ((Iso.eq_inv_comp _).2
    (unionCob_modelIso P A A' B B' Z (n := unionLab P l m) (l := l) (m := m) rfl))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The boundary of the empty fused row is that of the unit. -/
theorem boundary_fusedRow_nil :
    RibbonDiagramB.boundary (fusedRow ([] : List C) []) =
      RibbonDiagramB.boundary FreeMonoidalCategory.unit := by
  have key : ∀ B B' : Boundary C, B.pts = B'.pts → B = B' := by
    rintro ⟨⟩ ⟨⟩ h
    cases h
    rfl
  refine key _ _ ?_
  rw [RibbonDiagramB.boundary_pts_eq, RibbonDiagramB.boundary_pts_eq]
  rfl

end General

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {r : ℂ}
  {Th : GraphTheory C}

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- With empty words the fused ball is closed: it is the drawing of two expressions one after the
other with the value of the fused expression. -/
theorem exists_closed_fusedExpr {p q : C}
    (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow [] q)) (c : q ⟶ pᘁ)
    (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow [])) :
    ∃ (F : RibbonDiagramB C FreeMonoidalCategory.unit (leftRow [] q))
      (k : RibbonDiagramB C (leftRow [] q) FreeMonoidalCategory.unit),
      (ballExpr (fusedExpr u c g) (RibbonDiagramB.id (fusedRow [] []))).figure =
          (F.comp k).figure.map (heightMap fun z => 7 / 16 + 1 / 4 * z) ∧
        RibbonDiagramB.eval θ F ≫ RibbonDiagramB.eval θ k =
          RibbonDiagramB.eval θ (fusedExpr u c g) ≫
            RibbonDiagramB.rowMap (ofFusedRow ([] : List C) []) := by
  refine ⟨(RibbonDiagramB.id _).comp (RibbonDiagramB.coupon _ _ u),
    ((RibbonDiagramB.id (wordRow ([] : List C))).tensor
      ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (q, true))
          (FreeMonoidalCategory.of (p, false)) c).comp
        (RibbonDiagramB.coupon (FreeMonoidalCategory.of (p, false)) (wordRow ([] : List C))
          g))).comp (RibbonDiagramB.struct (ofFusedRow ([] : List C) [])), ?_, ?_⟩
  · have hd : ∀ top, Differentiable ℝ (squeeze top) := fun top =>
      (contDiff_squeeze top).differentiable (by simp)
    have hz : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Differentiable ℝ (heightMap φ) := fun φ h =>
      (contDiff_heightMap h).differentiable (by simp)
    have hmap0 : ∀ φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, (⊥ : Figure C).map φ = ⊥ := fun φ => by
      simp [Figure.map]
      rfl
    have hb : (RibbonDiagramB.boundary (fusedRow ([] : List C) [])).cylinder = ⊥ := by
      rw [boundary_fusedRow_nil]
      exact cylinder_empty
    have hid : (RibbonDiagramB.id (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) :
        RibbonDiagramB C _ _).figure = (⊥ : Figure C) := cylinder_empty
    have hs : (RibbonDiagramB.struct (ofFusedRow ([] : List C) []) :
        RibbonDiagramB C _ _).figure = (⊥ : Figure C) :=
      le_bot_iff.1 (iSup₂_le fun z hz => nomatch hz)
    have h₁ : squeeze false ∘ squeeze true =
        (heightMap fun z : ℝ => 1 / 4 + z / 2) ∘ squeeze false := by
      funext p
      simp [squeeze, heightMap, level]
      ring
    have h₂ : squeeze true ∘ squeeze false =
        (heightMap fun z : ℝ => 1 / 4 + z / 2) ∘ squeeze true := by
      funext p
      simp [squeeze, heightMap, level]
      ring
    have key : ∀ K T Z S : Figure C, Z = ⊥ → S = ⊥ →
        (K.map (squeeze false) ⊔ T.map (squeeze true)).map (heightMap fun z : ℝ => 1 / 4 + z / 2) =
          (Z.map (squeeze false) ⊔ K.map (squeeze true)).map (squeeze false) ⊔
            (T.map (squeeze false) ⊔ S.map (squeeze true)).map (squeeze true) := by
      rintro K T _ _ rfl rfl
      simp only [hmap0, bot_sup_eq, sup_bot_eq, Figure.map_sup, Figure.map_map (hd _) (hd _),
        Figure.map_map (hd _) (hz (fun z : ℝ => 1 / 4 + z / 2) (by fun_prop)), h₁, h₂]
    have h₃ : (heightMap fun z : ℝ => 7 / 16 + 1 / 4 * z) ∘
        (heightMap fun z : ℝ => 1 / 4 + z / 2) = heightMap cubeHeight := by
      funext p
      simp [heightMap, cubeHeight]
      ring
    rw [figure_ballExpr, hb, hmap0, sup_bot_eq,
      show (RibbonDiagramB.id (fusedRow ([] : List C) []) : RibbonDiagramB C _ _).figure = ⊥
        from hb, hmap0, sup_bot_eq, ← h₃,
      ← Figure.map_map (hz _ (by fun_prop)) (hz _ (by fun_prop))]
    congr 1
    exact key _ _ _ _ hid hs
  · have key : ∀ {W X Z R : C} (f : W ⟶ X) (g : X ⟶ Z) (l : Z ⟶ R),
        (𝟙 W ≫ f) ≫ g ≫ l = (f ≫ g) ≫ l := by
      intros
      simp
    exact key _ _ _

/-- The vector of the fused ball on its placed sphere, read in the chosen model. -/
theorem HasInvariantValue.sphereVec_eq_vector_fused (h : IsModular ℂ θ)
    (hr : r ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I r Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) {T : ParametrizedSurface} {n m : ℕ} (Q : StandardSphere T (n + m))
    (lab : T.index → C) {A B : List C} {p q : C} (hA : A.length = n)
    (hAB : A ++ B = List.ofFn fun k => lab (Q.order k))
    (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) (c : q ⟶ pᘁ)
    (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B))
    (D : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary (fusedRow A B)))
    (hD : D.figure = (ballExpr (fusedExpr u c g) (RibbonDiagramB.id _)).figure)
    (hAd : (drawnBall M D).IsAdmissible) :
    sphereVec M hθ (allProjective h) Q lab ((RibbonDiagramB.eval θ (fusedExpr u c g) ≫
        RibbonDiagramB.rowMap (ofFusedRow A B) ≫ eqToHom (obj_wordRow (A ++ B))) ≫
          eqToHom (congrArg tensorWord hAB)) =
      Th.vector ((Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D) hAd ≫
          Cob.ofIso (S := ⟨faceSphere (RibbonDiagramB.boundary (fusedRow A B))⟩)
            (T := ⟨((fusedPlacement n m).model Q).decorate lab⟩)
            ((fusedPlacement n m).placeIso Q _ lab
              (isPlacedRow_fusedRow hA hAB).boundary_pts)) ≫
        cylinderMor ((fusedPlacement n m).model Q) (model T) (Morphism.id T) lab) := by
  by_cases hnm : n + m = 0
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := ⟨by omega, by omega⟩
    obtain rfl : A = [] := List.length_eq_zero_iff.1 hA
    obtain rfl : B = [] := hAB.trans List.ofFn_zero
    obtain ⟨F, k, hfig, hval⟩ := exists_closed_fusedExpr (θ := θ) u c g
    exact hT.sphereVec_eq_vector_closed h hr M hθ (fusedPlacement 0 0) Q lab
      boundary_fusedRow_nil _ (Y := leftRow [] q) (List.cons_ne_nil _ _) F k
      (h₀ := 7 / 16) (d := 1 / 4) (by norm_num) (by norm_num) (by norm_num) D (hD.trans hfig) hAd
      rfl hAB (hval.trans ((congrArg (RibbonDiagramB.eval θ (fusedExpr u c g) ≫ ·)
        (Category.comp_id _).symm).trans (Category.comp_id _).symm))
  · exact sphereVec_eq_vector M hθ (allProjective h) Q lab hAB (isPlacedRow_fusedRow hA hAB) hnm
      (ofFusedRow A B) _ rfl D hD hAd

/-- **The fusion move** on the spheres: two balls and a handle are the fused ball. -/
theorem HasInvariantValue.sphereEquiv_fusion (h : IsModular ℂ θ) (hr : r ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I r Th) (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    {S S' X T : ParametrizedSurface} {n m : ℕ} (P : StandardSphere S (n + 1))
    (P' : StandardSphere S' (m + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T)
    (Q : StandardSphere T (n + m))
    (hlow : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (hupp : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (hleft : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (hright : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (l : T.index → TensorCat.SimpleClass C) (lS : S.index → TensorCat.SimpleClass C)
    (lS' : S'.index → TensorCat.SimpleClass C) (p q : TensorCat.SimpleClass C)
    (c : q.out ⊗ p.out ⟶ 𝟙_ C) (A B : List C)
    (hl : unionLab U lS lS' = glueLab G p q l)
    (hS : A ++ [q.out] = List.ofFn fun k => (lS (P.order k)).out)
    (hS' : p.out :: B = List.ofFn fun k => (lS' (P'.order k)).out)
    (hAB : A ++ B = List.ofFn fun k => (l (Q.order k)).out)
    (u : 𝟙_ C ⟶ tensorWord (A ++ [q.out])) (v : 𝟙_ C ⟶ tensorWord (p.out :: B)) :
    hT.sphereEquiv h hr M hθ Q l (Th.glueMap G l p q c
        (congrLab (Th.space X) hl ((Th.unionIso U lS lS').symm
          ((hT.sphereEquiv h hr M hθ P lS).symm (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
            (hT.sphereEquiv h hr M hθ P' lS').symm
              (v ≫ eqToHom (congrArg tensorWord hS')))))) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractPair A c B ≫ eqToHom (congrArg tensorWord hAB) := by
  have hproj := allProjective h
  have hlenA : A.length = n := by simpa using congrArg List.length hS
  have hn : (fun i => (glueLab G p q l i).out) =
      unionLab U (fun i => (lS i).out) fun i => (lS' i).out :=
    (congrArg (fun k : X.index → TensorCat.SimpleClass C => fun i => (k i).out) hl.symm).trans
      (unionLab_out U lS lS')
  have hP : IsPlacedRow (leftPlacement n) (fun k => (lS (P.order k)).out) (leftRow A q.out) :=
    isPlacedRow_leftRow hlenA hS
  have hP' : IsPlacedRow (wordPlacement (m + 1)) (fun k => (lS' (P'.order k)).out)
      (wordRow (p.out :: B)) :=
    isPlacedRow_wordRow hS'
  have hQ : IsPlacedRow (fusedPlacement n m) (fun k => (l (Q.order k)).out) (fusedRow A B) :=
    isPlacedRow_fusedRow hlenA hAB
  set u' := u ≫ (lastIso A q.out).hom ≫ eqToHom (obj_leftRow A q.out).symm with hu'
  set g := bentCoupon v ≫ eqToHom (obj_wordRow B).symm with hg
  obtain ⟨D₁, hD₁⟩ := RibbonDiagramB.isDrawn
    (ballExpr (leftExpr u') (RibbonDiagramB.id (leftRow A q.out)))
  obtain ⟨D₂, hD₂⟩ := RibbonDiagramB.isDrawn
    (ballExpr (rightExpr g) (RibbonDiagramB.id (wordRow (p.out :: B))))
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
      exact isAdmissible_of_comp hproj (Y := leftRow [] q.out) (List.cons_ne_nil _ _) M F k
        (h₀ := 7 / 16) (d := 1 / 4) (by norm_num) (by norm_num) (by norm_num) D (hD.trans hfig)
    · exact isAdmissible_of_ballExpr hproj (hQ.ends_ne_nil hnm) M D hD
  have e₁ := sphereVec_eq_vector M hθ hproj P (fun i => (lS i).out) hS hP (Nat.succ_ne_zero n)
    (inv (toLeftRow A q.out)) (leftExpr u') (u := u) (by
      have key : ∀ {W X Y W' Y' : C} (u : W ⟶ X) (e : X = W') (e' : Y = Y') (t : W' ⟶ Y)
          (ti : Y ⟶ W') (l : X ⟶ Y'), eqToHom e ≫ t ≫ eqToHom e' = l → t ≫ ti = 𝟙 W' →
          (u ≫ l ≫ eqToHom e'.symm) ≫ ti ≫ eqToHom e.symm = u := by
        rintro W X Y _ _ u rfl rfl t ti l rfl hti
        simp [hti]
      rw [eval_leftExpr, hu']
      refine key u _ (obj_leftRow A q.out) _ _ _ (rowMap_toLeftRow A q.out) ?_
      rw [← RibbonDiagramB.rowMap_comp, IsIso.hom_inv_id, RibbonDiagramB.rowMap_id]) D₁ hD₁ hA₁
  have e₂ := sphereVec_eq_vector M hθ hproj P' (fun i => (lS' i).out) hS' hP' (Nat.succ_ne_zero m)
    (𝟙 _) (rightExpr g) (u := v) (by
      rw [hg, eval_rightExpr, RibbonDiagramB.rowMap_id, Category.id_comp]
      exact (Category.assoc _ _ _).trans
        ((whisker_eq v (eqToHom_trans _ _)).trans (Category.comp_id v))) D₂ hD₂ hA₂
  rw [← LinearEquiv.eq_symm_apply, hT.sphereEquiv_symm_apply, hT.sphereEquiv_symm_apply,
    hT.sphereEquiv_symm_apply, e₁, e₂]
  refine (congrArg (Th.glueMap G l p q c) ((congrArg (congrLab (Th.space X) hl)
    (Th.unionIso_symm_vector U lS lS' _ _)).trans
      ((Th.congrLab_space hl _).trans (Th.map_vector _ _)))).trans ?_
  refine (Th.map_vector _ _).trans (Eq.trans ?_ (Eq.trans
    (hT.sphereVec_eq_vector_fused h hr M hθ Q (fun i => (l i).out) hlenA hAB u' (mate c) g D hD
      hA).symm (congrArg (sphereVec M hθ hproj Q fun i => (l i).out) ?_)))
  · refine congrArg Th.vector (Eq.trans ?_
      (homMk_fusion M P P' U G Q hlow hupp hleft hright hn
        (congrArg SimpleClass.out (Labels.glueLab_fst G p q l))
        (congrArg SimpleClass.out (Labels.glueLab_snd G p q l))
        (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G p q l j)) c hP.boundary_pts
        hP'.boundary_pts hQ.boundary_pts u' g D₁ hD₁ D₂ hD₂ D hD hA₁ hA₂ hA))
    rw [← modelIso_tensor_comp_unionCob_inv U ((leftPlacement n).model P) (model S)
      (wordModel P') (model S') (model X) hn (unionLab_out U lS lS') (congrArg (labelObj X) hl)]
    have key : ∀ {K : Cob (cobordismLaws C)} {a a' b b' z z' : Cob (cobordismLaws C)}
        (L : K ⟶ 𝟙_ _ ⊗ 𝟙_ _) (f : 𝟙_ _ ⟶ a) (f' : a ⟶ a') (f₂ : 𝟙_ _ ⟶ b) (f₂' : b ⟶ b')
        (i : a' ⊗ b' ⟶ z) (e : z ⟶ z') {w : Cob (cobordismLaws C)} (g : z' ⟶ w),
        ((L ≫ ((f ≫ f') ⊗ₘ (f₂ ≫ f₂')) ≫ i) ≫ e) ≫ g =
          L ≫ (f ⊗ₘ f₂) ≫ ((f' ⊗ₘ f₂') ≫ i ≫ e) ≫ g := by
      intros
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    exact key _ _ _ _ _ _ _ _
  · rw [hu', hg]
    refine (congrArg (· ≫ eqToHom (congrArg tensorWord hAB))
      (eval_fusedExpr (θ := θ) c u v)).trans ?_
    exact (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

end BordismPresentation.ModularFunctor

end
