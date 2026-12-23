import Canon.PrTensor.Presentation.Proofs.Model.BimoduleExistence
import Canon.PrTensor.Presentation.Proofs.Model.CellBasic
import Canon.PrTensor.Presentation.Proofs.Model.StringEdgeEnds
import Canon.PrTensor.Presentation.Proofs.Model.StringInvertible

/-!
# Invertible strings between bimodule categories

An equivalence of edge collages that is the identity at both vertices gives an invertible string,
degenerate at both ends. Every diagram on an edge between two presentable tensor categories is
joined in this way to a bimodule category.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k]

open LevelCondition

namespace moritaStrings

/-- A morphism of the collages of two strings of length `0` on an edge whose functors are
equivalences and which is the identity over both points is the edge of an invertible string between
them degenerate over both points. -/
theorem exists_invertible_string {S T : Canon.TensorCat.{u, u, u + 1} k}
    (x y : (moritaStrings k).cat 1 1 0) {E E' : CollageData k ⦋1⦌} (hE : E.IsMoritaDiagram)
    (hE' : E'.IsMoritaDiagram) (hx : x.1 0 = moritaCondition.ofCollage E hE)
    (hy : y.1 0 = moritaCondition.ofCollage E' hE')
    (hx₁ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 0).obj x = TensorCat.moritaObj S)
    (hx₀ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 0).obj x = TensorCat.moritaObj T)
    (hy₁ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 0).obj y = TensorCat.moritaObj S)
    (hy₀ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 0).obj y = TensorCat.moritaObj T)
    (H : CollageHom E E') (hH : ∀ i j h, (H.app i j h).IsEquivalence)
    (hS : HEq (H.pullback (SimplexCategory.const ⦋0⦌ _ 0))
      (CollageHom.id (TensorCat.collage S)))
    (hT : HEq (H.pullback (SimplexCategory.const ⦋0⦌ _ 1))
      (CollageHom.id (TensorCat.collage T))) :
    ∃ f : (moritaStrings k).cat 1 1 1,
      IsInvertibleString ((moritaStrings k).column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
        ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj f = y ∧
        ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj f =
          ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj S) ∧
        ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj f =
          ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj T) := by
  obtain ⟨F, hF⟩ : ∃ F : LevelHom (x.1 0).1 (y.1 0).1, HEq F (LevelHom.ofCollageHom H) := by
    have key : ∀ a b : (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1)),
        a = moritaCondition.ofCollage E hE → b = moritaCondition.ofCollage E' hE' →
        ∃ F : LevelHom a.1 b.1, HEq F (LevelHom.ofCollageHom H) := by
      rintro _ _ rfl rfl
      exact ⟨_, HEq.rfl⟩
    exact key _ _ hx hy
  obtain ⟨f, h₁, h₀, hf⟩ := exists_string_edge (C := moritaCondition k) x y F
  have v₀ : f.1 0 = moritaCondition.ofCollage E hE :=
    ((LevelCondition.Obj.pullback_self _).symm.trans (congrFun (congrArg Sigma.fst h₁) 0)).trans
      hx
  have v₁ : f.1 1 = moritaCondition.ofCollage E' hE' :=
    ((LevelCondition.Obj.pullback_self _).symm.trans (congrFun (congrArg Sigma.fst h₀) 0)).trans
      hy
  have equiv : ∀ (a b : (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1)))
      (G : LevelHom a.1 b.1), a = moritaCondition.ofCollage E hE →
      b = moritaCondition.ofCollage E' hE' → HEq G (LevelHom.ofCollageHom H) →
      ∀ i j h, ((G.hom (fullColour 1)).app i j h).IsEquivalence := by
    rintro _ _ G rfl rfl hG
    cases eq_of_heq hG
    exact hH
  have degenerate : ∀ (R : Canon.TensorCat.{u, u, u + 1} k)
      (δ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌),
      ((moritaStrings k).restrA 1 δ 0).obj x = TensorCat.moritaObj R →
      ((moritaStrings k).restrA 1 δ 0).obj y = TensorCat.moritaObj R →
      HEq (H.pullback δ) (CollageHom.id (TensorCat.collage R)) →
      ((moritaStrings k).restrA 1 δ 1).obj f =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj R) := by
    intro R δ hxR hyR hHR
    refine (eq_constString (x := ((moritaStrings k).restrA 1 δ 1).obj f)
      (L := moritaCondition.ofCollage (TensorCat.collage R) (TensorCat.isMoritaDiagram_collage R))
      ((restrictStrings_comm (C := moritaCondition k) f δ.toOrderHom _).trans
        ((congrArg (restrictStrings (ColourMap.id 1) δ.toOrderHom OrderHom.id).obj h₁).trans
          hxR))
      ((restrictStrings_comm (C := moritaCondition k) f δ.toOrderHom _).trans
        ((congrArg (restrictStrings (ColourMap.id 1) δ.toOrderHom OrderHom.id).obj h₀).trans
          hyR))
      ?_).trans
        (restrB_constString (C := moritaCondition k) (b := 0) _ (SimplexCategory.σ 0)).symm
    have hpull : ∀ (a b : (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1)))
        (G : LevelHom a.1 b.1), a = moritaCondition.ofCollage E hE →
        b = moritaCondition.ofCollage E' hE' → HEq G (LevelHom.ofCollageHom H) →
        HEq (G.pullback (ColourMap.id 1) δ.toOrderHom)
          (LevelHom.ofCollageHom (H.pullback δ)) := by
      rintro _ _ G rfl rfl hG
      cases eq_of_heq hG
      exact LevelHom.pullback_ofCollageHom H δ.toOrderHom
    have eE : ∀ (z : (moritaStrings k).cat 1 1 0) (B : CollageData k ⦋1⦌) hB,
        z.1 0 = moritaCondition.ofCollage B hB →
        ((moritaStrings k).restrA 1 δ 0).obj z = TensorCat.moritaObj R →
        B.pullback δ = TensorCat.collage R :=
      fun z B hB hz hzR ↦
        (congrArg (fun L : (moritaCondition k).Obj 1 _ ↦
          (L.1.collage (fullColour 1)).restrict δ.toOrderHom) hz).symm.trans
            (congrArg (fun w : (moritaStrings k).cat 1 0 0 ↦ (w.1 0).1.collage (fullColour 1))
              hzR)
    refine (hpull _ _ _ v₀ v₁ (hf.trans hF)).trans ((LevelHom.heq_ofCollageHom
      (eE x E hE hx hxR) (eE y E' hE' hy hyR) hHR).trans (heq_of_eq ?_))
    exact LevelHom.ofCollageHom_id _
  exact ⟨f, (moritaCondition.isInvertibleString_iff f).2 (equiv _ _ _ v₀ v₁ (hf.trans hF)),
    h₁, h₀,
    degenerate S _ hx₁ hy₁ (by rwa [SimplexCategory.δ_one_eq_const]),
    degenerate T _ hx₀ hy₀ (by rwa [SimplexCategory.δ_zero_eq_const])⟩

/-- Every diagram on an edge between two presentable tensor categories is joined to a bimodule
category by an invertible string degenerate at the ends. -/
theorem exists_bimodule {S T : Canon.TensorCat.{u, u, u + 1} k} (x : (moritaStrings k).cat 1 1 0)
    (hx₁ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 0).obj x = TensorCat.moritaObj S)
    (hx₀ : ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 0).obj x = TensorCat.moritaObj T) :
    ∃ (M : Canon.TensorCatBimodule S T) (f : (moritaStrings k).cat 1 1 1),
      IsInvertibleString ((moritaStrings k).column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
        ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj f =
          TensorCatBimodule.moritaEdge M ∧
        ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj f =
          ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj S) ∧
        ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj f =
          ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj T) := by
  let E : CollageData k ⦋1⦌ := (x.1 0).1.collage (fullColour 1)
  have h : ∀ (δ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (R : Canon.TensorCat.{u, u, u + 1} k),
      ((moritaStrings k).restrA 1 δ 0).obj x = TensorCat.moritaObj R →
      E.pullback δ = TensorCat.collage R :=
    fun δ R hR ↦
      congrArg (fun w : (moritaStrings k).cat 1 0 0 ↦ (w.1 0).1.collage (fullColour 1)) hR
  obtain ⟨M, H, hH, hS, hT⟩ := exists_collageHom_edge (S := S) (T := T) E
    (by rw [← SimplexCategory.δ_one_eq_const]; exact h _ S hx₁)
    (by rw [← SimplexCategory.δ_zero_eq_const]; exact h _ T hx₀)
  exact ⟨M, exists_invertible_string x (TensorCatBimodule.moritaEdge M)
    ((x.1 0).2.1.isMoritaDiagram _) (TensorCatBimodule.isMoritaDiagram_collage M)
    (moritaCondition.eq_ofCollage _) rfl hx₁ hx₀ (TensorCatBimodule.moritaEdge_source M)
    (TensorCatBimodule.moritaEdge_target M) H hH hS hT⟩

end moritaStrings

end BraidedDualizability.TensModel

end
