/-
Gluings with the two circles in the other order, in a theory that respects evaluations.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueLinear
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Swap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Value

/-!
# Gluing with the circles in the other order

In a theory that respects evaluations the gluing map of a pairing, for the two circles in the
other order, is the gluing map of the pairing turned round by the braiding and the twist.

## Main results

* `BordismPresentation.ModularFunctor.IsHandle.congr_gluing`.
* `BordismPresentation.ModularFunctor.RespectsEval.map_glueMor_swap`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G G' : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T}

/-- A handle space of a gluing is one of every gluing with the same map of the body and the same
circles. -/
theorem IsHandleMap.congr_gluing {B : BordismB X.surface Y.surface}
    {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ} (hq : IsHandleMap G X Y B q r)
    (hbody : ∀ x ∈ S.body, G'.toFun x = G.toFun x) (hkeep : G'.keep = G.keep) :
    IsHandleMap G' X Y B q r where
  radius_pos := hq.radius_pos
  radius_le := hq.radius_le
  continuousOn := hq.continuousOn
  surjOn := hq.surjOn
  eq_iff := hq.eq_iff
  bottom := hq.bottom
  top_body x hx := by rw [hbody x hx]; exact hq.top_body x hx
  top_disc j z hz := by rw [hkeep]; exact hq.top_disc j z hz
  eq_inCollar := hq.eq_inCollar
  eq_outCollar := by rw [hkeep]; exact hq.eq_outCollar
  regular_keep j := by rw [hkeep]; exact hq.regular_keep j
  regular_arc := hq.regular_arc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {lS : S.index → C} {l : T.index → C} {V V' : C}
  {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}

/-- A handle cobordism of a gluing is one of every gluing with the same map of the body and the
same circles. -/
theorem IsHandle.congr_gluing {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}
    (hW : IsHandle G X Y E W) (hbody : ∀ x ∈ S.body, G'.toFun x = G.toFun x)
    (hkeep : G'.keep = G.keep) : IsHandle G' X Y E W := by
  obtain ⟨hV, hV', hl, hw, q, hq, hfig⟩ := hW
  exact ⟨hV, hV', hkeep ▸ hl, hw, q, hq.congr_gluing hbody hkeep, hkeep ▸ hfig⟩

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}

/-- **The circles in the other order.**  If a diffeomorphism supported in the open cube carries
the coupon of a pairing turned round onto an expression of value the mate of the pairing turned
by the braiding and the twist, the gluing map of the pairing is that of the turned pairing. -/
theorem RespectsEval.map_glueMor_swap (h : RespectsEval θ Th) (G : Gluing S a b T)
    (G' : Gluing S b a T) (hbody : ∀ x ∈ S.body, G'.toFun x = G.toFun x)
    (hkeep : G'.keep = G.keep) {p q : C} (ha : lS a = p) (hb : lS b = q)
    (hl : ∀ j, lS (G.keep j) = l j) (hl' : ∀ j, lS (G'.keep j) = l j) (c : p ⊗ q ⟶ 𝟙_ C)
    {D : RibbonDiagramB C (.of (q, true)) (.of (p, false))}
    (hD : (RibbonDiagramB.eval θ D : q ⟶ pᘁ) = mate ((θ.hom.app q ▷ p) ≫ (β_ q p).hom ≫ c))
    (Φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKc : K ⊆ openCube) (hfix : ∀ x ∉ K, Φ x = x)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
      (fderiv ℝ Φ x (0, 0, 1)))
    (hE : ((columnFigure (RibbonDiagramB.coupon (.of (p, true)) (.of (q, false)) (mate c))).map
      fun z => (z.1, 1 - z.2.1, 1 - z.2.2)).map Φ = columnFigure D)
    (x : Th.functor.obj ⟨(model S).decorate lS⟩) :
    Th.functor.map (glueMor G' hb ha hl' c) x =
      Th.functor.map (glueMor G ha hb hl ((θ.hom.app q ▷ p) ≫ (β_ q p).hom ≫ c)) x := by
  obtain ⟨Y, B, r, hr⟩ := exists_isHandleMap (swapGluing G') (model S)
  obtain ⟨W, -, hW⟩ := exists_isHandle hr ha hb hl' (mate c)
  have hW₁ : IsHandle (swapGluing G) (model S) Y D W :=
    (hW.swap Φ hK hKc hfix hdet hE).congr_gluing (G' := swapGluing G)
      (fun x hx => (hbody x hx).symm) hkeep.symm
  have hA := hW₁.isAdmissible
  obtain ⟨-, -, -, hw, q', hq', hfig⟩ := id hW₁
  obtain ⟨W₂, hψ₂, hW₂⟩ :=
    exists_isHandle hq' hb ha hl (mate ((θ.hom.app q ▷ p) ≫ (β_ q p).hom ≫ c))
  let Q := cylinderMor Y (model T) (Morphism.id T) l
  have hsum := h.sum_smul_map_eq_zero ![(1 : ℂ), -1] (by simp [RibbonDiagramB.ends])
    (?_ : ∑ i, ![(1 : ℂ), -1] i • RibbonDiagramB.eval θ
      (![D, RibbonDiagramB.coupon (.of (q, true)) (.of (p, false))
        (mate ((θ.hom.app q ▷ p) ≫ (β_ q p).hom ≫ c))] i) = 0)
    (hq'.isCubeFamily (W := ![W, W₂]) (Fin.forall_fin_two.2 ⟨⟨Diffeomorph.refl _ _ _,
      CGP.isBordismEquiv_refl _, hw, by
        show BordismFigure.map id W.graph.figure = _
        rw [BordismFigure.map_id_eq]
        exact hfig⟩, hψ₂⟩))
    (Fin.forall_fin_two.2 ⟨hA, hW₂.isAdmissible⟩) x
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
      ← sub_eq_add_neg, sub_eq_zero] at hsum
    have key : ∀ {A A' B' : Cob (cobordismLaws C)} (φ φ' : A ⟶ A') (ψ : A' ⟶ B')
        (y : Th.functor.obj A), Th.functor.map φ y = Th.functor.map φ' y →
          Th.functor.map (φ ≫ ψ) y = Th.functor.map (φ' ≫ ψ) y := fun φ φ' ψ y hy => by
      rw [Functor.map_comp, Functor.map_comp]
      exact congrArg (Th.functor.map ψ) hy
    have e₁ : glueMor G' hb ha hl' c = Cob.homMk (S := (⟨(model S).decorate lS⟩ :
        Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) W hA ≫ Q := by
      rw [← glueMor_eq G' hb ha hl' c hW]
      show cylinderMor _ _ _ _ ≫ _ ≫ _ = _
      rw [cylinderMor_id]
      exact Category.id_comp _
    have e₂ : glueMor G ha hb hl ((θ.hom.app q ▷ p) ≫ (β_ q p).hom ≫ c) = Cob.homMk
        (S := (⟨(model S).decorate lS⟩ : Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) W₂
        hW₂.isAdmissible ≫ Q := by
      rw [← glueMor_eq G ha hb hl _ hW₂]
      show cylinderMor _ _ _ _ ≫ _ ≫ _ = _
      rw [cylinderMor_id]
      exact Category.id_comp _
    rw [e₁, e₂]
    exact key _ _ Q x hsum
  · rw [Fin.sum_univ_two]
    refine (congrArg₂ (fun u v : q ⟶ pᘁ => (1 : ℂ) • u + (-1 : ℂ) • v) hD rfl :).trans ?_
    show (1 : ℂ) • (mate ((θ.hom.app q ▷ p) ≫ (β_ q p).hom ≫ c) : q ⟶ pᘁ) +
      (-1 : ℂ) • (mate ((θ.hom.app q ▷ p) ≫ (β_ q p).hom ≫ c) : q ⟶ pᘁ) = 0
    rw [← add_smul, add_neg_cancel, zero_smul]

end BordismPresentation.ModularFunctor

end
