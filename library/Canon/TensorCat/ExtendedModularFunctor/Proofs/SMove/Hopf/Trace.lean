/-
The two linked solid tori as a trace.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.ArcShift
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Value
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Main
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Readers
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Scalar

/-!
# The value of the two linked solid tori as a trace

With the coupons on the arcs moved into halves of their columns the ball, the handle, the quarter
turn, the reversed handle and the cap show the picture of the S-move.  Its value is read as a
trace of the loop between the two coupons.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.value_swap_eq_modTrace`.
-/

open scoped ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

section Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A drawing of a coupon under a roof only sees the list of its row. -/
theorem figure_fillDrawing_congr {L L' : List C} (e : L = L') {Z : C} (u : 𝟙_ C ⟶ Z)
    (i : Z ⟶ tensorWord L) :
    (couponDrawing (RibbonDiagramB.id (wordRow L'))
        ((u ≫ i ≫ eqToHom (congrArg tensorWord e)) ≫ eqToHom (obj_wordRow L').symm)).figure =
      (ballExpr (RibbonDiagramB.coupon FreeMonoidalCategory.unit (wordRow L)
        ((u ≫ i) ≫ eqToHom (obj_wordRow L).symm)) (RibbonDiagramB.id (wordRow L))).figure := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  exact figure_couponDrawing _ _

/-- A drawing of a cap only sees the list of its row. -/
theorem figure_capDrawing_congr {L L' : List C} (e : L = L') (φ : tensorWord L' ⟶ 𝟙_ C) :
    (capDrawing (eqToHom (obj_wordRow L') ≫ φ)).figure =
      (RibbonDiagramB.coupon (wordRow L) FreeMonoidalCategory.unit
        (eqToHom (obj_wordRow L) ≫ eqToHom (congrArg tensorWord e) ≫ φ)).figure := by
  subst e
  refine (figure_capDrawing _).trans ?_
  simp only [eqToHom_refl]
  exact congrArg (fun x => (RibbonDiagramB.coupon _ _ x).figure)
    (congrArg (eqToHom _ ≫ ·) (Category.id_comp φ).symm)

end Lists

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {D : ℂ}
  {Th : GraphTheory C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A closed composite in which a factor cancels, read on an equal list, as a trace. -/
theorem InvariantData.conj_loop_eq_modTrace_smul_id (h : IsModular ℂ θ) (I : InvariantData θ)
    {L L' : List C} (hL : L = L') {E Z Z' Z'' : C} (e : E ≅ 𝟙_ C) (u : 𝟙_ C ⟶ Z) {i : Z ⟶ Z'}
    {j : Z' ⟶ Z} (hij : i ≫ j = 𝟙 Z) (m : Z ⟶ Z'') (n : Z'' ⟶ tensorWord L)
    (φ : tensorWord L' ⟶ 𝟙_ C) :
    e.hom ≫ ((u ≫ i) ≫ j ≫ m ≫ n ≫ eqToHom (congrArg tensorWord hL) ≫ φ) ≫ e.inv =
      I.modTrace ⟨_, allProjective h _⟩
        (φ ≫ u ≫ m ≫ n ≫ eqToHom (congrArg tensorWord hL)) • 𝟙 E := by
  subst hL
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
    reassoc_of% hij]
  simpa only [Category.assoc] using I.conj_comp_eq_modTrace_smul_id h e (u ≫ m ≫ n) φ

omit [MonoidalLinear ℂ C] in
/-- **The value of the two linked solid tori** is the trace of the loop, divided by `D`. -/
theorem HasInvariantValue.value_swap_eq_modTrace (h : IsModular ℂ θ)
    (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model) {S T : ParametrizedSurface}
    (P : StandardSphere S 3) (G : Gluing S (P.order 1) (P.order 2) T)
    (σ : TensorCat.SimpleClass C → TensorCat.SimpleClass C)
    (d : ∀ p : TensorCat.SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
    (l : T.index → TensorCat.SimpleClass C) (V : TensorCat.SimpleClass C)
    (ht : ∀ q, [V.out, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out)
    (ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2) (X : Morphism T T) [Subsingleton T.index]
    (hι : IsTorusChart P G ι) (hX : IsQuarter ι X) (p q : TensorCat.SimpleClass C)
    (u : 𝟙_ C ⟶ tensorWord [V.out, p.out, (p.out)ᘁ])
    (φ : tensorWord (List.ofFn fun k => outColours (glueLab G q (σ q) l) (P.order k)) ⟶ 𝟙_ C)
    (Y Y' : SmoothModel T)
    (W : DecoratedCobordism ((wordModel P).decorate (outColours (glueLab G p (σ p) l)))
      (Y.decorate fun j => (l (X.perm j)).out))
    (hW : IsHandle (swapGluing G) (wordModel P) Y (RibbonDiagramB.coupon (.of ((σ p).out, true))
      (.of (p.out, false)) (mate ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ))) W)
    (W' : DecoratedCobordism (Y'.decorate fun j => (l j).out)
      ((wordModel P).decorate (outColours (glueLab G q (σ q) l))))
    (hW' : IsCohandle (swapGluing G) (wordModel P) Y'
      (RibbonDiagramB.coupon (.of (q.out, false)) (.of ((σ q).out, true)) (d q).hom) W') :
    Th.value (wordFill M (allProjective h) P (outColours (glueLab G p (σ p) l)) three_ne_zero
          (u ≫ V.out ◁ p.out ◁ ((d p).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht p))) ≫
        Cob.homMk (S := (⟨(wordModel P).decorate (outColours (glueLab G p (σ p) l))⟩ :
            Cob (cobordismLaws C))) (T := ⟨Y.decorate fun j => (l (X.perm j)).out⟩) W
          hW.isAdmissible ≫
        cylinderMor Y Y' X (fun j => (l j).out) ≫
        Cob.homMk (S := (⟨Y'.decorate fun j => (l j).out⟩ : Cob (cobordismLaws C)))
          (T := ⟨(wordModel P).decorate (outColours (glueLab G q (σ q) l))⟩) W' hW'.isAdmissible ≫
        wordCap M P (outColours (glueLab G q (σ q) l)) φ) =
      D⁻¹ * I.modTrace ⟨_, allProjective h _⟩ (φ ≫ u ≫ loopWord θ V.out p.out q.out ≫
        V.out ◁ q.out ◁ ((d q).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht q))) := by
  obtain ⟨j, hj, -⟩ := exists_keep_eq P G
  have hword : ∀ s, outColours (glueLab G s (σ s) l) (P.order 0) = V.out ∧
      outColours (glueLab G s (σ s) l) (P.order 1) = s.out ∧
      outColours (glueLab G s (σ s) l) (P.order 2) = (σ s).out := fun s => by
    have e := ht s
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at e
    exact ⟨e.1.symm, e.2.1.symm, e.2.2.1.symm⟩
  have hl : (l j).out = V.out := by
    rw [← (hword q).1, ← hj]
    exact (hW'.2.2.1 j).symm
  obtain ⟨W₂, hd₂, hW₂⟩ := hW.exists_halved
  obtain ⟨W₂', hd₂', hW₂'⟩ := hW'.exists_halved
  rw [Cob.homMk_congr (S := (⟨(wordModel P).decorate (outColours (glueLab G p (σ p) l))⟩ :
      Cob (cobordismLaws C))) (T := ⟨Y.decorate fun j => (l (X.perm j)).out⟩)
      hW.isAdmissible hW₂.isAdmissible hd₂,
    Cob.homMk_congr (S := (⟨Y'.decorate fun j => (l j).out⟩ : Cob (cobordismLaws C)))
      (T := ⟨(wordModel P).decorate (outColours (glueLab G q (σ q) l))⟩)
      hW'.isAdmissible hW₂'.isAdmissible hd₂',
    wordFill, wordCap, homMk_comp_ofIso_eq_relabelOut, ofIso_comp_homMk_eq_relabelIn]
  obtain ⟨χ, hχ, hinj, hpos, H, hH, hA, e, hval⟩ := exists_picture h.1.2
    (Da := couponDrawing (RibbonDiagramB.id _)
      ((u ≫ V.out ◁ p.out ◁ ((d p).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht p))) ≫
        eqToHom (obj_wordRow _).symm))
    (Db := capDrawing (eqToHom (obj_wordRow _) ≫ φ))
    (u ≫ V.out ◁ p.out ◁ ((d p).hom ▷ 𝟙_ C))
    (mate ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ)) (d q).hom
    (eqToHom (congrArg tensorWord (ht q)) ≫ φ)
    ((figure_fillDrawing_congr (ht p) _ _).trans
      (congrArg (fun x => (ballExpr (RibbonDiagramB.coupon _ _ x) _).figure) (Category.comp_id _)))
    ((figure_capDrawing_congr (ht q) φ).trans
      (congrArg (fun x => (RibbonDiagramB.coupon _ _ x).figure) (Category.id_comp _)))
  exact hT.value_handles_of_picture h hι hX j hl (hword p).1 (hword p).2.1 (hword p).2.2
    (hword q).1 (hword q).2.1 (hword q).2.2 _ _ _ _ hW₂ hW₂' hχ hinj hpos hH hA
    (hval.trans (I.conj_loop_eq_modTrace_smul_id h (ht q) e u
      (whisker_comp_mate_evaluation (d p)) _ _ φ))

end BordismPresentation.ModularFunctor

end
