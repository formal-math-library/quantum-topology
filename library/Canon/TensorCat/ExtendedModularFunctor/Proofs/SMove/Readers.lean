/-
The pairing of the summands of a torus as the value of a closed cobordism.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.CoglueLinear
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueLinear
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Blocks
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.SphereIso

/-!
# The pairing as a closed cobordism

The caps read the torus summands, moved by a morphism and cut open again, as the value of a ball,
a handle, the cylinder of the morphism, a reversed handle and a cap, on any models of the torus.

## Main definitions

* `BordismPresentation.ModularFunctor.wordFill`: the ball with a coupon on a placed sphere.

## Main results

* `BordismPresentation.ModularFunctor.wordVec_eq_vector`.
* `BordismPresentation.ModularFunctor.HasInvariantValue.closeFun_coglueMap_torusSummand`.
-/

open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB TensorCat Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : ParametrizedSurface} {n : ℕ}

/-- The ball with the coupon `u` on the sphere placed at a word. -/
def wordFill (M : CGP.UnitBall.Model) (hproj : AllProjective C) (P : StandardSphere S n)
    (l : S.index → C) (hn : n ≠ 0)
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k))) :
    𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨(wordModel P).decorate l⟩ :=
  Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C)))
      (T := ⟨faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn fun k => l (P.order k))))⟩)
      (drawnBall M (couponDrawing (RibbonDiagramB.id _) (u ≫ eqToHom (obj_wordRow _).symm)))
      (isAdmissible_of_ballExpr hproj (ends_wordRow_ne_nil (ofFn_order_ne_nil P l hn)) M _
        (figure_couponDrawing _ _)) ≫
    Cob.ofIso (S := ⟨faceSphere (RibbonDiagramB.boundary
        (wordRow (List.ofFn fun k => l (P.order k))))⟩) (T := ⟨(wordModel P).decorate l⟩)
      ((wordPlacement n).placeIso P _ l (boundary_wordRow_ofFn P l))

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}

/-- The vector of a morphism into a word is that of the filling. -/
theorem wordVec_eq_vector (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (l : S.index → C) (hn : n ≠ 0)
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k))) :
    wordVec P l M hθ hproj hn u = Th.vector (wordFill M hproj P l hn u) :=
  Th.map_vector _ _

/-- The vector of a morphism on a standard sphere is that of the filling read in the chosen
model. -/
theorem sphereVec_eq_vector_wordFill (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (l : S.index → C) (hn : n ≠ 0)
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k))) :
    sphereVec M hθ hproj P l u = Th.vector (wordFill M hproj P l hn u ≫
      cylinderMor (wordModel P) (model S) (Morphism.id S) l) := by
  rw [sphereVec_apply M hθ hproj P l hn u, wordVec_eq_vector M hθ hproj P l hn u]
  exact Th.map_vector _ _

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] in
/-- A filling followed by three cobordisms and closed gives the value of the composite. -/
theorem GraphTheory.closeFun_map₃_vector {W X Y Z : Cob (cobordismLaws C)}
    (f : 𝟙_ (Cob (cobordismLaws C)) ⟶ W) (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z)
    (g : Z ⟶ 𝟙_ (Cob (cobordismLaws C))) :
    Th.closeFun g (Th.functor.map c (Th.functor.map b (Th.functor.map a (Th.vector f)))) =
      Th.value (f ≫ a ≫ b ≫ c ≫ g) := by
  rw [Th.map_vector, Th.map_vector, Th.map_vector, Th.closeFun_vector]
  simp only [Category.assoc]

/-- Two changed ends of a chain of three cobordisms are absorbed in the middle one. -/
theorem compose_chain {Z : Type*} [Category Z] {W W₁ X X' Y Y' Z₁ Z₂ O O' : Z} {k : W ⟶ W₁}
    {a : W₁ ⟶ X} {b : X ⟶ X'} {e : X' ⟶ Z₁} {k' : Z₁ ⟶ Z₂} {A : W ⟶ Y} {i : Y ⟶ X}
    {j : X' ⟶ Y'} {B : Y' ⟶ Z₂} {m : Y ⟶ Y'} (hin : k ≫ a = A ≫ i) (hout : e ≫ k' = j ≫ B)
    (hmid : i ≫ b ≫ j = m) (f : O ⟶ W) (g : Z₂ ⟶ O') :
    (f ≫ k) ≫ a ≫ b ≫ e ≫ k' ≫ g = f ≫ A ≫ m ≫ B ≫ g := by
  subst hmid
  simp only [Category.assoc]
  rw [reassoc_of% hin, reassoc_of% hout]

end General

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ}
  {D : ℂ} {Th : GraphTheory C}

/-- **The pairing is a value.** -/
theorem HasInvariantValue.closeFun_coglueMap_torusSummand (h : IsModular ℂ θ)
    (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) {S T : ParametrizedSurface} [Subsingleton T.index]
    (P : StandardSphere S 3) (G : Gluing S (P.order 1) (P.order 2) T) (X : Morphism T T)
    (σ : TensorCat.SimpleClass C → TensorCat.SimpleClass C)
    (d : ∀ p : TensorCat.SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
    (l : T.index → TensorCat.SimpleClass C) (V : C)
    (ht : ∀ q, [V, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out)
    (p q : TensorCat.SimpleClass C) (u : 𝟙_ C ⟶ tensorWord [V, p.out, (p.out)ᘁ])
    (φ : tensorWord (List.ofFn fun k => outColours (glueLab G q (σ q) l) (P.order k)) ⟶ 𝟙_ C)
    {Y Y' : SmoothModel T}
    {W : DecoratedCobordism ((wordModel P).decorate (outColours (glueLab G p (σ p) l)))
      (Y.decorate fun j => (l (X.perm j)).out)}
    (hW : IsHandle (swapGluing G) (wordModel P) Y (RibbonDiagramB.coupon (.of ((σ p).out, true))
      (.of (p.out, false)) (mate ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ))) W)
    {W' : DecoratedCobordism (Y'.decorate fun j => (l j).out)
      ((wordModel P).decorate (outColours (glueLab G q (σ q) l)))}
    (hW' : IsCohandle (swapGluing G) (wordModel P) Y'
      (RibbonDiagramB.coupon (.of (q.out, false)) (.of ((σ q).out, true)) (d q).hom) W') :
    Th.closeFun (cylinderMor (model S) (wordModel P) (Morphism.id S)
          (outColours (glueLab G q (σ q) l)) ≫ wordCap M P (outColours (glueLab G q (σ q) l)) φ)
        (Th.coglueMap G l q (σ q) (d q).hom (endMap Th.spaceMap X l
          (torusSummand G (Th.glueMap G) P (hT.sphereEquiv h hD M hθ P) σ d l V ht p u))) =
      Th.value (wordFill M (allProjective h) P (outColours (glueLab G p (σ p) l)) three_ne_zero
          (u ≫ V ◁ p.out ◁ ((d p).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht p))) ≫
        Cob.homMk (S := (⟨(wordModel P).decorate (outColours (glueLab G p (σ p) l))⟩ :
            Cob (cobordismLaws C))) (T := ⟨Y.decorate fun j => (l (X.perm j)).out⟩) W
          hW.isAdmissible ≫
        cylinderMor Y Y' X (fun j => (l j).out) ≫
        Cob.homMk (S := (⟨Y'.decorate fun j => (l j).out⟩ : Cob (cobordismLaws C)))
          (T := ⟨(wordModel P).decorate (outColours (glueLab G q (σ q) l))⟩) W' hW'.isAdmissible ≫
        wordCap M P (outColours (glueLab G q (σ q) l)) φ) := by
  obtain ⟨e, c, w⟩ := X
  obtain rfl : e = Equiv.refl T.index := Equiv.ext fun _ => Subsingleton.elim _ _
  set v := u ≫ V ◁ p.out ◁ ((d p).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht p))
  set K := cylinderMor (model S) (wordModel P) (Morphism.id S)
    (outColours (glueLab G q (σ q) l))
  set K' := cylinderMor (wordModel P) (model S) (Morphism.id S)
    (outColours (glueLab G p (σ p) l))
  show Th.closeFun _ (Th.coglueMap G l q (σ q) (d q).hom
    (Th.spaceMap ⟨Equiv.refl T.index, c, w⟩ l
      (Th.glueMap G l p (σ p) ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ)
        ((hT.sphereEquiv h hD M hθ P (glueLab G p (σ p) l)).symm v)))) = _
  rw [hT.sphereEquiv_symm_apply h hD M hθ P,
    sphereVec_eq_vector_wordFill M hθ (allProjective h) P _ three_ne_zero]
  refine (Th.closeFun_map₃_vector _ (glueMor G _ _ _ _) (cylinderMor (model T) (model T) _ _)
    (coglueMor G _ _ _ _) _).trans (congrArg Th.value ?_)
  have hin : K' ≫ glueMor G (congrArg SimpleClass.out (Labels.glueLab_fst G p (σ p) l))
      (congrArg SimpleClass.out (Labels.glueLab_snd G p (σ p) l))
      (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G p (σ p) l j))
      ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ) =
    Cob.homMk (S := (⟨(wordModel P).decorate (outColours (glueLab G p (σ p) l))⟩ :
        Cob (cobordismLaws C))) (T := ⟨Y.decorate fun j => (l j).out⟩) W hW.isAdmissible ≫
      cylinderMor Y (model T) (Morphism.id T) fun j => (l j).out := by
    refine (congrArg (K' ≫ ·) (glueMor_eq G _ _ _ _ hW).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    exact cylinderMor_id_comp_id _ _ _
  have hout : coglueMor G (congrArg SimpleClass.out (Labels.glueLab_fst G q (σ q) l))
      (congrArg SimpleClass.out (Labels.glueLab_snd G q (σ q) l))
      (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G q (σ q) l j)) (d q).hom ≫ K =
    cylinderMor (model T) Y' (Morphism.id T) (fun j => (l j).out) ≫
      Cob.homMk (S := (⟨Y'.decorate fun j => (l j).out⟩ : Cob (cobordismLaws C)))
        (T := ⟨(wordModel P).decorate (outColours (glueLab G q (σ q) l))⟩) W' hW'.isAdmissible := by
    refine (congrArg (· ≫ K) (coglueMor_eq G _ _ _ _ hW').symm).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    exact cylinderMor_id_comp_id _ _ _
  have hmid : cylinderMor Y (model T) (Morphism.id T) (fun j => (l j).out) ≫
      cylinderMor (model T) (model T) ⟨Equiv.refl T.index, c, w⟩ (fun j => (l j).out) ≫
        cylinderMor (model T) Y' (Morphism.id T) (fun j => (l j).out) =
      cylinderMor Y Y' ⟨Equiv.refl T.index, c, w⟩ fun j => (l j).out :=
    (congrArg (_ ≫ ·) (cylinderMor_comp_id (model T) (model T) Y'
      ⟨Equiv.refl T.index, c, w⟩ fun j => (l j).out)).trans
      (cylinderMor_id_comp Y (model T) Y' ⟨Equiv.refl T.index, c, w⟩ fun j => (l j).out)
  exact compose_chain hin hout hmid _ _

end BordismPresentation.ModularFunctor

end
