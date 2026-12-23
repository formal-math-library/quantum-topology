/-
The action of the morphisms of a torus with one circle and the twist of its summands.
-/
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Core

/-!
# The twist on the summands of a glued torus

For spaces, maps, gluing maps and sphere isomorphisms with the laws of a modular functor on simple
labels, a morphism that keeps the circles acts on one space.  A twist along the glued circle
multiplies the summand of a label by the twist of that label.

## Main definitions

* `BordismPresentation.ModularFunctor.endMap`: the endomorphism of a morphism.
* `BordismPresentation.ModularFunctor.torusSummand`: the summand of a label.

## Main results

* `BordismPresentation.ModularFunctor.endMap_comp`, `endMap_torusSummand_of_turn`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  {space : ∀ S : ParametrizedSurface, (S.index → SimpleClass C) → FGModuleCat.{0} ℂ}
  (map : ∀ {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → SimpleClass C),
    space S (fun i => l (f.perm i)) ≃ₗ[ℂ] space T l)

/-- The endomorphism of a morphism which keeps the circles. -/
def endMap {T : ParametrizedSurface} [Subsingleton T.index] (f : Morphism T T)
    (l : T.index → SimpleClass C) : space T l ≃ₗ[ℂ] space T l :=
  (congrLab (space T) (funext fun _ => congrArg l (Subsingleton.elim _ _))).trans (map f l)

omit [Linear ℂ C] in
/-- The endomorphism of a composite is the composite. -/
theorem endMap_comp
    (hcomp : ∀ {S T U : ParametrizedSurface} (g : Morphism T U) (f : Morphism S T)
      (l : U.index → SimpleClass C) (x : space S fun i => l (g.perm (f.perm i))),
      map (g.comp f) l x = map g l (map f (fun j => l (g.perm j)) x))
    {T : ParametrizedSurface} [Subsingleton T.index] (g f : Morphism T T)
    (l : T.index → SimpleClass C) (x : space T l) :
    endMap map (g.comp f) l x = endMap map g l (endMap map f l x) := by
  have key : ∀ (l' : T.index → SimpleClass C) (h : l = l')
      (h' : l = fun i => l' (f.perm i)) (h'' : l = fun i => l (f.perm i)),
      map f l' (congrLab (space T) h' x) =
        congrLab (space T) h (map f l (congrLab (space T) h'' x)) := fun l' h h' h'' => by
    subst h
    rfl
  refine (hcomp g f l _).trans (congrArg (map g l) ?_)
  exact key _ _ _ _

variable [MonoidalCategory C]
  {S T : ParametrizedSurface} {a b : S.index}
  (G : Gluing S a b T)
  (glue : ∀ (l : T.index → SimpleClass C) (p q : SimpleClass C)
    (_ : q.out ⊗ p.out ⟶ 𝟙_ C), space S (glueLab G p q l) →ₗ[ℂ] space T l)
  (P : StandardSphere S 3)
  (sphereIso : ∀ l : S.index → SimpleClass C,
    space S l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (l (P.order k)).out)))

/-- The gluing map read on the morphisms into the word of the labels. -/
def gluedVec (l : T.index → SimpleClass C) (p q : SimpleClass C) (c : q.out ⊗ p.out ⟶ 𝟙_ C)
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => (glueLab G p q l (P.order k)).out)) :
    space T l :=
  glue l p q c ((sphereIso _).symm u)

omit map in
/-- Equal labellings give one vector. -/
theorem gluedVec_congr {l l' : T.index → SimpleClass C} (h : l = l') (p q : SimpleClass C)
    (c : q.out ⊗ p.out ⟶ 𝟙_ C) {L : List C} (u : 𝟙_ C ⟶ tensorWord L)
    (hs : L = List.ofFn fun k => (glueLab G p q l (P.order k)).out)
    (hs' : L = List.ofFn fun k => (glueLab G p q l' (P.order k)).out) :
    congrLab (space T) h
      (gluedVec G glue P sphereIso l p q c (u ≫ eqToHom (congrArg tensorWord hs))) =
      gluedVec G glue P sphereIso l' p q c (u ≫ eqToHom (congrArg tensorWord hs')) := by
  subst h
  rfl

variable [RightRigidCategory C]

/-- The summand of the label `j`, on the morphisms into `V`, `j` and the dual of `j`. -/
def torusSummand (σ : SimpleClass C → SimpleClass C)
    (d : ∀ p : SimpleClass C, (p.out)ᘁ ≅ (σ p).out) (l : T.index → SimpleClass C) (V : C)
    (ht : ∀ q, [V, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out) (j : SimpleClass C) :
    (𝟙_ C ⟶ tensorWord [V, j.out, (j.out)ᘁ]) →ₗ[ℂ] space T l :=
  glue l j (σ j) ((d j).inv ▷ j.out ≫ ε_ j.out (j.out)ᘁ) ∘ₗ (sphereIso _).symm.toLinearMap ∘ₗ
    Linear.rightComp ℂ (𝟙_ C)
      (V ◁ j.out ◁ ((d j).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht j)))

/-- **The twist on a summand.**  A twist of the glued surface induced by the full turn about the
first glued hole multiplies the summand of a label by the twist of the label. -/
theorem endMap_torusSummand_of_turn [IsFusion ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (θ : 𝟭 C ≅ 𝟭 C) [Subsingleton T.index] (f : Morphism S S) (g : Morphism T T)
    (hperm : ∀ i, f.perm i = i)
    (hnat : ∀ (l : T.index → SimpleClass C) (p q : SimpleClass C) (c : q.out ⊗ p.out ⟶ 𝟙_ C)
      (hl : glueLab G p q (fun j => l (g.perm j)) = fun j => glueLab G p q l (f.perm j))
      (x : space S (glueLab G p q fun j => l (g.perm j))),
      map g l (glue _ p q c x) = glue l p q c (map f _ (congrLab (space S) hl x)))
    (htwist : ∀ (A : List C) (V : C) (B : List C) (_ : A.length = 1)
      (l : S.index → SimpleClass C)
      (hs : (List.ofFn fun k => (l (f.perm (P.order k))).out) = A ++ V :: B)
      (ht : A ++ V :: B = List.ofFn fun k => (l (P.order k)).out)
      (x : space S fun i => l (f.perm i)),
      sphereIso l (map f l x) = sphereIso _ x ≫ eqToHom (congrArg tensorWord hs) ≫
        twistAt θ A V B ≫ eqToHom (congrArg tensorWord ht))
    (σ : SimpleClass C → SimpleClass C) (d : ∀ p : SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
    (l : T.index → SimpleClass C) (V : C)
    (ht : ∀ q, [V, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out) (j : SimpleClass C)
    (u : 𝟙_ C ⟶ tensorWord [V, j.out, (j.out)ᘁ]) :
    endMap map g l (torusSummand G glue P sphereIso σ d l V ht j u) =
      twistScalar ℂ θ j.out • torusSummand G glue P sphereIso σ d l V ht j u := by
  have hlg : l = fun i => l (g.perm i) := funext fun _ => congrArg l (Subsingleton.elim _ _)
  have hl : glueLab G j (σ j) (fun k => l (g.perm k)) =
      fun i => glueLab G j (σ j) l (f.perm i) := by
    rw [← hlg]
    exact funext fun i => congrArg _ (hperm i).symm
  set w : 𝟙_ C ⟶ tensorWord [V, j.out, (σ j).out] := u ≫ V ◁ j.out ◁ ((d j).hom ▷ 𝟙_ C)
  have hv : torusSummand G glue P sphereIso σ d l V ht j u =
      gluedVec G glue P sphereIso l j (σ j) ((d j).inv ▷ j.out ≫ ε_ j.out (j.out)ᘁ)
        (w ≫ eqToHom (congrArg tensorWord (ht j))) := by
    exact congrArg (fun v => glue l j (σ j) _ ((sphereIso _).symm v)) (Category.assoc u _ _).symm
  have hg : [V, j.out, (σ j).out] =
      List.ofFn fun k => (glueLab G j (σ j) (fun i => l (g.perm i)) (P.order k)).out :=
    (ht j).trans (by rw [← hlg])
  have hs : (List.ofFn fun k => (glueLab G j (σ j) l (f.perm (P.order k))).out) =
      [V] ++ j.out :: [(σ j).out] :=
    ((congrArg List.ofFn (funext fun k => by rw [hperm])).trans (ht j).symm : _)
  have hsym : ∀ (l₁ l₂ : S.index → SimpleClass C) (h : l₁ = l₂)
      (h₁ : [V, j.out, (σ j).out] = List.ofFn fun k => (l₁ (P.order k)).out),
      sphereIso l₂ (congrLab (space S) h ((sphereIso l₁).symm
        (w ≫ eqToHom (congrArg tensorWord h₁)))) =
        w ≫ eqToHom (congrArg tensorWord (h₁.trans (by rw [h]))) := by
    rintro l₁ _ rfl h₁
    simp
  rw [endMap, LinearEquiv.trans_apply, hv]
  rw [gluedVec_congr G glue P sphereIso hlg j (σ j) _ (L := [V, j.out, (σ j).out]) w (ht j) hg]
  simp only [gluedVec]
  rw [hnat l j (σ j) _ hl, ← map_smul, ← map_smul]
  refine congrArg _ ((sphereIso _).injective ?_)
  rw [LinearEquiv.apply_symm_apply, htwist [V] j.out [(σ j).out] rfl _ hs (ht j), hsym _ _ hl hg]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hθ : θ.hom.app j.out = twistScalar ℂ θ j.out • 𝟙 j.out :=
    (twistScalar_smul_id ℂ θ (IsLocallyFinite.bijective_algebraMap_end ℂ j.out)).symm
  simp only [twistAt, hθ, MonoidalLinear.smul_whiskerRight]
  erw [MonoidalLinear.whiskerLeft_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul]

end BordismPresentation.ModularFunctor

end
