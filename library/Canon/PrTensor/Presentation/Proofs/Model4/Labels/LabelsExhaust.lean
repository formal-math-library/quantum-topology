import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.LabelMap
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Labels

/-!
# Exhaustive cells give exhaustive labels

Along a label map from the globular part, strict cells that reach every component give labels that
reach every object and every arrow up to equivalence; the labels of transformations are faithful
and the spaces of 4-morphisms between labels are homotopy discrete.

## Main results

* `BraidedDualizability.BrTensModel.StrictCells4.IsExhaustive.exists_labelObj` and its siblings
  `exists_labelOne`, `exists_labelTwo`, `exists_labelThree`, `exists_labelFour`.
* `StrictCells4.IsExhaustive.eq_of_labelFour`, `isHomotopyDiscrete_labelFour`.
* `ReachesObjects` and the criteria of `IsLabelMap` at dimensions three and four, stated once
  over arbitrary ends.
-/

universe u

noncomputable section

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor (SubBrTens)
open Canon.MultiSimplicialSpace (mapHom)

namespace BraidedDualizability.BrTensModel

open Canon.MultiSimplicialSpace (Hom)

variable {n : ℕ}

/-- Functions into morphisms between equal ends reach components alike. -/
theorem bijective_π₀_mk_homOfEq {Z : Canon.MultiSimplicialSpace.{u + 1} (n + 1)}
    {x x' y y' : Z.Object} (h : x = x') (h' : y = y') {T : Sort*}
    {f : T → (Hom x' y').Object} {g : T → (Hom x y).Object}
    (hfg : ∀ t, f t = homOfEq h h' (g t)) (hg : Function.Bijective fun t => SSet.π₀.mk (g t)) :
    Function.Bijective fun t => SSet.π₀.mk (f t) := by
  subst h h'
  rw [funext hfg]
  exact hg

/-- Components of morphisms between equal ends are contractible alike. -/
theorem isWeakEquivalence_components_of_eq {Z : Canon.MultiSimplicialSpace.{u + 1} (n + 1)}
    {x x' y y' : Z.Object} (h : x = x') (h' : y = y')
    (hc : ∀ c : SSet.π₀ ((Hom x y).obj (op (zeroIndex n))), Canon.IsWeakEquivalence
      (terminal.from (Canon.componentsSubcomplex _ {c} : SSet)))
    (c : SSet.π₀ ((Hom x' y').obj (op (zeroIndex n)))) : Canon.IsWeakEquivalence
      (terminal.from (Canon.componentsSubcomplex _ {c} : SSet)) := by
  subst h h'
  exact hc c

/-- The objects `L a` reach every object up to equivalence.  It is a constant applied to
the space, so that two spellings of the space can be compared without unfolding it. -/
def ReachesObjects {n : ℕ} (V : NUpleSimplicialSpace.{u + 1} n) {T : Sort*} (L : T → V.Obj) :
    Prop :=
  ∀ x, ∃ a, IsEquivalentObj V (L a) x

namespace IsLabelMap

variable {U Z W : NUpleSimplicialSpace.{u + 1} 4} {incl : U ⟶ Z} {φ : U ⟶ W}
  (h : IsLabelMap incl φ) {s t : U.Obj} {f g : (Hom (X := U) s t).Object}
  {v v' : (Hom f g).Object}

include h

/-- The criterion for objects, for 3-morphisms. -/
theorem reachesObjects_three {T : Sort*} {P : T → (Hom v v').Object}
    (hP : Function.Surjective fun a => SSet.π₀.mk (objMap
      (mapHom (mapHom (mapHom incl s t) f g) v v') (P a)))
    : ReachesObjects (((W.homSpace (objMap φ s) (objMap φ t)).homSpace
      (objMap (homToMap φ s t) f) (objMap (homToMap φ s t) g)).homSpace
        (objMap (homToMap (homToMap φ s t) f g) v)
        (objMap (homToMap (homToMap φ s t) f g) v'))
      fun a => objMap (homToMap (homToMap (homToMap φ s t) f g) v v') (P a) := by
  have e := (((h.homToMap s t).homToMap f g).homToMap v v').exists_isEquivalentObj (P := P) hP
  dsimp only [Nat.reduceAdd] at e ⊢
  exact e

variable {p q : (Hom v v').Object}

/-- The criterion for objects, for 4-morphisms. -/
theorem reachesObjects_four {T : Sort*} {P : T → (Hom p q).Object}
    (hP : Function.Surjective fun a => SSet.π₀.mk (objMap
      (mapHom (mapHom (mapHom (mapHom incl s t) f g) v v') p q) (P a)))
    : ReachesObjects ((((W.homSpace (objMap φ s) (objMap φ t)).homSpace
      (objMap (homToMap φ s t) f) (objMap (homToMap φ s t) g)).homSpace
        (objMap (homToMap (homToMap φ s t) f g) v)
        (objMap (homToMap (homToMap φ s t) f g) v')).homSpace
          (objMap (homToMap (homToMap (homToMap φ s t) f g) v v') p)
          (objMap (homToMap (homToMap (homToMap φ s t) f g) v v') q))
      fun a => objMap (homToMap (homToMap (homToMap (homToMap φ s t) f g) v v') p q) (P a) := by
  have e := ((((h.homToMap s t).homToMap f g).homToMap v v').homToMap p
    q).exists_isEquivalentObj (P := P) hP
  dsimp only [Nat.reduceAdd] at e ⊢
  exact e

/-- The criterion for inequivalent labels, for 4-morphisms. -/
theorem eq_of_isEquivalentObj_four {T : Sort*} {P : T → (Hom p q).Object}
    (hP : Function.Injective fun a => SSet.π₀.mk (objMap
      (mapHom (mapHom (mapHom (mapHom incl s t) f g) v v') p q) (P a))) {a b : T}
    (hab : IsEquivalentObj _
      (objMap (homToMap (homToMap (homToMap (homToMap φ s t) f g) v v') p q) (P a))
      (objMap (homToMap (homToMap (homToMap (homToMap φ s t) f g) v v') p q) (P b))) : a = b := by
  have e := fun a b => ((((h.homToMap s t).homToMap f g).homToMap v v').homToMap p
    q).eq_of_isEquivalentObj (P := P) hP (a := a) (b := b)
  revert hab
  dsimp only [Nat.reduceAdd] at e ⊢
  exact e a b

/-- The criterion for homotopy discreteness, for 4-morphisms. -/
theorem isHomotopyDiscrete_four
    (hc : ∀ c : SSet.π₀ ((Hom (p.map (mapHom (mapHom (mapHom incl s t) f g) v v'))
      (q.map (mapHom (mapHom (mapHom incl s t) f g) v v'))).obj (op (zeroIndex 0))),
      Canon.IsWeakEquivalence (terminal.from (Canon.componentsSubcomplex _ {c} : SSet))) :
    TensorCat.IsHomotopyDiscrete
      ((((W.homSpace (objMap φ s) (objMap φ t)).homSpace (objMap (homToMap φ s t) f)
      (objMap (homToMap φ s t) g)).homSpace
        (objMap (homToMap (homToMap φ s t) f g) v)
        (objMap (homToMap (homToMap φ s t) f g) v')).homSpace
          (objMap (homToMap (homToMap (homToMap φ s t) f g) v v') p)
          (objMap (homToMap (homToMap (homToMap φ s t) f g) v v') q)).core := by
  have e := ((((h.homToMap s t).homToMap f g).homToMap v v').homToMap p q).isHomotopyDiscrete hc
  dsimp only [Nat.reduceAdd] at e ⊢
  exact e

end IsLabelMap

end BraidedDualizability.BrTensModel

namespace BraidedDualizability.BrTensModel.StrictCells4.IsExhaustive

variable {k : Type u} [Field k] {S : SubBrTens k} {X : Canon.GammaSpace.{u + 1} 4}
  {W : NUpleSimplicialSpace.{u + 1} 4} {K : StrictCells4 S X}
  {φ : (globularGamma X).level 1 ⟶ W}
  (hK : K.IsExhaustive) (hφ : IsLabelMap (globularLevelι X 1) φ)

include hK hφ

/-- Every object is equivalent to the label of a braided tensor category. -/
theorem exists_labelObj (x : W.Obj) :
    ∃ A, IsEquivalentObj W (K.globular.labelObj φ A) x :=
  hφ.exists_isEquivalentObj (P := fun A => K.globular.obj A) hK.obj_surjective x

/-- Every 1-morphism between labels is equivalent to the label of a central algebra. -/
theorem exists_labelOne {A B : S.Obj}
    (x : (W.homSpace (K.globular.labelObj φ A) (K.globular.labelObj φ B)).Obj) :
    ∃ C : S.One A B, IsEquivalentObj _ (K.globular.labelOne φ C) x :=
  (hφ.homToMap (K.globular.obj A) (K.globular.obj B)).exists_isEquivalentObj
    (P := fun C : S.One A B => K.globular.one C) (hK.one_surjective A B) x

variable {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D}

omit hφ in
/-- The cells of the globular part reach every component of 2-morphisms of the diagram. -/
theorem surjective_globularTwo (C D : S.One A B) :
    Function.Surjective fun M : S.Two C D => SSet.π₀.mk (objMap
      (mapHom (mapHom (globularLevelι X 1) (K.globular.obj A) (K.globular.obj B))
        (K.globular.one C) (K.globular.one D))
      (K.globular.two M)) :=
  hK.two_surjective C D

omit hφ in
/-- The cells of the globular part reach every component of 3-morphisms of the diagram. -/
theorem surjective_globularThree (M N : S.Two C D) :
    Function.Surjective fun F : S.Three M N => SSet.π₀.mk (objMap
      (mapHom (mapHom (mapHom (globularLevelι X 1) (K.globular.obj A) (K.globular.obj B))
        (K.globular.one C) (K.globular.one D))
        (K.globular.two M) (K.globular.two N))
      (K.globular.three F)) :=
  hK.three_surjective M N

omit hφ in
/-- The cells of the globular part correspond to the components of 4-morphisms of the diagram. -/
theorem bijective_globularFour (F F' : S.Three M N) :
    Function.Bijective fun η : F.1 ⟶ F'.1 => SSet.π₀.mk (objMap
      (mapHom (mapHom (mapHom (mapHom (globularLevelι X 1) (K.globular.obj A) (K.globular.obj B))
        (K.globular.one C) (K.globular.one D))
        (K.globular.two M) (K.globular.two N))
        (K.globular.three F) (K.globular.three F'))
      (K.globular.four η)) := by
  have e := bijective_π₀_mk_homOfEq (map_globularLiftThree (K.three F)).symm
    (map_globularLiftThree (K.three F')).symm
    (fun η : F.1 ⟶ F'.1 => map_globularLiftFour (K.four η))
    (hK.four_bijective F F')
  exact e

/-- Every 2-morphism between labels is equivalent to the label of a bimodule category. -/
theorem exists_labelTwo (x : ((W.homSpace (K.globular.labelObj φ A)
      (K.globular.labelObj φ B)).homSpace (K.globular.labelOne φ C)
        (K.globular.labelOne φ D)).Obj) :
    ∃ M : S.Two C D, IsEquivalentObj _ (K.globular.labelTwo φ M) x := by
  have e := ((hφ.homToMap (K.globular.obj A) (K.globular.obj B)).homToMap
    (K.globular.one C) (K.globular.one D)).exists_isEquivalentObj
      (P := fun M : S.Two C D => K.globular.two M) (surjective_globularTwo hK C D)
  revert x
  dsimp only [labelObj, labelOne, labelTwo, Nat.reduceAdd] at e ⊢
  exact e

/-- Every 3-morphism between labels is equivalent to the label of a functor. -/
theorem exists_labelThree
    (x : (((W.homSpace (K.globular.labelObj φ A) (K.globular.labelObj φ B)).homSpace
      (K.globular.labelOne φ C) (K.globular.labelOne φ D)).homSpace
        (K.globular.labelTwo φ M) (K.globular.labelTwo φ N)).Obj) :
    ∃ F : S.Three M N, IsEquivalentObj _ (K.globular.labelThree φ F) x := by
  have e := hφ.reachesObjects_three (s := K.globular.obj A) (t := K.globular.obj B)
    (f := K.globular.one C) (g := K.globular.one D) (v := K.globular.two M)
    (v' := K.globular.two N) (P := fun F : S.Three M N => K.globular.three F)
    (surjective_globularThree hK M N)
  have e' : ReachesObjects _ fun F : S.Three M N => K.globular.labelThree φ F := by
    with_reducible exact e
  exact e' x

/-- Every 4-morphism between labels is equivalent to the label of a transformation. -/
theorem exists_labelFour {F F' : S.Three M N}
    (x : ((((W.homSpace (K.globular.labelObj φ A) (K.globular.labelObj φ B)).homSpace
      (K.globular.labelOne φ C) (K.globular.labelOne φ D)).homSpace
        (K.globular.labelTwo φ M) (K.globular.labelTwo φ N)).homSpace
          (K.globular.labelThree φ F) (K.globular.labelThree φ F')).Obj) :
    ∃ η : F.1 ⟶ F'.1, IsEquivalentObj _ (K.globular.labelFour φ η) x := by
  have e := hφ.reachesObjects_four (s := K.globular.obj A) (t := K.globular.obj B)
    (f := K.globular.one C) (g := K.globular.one D) (v := K.globular.two M)
    (v' := K.globular.two N) (p := K.globular.three F) (q := K.globular.three F')
    (P := fun η : F.1 ⟶ F'.1 => K.globular.four η) (bijective_globularFour hK F F').2
  have e' : ReachesObjects _ fun η : F.1 ⟶ F'.1 =>
      K.globular.labelFour φ η := by
    with_reducible exact e
  exact e' x

/-- Transformations with equivalent labels are equal. -/
theorem eq_of_labelFour {F F' : S.Three M N} (η θ : F.1 ⟶ F'.1)
    (h : IsEquivalentObj _ (K.globular.labelFour φ η) (K.globular.labelFour φ θ)) :
    η = θ := by
  have e := fun a b => hφ.eq_of_isEquivalentObj_four (s := K.globular.obj A)
    (t := K.globular.obj B) (f := K.globular.one C) (g := K.globular.one D)
    (v := K.globular.two M) (v' := K.globular.two N) (p := K.globular.three F)
    (q := K.globular.three F') (P := fun η : F.1 ⟶ F'.1 => K.globular.four η)
    (bijective_globularFour hK F F').1 (a := a) (b := b)
  revert h
  dsimp only [labelObj, labelOne, labelTwo, labelThree, labelFour, Nat.reduceAdd] at e ⊢
  exact e η θ

/-- The spaces of 4-morphisms between labels are homotopy discrete. -/
theorem isHomotopyDiscrete_labelFour (F F' : S.Three M N) :
    TensorCat.IsHomotopyDiscrete
      ((((W.homSpace (K.globular.labelObj φ A) (K.globular.labelObj φ B)).homSpace
      (K.globular.labelOne φ C) (K.globular.labelOne φ D)).homSpace
        (K.globular.labelTwo φ M) (K.globular.labelTwo φ N)).homSpace
            (K.globular.labelThree φ F) (K.globular.labelThree φ F')).core := by
  have e := hφ.isHomotopyDiscrete_four (s := K.globular.obj A) (t := K.globular.obj B)
    (f := K.globular.one C) (g := K.globular.one D) (v := K.globular.two M)
    (v' := K.globular.two N) (p := K.globular.three F) (q := K.globular.three F')
    (isWeakEquivalence_components_of_eq (map_globularLiftThree (K.three F)).symm
      (map_globularLiftThree (K.three F')).symm fun c => by
        obtain ⟨η, rfl⟩ := (hK.four_bijective F F').2 c
        exact hK.isWeakEquivalence_component η)
  dsimp only [labelObj, labelOne, labelTwo, labelThree, Nat.reduceAdd] at e ⊢
  exact e

end BraidedDualizability.BrTensModel.StrictCells4.IsExhaustive

end
