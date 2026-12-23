import Canon.PrTensor.Presentation.Proofs.Model4.Small.DenseAgreement
import Canon.PrTensor.Centered
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.ActionAdjunctionRight

/-!
# Codes of centered bimodule categories

A code of a centered bimodule category, over small monoidal categories of compact objects of the
two tensor categories and a small category of pairs of central labels, is a linear code with the
two actions, their constraints and the centering. Every finite semisimple centered bimodule
category between multifusion central algebras realises a code.

## Main definitions

* `BraidedDualizability.BrTensModel.Small.BimodCode`, `BimodCode.Realises`

## Main results

* `BraidedDualizability.BrTensModel.Small.exists_bimodCode`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace BraidedDualizability.BrTensModel.Small

attribute [local instance] Cardinal.fact_isRegular_aleph0

open PrTensor

section Compact

variable {k : Type u} [Field k] {C D : TensCat k} (M : BimodCatB C D)

/-- Acting from the left by a compact object of a multifusion category preserves compact
objects. -/
theorem isFinitelyPresentable_actionLeft (hC : IsPrMultifusion k C.carrier) (c : C.carrier)
    (hc : IsFinitelyPresentable.{u} c) (m : M.carrier) (hm : IsFinitelyPresentable.{u} m) :
    IsFinitelyPresentable.{u} (c ⊙ₗ m) := by
  obtain ⟨hA, hI⟩ := Closure.exists_isIndMultifusionCategory C hC
  let := hA.abelian
  obtain ⟨⟨_⟩, -⟩ := hI.hasDuals_of_compact c hc
  have := (M.leftAction_bilinear.1 (ᘁc)).2.2
  have : PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft M.carrier (ᘁc)) :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u}
      ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj (ᘁc)))
  have : (MonoidalLeftAction.actionLeft M.carrier (ᘁc)).IsCardinalAccessible
      Cardinal.aleph0.{u} := ⟨fun J _ _ ↦ inferInstance⟩
  exact (TensorCat.actionLeftAdjunction M.carrier (ᘁc) c).isCardinalPresentable_leftAdjoint_obj
    Cardinal.aleph0 m

/-- Acting from the right by a compact object of a multifusion category preserves compact
objects. -/
theorem isFinitelyPresentable_actionRight (hD : IsPrMultifusion k D.carrier) (d : D.carrier)
    (hd : IsFinitelyPresentable.{u} d) (m : M.carrier) (hm : IsFinitelyPresentable.{u} m) :
    IsFinitelyPresentable.{u} (m ⊙ᵣ d) := by
  obtain ⟨hA, hI⟩ := Closure.exists_isIndMultifusionCategory D hD
  let := hA.abelian
  obtain ⟨-, ⟨_⟩⟩ := hI.hasDuals_of_compact d hd
  have := (M.rightAction_bilinear.1 (dᘁ)).2.2
  have : PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M.carrier (dᘁ)) :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u}
      ((MonoidalRightAction.curriedAction D.carrier M.carrier).obj (dᘁ)))
  have : (MonoidalRightAction.actionRight M.carrier (dᘁ)).IsCardinalAccessible
      Cardinal.aleph0.{u} := ⟨fun J _ _ ↦ inferInstance⟩
  exact (TensorCat.actionRightAdjunction M.carrier d (dᘁ)).isCardinalPresentable_leftAdjoint_obj
    Cardinal.aleph0 m

end Compact

/-- A code of a centered bimodule category over small monoidal categories `c`, `d` and maps of
pairs of labels to their objects. -/
structure BimodCode (k : Type u) [Field k] (c d : Type u) [SmallCategory c] [SmallCategory d]
    [MonoidalCategory c] [MonoidalCategory d] {P : Type u} (vC : P → c) (vD : P → d) :
    Type u where
  /-- The code of the underlying category. -/
  lin : LinCode k
  /-- The left action. -/
  left : c ⥤ lin.Obj ⥤ lin.Obj
  /-- The right action. -/
  right : d ⥤ lin.Obj ⥤ lin.Obj
  /-- The associator of the left action. -/
  leftAssoc (a a' : c) (m : lin.Obj) :
    (left.obj (a ⊗ a')).obj m ⟶ (left.obj a).obj ((left.obj a').obj m)
  /-- The unitor of the left action. -/
  leftUnit (m : lin.Obj) : (left.obj (𝟙_ c)).obj m ⟶ m
  /-- The associator of the right action. -/
  rightAssoc (m : lin.Obj) (a a' : d) :
    (right.obj (a ⊗ a')).obj m ⟶ (right.obj a').obj ((right.obj a).obj m)
  /-- The unitor of the right action. -/
  rightUnit (m : lin.Obj) : (right.obj (𝟙_ d)).obj m ⟶ m
  /-- The middle associator. -/
  middle (a : c) (m : lin.Obj) (a' : d) :
    (right.obj a').obj ((left.obj a).obj m) ⟶ (left.obj a).obj ((right.obj a').obj m)
  /-- The centering. -/
  centering (p : P) (m : lin.Obj) : (left.obj (vC p)).obj m ⟶ (right.obj (vD p)).obj m

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}
  {c d : Type u} [SmallCategory c] [SmallCategory d] [MonoidalCategory c] [MonoidalCategory d]
  {P : Type u} {vC : P → c} {vD : P → d}

/-- A centered bimodule category realises a code over functors from `c` and `d` and values `σ`,
`σ'` of the two central functors. -/
def BimodCode.Realises (s : BimodCode k c d vC vD) (e : c ⥤ C.carrier) (e' : d ⥤ D.carrier)
    [e.Monoidal] [e'.Monoidal] (jP : P → A.carrier × B.bop.carrier)
    (σ : ∀ p, (C.functor.obj (jP p)).1 ≅ e.obj (vC p))
    (σ' : ∀ p, (D.functor.obj (jP p)).1 ≅ e'.obj (vD p)) (M : CenteredBimod C D) : Prop :=
  ∃ (j : s.lin.Obj ⥤ M.carrier), j.Additive ∧ j.Linear k ∧ IsCompactDense j ∧
    ∃ (L : ∀ a m, e.obj a ⊙ₗ j.obj m ≅ j.obj ((s.left.obj a).obj m))
      (R : ∀ a m, j.obj m ⊙ᵣ e'.obj a ≅ j.obj ((s.right.obj a).obj m)),
      (∀ {a a'} (f : a ⟶ a') m, (e.map f ⊵ₗ j.obj m) ≫ (L a' m).hom =
        (L a m).hom ≫ j.map ((s.left.map f).app m)) ∧
      (∀ a {m m'} (f : m ⟶ m'), (e.obj a ⊴ₗ j.map f) ≫ (L a m').hom =
        (L a m).hom ≫ j.map ((s.left.obj a).map f)) ∧
      (∀ {a a'} (f : a ⟶ a') m, (j.obj m ⊴ᵣ e'.map f) ≫ (R a' m).hom =
        (R a m).hom ≫ j.map ((s.right.map f).app m)) ∧
      (∀ a {m m'} (f : m ⟶ m'), (j.map f ⊵ᵣ e'.obj a) ≫ (R a m').hom =
        (R a m).hom ≫ j.map ((s.right.obj a).map f)) ∧
      (∀ a a' m, (μ e a a' ⊵ₗ j.obj m) ≫ (L (a ⊗ a') m).hom ≫ j.map (s.leftAssoc a a' m) =
        (αₗ (e.obj a) (e.obj a') (j.obj m)).hom ≫ (e.obj a ⊴ₗ (L a' m).hom) ≫ (L a _).hom) ∧
      (∀ m, (ε e ⊵ₗ j.obj m) ≫ (L (𝟙_ c) m).hom ≫ j.map (s.leftUnit m) = (λₗ (j.obj m)).hom) ∧
      (∀ m a a', (j.obj m ⊴ᵣ μ e' a a') ≫ (R (a ⊗ a') m).hom ≫ j.map (s.rightAssoc m a a') =
        (αᵣ (j.obj m) (e'.obj a) (e'.obj a')).hom ≫ ((R a m).hom ⊵ᵣ e'.obj a') ≫ (R a' _).hom) ∧
      (∀ m, (j.obj m ⊴ᵣ ε e') ≫ (R (𝟙_ d) m).hom ≫ j.map (s.rightUnit m) =
        (ρᵣ (j.obj m)).hom) ∧
      (∀ a m a', ((L a m).hom ⊵ᵣ e'.obj a') ≫ (R a' _).hom ≫ j.map (s.middle a m a') =
        (TensorCat.BimoduleCategory.middleAssocIso (e.obj a) (j.obj m) (e'.obj a')).hom ≫
          (e.obj a ⊴ₗ (R a' m).hom) ≫ (L a _).hom) ∧
      ∀ p m, ((σ p).hom ⊵ₗ j.obj m) ≫ (L (vC p) m).hom ≫ j.map (s.centering p m) =
        (M.centering (jP p) (j.obj m)).hom ≫ (j.obj m ⊴ᵣ (σ' p).hom) ≫ (R (vD p) m).hom

/-- A finite semisimple centered bimodule category between multifusion central algebras realises
a code. -/
theorem exists_bimodCode (M : CenteredBimod C D) (hM : IsFiniteSemisimple k M.carrier)
    (hC : IsPrMultifusion k C.carrier) (hD : IsPrMultifusion k D.carrier)
    (e : c ⥤ C.carrier) (e' : d ⥤ D.carrier) [e.Monoidal] [e'.Monoidal]
    (he : ∀ a, IsFinitelyPresentable.{u} (e.obj a))
    (he' : ∀ a, IsFinitelyPresentable.{u} (e'.obj a)) (jP : P → A.carrier × B.bop.carrier)
    (σ : ∀ p, (C.functor.obj (jP p)).1 ≅ e.obj (vC p))
    (σ' : ∀ p, (D.functor.obj (jP p)).1 ≅ e'.obj (vD p)) :
    ∃ s : BimodCode k c d vC vD, s.Realises e e' jP σ σ' M := by
  obtain ⟨r, hr⟩ := exists_cover_compacts k hM
  have := finite_hom_compacts k hM
  have := LinCode.isEquivalence_toCover (k := k) r hr
  let l := LinCode.ofCover (k := k) r
  let G : l.Obj ⥤ Compacts M.carrier := LinCode.toCover r
  let j : l.Obj ⥤ M.carrier := G ⋙ (isCardinalPresentable M.carrier Cardinal.aleph0.{u}).ι
  have hj : IsCompactDense j := isCompactDense_comp_ι k hM G
  have := hj.full
  have := hj.faithful
  have hsurj (x : M.carrier) (hx : IsFinitelyPresentable.{u} x) :
      ∃ m, Nonempty (x ≅ j.obj m) :=
    ⟨G.objPreimage ⟨x, hx⟩,
      ⟨((isCardinalPresentable M.carrier Cardinal.aleph0.{u}).ι.mapIso
        (G.objObjPreimageIso ⟨x, hx⟩)).symm⟩⟩
  choose vL L using fun a m ↦ hsurj (e.obj a ⊙ₗ j.obj m)
    (isFinitelyPresentable_actionLeft M.toBimodCatB hC _ (he a) _ (G.obj m).property)
  choose vR R using fun a m ↦ hsurj (j.obj m ⊙ᵣ e'.obj a)
    (isFinitelyPresentable_actionRight M.toBimodCatB hD _ (he' a) _ (G.obj m).property)
  let L' (a : c) (m : l.Obj) : e.obj a ⊙ₗ j.obj m ≅ j.obj (vL a m) := (L a m).some
  let R' (a : d) (m : l.Obj) : j.obj m ⊙ᵣ e'.obj a ≅ j.obj (vR a m) := (R a m).some
  let left : c ⥤ l.Obj ⥤ l.Obj :=
    { obj := fun a ↦
        { obj := vL a
          map := fun {m m'} f ↦
            j.preimage ((L' a m).inv ≫ (e.obj a ⊴ₗ j.map f) ≫ (L' a m').hom)
          map_id := fun m ↦ j.map_injective (by simp)
          map_comp := fun f g ↦ j.map_injective (by simp) }
      map := fun {a a'} f ↦
        { app := fun m ↦ j.preimage ((L' a m).inv ≫ (e.map f ⊵ₗ j.obj m) ≫ (L' a' m).hom)
          naturality := fun m m' g ↦ j.map_injective (by
            simp [MonoidalLeftAction.action_exchange_assoc]) }
      map_id := fun a ↦ NatTrans.ext (funext fun m ↦ j.map_injective (by simp))
      map_comp := fun f g ↦ NatTrans.ext (funext fun m ↦ j.map_injective (by simp)) }
  let right : d ⥤ l.Obj ⥤ l.Obj :=
    { obj := fun a ↦
        { obj := vR a
          map := fun {m m'} f ↦
            j.preimage ((R' a m).inv ≫ (j.map f ⊵ᵣ e'.obj a) ≫ (R' a m').hom)
          map_id := fun m ↦ j.map_injective (by simp)
          map_comp := fun f g ↦ j.map_injective (by simp) }
      map := fun {a a'} f ↦
        { app := fun m ↦ j.preimage ((R' a m).inv ≫ (j.obj m ⊴ᵣ e'.map f) ≫ (R' a' m).hom)
          naturality := fun m m' g ↦ j.map_injective (by
            simp [MonoidalRightAction.action_exchange_assoc]) }
      map_id := fun a ↦ NatTrans.ext (funext fun m ↦ j.map_injective (by simp))
      map_comp := fun f g ↦ NatTrans.ext (funext fun m ↦ j.map_injective (by simp)) }
  let s : BimodCode k c d vC vD :=
    { lin := l
      left := left
      right := right
      leftAssoc := fun a a' m ↦ j.preimage ((L' (a ⊗ a') m).inv ≫
        (inv (μ e a a') ⊵ₗ j.obj m) ≫ (αₗ (e.obj a) (e.obj a') (j.obj m)).hom ≫
          (e.obj a ⊴ₗ (L' a' m).hom) ≫ (L' a (vL a' m)).hom)
      leftUnit := fun m ↦ j.preimage ((L' (𝟙_ c) m).inv ≫ (inv (ε e) ⊵ₗ j.obj m) ≫
        (λₗ (j.obj m)).hom)
      rightAssoc := fun m a a' ↦ j.preimage ((R' (a ⊗ a') m).inv ≫
        (j.obj m ⊴ᵣ inv (μ e' a a')) ≫ (αᵣ (j.obj m) (e'.obj a) (e'.obj a')).hom ≫
          ((R' a m).hom ⊵ᵣ e'.obj a') ≫ (R' a' (vR a m)).hom)
      rightUnit := fun m ↦ j.preimage ((R' (𝟙_ d) m).inv ≫ (j.obj m ⊴ᵣ inv (ε e')) ≫
        (ρᵣ (j.obj m)).hom)
      middle := fun a m a' ↦ j.preimage ((R' a' (vL a m)).inv ≫
        ((L' a m).inv ⊵ᵣ e'.obj a') ≫
          (TensorCat.BimoduleCategory.middleAssocIso (e.obj a) (j.obj m) (e'.obj a')).hom ≫
            (e.obj a ⊴ₗ (R' a' m).hom) ≫ (L' a (vR a' m)).hom)
      centering := fun p m ↦ j.preimage ((L' (vC p) m).inv ≫ ((σ p).inv ⊵ₗ j.obj m) ≫
        (M.centering (jP p) (j.obj m)).hom ≫ (j.obj m ⊴ᵣ (σ' p).hom) ≫ (R' (vD p) m).hom) }
  have : j.Additive := inferInstance
  have : j.Linear k := inferInstance
  refine ⟨s, j, ‹j.Additive›, ‹j.Linear k›, hj, L', R', fun f m ↦ ?_, fun a _ _ f ↦ ?_,
    fun f m ↦ ?_, fun a _ _ f ↦ ?_, fun a a' m ↦ ?_, fun m ↦ ?_, fun m a a' ↦ ?_, fun m ↦ ?_,
    fun a m a' ↦ ?_, fun p m ↦ ?_⟩ <;>
    simp [s, left, right, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.actionHomRight_comp_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc]

end BraidedDualizability.BrTensModel.Small
