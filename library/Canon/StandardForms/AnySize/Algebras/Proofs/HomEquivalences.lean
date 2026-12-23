import Canon.CobordismGeneral.Algebras.Proofs.Completion
import Canon.CobordismGeneral.Algebras.Proofs.MoritaEquivalence
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Bicategories of arrows and completions

Let the objects of a bicategory label objects of a 2-fold Segal space `X` of any universe, the
homotopy categories of whose spaces of arrows are the categories of 1-morphisms, identities and
composition witnesses being respected.  For a completion `Y` of `X` that keeps these homotopy
categories the same holds up to equivalence, and two labelled objects of `Y` are equivalent exactly
when their labels are.

## Main results

* `StandardForms.AnySize.Algebras.exists_homEquivalences`: the categories of arrows of a completion.
* `StandardForms.AnySize.Algebras.isEquivalentObj_iff_nonempty_equivalence`: equivalence of labelled
  objects.
-/

universe w v v₁ v₂

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismGeneral CobordismGeneral.Algebras

noncomputable section

namespace StandardForms.AnySize.Algebras

variable {X Y : NUpleSimplicialSpace.{w} 2}

/-- Isomorphic objects of the homotopy category of a space of arrows of a completion lie in one
component. -/
theorem π₀_mk_eq_of_hoCat_iso (hY : IsCompleteNFoldSegal Y) {a b : Y.Obj}
    {f g : (Y.homSpace a b).Obj} (e : hoCat.mk f ≅ hoCat.mk g) :
    SSet.π₀.mk f = SSet.π₀.mk g :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hY a b) f g).1
    (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hY a b) e)

/-- Objects in one component of the space of objects of an `(n + 1)`-uple simplicial space are
isomorphic in its homotopy category. -/
theorem nonempty_hoCat_iso_of_π₀_mk_eq {n : ℕ} {Z : NUpleSimplicialSpace.{w} (n + 1)} {x y : Z.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  induction (SSet.π₀.mk_eq_mk_iff x y).1 h with
  | rel a b hab => exact hoCat.nonempty_iso_of_edge hab.some
  | refl a => exact ⟨Iso.refl _⟩
  | symm a b hab ih => exact ⟨(ih ((SSet.π₀.mk_eq_mk_iff a b).2 hab)).some.symm⟩
  | trans a b c hab hbc ih ih' =>
    exact ⟨(ih ((SSet.π₀.mk_eq_mk_iff a b).2 hab)).some ≪≫
      (ih' ((SSet.π₀.mk_eq_mk_iff b c).2 hbc)).some⟩

/-- A composite relation between arrows of a completion that are images up to isomorphism comes
from a composition witness of the source, up to isomorphism in the homotopy categories of the
spaces of arrows. -/
theorem exists_witness_of_isCompositeArrow {i : X ⟶ Y} (hi : IsCompletion i) {a b c : X.Obj}
    {p₀ : (X.homSpace a b).Obj} {q₀ : (X.homSpace b c).Obj}
    {p : hoCat (Y.homSpace (objMap i a) (objMap i b))}
    {q : hoCat (Y.homSpace (objMap i b) (objMap i c))}
    {r : hoCat (Y.homSpace (objMap i a) (objMap i c))}
    (εp : hoCat.mk (objMap (homSpaceMap i a b) p₀) ≅ p)
    (εq : hoCat.mk (objMap (homSpaceMap i b c) q₀) ≅ q) (h : IsCompositeArrow Y p q r) :
    ∃ t : (X.compSpace a b c).Obj,
      Nonempty (hoCat.mk (objMap (X.compFirst a b c) t) ≅ hoCat.mk p₀) ∧
      Nonempty (hoCat.mk (objMap (X.compSecond a b c) t) ≅ hoCat.mk q₀) ∧
      Nonempty (hoCat.mk (objMap (homSpaceMap i a c) (objMap (X.compComposite a b c) t)) ≅ r) := by
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := h
  have hc := fun a b : Y.Obj => isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hi.2.1 a b)
  obtain ⟨t, ht₁, ht₂⟩ := exists_compWitness (slice_first_eq_zeroSlice X ▸ hi.1.1 0 _) p₀ q₀
  refine ⟨t, nonempty_hoCat_iso_of_π₀_mk_eq ht₁, nonempty_hoCat_iso_of_π₀_mk_eq ht₂, ?_⟩
  have c₁ : objMap (Y.compFirst _ _ _) (objMap (compSpaceMap i a b c) t) =
      objMap (homSpaceMap i a b) (objMap (X.compFirst a b c) t) :=
    congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compFirst i a b c)
  have c₂ : objMap (Y.compSecond _ _ _) (objMap (compSpaceMap i a b c) t) =
      objMap (homSpaceMap i b c) (objMap (X.compSecond a b c) t) :=
    congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compSecond i a b c)
  have c₃ : objMap (Y.compComposite _ _ _) (objMap (compSpaceMap i a b c) t) =
      objMap (homSpaceMap i a c) (objMap (X.compComposite a b c) t) :=
    congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compComposite i a b c)
  have e := π₀_mk_compComposite_eq (isCompleteSegalSpace_zeroSlice hi.2.1).1
    (objMap (compSpaceMap i a b c) t) s
    ((congrArg SSet.π₀.mk c₁).trans ((congrArg
      (SSet.mapπ₀ ((homSpaceMap i a b).app (op (zeroIndex 1)))) ht₁).trans
        ((π₀_mk_eq_of_hoCat_iso hi.2.1 εp).trans ((hc _ _ _ _).1 hs₁).symm)))
    ((congrArg SSet.π₀.mk c₂).trans ((congrArg
      (SSet.mapπ₀ ((homSpaceMap i b c).app (op (zeroIndex 1)))) ht₂).trans
        ((π₀_mk_eq_of_hoCat_iso hi.2.1 εq).trans ((hc _ _ _ _).1 hs₂).symm)))
  rw [← c₃]
  exact hoCat.nonempty_iso_of_isEquivalentObj ((hc _ _ _ _).2 (e.trans ((hc _ _ _ _).1 hs₃)))

variable {𝓑 : Type v} [Bicategory.{v₁, v₂} 𝓑]

/-- Equivalences of the homotopy categories of arrows of `X` with the categories of 1-morphisms of
a bicategory, respecting identities and composition witnesses, give such equivalences for the
images in a completion `Y`, respecting identity arrows and composites up to equivalence. -/
theorem exists_homEquivalences {i : X ⟶ Y} (hi : IsCompletion i) (x : 𝓑 → X.Obj)
    (H : ∀ a b, (hoCat.map (homSpaceMap i (x a) (x b))).IsEquivalence)
    (Φ₀ : ∀ a b, hoCat (X.homSpace (x a) (x b)) ≌ (a ⟶ b))
    (hid : ∀ a, Nonempty ((Φ₀ a a).functor.obj (hoCat.mk (X.idHom (x a))) ≅ 𝟙 a))
    (hcomp : ∀ a b c (t : (X.compSpace (x a) (x b) (x c)).Obj),
      Nonempty ((Φ₀ a c).functor.obj
          (hoCat.mk (objMap (X.compComposite (x a) (x b) (x c)) t)) ≅
        (Φ₀ a b).functor.obj (hoCat.mk (objMap (X.compFirst (x a) (x b) (x c)) t)) ≫
          (Φ₀ b c).functor.obj (hoCat.mk (objMap (X.compSecond (x a) (x b) (x c)) t)))) :
    ∃ Φ : ∀ a b, hoCat (Y.homSpace (objMap i (x a)) (objMap i (x b))) ≌ (a ⟶ b),
      (∀ a e, IsIdentityArrow Y e → Nonempty ((Φ a a).functor.obj e ≅ 𝟙 a)) ∧
      ∀ a b c p q r, IsCompositeArrow Y p q r →
        Nonempty ((Φ a c).functor.obj r ≅ (Φ a b).functor.obj p ≫ (Φ b c).functor.obj q) := by
  let F := fun a b => hoCat.map (homSpaceMap i (x a) (x b))
  let E := fun a b => @Functor.asEquivalence _ _ _ _ (F a b) (H a b)
  let Φ := fun a b => (E a b).symm.trans (Φ₀ a b)
  have back : ∀ a b e (e₀ : hoCat (X.homSpace (x a) (x b))), ((F a b).obj e₀ ≅ e) →
      Nonempty ((Φ a b).functor.obj e ≅ (Φ₀ a b).functor.obj e₀) := fun a b e e₀ φ =>
    ⟨(Φ₀ a b).functor.mapIso (((E a b).inverse.mapIso φ.symm) ≪≫ ((E a b).unitIso.app e₀).symm)⟩
  refine ⟨Φ, fun a e he => ?_, fun a b c p q r h => ?_⟩
  · obtain ⟨φ⟩ := hoCat.nonempty_iso_of_isEquivalentObj he
    obtain ⟨ψ⟩ := back a a e (hoCat.mk (X.idHom (x a)))
      (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom i (x a))) ≪≫ φ.symm)
    exact ⟨ψ ≪≫ (hid a).some⟩
  · obtain ⟨t, ⟨t₁⟩, ⟨t₂⟩, ⟨t₃⟩⟩ := exists_witness_of_isCompositeArrow hi
      ((E a b).counitIso.app p) ((E b c).counitIso.app q) h
    obtain ⟨a₁⟩ := back a b p (hoCat.mk (objMap (X.compFirst _ _ _) t))
      ((F a b).mapIso t₁ ≪≫ (E a b).counitIso.app p)
    obtain ⟨a₂⟩ := back b c q (hoCat.mk (objMap (X.compSecond _ _ _) t))
      ((F b c).mapIso t₂ ≪≫ (E b c).counitIso.app q)
    obtain ⟨a₃⟩ := back a c r (hoCat.mk (objMap (X.compComposite _ _ _) t)) t₃
    exact ⟨a₃ ≪≫ (hcomp a b c t).some ≪≫ Bicategory.whiskerRightIso a₁.symm _ ≪≫
      Bicategory.whiskerLeftIso _ a₂.symm⟩

/-- If the arrows between labelled objects of a complete 2-fold Segal space are the 1-morphisms of
a bicategory, with its identities and composites, two labelled objects are equivalent exactly when
their labels are equivalent in the bicategory. -/
theorem isEquivalentObj_iff_nonempty_equivalence (hY : IsCompleteNFoldSegal Y) (y : 𝓑 → Y.Obj)
    (Φ : ∀ a b, hoCat (Y.homSpace (y a) (y b)) ≌ (a ⟶ b))
    (hid : ∀ a e, IsIdentityArrow Y e → Nonempty ((Φ a a).functor.obj e ≅ 𝟙 a))
    (hcomp : ∀ a b c p q r, IsCompositeArrow Y p q r →
      Nonempty ((Φ a c).functor.obj r ≅ (Φ a b).functor.obj p ≫ (Φ b c).functor.obj q))
    (a b : 𝓑) : IsEquivalentObj Y (y a) (y b) ↔ Nonempty (Bicategory.Equivalence a b) := by
  have hid' : ∀ a, Nonempty ((Φ a a).functor.obj (hoCat.mk (Y.idHom (y a))) ≅ 𝟙 a) := fun a =>
    hid a _ ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hY _ _) _ _).2 rfl)
  rw [isEquivalentObj_iff_exists_inverse_arrows hY]
  constructor
  · rintro ⟨f, g, hfg, hgf⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ((hid' a).some.symm ≪≫ (hcomp a b a f g _ hfg).some)
      ((hcomp b a b g f _ hgf).some.symm ≪≫ (hid' b).some)⟩
  · rintro ⟨e⟩
    have inv : ∀ {c d : 𝓑} (m : c ⟶ d) (n : d ⟶ c), (m ≫ n ≅ 𝟙 c) →
        IsCompositeArrow Y ((Φ c d).inverse.obj m) ((Φ d c).inverse.obj n)
          (hoCat.mk (Y.idHom (y c))) := fun {c d} m n φ => by
      obtain ⟨h, hh⟩ := exists_isCompositeArrow hY ((Φ c d).inverse.obj m) ((Φ d c).inverse.obj n)
      exact isCompositeArrow_of_iso hY hh ((Φ c c).functor.preimageIso
        ((hcomp c d c _ _ _ hh).some ≪≫
          Bicategory.whiskerRightIso ((Φ c d).counitIso.app m) _ ≪≫
          Bicategory.whiskerLeftIso m ((Φ d c).counitIso.app n) ≪≫ φ ≪≫ (hid' c).some.symm))
    exact ⟨(Φ a b).inverse.obj e.hom, (Φ b a).inverse.obj e.inv, inv _ _ e.unit.symm,
      inv _ _ e.counit⟩

end StandardForms.AnySize.Algebras
