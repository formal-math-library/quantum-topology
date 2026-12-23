import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core

/-!
# The levels of an injectively fibrant diagram

Evaluation at a pointed set `⟨m⟩` has a left adjoint, the product with the discrete diagram of
maps out of `⟨m⟩`. It preserves monomorphisms and levelwise weak equivalences, so the levels of an
injectively fibrant diagram are injectively fibrant, in every universe.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
    HomotopicalAlgebra

namespace BraidedDualizability.BrTensModel.Universe.GammaSpace

open Canon Canon.GammaSpace

variable {n : ℕ}

/-- The product of a multi-simplicial space with the discrete diagram of maps out of `⟨m⟩`. -/
noncomputable abbrev levelExtend (m : ℕ) (A : MultiSimplicialSpace.{u} n) : GammaSpace.{u} n :=
  (CategoryTheory.Prod.fst _ _ ⋙ mapSpace.uliftCorep.{u} (SegalGamma.mk m)) ⊗
    (CategoryTheory.Prod.snd _ _ ⋙ A)

/-- The levels of an injectively fibrant diagram are injectively fibrant. -/
theorem isInjectivelyFibrant_level {C : GammaSpace.{u} n} (hC : IsInjectivelyFibrant C)
    (m : ℕ) : IsInjectivelyFibrant (C.level m) := by
  intro A B i hi hw u
  let F : GammaSpace.{u} n := CategoryTheory.Prod.fst _ _ ⋙
    mapSpace.uliftCorep.{u} (SegalGamma.mk m)
  let i' : levelExtend m A ⟶ levelExtend m B :=
    F ◁ Functor.whiskerLeft (CategoryTheory.Prod.snd SegalGamma _) i
  let u' : levelExtend m A ⟶ C :=
    { app := fun p ↦
        { app := fun l ↦ ↾fun x ↦
            (C.map (show (SegalGamma.mk m, p.2) ⟶ p from (x.1.down, 𝟙 p.2))).app l
              ((u.app p.2).app l x.2)
          naturality := fun l l' a ↦ by
            ext ⟨f, x⟩
            exact (congrArg _ (NatTrans.naturality_apply (u.app p.2) a x)).trans
              (NatTrans.naturality_apply
                (C.map (show (SegalGamma.mk m, p.2) ⟶ p from (f.down, 𝟙 p.2))) a _) }
      naturality := fun p q g ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext ⟨⟨f⟩, x⟩
        change (C.map (show (SegalGamma.mk m, q.2) ⟶ q from (f ≫ g.1, 𝟙 q.2))).app l
            ((u.app q.2).app l ((A.map g.2).app l x)) =
          (C.map g).app l ((C.map (show (SegalGamma.mk m, p.2) ⟶ p from (f, 𝟙 p.2))).app l
            ((u.app p.2).app l x))
        refine (congrArg _ (ConcreteCategory.congr_hom
          (NatTrans.congr_app (u.naturality g.2) l) x)).trans ?_
        let a : (SegalGamma.mk m, p.2) ⟶ (SegalGamma.mk m, q.2) := (𝟙 _, g.2)
        let b : (SegalGamma.mk m, q.2) ⟶ q := (f ≫ g.1, 𝟙 q.2)
        let c : (SegalGamma.mk m, p.2) ⟶ p := (f, 𝟙 p.2)
        have e : a ≫ b = c ≫ g :=
          Prod.ext (Category.id_comp _) ((Category.comp_id _).trans (Category.id_comp _).symm)
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_comp a b) l) _).symm.trans
          ((congrArg (fun w ↦ (C.map w).app l _) e).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_comp c g) l) _)) }
  have (p : SegalGamma × (MultiSimplex n)ᵒᵖ) : Mono (i'.app p) := by
    have : Mono (i.app p.2) := (NatTrans.mono_iff_mono_app i).1 hi _
    refine ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _ ?_
      ((cancel_mono (i.app p.2)).1 ?_)⟩
    · exact ((congrArg (g ≫ ·) (whiskerLeft_fst _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((w =≫ fst _ _).trans
          ((Category.assoc _ _ _).trans (congrArg (h ≫ ·) (whiskerLeft_fst _ _))))))
    · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (whiskerLeft_snd _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((w =≫ snd _ _).trans
          ((Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (whiskerLeft_snd _ _)).trans
            (Category.assoc _ _ _).symm)))))
  obtain ⟨v, hv⟩ := hC i' (NatTrans.mono_of_mono_app _)
    (fun p ↦ IsWeakEquivalence.whiskerLeft _ (hw p.2)) u'
  refine ⟨{
    app := fun k ↦
      { app := fun l ↦ ↾fun x ↦ (v.app (SegalGamma.mk m, k)).app l (⟨𝟙 _⟩, x)
        naturality := fun l l' a ↦ by
          ext x
          exact NatTrans.naturality_apply (v.app (SegalGamma.mk m, k)) a
            ((⟨𝟙 _⟩, x) : (ULift.{u} (SegalGamma.mk m ⟶ SegalGamma.mk m)) × (B.obj k).obj l) }
    naturality := fun k k' g ↦ by
      refine SSet.hom_ext fun l ↦ ?_
      ext x
      let a : (SegalGamma.mk m, k) ⟶ (SegalGamma.mk m, k') := (𝟙 _, g)
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality a) l)
        ((⟨𝟙 _⟩, x) : (ULift.{u} (SegalGamma.mk m ⟶ SegalGamma.mk m)) × (B.obj k).obj l))
      exact congrArg ((v.app _).app l) (Prod.ext (ULift.ext _ _ (Category.id_comp _).symm) rfl) },
    NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦ ?_)⟩
  ext x
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv
    (SegalGamma.mk m, k)) l)
    ((⟨𝟙 _⟩, x) : (ULift.{u} (SegalGamma.mk m ⟶ SegalGamma.mk m)) × (A.obj k).obj l)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_id (SegalGamma.mk m, k)) l) _

end BraidedDualizability.BrTensModel.Universe.GammaSpace
