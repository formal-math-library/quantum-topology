import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassificationHomSecond

/-!
# Vertices along a later direction of the slices of the first

The vertices along a direction of a slice of a multi-simplicial space in the first direction are
the vertices along the next direction at the indices with the slice's index in front, naturally in
both, and this respects the objects along the direction.

* `BraidedDualizability.BrTensModel.sliceVertices`
* `BraidedDualizability.BrTensModel.mem_directionObjects_slice_iff`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace Canon.MultiSimplex

variable {n : ℕ} (i : Fin n)

/-- Putting an index in front commutes with the maps of lines. -/
theorem cons_map_directionMap {b b' : SimplexCategory} (θ : b' ⟶ b) {k k' : MultiSimplex n}
    (g : k' ⟶ k) (a : SimplexCategory) :
    (cons n).map (X := (b', (directionFunctor i k').obj a)) (Y := (b, (directionFunctor i k).obj a))
        (Prod.mkHom θ (((directionFunctors i).map g).app a)) ≫
          eqToHom (cons_directionFunctor_obj i k b a) =
      eqToHom (cons_directionFunctor_obj i k' b' a) ≫
        ((directionFunctors i.succ).map
          ((cons n).map (X := (b', k')) (Y := (b, k)) (Prod.mkHom θ g))).app a := by
  funext l
  change (cons n).map (X := (b', _)) (Y := (b, _))
      (Prod.mkHom θ (((directionFunctors i).map g).app a)) l ≫
      (eqToHom (cons_directionFunctor_obj i k b a) : _ ⟶ _) l =
    (eqToHom (cons_directionFunctor_obj i k' b' a) : _ ⟶ _) l ≫ dite (l = i.succ) _ _
  rw [Functor.eqToHom_proj, Functor.eqToHom_proj]
  cases l using Fin.cases with
  | zero =>
    rw [dif_neg (Fin.succ_ne_zero i).symm]
    change θ ≫ _ = _ ≫ _ ≫ θ ≫ _
    refine Eq.trans ?_ (eqToHom_trans_assoc _ _ _).symm
    exact (Category.id_comp _).symm
  | succ l =>
    change dite (l = i) _ _ ≫ _ = _
    by_cases h : l = i
    · subst h
      refine ((congrArg (· ≫ _) (dif_pos rfl)).trans ?_).trans
        (congrArg (_ ≫ ·) (dif_pos rfl)).symm
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
    · refine ((congrArg (· ≫ _) (dif_neg h)).trans ?_).trans
        (congrArg (_ ≫ ·) (dif_neg (show ¬ l.succ = i.succ by simpa using h))).symm
      change (_ ≫ g l ≫ _) ≫ _ = _ ≫ _ ≫ g l ≫ _
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (eqToHom_trans _ _)))).trans ?_)
      exact (eqToHom_trans_assoc _ _ _).symm

variable (X : MultiSimplicialSpace.{u} (n + 1))

/-- The vertices along a direction of a slice are those along the next direction. -/
noncomputable def sliceVertices (b : SimplexCategory) :
    directionVertices i (X.slice.obj (op b)) ≅
      ((Functor.curry.obj (cons n)).obj b).op ⋙ directionVertices i.succ X :=
  NatIso.ofComponents
    (fun k ↦ Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (NatIso.op (consDirectionIso i k.unop b)).symm X)
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)))
    fun {k k'} g ↦ NatTrans.ext (funext fun a ↦ by
      refine congrArg (fun f ↦ NatTrans.app f (op ⦋0⦌))
        (show _ ≫ X.map _ = X.map _ ≫ X.map _ from ?_)
      change X.map _ ≫ X.map _ = _
      refine (X.map_comp _ _).symm.trans
        ((congrArg X.map (Quiver.Hom.unop_inj ?_)).trans (X.map_comp _ _))
      exact (Iso.inv_comp_eq (eqToIso (cons_directionFunctor_obj i k'.unop b a.unop))).2
        (((Iso.eq_comp_inv (eqToIso (cons_directionFunctor_obj i k.unop b a.unop))).2
          (cons_map_directionMap i (𝟙 b) g.unop a.unop)).trans (Category.assoc _ _ _)))

/-- Restriction to another slice is restriction of the index in front. -/
theorem sliceVertices_map {b b' : SimplexCategory} (θ : b' ⟶ b) (k : (MultiSimplex n)ᵒᵖ) :
    (directionVerticesMap i (X.slice.map θ.op)).app k ≫ (sliceVertices i X b').hom.app k =
      (sliceVertices i X b).hom.app k ≫ (directionVertices i.succ X).map
        ((cons n).map (X := (b', k.unop)) (Y := (b, k.unop)) (Prod.mkHom θ (𝟙 k.unop))).op := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  refine congrArg (fun f ↦ NatTrans.app f (op ⦋0⦌))
    (show X.map _ ≫ X.map _ = X.map _ ≫ X.map _ from ?_)
  refine (X.map_comp _ _).symm.trans
    ((congrArg X.map (Quiver.Hom.unop_inj ?_)).trans (X.map_comp _ _))
  refine (Iso.inv_comp_eq (eqToIso (cons_directionFunctor_obj i k.unop b' a.unop))).2
    (Eq.trans ?_ (Category.assoc _ _ _))
  refine (Iso.eq_comp_inv (eqToIso (cons_directionFunctor_obj i k.unop b a.unop))).2
    (Eq.trans ?_ (cons_map_directionMap i θ (𝟙 k.unop) a.unop))
  exact congrArg (fun f ↦ (cons n).map f ≫ _)
    (Prod.ext rfl (congrArg (fun f ↦ NatTrans.app f a.unop) ((directionFunctors i).map_id _)).symm)

/-- Vanishing above a direction, of an index with a given value first. -/
theorem zeroAbove_cons_succ (b : SimplexCategory) (k : MultiSimplex n) :
    zeroAbove i.succ ((cons n).obj (b, k)) = (cons n).obj (b, zeroAbove i k) := by
  funext j
  cases j using Fin.cases with
  | zero => exact if_neg (Fin.not_lt_zero _)
  | succ j =>
    change ite (i.succ < j.succ) _ _ = ite (i < j) _ _
    simp only [Fin.succ_lt_succ_iff]
    rfl

/-- The collapse above a direction, of an index with a given value first. -/
theorem toZeroAbove_cons_succ (b : SimplexCategory) (k : MultiSimplex n) :
    toZeroAbove i.succ ((cons n).obj (b, k)) ≫ eqToHom (zeroAbove_cons_succ i b k) =
      ((Functor.curry.obj (cons n)).obj b).map (toZeroAbove i k) := by
  funext j
  change toZeroAbove i.succ _ j ≫ (eqToHom (zeroAbove_cons_succ i b k)) j = _
  rw [Functor.eqToHom_proj]
  cases j using Fin.cases with
  | zero =>
    refine (congrArg (fun f ↦ f ≫ eqToHom (funext_iff.1 (zeroAbove_cons_succ i b k) 0))
      (dif_neg (Fin.not_lt_zero i.succ))).trans ?_
    refine Eq.trans (eqToHom_trans _ _) ?_
    exact eqToHom_refl b rfl
  | succ j =>
    change dite (i.succ < j.succ) _ _ ≫ _ = dite (i < j) _ _
    by_cases h : i < j
    · refine ((congrArg (· ≫ _) (dif_pos (Fin.succ_lt_succ_iff.2 h))).trans ?_).trans
        (dif_pos h).symm
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))
    · refine ((congrArg (· ≫ _) (dif_neg (fun h' ↦ h (Fin.succ_lt_succ_iff.1 h')))).trans ?_).trans
        (dif_neg h).symm
      exact eqToHom_trans _ _

/-- The objects along a direction of a slice are those along the next direction. -/
theorem mem_directionObjects_slice_iff (b : SimplexCategory) (k : (MultiSimplex n)ᵒᵖ)
    {l : SimplexCategoryᵒᵖ} (s : ((directionVertices i (X.slice.obj (op b))).obj k).obj l) :
    s ∈ (directionObjects i (X.slice.obj (op b)) k).obj l ↔
      ((sliceVertices i X b).hom.app k).app l s ∈
        (directionObjects i.succ X (op ((cons n).obj (b, k.unop)))).obj l := by
  let K := (Functor.curry.obj (cons n)).obj b
  let k₀ : (MultiSimplex n)ᵒᵖ := op (zeroAbove i k.unop)
  let S := sliceVertices i X b
  let D := directionVertices i.succ X
  let w : op (K.obj k₀.unop) ⟶ op (zeroAbove i.succ (K.obj k.unop)) :=
    (eqToHom (zeroAbove_cons_succ i b k.unop)).op
  let w' : op (zeroAbove i.succ (K.obj k.unop)) ⟶ op (K.obj k₀.unop) :=
    (eqToHom (zeroAbove_cons_succ i b k.unop).symm).op
  have e : w ≫ (toZeroAbove i.succ (K.obj k.unop)).op = (K.map (toZeroAbove i k.unop)).op :=
    Quiver.Hom.unop_inj (toZeroAbove_cons_succ i b k.unop)
  have e' : (toZeroAbove i.succ (K.obj k.unop)).op = w' ≫ (K.map (toZeroAbove i k.unop)).op := by
    have hw : w' ≫ w = 𝟙 _ :=
      Quiver.Hom.unop_inj ((eqToHom_trans (zeroAbove_cons_succ i b k.unop)
        (zeroAbove_cons_succ i b k.unop).symm).trans (eqToHom_refl _ _))
    rw [← e, ← Category.assoc, hw, Category.id_comp]
  have nat : ∀ t, (S.hom.app k).app l
      (((directionVertices i (X.slice.obj (op b))).map (toZeroAbove i k.unop).op).app l t) =
        (D.map (K.map (toZeroAbove i k.unop)).op).app l ((S.hom.app k₀).app l t) := fun t ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (S.hom.naturality (toZeroAbove i k.unop).op) l) t
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(D.map w).app l ((S.hom.app k₀).app l t), SSet.core_le_preimage (D.map w) l
      (SSet.core_le_preimage (S.hom.app k₀) l ht), ?_⟩
    refine Eq.trans ?_ (nat t).symm
    rw [← e]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (D.map_comp w _) l) _).symm
  · rintro ⟨t, ht, hts⟩
    refine ⟨(S.inv.app k₀).app l ((D.map w').app l t), SSet.core_le_preimage (S.inv.app k₀) l
      (SSet.core_le_preimage (D.map w') l ht), ?_⟩
    have hinj : Function.Injective ((S.hom.app k).app l) :=
      ((isIso_iff_bijective _).1 (inferInstance : IsIso ((S.hom.app k).app l))).1
    refine hinj ((nat _).trans ?_)
    refine Eq.trans ?_ hts
    refine (congrArg ((D.map _).app l) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (S.inv_hom_id_app k₀) l) _)).trans ?_
    refine Eq.trans ?_ (congrArg (fun f ↦ (D.map f).app l t) e').symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (D.map_comp w' _) l) _).symm

end BraidedDualizability.BrTensModel
