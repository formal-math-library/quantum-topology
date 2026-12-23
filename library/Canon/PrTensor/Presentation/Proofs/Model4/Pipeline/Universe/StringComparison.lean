import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CategoricalSquare
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.DiagramSegal
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Strings on several points

In a diagram of categories of strings the strings of length `1` on `m` points are, over their
ends, families of those on one point; every family of diagrams comes from one on all the points;
and over no point there is a single string of each length up to a unique isomorphism.
-/

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace TensorMoritaDiagram

variable {P : TensorMoritaDiagram}

variable (P) in
/-- Restrictions in different directions commute. -/
theorem restrB_restrGamma {m m' a b b' : ℕ} (f : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    P.restrB m a g ⋙ P.restrGamma f a b' = P.restrGamma f a b ⋙ P.restrB m' a g := by
  refine congrArg Cat.Hom.toFunctor ((P.map_comp _ _).symm.trans ((congrArg P.map ?_).trans
    (P.map_comp _ _)))
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact (Category.id_comp f).trans (Category.comp_id f).symm
  · exact (Category.comp_id g.op).trans (Category.id_comp g.op).symm

/-- Diagrams of length `0` have at most one morphism between two. -/
theorem IsStringDiagram.isThin (h : P.IsStringDiagram) (m a : ℕ) :
    Quiver.IsThin (P.cat m a 0) :=
  (h.isStringColumn (SegalGamma.mk m) (op ⦋a⦌)).isThin

/-- All morphisms of diagrams of length `0` are invertible. -/
theorem IsStringDiagram.isGroupoid_zero (h : P.IsStringDiagram) (m a : ℕ) :
    IsGroupoid (P.cat m a 0) :=
  (h.isStringColumn (SegalGamma.mk m) (op ⦋a⦌)).isGroupoid

/-- Strings of length `1` with a morphism between them have isomorphic ends. -/
theorem IsStringDiagram.sameEnds (h : P.IsStringDiagram) {m a : ℕ} {f g : P.cat m a 1}
    (u : f ⟶ g) : P.SameEnds f g := fun i ↦ by
  have := h.isGroupoid_zero m a
  exact ⟨@asIso _ _ _ _ _ (IsGroupoid.all_isIso ((P.restrB m a (SimplexCategory.δ i)).map u))⟩

section Tuples

variable (P) (m a : ℕ)

/-- The two ends of strings of length `1`. -/
abbrev endsFunctor : P.cat m a 1 ⥤ ∀ _ : Fin 2, P.cat m a 0 :=
  Functor.pi' fun i ↦ P.restrB m a (SimplexCategory.δ i)

/-- The restrictions to all the points. -/
abbrev pointsFunctor (b : ℕ) : P.cat m a b ⥤ ∀ _ : Fin m, P.cat 1 a b :=
  Functor.pi' fun j ↦ P.restrPoint j a b

/-- The restrictions of ends to all the points. -/
abbrev endsPointsFunctor : (∀ _ : Fin 2, P.cat m a 0) ⥤ ∀ _ : Fin 2 × Fin m, P.cat 1 a 0 :=
  Functor.pi' fun q ↦ Pi.eval _ q.1 ⋙ P.restrPoint q.2 a 0

/-- The ends of a family of strings of length `1`. -/
abbrev pointsEndsFunctor : (∀ _ : Fin m, P.cat 1 a 1) ⥤ ∀ _ : Fin 2 × Fin m, P.cat 1 a 0 :=
  Functor.pi' fun q ↦ Pi.eval _ q.2 ⋙ P.restrB 1 a (SimplexCategory.δ q.1)

theorem endsFunctor_endsPointsFunctor :
    P.endsFunctor m a ⋙ P.endsPointsFunctor m a =
      P.pointsFunctor m a 1 ⋙ P.pointsEndsFunctor m a :=
  Functor.pi_ext _ _ fun q ↦
    P.restrB_restrGamma (SegalGamma.proj m q.2) (SimplexCategory.δ q.1)

variable {P m a}

/-- Over their ends, strings of length `1` on all points are families of those on each. -/
theorem IsSegalDiagram.isCategoricalPullback_tuple (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) :
    IsCategoricalPullback (P.endsFunctor m a) (P.pointsFunctor m a 1) (P.endsPointsFunctor m a)
      (P.pointsEndsFunctor m a) (P.endsFunctor_endsPointsFunctor m a) where
  hom_ext u _ _ hq := (hs.tuple_hom_bijective (h.sameEnds u)).1 hq
  exists_hom f g u v _ := by
    have := h.isThin m a
    have := h.isGroupoid_zero m a
    have hfg : P.SameEnds f g := fun i ↦ ⟨@asIso _ _ _ _ _ (IsGroupoid.all_isIso (u i))⟩
    obtain ⟨w, hw⟩ := (hs.tuple_hom_bijective hfg).2 v
    exact ⟨w, funext fun i ↦ Subsingleton.elim _ _, hw⟩
  exists_obj z s e := by
    obtain ⟨f, hz, hj⟩ := hs.exists_tuple_edge z s fun i j ↦
      ⟨((Pi.eval _ (j, i)).mapIso e).symm⟩
    refine ⟨f, Pi.isoMk fun j ↦ (hz j).some, Pi.isoMk fun i ↦ (hj i).some,
      funext fun _ ↦ ?_⟩
    exact (h.isThin 1 a _ _).allEq _ _

end Tuples

section LevelZero

variable (hs : P.IsSegalDiagram)

include hs

/-- There is a diagram over no point. -/
theorem IsSegalDiagram.nonempty_zero (a : ℕ) : Nonempty (P.cat 0 a 0) :=
  ⟨(hs.exists_tuple (m := 0) (a := a) Fin.elim0).choose⟩

/-- There is a string of length `1` over no point. -/
theorem IsSegalDiagram.nonempty_zero_one (a : ℕ) : Nonempty (P.cat 0 a 1) :=
  ⟨(hs.exists_tuple_edge (m := 0) (a := a) (fun _ ↦ (hs.nonempty_zero a).some) Fin.elim0
    fun i ↦ i.elim0).choose⟩

/-- Over no point any two strings of length `1` have the same ends. -/
theorem IsSegalDiagram.sameEnds_zero {a : ℕ} (f g : P.cat 0 a 1) : P.SameEnds f g :=
  fun _ ↦ hs.nonempty_iso_zero _ _

/-- Over no point there is a morphism between any two strings of length `1`. -/
theorem IsSegalDiagram.nonempty_hom_zero {a : ℕ} (f g : P.cat 0 a 1) : Nonempty (f ⟶ g) :=
  ⟨((hs.tuple_hom_bijective (hs.sameEnds_zero f g)).2 fun i ↦ i.elim0).choose⟩

/-- Over no point there is at most one morphism between two strings of length `1`. -/
theorem IsSegalDiagram.isThin_zero_one (a : ℕ) : Quiver.IsThin (P.cat 0 a 1) := fun f g ↦
  ⟨fun _ _ ↦ (hs.tuple_hom_bijective (hs.sameEnds_zero f g)).1 (funext fun i ↦ i.elim0)⟩

end LevelZero

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
