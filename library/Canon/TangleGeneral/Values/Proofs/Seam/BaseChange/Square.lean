import Canon.TangleGeneral.Descent.Proofs.MapSpaceCommute
import Canon.TangleGeneral.Values.Proofs.Seam.BaseChange.Vertices
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Base change of mapping spaces along the vertices of the first direction

A map of diagrams in two directions which is, at every index, the homotopy base change of its
restriction to the line is the same on mapping spaces: along a map of diagrams which is an
isomorphism on the line, the squares of restrictions are homotopy pullbacks.

## Main results

* `TangleGeneral.Values.exists_isPullback_linePowers`: replacement by a strict base change.
* `TangleGeneral.Values.isHomotopyPullback_precomp_of_line`: the squares of restrictions.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Y Z : Local.Diagram 2} {c : Y ⟶ Z}

/-- Evaluation at the second entry is left adjoint to the indices on the line. -/
def evalLineAdjunction : Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 1 ⊣ lineIndex where
  unit :=
    { app := fun K i ↦ match i with
        | 0 => SimplexCategory.isTerminalZero.from (K 0)
        | 1 => 𝟙 (K 1)
      naturality := fun K L f ↦ funext fun i ↦ by
        fin_cases i
        · exact SimplexCategory.isTerminalZero.hom_ext _ _
        · exact (Category.comp_id (f 1)).trans (Category.id_comp (f 1)).symm }
  counit := { app := fun b ↦ 𝟙 b }
  left_triangle_components K := Category.id_comp (𝟙 (K 1))
  right_triangle_components b := funext fun i ↦ by
    fin_cases i
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · exact Category.id_comp (𝟙 b)

/-- Restriction to the line preserves injective fibrations. -/
theorem isInjectiveFibration_lineRestriction {p : Y ⟶ Z} (hp : Canon.IsInjectiveFibration p) :
    Canon.IsInjectiveFibration (lineRestriction.map p) :=
  Canon.IsInjectiveFibration.map_of_adjunction (evalLineAdjunction.op.whiskerLeft SSet.{0}) hp

/-- Restriction along an isomorphism on the line is invertible on maps into powers of lines. -/
theorem isIso_precomp_linePowers {W W' : Local.Diagram 2} (i : W' ⟶ W)
    [IsIso (lineRestriction.map i)] (A : SimplicialObject SSet.{0}) :
    IsIso (mapSpace.precomp i (linePowers.obj A)) := by
  let e := mapSpace.precomp (lineRestriction.map i) A
  have : IsIso e := ⟨mapSpace.precomp (inv (lineRestriction.map i)) A,
    by rw [← mapSpace.precomp_comp, IsIso.inv_hom_id, mapSpace.precomp_id],
    by rw [← mapSpace.precomp_comp, IsIso.hom_inv_id, mapSpace.precomp_id]⟩
  have h : mapSpace.precomp i (linePowers.obj A) ≫
      (mapSpace.adjointIso lineAdjunction W' A).hom =
        (mapSpace.adjointIso lineAdjunction W A).hom ≫ e :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      lineAdjunction.homEquiv_naturality_left_symm _ φ
  rw [← Category.comp_id (mapSpace.precomp i _),
    ← (mapSpace.adjointIso lineAdjunction W' A).hom_inv_id, ← Category.assoc, h]
  infer_instance

/-- A map which is at every index the homotopy base change of its restriction to the line is,
up to a levelwise weak equivalence, the strict base change of an injective fibration of powers of
lines. -/
theorem exists_isPullback_linePowers (hY : Canon.IsInjectivelyFibrant Y)
    (hZ : Canon.IsInjectivelyFibrant Z)
    (hc : ∀ K, HigherCat.IsHomotopyPullback (c.app K) ((lineUnit.app Y).app K)
      ((lineUnit.app Z).app K) ((linePowers.map (lineRestriction.map c)).app K)) :
    ∃ (P : Local.Diagram 2) (A : SimplicialObject SSet.{0}) (q : A ⟶ lineRestriction.obj Z)
      (t : Y ⟶ P) (u : P ⟶ linePowers.obj A) (p : P ⟶ Z),
      t ≫ p = c ∧ Canon.IsLevelwiseWeakEquivalence t ∧ Canon.IsInjectivelyFibrant P ∧
        Canon.IsInjectiveFibration p ∧
          IsPullback p u (lineUnit.app Z) (linePowers.map q) := by
  obtain ⟨M, s, p, hsp, hs, hp⟩ := Canon.exists_injectiveFibration_factorization c hY hZ
  have hM := hp.isInjectivelyFibrant hZ
  have hq : Canon.IsInjectiveFibration (linePowers.map (lineRestriction.map p)) :=
    (isInjectiveFibration_lineRestriction hp).map_of_adjunction lineAdjunction
  let η : ∀ X : Local.Diagram 2, X ⟶ linePowers.obj (lineRestriction.obj X) := fun X ↦
    lineUnit.app X
  have hη : ∀ {X X' : Local.Diagram 2} (g : X ⟶ X'),
      g ≫ η X' = η X ≫ linePowers.map (lineRestriction.map g) := fun g ↦ lineUnit.naturality g
  have sq := IsPullback.of_hasPullback (η Z) (linePowers.map (lineRestriction.map p))
  have hfst := Canon.IsInjectiveFibration.of_isPullback sq.flip hq
  refine ⟨_, _, lineRestriction.map p, s ≫ pullback.lift p (η M) (hη p), _, _,
    by rw [Category.assoc, pullback.lift_fst, hsp], fun K ↦ ?_,
    hfst.isInjectivelyFibrant hZ, hfst, sq⟩
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2 ?_
  have hsK : HigherCat.IsWeakEquivalence (s.app K) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (hs K)
  rw [NatTrans.comp_app]
  refine hsK.comp ?_
  have := hY.kanComplex_obj K
  have := hZ.kanComplex_obj K
  have := hM.kanComplex_obj K
  let b := op (lineIndex.obj (K.unop 1))
  have := hY.kanComplex_obj b
  have := hM.kanComplex_obj b
  have := hZ.kanComplex_obj b
  have : SSet.KanComplex ((linePowers.obj (lineRestriction.obj Z)).obj K) :=
    HigherCat.kanComplex_vertexPower _ (Z.obj b)
  have : SSet.KanComplex ((linePowers.obj (lineRestriction.obj M)).obj K) :=
    HigherCat.kanComplex_vertexPower _ (M.obj b)
  have w : p.app K ≫ (η Z).app K = (η M).app K ≫
      (linePowers.map (lineRestriction.map p)).app K := NatTrans.congr_app (hη p) K
  have hMK : HigherCat.IsHomotopyPullback (p.app K) ((η M).app K) ((η Z).app K)
      ((linePowers.map (lineRestriction.map p)).app K) := by
    refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence hsK
      (HigherCat.isWeakEquivalence_id _)
      (β := (linePowers.map (lineRestriction.map s)).app K)
      (((HigherCat.Bridge.isWeakEquivalence_iff _).1 (hs b)).vertexPower_map _)
      (HigherCat.isWeakEquivalence_id _) ?_ ?_ ?_ ?_ (NatTrans.congr_app (hη c) K) w).1 (hc K)
    · rw [Category.comp_id, ← NatTrans.comp_app, hsp]
    · exact (NatTrans.congr_app (hη s) K).symm
    · rw [Category.comp_id, Category.id_comp]
    · rw [Category.comp_id, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, hsp]
  have := hq.fibration_app K
  have sqK : IsPullback ((pullback.fst (η Z) (linePowers.map (lineRestriction.map p))).app K)
      ((pullback.snd (η Z) (linePowers.map (lineRestriction.map p))).app K) ((η Z).app K)
      ((linePowers.map (lineRestriction.map p)).app K) := sq.map ((evaluation _ _).obj K)
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_hoPullback_lift_of_isPullback sqK.flip) ?_
  rw [HigherCat.hoPullback.comp_lift]
  convert (HigherCat.isHomotopyPullback_iff w).1 hMK using 1
  apply HigherCat.hoPullback.lift_congr
  · exact NatTrans.congr_app (pullback.lift_fst p (η M) (hη p)) K
  · exact NatTrans.congr_app (pullback.lift_snd p (η M) (hη p)) K

/-- Along a map which is at every index the homotopy base change of its restriction to the line,
the square of restrictions along a map of diagrams invertible on the line is a homotopy
pullback. -/
theorem isHomotopyPullback_precomp_of_line (hY : Canon.IsInjectivelyFibrant Y)
    (hZ : Canon.IsInjectivelyFibrant Z)
    (hc : ∀ K, HigherCat.IsHomotopyPullback (c.app K) ((lineUnit.app Y).app K)
      ((lineUnit.app Z).app K) ((linePowers.map (lineRestriction.map c)).app K))
    {W W' : Local.Diagram 2} (i : W' ⟶ W) [IsIso (lineRestriction.map i)] :
    HigherCat.IsHomotopyPullback (mapSpace.postcomp W c) (mapSpace.precomp i Y)
      (mapSpace.precomp i Z) (mapSpace.postcomp W' c) := by
  obtain ⟨P, A, q, t, u, p, htp, ht, hP, hp, sq⟩ := exists_isPullback_linePowers hY hZ hc
  have hG : ∀ B : SimplicialObject SSet.{0}, IsIso (mapSpace.precomp i (linePowers.obj B)) :=
    isIso_precomp_linePowers i
  have outer := (mapSpace.isPullback_postcomp sq W).of_iso (Iso.refl _) (Iso.refl _)
    (@asIso _ _ _ _ (mapSpace.precomp i (linePowers.obj A)) (hG _))
    (@asIso _ _ _ _ (mapSpace.precomp i (linePowers.obj (lineRestriction.obj Z))) (hG _))
    (fst' := mapSpace.postcomp W p) (snd' := mapSpace.precomp i P ≫ mapSpace.postcomp W' u)
    (f' := mapSpace.precomp i Z ≫ mapSpace.postcomp W' (lineUnit.app Z))
    (g' := mapSpace.postcomp W' (linePowers.map q))
    (by simp) (by simp [mapSpace_precomp_postcomp]) (by simp [mapSpace_precomp_postcomp])
    (by simp [mapSpace_precomp_postcomp])
  have sqP : IsPullback (mapSpace.postcomp W p) (mapSpace.precomp i P) (mapSpace.precomp i Z)
      (mapSpace.postcomp W' p) :=
    IsPullback.of_bot outer (mapSpace_precomp_postcomp i p).symm (mapSpace.isPullback_postcomp sq W')
  have := hp.fibration_postcomp W'
  have := mapSpace.kanComplex (X := W) hZ
  have := mapSpace.kanComplex (X := W') hZ
  have := mapSpace.kanComplex (X := W') hP
  have hsq := HigherCat.IsHomotopyPullback.of_isWeakEquivalence_lift _
    (HigherCat.isWeakEquivalence_hoPullback_lift_of_isPullback sqP.flip)
  have hpost : ∀ V : Local.Diagram 2, HigherCat.IsWeakEquivalence (mapSpace.postcomp V t) :=
    fun V ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (mapSpace.isWeakEquivalence_postcomp_of_levelwise ht hY hP V)
  refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence (hpost W)
    (HigherCat.isWeakEquivalence_id _) (hpost W') (HigherCat.isWeakEquivalence_id _)
    ?_ ?_ ?_ ?_ (mapSpace_precomp_postcomp i c).symm (mapSpace_precomp_postcomp i p).symm).2 hsq
  · rw [Category.comp_id, ← mapSpace.postcomp_comp, htp]
  · exact mapSpace_precomp_postcomp i t
  · rw [Category.comp_id, Category.id_comp]
  · rw [Category.comp_id, ← mapSpace.postcomp_comp, htp]

end TangleGeneral.Values
