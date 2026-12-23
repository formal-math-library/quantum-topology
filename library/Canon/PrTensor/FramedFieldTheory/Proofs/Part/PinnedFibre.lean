/-
Pinned edges over the marks of two objects.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedArrows
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathPins

/-!
# The pinned edges over the marks of two objects

An arrow between two objects is a pinned edge with the marks of the objects and nothing else: the
levels of cells are those of the space split in the first direction, and so are the pairs of ends.

* `BraidedDualizability.Reading.pinHom_app_injective`: arrows are told apart by pinned edges.
* `BraidedDualizability.Reading.exists_pinHom_eq`: every pinned edge with the marks of two objects
  is that of an arrow.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open BraidedDualizability.FramedPart

namespace BraidedDualizability.Reading

variable {n : ℕ} (X : NUpleSimplicialSpace.{v} (n + 2))

/-- The levels of cells are those of the space split in the first direction. -/
theorem isIso_cellsLevel_app (a b : SimplexCategoryᵒᵖ) : IsIso ((cellsLevel X a).app b) :=
  (((cellsPlace X).app a).app b).isIso_inv

/-- Pairs of levels of objects are the families over the vertices of an edge. -/
theorem isIso_endsBack_app (b : SimplexCategoryᵒᵖ) : IsIso ((endsBack X).app b) := by
  have hP : (cellsLevel X (op ⦋0⦌)).app b ≫ placeMap X (op ⦋0⦌) b = 𝟙 _ :=
    congrArg (fun t => (t.app (op ⦋0⦌)).app b) (cellsPlace X).inv_hom_id
  have h : (endsBack X).app b ≫ endsMap X b = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (vertexPower.lift_π (a := op ⦋1⦌) _ (0 : Fin 2))).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hP).trans (Category.comp_id _))))))).trans (Category.id_comp _).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (vertexPower.lift_π (a := op ⦋1⦌) _ (1 : Fin 2))).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hP).trans (Category.comp_id _))))))).trans (Category.id_comp _).symm
  obtain ⟨E, e₁, e₂⟩ := isIso_endsMap X b
  have eE : (endsBack X).app b = E := (Category.comp_id _).symm.trans
    ((congrArg ((endsBack X).app b ≫ ·) e₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ E) h).trans (Category.id_comp _))))
  exact ⟨endsMap X b, h, eE ▸ e₁⟩

variable {X} {x y : X.Obj} {b : SimplexCategoryᵒᵖ}

/-- The three components of a pinned arrow. -/
theorem pinHom_components :
    (pinHom X x y).app b ≫ hoPullback.fst _ _ =
        hoPullback.fst _ _ ≫ (cellsLevel X (op ⦋1⦌)).app b ∧
      (pinHom X x y).app b ≫ hoPullback.snd _ _ =
        hoPullback.snd _ _ ≫ (marksPoint X (a := 1) ![levelObject x, levelObject y]).app b ∧
      (pinHom X x y).app b ≫ hoPullback.path _ _ =
        hoPullback.path _ _ ≫ (ihom Δ[1]).map ((endsBack X).app b) :=
  ⟨hoPullback.map_fst _ _ _ (congrArg (fun t => t.app b) (ends_comp_endsBack X))
      (congrArg (fun t => t.app b) (objPoints_comp_endsBack X x y)),
    hoPullback.map_snd _ _ _ (congrArg (fun t => t.app b) (ends_comp_endsBack X))
      (congrArg (fun t => t.app b) (objPoints_comp_endsBack X x y)),
    hoPullback.map_path _ _ _ (congrArg (fun t => t.app b) (ends_comp_endsBack X))
      (congrArg (fun t => t.app b) (objPoints_comp_endsBack X x y))⟩

/-- Arrows are told apart by their pinned edges. -/
theorem pinHom_app_injective :
    Function.Injective (((pinHom X x y).app b).app (op ⦋0⦌)) := by
  have := isIso_cellsLevel_app X (op ⦋1⦌) b
  have := isIso_endsBack_app X b
  obtain ⟨k₁, -, k₃⟩ := pinHom_components (X := X) (x := x) (y := y) (b := b)
  intro w w' h
  have e : (SSet.const w : Δ[0] ⟶ _) ≫ (pinHom X x y).app b =
      SSet.const w' ≫ (pinHom X x y).app b :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const h).trans (SSet.const_comp _ _).symm)
  refine eq_of_const_eq (hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  · refine (cancel_mono ((cellsLevel X (op ⦋1⦌)).app b)).1 ?_
    exact ((Category.assoc _ _ _).trans (congrArg (SSet.const w ≫ ·) k₁.symm)).trans
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))).trans
        ((congrArg (SSet.const w' ≫ ·) k₁).trans (Category.assoc _ _ _).symm))
  · refine (cancel_mono ((ihom Δ[1]).map ((endsBack X).app b))).1 ?_
    exact ((Category.assoc _ _ _).trans (congrArg (SSet.const w ≫ ·) k₃.symm)).trans
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))).trans
        ((congrArg (SSet.const w' ≫ ·) k₃).trans (Category.assoc _ _ _).symm))

/-- **Every pinned edge with the marks of two objects is that of an arrow.** -/
theorem exists_pinHom_eq (e : (((pinned (X.cells 1)).obj (op ⦋1⦌)).obj b) _⦋0⦌)
    (he : (SSet.const e : Δ[0] ⟶ _) ≫ marksApp (op ⦋1⦌) b =
      (marksPoint X (a := 1) ![levelObject x, levelObject y]).app b) :
    ∃ w, ((pinHom X x y).app b).app (op ⦋0⦌) w = e := by
  have := isIso_cellsLevel_app X (op ⦋1⦌) b
  have := isIso_endsBack_app X b
  obtain ⟨k₁, k₂, k₃⟩ := pinHom_components (X := X) (x := x) (y := y) (b := b)
  let φ : Δ[0] ⟶ ((pinned (X.cells 1)).obj (op ⦋1⦌)).obj b := SSet.const e
  let c := (cellsLevel X (op ⦋1⦌)).app b
  let E := (endsBack X).app b
  let m := (marksPoint X (a := 1) ![levelObject x, levelObject y]).app b
  let f := (Functor.whiskerLeft (onePlace n).op
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))).app b
  let g := (Functor.whiskerLeft (onePlace n).op (lift (X.objPoint x) (X.objPoint y))).app b
  let f' := ((vertexLeg (X.cells 1)).app (op ⦋1⦌)).app b
  let g' := ((markLeg (X.cells 1)).app (op ⦋1⦌)).app b
  have h₁ : f ≫ E = c ≫ f' := congrArg (fun t => t.app b) (ends_comp_endsBack X)
  have h₂ : g ≫ E = m ≫ g' := congrArg (fun t => t.app b) (objPoints_comp_endsBack X x y)
  have hev : ∀ i, (φ ≫ hoPullback.path f' g' ≫ (ihom Δ[1]).map (inv E)) ≫ pathSpace.ev _ i =
      φ ≫ (hoPullback.path f' g' ≫ pathSpace.ev _ i) ≫ inv E := fun i =>
    (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (hoPullback.path f' g' ≫ ·) (pathSpace.map_ev _ _)).trans
        (Category.assoc _ _ _).symm)))
  have hw₀ : (φ ≫ hoPullback.fst f' g' ≫ inv c) ≫ f =
      (φ ≫ hoPullback.path f' g' ≫ (ihom Δ[1]).map (inv E)) ≫ pathSpace.ev _ 0 := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (hev 0).symm)
    refine congrArg (φ ≫ ·) ?_
    refine Eq.trans ?_ (congrArg (· ≫ inv E) (hoPullback.condition₀ f' g'))
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (hoPullback.fst f' g' ≫ ·) ?_
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact h₁
  have hw₁ : (𝟙 Δ[0] : Δ[0] ⟶ _) ≫ g =
      (φ ≫ hoPullback.path f' g' ≫ (ihom Δ[1]).map (inv E)) ≫ pathSpace.ev _ 1 := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (hev 1).symm)
    refine Eq.trans ?_ (congrArg (φ ≫ · ≫ inv E) (hoPullback.condition₁ f' g'))
    refine Eq.trans ?_ (congrArg (φ ≫ ·) (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (((congrArg (· ≫ g' ≫ inv E) he).symm).trans (Category.assoc _ _ _))
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact h₂
  let ψ := hoPullback.mk (φ ≫ hoPullback.fst f' g' ≫ inv c) (𝟙 Δ[0])
    (φ ≫ hoPullback.path f' g' ≫ (ihom Δ[1]).map (inv E)) hw₀ hw₁
  have hψ : ψ ≫ (pinHom X x y).app b = φ := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) k₁)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ c) (hoPullback.mk_fst _ _ _ hw₀ hw₁))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (hoPullback.fst f' g' ≫ ·) (IsIso.inv_hom_id c)).trans (Category.comp_id _))))
    · refine ((Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) k₂)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ m) (hoPullback.mk_snd _ _ _ hw₀ hw₁))).trans ?_
      exact (Category.id_comp _).trans he.symm
    · refine ((Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) k₃)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (ihom Δ[1]).map E) (hoPullback.mk_path _ _ _ hw₀ hw₁))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (hoPullback.path f' g' ≫ ·) (((ihom Δ[1]).map_comp _ _).symm.trans
          ((congrArg (ihom Δ[1]).map (IsIso.inv_hom_id E)).trans ((ihom Δ[1]).map_id _)))).trans
            (Category.comp_id _))))
  refine ⟨SSet.yonedaEquiv ψ, eq_of_const_eq ?_⟩
  exact (SSet.const_comp _ _).symm.trans
    ((congrArg (· ≫ (pinHom X x y).app b) (eq_const_yonedaEquiv ψ).symm).trans hψ)

end BraidedDualizability.Reading

end
