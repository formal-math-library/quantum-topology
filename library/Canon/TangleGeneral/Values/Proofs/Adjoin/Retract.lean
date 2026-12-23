import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.ToInvSpace
import Canon.HigherCat.NFold

/-!
# Retracts of complete `n`-fold Segal spaces

A retract of a complete `n`-fold Segal space is one.  So are the conditions in the single
directions, which is the form needed for targets that are complete in some directions only.

## Main results

* `TangleGeneral.Values.isSegalSpace_of_retract`,
  `TangleGeneral.Values.isCompleteSegalSpace_of_retract`
* `TangleGeneral.Values.isCompleteNFoldSegal_of_retract`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

namespace TangleGeneral.Values

/-- A retract of a Kan complex is a Kan complex. -/
theorem kanComplex_of_retract {A B : SSet.{u}} (h : Retract A B) [SSet.KanComplex B] :
    SSet.KanComplex A := by
  have hB : IsFibrant B := ‹_›
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  rw [isFibrant_iff, fibration_iff] at hB
  exact MorphismProperty.of_retract (P := J.rlp)
    { i := Arrow.homMk h.i (𝟙 _) (Limits.terminal.hom_ext _ _)
      r := Arrow.homMk h.r (𝟙 _) (Limits.terminal.hom_ext _ _)
      retract := by ext <;> simp } hB

/-- A retract of a homotopy pullback square of Kan complexes is a homotopy pullback square. -/
theorem isHomotopyPullback_of_retract {W X Y Z W' X' Y' Z' : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X'] [SSet.KanComplex Y']
    [SSet.KanComplex Z'] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} {a' : W' ⟶ X'}
    {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (w : a ≫ f = b ≫ g)
    (hW : Retract W W') (hX : Retract X X') (hY : Retract Y Y') (hZ : Retract Z Z')
    (hia : a ≫ hX.i = hW.i ≫ a') (hib : b ≫ hY.i = hW.i ≫ b')
    (hif : f ≫ hZ.i = hX.i ≫ f') (hig : g ≫ hZ.i = hY.i ≫ g')
    (hra : a' ≫ hX.r = hW.r ≫ a) (hrb : b' ≫ hY.r = hW.r ≫ b)
    (hrf : f' ≫ hZ.r = hX.r ≫ f) (hrg : g' ≫ hZ.r = hY.r ≫ g)
    (h : IsHomotopyPullback a' b' f' g') : IsHomotopyPullback a b f g := by
  refine .of_isWeakEquivalence_lift w (IsWeakEquivalence.of_retractArrow
    { i := Arrow.homMk hW.i (hoPullback.map hX.i hY.i hZ.i hif hig) ?_
      r := Arrow.homMk hW.r (hoPullback.map hX.r hY.r hZ.r hrf hrg) ?_
      retract := ?_ } h.isWeakEquivalence_lift)
  · exact (hoPullback.comp_lift h.w hW.i).trans ((hoPullback.lift_congr _ hia.symm hib.symm).trans
      (hoPullback.lift_map w _ _ _ hif hig).symm)
  · exact (hoPullback.comp_lift w hW.r).trans ((hoPullback.lift_congr _ hra.symm hrb.symm).trans
      (hoPullback.lift_map h.w _ _ _ hrf hrg).symm)
  · apply Arrow.hom_ext
    · exact hW.retract
    · change hoPullback.map _ _ _ hif hig ≫ hoPullback.map _ _ _ hrf hrg = 𝟙 _
      apply hoPullback.hom_ext <;> simp [← Functor.map_comp]

variable {X X' : SimplicialObject SSet.{u}}

/-- A retract of a Segal space is a Segal space. -/
theorem isSegalSpace_of_retract (h : Retract X X') (hX' : IsSegalSpace X') : IsSegalSpace X := by
  have hK : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌) := fun m => by
    have : SSet.KanComplex (((evaluation _ SSet.{u}).obj (op ⦋m⦌)).obj X') := hX'.1 m
    exact kanComplex_of_retract (h.map ((evaluation _ _).obj (op ⦋m⦌)))
  refine ⟨hK, fun m n => ?_⟩
  have : ∀ p : ℕ, SSet.KanComplex (((evaluation _ SSet.{u}).obj (op ⦋p⦌)).obj X') := hX'.1
  have hw : ∀ i : Fin 1,
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫
          SimplexCategory.subinterval (n := m + n) 0 m (by omega)).toOrderHom i =
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫
          SimplexCategory.subinterval (n := m + n) m n le_rfl).toOrderHom i := fun i => by
    ext; simp [SimplexCategory.subinterval]; change m = 0 + m; omega
  exact isHomotopyPullback_of_retract (by
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
      exact congrArg (fun t => X.map (Quiver.Hom.op t))
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hw))))
    (h.map ((evaluation _ _).obj _)) (h.map ((evaluation _ _).obj _))
    (h.map ((evaluation _ _).obj _)) (h.map ((evaluation _ _).obj _))
    (h.i.naturality _) (h.i.naturality _) (h.i.naturality _) (h.i.naturality _)
    (h.r.naturality _) (h.r.naturality _) (h.r.naturality _) (h.r.naturality _) (hX'.2 m n)

/-- A retract of a complete Segal space is a complete Segal space. -/
theorem isCompleteSegalSpace_of_retract (h : Retract X X') (hX' : IsCompleteSegalSpace X') :
    IsCompleteSegalSpace X := by
  refine ⟨isSegalSpace_of_retract h hX'.1, ?_⟩
  let s := SSet.Subcomplex.lift ((invSpace X).ι ≫ h.i.app (op ⦋1⦌))
    (range_le_invSpace (X := X') _ fun t => (isInvertible_of_mem_invSpace t.2).map h.i)
  let r := SSet.Subcomplex.lift ((invSpace X').ι ≫ h.r.app (op ⦋1⦌))
    (range_le_invSpace (X := X) _ fun t => (isInvertible_of_mem_invSpace t.2).map h.r)
  refine IsWeakEquivalence.of_retractArrow
    { i := Arrow.homMk (h.i.app (op ⦋0⦌)) s ?_
      r := Arrow.homMk (h.r.app (op ⦋0⦌)) r ?_
      retract := ?_ } hX'.2
  · change _ ≫ toInvSpace _ = toInvSpace _ ≫ s
    rw [← cancel_mono (invSpace X').ι]
    simp only [s, Category.assoc, SSet.Subcomplex.lift_ι, toInvSpace_ι]
    rw [reassoc_of% toInvSpace_ι X]
    exact (h.i.naturality _).symm
  · change _ ≫ toInvSpace _ = toInvSpace _ ≫ r
    rw [← cancel_mono (invSpace X).ι]
    simp only [r, Category.assoc, SSet.Subcomplex.lift_ι, toInvSpace_ι]
    rw [reassoc_of% toInvSpace_ι X']
    exact (h.r.naturality _).symm
  · apply Arrow.hom_ext
    · exact (h.map ((evaluation _ _).obj _)).retract
    · change s ≫ r = 𝟙 _
      rw [← cancel_mono (invSpace X).ι]
      simp only [s, r, Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc]
      rw [← NatTrans.comp_app, h.retract]
      simp

variable {n : ℕ} {A A' : NUpleSimplicialSpace.{u} n}

/-- A retract of an `n`-fold Segal space is an `n`-fold Segal space. -/
theorem isNFoldSegal_of_retract (h : Retract A A') (hA' : IsNFoldSegal A') : IsNFoldSegal A :=
  ⟨fun i k => isSegalSpace_of_retract
      (h.map ((Functor.whiskeringLeft _ _ _).obj (sliceFunctor i k).op)) (hA'.1 i k),
    fun i k l => IsWeakEquivalence.of_retractArrow
      { i := Arrow.homMk (h.i.app _) (h.i.app _) (h.i.naturality _).symm
        r := Arrow.homMk (h.r.app _) (h.r.app _) (h.r.naturality _).symm
        retract := by
          apply Arrow.hom_ext
          · exact (h.map ((evaluation _ _).obj _)).retract
          · exact (h.map ((evaluation _ _).obj _)).retract } (hA'.2 i k l)⟩

/-- A retract of an `n`-uple simplicial space complete in a direction is complete in it. -/
theorem satisfiesCSS_of_retract (h : Retract A A') {i : Fin n} (hA' : SatisfiesCSS A' i) :
    SatisfiesCSS A i := fun k => isCompleteSegalSpace_of_retract
  (h.map ((Functor.whiskeringLeft _ _ _).obj (sliceFunctor i (zeroAfter i k)).op)) (hA' k)

/-- A retract of a complete `n`-fold Segal space is a complete `n`-fold Segal space. -/
theorem isCompleteNFoldSegal_of_retract (h : Retract A A') (hA' : IsCompleteNFoldSegal A') :
    IsCompleteNFoldSegal A :=
  ⟨isNFoldSegal_of_retract h hA'.1,
    fun k => by
      have : SSet.KanComplex (((evaluation _ SSet.{u}).obj (op k)).obj A') := hA'.2.1 k
      exact kanComplex_of_retract (h.map ((evaluation _ _).obj (op k))),
    fun i => satisfiesCSS_of_retract h (hA'.2.2 i)⟩

end TangleGeneral.Values
