import Canon.TangleGeneral.DimensionOne.Proofs.Halves.BoxTransport

/-!
# The fillers carried by a motion

Values on a cell times the edge whose part on the boundary is constant restrict to the fillers over
either end.  When those at the end are all the fillers there, so are those at the start.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_upper_of_motion`: the fillers are all of them.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {J : Type} [SmallCategory J] {Z A B : J ⥤ SSet.{0}} {i : A ⟶ B}

/-- **The fillers carried by a motion are all of them.**  The values `upper` on the start of a
motion with boundary `d` and those `box` on its end are together a weak equivalence. -/
theorem isWeakEquivalence_upper_of_motion (hZ : IsInjectivelyFibrant Z) [Mono i]
    {T : J ⥤ SSet.{0}} {L : SSet.{0}} (ω : L ⟶ mapSpace T Z)
    (μ : B ⋙ tensorRight Δ[1] ⟶ T) {d : (mapSpace (A ⋙ tensorRight Δ[1]) Z) _⦋0⦌}
    (hd : ω ≫ mapSpace.precomp (Functor.whiskerRight i (tensorRight Δ[1]) ≫ μ) Z = SSet.const d)
    {y₀ y₁ : (mapSpace A Z) _⦋0⦌}
    (hy₀ : (mapSpace.precomp (Local.insertAt A (SSet.stdSimplex.obj₀Equiv.symm 0)) Z).app _ d =
      y₀)
    (hy₁ : (mapSpace.precomp (Local.insertAt A (SSet.stdSimplex.obj₀Equiv.symm 1)) Z).app _ d =
      y₁)
    {upper : L ⟶ pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0]) y₀)}
    (hupper : upper ≫ pullback.fst _ _ = ω ≫ mapSpace.precomp
      (Local.insertAt B (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ μ) Z)
    {box : L ⟶ pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0]) y₁)}
    (hbox : box ≫ pullback.fst _ _ = ω ≫ mapSpace.precomp
      (Local.insertAt B (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ μ) Z)
    (h : Canon.IsWeakEquivalence box) : Canon.IsWeakEquivalence upper := by
  subst hy₀ hy₁
  let M : L ⟶ pullback (mapSpace.precomp (Functor.whiskerRight i (tensorRight Δ[1])) Z)
      (SSet.const (X := Δ[0]) d) :=
    pullback.lift (ω ≫ mapSpace.precomp μ Z) (SSet.stdSimplex.isTerminalObj₀.from L) (by
      rw [Category.assoc, ← Canon.mapSpace.precomp_comp, hd, SSet.comp_const])
  have h₀ : M ≫ fillersEnd i d 0 = upper := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hupper, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
      ← Canon.mapSpace.precomp_comp]
  have h₁ : M ≫ fillersEnd i d 1 = box := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hbox, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
      ← Canon.mapSpace.precomp_comp]
  have hM : Canon.IsWeakEquivalence M :=
    (Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_fillersEnd hZ d 1)).1 (h₁ ▸ h)
  exact h₀ ▸ hM.comp (isWeakEquivalence_fillersEnd hZ d 0)

end TangleGeneral.DimensionOne
