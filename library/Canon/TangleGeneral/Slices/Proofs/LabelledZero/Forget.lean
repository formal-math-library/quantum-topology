import Canon.TangleGeneral.Slices.Proofs.LabelledZero.ToColoured

/-!
# Forgetting the intervals of labelled tangles of dimension zero

A labelled tangle of dimension zero is a coloured spread configuration with intervals that fit
it.  The fitting intervals form a convex set with a canonical point, so forgetting them is a
homotopy equivalence at each multi-index.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_toColouredSpreadHom`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat HigherBord HigherTangle
  HigherCat
open TangleGeneral.Labels (LabelledSimplex)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionZero

variable {P : Type} [TopologicalSpace P] {k l : ℕ} {K : Fin (k + 0) → SimplexCategory}
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}

/-- The intervals of a labelled tangle fit its coloured configuration. -/
theorem fits_toColouredSpread (σ : LabelledSimplex a (fun i ↦ (K i).len) l) :
    (toColouredSpread σ).uncolour.Fits σ.I := by
  rw [uncolour_toColouredSpread]
  exact fun _ hb i s ↦ between_of_mem_toSpread hb i s

variable (a K)

/-- A coloured spread configuration with its canonical intervals as a labelled tangle. -/
def colouredFit : colouredSpread P K ⟶ (Labels.Labelled a).obj (op K) where
  app _ := TypeCat.ofHom fun τ ↦
    ofColouredSpread a τ.uncolour.intervals τ τ.uncolour.fits_intervals
  naturality L L' f := by
    ext τ : 3
    refine eq_of_toColouredSpread_eq (funext fun i ↦ ?_) ?_
    · exact (congrArg (fun S : Spread K _ ↦ S.intervals i)
        (ColouredSpread.uncolour_spatial f.unop.toOrderHom τ)).trans
          (Spread.intervals_spatial τ.uncolour f.unop.toOrderHom i)
    · exact (toColouredSpread_ofColouredSpread _ _ _).trans ((toColouredSpread_spatial
        (ofColouredSpread a τ.uncolour.intervals τ τ.uncolour.fits_intervals)
          f.unop.toOrderHom).trans (congrArg (ColouredSpread.spatial f.unop.toOrderHom)
            (toColouredSpread_ofColouredSpread _ _ _))).symm

/-- The straight path from the canonical intervals to given fitting ones. -/
def colouredFitHomotopy : SSet.Homotopy (toColouredSpreadHom a K ≫ colouredFit K a)
    (𝟙 ((Labels.Labelled a).obj (op K))) where
  h :=
    { app := fun L => TypeCat.ofHom fun p ↦
        ofColouredSpread a
          (fun i ↦ IntSimplex.conv
            (fun j ↦ (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))
            ((toColouredSpread p.1).uncolour.intervals i) (p.1.I i))
          (toColouredSpread p.1)
          ((toColouredSpread p.1).uncolour.fits_intervals.conv (fits_toColouredSpread p.1) _)
      naturality := fun L L' f => by
        ext p : 3
        refine eq_of_toColouredSpread_eq (funext fun i ↦ ?_) ?_
        · refine Eq.trans ?_ (IntSimplex.conv_spatial f.unop.toOrderHom _ _ _).symm
          refine congrArg (fun I ↦ IntSimplex.conv _ I _) ?_
          exact (congrArg (fun S : Spread K _ ↦ S.intervals i)
            ((congrArg ColouredSpread.uncolour (toColouredSpread_spatial p.1
              f.unop.toOrderHom)).trans
                (ColouredSpread.uncolour_spatial f.unop.toOrderHom _))).trans
                (Spread.intervals_spatial _ f.unop.toOrderHom i)
        · exact (toColouredSpread_ofColouredSpread _ _ _).trans
            ((toColouredSpread_spatial p.1 f.unop.toOrderHom).trans
              ((toColouredSpread_spatial (ofColouredSpread a _ (toColouredSpread p.1) _)
                f.unop.toOrderHom).trans (congrArg (ColouredSpread.spatial f.unop.toOrderHom)
                  (toColouredSpread_ofColouredSpread _ _ _))).symm) }
  h₀ := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ => ?_
    refine eq_of_toColouredSpread_eq (funext fun i ↦ ?_) ?_
    · exact IntSimplex.conv_eq_left (c := fun j =>
        (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L σ).2).toOrderHom j : ℕ) : ℝ))
        (fun j => Nat.cast_zero) _ _
    · exact (toColouredSpread_ofColouredSpread _ _ _).trans
        (toColouredSpread_ofColouredSpread _ _ _).symm
  h₁ := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ => ?_
    refine eq_of_toColouredSpread_eq (funext fun i ↦ ?_) ?_
    · exact IntSimplex.conv_eq_right (c := fun j =>
        (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L σ).2).toOrderHom j : ℕ) : ℝ))
        (fun j => Nat.cast_one) _ _
    · exact toColouredSpread_ofColouredSpread _ _ _
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **Forgetting the intervals of labelled tangles of dimension zero is a weak equivalence.** -/
theorem isWeakEquivalence_toColouredSpreadHom :
    IsWeakEquivalence (toColouredSpreadHom a K) := by
  refine isWeakEquivalence_of_homotopyInverse _ (colouredFit K a)
    (HomotopyClass.mk_eq_of_homotopy (colouredFitHomotopy K a)) (congrArg HomotopyClass.mk ?_)
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun τ =>
    toColouredSpread_ofColouredSpread _ τ _

end TangleGeneral.DimensionZero
