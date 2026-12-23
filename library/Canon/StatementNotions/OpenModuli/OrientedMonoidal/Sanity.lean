/-
Tests for disjoint union on categories of chains.
-/
import Canon.StatementNotions.OpenModuli.OrientedMonoidal

/-!
# Tests for disjoint union of chains

* Boundary types are united by concatenation, and the empty one is the unit.
* The union of two strips is a strip, and the symmetry is the strip that exchanges boundaries.
* The union of two families of points is the family of their unions.
* Two copies of a surface without open boundaries: the chain of odd degree cancels itself.
-/

noncomputable section

namespace StatementNotions.OpenModuli.OrientedMonoidalSanity

universe u

open CategoryTheory Simplicial OrientedSimplicialSet ChainFactorization ChainDGCategory
  DGSymmetricMonoidalCategory

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}
  {α α' β β' : OpenBoundary L}

/-- The union of objects. -/
theorem tensorObj_eq : tensorObj (R := K) (⟨α⟩ : S.ChainCategory K d) ⟨β⟩ = ⟨α.union β⟩ := rfl

/-- The unit. -/
theorem unit_eq : StrictUnitalDGSymmetricMonoidalCategory.unit (R := K) =
    (⟨OpenBoundary.empty L⟩ : S.ChainCategory K d) := rfl

/-- The chain of a surface, as a morphism. -/
def surface (K : Type u) [CommRing K] (d : ℤ) (x : (S.hom α β).simplices _⦋0⦌) :
    (⟨α⟩ : S.ChainCategory K d) ⟶ ⟨β⟩ := chain K d x

/-- The union of strips. -/
theorem tensorHom_strip (e : BoundaryIso α.1 α'.1) (f : BoundaryIso β.1 β'.1) :
    tensorHom (R := K) (surface K d (S.strip 0 e)) (surface K d (S.strip 0 f)) =
      surface K d (S.strip (α := α.union β) (β := α'.union β') 0 (e.union f)) :=
  S.union_stripChain e f

/-- The symmetry. -/
theorem braiding_hom_eq : (braiding (R := K) (⟨α⟩ : S.ChainCategory K d) ⟨β⟩).hom =
    surface K d (S.strip (α := α.union β) (β := β.union α) 0 (BoundaryIso.swap α.1 β.1)) := rfl

/-- The union of two surfaces. -/
theorem tensorHom_surface (x : (S.hom α α').simplices _⦋0⦌) (y : (S.hom β β').simplices _⦋0⦌) :
    tensorHom (R := K) (surface K d x) (surface K d y) =
      surface (α := α.union β) (β := α'.union β') K d ((S.union α α' β β').toFun 0 x y) := by
  refine ((S.union α α' β β').cross_chain x y).trans ?_
  rw [OrientedPairing.shuffle, Nat.cast_zero, mul_zero, Int.negOnePow_zero, Units.val_one,
    Int.cast_one, one_smul, Nat.zero_add, Finset.powersetCard_zero, Finset.sum_singleton,
    show EilenbergZilber.EZ.sgn 0 ∅ = 1 from rfl, Int.cast_one, one_smul, OrientedPairing.term,
    Subsingleton.elim (EilenbergZilber.gop 0 0 _ _) (𝟙 _),
    Subsingleton.elim (EilenbergZilber.gop 0 0 _ _) (𝟙 _)]
  simp [surface]

/-- Two copies of a surface without open boundaries whose line has odd degree: exchanging them
changes the sign in odd powers of the lines. -/
theorem tensorHom_self [Invertible (2 : K)] (hd : Odd d)
    (x : (S.hom (OpenBoundary.empty L) (OpenBoundary.empty L)).simplices _⦋0⦌)
    (hx : Odd ((S.hom _ _).degree x)) :
    tensorHom (R := K) (surface K d x) (surface K d x) = 0 := by
  have h := S.union_swap 0 x x
  have e : BoundaryIso.swap (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 =
      BoundaryIso.refl ((OpenBoundary.empty L).union (OpenBoundary.empty L)).1 :=
    BoundaryIso.ext_apply (fun c => c.elim0) fun o => o.elim0
  rw [e, S.strip_comp, S.comp_strip, turn, if_neg (Int.not_even_iff_odd.2 (hx.mul hx))] at h
  have h1 : surface K d _ = -surface K d _ := (congrArg (chain K d) h).trans
    ((chain_reverse _).trans (by
      rw [Int.negOnePow_odd d hd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_smul]
      rfl))
  rw [tensorHom_surface]
  have h2 : (2 : K) • surface (α := (OpenBoundary.empty L).union (OpenBoundary.empty L))
      (β := (OpenBoundary.empty L).union (OpenBoundary.empty L)) K d
        ((S.union _ _ _ _).toFun 0 x x) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h1
  have h3 := congrArg (fun x => (⅟2 : K) • x) h2
  rw [smul_smul, invOf_mul_self, one_smul, smul_zero] at h3
  exact h3

end StatementNotions.OpenModuli.OrientedMonoidalSanity

end
