/-
Tests for centered balanced functors.
-/
import Canon.PrTensor.CenteredComposite.Sanity
import Canon.Published3.Category.CenteredBalanced

/-!
# Centered balanced functors, tested

* The universal functor is centered exactly when its target is the composite of the two centered
  bimodule categories.
* The actions of the two central algebras on a centered bimodule category are centered.
* The tensor product of representations of a commutative group is not centered when the centered
  structure of its target is changed by an element of the group.
-/

namespace Published3.CenteredBalancedSanity

universe u

open CategoryTheory PrTensor

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}

/-- The universal functor `(m, n) ↦ m ⊠ n` is centered exactly when its target is the composite of
the centered bimodule categories `M` and `N`. -/
theorem isCenteredBalanced_iff {M : CenteredBimod C D} {N : CenteredBimod D E}
    {Q : CenteredBimod C E} (c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB Q.toBimodCatB) :
    IsCenteredBalanced M N Q c.functor c.bimoduleStructure ↔
      ∃ d : CenteredBimod.Composite M N Q, d.toComposite = c := by
  constructor
  · exact fun h => ⟨CenteredBimod.Composite.ofCenteringEq c h, rfl⟩
  · rintro ⟨d, rfl⟩
    exact d.centering_eq

/-- The left action `C × M → M` is centered. -/
theorem isCenteredBalanced_leftAction (M : CenteredBimod C D) :
    IsCenteredBalanced (CenteredBimod.regular C) M M
      (BimodCatB.Composite.ofLeftAction M.toBimodCatB).functor
      (BimodCatB.Composite.ofLeftAction M.toBimodCatB).bimoduleStructure :=
  (isCenteredBalanced_iff _).2 (CenteredBimod.exists_composite_regular_left M)

/-- The right action `M × D → M` is centered. -/
theorem isCenteredBalanced_rightAction (M : CenteredBimod C D) :
    IsCenteredBalanced M (CenteredBimod.regular D) M
      (BimodCatB.Composite.ofRightAction M.toBimodCatB).functor
      (BimodCatB.Composite.ofRightAction M.toBimodCatB).bimoduleStructure :=
  (isCenteredBalanced_iff _).2 (CenteredBimod.exists_composite_regular_right M)

/-- For the representations of a commutative group the tensor product is not centered when the
half-braidings in its target are changed by the action of an element `g ≠ 1`. -/
theorem not_isCenteredBalanced_twist (k : Type u) [Field k] {G : Type} [CommGroup G] {g : G}
    (hg : g ≠ 1) :
    let C := PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)
    letI := PrTensorLemmas.isMonoidal_centralAut k g
    ¬ IsCenteredBalanced (CenteredBimod.regular C) (CenteredBimod.regular C)
      ((CenteredBimod.regular C).twist (PrTensorLemmas.centralAut k g))
      (BimodCatB.Composite.ofLeftAction (BimodCatB.regular C.toTensCat)).functor
      (BimodCatB.Composite.ofLeftAction (BimodCatB.regular C.toTensCat)).bimoduleStructure := by
  intro C h
  have := PrTensorLemmas.isMonoidal_centralAut k g
  exact CenteredBimod.not_exists_composite_regular_twist_centralAut k hg
    ((isCenteredBalanced_iff (Q := (CenteredBimod.regular C).twist
      (PrTensorLemmas.centralAut k g)) _).1 h)

end Published3.CenteredBalancedSanity
