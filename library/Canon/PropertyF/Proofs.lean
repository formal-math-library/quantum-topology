/-
Finite braid group images of group-theoretical braided fusion categories: proof.
-/
import Canon.PropertyF.Statements
import Canon.Lemmas.PointedCenter.Dual

/-!
# Group-theoretical braided fusion categories have finite braid group images: proof

The proof of `PropertyF.hasFiniteBraidGroupImages_of_isGroupTheoretical`. The work is in
`Canon.Lemmas.PointedCenter` (the centre of a category built from a pointed fusion category),
`Canon.Lemmas.TensorCat.AlphaInduction` (the braided functor to the centre of a dual category)
and `Canon.Lemmas.BraidRep.Basic` (braid group images under braided functors).
-/

universe w v u

namespace PropertyF

open CategoryTheory MonoidalCategory

/-- Group-theoretical braided fusion categories over an algebraically closed field have finite
braid group images.

Route: the source gives no proof and refers to Etingof, Rowell and Witherspoon. Their argument:
a braided fusion category `C` embeds in its centre; centres of Morita equivalent fusion
categories are braided equivalent, so `C` embeds in the centre of a category of graded vector
spaces with twisted associativity, which is the category of modules over a twisted quantum
double of a finite group `G`; and on tensor powers of such modules the braid generators act, in
a suitable basis, by monomial matrices whose non-zero entries are roots of unity, hence through
a finite group.
Departure: the equivalence of centres is neither used nor proved. For the module category `M` of
the Morita equivalence, acting by an object of `C` is a module endofunctor of `M` through the
braiding, which gives a braided functor from `C` to the centre of the dual category
(`TensorCat.alphaInduction`, right exact by `TensorCat.preservesFiniteColimits_actionLeft`). It
is faithful because `C` is fusion and the dual category is not zero
(`TensorCat.faithful_of_isFusion`), and a faithful braided functor reflects finiteness of braid
group images (`BraidRep.finite_range_rep_of_map`). These steps are assembled in
`PointedCenter.hasFiniteBraidGroupImages_of_functor_center` and
`PointedCenter.hasFiniteBraidGroupImages_of_isMoritaEquivalent`.
Departure: no quasi-Hopf algebra and no category of graded vector spaces appears. The monomial
matrix argument is run directly in the centre of a linear monoidal category whose monoidal
opposite is equivalent to a pointed fusion category (`PointedCenter.finite_range_rep_center`,
`PointedCenter.finite_range_rep_center_of_functor_mop`): the invertible objects form a finite
group (`PointedCenter.exists_groupFamily_of_isPointed`), their associativity constraint is a
3-cocycle (`PointedCenter.GroupFamily.ω_cocycle`) that takes values in roots of unity after a
rescaling (`PointedCenter.GroupFamily.exists_rescale_torsion`), and the braid generators
permute, up to these roots of unity, a finite set of morphisms from invertible objects to the
tensor powers that detects their endomorphisms
(`PointedCenter.GroupFamily.finite_range_rep_of_mem`). -/
theorem hasFiniteBraidGroupImages_of_isGroupTheoretical_proved {k : Type w} [Field k]
    [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [TensorCat.IsFusion k C]
    (h : TensorCat.IsGroupTheoretical k C) : HasFiniteBraidGroupImages C := by
  obtain ⟨-, D, _, _, _, _, _, hP, hM⟩ := h
  exact PointedCenter.hasFiniteBraidGroupImages_of_isMoritaEquivalent hP hM

end PropertyF
