/-
Proof that the pivotal cover of a fusion category is a spherical fusion category, twice as large.
-/
import Canon.TensorCat.PivotalCover.Statements
import Canon.Lemmas.TensorCat.FourthDual
import Canon.Lemmas.TensorCat.PivotalCoverFusion

/-!
# Proof of the sphericity of the pivotal cover
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The pivotal cover of a fusion category is a fusion category of twice the global dimension,
a simple object has exactly two lifts to it, which differ by a sign, its canonical pivotal
structure is spherical, and every object of it has the same dimension as its dual.

Route: Etingof–Nikshych–Ostrik Proposition 5.14, in the form of EGNO Corollary 7.21.10, which
the book deduces from Corollary 7.21.8, the identity `Tr(φᘁ) = Tr(φ ∘ δ⁻¹)` for Radford's
isomorphism `δ`, itself resting on Theorem 7.21.7. Departure: the dimension of `(V, ψ)` in the
cover is computed in `C`, where it is the quantum trace of the dual of `ψ⁻¹`, and that of its
dual is the quantum trace of `ψ`; Corollary 7.21.8 is proved directly as
`TensorCat.loop_eq_quantumTrace`: the two functionals `f ↦ Tr f` and `f ↦ Tr'(fᘁᘁ ∘ g⁻¹)` on
morphisms `f : V ⟶ Vᘁᘁ` are cyclic (`TensorCat.quantumTrace_comp`,
`TensorCat.coevaluation_whiskerLeft_comp_evaluation`, naturality of `g`), they agree on simple
objects (`TensorCat.loop_eq_quantumTrace_of_simple`), hence on every object by a decomposition into
simple objects. The value of `g` at a simple object, Theorem 7.21.7, is
`TensorCat.canonicalFourthDual.FamilyOver.simple`: with Schur's lemma, the composite of the
isomorphism of quantum trace `1` and of the inverse of its dual is `aᘁᘁ ∘ a` for an isomorphism `a`
on which the two functionals agree. Such an `a` exists by `TensorCat.exists_iso_quantumTrace_eq`,
which rests on EGNO Propositions 4.8.1 and 4.8.4 as `TensorCat.nonempty_iso_rightDual_rightDual`
and `TensorCat.endScalar_quantumTrace_mul_ne_zero`. The conclusion for `ψ` with `ψᘁᘁ ∘ ψ = g` is
`TensorCat.quantumTrace_mate_inv_eq_of_comp_eq`. The canonical isomorphism `g` exists by
`TensorCat.nonempty_canonicalFourthDual` (Etingof–Nikshych–Ostrik Theorem 2.6). The
first and the third part are `TensorCat.PivotalCover.isFusion` and
`TensorCat.PivotalCover.globalDim_eq_two_mul`. Departure: the sources read them off the
description of the cover as the equivariantization of `C` under the action of `ℤ/2` by the
double dual, in which every simple object has exactly two lifts; here the functor that sends
`(V, ψ)` to `V` with the two-sided dual `Vᘁ`, whose second pairing is given by `ψ`, is a linear
monoidal equivalence (`TensorCat.PivotalCover.isTensorEquivalent_sphericalCover`) onto the
category `TensorCat.SphericalCover C` of the objects of `C` with a two-sided dual on which the
two traces agree, and that category is a fusion category whose simple objects are the simple
objects of `C`, each with its two structures, and whose global dimension is twice that of `C`
(`TensorCat.SphericalCover.isFusion`, `TensorCat.SphericalCover.exists_simple_signObj`,
`TensorCat.SphericalCover.globalDim_eq_two_mul`); this is where the characteristic is used. The
two isomorphisms over a simple object are `TensorCat.PivotalCover.exists_iso_comp_eq_iff`: one
exists by `TensorCat.exists_iso_comp_doubleMate_eq`, its negative is another, the two are
different in characteristic different from `2`, and there is no third by
`TensorCat.eq_or_eq_neg_of_comp_eq` (Schur's lemma). The left and the right trace of every
endomorphism of the cover agree by `TensorCat.PivotalCover.isSpherical`: for an object `(V, ψ)`
this is `TensorCat.isBalancedIso_iff_comp_doubleMate_eq`, the same trace identity applied to all
endomorphisms of `V` and not to the identity alone. The hypothesis on the global dimension is
not used: Etingof, Nikshych and Ostrik remark in *An analogue of Radford's S⁴ formula for finite
tensor categories* that the cover is spherical without it. -/
theorem PivotalCover.dim_dual_proved (k : Type w) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] (_hC : globalDim k C ≠ 0) :
    letI : PivotalCategoryB (PivotalCover k C).1 := (PivotalCover k C).2.2.2.2.2.2
    IsFusion k (PivotalCover k C).1 ∧
      (∀ (V : C) [Simple V], ∃ ψ ψ' : V ≅ ((Vᘁ : C)ᘁ : C), ψ'.hom = -ψ.hom ∧ ψ ≠ ψ' ∧
        ∀ φ : V ≅ ((Vᘁ : C)ᘁ : C),
          φ.hom ≫ (φ.homᘁ)ᘁ = (canonicalFourthDual k C V).hom ↔ φ = ψ ∨ φ = ψ') ∧
      globalDim k (PivotalCover k C).1 = 2 * globalDim k C ∧
      IsSpherical (PivotalCover k C).1 ∧
      ∀ X : (PivotalCover k C).1, PivotalCategoryB.dim (Xᘁ) = PivotalCategoryB.dim X := by
  refine ⟨PivotalCover.isFusion k h2, fun V _ => PivotalCover.exists_iso_comp_eq_iff k h2 V,
    PivotalCover.globalDim_eq_two_mul k h2, PivotalCover.isSpherical k, fun X => ?_⟩
  have h : ∀ Y : (PivotalCover k C).1, (PivotalCategoryB.dim Y).1 = quantumTraceB (Y.iso.invᘁ) :=
      fun Y => by
    rw [quantumTrace_mate_eq_loop]
    change η_ (Y.objᘁ : C) ((Y.objᘁ : C)ᘁ : C) ≫ (Y.objᘁ : C) ◁ (Y.iso.inv ≫ 𝟙 Y.obj) ≫
      ε_ Y.obj (Y.objᘁ : C) = _
    rw [Category.comp_id]
  have h' : (PivotalCategoryB.dim (Xᘁ)).1 = quantumTraceB X.iso.hom := by
    rw [h, ← quantumTrace_rightAdjointMate_rightAdjointMate X.iso.hom]
    rfl
  exact Subtype.ext (by
    rw [h', h]
    exact (quantumTrace_mate_inv_eq_of_comp_eq k (canonicalFourthDual.family k C).naturality
      (canonicalFourthDual.family k C).simple X.iso X.comp_eq).symm)

end TensorCat
