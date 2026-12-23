import Canon.TensorCat.AdditiveSpherical.Statements
import Canon.Lemmas.TensorCat.NegligibleQuotient

/-!
# Proof of the theorem on the non-degenerate quotient of an additive spherical category

The tensor ideal is the negligible ideal `TensorIdeal.negligible`; in a spherical category its
members are the morphisms whose trace pairing with every morphism in the opposite direction
vanishes.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- **Barrett–Westbury, Theorem 2.9.**

Route: the proof of Barrett and Westbury. The ideal is `TensorIdeal.negligible`, whose members
have vanishing trace pairing by `TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero`;
that these morphisms form a tensor ideal is
`TensorIdeal.exists_forall_mem_iff_leftTrace_comp_eq_zero`. The quotient is additive spherical by
`IsAdditiveSpherical.negligible_quotient` (sphericality is `TensorIdeal.quotient_isSpherical`,
the endomorphisms of the unit are
`IsAdditiveSpherical.negligible_quotient_algebraMap_bijective`) and non-degenerate by
`IsAdditiveSpherical.negligible_quotient_isNonDegenerate`. Departures: stability under tensoring
uses partial traces, as in Etingof and Ostrik, Lemma 2.3, instead of multiplicativity of the
trace; the pivotal structure is not strict, so the left-duality pairings come from the pivotal
isomorphism, cyclicity of the trace from its naturality and the reduction of traces over tensor
products from its monoidality; that the unit object survives in the quotient is proved from the
invertibility of its dimension (`IsAdditiveSpherical.dim_tensorUnit_ne_zero`). -/
theorem exists_tensorIdeal_quotient_isNonDegenerate_proved (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsAdditiveSpherical k C] :
    ∃ J : TensorIdeal k C,
      (∀ (X Y : C) (f : X ⟶ Y),
        f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) ∧
      IsAdditiveSpherical k J.Quotient ∧ IsNonDegenerate J.Quotient :=
  ⟨TensorIdeal.negligible k C,
    fun _ _ f => TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f,
    IsAdditiveSpherical.negligible_quotient k C,
    IsAdditiveSpherical.negligible_quotient_isNonDegenerate k C⟩

end CategoryTheory
