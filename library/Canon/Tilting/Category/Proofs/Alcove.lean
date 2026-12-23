/-
Proof of Andersen's criterion for the quantum dimension of indecomposable tilting modules.
-/
import Canon.Tilting.Category.Statements
import Canon.Lemmas.RootSystem.AlcoveOrigin
import Canon.Lemmas.Tilting.General.Existence
import Canon.Lemmas.Tilting.Ribbon.Braided
import Canon.Lemmas.Tilting.Spine.Criterion

/-!
# Andersen's criterion for the quantum dimension of indecomposable tilting modules: the proof

The statement `Tilting.dim_ne_zero_iff_mem_alcove` is the case of an order prime to the lacing
number of `Tilting.dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove`, which holds in both cases
of the Weyl alcove as soon as the alcove contains the weight `0`
(`QuantumGroup.CartanDatum.IsSimple.zero_mem_alcove_of_coprime`), together with the existence
of the indecomposable tilting modules
(`Tilting.exists_isIndecomposableTilting_of_isDominant_of_isFiniteType`) and the closure of the
tilting modules under tensor products and duals.

* In the alcove the indecomposable tilting module is the Weyl module, which is simple there by
  the linkage principle, and its dimension is the quotient of Weyl's products at `x + ρ` and at
  `ρ`, which do not vanish (`Tilting.dim_ne_zero_of_mem_alcove`).
* Outside the alcove the identity of the module is negligible
  (`Tilting.id_mem_negligible_of_not_mem_alcove`): Weyl's product vanishes on the walls, and a
  module whose highest weight lies on no wall is a direct summand of a tensor product with a
  module whose highest weight lies on a wall.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I)

attribute [local instance 2000] CategoryTheory.CategoryStruct.toQuiver

/-- **Andersen's criterion for the quantum dimension of indecomposable tilting modules.** Let
`C` be the Cartan datum of a simple Lie algebra, `ζ` a complex root of unity and `ℓ` the order of
`ζ ^ 2`, with `ℓ` at least the Coxeter number and prime to the lacing number.  Then the tilting
modules of the restricted quantum group at `ζ` form a pivotal monoidal category; for every
dominant weight `x` there is an indecomposable tilting module of highest weight `x`; its
dimension is not zero exactly when `x` lies in the Weyl alcove at `ℓ`; and when `x` lies
outside the alcove, the identity of the module is a negligible morphism and every endomorphism
of the module has left and right trace zero.

Route: the proof is not Andersen's own but that of Sawin's paper on quantum groups at roots of
unity, the source below. In the alcove the claim is Lemma 9 (a) there, applied to the Weyl
module; outside it is Theorem 2, whose proof rests on Lemmas 7 to 11. Both are proved for the
two cases of the Weyl alcove at once, under the hypothesis that the alcove contains `0`
(`Tilting.dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove`), which holds here by
`QuantumGroup.CartanDatum.IsSimple.zero_mem_alcove_of_coprime`; that `ζ` has finite order
follows from the bound by the Coxeter number and is not used otherwise. The source takes from
its Corollary 5 that every dominant weight is the highest weight of an indecomposable tilting
module, unique by its Proposition 4; the uniqueness is
`Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType`. Departure: the existence,
which the source leaves implicit, is
`Tilting.exists_isIndecomposableTilting_of_isDominant_of_isFiniteType`, by Ringel's
construction (`Tilting.exists_isTilting_greatest_of_isFiniteType`) with Donkin's criterion for
Weyl filtrations (`Tilting.hasWeylFiltration_of_forall_extensionsSplit`). The tilting modules
are closed under tensor products (Corollary 4, which rests on Corollary 3) by
`Tilting.isMonoidal_isTilting_of_isFiniteType`
and under duals by `Tilting.isTilting_rightDual`, and their pivotal structure is spherical
(`Tilting.isSpherical_isTilting`). Departure: Corollary 3 is not drawn from Proposition 3 of
the source; the Weyl filtration of a tensor product of two Weyl modules,
`Tilting.hasWeylFiltration_tensorModule_weylModule_of_isFiniteType`, is proved with
Kashiwara's global bases. Lemma 7, an indecomposable tilting module is negligible
exactly when its dimension is zero, is `Tilting.id_mem_negligible_iff_dim_eq_zero`; Lemma 8,
on the direct summands of a tensor product with a negligible module, is
`Tilting.id_mem_negligible_of_iso_prod`. Lemma 9 (a): Weyl's formula (2), for the trace of
`K_{-2ρ}` on a module whose character is a sum of Weyl characters, is
`Tilting.trace_K_neg_twoRho_mul_qWeylProduct_of_character_eq_sum`; Weyl's product vanishes
exactly on the walls (`QuantumGroup.CartanDatum.qWeylProduct_ne_zero_iff`), none of which
meets the alcove (`QuantumGroup.CartanDatum.qWeylProduct_add_rho_ne_zero_of_mem_alcove`), and
it is alternating under the linkage relation
(`QuantumGroup.CartanDatum.qWeylProduct_apply_add_toWeight`). The linkage principle,
Corollary 6, enters in two forms: the Weyl factors of an indecomposable tilting module are
linked to its highest weight
(`Tilting.hasFiltration_weylModule_isLinkedAt_of_isIndecomposableTilting`), and the Weyl module
of a weight of the alcove is simple (`Tilting.eq_bot_or_eq_top_of_mem_alcove`), hence tilting
(`Tilting.isTilting_weylModule_of_isSimple`). This gives the dimension in the alcove
(`Tilting.dim_ne_zero_of_mem_alcove`) and Lemma 9 (b), the modules whose highest weight lies
on a wall (`Tilting.id_mem_negligible_of_qWeylProduct_eq_zero`). Lemma 10 (a) is
`Tilting.exists_iso_prod_of_weylMultiplicity_character_ne_zero`; in place of Lemma 10 (b) the
Weyl factors of a tensor product are read off the characters
(`Tilting.exists_tensorMultiplicity_ne_zero_of_weylMultiplicity_character_tensorObj_ne_zero`),
with the classical Racah formula in the form
`QuantumGroup.CartanDatum.IsFiniteType.tensorMultiplicity_eq_one_of_apply_eq_sub`. Lemma 11 is
`Tilting.exists_iso_prod_tensorObj_of_stronglyLinkedAt`. Departure: `γ` is any dominant weight,
not a weight of the alcove as in the source; the proof of Theorem 2 needs this, since the
difference of two weights of a closed alcove need not be conjugate to a weight of the alcove.
For such `γ` the source's proof of Lemma 11 does not apply: it passes from `μ' > λ + σ(γ)` to
`λ' ≥ λ` for the highest weights `λ'` of the Weyl factors of the module of `λ`, of which the
linkage principle says only that they are linked to `λ` and below it, and in type `C₃` at
`ℓ = 7`, with `γ` outside the alcove, there are such `λ' < λ` and `μ' > λ + σ(γ)` with
`μ' - λ'` conjugate to `γ`. Here the Weyl factors are shown to be strongly linked to the
highest weight (`QuantumGroup.CartanDatum.StronglyLinkedAt`: reached by reflections in walls,
none going up), a property that Lemma 11 takes as a hypothesis for the module of `λ` and
yields for that of `λ + σ(γ)`; its geometric half is
`QuantumGroup.CartanDatum.IsSimple.stronglyLinkedAt_of_scaledWeightForm_le`, over the
comparison of distances in a closed alcove
(`QuantumGroup.CartanDatum.IsSimple.eq_or_eq_wallReflection_of_scaledWeightForm_le`). The proof of
Theorem 2, the induction over the alcoves, is `Tilting.stronglyLinkedAt_of_isRegularAt` and
`Tilting.exists_iso_prod_tensorObj_of_not_mem_alcove`: a regular dominant weight outside the
alcove lies above a wall of its alcove that carries a dominant weight on no other wall
(`QuantumGroup.CartanDatum.IsSimple.exists_isWallAt_of_not_mem_alcove`), for which the upper
wall of the alcove must carry a dominant weight
(`QuantumGroup.CartanDatum.IsSimple.exists_isDominant_upperWall_or_E₈_of_zero_mem_alcove`).
Departure: the source finds that weight from a fundamental weight whose pairing with the
coroot of the highest root is `1`; type `E₈` has none, and for `E₈` at `ℓ = 30` the upper
wall carries no dominant weight. That case is proved separately
(`Tilting.id_mem_negligible_of_cartan_eq_E₈`): the alcove is `{0}`; three fundamental weights
lie on walls; the module of the highest root has dimension zero by a count of invariants
(`Tilting.trace_K_twoRho_eq_zero_of_isIndecomposableTilting_of_cartan_eq_E₈`); the other four
fundamental weights are reached by Lemma 11 along a chain; and every other module is a direct
summand of a tensor product with the module of a fundamental weight
(`Tilting.exists_iso_prod_of_isIndecomposableTilting_add`). -/
theorem dim_ne_zero_iff_mem_alcove_proved (hC : C.IsSimple) (ζ : ℂˣ) (_hζ : IsOfFinOrder ζ)
    (hh : C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (hd : (orderOf (ζ ^ 2)).Coprime C.lacingNumber) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ))
      (_ : (isTilting C ζ).IsMonoidal),
      ∀ x : I → ℤ, C.IsDominant x →
        (∃ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj) ∧
        ∀ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj →
          (PivotalCategoryB.dim T ≠ 0 ↔ x ∈ C.alcove (orderOf (ζ ^ 2))) ∧
          (x ∉ C.alcove (orderOf (ζ ^ 2)) →
            𝟙 T ∈ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).hom T T ∧
            ∀ f : T ⟶ T, PivotalCategoryB.leftTrace f = 0 ∧
              PivotalCategoryB.rightTrace f = 0) := by
  classical
  have hF : Fact C.IsFiniteType := ⟨hC.1⟩
  have hD : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C ζ hC.1 h⟩
  have hM : (isTilting C ζ).IsMonoidal := isMonoidal_isTilting_of_isFiniteType C ζ hC.1
  refine ⟨hD, hM, fun x hx => ⟨?_, fun T hT => dim_ne_zero_iff_mem_alcove_of_zero_mem_alcove C
    hC ζ (hC.zero_mem_alcove_of_coprime hh hd) hx T hT⟩⟩
  obtain ⟨T, hT⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC.1 hx
  exact ⟨⟨T, hT.1⟩, hT⟩

end Tilting
