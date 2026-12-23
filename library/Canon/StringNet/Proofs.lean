import Canon.Lemmas.BordismPresentation.StringNet.Closed.FixedVectors
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Comparison
import Canon.StringNet.Statements

/-!
# The ground space of the Levin–Wen model is the string-net space

The comparison of string nets in normal form with the string nets of a surface gives the theorem
on string nets from the one on normal forms.

## Main results

* `StringNet.bijective_dualGraphMap_and_groundSpace_and_comp_cylinderOperator_proved`: the
  theorem.
-/

universe w v u t s

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat BordismPresentation.StringNet
open Set hiding inclusion
open scoped Manifold

-- The normed space of the plane is written out, as the statement reads `𝓘(ℝ, ℂ)`: the lemmas
-- import inner product spaces, whose normed space instance would otherwise be found.
open BordismPresentation.StringNets in
/-- **The ground space of the Levin–Wen model is the string-net space and the Turaev–Viro space.**

Route: the algebra on nets in normal form is `StringNet.normalForm_groundSpace`, carried over by
`BordismPresentation.StringNets.groundSpace_of_realisations`. What the published proof cites:
* Lemma 5.5, left there to the reader: departure, no presentation by transversal graphs is used;
  the readings at small heights define an invariant of all nets
  (`BordismPresentation.StringNets.exists_invariant`, by `IsLocallyNull.killsNullGraphs`), inverse
  to the realisation by dual graphs (`realise_surjective`, `exists_isRealisation_equiv`), which is
  Lemma 5.3; dual bases are exchanged as in Lemma 3.6 by `TensorNetwork.sum_dualPair_adjoint`, for
  nets in normal form;
* Corollary 3.5: `plaquette_netClass_eq_of_hasValue` and `inclusion_comp_plaquette`;
* Lemma 3.7, left there to the reader: `BordismPresentation.StringNets.inclusion_surjective`,
  `ker_inclusion_le_ker`; these give Theorem 3.9 for every finite set of points by
  `exists_projectors`;
* the computation in Lemma 5.4: `exists_isNormalAt_loopAt` and `isPlaquette_conj_plaquette`;
* the moves of Lemma 5.2: `inclusion_comp_eraseVertexNet_of_closed`,
  `inclusion_comp_eraseEdgeNet`, and their connecting any two decompositions:
  `BordismPresentation.StringNets.exists_isCylinderOperator`;
* independence of the state sum of the cylinder from its decomposition: departure, it is deduced
  from the injectivity of the comparison, `cylinderOperator_unique`. -/
theorem bijective_dualGraphMap_and_groundSpace_and_comp_cylinderOperator_proved
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSphericalFusion k C]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid
      (@modelWithCornersSelf ℝ _ ℂ _ (@NormedSpace.complexToReal ℂ
        (NormedAddCommGroup.toSeminormedAddCommGroup (E := ℂ)) NormedField.toNormedSpace)))]
    (σ : SurfaceOrientation S)
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : {o : D → Bool // ∀ d, o (M.flip d) = !o d})
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Δ : CellDecomposition σ M base) :
    (∃ (π : stateSpace k C M o base →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
        (B : V → Module.End k (NetSpace k C σ (range Δ.point)ᶜ)),
        IsDualGraphMap k Δ o r π ∧ (∀ p, IsPlaquette k (range Δ.point) (Δ.point p) (B p)) ∧
        Function.Bijective π ∧
        ((∀ p, IsIdempotentElem (B p)) ∧ (∀ p q, Commute (B p) (B q)) ∧
          (∀ L : List V, L.Nodup → (∀ p, p ∈ L) →
            π ∘ₗ cylinderStateSum k M o base r = (L.map B).prod ∘ₗ π) ∧
          ⨅ p, LinearMap.ker (B p - 1) =
            (LinearMap.range (cylinderStateSum k M o base r)).map π) ∧
        Function.Bijective (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ
          (⨅ p, LinearMap.ker (B p - 1)).subtype) ∧
        (Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π)) ∘ₗ
            cylinderStateSum k M o base r =
          Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π) ∧
        ∀ {D' V' E' F' : Type t} [Finite D'] (M' : CombinatorialMapB D' V' E' F')
          (o' : {o : D' → Bool // ∀ d, o (M'.flip d) = !o d})
          (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
          (Δ' : CellDecomposition σ M' base'),
          (∃! f, IsCylinderOperator k r Dg Δ o Δ' o' f) ∧
          ∀ f, IsCylinderOperator k r Dg Δ o Δ' o' f →
            ∀ π' : stateSpace k C M' o' base' →ₗ[k] NetSpace k C σ (range Δ'.point)ᶜ,
              IsDualGraphMap k Δ' o' r π' →
              (Dg.1⁻¹ ^ Nat.card V' •
                  (inclusion k σ (subset_univ (range Δ'.point)ᶜ) ∘ₗ π')) ∘ₗ f =
                Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π)) ∧
    ∀ P : Set S, P.Finite → ∃ B : P → Module.End k (NetSpace k C σ Pᶜ),
      (∀ p : P, IsPlaquette k P (p : S) (B p)) ∧ (∀ p, IsIdempotentElem (B p)) ∧
      (∀ p q, Commute (B p) (B q)) ∧
      Function.Bijective (inclusion k σ (subset_univ Pᶜ) ∘ₗ
        (⨅ p : P, LinearMap.ker (B p - 1)).subtype) := by
  exact ⟨groundSpace_cellDecomposition r Dg Δ o, fun P hP => exists_projectors hP⟩

end StringNet
