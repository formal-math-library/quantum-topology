import Canon.Lemmas.TensorCat.HaagerupMorita
import Canon.Subfactor.EvenPart.Proofs.Fusion
import Canon.Subfactor.EvenPart.Proofs.FusionRules
import Canon.Subfactor.EvenPart.Proofs.Unitary
import Canon.Subfactor.EvenPart.Statements

/-!
# The Haagerup fusion category is exotic: proof

The even part `H` of a Haagerup subfactor is a fusion category
(`Subfactor.isFusion_evenPart`), with the inner products of its bimodules it is the target of a
unitary monoidal equivalence from a unitary fusion category
(`Subfactor.exists_isUnitaryFusion_unitaryMonoidalEquivalence_evenPart`), and it has the Haagerup
fusion rules (`Subfactor.hasHaagerupFusionRules_evenPart`). A fusion category with these fusion
rules has the irrational Frobenius–Perron dimension `6 + 9 (3 + √13) / 2`, so it is not
categorically Morita equivalent to a pointed fusion category, and no fusion category in its
categorical Morita class is braided.
-/

open scoped ENNReal

namespace Subfactor

open CategoryTheory

universe u v v₂ u₂

/-- **The Haagerup fusion category is exotic**: the even part of a Haagerup subfactor is a
fusion category that, with the inner products of its bimodules, is unitarily monoidally
equivalent to a unitary fusion category, it is not group-theoretical, it is not categorically
Morita equivalent to a category `Vec_G^ω`, and no fusion category that it is categorically
Morita equivalent to admits a braiding.

Route: Grossman and Snyder obtain the statement from the Drinfeld centre of the Haagerup category,
computed by Izumi, and from the list of its module categories; the proof here uses neither and rests
on the fusion rules of the even part alone. Clause (1): `Subfactor.isFusion_evenPart` (the tensor
powers of `M` over `N` are finite sums of simple bimodules with scalar endomorphisms,
`Subfactor.isRankedSemisimple_tensorPowerSucc`; the conditional expectation and a Pimsner–Popa
basis, `Subfactor.exists_algebraic_data`, make `M` its own dual; finite depth gives finitely many
simple objects), and `Subfactor.exists_isUnitaryFusion_unitaryMonoidalEquivalence_evenPart` (the
category `Subfactor.FormBimod` of the even bimodules with an inner product with values in `N` and a
finite frame, the dagger being the adjoint, `Subfactor.FormBimod.isUnitaryFusion`;
`Subfactor.nonempty_bimodForm_inclusionBimodule` gives the inner product `E (x⋆ y)` of `M`, and
`Subfactor.IsEvenBimodule.nonempty_bimodForm` one on every even bimodule; the functor that forgets
the inner products is the unitary monoidal equivalence,
`Subfactor.FormBimod.isUnitaryBimodEquivalence_forget`). Fusion rules:
`Subfactor.hasHaagerupFusionRules_evenPart`, through `Subfactor.exists_haagerup_even_labels` (the
simple even bimodules are the labels of the vertices `0, 2, 4, 6, 7, 9` of the principal graph),
`Subfactor.finrank_hom_tensor_inclusionBimodule` (Frobenius reciprocity: the maps `T ⊗_N M ⟶ T'` are
counted by the paths of length two in the graph),
`Subfactor.nonempty_tensor_iso_inclusionBimodule_of_haagerupDual` (the dual principal graph excludes
`ρ α = α ρ`) and `TensorCat.hasHaagerupFusionRules_of_graph`. Clause (2):
`TensorCat.HasHaagerupFusionRules.not_isGroupTheoretical` and
`TensorCat.HasHaagerupFusionRules.not_isMoritaEquivalent_vecG`, from
`TensorCat.HasHaagerupFusionRules.FPdimCat_eq` (the Frobenius–Perron dimension is
`6 + 9 (3 + √13) / 2`), `TensorCat.FPdimCat_eq_of_isMoritaEquivalent` (it is an invariant of
categorical Morita equivalence) and `TensorCat.VecG.isPointed` (that of a pointed category is its
rank, an integer). Clause (3):
`TensorCat.HasHaagerupFusionRules.isEmpty_braidedCategory_of_isMoritaEquivalent`, from the symmetry
of categorical Morita equivalence (`TensorCat.IsMoritaEquivalent.symm_of_isFusion`), the ring
homomorphism of alpha-induction with central image and non-negative matrix
(`TensorCat.exists_ringHom_central_of_dual`) and the fusion ring computation
`ZPlusRingB.Haagerup.false_of_ringHom_commute`. Departures: bimodules, tensor powers and principal
graphs are algebraic, as in the statement; the even bimodules carry no chosen inner product, and the
unitary fusion category is that of the even bimodules with inner products, which the forgetful
functor maps onto the even part; the hypothesis that `M` is hyperfinite is not used. -/
theorem evenPart_haagerup_exotic_proved (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (_hyp : M.IsHyperfiniteB) (hNM : N ≤ M)
    (hfd : IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
    (hind : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((5 + Real.sqrt 13) / 2))
    (hP : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      PointedGraph.haagerup)
    (hD : IsDualPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      PointedGraph.haagerupDual) :
    (TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM (hind.trans_ne ENNReal.ofReal_ne_top)) ∧
        ∃ (U : Type (u + 1)) (_ : Category.{u} U) (_ : Preadditive U) (_ : Linear ℂ U)
          (_ : MonoidalCategory U) (_ : TensorCat.IsFusion ℂ U) (_ : TensorCat.DaggerCategory U),
          TensorCat.IsUnitaryFusion U ∧
            Nonempty (EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM
              (hind.trans_ne ENNReal.ofReal_ne_top))) ∧
      (¬ TensorCat.IsGroupTheoretical ℂ
          (EvenPart N M hN hM hNM (hind.trans_ne ENNReal.ofReal_ne_top)) ∧
        ∀ (G : Type v) [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G ℂˣ),
          ¬ TensorCat.IsMoritaEquivalent ℂ
            (EvenPart N M hN hM hNM (hind.trans_ne ENNReal.ofReal_ne_top))
            (TensorCat.VecG ℂ ω)) ∧
      ∀ (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D],
        TensorCat.IsFusion ℂ D →
        TensorCat.IsMoritaEquivalent ℂ
          (EvenPart N M hN hM hNM (hind.trans_ne ENNReal.ofReal_ne_top)) D →
        IsEmpty (BraidedCategory D) := by
  have hF : TensorCat.IsFusion ℂ
      (EvenPart N M hN hM hNM (hind.trans_ne ENNReal.ofReal_ne_top)) :=
    isFusion_evenPart N M hN hM hNM _ hfd
  have hR : TensorCat.HasHaagerupFusionRules
      (EvenPart N M hN hM hNM (hind.trans_ne ENNReal.ofReal_ne_top)) :=
    hasHaagerupFusionRules_evenPart N M hN hM hNM _ hfd hP hD
  exact ⟨⟨hF, exists_isUnitaryFusion_unitaryMonoidalEquivalence_evenPart N M hN hM hNM _⟩,
    ⟨hR.not_isGroupTheoretical ℂ, fun _ _ _ ω => hR.not_isMoritaEquivalent_vecG ℂ ω⟩,
    fun D _ _ _ _ hD hCD => hR.isEmpty_braidedCategory_of_isMoritaEquivalent ℂ D hD hCD⟩

end Subfactor
