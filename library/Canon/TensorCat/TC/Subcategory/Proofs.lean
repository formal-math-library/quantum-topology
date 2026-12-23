/-
The separable tensor categories form the greatest fully dualizable sub-3-category of the
3-category of finite tensor categories: the proof.
-/
import Canon.Lemmas.TensorCat.TCSep.FullyDualizableSeparable
import Canon.Lemmas.TensorCat.TCSep.SeparableSubThreeCat
import Canon.TensorCat.TC.Subcategory.Statements

/-!
# `TC^sep` is the greatest fully dualizable sub-3-category: proof

Let `k` be a perfect field.

* The separable tensor categories, the finite semisimple bimodule categories between them and
  all 2-morphisms and 3-morphisms between these form a sub-3-category `TensorCat.tcSep k`
  (`TensorCat.tcSep_isTCSep`), and it is fully dualizable
  (`TensorCat.tcSep_isFullyDualizable`).
* Let `T` be a fully dualizable sub-3-category. Its objects are separable
  (`TensorCat.SubThreeCat.IsFullyDualizable.isSeparable_obj`) and its 1-morphisms are
  semisimple (`TensorCat.SubThreeCat.IsFullyDualizable.isSemisimple_one`); as the 2-morphisms
  and the 3-morphisms of `TensorCat.tcSep k` are all those between its 1-morphisms, `T` is
  contained in it.
-/

namespace TensorCat

open CategoryTheory

universe w

/-- **`TC^sep` is the maximal fully dualizable sub-3-category** (Douglas, Schommer-Pries and
Snyder, Corollary 3.4.11): over a perfect field, the separable tensor categories, with the
semisimple bimodule categories between them and every 2-morphism and 3-morphism between
these, form a sub-3-category of the 3-category of finite tensor categories that is fully
dualizable and contains every fully dualizable sub-3-category.

Route: the source deduces Corollary 3.4.11 from Corollary 2.5.11 (`TC^sep` is a sub-3-category,
because separable bimodule categories compose, Theorem 2.5.5), Theorem 3.4.3 (it is fully
dualizable), Theorem 3.4.10 (fully dualizable finite tensor categories are separable) and an
argument that the 1-morphisms of a fully dualizable sub-3-category are semisimple. The
sub-3-category is `TensorCat.tcSep`, with the cells of `TC^sep` by `TensorCat.tcSep_isTCSep`; its
closure laws rest on `TensorCat.FinTensorCat.isSeparable_vect`,
`TensorCat.FinTensorCat.Product.isSeparable`,
`TensorCat.FinBimodCat.Composite.isSemisimple_of_isSeparable_middle` (Corollary 2.5.11),
`TensorCat.IsDeligneTensorProduct.isSemisimple` and
`TensorCat.FinBimodCat.isSemisimple_of_equivalence`. Theorem 3.4.3 is
`TensorCat.tcSep_isFullyDualizable`: duals by
`TensorCat.FinTensorCat.exists_duality_of_isSeparable`, adjoints of 1-morphisms by
`TensorCat.FinBimodCat.exists_adjunction_of_isSeparable`, adjoints of 2-morphisms by
`TensorCat.FinBimodCat.exists_rightAdjoint_of_isSemisimple` and
`TensorCat.FinBimodCat.exists_leftAdjoint_of_isSemisimple` (Proposition 3.4.1). Theorem 3.4.10 is
`TensorCat.SubThreeCat.IsFullyDualizable.isSeparable_obj`, from
`TensorCat.FinTensorCat.isSeparable_of_zigzag_of_projective`, and the statement on 1-morphisms is
`TensorCat.SubThreeCat.IsFullyDualizable.isSemisimple_one`.

Departures:

* for Theorem 3.4.10 the source writes the Drinfeld centre as a composite of the evaluation, the
  coevaluation and their adjoints, hence as a fully dualizable object of the 2-category of
  endomorphisms of the unit object, quotes that fully dualizable finite-dimensional algebras are
  separable, and takes the semisimplicity of `C` from that of the centre by Lemma 3.25 of Etingof
  and Ostrik; here `C` is shown semisimple first
  (`TensorCat.FinTensorCat.isSemisimple_of_zigzag_of_projective`), and then the centre, through
  quasi-inverses of its morphisms
  (`TensorCat.IsMultifusion.isSeparable_of_regular_center`): a central object `x` of `C` acts on the
  evaluation through `x ⊠ 𝟙` (`TensorCat.FinTensorCat.Product.centerLift`,
  `TensorCat.FinBimodCat.actCenter`); the evaluation is semisimple and is a module retract of its
  source, because the unit of the adjunction `evᴸ ⊣ ev` has a right adjoint
  (`TensorCat.FinBimodCat.Adjunction.exists_leftModuleRetract`), so every 3-morphism between module
  endofunctors of the evaluation has a quasi-inverse
  (`TensorCat.FinBimodCat.exists_comp_comp_eq_of_leftModuleRetract`); the quasi-inverse is carried
  through the zigzag `(ev ⊠ C) ∘ (C ⊠ coev) ≃ C`
  (`TensorCat.FinTensorCat.exists_comp_comp_eq_of_zigzag`), on which the central objects of `C` act
  fully faithfully (`TensorCat.FinBimodCat.full_actCenter_of_equivalence`,
  `TensorCat.FinBimodCat.faithful_actCenter_of_equivalence`).
* For the 1-morphisms the source shows, by Proposition 3.2.1 and Theorem 2.2.17 (4), that module
  functors `M → C` are exact and concludes with internal Homs, as Etingof and Ostrik do in their
  Proposition 3.16, that every object of `M` is injective. None of the three is used: here a
  1-morphism `M` of a fully dualizable sub-3-category has a left adjoint `N` in it, the unit of
  `N ⊣ M` is one of its 2-morphisms, so it has a right adjoint and takes the unit object, projective
  because the objects are semisimple
  (`TensorCat.SubThreeCat.IsFullyDualizable.Cells.isSemisimple_obj`), to a projective object, and
  then every object of `M` is projective (`TensorCat.FinBimodCat.Adjunction.projective_right`).
* Separability of a tensor category is the semisimplicity of its Drinfeld centre (Corollary 2.5.9 of
  the source, the form of `TensorCat.IsSeparable`), and the closure of `TC^sep` under composition
  and under Deligne tensor products is proved by averaging over a section of the counit of the coend
  in the centre (`TensorCat.IsSeparable.exists_averagingDatum`) instead of through separable algebra
  objects. -/
theorem exists_isTCSep_isGreatest_proved (k : Type w) [Field k] [PerfectField k] :
    ∃ S : SubThreeCat k,
      S.IsTCSep ∧ IsGreatest {T : SubThreeCat k | T.IsFullyDualizable} S := by
  refine ⟨tcSep k, tcSep_isTCSep, tcSep_isFullyDualizable, fun T hT => ?_⟩
  have hobj : ∀ C, T.obj C → IsSeparable k C.carrier := fun C hC => hT.isSeparable_obj hC
  have hone : ∀ (C D) (M : FinBimodCat k C D), T.one M → (tcSep k).one M := fun C D M hM =>
    ⟨hobj _ (T.obj_source hM), hobj _ (T.obj_target hM), hT.isSemisimple_one hM⟩
  have htwo : ∀ (C D) (M N : FinBimodCat k C D) (f : M ⟶ N), T.two f → (tcSep k).two f :=
    fun C D M N f hf => ⟨hone _ _ _ (T.one_source hf), hone _ _ _ (T.one_target hf)⟩
  exact ⟨hobj, hone, htwo, fun C D M N f g η hη =>
    ⟨htwo _ _ _ _ _ (T.two_source hη), htwo _ _ _ _ _ (T.two_target hη)⟩⟩

end TensorCat
