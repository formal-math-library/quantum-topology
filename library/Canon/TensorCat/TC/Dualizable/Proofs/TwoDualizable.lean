/-
A finite tensor category that is not semisimple is not fully dualizable, but is
2-dualizable: the proof.
-/
import Canon.Lemmas.TensorCat.Dual.FullyDualizableSemisimple
import Canon.Lemmas.TensorCat.Dual.TwoDualizableAssembly
import Canon.TensorCat.TC.Dualizable.Statements

/-!
# Non-semisimple finite tensor categories are 2-dualizable and not fully dualizable: proof

Let `C` be a finite tensor category over a perfect field `k`.

* If `C` is fully dualizable, its underlying category is semisimple
  (`TensorCat.FinTensorCat.FullDualizability.isSemisimple`); so a finite tensor category that
  is not semisimple has no full dualizability structure.
* The monoidal opposite `Cᵐᵒᵖ` is a dual of `C`: the evaluation is the category `C` acted on
  by `C ⊠ Cᵐᵒᵖ`, the coevaluation is equivalent to the category `C` acted on by `Cᵐᵒᵖ ⊠ C`,
  and the two zigzag composites are equivalent to identity bimodule categories
  (`TensorCat.FinTensorCat.exists_zigzag_of_equivalence_coevaluation`).
* The evaluation and the coevaluation are part of infinite chains of adjunctions
  (`TensorCat.FinTensorCat.exists_adjunctionChain_evaluation_coevaluation`), whether `C` is
  semisimple or not.
-/

namespace TensorCat

open CategoryTheory

universe w

namespace FinTensorCat

/-- **A finite tensor category that is not semisimple is not fully dualizable, but it is
2-dualizable** (Douglas, Schommer-Pries and Snyder, Introduction, p. 3; the two halves are
Theorem 3.4.10 and Theorem 3.2.2 of that source).

Route: the source proves the two halves in different places. Not fully dualizable: Theorem 3.4.10
(fully dualizable finite tensor categories are separable, in particular semisimple), here
`TensorCat.FinTensorCat.FullDualizability.isSemisimple`. 2-dualizable: Theorem 3.2.2, which combines
Proposition 3.1.2 (the dual of `C` is `Cᵐᵒᵖ`, with the category `C` as evaluation and as
coevaluation) and Proposition 3.2.1 (every finite bimodule category has a left and a right adjoint).
Proposition 3.1.2: `TensorCat.FinTensorCat.exists_zigzag_of_equivalence_coevaluation`, from the
zigzag equivalences `TensorCat.FinTensorCat.nonempty_composite_zigzag` and
`TensorCat.FinTensorCat.nonempty_composite_zigzagMirror`; the products `C ⊠ Cᵐᵒᵖ`, `Cᵐᵒᵖ ⊠ C` and
the triple products exist by `TensorCat.FinTensorCat.exists_product`, the Deligne tensor product of
two finite tensor categories over a perfect field being rigid (Deligne, Proposition 5.17;
`TensorCat.IsDeligneTensorProduct.nonempty_rigidCategory`). Proposition 3.2.1, for the evaluation
and the coevaluation: `TensorCat.FinTensorCat.exists_adjunctionChain_evaluation_coevaluation`,
through `TensorCat.FinBimodCat.DualPairing.nonempty_adjunctionChain`; the adjoint of a bimodule
category `M` on which projective objects act by projective objects is its dual
`TensorCat.FinBimodCat.dualOp`, the opposite category with the actions twisted by duals, the unit
and the counit coming from the internal Hom and the internal co-Hom of `M`
(`TensorCat.FinBimodCat.nonempty_dualPairing_dualOp`,
`TensorCat.FinBimodCat.DualPairing.exists_adjunction_unit`). Departures: (1) the source takes for
the two adjoints of `M` the categories of module functors from `M` to the two acting categories, and
its chains of adjunctions alternate between them; here, the other acting category being that of
vector spaces, the one bimodule category `TensorCat.FinBimodCat.dualOp` is adjoint to `M` on both
sides, so the chains are the constant ones `⋯ ⊣ M ⊣ N ⊣ M ⊣ N ⊣ ⋯`: the unit of the adjunction given
by the pairing is a right adjoint by construction, its counit `M ⊠ N ⟶ X` is exact, hence has a left
adjoint, because projective objects act on `M ⊠ N` from both sides by projective objects
(`TensorCat.FinBimodCat.exists_leftAdjoint_of_projective`,
`TensorCat.FinBimodCat.Composite.projective_action_of_vect`; these are Proposition 3.3.2 and, over
vector spaces, Theorem 2.3.7 of the source, which it uses for Theorem 3.3.1), and the two left
adjoints are the counit and the unit of an adjunction in the other direction
(`TensorCat.FinBimodCat.Adjunction.exists_swap_of_leftAdjoint`); (2) the coevaluation of the duality
is not the category `C` acted on by `Cᵐᵒᵖ ⊠ C` but an equivalent bimodule category, the dual of its
opposite twisted by right duals (`TensorCat.FinBimodCat.dualOp'`,
`TensorCat.FinBimodCat.nonempty_equivalence_dualOp_dualOp'`), so that it is itself the dual of a
module category on which projective objects act by projective objects
(`TensorCat.FinBimodCat.projective_dualOp'_actionObj`,
`TensorCat.FinTensorCat.Product.projective_coevaluation_actionObj`; for the evaluation
`TensorCat.FinTensorCat.Product.projective_evaluation_actionObj`); (3) for the first half only the
semisimplicity of `C` is needed, and it is proved directly from the adjoints of the units of `evᴸ ⊣
ev` and `coev ⊣ coevᴿ` and the first zigzag, without the Drinfeld centre, so that the results cited
in the proof of Theorem 3.4.10 (Corollary 2.5.9, Theorem 2.3.5 (6), Examples 2.3.3 and 2.3.4, the
algebra of the centre) are not used. -/
theorem isEmpty_fullDualizability_and_nonempty_twoDualizability_proved (k : Type w) [Field k]
    [PerfectField k] (C : FinTensorCat.{w, w, w + 1} k) (hC : ¬ IsSemisimple C.carrier) :
    IsEmpty C.FullDualizability ∧ Nonempty C.TwoDualizability := by
  obtain ⟨E, E', P, P', coev, ⟨Ψ⟩, hev, hcoev⟩ :=
    exists_adjunctionChain_evaluation_coevaluation C
  obtain ⟨hz, hz'⟩ := exists_zigzag_of_equivalence_coevaluation P P' Ψ
  exact ⟨⟨fun t => hC t.isSemisimple⟩,
    ⟨{ dual := C.mop
       duality :=
        { prod := E
          prodPresentation := P
          prod' := E'
          prodPresentation' := P'
          ev := P.evaluation
          coev := coev
          zigzag := hz
          zigzag' := hz' }
       ev_chain := hev
       coev_chain := hcoev }⟩⟩

end FinTensorCat

end TensorCat
