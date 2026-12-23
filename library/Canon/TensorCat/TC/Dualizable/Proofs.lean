/-
Separable tensor categories are fully dualizable: the proof.
-/
import Canon.Lemmas.TensorCat.Dual.Assembly
import Canon.Lemmas.TensorCat.Dual.SemisimpleAdjoint
import Canon.TensorCat.TC.Dualizable.Statements

/-!
# Separable tensor categories are fully dualizable: proof

The proof of `TensorCat.FinTensorCat.nonempty_fullDualizability_of_isSeparable` follows
Douglas, Schommer-Pries and Snyder. Let `C` be a separable tensor category over a perfect
field.

* The dual of `C` is its monoidal opposite `Cᵐᵒᵖ`, and the evaluation and the coevaluation
  are the category `C` itself, acted on by `C ⊠ Cᵐᵒᵖ` and by `Cᵐᵒᵖ ⊠ C`; the two zigzag
  composites are identity bimodule categories
  (`TensorCat.FinTensorCat.nonempty_fullDualizability_of_adjunction`).
* The evaluation and the coevaluation are finite semisimple bimodule categories, so each of
  them has an adjoint with a semisimple underlying category, its dual
  (`TensorCat.FinBimodCat.exists_adjunction_of_isSemisimple`).
* Such an adjunction extends to an infinite chain of adjunctions, the units and the counits of
  which have all their adjoints (`TensorCat.FinBimodCat.Adjunction.exists_adjunctionChain`).

Separability is used for the semisimplicity of the composites of semisimple bimodule
categories over `C ⊠ Cᵐᵒᵖ` and over `Cᵐᵒᵖ ⊠ C`
(`TensorCat.FinBimodCat.Composite.isSemisimple_of_isSeparable`); over vector spaces such
composites are always semisimple (`TensorCat.FinBimodCat.Composite.isSemisimple_of_vect`).
-/

namespace TensorCat

open CategoryTheory

universe w

namespace FinTensorCat

/-- **Separable tensor categories are fully dualizable** (Douglas, Schommer-Pries and Snyder,
Corollary 3.4.4): over a perfect field, a separable tensor category is a fully dualizable
object of the 3-category of finite tensor categories.

Route: as in the source, where Corollary 3.4.4 is Theorem 3.4.3 read on an object.
* Proposition 3.1.2 (the dual of `C` is `Cᵐᵒᵖ`, with `C` itself as evaluation and as coevaluation):
  `TensorCat.FinTensorCat.nonempty_fullDualizability_of_adjunction`.
* Propositions 3.2.1 and 2.4.9 (semisimple bimodule categories have adjoints):
  `TensorCat.FinBimodCat.exists_adjunction_of_isSemisimple`.
* Proposition 3.4.1 (functors between semisimple bimodule categories have both adjoints):
  `TensorCat.FinBimodCat.hasAdjointChain_of_isSemisimple`, for the units and counits.
* Corollary 2.5.11 (composites of semisimple bimodule categories are semisimple):
  `TensorCat.FinBimodCat.Composite.isSemisimple_of_isSeparable` over `C ⊠ Cᵐᵒᵖ` and `Cᵐᵒᵖ ⊠ C`, and
  `TensorCat.FinBimodCat.Composite.isSemisimple_of_vect` over vector spaces.

Departures:
* The source has two duals of a bimodule category as its adjoints.  Here one of them,
  `TensorCat.FinBimodCat.dualOp`, is adjoint on both sides, since an adjunction between semisimple
  bimodule categories can be turned round (`TensorCat.FinBimodCat.Adjunction.exists_swap`).
* Composites are semisimple by averaging in the Drinfeld centre
  (`TensorCat.IsSeparable.exists_averagingDatum`), not by separable algebra objects.
* Deligne products, plain and relative, are built only in the semisimple cases needed. -/
theorem nonempty_fullDualizability_of_isSeparable_proved (k : Type w) [Field k]
    [PerfectField k] (C : FinTensorCat.{w, w, w + 1} k) (hC : IsSeparable k C.carrier) :
    Nonempty C.FullDualizability := by
  have hCs : IsSemisimple C.carrier := hC.2.1.toIsSemisimple
  have hD : IsSeparable k C.mop.carrier := C.isSeparable_mop hC
  have hDs : IsSemisimple C.mop.carrier := C.isSemisimple_mop
  have hV : IsSemisimple (vect k).carrier := fgModuleCat_isSemisimple
  obtain ⟨E, ⟨P⟩⟩ := exists_product_of_isSemisimple C C.mop
  obtain ⟨E', ⟨P'⟩⟩ := exists_product_of_isSemisimple C.mop C
  have hE : IsSemisimple E.carrier := P.isSemisimple
  have hE' : IsSemisimple E'.carrier := P'.isSemisimple
  have hev : IsSemisimple P.evaluation.carrier := hCs
  have hcoev : IsSemisimple P'.coevaluation.carrier := hCs
  -- an adjoint of the evaluation: composites over `C ⊠ Cᵐᵒᵖ` and over vector spaces
  obtain ⟨G, adj, hG⟩ := FinBimodCat.exists_adjunction_of_isSemisimple P.evaluation
    (fun _ _ _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD c)
    (fun _ GF _ _ ⟨c⟩ ⟨c'⟩ =>
      have : IsSemisimple GF.carrier :=
        FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD c
      FinBimodCat.Composite.isSemisimple_of_vect c')
    (fun _ GF _ _ ⟨c⟩ ⟨c'⟩ =>
      have : IsSemisimple GF.carrier :=
        FinBimodCat.Composite.isSemisimple_of_isSeparable P hC hD c
      FinBimodCat.Composite.isSemisimple_of_vect c')
  -- an adjoint of the coevaluation: composites over vector spaces and over `Cᵐᵒᵖ ⊠ C`
  obtain ⟨G', adj', hG'⟩ := FinBimodCat.exists_adjunction_of_isSemisimple P'.coevaluation
    (fun _ _ _ ⟨c⟩ => FinBimodCat.Composite.isSemisimple_of_vect c)
    (fun _ GF _ _ ⟨c⟩ ⟨c'⟩ =>
      have : IsSemisimple GF.carrier := FinBimodCat.Composite.isSemisimple_of_vect c
      FinBimodCat.Composite.isSemisimple_of_isSeparable P' hD hC c')
    (fun _ GF _ _ ⟨c⟩ ⟨c'⟩ =>
      have : IsSemisimple GF.carrier := FinBimodCat.Composite.isSemisimple_of_vect c
      FinBimodCat.Composite.isSemisimple_of_isSeparable P' hD hC c')
  exact nonempty_fullDualizability_of_adjunction C hC P P' adj hG adj' hG'

end FinTensorCat

end TensorCat
