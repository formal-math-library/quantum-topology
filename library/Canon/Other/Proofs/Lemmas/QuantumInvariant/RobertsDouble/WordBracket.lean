import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Formula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Category
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Transfer

/-!
# The even Kirby bracket of a chain mail as a spin network sum

Where the sum over colourings in `PSU(2)` at odd level is the even Kirby bracket at
`s = exp (π i / 2r)` and the weighted simplicial invariants sum to a spin network sum, the even
Kirby bracket of a chain mail times a power of `η'_r` is that spin network sum, at every root.

## Main result

* `Canon.RobertsDouble.bracketEval_word_eq_sum`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.RobertsDouble

open SlicedTangle ChainMail StateSum

variable {V : Type} [DecidableEq V] [Fintype V] (S : OrientedSingularManifold V) {m : ℕ}
  (lab : S.Simplex 1 ⊕ S.Simplex 2 ≃ Fin m)

open Classical in
/-- The bracket of a chain mail at every root, from the colouring sum and the weighted simplicial
invariants of `PSU(2)_k`, `k` odd. -/
theorem bracketEval_word_eq_sum {k : ℕ} (hk : Odd k)
    [Fintype (SimpleClass (Sl2Level.integer k).prop.FullSubcategory)]
    [∀ c : SimpleClass (Sl2Level.integer k).prop.FullSubcategory, HasScalarEnd_o ℂ c.rep]
    {s a : ℂˣ} (hs : IsPrimitiveRoot (s : ℂ) (4 * (k + 2)))
    (hs2 : s ^ 2 = Sl2Level.param k) (ha : IsPrimitiveRoot (a : ℂ) (2 * (k + 2)))
    {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M)
    (hcolour : ∀ hd, colouringSum ℂ (Sl2Level.integer k).prop.FullSubcategory
        (word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) : SlicedTangle (Fin m) (NoCoupon (Fin m)) []
            []) hd =
      bracketEval s ((word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
        SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.evenKirbyBracket (k + 2)))
    (hlabels :
      haveI := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ
        (C := (Sl2Level.integer k).prop.FullSubcategory)
      ∑ j : S.Simplex 1 → SimpleClass (Sl2Level.integer k).prop.FullSubcategory,
          simplicialInvariant ℂ S (fun e => (j e).rep) * ∏ e, qdim ℂ (j e).rep =
        ∑ c ∈ T.so3AdmissibleColorings (k + 2), T.spinNetworkTerm (s ^ 2) c) :
    bracketEval a ((word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
        SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.evenKirbyBracket (k + 2)) *
      (LinkDiagram.so3Eta (k + 2) a ^ 2) ^ Fintype.card (S.Simplex 2) =
        ∑ c ∈ T.so3AdmissibleColorings (k + 2), T.spinNetworkTerm (a ^ 2) c := by
  have : IsModularCategory ℂ (Sl2Level.integer k).prop.FullSubcategory :=
    Sl2Level.isModularCategory_integer_of_odd hk
  have := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ
    (C := (Sl2Level.integer k).prop.FullSubcategory)
  have hodd : Odd (k + 2) := hk.add_even even_two
  refine bracket_eq_sum_spinNetworkTerm_of_root hodd hs ha _ T _ ?_
  have hd := isComponentLabelled_word S lab
  have hb : Function.Bijective (Sum.elim (lab ∘ Sum.inl) (lab ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr]
    exact lab.bijective
  rw [← hcolour hd, colouringSum_word S _ _ hb hd, hlabels, hs2, mul_comm, ← mul_assoc, ← mul_pow,
    mul_comm (so3TuraevViroEta _ _ ^ 2)]
  convert one_mul _
  convert one_pow _
  convert Sl2Level.sphericalDim_integer_mul_eta_sq hk

end Canon.RobertsDouble

end
