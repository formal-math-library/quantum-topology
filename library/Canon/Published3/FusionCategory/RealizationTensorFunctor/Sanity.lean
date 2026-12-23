import Canon.Lemmas.Links3.FusionCategory.Tensorator
import Canon.Lemmas.Links3.FusionCategory.TransferBasis
import Canon.Published3.FusionCategory.BraidedCategory.Sanity
import Canon.Published3.FusionCategory.RealizationTensorFunctor

/-!
# Tests for the tensor functor from coordinates

* The isomorphism for the product of two objects consists of the dual basis vectors.
* The tensor functor carries the standard bases to the given splitting bases.
* It is braided exactly if the R-symbols agree. For the two opposite braidings of the Fibonacci
  category they do not.
-/

namespace Published3.RealizationTensorFunctorSanity

universe w v u uS

open CategoryTheory MonoidalCategory Limits FSymbolSystem

section General

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  {S : Type uS} [Fintype S] [DecidableEq S] {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)]
  {vacuum : S} (B : SplittingBases k C N vacuum)
  (hB : ∀ a, ∃ b, Nonempty (ExactPairing (B.X a) (B.X b)))

open Classical in
/-- The isomorphism from the product of the images of two objects to the image of their product
carries the product of the summands `X a` and `X b` of two members to the summand `X c` of the
product of the two by the dual basis vector, and to the other summands by zero. -/
theorem μ_summand (Y Z : (B.fSymbolSystem hB).MatrixCat) {a b c : S} (hN : N a b c)
    (i : Members Y a) (j : Members Z b) (l : Members (Y ⊗ Z) c) :
    letI := (B.realizeMonoidal hB)
    (biproduct.ι (fun p : Σ a, Members Y a => B.X p.1) ⟨a, i⟩ ⊗ₘ
        biproduct.ι (fun p : Σ a, Members Z a => B.X p.1) ⟨b, j⟩) ≫
      Functor.LaxMonoidal.μ (B.realize hB) Y Z ≫
        biproduct.π (fun p : Σ a, Members (Y ⊗ Z) a => B.X p.1) ⟨c, l⟩ =
      if l.1 = (i.1, j.1, c) then B.w a b c else 0 :=
  B.ι_comp_μ_comp_π hB Y Z hN i j l

/-- The tensor functor sends the object `[a]` to `X a`, and the standard bases of the splitting
spaces to the given ones. -/
theorem exists_iso_v :
    letI := (B.realizeMonoidal hB)
    ∃ θ : ∀ a, B.X a ≅ (B.realize hB).obj ((B.fSymbolSystem hB).standardBases.X a), ∀ a b c,
      B.v a b c ≫ ((θ a).hom ⊗ₘ (θ b).hom) ≫ Functor.LaxMonoidal.μ (B.realize hB) _ _ =
        (θ c).hom ≫ (B.realize hB).map ((B.fSymbolSystem hB).standardBases.v a b c) :=
  ⟨FSymbol.chosenTransferFunctorXIso _ _, FSymbol.v_comp_chosenTransferFunctorμ _ _⟩

/-- The tensor functor is braided exactly if the category has the R-symbols `β`. -/
theorem exists_braided_iff [BraidedCategory C] (β : (B.fSymbolSystem hB).Braiding) :
    letI := β.braidedCategory
    (∃ F : (B.realize hB).Braided, F.toMonoidal = (B.realizeMonoidal hB)) ↔ B.HasRSymbols β.R := by
  let _ := β.braidedCategory
  constructor
  · rintro ⟨F, hF⟩ a b c
    obtain ⟨θ, hθ⟩ := exists_iso_v B hB
    rw [← hF] at hθ
    have _ : (B.realize hB).Additive := FSymbol.chosenTransferFunctor_additive _ _
    have _ : (B.realize hB).Linear k := FSymbol.chosenTransferFunctor_linear _ _
    have h1 : (B.realize hB).map ((B.fSymbolSystem hB).standardBases.v a b c ≫ (β_ _ _).hom) =
        (B.realize hB).map (β.R a b c • (B.fSymbolSystem hB).standardBases.v b a c) :=
      congrArg (B.realize hB).map (BraidedCategorySanity.hasRSymbols β a b c)
    have h2 : (B.v a b c ≫ (β_ (B.X a) (B.X b)).hom) ≫ ((θ b).hom ⊗ₘ (θ a).hom) ≫
        Functor.LaxMonoidal.μ (B.realize hB) _ _ =
      (β.R a b c • B.v b a c) ≫ ((θ b).hom ⊗ₘ (θ a).hom) ≫
        Functor.LaxMonoidal.μ (B.realize hB) _ _ := by
      rw [Linear.smul_comp, hθ b a c, ← Linear.comp_smul, ← Functor.map_smul, ← h1,
        Functor.map_comp, ← Category.assoc (θ c).hom, ← hθ a b c]
      simp
    exact (cancel_mono _).1 h2
  · intro hβ
    have h1 : B.rSymbol = β.R := by
      funext a b c
      by_cases hN : N a b c
      · exact RSymbolsSanity.eq_of_hasRSymbols B.v_braiding hβ hN
      · rw [B.rSymbol_eq_zero hN, not_not.1 (mt (β.R_support a b c) hN)]
    have hR : (B.fSymbolSystem hB).standardBases.HasRSymbols
        (B.fSymbolSystem hB).standardBases.rSymbol :=
      (B.fSymbolSystem hB).standardBases.v_braiding
    have h2 : (B.fSymbolSystem hB).standardBases.rSymbol = β.R := by
      funext a b c
      by_cases hN : N a b c
      · exact RSymbolsSanity.eq_of_hasRSymbols hR (BraidedCategorySanity.hasRSymbols β) hN
      · rw [(B.fSymbolSystem hB).standardBases.rSymbol_eq_zero hN,
          not_not.1 (mt (β.R_support a b c) hN)]
    exact ⟨FSymbol.chosenTransferFunctorBraided (B.fSymbolSystem hB).memberChoice
      (fun Y => B.sumDecomp (FSymbolSystem.Members Y))
      (FusionMat.realization_fSymbol (B.fSymbolSystem hB).coherent) (h2.trans h1.symm)
      (B.fSymbolSystem hB).standardBases.isUnital B.isUnital, rfl⟩

end General

open FSymbol.Fibonacci FSymbolSystemSanity in
/-- In the Fibonacci category the counterclockwise and the clockwise exchange are two braidings. The
tensor functor is not braided if one of them is taken in the category in coordinates and the other
one in its image. -/
theorem not_braided_fibonacci (β : (fibonacci complexDatum).Braiding) (h : β.R 1 1 0 = zeta ^ 6)
    (hB : ∀ a, ∃ b, Nonempty (ExactPairing ((fibonacci complexDatum).standardBases.X a)
      ((fibonacci complexDatum).standardBases.X b)))
    (β' : ((fibonacci complexDatum).standardBases.fSymbolSystem hB).Braiding) (h' : β'.R = β.RInv) :
    letI := β.braidedCategory
    letI := β'.braidedCategory
    ¬ ∃ F : ((fibonacci complexDatum).standardBases.realize hB).Braided,
      F.toMonoidal = (fibonacci complexDatum).standardBases.realizeMonoidal hB := by
  let _ := β.braidedCategory
  intro hF
  have h1 := (exists_braided_iff (fibonacci complexDatum).standardBases hB β').1 hF
  have h2 := RSymbolsSanity.eq_of_hasRSymbols (BraidedCategorySanity.hasRSymbols β) h1
    (show fusion 1 1 0 by decide)
  have h3 := β.R_mul_RInv 1 1 0 (show fusion 1 1 0 by decide)
  rw [← h', ← h2, h] at h3
  exact BraidedCategorySanity.zeta_pow_six_mul_self_ne_one h3

end Published3.RealizationTensorFunctorSanity
