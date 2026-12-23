import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DiagramFiltrations
import Canon.Soergel.Singular.BraidComplex.Sanity
import Canon.Soergel.Singular.Hochschild.EulerSeries
import Canon.Soergel.Singular.Hochschild.Sanity

/-!
# Tests of the Euler characteristic of the chromatographic spectral sequence

* For the sheaf of a closed braid it is the Euler characteristic of the triply graded homology of
  the braid. So there is exactly one such series.
* For the trivial braid on one strand it is `(1 + t⁻¹ q) / (1 - q ^ 2)`. For an inverse crossing of
  two strands, whose closure is an unknot too, the coefficient of `q t⁻²` is `-1`.
-/

namespace WebsterWilliamson.Adic.PureFiltration.IsEulerSeries.Sanity

open FurtherNotions.WebsterWilliamson Soergel BraidComplexSanity Singular HochschildSanity

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {r : SquareRoot E k} {χ : LaurentSeries (LaurentPolynomial ℤ)}

/-- The second page is the triply graded homology of the braid. -/
theorem nonempty_page_equiv {W : PureFiltration (diagramSheaf F (uncolouredClosure w) r)}
    (hW : W.IsPerverse) (h : endColours w (fun _ ↦ 1) = fun _ ↦ 1) (j a l : ℤ) :
    Nonempty (W.page 2 j a l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      colouredHomology (AlgebraicClosure ℚ_[ℓ]) (fun _ ↦ 1) w h (-l) (j - a) (-a)) := by
  obtain ⟨e⟩ := nonempty_page_diagramSheaf_equiv hW j a l
  obtain ⟨e'⟩ := nonempty_colouredHomology_one_equiv (AlgebraicClosure ℚ_[ℓ]) w h (-l) (j - a) (-a)
  rw [show j - a - 2 * -a = j + a by ring] at e'
  exact ⟨e.trans e'.symm⟩

/-- For the sheaf of a closed braid, the Euler characteristic is that of the triply graded homology
of the braid. -/
theorem iff_isColouredEulerSeries
    {W : PureFiltration (diagramSheaf F (uncolouredClosure w) r)} (hW : W.IsPerverse)
    (h : endColours w (fun _ ↦ 1) = fun _ ↦ 1) : W.IsEulerSeries χ ↔
      IsColouredEulerSeries (AlgebraicClosure ℚ_[ℓ]) (fun _ ↦ 1) w h χ := by
  have he (j a l : ℤ) := (nonempty_page_equiv hW h j a l).some
  let e : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.prodComm ℤ ℤ).trans ((Equiv.neg ℤ).prodCongr (.refl ℤ))
  refine and_congr ⟨fun hf i j l ↦ ?_, fun hf j a l ↦ ?_⟩ (and_left_comm.trans (and_congr ?_
    (and_congr ?_ (forall_congr' fun j ↦ Eq.congr_right ?_))))
  · have he := he (j - l) (-l) (-i)
    rw [neg_neg, neg_neg, sub_neg_eq_add, sub_add_cancel] at he
    exact .equiv he
  · have := hf (-l) (j - a) (-a)
    exact .equiv (he j a l).symm
  · refine exists_congr fun j₀ ↦ forall₂_congr fun j _ ↦ ⟨fun hs i a ↦ ?_, fun hs a l ↦
      (he j a l).toEquiv.subsingleton_congr.2 (hs _ _)⟩
    simpa using (he j a (-i)).toEquiv.subsingleton_congr.1 (hs _ _)
  · exact forall_congr' fun j ↦ (e.subtypeEquiv fun p ↦
      (he j p.1 p.2).toEquiv.nontrivial_congr).set_finite_iff
  · refine (finsum_congr fun p ↦ ?_).trans (finsum_comp_equiv e)
    rw [(he j p.1 p.2).finrank_eq, ← Int.negOnePow_neg]
    rfl

/-- The sheaf of a closed braid has exactly one Euler characteristic. -/
theorem existsUnique {W : PureFiltration (diagramSheaf F (uncolouredClosure w) r)}
    (hW : W.IsPerverse) : ∃! χ, W.IsEulerSeries χ := by
  simpa only [iff_isColouredEulerSeries hW (endColours_const w 1)] using
    existsUnique_isColouredEulerSeries _ _ w (endColours_const w 1)

/-- **The unknot**, as the closure of the trivial braid on one strand, has the Euler characteristic
`(1 + t⁻¹ q) / (1 - q ^ 2)`. -/
theorem exists_nil
    {W : PureFiltration (diagramSheaf F (uncolouredClosure ([] : List (Fin (1 - 1) × Bool))) r)}
    (hW : W.IsPerverse) : ∃ χ, W.IsEulerSeries χ ∧ ∀ j a : ℤ, (χ.coeff j).coeff a =
      if (a = 0 ∧ 0 ≤ j ∧ Even j) ∨ (a = -1 ∧ 1 ≤ j ∧ Odd j) then 1 else 0 := by
  simpa only [iff_isColouredEulerSeries hW rfl] using exists_isColouredEulerSeries_unknot _

/-- **The inverse crossing** of two strands, whose closure is an unknot too. The coefficient of
`q t⁻²` is `-1`. -/
theorem exists_inverse
    {W : PureFiltration (diagramSheaf F (uncolouredClosure [((0 : Fin (2 - 1)), false)]) r)}
    (hW : W.IsPerverse) : ∃ χ, W.IsEulerSeries χ ∧ (χ.coeff 1).coeff (-2) = -1 := by
  simpa only [iff_isColouredEulerSeries hW rfl] using exists_isColouredEulerSeries_negativeLetter _

end WebsterWilliamson.Adic.PureFiltration.IsEulerSeries.Sanity
