/-
Proof of the theorem on the centre of the skein algebra at a root of unity.
-/
import Canon.Skein.Structure.Statements
import Canon.Lemmas.Skein.Centre.ClosedEvenModel
import Canon.Lemmas.Skein.Centre.PuncturedAdjoin

/-!
# The centre of the skein algebra at a root of unity: proof

`Skein.SkeinAlgebra.exists_center_eq_adjoin_of_isOfType` reduces the statement to the closed
surfaces of genus at least two with `4` dividing the order of the root of unity
(`Skein.SkeinAlgebra.center_eq_adjoin_image_evenSubmodule_of_isOfType_closed`) and the punctured
surfaces of negative Euler characteristic
(`Skein.SkeinAlgebra.center_eq_adjoin_of_isOfType_punctured`).
-/

open scoped Manifold ContDiff

namespace Skein

attribute [local instance 2000] ContMDiffAdd.toIsManifold

/-- Route: the proof of Frohman, Kania-Bartoszyńska and Lê (Theorem 4.1).  For the results it
uses: simple diagrams are a basis of the skein algebra by
`Skein.exists_basis_curveClass_smoothMulticurveClass`; the homomorphism and its central values
(their Theorem 3.8) are `Skein.KCF.exists_algHom_isChebyshevFrobenius`,
`Skein.KCF.mem_center_of_isChebyshevFrobenius` and
`Skein.KCF.map_mem_center_of_mem_evenSubmodule`; peripheral loops are central by
`Skein.curveClass_mem_center_of_isPeripheralLoop`.

Punctured surfaces (their Lemma 4.4): the sphere with fewer than three punctures is
`Skein.SkeinAlgebra.center_eq_adjoin_union_of_isOfType_genus_zero`; otherwise an ideal
triangulation is `Surface.IsOfType.exists_idealTriangulation_isSmooth`, leading terms are those
of the quantum trace, `Skein.IsFaceTrace.hasLeading_curveClass`, and the step from Proposition
3.11 and the corner numbers is `Surface.exists_cornerNumbers_of_forall_dvd_edgeForm`, the even
case with `Surface.IsMulticurve.isEvenDiagram_of_sign` for their formula (3.17).

Closed surfaces: the sphere as above, the torus
`Skein.SkeinAlgebra.center_eq_adjoin_of_isOfType_torus` for the product-to-sum formula they
cite.  In genus at least two their Theorem 3.19 is
`Skein.exists_diffeo_forall_mem_coneVectors`, Lemmas 4.5 and 4.6 are
`Skein.GradedDomain.center_le_of_leading_lift`, Proposition 4.9, with the count of crossings in
the annuli that it quotes, is
`Skein.exists_curveClass_image_val_mul_sub_smul_mem_span_and_swap`, Lemma 4.8 and Proposition
4.11 are `Surface.PantsPattern.exists_mem_coneVectors_coneKey_nsmul_eq` when `4` does not divide
the order, and `Surface.PantsPattern.exists_mem_coneVectors_coneKey_nsmul_eq_of_four_mul` when it
does, where `Surface.PantsPattern.exists_colouring_of_forall_dvd_edgeForm` stands for Lemma 4.10.

Departures: the lead terms are exponents in the quantum torus of the edge numbers, in place of a
total order on the edges; in genus at least two Dehn–Thurston coordinates are replaced by edge
numbers of a triangulation along a pants pattern, no associated graded algebra is formed, and
the parity of the intersection numbers comes from a two-colouring of the complement. -/
theorem SkeinAlgebra.center_eq_adjoin_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) {g p : ℕ} (hF : Surface.IsOfType F g 0 p) (ζ : ℂˣ)
    (hζ : IsOfFinOrder ζ) :
    ∃ Ch : SkeinModule (thickenedOrientation o) ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2) →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ,
      IsChebyshevFrobenius (orderOf (ζ ^ 4)) Ch.toLinearMap ∧
      (¬ 4 ∣ orderOf ζ → Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) =
        Algebra.adjoin ℂ (Set.range Ch ∪
          curveClass o ℂ ζ '' {C | Surface.IsPeripheralLoop C})) ∧
      (4 ∣ orderOf ζ → Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) =
        Algebra.adjoin ℂ (Ch '' evenSubmodule o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2) ∪
          curveClass o ℂ ζ '' {C | Surface.IsPeripheralLoop C})) :=
  SkeinAlgebra.exists_center_eq_adjoin_of_isOfType o hF ζ hζ
    (fun hp hg h4 Ch hCh => by
      subst hp
      rw [SkeinAlgebra.center_eq_adjoin_image_evenSubmodule_of_isOfType_closed o hF hg ζ hζ h4 Ch
        hCh]
      exact Algebra.adjoin_mono Set.subset_union_left)
    fun hp hgp Ch hCh =>
      ⟨fun h4 => ((SkeinAlgebra.center_eq_adjoin_of_isOfType_punctured o hF hp hgp ζ hζ Ch hCh).1
          h4).le,
        fun h4 => ((SkeinAlgebra.center_eq_adjoin_of_isOfType_punctured o hF hp hgp ζ hζ Ch hCh).2
          h4).le⟩

end Skein
