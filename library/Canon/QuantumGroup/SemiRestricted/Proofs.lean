import Canon.Lemmas.FurtherNotions.UnrolledGenerators
import Canon.Lemmas.FurtherNotions.UnrolledPeriodicity
import Canon.Lemmas.QuantumGroup.UnrolledPeriodic
import Canon.QuantumGroup.SemiRestricted.Statements

/-!
# Proof that the weight modules of the unrolled `sl(2)` are relative spherical

The clauses of the statement are lemmas of the file on the orbits of simple weight modules.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory RelativeModular
open scoped TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

open WeightModuleB

/-- The weight modules of the unrolled quantum group of `sl(2)` at `q = exp (π i / r)` form a
relative `ℂ / 2ℤ`-spherical category.

Route: Costantino, Geer and Patureau-Mirand, Subsection 6.3 of their paper on surgery invariants
from non-semisimple categories, one condition after the other. The generators and relations are
those of the presentation (`FurtherNotions.UnrolledSl2.adjoin_generators`). The classes of modules with
all weights in a class form a grading (`WeightModuleB.isGrading_hasDegree`,
`WeightModuleB.exists_decomposition`), and the image of `ℤ` is small and symmetric
(`WeightModuleB.isSmallSymmetric_range_intCast`). The source's Lemma 7.1, semisimplicity in a
generic degree, is `WeightModuleB.exists_bicone_typicalModule`, and gives the simple objects
(`WeightModuleB.isSimple_iff_simple_and`). For the ambidextrous pair the source cites Geer,
Patureau-Mirand and Turaev: here it is `SemiRestricted.exists_modifiedDim`, by the modified trace on
projective modules. Shifts by the one-dimensional modules are
`WeightModuleB.nonempty_oneDimModule_tensor_typicalModule_iso`, and their orbits
`WeightModuleB.existsUnique_iso_oneDimModule_tensor_typicalModule`; with the half-braidings of the
R-matrix these modules are a free realisation of the integers
(`FurtherNotions.UnrolledSl2.isCentralRealization_oneDimModule`).

Departure: the law of the weight `r⁻²` is proved from the decomposition of `V_α ⊗ V_β` into `r`
different modules `V_γ` (`FurtherNotions.UnrolledSl2.finsum_finrank_hom`). -/
theorem isRelativeSpherical_weightModule_proved (r : ℕ) [NeZero r] (_hr : 2 ≤ r) :
    let X : Set (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ _)
    let E : UnrolledSl2 ℂ (rootQ r) := unrolledGenerator 0
    let F : UnrolledSl2 ℂ (rootQ r) := unrolledGenerator 1
    let K : UnrolledSl2 ℂ (rootQ r) := unrolledGenerator 2
    let K' : UnrolledSl2 ℂ (rootQ r) := unrolledGenerator 3
    let H : UnrolledSl2 ℂ (rootQ r) := unrolledGenerator 4
    let ψ : DoubleDualIso (WeightModuleB r) :=
      ⟨PivotalCategoryB.pivotalIso, PivotalCategoryB.pivotalIso_naturality⟩
    (Algebra.adjoin ℂ {E, F, K, K', H} = ⊤ ∧ K * K' = 1 ∧ K' * K = 1 ∧ H * K = K * H ∧
      K * E = CGP.qPow r 2 • (E * K) ∧ K * F = CGP.qPow r (-2) • (F * K) ∧
      H * E - E * H = (2 : ℂ) • E ∧ H * F - F * H = (-2 : ℂ) • F ∧
      E * F - F * E = (CGP.qBrace r 1)⁻¹ • (K - K') ∧
      Coalgebra.comul (R := ℂ) E = 1 ⊗ₜ E + E ⊗ₜ K ∧
      Coalgebra.comul (R := ℂ) F = K' ⊗ₜ F + F ⊗ₜ 1 ∧ IsGroupLikeElem ℂ K ∧ IsGroupLikeElem ℂ K' ∧
      Coalgebra.comul (R := ℂ) H = H ⊗ₜ 1 + 1 ⊗ₜ H ∧
      (∀ V : WeightModuleB r, V.obj.ρ E ^ r = 0 ∧ V.obj.ρ F ^ r = 0) ∧
      (∀ (α : ℂ) (i : Fin r), (typicalModule r α).obj.ρ K (Pi.single i 1) =
        CGP.qPow r (α + r - 1 - 2 * (i : ℕ)) • (Pi.single i 1 : Fin r → ℂ)) ∧
      (∀ x, K ^ r * x = x * K ^ r) ∧ IsGroupLikeElem ℂ (K ^ r)) ∧
    (∀ V : WeightModuleB r, ∃ (n : ℕ) (g : Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (W : Fin n → WeightModuleB r) (b : Bicone W),
        b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, WeightModuleB.hasDegree r (g i) (W i)) ∧
    (∀ α : ℂ, WeightModuleB.hasDegree r ((α + r - 1 : ℂ) : ℂ ⧸ _) (typicalModule r α)) ∧
    (∀ α β : ℂ, Nonempty (typicalModule r α ≅ typicalModule r β) → α = β) ∧
    (∃ (D : FurtherTheory.BasicData ℂ fun α : {α : ℂ // ∀ n : ℤ, α ≠ n} => typicalModule r α)
      (d : WeightModuleB r → ℂ),
      IsPeriodicRelativeSpherical D (WeightModuleB.hasDegree r) X
          (.ofObj fun t : ℤ => (Center.ofBraided (WeightModuleB r)).obj (oneDimModule r (2 * t)))
          d (fun _ => ((r : ℂ) ^ 2)⁻¹) ∧
        (∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
          d (typicalModule r α) =
            (-1) ^ (r - 1) * r * CGP.qBrace r α / CGP.qBrace r (r * α)) ∧
        ∀ V W : WeightModuleB r, IsGenericSimple ℂ (WeightModuleB.hasDegree r) X V →
          IsGenericSimple ℂ (WeightModuleB.hasDegree r) X W →
            d V ≠ 0 ∧ (Nonempty (V ≅ W) → d V = d W) ∧ d (Vᘁ : WeightModuleB r) = d V ∧
              ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : ℂ),
                ψ.partialTracePlus f = a • 𝟙 V → ψ.partialTraceMinus f = b • 𝟙 W →
                  d V * a = d W * b) ∧
    (∀ g, g ∉ X → ∀ V : WeightModuleB r, WeightModuleB.hasDegree r g V →
      (ModifiedTrace.IsSimple ℂ V ↔ Simple V) ∧
        (Simple V ↔ ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ ((α + r - 1 : ℂ) : ℂ ⧸ _) = g ∧
          Nonempty (V ≅ typicalModule r α))) ∧
    (∀ (t : ℤ) (α : ℂ),
      Nonempty (oneDimModule r (2 * t) ⊗ typicalModule r α ≅ typicalModule r (α + 2 * r * t))) ∧
    ∀ α γ : ℂ, ((γ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = (α + r - 1 : ℂ) →
      ∃! i : Fin r, ∃ t : ℤ, Nonempty
        (typicalModule r γ ≅ oneDimModule r (2 * t) ⊗ typicalModule r (α + 2 * (i : ℕ))) := by
  refine ⟨⟨FurtherNotions.UnrolledSl2.adjoin_generators, K_mul_Kinv, Kinv_mul_K, H_mul_K,
      FurtherNotions.UnrolledSl2.K_mul_E, FurtherNotions.UnrolledSl2.K_mul_F, H_mul_E_sub, H_mul_F_sub,
      FurtherNotions.UnrolledSl2.E_mul_F_sub, comul_E, comul_F, isGroupLikeElem_K, isGroupLikeElem_Kinv,
      comul_H, fun V => ⟨V.E_pow, V.F_pow⟩, fun α i => highestWeightRep_K_single _ i,
      K_pow_comm (NeZero.ne r), isGroupLikeElem_K.pow⟩, exists_decomposition,
    fun α => (hasDegree_typicalModule_iff α _).2 rfl, fun α β ⟨e⟩ => eq_of_typicalModule_iso e, ?_,
    fun g hg V hV => isSimple_iff_simple_and hg hV,
    fun t α => nonempty_oneDimModule_tensor_typicalModule_iso α (2 * t) (by push_cast; ring),
    fun α γ h => existsUnique_iso_oneDimModule_tensor_typicalModule h⟩
  obtain ⟨D⟩ := nonempty_basicData_typicalModule (r := r)
  obtain ⟨d, hd, h⟩ := SemiRestricted.exists_modifiedDim (r := r)
  have hp := isPairwiseAmbidextrous (fun V hV => (h V hV).2.1) fun V W hV hW f a b ha hb =>
    ((h V hV).2.2 W hW).2 f a b ((partialTracePlus_eq f).symm.trans ha)
      ((partialTraceMinus_eq f).symm.trans hb)
  have hplus {V W : WeightModuleB r} (f : V ⊗ W ⟶ V ⊗ W) :
      TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso f =
        DoubleDualIso.partialTracePlus
          ⟨PivotalCategoryB.pivotalIso, PivotalCategoryB.pivotalIso_naturality⟩ f := by
    dsimp only [TensorCat.partialTracePlus, DoubleDualIso.partialTracePlus,
      PivotalCategoryB.pivotalNatIso, NatIso.ofComponents_hom_app]
    monoidal
  have hminus {V W : WeightModuleB r} (f : V ⊗ W ⟶ V ⊗ W) :
      TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso f =
        DoubleDualIso.partialTraceMinus
          ⟨PivotalCategoryB.pivotalIso, PivotalCategoryB.pivotalIso_naturality⟩ f := by
    dsimp only [TensorCat.partialTraceMinus, DoubleDualIso.partialTraceMinus,
      PivotalCategoryB.pivotalNatIso, NatIso.ofComponents_inv_app]
    monoidal
  refine ⟨D, d, ?_, hd, fun V W hV hW => ⟨(h V hV).1, ((h V hV).2.2 W hW).1, (h V hV).2.1,
    fun f a b ha hb => hp.mul_eq_mul hV hW f ((hplus f).trans ha) ((hminus f).trans hb)⟩⟩
  exact {
    unit_simple := isSimple_tensorUnit
    grading := isGrading_hasDegree
    unit_mem := FurtherNotions.UnrolledSl2.hasDegree_tensorUnit
    small := isSmallSymmetric_range_intCast
    isTrivalentAmbidextrous := exists_iso_typicalModule_eq (r := r) ▸ hp.isTrivalentAmbidextrous
    exists_bicone := fun _ => exists_bicone_of_hasDegree
    dim_ne_zero := fun _ _ α _ => (h _ (isGenericSimple_iff.2 ⟨α, ⟨.refl _⟩⟩)).1
    exists_realization := ⟨ℤ, _, _, FurtherNotions.UnrolledSl2.isCentralRealization_oneDimModule, rfl,
      hasDegree_oneDimModule_two_mul⟩
    dim_translate := by
      rintro α β _ ⟨t⟩ ⟨e⟩
      have hr := NeZero.ne r
      have h1 : (α : ℂ) = β + (2 * t : ℤ) * r := eq_of_typicalModule_iso
        (e ≪≫ (nonempty_oneDimModule_tensor_typicalModule_iso _ (2 * t) rfl).some)
      have h2 : (r * α : ℂ) = r * β + (2 * (t * r) : ℤ) * r := by
        rw [h1]
        push_cast
        ring
      rw [hd _ α.2, hd _ β.2, h2, h1, qBrace_add_intCast_mul hr, qBrace_add_intCast_mul hr,
        (even_two_mul _).neg_one_zpow, (even_two_mul _).neg_one_zpow, one_mul, one_mul]
    weight_translate := fun _ _ _ _ _ => rfl
    weight_star := fun _ => rfl
    exists_representatives := by
      simp only [ObjectProperty.ofObj_iff, exists_exists_eq_and]
      exact FurtherNotions.UnrolledSl2.exists_representatives }

end UnrolledSl2

end QuantumGroup
