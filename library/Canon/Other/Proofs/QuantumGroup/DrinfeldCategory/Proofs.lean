import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Equivalence
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.TensorCoherence
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.TwistData
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.DrinfeldValue
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.DrinfeldSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.Existence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Existence
import Canon.Other.Proofs.Lemmas.QuantumGroup.NormalisedForm
import Canon.Other.Proofs.Category.TensorEquivalence
import Canon.Other.Proofs.FiniteType.Associator.Series
import Canon.Other.Proofs.QuantumGroup.DrinfeldCategory
import Canon.Other.Proofs.QuantumGroup.FormalParameter
import Canon.Other.Proofs.QuantumGroup.NormalisedForm
import Canon.Other.Proofs.QuantumGroup.RootDatum.Reductive
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Braiding

/-!
# Proof of the Kohno–Drinfeld theorem
-/

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace Canon.WeightRepresentation

open QuantumGroup FormalQuantumGroup SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] endAlgebra

/-- The Kohno–Drinfeld theorem: the Drinfeld category of a reductive group is braided tensor
equivalent to the weight representations of the quantum group.

Route: the source derives the theorem from the isomorphism of `U_ℏ` with `U(g)[[ℏ]]` given by
Whitehead's lemmas (`IsFormalDeformation.exists_lieHom_lift`, with the weights kept
`exists_envelopingHopf`), under which the coproduct is a twist of the classical one
(`exists_trivialised_hopf`), and from Drinfeld's uniqueness up to twist
(`IsTrivialisedHopf.exists_gauge_eq`), which gauges that twist to the KZ associator
(`isDrinfeldSeries_kzSeries`) and the R-matrix to `exp (ℏt/2)`; together they are
`EnvelopingTrivialisation.exists_twistData`. It gives the functor
(`EnvelopingTrivialisation.deformFunctor`) and its tensor structure
(`EnvelopingTrivialisation.exists_tensorComparison`), and `braidedTensorEquivalent_deform` is the
equivalence. The two categories exist by `IsNormalisedForm.exists_isDrinfeldCategory` and
`exists_braidedCategory_expPairing`. Departure: for a reductive group the Casimir tensor is split
into that of the semisimple part and a form on weights that vanishes on the roots
(`exists_casimirTensor_pairAction`), which enters only the Cartan part of the braiding. -/
theorem kohno_drinfeld_proved {I : Type} {D : CartanDatum I} {X : Type} [AddCommGroup X]
    (R : RootDatum D X) (hR : R.IsReductive) (L : ℕ) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℂ)
    (hB : R.IsNormalisedForm L B) :
    (∃ (M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)))
      (b : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) _ M),
        IsDrinfeldCategory ((2 : ℂ) • B) FiniteType.kzSeries M b) ∧
    (∃ b' : BraidedCategory (WeightRepresentation R (formalExp ((L : ℂ)⁻¹))),
      ∀ V W, IsRMatrixBraiding (expPairing B) (b'.braiding V W).hom) ∧
    ∀ (M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)))
      (b : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) _ M)
      (b' : BraidedCategory (WeightRepresentation R (formalExp ((L : ℂ)⁻¹)))),
      IsDrinfeldCategory ((2 : ℂ) • B) FiniteType.kzSeries M b →
      (∀ V W, IsRMatrixBraiding (expPairing B) (b'.braiding V W).hom) →
        @BraidedTensorEquivalent (PowerSeries ℂ) _ (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ))
          _ _ _ M (WeightRepresentation R (formalExp ((L : ℂ)⁻¹))) _ _ _ _ b b' := by
  refine ⟨hB.exists_isDrinfeldCategory hR,
    exists_braidedCategory_expPairing R hR.finiteType L B hB, fun M b b' hM hb' => ?_⟩
  classical
  have := hR.free
  have := hR.finiteType.1
  let _ := Fintype.ofFinite I
  have hD := hR.finiteType
  have hs : ∀ μ ν, ((2 : ℂ) • B) μ ν = ((2 : ℂ) • B) ν μ := fun μ ν => by simp [hB.1 μ ν]
  have hinv : ∀ i μ ν, ((2 : ℂ) • B) (R.reflection i μ) (R.reflection i ν) = ((2 : ℂ) • B) μ ν :=
    fun i μ ν => by simp [hB.reflection_invariant i μ ν]
  obtain ⟨B', t, hsymm, hBinv, hw, ht, hts, hti, hΩ⟩ :=
    exists_casimirTensor_pairAction hD hs hB.injective_two_smul hinv
  let d : I → ℂˣ := fun i => Units.mk0 (2 * D.d i / L)
    (div_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (D.d_pos i).ne'))
      (hB.cast_ne_zero i))
  have hd : ∀ i j, (d i : ℂ) * (D.a i j : ℂ) = d j * (D.a j i : ℂ) := fun i j => by
    have h := congrArg (Int.cast : ℤ → ℂ) (D.symmetrizable i j)
    push_cast at h
    simp only [d, Units.val_mk0]
    linear_combination (2 / (L : ℂ)) * h
  have := SerreAlgebra.finiteDimensional (k := ℂ) hD
  have hinj : Function.Injective B' := (injective_iff_map_eq_zero B').2 fun y hy => by
    have h0 : B'.flip y = 0 := LinearMap.ext fun x => by
      rw [LinearMap.flip_apply, hsymm]; exact LinearMap.congr_fun hy x
    have := ht y
    rw [h0] at this
    simpa using this.symm
  have hnd : Function.Bijective B' :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj⟩
  have hdB : ∀ i, (d i : ℂ) * B' (genE ℂ (Matrix.of D.a) i) (genF ℂ (Matrix.of D.a) i) = 1 :=
    fun i => by
      rw [hw, hB.formWeight_two_smul]
      have := hB.cast_ne_zero i
      have hdi : (D.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos i).ne'
      simp [d]; field_simp
  obtain ⟨τ, F, Rm, E, hT, hcomul, -, ⟨R', hR', hRm⟩, hFw, -, hE, hΦ, hgauge⟩ :=
    EnvelopingTrivialisation.exists_twistData hD hd hsymm hBinv hnd hdB ht
      FiniteType.isDrinfeldSeries_kzSeries
  have hq : ∀ i, formalExp ((L : ℂ)⁻¹) ^ D.d i = FormalQuantumGroup.q d i := fun i => by
    rw [← formalExp_pow_eq_q (c := 2 / (L : ℂ)) (fun i => by simp only [d, Units.val_mk0]; ring) i]
    congr 2
    simp [div_eq_mul_inv]
  have hper := fun i μ ν => centralForm_add_root hD hinv (B := (2 : ℂ) • B) i μ ν
  have hper' : ∀ i μ ν, centralForm R hD ((2 : ℂ) • B) μ (ν + R.root i) =
      centralForm R hD ((2 : ℂ) • B) μ ν := fun i μ ν => by
    rw [centralForm_symm hD hs hB.injective_two_smul hinv, hper,
      centralForm_symm hD hs hB.injective_two_smul hinv]
  have htq := ht.isQuasitriangularTensor hsymm hBinv hinj
  obtain ⟨E', Φ', -, hΦ', -, hskew⟩ :=
    FiniteType.isDrinfeldSeries_kzSeries.exists_isHexagonPair htq
  have hswap : FiniteType.legUnit ![some 1, some 0] E = E :=
    Units.ext (by rw [FiniteType.coe_legUnit, hE, FiniteType.legMapSeries_swap_halfExp htq])
  have hgA : FiniteType.gaugedAssociator F = Φ' := Units.ext (hΦ.trans hΦ'.symm)
  have hFc : ∀ (i : I) n, Commute
      (FiniteType.leg (0 : Fin 2) (Classical.serreGen D ℂ (.H i)) +
        FiniteType.leg 1 (Classical.serreGen D ℂ (.H i)))
      (PowerSeries.coeff n F.val) := fun i n =>
    (Fin.sum_univ_two (fun a : Fin 2 => FiniteType.leg (k := ℂ) a
      (Classical.serreGen D ℂ (.H i)))) ▸
      ((FiniteType.HighestPair.mem_weightZero D ℂ).1 (hFw n) i)
  obtain ⟨J, hnat, hunit, hassoc, hbraid⟩ :=
    τ.exists_tensorComparison hD hq hcomul hFc hd hT.counit_right hT.counit_left hR' hRm.symm hE
      hgauge hswap hΦ (by rw [hgA]; exact Units.ext hskew) (R := R)
  refine braidedTensorEquivalent_deform τ hD hq hper hper' hΩ J hnat hunit hassoc
    (fun V W P hP μ u hu hE ν y hy => ?_) (fun hI => ?_) hM hb'
  · refine (congrArg _
      (hbraid V W P hP μ u hu hE ν y hy)).trans ?_
    refine (smul_smul _ _ _).trans (congrArg (fun r : PowerSeries ℂ => r • _) ?_)
    rw [expPairing, ← Units.val_mul, ← formalExp_add, centralForm]
    congr 2
    have e : ∀ j, rootCoefficient R hD μ j * (R.coroot j ν : ℂ) / formWeight R ((2 : ℂ) • B) j =
        rootCoefficient R hD μ j * (R.coroot j ν : ℂ) * d j := fun j => by
      rw [hB.formWeight_two_smul]
      simp [d, div_div_eq_mul_div]
      ring
    simp only [e, LinearMap.smul_apply, smul_eq_mul]
    norm_num
    ring
  · obtain ⟨i⟩ := hI
    exact formalExp_pow_ne_one (inv_ne_zero (hB.cast_ne_zero i))

end Canon.WeightRepresentation
