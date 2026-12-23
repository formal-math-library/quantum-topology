import Canon.Lemmas.QuantumGroup.DCK.CentralFamily
import Canon.Lemmas.QuantumGroup.DCK.KoszulInstance
import Canon.Lemmas.RingTheory.ExtAlgebra.RegularQuotient
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.RingTheory.Bialgebra.ExtAlgebra.Proofs.SmallQuotient
import Canon.RingTheory.Bialgebra.ExtAlgebra.Statements

/-!
# Finite generation of the cohomology of small quantum groups

* `Bialgebra.finiteType_cohomologyAlgebra_reducedSmallQuantumGroup_proved`: the theorem.
-/

noncomputable section

open CategoryTheory Abelian
open scoped ModuleCat

namespace Bialgebra

open QuantumGroup

/-- **Finite generation of cohomology for small quantum groups.**

Route: the published proof, a special case of the theorem on pointed Hopf algebras, rests on the
spectral sequence of a filtration, its permanent cycles and a criterion of finite generation;
none of these is used.  Departures, by lemma: the small quantum group is the quotient of the
De Concini–Kac algebra `U_ζ` by the central `E_β ^ l`, `F_β ^ l`, `K_i ^ l - 1`, regular in any
order (`Uq.exists_centralFamily`, `Uq.specToSmall_lCenter_generators`); the trivial module has
finite `Ext` over `U_ζ`, by a resolution on the leading PBW basis in place of the cohomology of
the associated graded algebra (`LeadingPBW.hasFiniteExt_augmentationModule`,
`Uq.hasFiniteExt_counitSpec`); each central element gives a class of degree two which spans the
kernel of restriction, in place of the permanent cycles
(`CentralRegular.exists_classes_extFiniteUnder`); the cited graded commutativity is
`Bialgebra.of_mul_of_comm`, and the passage from `H^•(u, M ⊗ M^*)` to `Ext^•(M, M)` is
`Bialgebra.exists_generators_extAlgebra`. -/
theorem finiteType_cohomologyAlgebra_reducedSmallQuantumGroup_proved {I : Type} [Fintype I]
    [DecidableEq I] (C : QuantumGroup.CartanDatum I) (hC : C.IsSemisimple) (l : ℕ) (hl : Odd l)
    (hl3 : 3 ≤ l) (hG2 : C.HasFactorG2 → ¬3 ∣ l) (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) l) :
    let u := C.reducedSmallQuantumGroup ℂ q l
    (∀ (i j : ℕ) (a : Ext (trivialModule ℂ u) (trivialModule ℂ u) i)
        (b : Ext (trivialModule ℂ u) (trivialModule ℂ u) j),
      ExtAlgebra.of i a * ExtAlgebra.of j b =
        (-1 : ℂ) ^ (i * j) • (ExtAlgebra.of j b * ExtAlgebra.of i a)) ∧
    Algebra.FiniteType ℂ (CohomologyAlgebra ℂ u) ∧
      ∀ M : ModuleCat.{0} u, FiniteDimensional ℂ M →
        ∃ (m : ℕ) (g : Fin m → ExtAlgebra M), ∀ x : ExtAlgebra M,
          ∃ a : Fin m → CohomologyAlgebra ℂ u, x = ∑ i, extAction M (a i) * g i := by
  intro u
  refine ⟨fun i j a b => of_mul_of_comm a b, ?_⟩
  have hl1 : 1 < l := by omega
  have hd : ∀ i, l.Coprime (C.d i) := fun i => hC.coprime_d hl hG2 i
  obtain ⟨w, hw⟩ := C.exists_isLongestWord_iff.2 hC.1
  obtain ⟨f, hreg, hpos, hneg, htor, hquot⟩ := Uq.exists_centralFamily hC.1 hl1 hl hd hq hw
  obtain ⟨h1, h2, h3⟩ := Uq.specToSmall_lCenter_generators hC.1 hl1 hl hd hq hw
  have hkill : ∀ i, Uq.specToSmall C q l hC.1 hl1 hl hd hq (f i) = 0 := by
    rintro ((r | r) | i)
    · rw [hpos]
      exact h1 r
    · rw [hneg]
      exact h2 r
    · rw [htor, map_sub, map_one, h3, sub_self]
  have hrank := (C.finrank_reducedSmallQuantumGroup_eq_pow q (Uq.isPrimitiveRoot_pow_d hd hq) hl hl1
    (fun i j hij => by
      have h := Uq.serreExp_le_of_coprime hC.1 hl1 hl hd hij
      have h' := C.cartan_nonpos i j hij
      rw [CartanDatum.serreExp] at h
      omega) hC.1 hw).2
  refine finiteGeneration_of_regularQuotient f hreg _
    (hquot _ (Uq.specToSmall_surjective hC.1 hl1 hl hd hq) hkill hrank) ?_
  have e : (counitAlgHom ℂ u).comp (Uq.specToSmall C q l hC.1 hl1 hl hd hq) =
      Uq.counitSpec ℂ C q :=
    AlgHom.ext fun x => Uq.counit_specToSmall hC.1 hl1 hl hd hq x
  rw [e]
  exact Uq.hasFiniteExt_counitSpec hC.1 (Uq.isGoodValue_of_isPrimitiveRoot hC.1 hl1 hl hd hq) hw

end Bialgebra

end
