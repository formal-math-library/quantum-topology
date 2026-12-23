/-
The conjecture of Oblomkov, Rasmussen and Shende for smooth germs.
-/
import Canon.Lemmas.Soergel.Yified.Lefschetz.Values
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Puiseux
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Closure
import Canon.PlaneCurve.WeightSeries.Proofs.Reduction

/-!
# Smooth germs

The link of a germ of multiplicity `n` is the closure of a braid on `n` strands, so that of a
smooth germ is the closure of the one braid on one strand, whose reduced homology is that of the
unknot.  The Hilbert scheme side of a smooth germ is known, so the conjecture holds for it.

## Main results

* `ConjectureProofs.ORS.exists_word_of_isOrder`: a word on as many strands as the multiplicity.
* `ConjectureProofs.ORS.oblomkovRasmussenShende_of_order_eq_one`: the conjecture for smooth
  germs.
-/

open scoped Manifold
open LaurentPolynomial (T C)
open Soergel PlaneCurve SkeinStructure.PlaneCurve

noncomputable section

namespace ConjectureProofs.ORS

variable {f : convergentSeries}

/-- The link of a reduced germ is the closure of a word on as many strands as the multiplicity. -/
theorem exists_word_of_isOrder (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0)
    (hf : Squarefree f) {d : ℕ} (hd : SkeinStructure.PlaneCurve.IsOrder f d) :
    ∃ (n : ℕ) (L : SphereLink n.succ) (w : List (Fin (d - 1) × Bool)) (K : SpaceLink n.succ),
      IsSingularityLink f L ∧ Braid.IsClosure (Braid.BraidGroup.mk d (FreeGroup.mk w)) K ∧
        K.toSphere.Equivalent L := by
  obtain ⟨u, hu, hform⟩ := exists_unit_form_ne_zero hd
  obtain ⟨S, hc, hp, -⟩ := exists_rootSystem_of_form_ne_zero hf0 hf hd hu hform
  obtain ⟨β, hβ⟩ := S.exists_hasBraid
  obtain ⟨W, hW⟩ := Braid.BraidGroup.mk_surjective d β
  obtain ⟨w, rfl⟩ := Quot.exists_rep W
  obtain ⟨n, L, hL⟩ := exists_isSingularityLink hf.ne_zero hf0
  obtain ⟨K, hK, hKL⟩ := exists_isClosure_equivalent hu hc hp hβ hL
  exact ⟨n, L, w, K, hL, hW.symm ▸ hK, hKL.symm⟩

/-- The series of the empty word on one strand is `1`. -/
theorem reducedPoincareSeries_one_strand : reducedPoincareSeries ℚ 1 [] 0 = 1 := by
  refine HahnSeries.ext (funext fun j => ?_)
  rw [coeff_reducedPoincareSeries, finsum_eq_single _ ((0, 0) : ℤ × ℤ) fun x hx => by
    rw [finrank_reducedPiece_unknot, if_neg (fun h => hx (by simp_all [Prod.ext_iff])), zero_smul],
    finrank_reducedPiece_unknot]
  by_cases h : j = 0 <;> simp [h, HahnSeries.coeff_one]

/-- **The conjecture of Oblomkov, Rasmussen and Shende for smooth germs**: the case of multiplicity
one, with the whole conclusion of the conjecture. -/
theorem oblomkovRasmussenShende_of_order_eq_one
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f)
    (h1 : (f : MvPowerSeries (Fin 2) ℂ).order = 1) :
    (∃ (n : ℕ) (L : SphereLink n.succ) (s : ℕ) (w : List (Fin (s - 1) × Bool))
        (K : SpaceLink n.succ),
      IsSingularityLink f L ∧ Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K ∧
        K.toSphere.Equivalent L) ∧
    ∀ (n : ℕ) (L : SphereLink n.succ) (s : ℕ) (w : List (Fin (s - 1) × Bool))
        (K : SpaceLink n.succ) (r : Fin s),
      IsSingularityLink f L → Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K →
        K.toSphere.Equivalent L →
        HahnSeries.C (1 + C (T 2) * T 1) * reducedPoincareSeries ℚ s w r =
          HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) *
            nestedWeightSeries f := by
  obtain ⟨d, hd⟩ := exists_isOrder hf.ne_zero
  obtain rfl : d = 1 := by
    have h' : (f : MvPowerSeries (Fin 2) ℂ).order = d := by
      refine MvPowerSeries.order_eq_nat.2 ⟨?_, fun e he => hd.1 e ?_⟩
      · obtain ⟨e, he, hne⟩ := hd.2
        exact ⟨e, hne, by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; exact he⟩
      · rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at he
    exact_mod_cast h'.symm.trans h1
  obtain ⟨n, L, w, K, hL, hK, hKL⟩ := exists_word_of_isOrder hf0 hf hd
  obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => x.1.elim0
  refine conjecture_of_identityFor hf0 hf hL hK hKL (r₀ := 0) ?_
  rw [IdentityFor, reducedPoincareSeries_one_strand, mul_one]
  exact ((oblomkovShende_of_oblomkovRasmussenShende_proved f hf0 hf).2.2.2.2.2.1 h1).symm

end ConjectureProofs.ORS
