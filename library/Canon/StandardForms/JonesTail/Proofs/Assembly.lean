/-
The effective stability theorem from a primitive recursive decorated bracket.
-/
import Canon.ColoredJones.Tail.Proofs.AlternatingStability
import Canon.StandardForms.JonesTail.Proofs.Effective

/-!
# Assembly of the effective stability theorem

Given a primitive recursive function of the code of a diagram that gives the coefficients of its
decorated brackets normalised at the top, both normalisations of the coloured Jones polynomials of
alternating links are stable with computable places and limits.

## Main results

* `StandardForms.JonesTail.stable_and_computable_of_bracketCoeff`.
-/

open scoped Manifold LaurentSeries
open Finset Diagram ColoredJones.Tail Primrec

namespace StandardForms.JonesTail

/-- A coefficient of a polynomial as a Laurent series, at every integer. -/
theorem coeff_ofPowerSeries_polynomial (J : Polynomial ℤ) (e : ℤ) :
    (((J : PowerSeries ℤ) : ℤ⸨X⸩)).coeff e = if e < 0 then 0 else J.coeff e.toNat := by
  rcases lt_or_ge e 0 with he | he
  · rw [if_pos he]
    exact (PowerSeries.coeff_coe _ _).trans (if_pos he)
  · rw [if_neg (not_lt.2 he)]
    refine (PowerSeries.coeff_coe _ _).trans ?_
    rw [if_neg (not_lt.2 he), Polynomial.coeff_coe]
    congr 1
    omega

/-- **Effective stability of both normalisations** from a primitive recursive `g` that gives the
coefficient of `q ^ i` in the normalised decorated bracket of colour `n` of every reduced
alternating code with a component. -/
theorem stable_and_computable_of_bracketCoeff {g : List ℕ × ℕ × ℕ → ℤ} (hg : Primrec g)
    (hspec : ∀ D : Diagram.PD, D.IsAlternating → D.IsReduced →
      0 < D.numCrossings ∨ 0 < D.loops → ∀ n i : ℕ, g (D.codeList, n, i) =
        PowerSeries.coeff (4 * i) (LinkPoly.topNormalised (LinkPoly.decoratedBracket D n))) :
    (∀ f : (D : Diagram.PD) → D.Orientation → ℕ → RatFunc ℚ,
      (f = (fun D o n => LinkPoly.toRatFunc (LinkPoly.coloredJones D o (n + 1))) ∨
        f = fun D o n => LinkPoly.coloredJonesRatio D o (n + 1)) →
      ∃ (N : Diagram.PD → ℕ × ℤ → ℕ) (C : Diagram.PD → ℕ × ℤ → List (ℤ × ℤ))
        (F : Diagram.PD → ℕ × ℤ → List (ℕ × ℤ × ℤ)),
        IsComputableOnDiagrams N ∧ IsComputableOnDiagrams C ∧ IsComputableOnDiagrams F ∧
        ∀ (l : ℕ) [NeZero l]
          (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l),
          L.IsAlternating → ∃ (J : ℕ → Polynomial ℤ) (Φ : ℕ → ℤ⸨X⸩),
            (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
              LinkPoly.IsLowestNormalisation (f D o n) (J n)) ∧
            QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ ∧
            (∀ i : ℕ, QSeries.QTendsto (fun n => HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
              (((J n : PowerSeries ℤ) : ℤ⸨X⸩) -
                ∑ j ∈ Finset.range i, Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)) (Φ i)) ∧
            ∀ (D : Diagram.PD) (o : D.Orientation),
              D.IsDiagramOf o L → D.IsAlternating → D.IsReduced →
              (∀ (i : ℕ) (d : ℤ) (n : ℕ), N D (i, d) ≤ n → ∀ e < d,
                (HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
                  (((J n : PowerSeries ℤ) : ℤ⸨X⸩) - ∑ j ∈ Finset.range i,
                    Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)).coeff e = (Φ i).coeff e) ∧
              (∀ (i : ℕ) (d e x : ℤ),
                (e, x) ∈ C D (i, d) ↔ e < d ∧ x ≠ 0 ∧ (Φ i).coeff e = x) ∧
              ∀ (m : ℕ) (d : ℤ) (i : ℕ) (e x : ℤ), (i, e, x) ∈ F D (m, d) ↔
                i < m ∧ e < d ∧ x ≠ 0 ∧ (PowerSeries.coeff i (PowerSeries.mk Φ)).coeff e = x) ∧
    ∀ (l : ℕ) [NeZero l]
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l),
      L.IsAlternating → ∀ (J₀ J : ℕ → Polynomial ℤ) (Φ₀ Φ : ℕ → ℤ⸨X⸩),
        (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
          LinkPoly.IsLowestNormalisation
              (LinkPoly.toRatFunc (LinkPoly.coloredJones D o (n + 1))) (J₀ n) ∧
            LinkPoly.IsLowestNormalisation (LinkPoly.coloredJonesRatio D o (n + 1)) (J n)) →
        QSeries.IsStableWith (fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ₀ →
        QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ →
          (1 - PowerSeries.X) * PowerSeries.mk Φ =
            PowerSeries.C (1 - HahnSeries.single 1 1) * PowerSeries.mk Φ₀ := by
  set co₀ : List ℕ → ℕ → ℤ → ℤ := fun c n e => if e < 0 then 0 else g (c, n, e.toNat)
  set co₁ : List ℕ → ℕ → ℤ → ℤ := fun c n e =>
    if e < 0 then 0 else ratioCoeff (fun i => g (c, n, i)) n e.toNat
  have hneg : PrimrecPred fun q : List ℕ × ℕ × ℤ => q.2.2 < 0 :=
    primrecRel_int_lt.comp (snd.comp snd) (const 0)
  have hto : Primrec fun q : List ℕ × ℕ × ℤ => q.2.2.toNat := int_toNat.comp (snd.comp snd)
  have hco₀ : Primrec fun q : List ℕ × ℕ × ℤ => co₀ q.1 q.2.1 q.2.2 :=
    Primrec.ite hneg (const 0) (hg.comp (fst.pair ((fst.comp snd).pair hto)))
  have hco₁ : Primrec fun q : List ℕ × ℕ × ℤ => co₁ q.1 q.2.1 q.2.2 :=
    Primrec.ite hneg (const 0) (primrec_ratioCoeff
      (g := fun (q : List ℕ × ℕ × ℤ) i => g (q.1, q.2.1, i))
      (hg.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair snd))).to₂
      (fst.comp snd) hto)
  have hlink : ∀ (l : ℕ) [NeZero l]
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l),
      L.IsAlternating → ∃ J₀ J : ℕ → Polynomial ℤ,
        (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
          LinkPoly.IsLowestNormalisation
              (LinkPoly.toRatFunc (LinkPoly.coloredJones D o (n + 1))) (J₀ n) ∧
            LinkPoly.IsLowestNormalisation (LinkPoly.coloredJonesRatio D o (n + 1)) (J n)) ∧
        (∀ k, IsKStable k fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩)) ∧
        (∀ k, IsKStable k fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) ∧
        ∀ (D : Diagram.PD) (o : D.Orientation),
          D.IsDiagramOf o L → D.IsAlternating → D.IsReduced →
          (∀ n e, co₀ D.codeList n e = ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩).coeff e) ∧
          (∀ n e, co₁ D.codeList n e = ((J n : PowerSeries ℤ) : ℤ⸨X⸩).coeff e) ∧
          ∀ k, StableFrom k (diagramThreshold D.numCrossings D.loops k)
              (fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩)) ∧
            StableFrom k (diagramThreshold D.numCrossings D.loops k)
              (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) := by
    intro l _ L hL
    obtain ⟨J₀, J, hnorm, hs₀, hs, -, -, -⟩ := ColoredJones.stable_of_isAlternating_proved L hL
    refine ⟨J₀, J, hnorm, fun k => (isKStable_iff k).1 (hs₀ k),
      fun k => (isKStable_iff k).1 (hs k), fun D o hD ha hr => ?_⟩
    obtain ⟨P₀, P, hP, hmul, hcoef, hst⟩ :=
      exists_normalisations_stableFrom o ha hr hD.pos_numCrossings_or_loops
    obtain rfl : J₀ = P₀ :=
      funext fun n => isLowestNormalisation_unique (hnorm D o hD n).1 (hP n).1
    obtain rfl : J = P :=
      funext fun n => isLowestNormalisation_unique (hnorm D o hD n).2 (hP n).2
    have hgJ : ∀ n, (fun i => g (D.codeList, n, i)) = (J₀ n).coeff := fun n =>
      funext fun i => (hspec D ha hr hD.pos_numCrossings_or_loops n i).trans (hcoef n i).symm
    refine ⟨fun n e => ?_, fun n e => ?_, hst⟩
    · simp only [co₀, coeff_ofPowerSeries_polynomial, ← hgJ n]
    · simp only [co₁, coeff_ofPowerSeries_polynomial, hgJ n]
      rw [ratioCoeff_eq (hmul n)]
  refine ⟨fun f hf => ?_, fun l _ L hL J₀ J Φ₀ Φ hJ hΦ₀ hΦ => ?_⟩
  · rcases hf with rfl | rfl
    · refine exists_effective hco₀ _ fun l _ L hL => ?_
      obtain ⟨J₀, J, hnorm, hk₀, -, hD⟩ := hlink l L hL
      obtain ⟨-, ⟨Φ, hΦ, -⟩, hlim⟩ := isStable_limits hk₀
      exact ⟨J₀, Φ, fun D o h n => (hnorm D o h n).1, hΦ, fun i => (hlim Φ hΦ i).2,
        fun D o h ha hr => ⟨(hD D o h ha hr).1, fun k => ((hD D o h ha hr).2.2 k).1⟩⟩
    · refine exists_effective hco₁ _ fun l _ L hL => ?_
      obtain ⟨J₀, J, hnorm, -, hk, hD⟩ := hlink l L hL
      obtain ⟨-, ⟨Φ, hΦ, -⟩, hlim⟩ := isStable_limits hk
      exact ⟨J, Φ, fun D o h n => (hnorm D o h n).2, hΦ, fun i => (hlim Φ hΦ i).2,
        fun D o h ha hr => ⟨(hD D o h ha hr).2.1, fun k => ((hD D o h ha hr).2.2 k).2⟩⟩
  · obtain ⟨P₀, P, hnorm, hs₀, -, -, ⟨Ψ₀, hΨ₀, hrel⟩, -⟩ :=
      ColoredJones.stable_of_isAlternating_proved L hL
    obtain ⟨D, o, hD, -⟩ := id hL
    obtain rfl : J₀ = P₀ :=
      funext fun n => isLowestNormalisation_unique (hJ D o hD n).1 (hnorm D o hD n).1
    obtain rfl : J = P :=
      funext fun n => isLowestNormalisation_unique (hJ D o hD n).2 (hnorm D o hD n).2
    obtain ⟨-, hu, -⟩ := isStable_limits fun k => (isKStable_iff k).1 (hs₀ k)
    rw [hu.unique hΦ₀ hΨ₀]
    exact hrel Φ hΦ

end StandardForms.JonesTail
