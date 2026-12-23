import Canon.Lemmas.StandardForms.LawrenceKrammer.BoundaryPairs
import Canon.Lemmas.StandardForms.LawrenceKrammer.Covering
import Canon.StandardForms.LawrenceKrammer.Proofs.Transported
import Canon.StandardForms.LawrenceKrammer.Statements

/-!
# The matrices of the Lawrence–Krammer representation for arbitrary punctures: the proof

The covering facts are read off winding numbers; the module, the braids and the matrices are
transported from the disc with its standard punctures.
-/

namespace StandardForms.LawrenceKrammer

open Braid

/-- **Bigelow's matrices** (Theorem 4.1) for an arbitrary set of punctures of the unit disc.

Route: the published proof (Bigelow, Section 4) cites no numbered result outside the section: a
two-complex homotopy equivalent to the configuration space, its kernel, standard forks and pairing
with noodles. Departure: no two-complex, forks or noodles. (1) For the disc with its standard
punctures the module and the matrices are those of `Braid.coverHomologyRep_halfTwist_proved`. (2) A
boundary-fixing homeomorphism carrying the standard punctures onto `P` exists
(`Braid.exists_isPunctureMap`) and lifts to the covers (`Braid.IsPunctureMap.exists_coverEquiv`), so
it carries freeness, rank, basis and action to `P` (`free_rank_coverHomology`,
`exists_artinIso_basis`). (3) Artin's group maps isomorphically onto the braid group of the standard
disc, injectively by the faithful Krammer vector (`Braid.exists_braidGroup_hom_bijective`);
conjugation gives the isomorphism for `P` (`exists_conjEquiv`). (4) The covering is described by
continuous logarithms along loops (`pathConnectedSpace_lkCover`, `windingHom_spec`, `end_eq_deck_q`,
`end_eq_deck_t`); a lift fixes what lies above every boundary pair (`lift_eq_self_of_norm_eq_one`),
and uniqueness is that of lifts to a connected covering. -/
theorem artinGenerators_matrix_proved (n : ℕ) (hn : 1 ≤ n) (P : Finset (Metric.ball (0 : ℂ) 1))
    (hP : P.card = n) :
    PathConnectedSpace (LKCover P) ∧
      (Function.Surjective (windingHom P) ∧
        ∀ (γ : Path (PairConfig.base P) (PairConfig.base P)) (Γ : C(unitInterval, LKCover P)),
          (∀ s, (LKCover P).proj (Γ s) = γ s) →
            Γ 1 = LKCover.deck P
                (windingHom P (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
                (Γ 0) ∧
              (Γ 1 = Γ 0 ↔
                windingHom P (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1)) ∧
      (∀ (α β : C(unitInterval, Metric.closedBall (0 : ℂ) 1))
        (hα : ∀ s, ∀ p ∈ P, (α s : ℂ) ≠ (p : ℂ)) (hβ : ∀ s, ∀ p ∈ P, (β s : ℂ) ≠ (p : ℂ))
        (hαβ : ∀ s, α s ≠ β s),
        (∀ Γ : C(unitInterval, LKCover P),
          (∀ s, (LKCover P).proj (Γ s) = pairArc P α β hα hβ hαβ s) →
          (∀ p ∈ P, ∀ (r : ℝ) (y : ℂ), 0 < r → r < ‖y - p‖ →
            (∀ p' ∈ P, ‖(p' : ℂ) - p‖ ≤ r → p' = p) →
            (∀ s : unitInterval,
              (α s : ℂ) = p + r * Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I) ∧
                (β s : ℂ) = y) →
              Γ 1 = LKCover.deck P (Multiplicative.ofAdd (1, 0)) (Γ 0)) ∧
          (∀ (m : ℂ) (r : ℝ), 0 < r → (∀ p' ∈ P, r < ‖(p' : ℂ) - m‖) →
            (∀ s : unitInterval,
              (α s : ℂ) = m + r * Complex.exp (Real.pi * (s : ℝ) * Complex.I) ∧
                (β s : ℂ) = m - r * Complex.exp (Real.pi * (s : ℝ) * Complex.I)) →
              Γ 1 = LKCover.deck P (Multiplicative.ofAdd (0, 1)) (Γ 0))) ∧
        (∀ (h : discHomeoGroup P) (x : LKCover P), ‖(α 0 : ℂ)‖ = 1 → ‖(β 0 : ℂ)‖ = 1 →
          (LKCover P).proj x = pairArc P α β hα hβ hαβ 0 → LKCover.lift P h x = x)) ∧
      (∀ h : discHomeoGroup P,
        PairConfig.map P h (PairConfig.base P) = PairConfig.base P ∧
        (∀ y, (LKCover P).proj (LKCover.lift P h y) = PairConfig.map P h ((LKCover P).proj y)) ∧
        (∀ a y, LKCover.lift P h (LKCover.deck P a y) = LKCover.deck P a (LKCover.lift P h y)) ∧
        ∀ x, (LKCover P).proj x = PairConfig.base P →
          LKCover.lift P h x = x ∧
            ∀ F : C(LKCover P, LKCover P),
              (∀ y, (LKCover P).proj (F y) = PairConfig.map P h ((LKCover P).proj y)) →
                F x = x → ∀ y, F y = LKCover.lift P h y) ∧
      Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (coverHomology P 2) ∧
      Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (coverHomology P 2) =
        (n.choose 2 : Cardinal) ∧
      (∃ g : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1,
        (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = z) ∧
          ∀ z : Metric.closedBall (0 : ℂ) 1,
            (∃ p ∈ P, (p : ℂ) = g z) ↔ ∃ p ∈ standardPunctures n, (p : ℂ) = z) ∧
      ∀ g : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1,
        (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = z) →
        (∀ z : Metric.closedBall (0 : ℂ) 1,
          (∃ p ∈ P, (p : ℂ) = g z) ↔ ∃ p ∈ standardPunctures n, (p : ℂ) = z) →
        ∃ f : Braid.BraidGroup n ≃* DiscBraidGroup P,
          (∀ i : Fin (n - 1), ∃ h : discHomeoGroup P,
            (h : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1) =
                (g.symm.trans (halfTwist n i).1).trans g ∧
              f (Braid.BraidGroup.σ i) = QuotientGroup.mk h) ∧
          ∃ v : Module.Basis {p : Fin n × Fin n // p.1 < p.2}
              (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
              (TensorProduct (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))) (coverHomology P 2)),
            ∀ i : Fin (n - 1),
              LinearMap.toMatrix v v
                  (LinearMap.baseChange (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                    (coverHomologyRep P 2 (f (Braid.BraidGroup.σ i))).val) =
                _root_.LawrenceKrammer.genMatrix
                  (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                    (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                    (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
                  (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                    (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                    (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
                  n i := by
  have hne : P.Nonempty := Finset.card_pos.1 (by omega)
  have hconn : PathConnectedSpace (LKCover P) := pathConnectedSpace_lkCover hne
  refine ⟨hconn, windingHom_spec hne, fun α β hα hβ hαβ => ⟨fun Γ hΓ => ⟨?_, ?_⟩, ?_⟩,
    fun h => ⟨PairConfig.map_base P h, (LKCover.isLift_liftFun P h).2.1, LKCover.lift_deck P h,
      fun x hx => ?_⟩,
    (free_rank_coverHomology hn hP).1, (free_rank_coverHomology hn hP).2, ?_, ?_⟩
  · intro p hp r y hr hy hone hval
    exact end_eq_deck_q α β (fun s ⟨p', hp', e⟩ => hα s p' hp' e.symm)
      (fun s ⟨p', hp', e⟩ => hβ s p' hp' e.symm) hαβ hp hr hy hone hval Γ hΓ
  · intro m r hr hout hval
    exact end_eq_deck_t α β (fun s ⟨p', hp', e⟩ => hα s p' hp' e.symm)
      (fun s ⟨p', hp', e⟩ => hβ s p' hp' e.symm) hαβ hr hout hval Γ hΓ
  · intro h x hu hv hx
    exact lift_eq_self_of_norm_eq_one h x hu hv (hαβ 0) hx
  · have hfix : LKCover.lift P h x = x :=
      lift_eq_self_of_norm_eq_one h x (u := ⟨baseWest, by simp [norm_baseWest]⟩)
        (v := ⟨baseEast, by simp [norm_baseEast]⟩) norm_baseWest norm_baseEast
        (fun e => baseWest_ne_baseEast (congrArg Subtype.val e)) hx
    refine ⟨hfix, fun F hproj hFx y => ?_⟩
    exact congrFun ((LKCover.isCoveringMap_proj P).eq_of_comp_eq F.continuous
      (LKCover.lift P h).continuous
      (funext fun y => (hproj y).trans ((LKCover.isLift_liftFun P h).2.1 y).symm) x
      (hFx.trans hfix.symm)) y
  · obtain ⟨g, hg⟩ := exists_isPunctureMap (P := standardPunctures n) (Q := P)
      (by rw [standardPunctures_card, hP])
    exact ⟨g, hg.1, fun z => hg.2 z⟩
  · intro g hfix hmarks
    have hg : IsPunctureMap (standardPunctures n) P g := ⟨hfix, fun z => hmarks z⟩
    obtain ⟨f, hf, v, hv⟩ := exists_artinIso_basis hn hg
    exact ⟨f, fun i => ⟨⟨_, hg.conj_mem (halfTwist n i).2⟩, rfl, hf i⟩, v, hv⟩

end StandardForms.LawrenceKrammer
