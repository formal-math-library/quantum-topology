import Canon.Subfactor.TowerPlanarAlgebra.Statements
import Canon.Subfactor.Extremal.Proofs.TowerPlanar
import Canon.Lemmas.JonesPlanar.TowerFacts

/-!
# Proof: the planar algebra of an extremal subfactor is a subfactor planar algebra

The structure is the planar algebra of the tower, which exists and is unique for extremal
inclusions; the five properties of a subfactor planar algebra are read off its values.
-/

open scoped ENNReal
open PlanarAlgebraB

universe u v

namespace Subfactor

/-- **The standard invariant as a subfactor planar algebra** (Jones, Planar algebras I,
Theorem 4.2.1).

Route: the structure, its four values and its uniqueness are the theorem itself, in the form
`Subfactor.exists_isTowerPlanarAlgebra_of_isExtremal`, proved from
`Subfactor.exists_presentation_relativeCommutant_proved`, and the tower exists by
`Subfactor.exists_isJonesTower_of_jonesIndex_ne_top`. The results that the published proof cites are
these lemmas: the maps of Definition 4.1.19, and with them the isomorphism of Theorem 4.1.10, are
replaced by the evaluation of a tangle in the tower (`Subfactor.Tower.eval`); the relations of Lemma
4.1.20 are `Subfactor.Tower.eval_snake` and `Subfactor.Tower.eval_exchange`; the rotation of
Proposition 4.1.13 and Lemma 4.1.14 is `Subfactor.Tower.rot_eq_sum` with
`Subfactor.Tower.eval_twoClick`, and its period, Theorem 4.1.18, is `Subfactor.Tower.rot_iterate`;
Lemma 4.1.22 is `Subfactor.Tower.value_closeRight`, Lemma 4.1.24 `Subfactor.Tower.value_append`,
Lemma 4.1.25 with Corollary 4.1.26 `Subfactor.Tower.value_succ`, and Lemma 4.1.27 with Corollary
4.1.28 `Subfactor.Tower.value_cup_cap`; formula 4.1.5 is
`Subfactor.Tower.exists_isBasisPair_of_isExtremal` with
`Subfactor.Tower.isTraceExpectation_sum_mul_mul`; and the stacking of the boxes of a tangle,
Proposition 1.14, is `PlanarAlgebraB.TangleB.IsClosedFamily.mem`. Departure: isotopies are moves of
general position by the definition of a tangle, so neither Turaev's reduction to them nor the
mapping class group of the annulus is used.

The five clauses: the source's C*-property gives (a), and (b) is the triviality of the centres of
the two factors (`Subfactor.IsTowerPlanarAlgebra.finrank_relativeCommutant`); (c) is sphericality
(`PlanarAlgebraB.Presentation.IsSpherical.closureValue_eq`); (d) is property (4) with the
faithfulness of the trace (`Subfactor.IsTowerPlanarAlgebra.exists_rightTrace_star_mul_self`,
`Subfactor.IsTowerPlanarAlgebra.rightTrace_star_mul_conj`); (e) is property (4) on the unit with the
removal of a closed network from a planar algebra
(`PlanarAlgebraB.Presentation.IsPlanar.toFun_closeRight_addStrand`,
`Subfactor.IsTowerPlanarAlgebra.loopParameter_eq`). -/
theorem exists_isSubfactorPlanarAlgebra_relativeCommutant_proved {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) (hext : IsExtremal N M) (δ : ℝ) (hδ : 0 < δ)
    (hindex : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2)) :
    (∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
        (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr) ∧
    ∀ (B : Type v) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr →
      ∃ E' E : ℕ → B → B,
        (∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
          (relativeCommutant (T 0) (T k)) (E' k)) ∧
        (∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k)) ∧
        let P := fun k => relativeCommutant (T 0) (T k)
        -- the four properties
        let HasTowerValues := fun (incl : ∀ k, P k →ₐ[ℂ] P (k + 1))
            (Φ : Presentation ℂ (fun k => P k) (fun k => P k) incl) =>
          (∀ (k : ℕ) (x : P k), Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) ∧
          (∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
            (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i) ∧
          (∀ (k : ℕ) (x : P (k + 1)),
            (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
                (δ : ℂ) • E' (k + 1) x ∧
              (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
                (δ : ℂ) • E k x) ∧
          ∀ (k : ℕ) (x : P k), Φ.rightTrace k x = (δ : ℂ) ^ k * tr x
        ∃ (incl : ∀ k, P k →ₐ[ℂ] P (k + 1))
          (Φ : Presentation ℂ (fun k => P k) (fun k => P k) incl),
        (∀ (k : ℕ) (x : P k), (incl k x : B) = x) ∧
        HasTowerValues incl Φ ∧
        -- no other spherical planar algebra structure has them
        (∀ (incl' : ∀ k, P k →ₐ[ℂ] P (k + 1))
          (Φ' : Presentation ℂ (fun k => P k) (fun k => P k) incl'),
          Φ'.IsSphericalPlanar → HasTowerValues incl' Φ' →
          ∀ (k : ℕ) (y : MonoidAlgebra ℂ (TangleB (fun k => P k) false k k)),
            Φ'.toFun k y = Φ.toFun k y) ∧
        Φ.IsSphericalPlanar ∧
        Φ.IsSubfactorPlanarAlgebra ∧
        -- (a)
        (∀ k, FiniteDimensional ℂ (P k)) ∧
        -- (b)
        ((Module.finrank ℂ (relativeCommutant (T 0) (T 0)) = 1 ∧
            ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B)) ∧
          Module.finrank ℂ (relativeCommutant (T 1) (T 1)) = 1 ∧
            ∀ x ∈ relativeCommutant (T 1) (T 1), ∃ c : ℂ, x = c • (1 : B)) ∧
        -- (c)
        (∀ (k : ℕ) (x : P k),
          (Φ.traces k x).1 = Φ.rightTrace k x) ∧
        -- (d)
        (∀ (k : ℕ) (x y : P k),
          Φ.rightTrace k (star y * x) = (δ : ℂ) ^ k * tr (star (y : B) * x) ∧
            starRingEnd ℂ (Φ.rightTrace k (star y * x)) = Φ.rightTrace k (star x * y)) ∧
        (∀ (k : ℕ) (x : P k), x ≠ 0 →
          ∃ r : ℝ, 0 < r ∧ Φ.rightTrace k (star x * x) = r) ∧
        -- (e)
        (∀ (k : ℕ) (S : TangleB (fun j => P j) false k k),
          Φ.toFun k (MonoidAlgebra.of ℂ _ S.addStrand.closeRight) =
            (δ : ℂ) • Φ.toFun k (MonoidAlgebra.of ℂ _ S)) ∧
        ∀ s : Bool, Φ.loopParameter s = (δ : ℂ) ∧
          Φ.loopParameter s ^ 2 = ((VonNeumannAlgebra.jonesIndex N M).toReal : ℂ) := by
  have hidx : VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := hindex ▸ ENNReal.ofReal_ne_top
  refine ⟨exists_isJonesTower_of_jonesIndex_ne_top hext.1 hext.2.1 hext.2.2.1 hidx, ?_⟩
  intro B _ _ _ _ T e tr hJ
  obtain ⟨incl, Φ, hΦ, huniq⟩ := exists_isTowerPlanarAlgebra_of_isExtremal hext hδ hindex hJ
  obtain ⟨-, hS, hbox, hjones, E', E, hE', hE, hclose⟩ := id hΦ
  have hp : Φ.IsPlanar := hS.isCStar.1
  refine ⟨E', E, hE', hE, incl, Φ, fun k x => (hbox k x).2.1,
    ⟨fun k x => (hbox k x).1, hjones, hclose, fun k x => (hbox k x).2.2⟩,
    fun incl' Φ' hsp hv => huniq incl' Φ' hsp.1 hsp.2 hv.1 hv.2.1
      ⟨E', E, hE', hE, hv.2.2.1⟩ hv.2.2.2,
    ⟨hp, hS.isSpherical⟩, hS, hS.isCStar.2.1, IsTowerPlanarAlgebra.finrank_relativeCommutant hJ,
    fun k x => ?_,
    fun k x y => ⟨hΦ.rightTrace_star_mul k x y, hΦ.rightTrace_star_mul_conj hJ k x y⟩,
    fun k x hx => hΦ.exists_rightTrace_star_mul_self hδ k x hx, fun k S => ?_, fun s => ?_⟩
  · show Presentation.traces.left Φ k x = Φ.rightTrace k x
    unfold Presentation.traces.left
    rw [← Presentation.IsSpherical.closureValue_eq hS.isSpherical hp k]
    conv_rhs => rw [← Function.surjInv_eq (Φ.surjective k) x]
    rw [Φ.rightTrace_toFun_eq_closure]
    rfl
  · rw [Presentation.IsPlanar.toFun_closeRight_addStrand hp k S,
      IsTowerPlanarAlgebra.loopParameter_eq hJ hΦ]
  · refine ⟨IsTowerPlanarAlgebra.loopParameter_eq hJ hΦ s, ?_⟩
    rw [IsTowerPlanarAlgebra.loopParameter_eq hJ hΦ s, hindex,
      ENNReal.toReal_ofReal (sq_nonneg δ), Complex.ofReal_pow]

end Subfactor
