import Canon.Subfactor.Extremal.Statements
import Canon.Subfactor.Extremal.Proofs.Finite
import Canon.Lemmas.Subfactor.TowerLeftExpectation
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.TowerPresentationProperties
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Lemmas.PlanarAlgebra.RightTrace

/-!
# Proof: subfactors give planar algebras

The relative commutants of the tower of an extremal subfactor of type II₁ of finite index carry
a unique spherical C*-planar algebra structure with the values (i)–(iv) of Jones, Planar
algebras I, Theorem 4.2.1. The tangles are evaluated in the tower itself
(`Canon.Lemmas.Subfactor.TowerEval`, `Canon.Lemmas.Subfactor.TowerValue`), the invariance under
the moves is in `Canon.Lemmas.Subfactor.TowerIsotopy`, and the properties and the uniqueness are
derived from the values (`Canon.Lemmas.Subfactor.TowerPresentationProperties`,
`Canon.Lemmas.Subfactor.TowerPresentationUnique`).
-/

open scoped ENNReal
open PlanarAlgebraB

universe u v

namespace Subfactor

/-- **Subfactors give planar algebras** (Jones, Planar algebras I, Theorem 4.2.1).

Route: Jones evaluates a labelled tangle in standard form by maps on the `N`-central vectors of the
tensor powers of `M` over `N` (Definition 4.1.19) and carries the result to `N' ∩ M_{k-1}` by `θ`.
Departure: the evaluation is done directly in the tower: a list of slices is a product of words in
the Jones projections and of shifted labels, completed to `N` strings by an idempotent
(`Subfactor.Tower.eval`), and its value is the element of `(T 0)' ∩ T k` that this product is up to
the idempotent (`Subfactor.Tower.value_eq`). Existence of the tower:
`Subfactor.exists_isJonesTower_of_jonesIndex_ne_top`. Isotopy invariance: tangles are lists of
slices up to the moves of general position, so the reduction of an isotopy to moves (the source's
reference to Turaev and, for the turns of the boxes, the mapping class group of the annulus) is
built into `PlanarAlgebraB.TangleB` (departure); the moves are the relations of Lemma 4.1.20:
zigzags `Subfactor.Tower.eval_snake`, height exchanges
`Subfactor.Tower.eval_exchange_of_inl`, `Subfactor.Tower.eval_exchange_box_left`,
`Subfactor.Tower.eval_exchange_box_right`, collected in `Subfactor.Tower.eval_exchange`; the full
turn of a box is Proposition 4.1.13 and Lemma 4.1.14 (`Subfactor.Tower.rot_eq_sum`,
`Subfactor.Tower.eval_twoClick`) with Theorem 4.1.18 (`Subfactor.Tower.rot_iterate`; departure: the
rotation is defined by the canonical shift and conditional expectations of the tower, and its period
is proved from the trace property without extremality), collected in
`Subfactor.Tower.eval_rotation`; together `Subfactor.Tower.value_eq_of_step`. Products (Lemma
4.1.24): `Subfactor.Tower.value_append`. A new string on the right (Lemma 4.1.25, Corollary 4.1.26):
`Subfactor.Tower.value_succ`. Annular invariance: the value is local,
`Subfactor.Tower.value_context_map_shift`, and `PlanarAlgebraB.Presentation.exists_of_monoidHom`
gives the presentation, `Subfactor.Tower.exists_isTowerPresentation`. Values: boxes
`Subfactor.Tower.value_box`; (i), Lemma 4.1.27 and Corollary 4.1.28:
`Subfactor.Tower.value_cup_cap`; (ii): Lemma 4.1.22 is `Subfactor.Tower.value_closeRight`, and the
formula with the expectation onto `M'` is `Subfactor.Tower.IsTowerPresentation.toFun_capLeft` with
the extremality formula 4.1.5 in the forms `Subfactor.Tower.exists_isBasisPair_of_isExtremal` and
`Subfactor.Tower.isTraceExpectation_sum_mul_mul`; adjoints: `Subfactor.Tower.value_starWord`.
Departure: planarity, sphericality, the C*-property and (iv), which the source reads off pictures,
are derived from the values on boxes, on `E 1` and on the two closures alone, for every presentation
that has them: `Subfactor.IsAlgebraicJonesTower.presentation_isPlanar`,
`Subfactor.IsAlgebraicJonesTower.presentation_isSpherical`,
`Subfactor.IsAlgebraicJonesTower.presentation_isCStar`,
`Subfactor.IsAlgebraicJonesTower.presentation_partitionFunction_closure`, the right trace of `x`
being the partition function of the closure of the box of `x`
(`PlanarAlgebraB.Presentation.rightTrace_toFun_of`); they use that the centres of `N` and `M` are
trivial (`Subfactor.Tower.exists_eq_smul_one_of_mem_relativeCommutant_zero`,
`Subfactor.Tower.exists_eq_smul_one_of_mem_relativeCommutant_one`) and that the relative commutants
are finite-dimensional, which the source takes as known
(`Subfactor.IsJonesTower.finite_relativeCommutant`, from the semisimplicity of the tensor powers of
`M` over `N`, `Subfactor.isRankedSemisimple_tensorPowerSucc`). Uniqueness: the stacking of the boxes
of a tangle (Proposition 1.14), with the generation of the strings between them by the `E i`, is
`PlanarAlgebraB.TangleB.IsClosedFamily.mem`, which gives
`PlanarAlgebraB.Presentation.eq_of_eq_on_generators` and
`Subfactor.IsAlgebraicJonesTower.presentation_unique`; as in the source the comparison of the two
structures on a box below two strings is by the faithfulness of the trace; planarity, sphericality
and (iv) of the second structure are not used. -/
theorem exists_presentation_relativeCommutant_proved {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hext : IsExtremal N M) (δ : ℝ) (hδ : 0 < δ)
    (hindex : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2)) :
    (∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
        (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr) ∧
    ∀ (B : Type v) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr →
      ∃ (incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
        (E' E : ℕ → B → B)
        (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
          (fun k => relativeCommutant (T 0) (T k)) incl),
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)), (incl k x : B) = x) ∧
        (∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
          (relativeCommutant (T 0) (T k)) (E' k)) ∧
        (∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k)) ∧
        Φ.IsPlanar ∧ Φ.IsSpherical ∧ Φ.IsCStar ∧
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
          Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) ∧
        (∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
          (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i) ∧
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
          (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
              (δ : ℂ) • E' (k + 1) x ∧
            (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
              (δ : ℂ) • E k x) ∧
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
          (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.addStrand (TangleB.box x))) : B) = x) ∧
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)), Φ.rightTrace k x = (δ : ℂ) ^ k * tr x) ∧
        ∀ (incl' : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
          (Φ' : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
            (fun k => relativeCommutant (T 0) (T k)) incl'),
          Φ'.IsPlanar → Φ'.IsSpherical →
          (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
            Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) →
          (∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
            (Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i) →
          (∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
            (Φ'.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
                (δ : ℂ) • E' (k + 1) x ∧
              (Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
                (δ : ℂ) • E k x) →
          (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
            Φ'.rightTrace k x = (δ : ℂ) ^ k * tr x) →
          ∀ (k : ℕ)
            (y : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) false k k)),
            Φ'.toFun k y = Φ.toFun k y := by
  have hidx : VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := by
    rw [hindex]
    exact ENNReal.ofReal_ne_top
  refine ⟨exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM hidx, ?_⟩
  intro B _ _ _ _ T e tr hJ
  have h : IsAlgebraicJonesTower T e tr := hJ.isAlgebraic
  have hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹ := Tower.tr_e_one_eq_of_jonesIndex_eq hJ hδ hindex
  have hc0 := Tower.exists_eq_smul_one_of_mem_relativeCommutant_zero hJ
  have hc1 := Tower.exists_eq_smul_one_of_mem_relativeCommutant_one hJ
  obtain ⟨n, a, b, hab, hex⟩ := Tower.exists_isBasisPair_of_isExtremal hJ hext
  obtain ⟨Φ, hΦ⟩ := Tower.exists_isTowerPresentation h hδ hτ
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (Tower.cexp T tr k) :=
    Tower.isTraceExpectation_cexp h
  have hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (fun x => tr (e 1) • ∑ j, a j * x * b j) :=
    Tower.isTraceExpectation_sum_mul_mul h hab hex hc0
  have hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x := fun k x => hΦ.toFun_box h x
  have hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        (δ : ℂ) • (tr (e 1) • ∑ j, a j * (x : B) * b j) := by
    intro k x
    rw [hΦ.toFun_capLeft h hδ hτ hab, hbox]
  have hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
        (δ : ℂ) • Tower.cexp T tr k x := by
    intro k x
    rw [hΦ.toFun_closeRight h hδ hτ, hbox]
  have hjones : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i :=
    fun k i hi hik => hΦ.toFun_jonesE h hδ hτ hi hik
  refine ⟨Tower.incl h, fun _ x => tr (e 1) • ∑ j, a j * x * b j, Tower.cexp T tr, Φ,
    Tower.coe_incl h, hE', hE,
    h.presentation_isPlanar hδ0 hE' hE Φ hbox hcap hclose hc0 hc1,
    h.presentation_isSpherical hδ0 hE' hE Φ hbox hjones hcap hclose hc0 hc1,
    h.presentation_isCStar hδ hE' hE Φ hbox hjones hcap hclose
      (fun k S => hΦ.toFun_star h hδ S) hc0 hc1 hJ.finite_relativeCommutant,
    hbox, hjones, fun k x => ⟨hcap k x, hclose k x⟩, ?_, ?_, ?_⟩
  · intro k x
    rw [Φ.map_addStrand, hbox]
    rfl
  · intro k x
    have e := Φ.rightTrace_toFun_of k (TangleB.box x)
    rw [hbox] at e
    rw [e]
    exact h.presentation_partitionFunction_closure hE Φ hbox hclose hc0 k x
  · intro incl' Φ' _ _ hbox' hjones' hii' _ k y
    exact h.presentation_unique (E' := fun _ x => tr (e 1) • ∑ j, a j * x * b j) hδ0 hE Φ Φ'
      hbox hbox' hjones hjones' hcap (fun k x => (hii' k x).1) hclose
      (fun k x => (hii' k x).2) k y

end Subfactor
