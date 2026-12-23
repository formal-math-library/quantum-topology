/-
The planar algebra of the tower of an extremal subfactor: existence and uniqueness.
-/
import Canon.Subfactor.Extremal.Proofs
import Canon.Subfactor.TowerPlanarAlgebra

/-!
# The planar algebra of the tower of an extremal subfactor

The theorem that subfactors give planar algebras, restated for the predicate
`Subfactor.IsTowerPlanarAlgebra`: every Jones tower of an extremal inclusion of index `δ ^ 2` has
such a planar algebra, and its values are those of every spherical planar algebra structure with
the same values on boxes, Jones projections, closures and traces.

## Main results

* `Subfactor.exists_isTowerPlanarAlgebra_of_isExtremal`: existence and uniqueness.
-/

open scoped ENNReal
open PlanarAlgebraB

universe u v

namespace Subfactor

/-- Two trace-preserving expectations for the same algebras agree on the larger algebra. -/
private theorem traceExpectation_unique {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {tr : B →ₗ[ℂ] ℂ} {S R : StarSubalgebra ℂ B} {E E' : B → B}
    (h : IsTraceExpectation tr S R E) (h' : IsTraceExpectation tr S R E') {x : B} (hx : x ∈ R) :
    E x = E' x := by
  by_contra hne
  have hmem : E x - E' x ∈ S := sub_mem (h.apply_mem x hx).1 (h'.apply_mem x hx).1
  obtain ⟨r, hr, he⟩ := h.tr_star_mul_self_pos _ (h.le hmem) (sub_ne_zero.2 hne)
  rw [mul_sub, map_sub, (h.apply_mem x hx).2 _ (star_mem hmem),
    (h'.apply_mem x hx).2 _ (star_mem hmem), sub_self] at he
  exact hr.ne (by exact_mod_cast he)

/-- **The planar algebra of a subfactor.** Every Jones tower of an extremal inclusion of index
`δ ^ 2` has a planar algebra with loop parameter `δ`, and any spherical planar algebra structure
on its relative commutants with the same values on boxes, Jones projections, the two closures
and the traces has the same values on all combinations of tangles. -/
theorem exists_isTowerPlanarAlgebra_of_isExtremal {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} (hext : IsExtremal N M) {δ : ℝ} (hδ : 0 < δ)
    (hindex : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2))
    {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} (hJ : IsJonesTower N M T e tr) :
    ∃ (incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
      (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
        (fun k => relativeCommutant (T 0) (T k)) incl),
      IsTowerPlanarAlgebra N M δ T e tr Φ ∧
      ∀ (incl' : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
        (Φ' : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
          (fun k => relativeCommutant (T 0) (T k)) incl'),
        Φ'.IsPlanar → Φ'.IsSpherical →
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
          Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) →
        (∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
          (Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i) →
        (∃ E' E : ℕ → B → B,
          (∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
            (relativeCommutant (T 0) (T k)) (E' k)) ∧
          (∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k)) ∧
          ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
            (Φ'.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
                (δ : ℂ) • E' (k + 1) x ∧
              (Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
                (δ : ℂ) • E k x) →
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
          Φ'.rightTrace k x = (δ : ℂ) ^ k * tr x) →
        ∀ (k : ℕ)
          (y : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) false k k)),
          Φ'.toFun k y = Φ.toFun k y := by
  obtain ⟨incl, E', E, Φ, hincl, hE', hE, -, hs, hc, hbox, hjones, hclose, -, htr, huniq⟩ :=
    (exists_presentation_relativeCommutant_proved N M hext.1 hext.2.1 hext.2.2.1 hext δ hδ
      hindex).2 B T e tr hJ
  refine ⟨incl, Φ, ⟨⟨hJ, hext, hδ, hindex⟩, ⟨⟨hc.1.1, hc.1.2.1⟩, hc, hs⟩, fun k x =>
      ⟨hbox k x, hincl k x, htr k x⟩, hjones, E', E, hE', hE,
    hclose⟩, fun incl' Φ' hp hsp hb hj ⟨F', F, hF', hF, hcl⟩ ht =>
    huniq incl' Φ' hp hsp hb hj (fun k x => ⟨?_, ?_⟩) ht⟩
  · rw [(hcl k x).1, traceExpectation_unique (hF' (k + 1)) (hE' (k + 1)) x.2]
  · rw [(hcl k x).2, traceExpectation_unique (hF k) (hE k)
      (inf_le_right (a := StarSubalgebra.centralizer ℂ (T 0 : Set B)) x.2)]

end Subfactor
