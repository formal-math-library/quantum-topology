/-
Reductions of the conjecture of Oblomkov, Rasmussen and Shende, and its level at `t = -1`.
-/
import Canon.PlaneCurve.OblomkovShende.Proofs
import Canon.PlaneCurve.WeightSeries.Proofs.UnreducedSeries

/-!
# Reductions of the conjecture of Oblomkov, Rasmussen and Shende

The link of a reduced germ is unique up to equivalence and the reduced Poincaré series is an
invariant, so the conjecture for a germ follows from its identity for one word and one base point;
it is equivalent to `U = (a/q) ∑ …` for the triply graded homology.  At `t = -1` both sides agree
for every reduced germ, by the Euler characteristic of the homology and Maulik's theorem.

## Main results

* `ConjectureProofs.ORS.IdentityFor`: the identity of the conjecture for a word and base point.
* `ConjectureProofs.ORS.exists_link_word`: the first clause of the conjecture.
* `ConjectureProofs.ORS.conjecture_of_identityFor`: one word and base point suffice.
* `ConjectureProofs.ORS.identityFor_iff`: the form with unreduced homology.
* `ConjectureProofs.ORS.eval_neg_one_identity`: the identity at `t = -1`, for every reduced germ.
-/

open scoped Manifold
open LaurentPolynomial (T C)
open Soergel PlaneCurve SkeinStructure.PlaneCurve

noncomputable section

namespace ConjectureProofs.ORS

/-- A link of the 3-sphere with `n` components. -/
abbrev SphereLink (n : ℕ) := Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n

/-- A link of space with `n` components. -/
abbrev SpaceLink (n : ℕ) := Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n

variable {f : convergentSeries}

/-- The identity of the conjecture for one braid word and base point. -/
def IdentityFor (f : convergentSeries) (s : ℕ) (w : List (Fin (s - 1) × Bool)) (r : Fin s) :
    Prop :=
  HahnSeries.C (1 + C (T 2) * T 1) * reducedPoincareSeries ℚ s w r =
    HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) * nestedWeightSeries f

/-- The link of a reduced germ exists and is a closed braid. -/
theorem exists_link_word (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0)
    (hf : Squarefree f) :
    ∃ (n : ℕ) (L : SphereLink n.succ) (s : ℕ) (w : List (Fin (s - 1) × Bool))
        (K : SpaceLink n.succ),
      IsSingularityLink f L ∧ Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K ∧
        K.toSphere.Equivalent L := by
  obtain ⟨n, L, hL⟩ := exists_isSingularityLink hf.ne_zero hf0
  obtain ⟨s, w, K, hK, hKL⟩ := Braid.exists_isClosure_toSphere_equivalent L
  exact ⟨n, L, s, w, K, hL, hK, hKL⟩

/-- The closures of two words that close to links of one reduced germ are equivalent. -/
theorem equivalent_of_isSingularityLink
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f)
    {n n' : ℕ} {L : SphereLink n.succ} {L' : SphereLink n'.succ} (hL : IsSingularityLink f L)
    (hL' : IsSingularityLink f L') {K : SpaceLink n.succ} {K' : SpaceLink n'.succ}
    (hKL : K.toSphere.Equivalent L) (hKL' : K'.toSphere.Equivalent L') :
    ∃ h : n' = n, (h ▸ K').Equivalent K := by
  obtain ⟨k, L₀, -, huniq, heq⟩ := (oblomkovShende_maulik_structural_clauses f hf0 hf).2.1
  obtain rfl : n = k := Nat.succ_injective (huniq _ L hL)
  obtain rfl : n' = n := Nat.succ_injective (huniq _ L' hL')
  exact ⟨rfl, Knot.Link.equivalent_toSphere_iff.1
    ((hKL'.trans (heq L' hL')).trans (hKL.trans (heq L hL)).symm)⟩

/-- **One word suffices**: if the identity holds for some word and base point closing to the link
of the germ, the whole conjecture holds for the germ. -/
theorem conjecture_of_identityFor
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f)
    {n₀ : ℕ} {L₀ : SphereLink n₀.succ} {s₀ : ℕ} {w₀ : List (Fin (s₀ - 1) × Bool)}
    {K₀ : SpaceLink n₀.succ} {r₀ : Fin s₀} (hL₀ : IsSingularityLink f L₀)
    (hK₀ : Braid.IsClosure (Braid.BraidGroup.mk s₀ (FreeGroup.mk w₀)) K₀)
    (hKL₀ : K₀.toSphere.Equivalent L₀) (h : IdentityFor f s₀ w₀ r₀) :
    (∃ (n : ℕ) (L : SphereLink n.succ) (s : ℕ) (w : List (Fin (s - 1) × Bool))
        (K : SpaceLink n.succ),
      IsSingularityLink f L ∧ Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K ∧
        K.toSphere.Equivalent L) ∧
    ∀ (n : ℕ) (L : SphereLink n.succ) (s : ℕ) (w : List (Fin (s - 1) × Bool))
        (K : SpaceLink n.succ) (r : Fin s),
      IsSingularityLink f L → Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K →
        K.toSphere.Equivalent L → IdentityFor f s w r := by
  refine ⟨⟨n₀, L₀, s₀, w₀, K₀, hL₀, hK₀, hKL₀⟩, fun n L s w K r hL hK hKL => ?_⟩
  obtain ⟨rfl, he⟩ := equivalent_of_isSingularityLink hf0 hf hL hL₀ hKL hKL₀
  rw [IdentityFor, reducedPoincareSeries_eq_of_equivalent w w₀ r r₀ hK hK₀ he.symm]
  exact h

/-- `1 - q²` is not zero. -/
theorem one_sub_single_ne_zero : (1 - HahnSeries.single (2 : ℤ) 1 : Series) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : Series => x.coeff 0) h
  simp at h0

/-- **The form with unreduced homology**: the identity of the conjecture says that the series of
triply graded homology is `(a/q)` times the series of weight polynomials. -/
theorem identityFor_iff {s : ℕ} (w : List (Fin (s - 1) × Bool)) (r : Fin s) :
    IdentityFor f s w r ↔
      unreducedPoincareSeries s w =
        HahnSeries.single (-1 : ℤ) (C (T 1)) * nestedWeightSeries f := by
  rw [IdentityFor, factor_mul_reducedPoincareSeries,
    mul_comm (HahnSeries.single (-1 : ℤ) (C (T 1)) : Series), mul_assoc]
  exact ⟨mul_left_cancel₀ one_sub_single_ne_zero, fun h => by rw [h]⟩

/-- The conjecture for a germ does not depend on the base point. -/
theorem identityFor_iff_of_basepoint {s : ℕ} (w : List (Fin (s - 1) × Bool)) (r r' : Fin s) :
    IdentityFor f s w r ↔ IdentityFor f s w r' :=
  (identityFor_iff w r).trans (identityFor_iff w r').symm

/-- **The conjecture at `t = -1`, for every reduced germ**: the two sides agree there. -/
theorem eval_neg_one_identity
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f)
    {n : ℕ} {L : SphereLink n.succ} (hL : IsSingularityLink f L) {s : ℕ}
    (w : List (Fin (s - 1) × Bool)) (r : Fin s) {K : SpaceLink n.succ}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K)
    (hKL : K.toSphere.Equivalent L) (j : ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
        ((HahnSeries.C (1 + C (T 2) * T 1) * reducedPoincareSeries ℚ s w r).coeff j) =
      LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
        ((HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) *
          nestedWeightSeries f).coeff j) := by
  obtain ⟨-, -, -, -, heval, -⟩ := oblomkovShende_of_oblomkovRasmussenShende_proved f hf0 hf
  obtain ⟨-, -, -, -, hser⟩ := oblomkovShende_maulik_proved f hf0 hf
  have hu := hser n L hL
  have hT : (HahnSeries.C (T (-1) - T 1) : LaurentSeries (LaurentPolynomial ℤ)) *
      Homfly.reducedSeries L =
      Homfly.qInvSubQ.val * Homfly.unreducedSeries L := by
    rw [Homfly.unreducedSeries, ← mul_assoc, ← mul_assoc,
      mul_comm Homfly.qInvSubQ.val (HahnSeries.C _), mul_assoc (HahnSeries.C _) _ (_ : _),
      Units.mul_inv, mul_one]
  have key : HahnSeries.C (1 - T 2) * Homfly.reducedSeries L =
      HahnSeries.single (-(milnorNumber f : ℤ)) (T (milnorNumber f : ℤ)) *
        (1 - HahnSeries.single 2 1) * nestedHilbertSeries f := by
    have hq : HahnSeries.C (T 1) * (Homfly.qInvSubQ.val *
        HahnSeries.single (1 - (milnorNumber f : ℤ)) (T ((milnorNumber f : ℤ) - 1))) =
        (HahnSeries.single (-(milnorNumber f : ℤ)) (T (milnorNumber f : ℤ)) *
          (1 - HahnSeries.single 2 1) : LaurentSeries (LaurentPolynomial ℤ)) := by
      rw [show Homfly.qInvSubQ.val = (HahnSeries.single (-1) 1 - HahnSeries.single 1 1 :
        LaurentSeries (LaurentPolynomial ℤ)) from rfl]
      simp only [sub_mul, mul_sub, mul_one, HahnSeries.C_apply, HahnSeries.single_mul_single,
        ← LaurentPolynomial.T_add, zero_add, one_mul, add_sub_cancel]
      ring_nf
    rw [show (1 - T 2 : LaurentPolynomial ℤ) = T 1 * (T (-1) - T 1) by
      rw [mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; simp,
      map_mul, mul_assoc, hT, hu, ← hq]
    ring
  rw [heval, ← key, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
    HahnSeries.coeff_single_zero_mul, map_mul, eval_neg_one_coeff_reducedPoincareSeries w r hK hKL]
  simp [sub_eq_add_neg]

end ConjectureProofs.ORS
