/-
Tests of the coloured Jones polynomials read from the skein module.
-/
import Canon.Skein.PeripheralColouredJones
import Canon.Skein.PeripheralAction.Sanity
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.FurtherNotions.ColouredJones.LinkValue
import Canon.Lemmas.FurtherNotions.ColouredJones.LongitudeValue
import Canon.Lemmas.Skein.PeripheralAction.EmptyValue
import Canon.Skein.PeripheralAction.Witnesses.TrefoilValue

/-!
# Tests of the coloured Jones polynomials

Every knot has exactly one coloured Jones polynomial of each colour; it is `0` in colour `0` and
`1` in colour `1`, and the unknot has `(-1)^(n-1) (A^(2n) - A^(-2n))/(A² - A⁻²)`.  The left
trefoil has in colour `2` minus `A² + A⁻²` times its Jones polynomial, which tells the longitude
from the meridian.

For every knot and every colour they are, up to the sign `(-1)^(n-1)`, the polynomials
`LinkPoly.coloredJones` computed by cabling a diagram, and the quantum integer `[n]` times
`ColoredJones.ofLink`, which is computed from a braid.

For every knot and every colour they are the invariants of Reshetikhin and Turaev for quantum `sl₂`
and its irreducible modules, up to the sign of the unknot.
-/

noncomputable section

namespace Skein

open scoped Manifold LaurentPolynomial
open Metric Polynomial

namespace ColouredJonesTests

variable {R : Type*} [CommRing R] {A : Rˣ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every knot has exactly one coloured Jones polynomial in each colour. -/
theorem existsUnique_isColouredJones
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (R : Type*) [CommRing R]
    (A : Rˣ) (n : ℕ) : ∃! J, IsColouredJones (R := R) K A n J := by
  obtain ⟨ρ, hρ, huniq⟩ := Skein.existsUnique_isKnotPeripheralAction K R A
  obtain ⟨e, he⟩ := PeripheralActionTests.exists_linearEquiv_sphereSkeinModule R A
  set x := inclusionToSphere K R A (ρ (aeval (QuantumTorus.threaded A detForm (0, 1))
    (Chebyshev.S R ((n : ℤ) - 1))) (KnotSkeinModule.empty K R A)) with hx
  refine ⟨e x, ⟨ρ, hρ, e.injective ?_⟩, ?_⟩
  · rw [map_smul, he, smul_eq_mul, mul_one]
  · rintro J ⟨ρ', hρ', h⟩
    obtain rfl := huniq ρ' hρ'
    rw [hx, h, map_smul, he, smul_eq_mul, mul_one]

/-- Two values of one coloured Jones polynomial agree. -/
theorem IsColouredJones.eq {n : ℕ} {J J' : R} (h : IsColouredJones K A n J)
    (h' : IsColouredJones K A n J') : J = J' :=
  (existsUnique_isColouredJones K R A n).unique h h'

/-- In colour `0` it is `0` and in colour `1` it is `1`, for every knot. -/
theorem isColouredJones_zero_one : IsColouredJones K A 0 0 ∧ IsColouredJones K A 1 1 := by
  obtain ⟨ρ, hρ⟩ := PeripheralActionTests.exists_isKnotPeripheralAction K R A
  exact ⟨⟨ρ, hρ, by simp⟩, ⟨ρ, hρ, by simp [PeripheralActionTests.inclusionToSphere_empty]⟩⟩

/-- Over a nontrivial ring the first coloured Jones polynomial is not `0`. -/
theorem not_isColouredJones_one_zero [Nontrivial R] : ¬ IsColouredJones K A 1 (0 : R) :=
  fun h => one_ne_zero (IsColouredJones.eq isColouredJones_zero_one.2 h)

/-- The unknot: the value of the `n`-th coloured Jones polynomial is `S_{n-1}` at
`-(A² + A⁻²)`. -/
theorem isColouredJones_unknot (n : ℕ) :
    IsColouredJones Knot.SphereTube.greatCircle A n
      ((Chebyshev.S R ((n : ℤ) - 1)).eval (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))) := by
  obtain ⟨ρ, hρ⟩ :=
    PeripheralActionTests.exists_isKnotPeripheralAction Knot.SphereTube.greatCircle R A
  refine ⟨ρ, hρ, ?_⟩
  have h1 : (ρ (QuantumTorus.threaded A detForm (0, 1))).HasEigenvector
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) (KnotSkeinModule.empty _ R A) ∨
      KnotSkeinModule.empty Knot.SphereTube.greatCircle R A = 0 := by
    by_cases h0 : KnotSkeinModule.empty Knot.SphereTube.greatCircle R A = 0
    · exact Or.inr h0
    · refine Or.inl ⟨?_, h0⟩
      rw [Module.End.mem_eigenspace_iff, (PeripheralActionTests.greatCircle_values hρ).1, neg_smul]
  rw [← aeval_algHom_apply]
  rcases h1 with h1 | h1
  · rw [Module.End.aeval_apply_of_hasEigenvector h1, map_smul,
      PeripheralActionTests.inclusionToSphere_empty]
  · rw [← PeripheralActionTests.inclusionToSphere_empty (K := Knot.SphereTube.greatCircle), h1]
    simp

/-- Times `A² - A⁻²` the unknot value is `(-1)^(n-1) (A^(2n) - A^(-2n))`. -/
theorem unknot_value_mul (n : ℕ) :
    (Chebyshev.S R ((n : ℤ) - 1)).eval (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) *
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) =
      (-1) ^ (n + 1) * ((A : R) ^ (2 * n) - ((A⁻¹ : Rˣ) : R) ^ (2 * n)) := by
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hk : ((k + 2 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 2 := by push_cast; ring
    have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 1 := by push_cast; ring
    rw [hk1] at ih1
    rw [hk, Chebyshev.S_add_two, eval_sub, eval_mul, eval_X]
    set a := (A : R)
    set b := ((A⁻¹ : Rˣ) : R)
    linear_combination (-(a ^ 2 + b ^ 2)) * ih1 - ih0 +
      (-1 : R) ^ (k + 1) * (a * b + 1) * (a ^ (2 * k) - b ^ (2 * k)) * hab

/-- In colour `2` the unknot has `-(A² + A⁻²)`. -/
theorem isColouredJones_unknot_two :
    IsColouredJones Knot.SphereTube.greatCircle A 2
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) := by
  simpa using isColouredJones_unknot (R := R) (A := A) 2

/-- In colour `2` it is the class in the 3-sphere of a framed knot whose core is the parallel of
the knot on a zero-framed tube. -/
theorem exists_parallel_of_isColouredJones_two {J : R} (hJ : IsColouredJones K A 2 J) :
    ∃ T : Knot.Tube K, T.IsZeroFramed ∧ ∃ (L : FramedLink (𝓡 3) K.complement)
      (c : C(Circle, K.complement)), L.HasCores (fun _ : Fin 1 => c) ∧
        (∀ z : Circle, c z = tubeCollar T ((1, z), 0)) ∧
        inclusionToSphere K R A (SkeinModule.mk _ R A L) = J • SphereSkeinModule.empty R A := by
  obtain ⟨ρ, ⟨T, hT, h, rfl⟩, hJ⟩ := hJ
  obtain ⟨L, c, hL, hcores, hc⟩ :=
    h.exists_hasCores_map_torusThreaded R A (p := 0) (q := 1) isCoprime_one_right
  refine ⟨T, hT, L, c, hcores, fun z => by rw [hc, zpow_zero, zpow_one], ?_⟩
  have hS : Chebyshev.S R (((2 : ℕ) : ℤ) - 1) = X := by
    norm_num
  rw [hS, aeval_X, PeripheralActionTests.peripheralAction_threaded] at hJ
  rw [← hJ]
  refine congrArg _ ?_
  rw [← hL]
  exact (h.collarAction_mk_empty R A _).symm

/-- The coloured Jones expression of a diagram of a knot, with the sign `(-1) ^ n` taken off, as a
multi-bracket. -/
theorem neg_one_pow_mul_coloredJonesAt {P : Diagram.PD} (hc : Fintype.card P.Component = 1)
    (o : P.Orientation) (n : ℕ) :
    (-1) ^ n * LinkPoly.coloredJonesAt A P o (n + 1) =
      ((((-1) ^ n * A ^ (n * (n + 2))) ^ (-P.writhe o) : Rˣ) : R) *
        LinkPoly.multiBracketAt A P fun _ => Chebyshev.S R n := by
  have hs : (((-1) ^ n * A ^ (n * (n + 2))) ^ (-P.writhe o) : Rˣ) =
      ((-1) ^ n * A⁻¹ ^ ((n + 1) ^ 2 - 1)) ^ P.writhe o := by
    rw [zpow_neg, ← inv_zpow, mul_inv, ← inv_pow, ← inv_pow, inv_neg_one,
      show (n + 1) ^ 2 - 1 = n * (n + 2) from Nat.sub_eq_of_eq_add (by ring)]
  have hsq : (-1 : R) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hs, LinkPoly.coloredJonesAt, hc, LinkPoly.polynomialBracketAt_eq_multiBracketAt,
    Nat.cast_succ, add_sub_cancel_right, Nat.add_sub_cancel, mul_one, mul_assoc, mul_left_comm,
    ← mul_assoc ((-1) ^ n), hsq, one_mul]

/-- For every diagram of the knot it is the polynomial `LinkPoly.coloredJones` computed by cabling
the diagram, times the sign `(-1) ^ n` that the latter carries and the skein module does not. -/
theorem isColouredJones_coloredJones {P : Diagram.PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) (A : Rˣ) (n : ℕ) :
    IsColouredJones K A (n + 1) ((-1) ^ n *
      LaurentPolynomial.eval₂ (Int.castRingHom R) A (LinkPoly.coloredJones P o (n + 1))) := by
  obtain ⟨L, hK, D, ⟨comp, par, hm⟩, L', hL, hD⟩ := hP
  obtain ⟨e, -⟩ := hm.exists_componentEquiv
  have : Subsingleton P.Component := e.subsingleton
  have hw : LinkPoly.KauffmanDescent.selfWrithe P = P.writhe o :=
    (LinkPoly.KauffmanDescent.selfWrithe_eq P o).trans
      (Finset.sum_congr rfl fun c _ => if_pos (Subsingleton.elim _ _))
  obtain ⟨ρ, T, hT, h, rfl⟩ := PeripheralActionTests.exists_isKnotPeripheralAction K R A
  obtain ⟨φ, ε, -, hφ, -⟩ := SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  have hone : φ (SphereSkeinModule.empty R A) = 1 := hφ
  refine ⟨_, ⟨T, hT, h, rfl⟩, φ.injective ?_⟩
  rw [← aeval_algHom_apply, PeripheralActionTests.peripheralAction_threaded, aeval_algHom_apply,
    Nat.cast_succ, add_sub_cancel_right, map_smul, hone, smul_eq_mul, mul_one]
  refine (inclusion_collarAction_chebyshevS_empty h hT (hK.trans hL.toSphere) hm e hD rfl
    (LaurentPolynomial.eval₂ (Int.castRingHom R) A) (by
      rw [IsUnit.unit_spec, LaurentPolynomial.eval₂_T, zpow_one]) φ.toLinearMap hφ n).trans ?_
  rw [hw, ← neg_one_pow_mul_coloredJonesAt ((Fintype.card_congr e).trans (Fintype.card_fin 1)),
    map_mul, map_pow, map_neg, map_one]
  rfl

/-- For every colour it is, up to the same sign, the quantum integer `[n]` times the polynomial
`ColoredJones.ofLink K n`, which is `1` on the unknot, at `T = A`. -/
theorem isColouredJones_ofLink
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (A : Rˣ) (n : ℕ) :
    IsColouredJones K A n ((-1) ^ (n + 1) * LaurentPolynomial.eval₂ (Int.castRingHom R) A
      (QuantumGroup.qInt ColoredJones.v n * ColoredJones.ofLink K n)) := by
  cases n with
  | zero => simpa [QuantumGroup.qInt_zero] using isColouredJones_zero_one.1
  | succ n =>
    obtain ⟨K₀, hK⟩ := Knot.Link.exists_isotopic_toSphere K
    obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
    have hm : m ≠ 0 := Nat.one_le_iff_ne_zero.1 (ColoredJones.one_le_of_isClosure hw)
    obtain ⟨ρ, hρ⟩ := PeripheralActionTests.exists_isKnotPeripheralAction K R A
    have h : LaurentPolynomial.invert (ColoredJones.unnormalized (n + 1) m w) =
        QuantumGroup.qInt ColoredJones.v (n + 1 : ℕ) * ColoredJones.ofLink K (n + 1) := by
      rw [ColoredJones.unnormalized_of_ne_zero _ hm, map_mul, ColoredJones.invert_qInt,
        ColoredJones.ofLink_eq_invert_normalized hw hK.symm]
    refine ⟨ρ, hρ, ?_⟩
    rw [← h, Nat.cast_succ, add_sub_cancel_right,
      FurtherNotions.ColouredJones.inclusion_peripheralAction_eq_smul_iff
        (ColoredJones.isJonesFunction_wordFunction (R := ℤ) hK hw) hρ,
      FurtherNotions.ColouredJones.wordFunction_natCast_add_one, pow_succ, pow_succ,
      mul_neg_one, mul_neg_one, neg_neg]

/-- The bracket of the standard code of the left trefoil, coloured by its core. -/
theorem multiBracketAt_trefoilCode {S : Type*} [CommRing S] [Nontrivial S] (a : Sˣ) :
    LinkPoly.multiBracketAt a (Diagram.Example.trefoilCode true) (fun _ => (X : S[X])) =
      (-(a : S) ^ 2 - ((a⁻¹ : Sˣ) : S) ^ 2) *
        ((a : S) ^ 7 - (a : S) ^ 3 - ((a⁻¹ : Sˣ) : S) ^ 5) :=
  multiBracketAt_trefoilCode_X a

/-- In colour `2` the left trefoil has `(A² + A⁻²) (A¹⁶ - A¹² - A⁴)`: minus `A² + A⁻²` times its
Jones polynomial.  On a knot other than the unknot the longitude cannot be exchanged with the
meridian. -/
theorem isColouredJones_leftTrefoil_two :
    IsColouredJones Knot.leftTrefoil.toSphere A 2
      (((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) * ((A : R) ^ 16 - (A : R) ^ 12 - (A : R) ^ 4)) := by
  obtain ⟨ρ, hρ⟩ :=
    PeripheralActionTests.exists_isKnotPeripheralAction Knot.leftTrefoil.toSphere R A
  obtain ⟨T, hT, h, rfl⟩ := hρ
  refine ⟨_, ⟨T, hT, h, rfl⟩, ?_⟩
  rw [← aeval_algHom_apply, PeripheralActionTests.peripheralAction_threaded, aeval_algHom_apply,
    show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) from rfl]
  exact inclusion_collarAction_longitude_leftTrefoil hT h

/-- **The coloured Jones polynomials are the invariants of Reshetikhin and Turaev**: at a unit `A`
of a field that is not a root of unity, the one in colour `n + 1` is `(-1) ^ n` times the value of
the knot with framing zero for quantum `sl₂` at the parameter `v = A ^ 2` and its irreducible module
of highest weight `n`, which has dimension `n + 1`. -/
theorem isColouredJones_iff_isLinkValue {F : Type*} [Field F] {A : Fˣ} (hA : ¬ IsOfFinOrder A)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) (x : F) :
    IsColouredJones K A (n + 1) x ↔
      QuantumInvariant.IsLinkValue (QuantumGroup.CartanDatum.typeA 1) A
        (⟨K, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => (n : ℤ)) ((-1) ^ n * x) := by
  obtain ⟨K₀, hK⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
  have hJ := ColoredJones.isJonesFunction_wordFunction (R := ℤ) hK hw
  have hsq : (-1 : F) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [FurtherNotions.ColouredJones.isLinkValue_iff_eq_eval₂ hJ hA n, IsColouredJones, Nat.cast_succ,
    add_sub_cancel_right]
  constructor
  · rintro ⟨ρ, hρ, hx⟩
    rw [(FurtherNotions.ColouredJones.inclusion_peripheralAction_eq_smul_iff hJ hρ n x).1 hx,
      ← mul_assoc, hsq, one_mul]
  · intro hx
    obtain ⟨ρ, hρ⟩ := PeripheralActionTests.exists_isKnotPeripheralAction K F A
    refine ⟨ρ, hρ, (FurtherNotions.ColouredJones.inclusion_peripheralAction_eq_smul_iff hJ hρ n x).2 ?_⟩
    rw [← hx, ← mul_assoc, hsq, one_mul]

end ColouredJonesTests

end Skein

end
