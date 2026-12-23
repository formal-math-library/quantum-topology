import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SliceLevel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.UpperLetterMove
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SideTwist
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceTwist

/-!
# The letters on the slice of a coloured point

The twist polynomial in the curve across a hole on the upper side gives the twist of that petal,
and the twists along the two curves across the second hole and about it give the upper letters.
These operators follow the diffeomorphisms of the letters on the slice, are products of twists
beside the chord, and move the vectors of interior combs as the letters do.

## Main results

* `Canon.QuantumRep.exists_petalTwists`;
* `Canon.QuantumRep.mul_upperLetterOperator`, `Canon.QuantumRep.roundMarked_eq`;
* `Canon.QuantumRep.exists_upperLetters`.
-/

noncomputable section

open Polynomial (aeval)
open scoped Manifold ContDiff

namespace Canon.QuantumRep

open StandardSurface HandlebodyProfile RegularFunction StrandShift BHMVPlanar

variable {g j r : ℕ} {A : ℂˣ}

/-- A product of scalars and twists beside the chord keeps the slice. -/
theorem mem_petalSlice_of_mem_closure (hg : 0 < g) {T : Module.End ℂ (bhmvStateSpace ℂ A [g + 1])}
    (hT : T ∈ Submonoid.closure (besideTwists A g r)) :
    ∀ v ∈ petalSlice A g j, T v ∈ petalSlice A g j := by
  induction hT using Submonoid.closure_induction with
  | mem T hT =>
    rcases hT with ⟨a, -, rfl⟩ | ⟨κ, hκ, rfl⟩
    · exact fun v hv => Submodule.smul_mem _ a hv
    · exact aeval_flatLift_mem hg
        (fun y v hv => sideRepresentation_mem_petalSlice (j := j) hg y (v := v) hv) hκ _
  | one => exact fun v hv => hv
  | mul T T' _ _ hT hT' => exact fun v hv => hT _ (hT' v hv)

/-- The twists of the petals: they follow the twists across the holes on the upper side, are
products of twists beside the chord, and multiply interior combs by the twists of the colours. -/
theorem exists_petalTwists (hg : 2 ≤ g) (hj : Even j) (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot A (4 * r)) :
    ∃ D₀ : Fin g → (Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))ˣ,
      (∀ m : Fin g, Intertwines (G := StandardCollar.surface (g + 1))
          (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
          (injective_sideEmbedding (by omega))
          (isOrientationPreserving_sideEmbedding (by omega))
          (petalSlice A g j) (arcTwistMarked g true m.isLt 1) (D₀ m : Module.End ℂ _) ∧
        Intertwines (G := StandardCollar.surface (g + 1))
          (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
          (injective_sideEmbedding (by omega))
          (isOrientationPreserving_sideEmbedding (by omega))
          (petalSlice A g j) (arcTwistMarked g true m.isLt 1)⁻¹
          (((D₀ m)⁻¹ : (Module.End ℂ _)ˣ) : Module.End ℂ _)) ∧
      (∀ m, (D₀ m : Module.End ℂ _) ∈ Submonoid.closure (besideTwists A g r) ∧
        (((D₀ m)⁻¹ : (Module.End ℂ _)ˣ) : Module.End ℂ _) ∈
          Submonoid.closure (besideTwists A g r)) ∧
      (∀ (m : Fin g) y, (D₀ m : Module.End ℂ _) * pointedRepresentation A (by omega) y =
        pointedRepresentation A (by omega)
            (skeinMap _ ℂ A (restrictDiffeo (arcTwistMarked g true m.isLt 1)) y) *
          (D₀ m : Module.End ℂ _)) ∧
      ∀ {δ : ℂ} (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ : δ ≠ 0) (m : Fin g) σ,
        IsInterior j r 0 σ → ∀ l,
        (D₀ m : Module.End ℂ _) (combVector (slicePetalModel (g := g) hδA hδ hj) A σ l) =
          ((-1 : ℂ) ^ σ (.inl m) * (A : ℂ) ^ (σ (.inl m) ^ 2 + 2 * σ (.inl m))) •
            combVector (slicePetalModel (g := g) hδA hδ hj) A σ l := by
  have hg0 : 0 < g := by omega
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hW := fun y (v : bhmvStateSpace ℂ A [g + 1]) hv =>
    sideRepresentation_mem_petalSlice (j := j) hg0 y (v := v) hv
  let T : Fin g → Module.End ℂ (bhmvStateSpace ℂ A [g + 1]) := fun m =>
    aeval (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
      (SkeinAlgebra.mk _ ℂ A (arcCurve (g + 1) true (Nat.succ_lt_succ m.isLt)).flatLift))
      (Skein.twistPolynomial A r)
  have hT : ∀ m, T m ^ (4 * r) = 1 := fun m => Skein.aeval_twistPolynomial_pow hA (by omega)
    (aeval_flatLift_colour_eq_zero hA (by omega) hrC _)
  have hmem : ∀ m, T m ∈ Submonoid.closure (besideTwists A g r) := fun m =>
    Submonoid.subset_closure (Or.inr ⟨_, lt_incl_arcCurve true _ m.1.succ_pos, rfl⟩)
  refine ⟨fun m => ⟨T m, T m ^ (4 * r - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hT], by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hT]⟩,
    fun m => ⟨(intertwines_arcTwist_true hg0 hW hA (by omega) hrC m.isLt).1, ?_⟩,
    fun m => ⟨hmem m, pow_mem (hmem m) _⟩, fun m y => LinearMap.ext fun v =>
      (intertwines_arcTwist_true hg0 (W := ⊤) (fun _ _ _ => trivial) hA (by omega) hrC
        m.isLt).1.map_apply y v trivial,
    fun hδA hδ m σ hσ l => aeval_twistPolynomial_combVector (loop_eq_neg_qInt_two hδA) hδ rfl hr hA
      hg hj m hσ l⟩
  have h := (intertwines_arcTwist_true hg0 hW hA (by omega) hrC m.isLt).2
  rwa [arcTwistMarked_inv]

/-- The operator of the circle round the first hole twists as the twists about the hole. -/
theorem mul_aeval_rangeCurve (hg : 0 < g) (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    {c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))}
    (hc : Subtype.val '' c.range = (rangeCurve g zero_lt_one hg).range)
    (y : SkeinAlgebra ((StandardCollar.orientation g).restrict
      (puncturedOpens ({base g} : Finset (Surface g)))) ℂ A) :
    aeval (pointedRepresentation A hg (SkeinAlgebra.mk _ ℂ A c.flatLift))
          (Skein.twistPolynomial A r ^ (4 * r - 1)) * pointedRepresentation A hg y =
        pointedRepresentation A hg
            (skeinMap _ ℂ A (restrictDiffeo (holeTwistMarked g hg 1)) y) *
          aeval (pointedRepresentation A hg (SkeinAlgebra.mk _ ℂ A c.flatLift))
            (Skein.twistPolynomial A r ^ (4 * r - 1)) ∧
      aeval (pointedRepresentation A hg (SkeinAlgebra.mk _ ℂ A c.flatLift))
          (Skein.twistPolynomial A r) * pointedRepresentation A hg y =
        pointedRepresentation A hg
            (skeinMap _ ℂ A (restrictDiffeo (holeTwistMarked g hg (-1))) y) *
          aeval (pointedRepresentation A hg (SkeinAlgebra.mk _ ℂ A c.flatLift))
            (Skein.twistPolynomial A r) := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hadd := adds_flatLift_circle (R := ℂ) (A := A) (show 1 < g + 1 by omega)
    (fun L => isTQFTOperator_bhmvRepresentation ℂ A _ L)
    (range_parallel_holeRing (show 1 < g + 1 by omega))
  rw [← pointedRepresentation_flatLift_rangeCurve (A := A) hg hc] at hadd
  have hhole := intertwines_holeTwist_zero (W := ⊤) hg hA hr hrC hadd fun _ _ => trivial
  rw [map_pow]
  exact ⟨LinearMap.ext fun v => hhole.2.map_apply y v trivial,
    LinearMap.ext fun v => hhole.1.map_apply y v trivial⟩

/-- The push round the first hole is the commutator of the pair across it with the twist about
it. -/
theorem roundMarked_eq (hg : 2 ≤ g) :
    roundMarked g hg = (arcPairMarked hg)⁻¹ * holeTwistMarked g (by omega : 0 < g) 1 *
      arcPairMarked hg * holeTwistMarked g (by omega : 0 < g) (-1) :=
  Subtype.ext (Homeomorph.ext fun x => congrArg (fun z => (arcPair (by omega : 0 < g)).symm
    (twist g zero_lt_one (by omega : 1 ≤ g) 1 (arcPair (by omega : 0 < g)
      ((twist g zero_lt_one (by omega : 1 ≤ g) 1).symm z))))
    ((arcPair (by omega : 0 < g)).symm_apply_apply x))

/-- Units following elements of a group make the two conjugated commutators with elements following
a pair of inverse ones follow the conjugated commutators of the group. -/
private theorem mul_conj_commutator {G S B : Type*} [Group G] [Monoid B] {σ : G → S → S}
    (hσ : ∀ f f' y, σ (f * f') y = σ f (σ f' y)) (hσ1 : ∀ y, σ 1 y = y) {Φ : S → B}
    {h τ k k' : G} {H u : Bˣ} {P Q : B} (hH : ∀ y, ↑H * Φ y = Φ (σ h y) * ↑H)
    (hu : ∀ y, ↑u * Φ y = Φ (σ τ y) * ↑u) (hP : ∀ y, P * Φ y = Φ (σ k y) * P)
    (hQ : ∀ y, Q * Φ y = Φ (σ k' y) * Q) (y : S) :
    ↑H * (↑u⁻¹ * P * ↑u * Q) * ↑H⁻¹ * Φ y =
        Φ (σ (h * (τ⁻¹ * k * τ * k') * h⁻¹) y) * (↑H * (↑u⁻¹ * P * ↑u * Q) * ↑H⁻¹) ∧
      ↑H * (P * ↑u⁻¹ * Q * ↑u) * ↑H⁻¹ * Φ y =
        Φ (σ (h * (k * τ⁻¹ * k' * τ) * h⁻¹) y) * (↑H * (P * ↑u⁻¹ * Q * ↑u) * ↑H⁻¹) := by
  have hmul : ∀ {f f' : G} {T T' : B}, (∀ y, T * Φ y = Φ (σ f y) * T) →
      (∀ y, T' * Φ y = Φ (σ f' y) * T') → ∀ y, T * T' * Φ y = Φ (σ (f * f') y) * (T * T') :=
    fun h h' y => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, hσ]
  have hinv : ∀ {f : G} (T : Bˣ), (∀ y, ↑T * Φ y = Φ (σ f y) * ↑T) →
      ∀ y, ↑T⁻¹ * Φ y = Φ (σ f⁻¹ y) * (↑T⁻¹ : B) := fun T h y => by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_assoc, Units.mul_inv, mul_one, ← hσ,
      mul_inv_cancel, hσ1]
  exact ⟨hmul (hmul hH (hmul (hmul (hmul (hinv u hu) hP) hu) hQ)) (hinv H hH) y,
    hmul (hmul hH (hmul (hmul (hmul hP (hinv u hu)) hQ) hu)) (hinv H hH) y⟩

/-- An operator following the pair of twists across the first hole and one adding the longitudes of
the second hole make the operator of each letter follow its diffeomorphism. -/
theorem mul_upperLetterOperator (hg : 2 ≤ g) (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    {c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))}
    (hc : Subtype.val '' c.range = (rangeCurve g zero_lt_one (by omega : 0 < g)).range)
    {u : (Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))ˣ}
    (hu : ∀ y, (u : Module.End ℂ _) * pointedRepresentation A (by omega) y =
      pointedRepresentation A (by omega) (skeinMap _ ℂ A (restrictDiffeo (arcPairMarked hg)) y) *
        (u : Module.End ℂ _))
    (i : Fin g) (pos : Bool)
    (y : SkeinAlgebra ((StandardCollar.orientation g).restrict
      (puncturedOpens ({base g} : Finset (Surface g)))) ℂ A) :
    upperLetterOperator A (Skein.twistPolynomial A r ^ (4 * r - 1)) (Skein.twistPolynomial A r)
        (pointedRepresentation A (by omega) (SkeinAlgebra.mk _ ℂ A c.flatLift)) u i pos *
        pointedRepresentation A (by omega) y =
      pointedRepresentation A (by omega)
          (skeinMap _ ℂ A (restrictDiffeo (upperLetterDiffeo hg i pos)) y) *
        upperLetterOperator A (Skein.twistPolynomial A r ^ (4 * r - 1)) (Skein.twistPolynomial A r)
          (pointedRepresentation A (by omega) (SkeinAlgebra.mk _ ℂ A c.flatLift)) u i pos := by
  have hg0 : 0 < g := by omega
  let σ := (skeinMap ((StandardCollar.orientation g).restrict
    (puncturedOpens ({base g} : Finset (Surface g)))) ℂ A).comp restrictDiffeo
  have key := mul_conj_commutator (σ := fun f z => σ f z)
    (fun f f' z => by simp only [map_mul]; rfl) (fun z => by simp only [map_one]; rfl)
    (Φ := pointedRepresentation A hg0) (h := holesTurnMarked g i.1.succ_pos i.2 1)
    (H := holeTurn A i.1.succ_pos i.2) (holeTurn_mul hg0 _ _) hu
    (fun z => (mul_aeval_rangeCurve hg0 hA hr hc z).1)
    (fun z => (mul_aeval_rangeCurve hg0 hA hr hc z).2) y
  cases pos
  · have hround : (roundMarked g hg)⁻¹ = holeTwistMarked g hg0 1 * (arcPairMarked hg)⁻¹ *
        holeTwistMarked g hg0 (-1) * arcPairMarked hg := by
      simp only [roundMarked_eq hg, mul_inv_rev, inv_inv, holeTwistMarked_inv, neg_neg, mul_assoc]
    simp only [upperLetterOperator, upperLetterDiffeo, Bool.false_eq_true, if_false, hround]
    exact key.2
  · simp only [upperLetterOperator, upperLetterDiffeo, if_true, roundMarked_eq hg]
    exact key.1

/-- A circle round the first hole off the base point. -/
theorem exists_puncturedRangeCurve (hg : 0 < g) :
    ∃ c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g))),
      Subtype.val '' c.range = (rangeCurve g zero_lt_one hg).range := by
  obtain ⟨c, hc⟩ := (rangeCurve g zero_lt_one hg).exists_of_forall_mem
    (U := puncturedOpens ({base g} : Finset (Surface g))) fun t => by
      suffices rangeCurve g zero_lt_one hg t ≠ base g by simpa [puncturedOpens] using this
      intro h
      have h2 := congrArg (fun x => incl x 2) h
      simp [incl_rangeCurve, rangePoint] at h2
      exact (Real.sqrt_pos.2 (profile_rangePlane_pos zero_lt_one hg t)).ne' h2
  refine ⟨c, ?_⟩
  rw [SimpleClosedCurve.range, ← Set.range_comp]
  exact congrArg Set.range (funext hc)

/-- The twists along the curves across the second hole give an operator following the pair of
twists across the first. -/
theorem exists_arcPairUnit (hg : 2 ≤ g) (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) :
    ∃ u : (Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))ˣ,
      (∀ y, (u : Module.End ℂ _) * pointedRepresentation A (by omega) y =
        pointedRepresentation A (by omega)
          (skeinMap _ ℂ A (restrictDiffeo (arcPairMarked hg)) y) *
        (u : Module.End ℂ _)) ∧
      (u : Module.End ℂ _) =
        aeval (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
            (SkeinAlgebra.mk _ ℂ A (arcCurve (g + 1) true (show 1 < g + 1 by omega)).flatLift))
            (Skein.twistPolynomial A⁻¹ r) *
          aeval (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
            (SkeinAlgebra.mk _ ℂ A (arcCurve (g + 1) false (show 1 < g + 1 by omega)).flatLift))
            (Skein.twistPolynomial A r) := by
  have hg0 : 0 < g := by omega
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let T : Bool → Module.End ℂ (bhmvStateSpace ℂ A [g + 1]) := fun s =>
    aeval (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
      (SkeinAlgebra.mk _ ℂ A (arcCurve (g + 1) s (Nat.succ_lt_succ hg0)).flatLift))
      (Skein.twistPolynomial A r)
  have hT : ∀ s, T s ^ (4 * r) = 1 := fun s => Skein.aeval_twistPolynomial_pow hA (by omega)
    (aeval_flatLift_colour_eq_zero hA hr hrC _)
  let t : Bool → (Module.End ℂ (bhmvStateSpace ℂ A [g + 1]))ˣ := fun s =>
    ⟨T s, T s ^ (4 * r - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega), hT], by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hT]⟩
  refine ⟨(t true)⁻¹ * t false, fun y => ?_, ?_⟩
  · have hpair : arcPairMarked hg =
        arcTwistMarked g true hg0 (-1) * arcTwistMarked g false hg0 (-1) :=
      Subtype.ext (Homeomorph.ext fun _ => rfl)
    have h := fun s => intertwines_arcTwist_zero hg0 (W := ⊤) (fun _ _ _ => trivial) hA hr hrC s
    refine LinearMap.ext fun v => ?_
    rw [hpair]
    exact ((h true).2.mul (h false).1).map_apply y v trivial
  · rw [Skein.aeval_twistPolynomial_inv_eq_pow hA (by omega)
      (aeval_flatLift_colour_eq_zero hA hr hrC _)]
    rfl

/-- The upper letters: they have the bands of the letters, follow their diffeomorphisms on the
slice, are products of twists beside the chord, and move interior combs by the letters. -/
theorem exists_upperLetters (hg : 2 ≤ g) (hj : Even j) (hjr : j + 2 ≤ r)
    (hA : IsPrimitiveRoot A (4 * r)) :
    ∃ U₀ : Fin g → Bool → Module.End ℂ (bhmvStateSpace ℂ A [g + 1]),
      (∀ i pos, IsLetterBand (pointedRepresentation A (by omega))
        (Skein.twistPolynomial A r ^ (4 * r - 1)) (Skein.twistPolynomial A r)
        (upperLetterBand i pos) (upperLetterClass i pos) (upperLetterDiffeo hg i pos)
        (U₀ i pos)) ∧
      (∀ i pos, Intertwines (G := StandardCollar.surface (g + 1))
          (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding (by omega))
          (injective_sideEmbedding (by omega))
          (isOrientationPreserving_sideEmbedding (by omega))
          (petalSlice A g j) (upperLetterDiffeo hg i pos) (U₀ i pos)) ∧
      (∀ i pos, U₀ i pos ∈ Submonoid.closure (besideTwists A g r)) ∧
      ∀ {δ : ℂ} (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ : δ ≠ 0) i pos σ,
        IsInterior j r 0 σ → ∀ l,
        U₀ i pos (combVector (slicePetalModel (g := g) hδA hδ hj) A σ l) =
          ((A ^ upperExponent j pos : ℂˣ) : ℂ) • (slicePetalModel hδA hδ hj).v
            ((HandleLetter.upper i pos).colours j (petalColours σ))
            ((TL.stableStrands δ).letterMove A j (petalColours σ) (.upper i pos) *
              (TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g)) := by
  have hg0 : 0 < g := by omega
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hA4 : orderOf (A ^ 4) = r := (hA.pow (a := 4) (by omega) rfl).eq_orderOf.symm
  obtain ⟨c, hc⟩ := exists_puncturedRangeCurve hg0
  obtain ⟨u, hu, hu'⟩ := exists_arcPairUnit hg hA (r := r) (by omega)
  set C := pointedRepresentation A hg0 (SkeinAlgebra.mk _ ℂ A c.flatLift) with hC
  let U₀ := fun i pos => upperLetterOperator A (Skein.twistPolynomial A r ^ (4 * r - 1))
    (Skein.twistPolynomial A r) C u i pos
  have hband := isLetterBand_upperLetter hg (Skein.twistPolynomial A r ^ (4 * r - 1))
    (Skein.twistPolynomial A r) hc u hu
  have hmem : ∀ i pos, U₀ i pos ∈ Submonoid.closure (besideTwists A g r) := fun i pos =>
    Submonoid.closure_mono (fun T hT => Or.inr hT)
      (IsLetterBand.mem_closure hg0 (P := Skein.twistPolynomial A r) (a := 4 * r - 1) (b := 1)
        (e := upperLetterBand i pos) (by rw [pow_one]; exact hband i pos))
  refine ⟨U₀, hband, fun i pos => intertwines_of_mul_eq hg0
    (mul_upperLetterOperator hg hA (by omega) hc hu i pos)
    (mem_petalSlice_of_mem_closure hg0 (hmem i pos)), hmem, fun {δ} hδA hδ i pos σ hσ l => ?_⟩
  show upperLetterOperator A _ _ C u i pos _ = _
  rw [hC, upperLetterOperator_twistPolynomial_pow hA (by omega) hrC hg0 hc u i pos]
  exact upperLetterOperator_comb hA (by omega) hrC hA4 hδA hδ hj (by omega) hg hc u hu' i pos hσ l

end Canon.QuantumRep

end
