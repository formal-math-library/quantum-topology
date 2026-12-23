import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyColourInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.WRTRoot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TauThreeUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentedExistence
import Canon.Other.Proofs.QuantumInvariant.WRT.WittenLie

/-!
# The colour of the alcove is a Kirby colour

At the root of the level `k` the coloured numbers of `Ω_g` are a power of one scalar, with exponent
the number of components, times those of the colour of the alcove. So that colour is a Kirby
colour too, and every connected manifold has exactly one invariant in Witten's normalisation at
every level.

## Main results

* `Canon.CartanDatum.IsNormalisedSimple.isKirbyColour_alcoveColour`
* `Canon.ClosedOrientedManifold.existsUnique_isWittenLieInvariant`
-/

noncomputable section

namespace Canon

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : ℕ}

namespace CartanDatum

omit [Fintype I] in
/-- The lacing number times the dual Coxeter number is at most the shifted level. -/
theorem le_shiftedLevel (k : ℕ) : D.lacingNumber * D.dualCoxeterNumber ≤ D.shiftedLevel k :=
  Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- The weights of the colour of the level are those of the fundamental alcove. -/
theorem IsNormalisedSimple.mem_alcoveWeights_iff (h : D.IsNormalisedSimple) (k : ℕ) (w : I → ℕ) :
    w ∈ D.alcoveWeights k ↔
      (fun i => (w i : ℤ)) ∈ D.fundamentalAlcove (D.shiftedLevel k) := by
  classical
  simp only [alcoveWeights, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hw i
  obtain ⟨φ, hφ⟩ := h.1.exists_isHighestShortRoot
  obtain ⟨θ, hθ⟩ := h.1.exists_isHighestRoot
  have hwall := hw.2 φ θ hφ (by
    rwa [IsAlcoveWallRoot, if_pos (Dvd.intro _ rfl : D.lacingNumber ∣ D.shiftedLevel k)])
  rw [h.2 φ hφ.1] at hwall
  have hle : ∀ j, (1 : ℤ) ≤ θ j := fun j => by
    classical
    simpa using hθ.2 (Finsupp.single j 1)
      ⟨⟨1, one_mem _, j, rfl⟩, Finsupp.single_nonneg.2 zero_le_one⟩ j
  have hsum : (w i : ℤ) + 1 ≤
      D.weightPairing ((fun i => (w i : ℤ)) + D.weylVector) θ := by
    rw [weightPairing, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
    · have hd : (1 : ℤ) ≤ D.d i := by exact_mod_cast D.d_pos i
      simp only [Pi.add_apply, weylVector, smul_eq_mul]
      nlinarith [hle i, hd, (Int.natCast_nonneg (w i)),
        mul_le_mul (hle i) hd zero_le_one ((hle i).trans' zero_le_one)]
    · simp only [Pi.add_apply, weylVector, smul_eq_mul]
      exact mul_nonneg ((hle j).trans' zero_le_one) (by positivity)
  omega

/-- At the root of a level the level character of a Weyl module at zero is its quantum
dimension. -/
theorem IsFiniteType.levelCharacter_zero_eq_quantumDimension (hD : D.IsFiniteType) (ℓ : ℕ)
    (w : I → ℕ) :
    D.levelCharacter ℓ w 0 =
      D.weylQuantumDimension (D.quantumParameter (D.kirbyLevelRoot ℓ)) w := by
  have := finite_weylModule_of_isFiniteType
    (ζ := D.quantumParameter (D.kirbyLevelRoot ℓ)) hD w
  rw [levelCharacter_zero]
  exact (trace_pivotalElement_eq_weightedCharacterSum hD (hD.rMatrixRoot_pow _)
    (isTypeOne_weylModule D _ w)).symm

/-- The coefficient of a weight of the alcove in the colour of the level is its dimension. -/
theorem alcoveColour_apply {w : I → ℕ} (hw : w ∈ D.alcoveWeights k) :
    D.alcoveColour k w =
      D.weylQuantumDimension (D.quantumParameter (D.shiftedLevelRoot k)) w := by
  classical
  simp [alcoveColour, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]

/-- Outside the alcove the colour of the level has no coefficient. -/
theorem alcoveColour_apply_of_notMem {w : I → ℕ} (hw : w ∉ D.alcoveWeights k) :
    D.alcoveColour k w = 0 := by
  classical
  simp [alcoveColour, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]

/-- **The numbers of `Ω_g` are a power of one scalar times those of the colour of the alcove.** -/
theorem IsNormalisedSimple.exists_isColourValue_alcoveColour (hD : D.IsNormalisedSimple) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (n : ℕ) (J : Type) [Fintype J] (β : BraidGroup n) (f : Fin n → J) (x y : ℂ),
      D.IsColourValue (D.shiftedLevelRoot k) β f
        (fun _ => D.kirbyCandidate (D.shiftedLevelRoot k)) x →
      D.IsColourValue (D.shiftedLevelRoot k) β f (fun _ => D.alcoveColour k) y →
      x = c ^ Fintype.card J * y := by
  classical
  have hfin := hD.1.1
  set ℓ := D.shiftedLevel k with hℓ
  have hℓd : D.lacingNumber ∣ ℓ := Dvd.intro _ rfl
  let A := {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
  let _ : Fintype A := (hD.1.finite_natCast_mem_fundamentalAlcove ℓ).fintype
  obtain ⟨a, c, hc, ha, hexp⟩ := hD.exists_alcoveExpansion hℓd (D.le_shiftedLevel k)
  refine ⟨c, hc, fun n J _ β f x y hx hy => ?_⟩
  have hroot : D.shiftedLevelRoot k = D.kirbyLevelRoot ℓ := rfl
  have hfix : ∀ p, f (BraidGroup.toPerm β p) = f p := fun p =>
    (hx.1.2 _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  choose v hv using fun h : J → A =>
    exists_isColouredInvariant_weylModule (k := ℂ) (fun j => (h j).1) hfin
      (hfin.rMatrixRoot_pow (D.kirbyLevelRoot ℓ)) β f hfix
  rw [hroot] at hx hy
  have hcoef : ∀ b : A, D.alcoveColour k b.1 = D.levelCharacter ℓ b.1 0 := fun b => by
    rw [alcoveColour_apply ((hD.mem_alcoveWeights_iff k _).2 b.2), hroot,
      hfin.levelCharacter_zero_eq_quantumDimension]
  obtain ⟨-, value, hvalue, rfl⟩ := hy
  have hsum : ∑ g ∈ Fintype.piFinset fun _ : J => (D.alcoveColour k).support,
      (∏ j, D.alcoveColour k (g j)) * value g =
      ∑ h : J → A, (∏ j, D.levelCharacter ℓ (h j).1 0) * v h := by
    symm
    refine Finset.sum_bij_ne_zero (fun h _ _ => fun j => (h j).1) (fun h _ hne => ?_)
      (fun h _ _ h' _ _ e => funext fun j => Subtype.ext (congrFun e j)) (fun g hg _ => ?_)
      fun h _ hne => ?_
    · simp only [Fintype.mem_piFinset, Finsupp.mem_support_iff]
      exact fun j => (hcoef (h j)).symm ▸
        Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hne) j (Finset.mem_univ j)
    · simp only [Fintype.mem_piFinset, Finsupp.mem_support_iff] at hg
      have hmem : ∀ j, (fun i => (g j i : ℤ)) ∈ D.fundamentalAlcove ℓ := fun j =>
        (hD.mem_alcoveWeights_iff k _).1 (by
          by_contra h
          exact hg j (alcoveColour_apply_of_notMem h))
      refine ⟨fun j => ⟨g j, hmem j⟩, Finset.mem_univ _, ?_, rfl⟩
      rename_i hne
      have hg' : g ∈ Fintype.piFinset fun _ : J => (D.alcoveColour k).support := by
        simpa [Fintype.mem_piFinset] using hg
      have hp : ∀ j, D.levelCharacter ℓ (g j) 0 = D.alcoveColour k (g j) :=
        fun j => (hcoef ⟨g j, hmem j⟩).symm
      rw [show v (fun j => ⟨g j, hmem j⟩) = value g from
        (hv fun j => ⟨g j, hmem j⟩).unique hfin (hvalue g hg')]
      simpa only [hp] using hne
    · have hg' : (fun j => (h j).1) ∈
          Fintype.piFinset fun _ : J => (D.alcoveColour k).support := by
        simp only [Fintype.mem_piFinset, Finsupp.mem_support_iff]
        exact fun j => (hcoef (h j)).symm ▸
          Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hne) j (Finset.mem_univ j)
      rw [(hv h).unique hfin (hvalue _ hg')]
      exact congrArg (· * _) (Finset.prod_congr rfl fun j _ => (hcoef (h j)).symm)
  rw [hexp n J β f _ x v hx hv, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.prod_congr rfl fun j _ => ha (h j), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, mul_assoc]

/-- **The colour of the alcove at a level is a Kirby colour.** -/
theorem IsNormalisedSimple.isKirbyColour_alcoveColour (hD : D.IsNormalisedSimple) (k : ℕ) :
    D.IsKirbyColour (D.shiftedLevelRoot k) (D.alcoveColour k) := by
  classical
  have hfin := hD.1.1
  obtain ⟨c, hc, key⟩ := hD.exists_isColourValue_alcoveColour k
  obtain ⟨-, ⟨-, ⟨hbase, hrev, hslide⟩, hcurl⟩, -⟩ :=
    hD.isWRTRoot_kirbyLevelRoot (Dvd.intro _ rfl : D.lacingNumber ∣ D.shiftedLevel k)
      (D.le_shiftedLevel k)
  have link : ∀ (F : SpatialFramedLink) (y : ℂ),
      D.IsLinkColourValue (D.shiftedLevelRoot k) F (fun _ => D.alcoveColour k) y →
      D.IsLinkColourValue (D.shiftedLevelRoot k) F
        (fun _ => D.kirbyCandidate (D.shiftedLevelRoot k)) (c ^ F.numComponents * y) := by
    rintro F y ⟨-, n, β, f, hl, hy⟩
    obtain ⟨x, hx⟩ := exists_isColourValue hfin (D.shiftedLevelRoot k)
      (fun _ => D.kirbyCandidate (D.shiftedLevelRoot k)) hl
    refine ⟨hfin, n, β, f, hl, ?_⟩
    have := key n _ β f x y hx hy
    rw [Fintype.card_fin] at this
    exact this ▸ hx
  refine ⟨⟨hbase, fun F r x y hx hy => ?_, fun F F' x y h hx hy => ?_⟩, fun ε => ?_⟩
  · have := hrev F r _ _ (link F x hx) (link _ y hy)
    exact mul_left_cancel₀ (pow_ne_zero _ hc) this
  · obtain ⟨A, B, ⟨_, eA, -⟩, ⟨e, -⟩, ⟨_, eB, -⟩⟩ := id h
    have hn : F'.numComponents = F.numComponents :=
      (Fin.equiv_iff_eq.1 ⟨(eA.trans e).trans eB⟩).symm
    have := hslide F F' _ _ h (link F x hx) (link F' y hy)
    rw [hn] at this
    exact mul_left_cancel₀ (pow_ne_zero _ hc) this
  · obtain ⟨x, hx0, hx⟩ := hcurl ε
    obtain ⟨hlab, -⟩ := id hx
    have hex := fun g : Unit → I → ℕ => exists_isColouredInvariant_weylModule (k := ℂ) g hfin
      (hfin.rMatrixRoot_pow (D.shiftedLevelRoot k)) (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ))
      (fun _ => ()) fun _ => rfl
    choose value hvalue using hex
    have hy : D.IsColourValue (D.shiftedLevelRoot k) (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ))
        (fun _ => ()) (fun _ : Unit => D.alcoveColour k) _ :=
      ⟨hlab, value, fun g _ => hvalue g, rfl⟩
    refine ⟨_, fun h0 => hx0 ?_, hy⟩
    rw [key 2 Unit _ _ x _ hx hy, h0, mul_zero]

end CartanDatum

namespace ClosedOrientedManifold

open CartanDatum

variable {M : ClosedOrientedManifold 3}

/-- One presentation computes the invariant of the level. -/
theorem IsPresentedBy.isWittenLieInvariant (hD : D.IsNormalisedSimple) {L : SpatialFramedLink}
    (hL : M.IsPresentedBy L) {y : ℂ}
    (hy : L.IsKirbyColourValue D (D.shiftedLevelRoot k) (D.alcoveColour k) y) :
    M.IsWittenLieInvariant D k (L.wittenLieFactor D k * y) := by
  refine ⟨hD, ⟨L, y, hL, hy⟩, fun L' y' hL' hy' => ?_⟩
  have hν : L.numComponents - (L.sigmaPos + L.sigmaNeg) =
      L'.numComponents - (L'.sigmaPos + L'.sigmaNeg) := by
    have h := hL.nullity_eq hL'
    simp only [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg]
    omega
  rw [(hL.isKirbyEquivalent hL').isKirbyColourValue_eq (hD.isKirbyColour_alcoveColour k) hy hy',
    SpatialFramedLink.wittenLieFactor, SpatialFramedLink.wittenLieFactor, hν]

/-- **A connected manifold has exactly one invariant of the level `k`** for a simple Lie
algebra. -/
theorem existsUnique_isWittenLieInvariant (hD : D.IsNormalisedSimple)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (k : ℕ) :
    ∃! z, M.IsWittenLieInvariant D k z := by
  obtain ⟨L, hL⟩ := M.exists_isPresentedBy
  obtain ⟨y, hy⟩ :=
    SpatialFramedLink.exists_isKirbyColourValue (hD.isKirbyColour_alcoveColour k) L
  exact ⟨_, hL.isWittenLieInvariant hD hy, fun z hz => hz.2.2 L y hL hy⟩

end ClosedOrientedManifold

end Canon

end
