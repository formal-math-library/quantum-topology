import Canon.Other.Proofs.Lemmas.Manifold.PointPush.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.LetterTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SideTransport
import Canon.Other.Proofs.Lemmas.Skein.EvenIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SymmetryOperator
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HolesTurnLoops
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.LetterBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideTurn

/-!
# The letters of the pushes on the state space of the next genus

The band round the first hole, carried to each hole by the half turn of the first holes and
reversed for the inverse letters, gives a band, a push and an operator for each letter: the value
of the pair of the band in the action of the punctured surface on the state space of genus `g + 1`,
a product of twists along curves right of the chord.

## Main definitions

* `Canon.QuantumRep.pointedRepresentation`: the skeins of the punctured surface on the state space;
* `Canon.QuantumRep.upperLetterDiffeo`, `Canon.QuantumRep.upperLetterBand`,
  `Canon.QuantumRep.upperLetterClass`, `Canon.QuantumRep.upperLetterOperator`: the diffeomorphism,
  the band, the class and the operator of a letter.

## Main results

* `Canon.QuantumRep.isLetterBand_upperLetter`;
* `Canon.QuantumRep.intertwines_of_mul_eq`;
* `Canon.QuantumRep.IsLetterBand.mem_closure`: the operator is a product of twists right of the
  chord.
-/

noncomputable section

open Set Function
open Polynomial (aeval)
open scoped Manifold ContDiff Polynomial

namespace Canon.QuantumRep

open StandardSurface HandlebodyProfile RegularFunction

variable {R : Type*} [CommRing R] (A : Rˣ) {g j : ℕ}

/-- The skeins of the standard surface without its base point on the state space of the next
genus. -/
def pointedRepresentation (hg : 0 < g) :
    SkeinAlgebra ((StandardCollar.orientation g).restrict
      (puncturedOpens ({base g} : Finset (Surface g)))) R A →ₐ[R]
      Module.End R (bhmvStateSpace R A [g + 1]) :=
  sideRepresentation (G := StandardCollar.surface (g + 1)) R A
    (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg)
    (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg)

/-- The operator of the turn of the holes behind the first. -/
def holeTurn (hj₀ : 0 < j) (hj : j ≤ g) : (Module.End R (bhmvStateSpace R A [g + 1]))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    ((holesTurnSymmetry (g + 1) (Nat.succ_lt_succ hj₀) (Nat.succ_le_succ hj) 1).stateEquiv R A)

variable {A}

/-- The operator of the turn follows the turn of the marked surface. -/
theorem holeTurn_mul (hg : 0 < g) (hj₀ : 0 < j) (hj : j ≤ g)
    (y : SkeinAlgebra ((StandardCollar.orientation g).restrict
      (puncturedOpens ({base g} : Finset (Surface g)))) R A) :
    (holeTurn A hj₀ hj : Module.End R (bhmvStateSpace R A [g + 1])) *
        pointedRepresentation A hg y =
      pointedRepresentation A hg
          (skeinMap _ R A (restrictDiffeo (holesTurnMarked g hj₀ hj 1)) y) *
        holeTurn A hj₀ hj := by
  set S := holesTurnSymmetry (g + 1) (Nat.succ_lt_succ hj₀) (Nat.succ_le_succ hj) 1
  have hS : IsOrientationPreserving (StandardCollar.orientation (g + 1))
      (StandardCollar.orientation (g + 1)) S.surfaceDiffeo :=
    isOrientationPreserving_holesTurnDiffeo _ (Nat.succ_lt_succ hj₀) (Nat.succ_le_succ hj) 1
  refine LinearMap.ext fun v => ?_
  exact (Intertwines.of_comp_eq (G := StandardCollar.surface (g + 1))
    (hd := StandardCollar.isBoundaryCollar (g + 1)) (he := contMDiff_sideEmbedding hg)
    (hei := injective_sideEmbedding hg) (heo := isOrientationPreserving_sideEmbedding hg)
    (W := ⊤) (hF := S.surfaceDiffeo.contMDiff) (hFi := S.surfaceDiffeo.injective) (hFo := hS)
    (sideEmbedding_comp_puncturedMap hj₀ hj 1)
    (fun z => S.stateEquiv_mul_bhmvRepresentation hS z)
    fun _ _ => trivial).map_apply y v trivial

/-- An operator that follows a diffeomorphism follows it on each subspace that it keeps. -/
theorem intertwines_of_mul_eq (hg : 0 < g) {W : Submodule R (bhmvStateSpace R A [g + 1])}
    {f : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g))}
    {U : Module.End R (bhmvStateSpace R A [g + 1])}
    (hU : ∀ y, U * pointedRepresentation A hg y =
      pointedRepresentation A hg (skeinMap _ R A (restrictDiffeo f) y) * U)
    (hW : ∀ v ∈ W, U v ∈ W) :
    Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
      (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
      (isOrientationPreserving_sideEmbedding hg) W f U where
  mapsTo := hW
  map_apply y v _ := LinearMap.congr_fun (hU y) v

variable (g) in
/-- The push along the loop round the first hole. -/
def roundPush (hg : 0 < g) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
  (arcPair hg).symm.symm.trans ((upperPush hg).trans (arcPair hg).symm)

/-- It pushes along that loop. -/
theorem isPointPush_roundPush (hg : 2 ≤ g) :
    IsPointPush (base g) ((loops g).x 0) (roundPush g (by omega)) := by
  have h := (isPointPush_upperPush hg).conj (arcPair (by omega : 0 < g)).symm
    (arcPair_symm_base (by omega))
  refine Eq.mp ?_ h
  congr 1
  rw [← loopClass_upperBand (by omega : 0 < g), ← loopClass_roundBand (by omega : 0 < g),
    BandDipole.loopClass, BandDipole.loopClass, FundamentalGroup.mapOfEq_apply]
  rfl

variable (g) in
/-- The push along the loop round the first hole on the marked surface. -/
def roundMarked (hg : 2 ≤ g) :
    markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)) :=
  ⟨(roundPush g (by omega)).toHomeomorph,
    ⟨(roundPush g (by omega)).contMDiff, (roundPush g (by omega)).symm.contMDiff⟩,
    PointPush.isOrientationPreserving _ (isPointPush_roundPush hg),
    by simp [IsPointPush.apply_base (isPointPush_roundPush hg)]⟩

/-- The pair of twists across the first hole on the marked surface. -/
def arcPairMarked (hg : 2 ≤ g) :
    markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)) :=
  ⟨(arcPair (by omega : 0 < g)).toHomeomorph,
    ⟨(arcPair (by omega : 0 < g)).contMDiff, (arcPair (by omega : 0 < g)).symm.contMDiff⟩,
    PointPush.isOrientationPreserving _ (isPointPush_arcPair hg),
    by simp [IsPointPush.apply_base (isPointPush_arcPair hg)]⟩

/-- The diffeomorphism of a letter. -/
def upperLetterDiffeo (hg : 2 ≤ g) (i : Fin g) (pos : Bool) :
    markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)) :=
  holesTurnMarked g i.1.succ_pos i.2 1 *
    (if pos then roundMarked g hg else (roundMarked g hg)⁻¹) *
    (holesTurnMarked g i.1.succ_pos i.2 1)⁻¹

/-- The band of a letter. -/
def upperLetterBand (i : Fin g) (pos : Bool) : ℝ × ℝ → Surface g :=
  ⇑((holesTurnMarked g i.1.succ_pos i.2 1 : markedDiffeomorphismGroup
      (StandardCollar.orientation g) (({base g} : Finset (Surface g)) : Set (Surface g))) :
      Surface g ≃ₜ Surface g) ∘
    if pos then roundBand i.pos else fun z => roundBand i.pos (-z)

/-- The class of a letter. -/
def upperLetterClass (i : Fin g) (pos : Bool) : FundamentalGroup (Surface g) (base g) :=
  loopAction (holesTurnDiffeo g i.1.succ_pos i.2 1) (holesTurnDiffeo_base i.1.succ_pos i.2 1)
    (if pos then (loops g).x 0 else ((loops g).x 0)⁻¹)

variable (A) in
/-- The operator of a letter, from the operator `C` of the circle round the first hole and a unit
`u` following the pair of twists across it. -/
def upperLetterOperator (P Q : R[X]) (C : Module.End R (bhmvStateSpace R A [g + 1]))
    (u : (Module.End R (bhmvStateSpace R A [g + 1]))ˣ) (i : Fin g) (pos : Bool) :
    Module.End R (bhmvStateSpace R A [g + 1]) :=
  holeTurn A i.1.succ_pos i.2 *
    (if pos then ↑u⁻¹ * aeval C P * ↑u * aeval C Q else aeval C P * ↑u⁻¹ * aeval C Q * ↑u) *
    ↑(holeTurn A i.1.succ_pos i.2)⁻¹

section Round

variable {B : Type*} [Ring B] [Algebra R B]
  (Φ : SkeinAlgebra ((StandardCollar.orientation g).restrict
    (puncturedOpens ({base g} : Finset (Surface g)))) R A →ₐ[R] B)

/-- A unit that follows a diffeomorphism conjugates to the values of the skeins carried back by
it. -/
theorem aeval_skeinMap_inv
    {τ : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g))}
    {u : Bˣ} (hu : ∀ y, ↑u * Φ y = Φ (skeinMap _ R A (restrictDiffeo τ) y) * ↑u)
    (z : SkeinAlgebra ((StandardCollar.orientation g).restrict
      (puncturedOpens ({base g} : Finset (Surface g)))) R A) (S : R[X]) :
    aeval (Φ (skeinMap _ R A (restrictDiffeo τ⁻¹) z)) S = ↑u⁻¹ * aeval (Φ z) S * ↑u := by
  have h : ↑u * aeval (Φ (skeinMap _ R A (restrictDiffeo τ⁻¹) z)) S = aeval (Φ z) S * ↑u := by
    rw [Polynomial.aeval_algHom_apply, hu, ← Polynomial.aeval_algHom_apply,
      ← Polynomial.aeval_algHom_apply]
    congr 3
    rw [← AlgHom.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    rfl
  rw [mul_assoc, ← h, Units.inv_mul_cancel_left]

variable (P Q : R[X])
  {c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))}
  (hg : 2 ≤ g) (hc : Subtype.val '' c.range =
    (rangeCurve g zero_lt_one (by omega : 0 < g)).range)
  (u : Bˣ) (hu : ∀ y, ↑u * Φ y = Φ (skeinMap _ R A (restrictDiffeo (arcPairMarked hg)) y) * ↑u)

include hc hu

/-- The band round the first hole gives the letter of that hole. -/
theorem isLetterBand_roundBand :
    IsLetterBand Φ P Q (roundBand (by omega : 0 < g)) ((loops g).x 0) (roundMarked g hg)
      (↑u⁻¹ * aeval (Φ (SkeinAlgebra.mk _ R A c.flatLift)) P * ↑u *
        aeval (Φ (SkeinAlgebra.mk _ R A c.flatLift)) Q) := by
  have hg0 : 0 < g := by omega
  refine ⟨isAnnularBand_roundBand hg0, roundBand_zero hg0,
    isOrientationPreserving_roundBand hg0, loopClass_roundBand hg0,
    ⟨_, isPointPush_roundPush hg, fun _ => rfl⟩, fun p q hp hq => ?_⟩
  rw [mk_flatLift_roundBand_one A hg0 (arcPairMarked hg) (fun _ => rfl) hc hp,
    mk_flatLift_roundBand_neg_one A hg0 (arcPairMarked hg) (fun _ => rfl) hc hq,
    ← aeval_skeinMap_inv Φ hu]
  rfl

/-- The band round the first hole reversed gives the inverse letter. -/
theorem isLetterBand_roundBand_neg :
    IsLetterBand Φ P Q (fun z => roundBand (by omega : 0 < g) (-z)) ((loops g).x 0)⁻¹
      (roundMarked g hg)⁻¹ (aeval (Φ (SkeinAlgebra.mk _ R A c.flatLift)) P * ↑u⁻¹ *
        aeval (Φ (SkeinAlgebra.mk _ R A c.flatLift)) Q * ↑u) := by
  have hg0 : 0 < g := by omega
  refine (isLetterBand_roundBand Φ P Q hg hc u hu).reverse fun p q hp hq => ?_
  rw [mk_flatLift_roundBand_one A hg0 (arcPairMarked hg) (fun _ => rfl) hc hp,
    mk_flatLift_roundBand_neg_one A hg0 (arcPairMarked hg) (fun _ => rfl) hc hq]
  show aeval (Φ (SkeinAlgebra.mk _ R A c.flatLift)) P *
    aeval (Φ (skeinMap _ R A (restrictDiffeo (arcPairMarked hg)⁻¹)
      (SkeinAlgebra.mk _ R A c.flatLift))) Q = _
  rw [aeval_skeinMap_inv Φ hu, ← mul_assoc, ← mul_assoc]

end Round

/-- The operator of each letter is the value of the pair of a band along its class, along which its
diffeomorphism is a push. -/
theorem isLetterBand_upperLetter (hg : 2 ≤ g) (P Q : R[X])
    {c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))}
    (hc : Subtype.val '' c.range =
      (rangeCurve g zero_lt_one (by omega : 0 < g)).range)
    (u : (Module.End R (bhmvStateSpace R A [g + 1]))ˣ)
    (hu : ∀ y, (u : Module.End R (bhmvStateSpace R A [g + 1])) *
        pointedRepresentation A (by omega) y =
      pointedRepresentation A (by omega)
          (skeinMap _ R A (restrictDiffeo (arcPairMarked hg)) y) * u)
    (i : Fin g) (pos : Bool) :
    IsLetterBand (pointedRepresentation A (by omega : 0 < g)) P Q (upperLetterBand i pos)
      (upperLetterClass i pos) (upperLetterDiffeo hg i pos)
      (upperLetterOperator A P Q
        (pointedRepresentation A (by omega) (SkeinAlgebra.mk _ R A c.flatLift)) u i pos) := by
  have hg0 : 0 < g := by omega
  cases pos
  · exact (isLetterBand_roundBand_neg _ P Q hg hc u hu).map
      (holesTurnMarked g i.1.succ_pos i.2 1)
      (fun y => holeTurn_mul hg0 i.1.succ_pos i.2 y) (Units.mul_inv _)
  · exact (isLetterBand_roundBand _ P Q hg hc u hu).map
      (holesTurnMarked g i.1.succ_pos i.2 1)
      (fun y => holeTurn_mul hg0 i.1.succ_pos i.2 y) (Units.mul_inv _)

/-- The value of the pair of a band is a product of polynomials in curves right of the chord. -/
theorem IsLetterBand.mem_closure (hg : 0 < g) {P : R[X]} {a b : ℕ} {e : ℝ × ℝ → Surface g}
    {γ : FundamentalGroup (Surface g) (base g)}
    {f : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g))}
    {u : Module.End R (bhmvStateSpace R A [g + 1])}
    (h : IsLetterBand (pointedRepresentation A hg) (P ^ a) (P ^ b) e γ f u) :
    u ∈ Submonoid.closure {T | ∃ κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)),
      (∀ p ∈ κ.range, 9 / 2 < incl p 0) ∧
        T = aeval (bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ R A κ.flatLift)) P} := by
  obtain ⟨he, h0, -, -, -, hu⟩ := h
  have hoff : ∀ s : ℝ, s ≠ 0 → ∃ p : SimpleClosedCurve (𝓡 2)
      (puncturedOpens ({base g} : Finset (Surface g))),
      Subtype.val '' p.range = range fun θ => e (θ, s) := fun s hs => by
    obtain ⟨p, hp⟩ := (he.levelCurve s).exists_of_forall_mem
      (U := puncturedOpens ({base g} : Finset (Surface g))) fun t => by
        simp only [puncturedOpens, TopologicalSpace.Opens.mem_mk, Finset.coe_singleton,
          mem_compl_iff, mem_singleton_iff]
        exact fun hb => hs (he.injective_mod (t, s) (0, 0) (hb.trans h0.symm)).1
    exact ⟨p, by rw [SimpleClosedCurve.range, ← range_comp]; exact congrArg range (funext hp)⟩
  obtain ⟨p, hp⟩ := hoff 1 one_ne_zero
  obtain ⟨q, hq⟩ := hoff (-1) (by norm_num)
  rw [← hu p q hp hq, map_pow, map_pow]
  have hmem : ∀ p : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g))),
      aeval (pointedRepresentation A hg (SkeinAlgebra.mk _ R A p.flatLift)) P ∈
        Submonoid.closure {T | ∃ κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)),
          (∀ p ∈ κ.range, 9 / 2 < incl p 0) ∧
            T = aeval (bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
              (SkeinAlgebra.mk _ R A κ.flatLift)) P} := fun p => by
    set κ := p.map (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
      fun x => (bijective_differential_sideEmbedding hg x).injective
    refine Submonoid.subset_closure ⟨κ, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact (range_sideEmbedding hg).subset (mem_range_self (p t))
    · show aeval (bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.inducedMap R A (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
          (isOrientationPreserving_sideEmbedding hg)
          (SkeinAlgebra.mk _ R A p.flatLift))) P = _
      rw [SkeinAlgebra.map_mk_flatLift R A (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) p κ fun _ => rfl]
  exact mul_mem (pow_mem (hmem p) a) (pow_mem (hmem q) b)

end Canon.QuantumRep

end
