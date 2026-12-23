/-
Tests for the chain maps of Reidemeister moves.
-/
import Canon.Diagram.Basic.Sanity
import Canon.Lemmas.Diagram.SkeinWrithe
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Khovanov.DeformedDegree
import Canon.Lemmas.Khovanov.SpectrumRelabel
import Canon.Published3.Khovanov.BigonMap.Sanity
import Canon.Published3.Khovanov.CurlMap.Sanity
import Canon.Published3.Khovanov.IsotopyMap.Sanity
import Canon.Published3.Khovanov.MoveMap
import Canon.Published3.Khovanov.TriangleMap.Sanity

/-!
# Tests for `Published3.Khovanov.IsMoveMap` and `Published3.Khovanov.IsInverseMoveMap`

* The addition of a positive curl to the round circle has Khovanov's map `1 ↦ 1 ⊗ x - x ⊗ 1`,
  `x ↦ x ⊗ x`, and its removal the map `y ⊗ x ↦ y`, `y ⊗ 1 ↦ 0`.
* The addition of a negative curl has the map `y ↦ y ⊗ 1` over the `1`-smoothing.
* Khovanov's maps `ρ₂` and `ρ₃` belong to a second move and to a third one, and a move may be
  followed by an isotopy.
* No Reidemeister move leads from the round circle to the trefoil diagram.
-/

namespace Published3.Khovanov.MoveMapSanity

open Diagram Diagram.Example KhovanovB IsotopyMapSanity

/-- A linear map is a chain map of bidegree `(0, 0)` if it commutes with the differentials and the
image of each enhanced state has the degrees of the state. -/
theorem isGradedChainMap_of_basis {X Y : Σ D : PD, D.Orientation}
    {f : (EnhancedState X.1 → ℤ) →ₗ[ℤ] (EnhancedState Y.1 → ℤ)}
    (hd : differential ℤ Y.1 ∘ₗ f = f ∘ₗ differential ℤ X.1)
    (hf : ∀ S T, f (fun U => if U = S then 1 else 0) T ≠ 0 →
      T.homologicalDegree Y.2 = S.homologicalDegree X.2 ∧
        T.quantumDegree Y.2 = S.quantumDegree X.2) : IsGradedChainMap ℤ X Y f := by
  refine ⟨hd, fun i j => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, mem_bigradedCochains_iff] at hz
  rw [mem_bigradedCochains_iff]
  intro T hT
  have hz' : z = ∑ S, z S • fun U => if U = S then 1 else 0 := by
    funext U
    simp [Finset.sum_apply]
  rw [hz', map_sum, Finset.sum_apply] at hT
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at hS
  obtain ⟨h1, h2⟩ := hz S (left_ne_zero_of_mul hS)
  obtain ⟨h3, h4⟩ := hf S T (right_ne_zero_of_mul hS)
  exact ⟨h3.trans h1, h4.trans h2⟩

/-- Property. The zero map is a chain map between any two diagrams. -/
theorem isGradedChainMap_zero (X Y : Σ D : PD, D.Orientation) : IsGradedChainMap ℤ X Y 0 :=
  ⟨by rw [LinearMap.comp_zero, LinearMap.zero_comp], fun i j => by
    rw [Submodule.map_zero]
    exact bot_le⟩

/-- Non-example. The identity is not a chain map from the Hopf link diagram with positive
crossings to the same diagram with the direction of one component reversed: it changes the
degrees. -/
theorem not_isGradedChainMap_id :
    ¬ IsGradedChainMap ℤ ⟨hopf, hopfOrientation⟩ ⟨hopf, hopfOrientationNeg⟩ LinearMap.id := by
  intro h
  let S : EnhancedState hopf := ⟨fun _ => false, fun _ => false⟩
  have hS : Pi.single S 1 ∈ bigradedCochains ℤ hopf hopfOrientation
      (S.homologicalDegree hopfOrientation) (S.quantumDegree hopfOrientation) := by
    rw [mem_bigradedCochains_iff]
    intro T hT
    obtain rfl : T = S := by_contra fun hTS => hT (Pi.single_eq_of_ne hTS 1)
    exact ⟨rfl, rfl⟩
  have h1 := (mem_bigradedCochains_iff _).1 (h.2 _ _ ⟨_, hS, rfl⟩) S (by simp)
  exact absurd h1.1 (by decide)

/-- Non-example. The part of a chain over the `0`-smoothing of the unknot diagram with one crossing
has the degrees of the chain, but this map does not commute with the differential. -/
theorem not_isGradedChainMap_zeroPart : ¬ IsGradedChainMap ℤ ⟨kink, kinkOrientation⟩
    ⟨kink, kinkOrientation⟩ CurlMapSanity.zeroPart := fun h => by
  have key : ∃ S T, differential ℤ kink (CurlMapSanity.zeroPart fun U => if U = S then 1 else 0) T ≠
      CurlMapSanity.zeroPart (differential ℤ kink fun U => if U = S then 1 else 0) T := by
    decide +kernel
  obtain ⟨S, T, hST⟩ := key
  exact hST (congrFun (LinearMap.congr_fun h.1 _) T)

/-- Non-example. No isotopy carries the Hopf link diagram with positive crossings to the one with
negative crossings, directions included. -/
theorem not_keepsDirections_hopf (φ : CodeIsotopy hopf hopf) :
    ¬ KeepsDirections (X := ⟨hopf, hopfOrientation⟩) (Y := ⟨hopf, hopfOrientationNeg⟩) φ := by
  have key : ∀ (σ : Equiv.Perm (Fin 2)) (t : Fin 2 → ZMod 4),
      ¬ ((∀ c i, hopf.isOver (σ c, i + t c) = hopf.isOver (c, i)) ∧
        ∀ c i, hopfOrientationNeg.out (σ c, i + t c) = hopfOrientation.out (c, i)) := by
    decide
  exact fun h => key φ.crossing φ.turn ⟨φ.isOver_eq, h.1⟩

/-- Non-example. No isotopy reverses the direction of one of two circles. -/
theorem not_keepsDirections_unlink (φ : CodeIsotopy (unlink 2) (unlink 2)) :
    ¬ KeepsDirections (X := ⟨unlink 2, unlinkOrientation 2 fun _ => true⟩)
      (Y := ⟨unlink 2, unlinkOrientation 2 fun l => l = 0⟩) φ := by
  have key : ∀ σ : Equiv.Perm (Fin 2), ¬ ∀ l, decide (σ l = 0) = true := by decide
  exact fun h => key φ.loop h.2

section Isotopy

universe u

variable {R : Type u} [CommRing R] {X Y Y' : Σ D : PD, D.Orientation}

/-- An isotopy carries an enhanced state to one of the same two degrees. -/
theorem degree_carry (φ : CodeIsotopy X.1 Y.1) (hφ : KeepsDirections φ) (S : EnhancedState X.1) :
    (carry φ S).homologicalDegree Y.2 = S.homologicalDegree X.2 ∧
      (carry φ S).quantumDegree Y.2 = S.quantumDegree X.2 := by
  have h1 : CubeDegree.height (EnhancedState.equivSigma _ (carry φ S)) =
      CubeDegree.height (EnhancedState.equivSigma _ S) := by
    simp only [carry, Equiv.trans_apply, Equiv.apply_symm_apply, CubeRelabel.height_enhancedEquiv]
  have h2 : CubeDegree.qDegree (EnhancedState.equivSigma _ (carry φ S)) =
      CubeDegree.qDegree (EnhancedState.equivSigma _ S) := by
    simp only [carry, Equiv.trans_apply, Equiv.apply_symm_apply, CubeRelabel.qDegree_enhancedEquiv]
  have h3 := fun ε => (isIsoVia φ).card_filter_sign_eq hφ.1 ε
  constructor
  · rw [homologicalDegree_eq_height, homologicalDegree_eq_height, h1, h3]
  · rw [quantumDegree_eq_qDegree, quantumDegree_eq_qDegree, h2, h3, h3]

/-- Law. The map of an isotopy that keeps the directions is a chain map of bidegree `(0, 0)`. -/
theorem isGradedChainMap_isotopyMap (φ : CodeIsotopy X.1 Y.1) (hφ : KeepsDirections φ) :
    IsGradedChainMap R X Y (isotopyMap R φ) := by
  refine ⟨LinearMap.ext (differential_isotopyMap φ), fun i j => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, mem_bigradedCochains_iff] at hz
  rw [mem_bigradedCochains_iff]
  intro S' hS'
  obtain ⟨S, rfl⟩ := (carry φ).surjective S'
  rw [isotopyMap_apply] at hS'
  obtain ⟨h1, h2⟩ := hz S (left_ne_zero_of_mul hS')
  obtain ⟨h3, h4⟩ := degree_carry φ hφ S
  exact ⟨h3.trans h1, h4.trans h2⟩

/-- Law. A chain map of a move followed by the map of an isotopy is a chain map of a move. -/
theorem isMoveMap_isotopyMap_comp {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)}
    (h : IsMoveMap R X Y f) (ψ : CodeIsotopy Y.1 Y'.1) (hψ : KeepsDirections ψ) :
    IsMoveMap R X Y' (isotopyMap R ψ ∘ₗ f) := by
  obtain ⟨⟨hd, hg⟩, ρ, hρ, hf⟩ := h
  obtain ⟨hd', hg'⟩ := isGradedChainMap_isotopyMap (R := R) ψ hψ
  let φ : CodeIsotopy X.1 X.1 := ⟨Equiv.refl _, fun _ => 0, Equiv.refl _, by simp, by simp⟩
  have hφ : ∀ z, isotopyMap R φ z = z := fun z => funext fun S => by
    have hS : carry φ S = S := (carries_iff φ S S).1 ⟨fun _ => rfl, by simp [φ], fun _ => rfl⟩
    have h1 : CubeRelabel.inversions φ.crossing S.state = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ h => lt_asymm h.1 h.2.2.2)
    conv_lhs => rw [← hS]
    rw [isotopyMap_apply, CubeRelabel.reorderSign, h1]
    simp
  refine ⟨⟨?_, fun i j => ?_⟩, _, .isotopy φ ψ (by simp [KeepsDirections, φ]) hψ hρ, ?_⟩
  · rw [← LinearMap.comp_assoc, hd', LinearMap.comp_assoc, hd, LinearMap.comp_assoc]
  · rw [Submodule.map_comp]
    exact (Submodule.map_mono (hg i j)).trans (hg' i j)
  · rintro _ _ ⟨z, w, hzw, rfl, rfl⟩ hz hw
    rw [hφ] at hz ⊢
    have hw' : differential R Y.1 w = 0 := (bijective_isotopyMap ψ).1 (by
      rw [← differential_isotopyMap, hw, map_zero])
    obtain ⟨y, hy⟩ := hf z w hzw hz hw'
    exact ⟨isotopyMap R ψ y, by
      rw [LinearMap.comp_apply, hy, map_add, differential_isotopyMap]⟩

end Isotopy

/-- The round circle that is left when the curl of the unknot diagram with one crossing is opened.
-/
def openedKink : Σ D : PD, D.Orientation :=
  ⟨kink.resolve (0 : Fin 1) true, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun _ => true⟩

/-- The unknot diagram with one positive crossing arises from it by a first move. -/
theorem isStandardMove_kink : IsStandardMove ℤ openedKink ⟨kink, kinkOrientation⟩
    fun z w => w = curlMap ℤ (D := kink) (d := ((0 : Fin 1), (0 : ZMod 4))) (by decide)
      (by decide) z :=
  .curl (D := kink) (d := ((0 : Fin 1), (0 : ZMod 4))) _ _ _ _ (fun k => k.elim0)
    fun _ l' => l'.elim0

set_option maxRecDepth 100000 in
/-- Value. Khovanov's map of a positive curl is a chain map of the move, here for the unknot diagram
with one positive crossing. -/
theorem isMoveMap_curlMap : IsMoveMap ℤ openedKink ⟨kink, kinkOrientation⟩
    (curlMap ℤ (D := kink) (d := ((0 : Fin 1), (0 : ZMod 4))) (by decide) (by decide)) := by
  refine ⟨isGradedChainMap_of_basis ?_ ?_, _, .standard isStandardMove_kink,
    fun z w h _ _ => ⟨0, ?_⟩⟩
  · apply CurlMapSanity.eq_of_forall_basis
    decide +kernel
  · decide +kernel
  · rw [h, map_zero, add_zero]
    rfl

/-- The map that opens the curl of the unknot diagram with one positive crossing: over the
`0`-smoothing it sends `y ⊗ x` to `y` and `y ⊗ 1` to `0`, where the second factor is the label of
the small circle, and over the `1`-smoothing it is zero. -/
def openKink : (EnhancedState kink → ℤ) →ₗ[ℤ] (EnhancedState openedKink.1 → ℤ) :=
  LinearMap.funLeft ℤ ℤ fun T => CurlMapSanity.outerState (T.label (Sum.inr (0 : Fin 1)))

set_option maxRecDepth 100000 in
/-- Value. The map `y ⊗ x ↦ y`, `y ⊗ 1 ↦ 0` is a chain map of the removal of a positive curl, here
for the unknot diagram with one positive crossing. -/
theorem isInverseMoveMap_openKink :
    IsInverseMoveMap ℤ openedKink ⟨kink, kinkOrientation⟩ openKink := by
  refine ⟨isGradedChainMap_of_basis ?_ ?_, _, .standard isStandardMove_kink,
    fun z w h _ _ => ⟨0, ?_⟩⟩
  · apply CurlMapSanity.eq_of_forall_basis
    decide +kernel
  · decide +kernel
  · have key : openKink ∘ₗ curlMap ℤ (D := kink) (d := ((0 : Fin 1), (0 : ZMod 4))) (by decide)
        (by decide) = LinearMap.id := by
      apply CurlMapSanity.eq_of_forall_basis
      decide +kernel
    rw [h, map_zero, add_zero]
    exact LinearMap.congr_fun key z

/-! ### The negative curl -/

/-- The enhanced state of the unknot diagram with one negative crossing that has the `1`-smoothing,
the label `a` on the small circle, through the dart `(0, 0)`, and the label `b` on the other one. -/
def splitState (a b : Bool) : EnhancedState kink.mirror :=
  ⟨fun _ => true, fun C =>
    if C = kink.mirror.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4)) then a else b⟩

/-- The round circle with the label `a`. -/
def circleState (a : Bool) : EnhancedState openedKink.1.mirror :=
  ⟨fun c : Fin 0 => c.elim0, fun _ => a⟩

/-- The map that adds a negative curl to the round circle: it sends `y` to `y ⊗ 1` over the
`1`-smoothing, where the second factor is the label of the small circle. -/
def addNegativeKink :
    (EnhancedState openedKink.1.mirror → ℤ) →ₗ[ℤ] (EnhancedState kink.mirror → ℤ) :=
  LinearMap.pi fun S =>
    if S.state (0 : Fin 1) = true ∧
        S.label (kink.mirror.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) = false then
      LinearMap.proj (circleState
        (S.label (kink.mirror.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4)))))
    else 0

/-- The map that removes the negative curl: over the `1`-smoothing it sends `y ⊗ 1` to `y`, `1 ⊗
x` to `-x` and `x ⊗ x` to `0`. -/
def removeNegativeKink :
    (EnhancedState kink.mirror → ℤ) →ₗ[ℤ] (EnhancedState openedKink.1.mirror → ℤ) :=
  LinearMap.funLeft ℤ ℤ (fun T => splitState false (T.label (Sum.inr (0 : Fin 1)))) -
    LinearMap.pi fun T => if T.label (Sum.inr (0 : Fin 1)) = true then
      LinearMap.proj (splitState true false) else 0

/-- The chain homotopy `y ⊗ x ↦ -y` from the `1`-smoothing to the `0`-smoothing. -/
def homotopy : (EnhancedState kink.mirror → ℤ) →ₗ[ℤ] (EnhancedState kink.mirror → ℤ) :=
  LinearMap.pi fun S => if S.state (0 : Fin 1) = true then 0 else
    -LinearMap.proj (splitState true
      (S.label (kink.mirror.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4)))))

set_option maxRecDepth 100000 in
/-- A cycle changes by a boundary when the negative curl is removed and added again. -/
theorem addNegativeKink_removeNegativeKink (v : EnhancedState kink.mirror → ℤ)
    (hv : differential ℤ kink.mirror v = 0) : addNegativeKink (removeNegativeKink v) =
      v + differential ℤ kink.mirror (homotopy v) := by
  have key : addNegativeKink ∘ₗ removeNegativeKink = LinearMap.id +
      differential ℤ kink.mirror ∘ₗ homotopy + homotopy ∘ₗ differential ℤ kink.mirror := by
    apply CurlMapSanity.eq_of_forall_basis
    decide +kernel
  have h := LinearMap.congr_fun key v
  rwa [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hv, map_zero, add_zero] at h

/-- The value of a chain of the mirror image, as a functional on the chains of the diagram. -/
theorem mirrorDual_symm_apply (D : PD) (u : EnhancedState D.mirror → ℤ)
    (z : EnhancedState D → ℤ) : (mirrorDual ℤ D).symm u z =
      ∑ x, mirrorSign x.state * u (mirrorState x) * z x := by
  have h : (mirrorDual ℤ D).symm u =
      ∑ x, (mirrorSign x.state * u (mirrorStateEquiv D x)) • LinearMap.proj x := rfl
  simp [h]
  rfl

/-- The basis vector of the round circle with the label other than that of `T`. -/
def otherLabel (T : EnhancedState openedKink.1.mirror) : EnhancedState openedKink.1 → ℤ := fun U =>
  if U.label (Sum.inr (0 : Fin 1)) = !T.label (Sum.inr (0 : Fin 1)) then 1 else 0

set_option maxRecDepth 100000 in
/-- The removal of the negative curl is dual to Khovanov's map for the positive curl. -/
theorem mirrorDual_symm_curlMap (v : EnhancedState kink.mirror → ℤ)
    (T : EnhancedState openedKink.1.mirror) :
    (mirrorDual ℤ kink).symm v (curlMap ℤ (D := kink) (d := ((0 : Fin 1), (0 : ZMod 4)))
      (by decide) (by decide) (otherLabel T)) = removeNegativeKink v T := by
  have h : (LinearMap.pi fun T => ∑ x : EnhancedState kink, (mirrorSign x.state *
      curlMap ℤ (D := kink) (d := ((0 : Fin 1), (0 : ZMod 4))) (by decide) (by decide)
        (otherLabel T) x) • LinearMap.proj (mirrorState x)) = removeNegativeKink := by
    apply CurlMapSanity.eq_of_forall_basis
    decide +kernel
  rw [mirrorDual_symm_apply, ← h]
  simp [mul_right_comm]

set_option maxRecDepth 100000 in
/-- The values of a chain of the round circle, as a functional. -/
theorem mirrorDual_symm_otherLabel (u : EnhancedState openedKink.1.mirror → ℤ)
    (T : EnhancedState openedKink.1.mirror) :
    (mirrorDual ℤ openedKink.1).symm u (otherLabel T) = u T := by
  have h : (LinearMap.pi fun T => ∑ x : EnhancedState openedKink.1, (mirrorSign x.state *
      otherLabel T x) • LinearMap.proj (mirrorState x)) =
        (LinearMap.id : (EnhancedState openedKink.1.mirror → ℤ) →ₗ[ℤ] _) := by
    apply CurlMapSanity.eq_of_forall_basis
    decide +kernel
  refine Eq.trans ?_ (congrFun (LinearMap.congr_fun h u) T)
  rw [mirrorDual_symm_apply]
  simp [mul_right_comm]

set_option maxRecDepth 100000 in
/-- Value. The map `y ↦ y ⊗ 1` over the `1`-smoothing is a chain map of the addition of a negative
curl, here to the round circle. -/
theorem isMoveMap_addNegativeKink : IsMoveMap ℤ (mirrorImage openedKink)
    (mirrorImage ⟨kink, kinkOrientation⟩) addNegativeKink := by
  refine ⟨isGradedChainMap_of_basis ?_ ?_, _, .mirror isStandardMove_kink (by decide),
    fun u v h _ hv => ⟨homotopy v, ?_⟩⟩
  · apply CurlMapSanity.eq_of_forall_basis
    decide +kernel
  · decide +kernel
  · have hu : u = removeNegativeKink v := funext fun T =>
      (mirrorDual_symm_otherLabel u T).symm.trans
        ((h _ _ rfl).trans (mirrorDual_symm_curlMap v T))
    exact (congrArg addNegativeKink hu).trans (addNegativeKink_removeNegativeKink v hv)

/-! ### The second and the third move -/

/-- A direction of the round circle from which the unknot diagram with two crossings arises by a
second move. -/
def pulledApart : ((twoCrossingUnknot.resolve ((0 : Fin 2), (0 : ZMod 4)).1 true).resolve
    (0 : Fin 1) false).Orientation :=
  ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩

set_option maxRecDepth 100000 in
/-- Value. Khovanov's map `ρ₂` is a chain map of the second move, here for the unknot diagram with
two crossings. -/
theorem isMoveMap_bigonMap :
    IsMoveMap ℤ ⟨_, pulledApart⟩ ⟨twoCrossingUnknot, twoCrossingUnknotOrientation⟩
      (bigonMap ℤ BigonMapSanity.isBigon_twoCrossingUnknot pulledApart) := by
  refine ⟨isGradedChainMap_of_basis ?_ ?_, _, .standard (.bigon
    BigonMapSanity.isBigon_twoCrossingUnknot _ _ (fun k => k.elim0) fun _ l' => l'.elim0),
      fun z w h _ _ => ⟨0, h.symm.trans (by rw [map_zero, add_zero])⟩⟩
  · apply CurlMapSanity.eq_of_forall_basis
    decide +kernel
  · decide +kernel

/-- The arcs of the unknot diagram with two crossings when its crossings are numbered the other way.
-/
def exchangedEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (0, 3)
  | (0, 1) => (1, 1)
  | (0, 2) => (1, 0)
  | (0, 3) => (0, 0)
  | (1, 0) => (0, 2)
  | (1, 1) => (0, 1)
  | (1, 2) => (1, 3)
  | (1, 3) => (1, 2)

/-- The unknot diagram with two crossings, with its crossings numbered the other way. -/
def exchanged : PD where
  numCrossings := 2
  edge := exchangedEdge
  isOver := PD.overOfOdd fun _ => true
  isOver_rot := PD.overOfOdd_rot _
  loops := 0
  planar := ⟨by decide⟩

/-- The directions of the strands of `exchanged`. -/
def exchangedOrientation : exchanged.Orientation :=
  ⟨outOf fun c => if c.1 = 0 then 2 else 1, by decide, by decide, fun i => i.elim0⟩

/-- The renumbering of the crossings. -/
def exchange : CodeIsotopy twoCrossingUnknot exchanged where
  crossing := Equiv.swap (0 : Fin 2) (1 : Fin 2)
  turn _ := 0
  loop := Equiv.refl _
  edge_eq := by decide
  isOver_eq := by decide

/-- Value. The crossings may be numbered the other way, although Khovanov's map `ρ₂` asks for an
order of the two crossings. -/
theorem isMoveMap_exchanged : IsMoveMap ℤ ⟨_, pulledApart⟩ ⟨exchanged, exchangedOrientation⟩
    (isotopyMap ℤ exchange ∘ₗ bigonMap ℤ BigonMapSanity.isBigon_twoCrossingUnknot pulledApart) := by
  have h := isMoveMap_isotopyMap_comp (Y' := ⟨exchanged, exchangedOrientation⟩) isMoveMap_bigonMap
    exchange ⟨by decide, fun l => l.elim0⟩
  exact h

/-- Directions of the strands of the trefoil diagram with one crossing changed. -/
def sourceOrientation : TriangleMapSanity.source.Orientation :=
  ⟨outOf fun _ => 2, by decide, by decide, fun i => i.elim0⟩

/-- The directions of the strands after its top strand has been moved. -/
def targetOrientation : TriangleMapSanity.target.Orientation :=
  ⟨outOf fun _ => 2, by decide, by decide, fun i => i.elim0⟩

/-- Value. The third move that slides the top strand of the trefoil diagram with one crossing
changed across the crossing of the two others, with Khovanov's map `ρ₃`. -/
theorem exists_isMove_triangle : ∃ ρ : (EnhancedState TriangleMapSanity.source → ℤ) →
      (EnhancedState TriangleMapSanity.target → ℤ) → Prop,
    IsMove ℤ ⟨_, sourceOrientation⟩ ⟨_, targetOrientation⟩ ρ ∧
      ρ TriangleMapSanity.chain (triangleMap ℤ TriangleMapSanity.isTriangle
        ⟨TriangleMapSanity.chain, TriangleMapSanity.chain_mem⟩) :=
  ⟨_, .standard (.triangle TriangleMapSanity.isTriangle _ _ (by decide) fun l => l.elim0), _, rfl⟩

/-! ### Diagrams that no move connects -/

/-- Law. A move changes the writhe by at most one: the strands keep their directions. -/
theorem abs_writhe_sub_le (X Y : Σ D : PD, D.Orientation)
    (ρ : (EnhancedState X.1 → ℤ) → (EnhancedState Y.1 → ℤ) → Prop) (h : IsMove ℤ X Y ρ) :
    |Y.1.writhe Y.2 - X.1.writhe X.2| ≤ 1 := by
  have standard : ∀ {X Y : Σ D : PD, D.Orientation}
      {ρ : (EnhancedState X.1 → ℤ) → (EnhancedState Y.1 → ℤ) → Prop},
      IsStandardMove ℤ X Y ρ → |Y.1.writhe Y.2 - X.1.writhe X.2| ≤ 1 := by
    rintro _ _ _ (@⟨D, d, -, -, o, o', ho, -⟩ | @⟨D, a, b, a', h, o, o', ho, -⟩ |
      @⟨D, D', a, b, c, x, y, z, e, r, Ψ, h, o, o', ho, -⟩)
    · have h1 : (D.resolve d.1 true).writhe o = ∑ k, D.sign o' (PD.skip d.1 k) :=
        Finset.sum_congr rfl fun k _ => by
          unfold PD.sign
          rw [← ho k 0, ← ho k 1]
          rfl
      have h2 : D.writhe o' = _ := (PD.sum_skip d.1 (D.sign o')).symm
      rw [h1, h2, add_sub_cancel_right]
      unfold PD.sign
      split_ifs <;> simp
    · have key := card_sign_bigon h.edge_rot_left h.edge_rot_right h.isOver_left h.isOver_right
        h.val_right h.val_left a' h.val_resolve o' o (fun k k' i hk => (ho k i).symm.trans (by
          rw [show PD.skip b.1 (PD.skip a' k) = k' from Fin.ext
            ((skip_skip_val_of_eq_zero b.1 a' k h.val_right h.val_resolve).trans hk.symm)]))
      show |D.writhe o' - PD.writhe _ o| ≤ 1
      rw [BasicTest.writhe_eq_sub, BasicTest.writhe_eq_sub, key 1 (Or.inl rfl),
        key (-1) (Or.inr rfl)]
      simp
    · rw [show D'.writhe o' = D.writhe o from PD.writhe_eq_of_relabel e r
        (fun c i => h.isOmega3At.2.2.2.2.2.2.2.1 (c, i)) ho]
      simp
  have isotopy : ∀ {X Y : Σ D : PD, D.Orientation} (φ : CodeIsotopy X.1 Y.1),
      KeepsDirections φ → Y.1.writhe Y.2 = X.1.writhe X.2 :=
    fun φ hφ => PD.writhe_eq_of_relabel φ.crossing φ.turn φ.isOver_eq hφ.1
  induction h with
  | standard h => exact standard h
  | mirror h _ =>
    have mirror : ∀ X : Σ D : PD, D.Orientation,
        (mirrorImage X).1.writhe (mirrorImage X).2 = -X.1.writhe X.2 :=
      fun X => BasicTest.writhe_mirror X.1 X.2
    rw [mirror, mirror, ← neg_sub', abs_neg]
    exact standard h
  | isotopy φ ψ hφ hψ _ ih => rwa [isotopy φ hφ, isotopy ψ hψ]

/-- A move adds at most two crossings. -/
theorem numCrossings_le {R : Type*} [CommRing R] {X Y : Σ D : PD, D.Orientation}
    {ρ : (EnhancedState X.1 → R) → (EnhancedState Y.1 → R) → Prop} (h : IsMove R X Y ρ) :
    Y.1.numCrossings ≤ X.1.numCrossings + 2 := by
  have card : ∀ {D D' : PD} (_ : D.Crossing ≃ D'.Crossing), D'.numCrossings = D.numCrossings :=
    fun e => by simpa using (Fintype.card_congr e).symm
  have standard : ∀ {X Y : Σ D : PD, D.Orientation}
      {ρ : (EnhancedState X.1 → R) → (EnhancedState Y.1 → R) → Prop},
      IsStandardMove R X Y ρ → Y.1.numCrossings ≤ X.1.numCrossings + 2 := by
    rintro _ _ _ (@⟨D, d, -, -, -, -, -, -⟩ | @⟨D, a, b, a', -, -, -, -, -⟩ |
      @⟨D, D', a, b, c, x, y, z, e, r, Ψ, -, -, -, -, -⟩)
    · show D.numCrossings ≤ D.numCrossings - 1 + 2
      omega
    · show D.numCrossings ≤ D.numCrossings - 1 - 1 + 2
      omega
    · exact (card e).le.trans (Nat.le_add_right _ _)
  induction h with
  | standard h => exact standard h
  | mirror h _ =>
    have := standard h
    exact this
  | isotopy φ ψ _ _ _ ih => rwa [← card φ.crossing, ← card ψ.crossing] at ih

/-- Non-example. No map is a chain map of a Reidemeister move from the round circle to the trefoil
diagram. -/
theorem not_isMoveMap_trefoil (o : unknot.Orientation) (o' : trefoilRight.Orientation)
    (f : (EnhancedState unknot → ℤ) →ₗ[ℤ] (EnhancedState trefoilRight → ℤ)) :
    ¬ IsMoveMap ℤ ⟨unknot, o⟩ ⟨trefoilRight, o'⟩ f := fun ⟨_, _, h, _⟩ =>
  absurd (numCrossings_le h) (show ¬ 3 ≤ 0 + 2 by decide)

/-- Non-example. No map is a chain map of the inverse of a Reidemeister move from the trefoil
diagram to the round circle. -/
theorem not_isInverseMoveMap_trefoil (o : unknot.Orientation) (o' : trefoilRight.Orientation)
    (g : (EnhancedState trefoilRight → ℤ) →ₗ[ℤ] (EnhancedState unknot → ℤ)) :
    ¬ IsInverseMoveMap ℤ ⟨unknot, o⟩ ⟨trefoilRight, o'⟩ g := fun ⟨_, _, h, _⟩ =>
  absurd (numCrossings_le h) (show ¬ 3 ≤ 0 + 2 by decide)

end Published3.Khovanov.MoveMapSanity
