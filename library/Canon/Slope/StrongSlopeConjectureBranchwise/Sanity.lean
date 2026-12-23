/-
Tests of the strong slope conjecture for a knot, on every branch of the degree.
-/
import Canon.Slope.StrongSlopeConjectureBranchwise
import Canon.Slope.StrongSlopeConjecture.Sanity
import Canon.Lemmas.Slope.JonesSurface
import Canon.Lemmas.Slope.TrefoilFibreRatio

/-!
# Tests of the strong slope conjecture on every branch

Sequences: a polynomial degree asks for one pair of numbers; two linear terms on one slope both
need a surface, unlike in Conjecture 1.6 of Kalfagianni and Tran; only large colours count.

Diagrams: those of the unknot ask for the slope `0` and the ratio `1`, those of the trefoil for `6`
and `0`, and a `B`-adequate diagram asks for the slope `2 c₊` and the ratio `v_B - c`.

Knots: one diagram is enough; the unknot satisfies the condition through its spanning disc, the
trefoil through its cabling annulus, of slope `6` and ratio `0`, and the mirror trefoil through the
mirror image of the fibre surface, of slope `0` and ratio `-1`; the surfaces of the unknot do not
realise the degree of the trefoil; for the mirror image the condition is the similar one on the
lowest degree of the knot; it implies Conjecture 1.6, and is that when the degree has one linear
term; a slope that is no boundary slope refutes it.  On a degree as that of `8₂₀` it asks for two
surfaces, where Conjecture 1.6 asks for one of them.
-/

namespace Slope

open Filter QuadraticQuasiPolynomial

/-- Any quasi-polynomial presenting the sequence may be used. -/
theorem branchesRealized_iff_of_eventually (R : ℚ → ℚ → Prop) {δ : ℕ → ℚ}
    {P : QuadraticQuasiPolynomial} (hP : ∀ᶠ n : ℕ in atTop, δ n = P.eval n) :
    BranchesRealized R δ ↔ ∀ n : ℕ, R (4 * P.a n) (2 * P.b n) := by
  refine ⟨?_, fun h => ⟨P, hP, h⟩⟩
  rintro ⟨P', hP', h⟩
  obtain rfl : P' = P :=
    eq_of_eventually_eval_eq ((hP'.and hP).mono fun m hm => hm.1.symm.trans hm.2)
  exact h

/-- Period one: the degree `A n² + B n + C` asks for the slope `4 A` with the ratio `2 B`. -/
theorem branchesRealized_polynomial (R : ℚ → ℚ → Prop) (A B C : ℚ) :
    BranchesRealized R (fun n : ℕ => A * (n : ℚ) ^ 2 + B * n + C) ↔ R (4 * A) (2 * B) := by
  rw [branchesRealized_iff_of_eventually R (P := ofCoeffs A B C)
    (Eventually.of_forall fun n => (eval_ofCoeffs A B C n).symm)]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- One slope and two linear terms: both ratios need a surface. -/
theorem branchesRealized_two_linearTerms (R : ℚ → ℚ → Prop) :
    BranchesRealized R
      (fun n : ℕ => if n % 2 = 0 then (n : ℚ) ^ 2 else (n : ℚ) ^ 2 - n / 2) ↔
        R 4 0 ∧ R 4 (-1) := by
  let P : QuadraticQuasiPolynomial :=
    ⟨fun _ => 1, fun n => if n % 2 = 0 then 0 else -1 / 2, fun _ => 0, 2, two_pos,
      fun _ => rfl, fun n => by simp [Nat.add_mod_right], fun _ => rfl⟩
  have hP : ∀ᶠ n : ℕ in atTop,
      (if n % 2 = 0 then (n : ℚ) ^ 2 else (n : ℚ) ^ 2 - n / 2) = P.eval n :=
    Eventually.of_forall fun n => by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · simp [eval, P, h]
      · simp [eval, P, h]
        ring
  rw [branchesRealized_iff_of_eventually R hP]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    norm_num [P] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · norm_num [P, h]
      exact h0
    · norm_num [P, h]
      exact h1

/-- Two slopes, each with its own linear term: the slope `4` needs the ratio `0` and the slope `0`
the ratio `-1`. -/
theorem branchesRealized_two_slopes (R : ℚ → ℚ → Prop) :
    BranchesRealized R (fun n : ℕ => if n % 2 = 0 then (n : ℚ) ^ 2 else -(n / 2 : ℚ)) ↔
      R 4 0 ∧ R 0 (-1) := by
  let P : QuadraticQuasiPolynomial :=
    ⟨fun n => if n % 2 = 0 then 1 else 0, fun n => if n % 2 = 0 then 0 else -1 / 2, fun _ => 0, 2,
      two_pos, fun n => by simp [Nat.add_mod_right], fun n => by simp [Nat.add_mod_right],
      fun _ => rfl⟩
  have hP : ∀ᶠ n : ℕ in atTop,
      (if n % 2 = 0 then (n : ℚ) ^ 2 else -(n / 2 : ℚ)) = P.eval n :=
    Eventually.of_forall fun n => by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · simp [eval, P, h]
      · simp [eval, P, h]
        ring
  rw [branchesRealized_iff_of_eventually R hP]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    norm_num [P] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · norm_num [P, h]
      exact h0
    · norm_num [P, h]
      exact h1

/-- Only large colours count. -/
theorem branchesRealized_congr (R : ℚ → ℚ → Prop) {δ δ' : ℕ → ℚ} (h : δ =ᶠ[atTop] δ') :
    BranchesRealized R δ ↔ BranchesRealized R δ' :=
  exists_congr fun _ => and_congr_left' (eventually_congr (h.mono fun _ hn => by rw [hn]))

/-- A cube is no quadratic quasi-polynomial. -/
theorem not_branchesRealized_cube :
    ¬ BranchesRealized (fun _ _ => True) fun n : ℕ => (n : ℚ) ^ 3 := by
  rintro ⟨P, hP, -⟩
  exact not_eventually_eval_eq_cube P (hP.mono fun n hn => hn.symm)

end Slope

namespace Knot

open scoped Manifold
open Filter Diagram LinkPoly QuadraticQuasiPolynomial

/-- The diagrams of the unknot ask for the slope `0` and the ratio `1`. -/
theorem degreeBranchesRealized_greatCircle {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o SphereTube.greatCircle) (R : ℚ → ℚ → Prop) :
    Slope.DegreeBranchesRealized R D o ↔ R 0 1 := by
  have h := Slope.branchesRealized_iff_of_eventually R (P := ofCoeffs 0 (1 / 2) (-1 / 2))
    (δ := fun n => maxQDegree (toRatFunc (coloredJones D o n)))
    ((eventually_ge_atTop 1).mono fun n hn => by
      rw [coloredJones_eq_of_isDiagramOfSphere (Link.IsotopicB.refl _) hD
          (PD.isDiagramOfSphere_greatCircle roundCircle roundCircleOrientation rfl rfl) n,
        (Slope.qDegree_coloredJones_roundCircle _ hn).1, eval_ofCoeffs]
      ring)
  norm_num [ofCoeffs] at h
  exact h

/-- The diagrams of the trefoil `T(2, 3)` ask for the slope `6` and the ratio `0`. -/
theorem degreeBranchesRealized_torusKnot_two_three {h : Int.gcd 2 3 = 1} {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o (torusKnot 2 3 h)) (R : ℚ → ℚ → Prop) :
    Slope.DegreeBranchesRealized R D o ↔ R 6 0 := by
  have h := Slope.branchesRealized_iff_of_eventually R (P := ofCoeffs (3 / 2) 0 (-3 / 2))
    (δ := fun n => maxQDegree (toRatFunc (coloredJones D o n)))
    ((eventually_ge_atTop 1).mono fun n hn => by
      rw [(qDegree_coloredJones_torusKnot_two_three h hD hn).1, eval_ofCoeffs]
      ring)
  norm_num [ofCoeffs] at h
  exact h

/-- A `B`-adequate diagram of a knot asks for the slope `2 c₊` and the ratio `v_B - c`. -/
theorem degreeBranchesRealized_of_isBAdequate (R : ℚ → ℚ → Prop) (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) (hB : D.IsBAdequate) :
    Slope.DegreeBranchesRealized R D o ↔
      R (2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)
        ((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) - D.numCrossings) := by
  refine (Slope.branchesRealized_iff_of_eventually R (P := ofCoeffs
      (((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ) / 2)
      ((((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ) - D.numCrossings) / 2)
      ((((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℚ) -
        ((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ)) / 2))
    ((eventually_ge_atTop 1).mono fun m hm => ?_)).trans ?_
  · have h := Slope.two_mul_maxQDegree_coloredJones_of_isBAdequate D o hD h1 hB hm
    rw [eval_ofCoeffs]
    linarith
  · simp only [ofCoeffs]
    ring_nf
    exact ⟨fun h => h 0, fun h _ => h⟩

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- With the highest degree of one diagram eventually given by `P`, the condition is that for every
`n` there is a surface of slope `4 a(n)` and ratio `2 b(n)`. -/
theorem satisfiesStrongSlopeConjectureBranchwise_iff_of_eventually {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) :
    SatisfiesStrongSlopeConjectureBranchwise K ↔
      ∀ n : ℕ, HasJonesSurface K (4 * P.a n) (2 * P.b n) := by
  rw [← Slope.branchesRealized_iff_of_eventually _ hP]
  refine ⟨fun h => h D o hD, fun h D' o' hD' => ?_⟩
  have e : ∀ n, coloredJones D' o' n = coloredJones D o n :=
    coloredJones_eq_of_isDiagramOfSphere (Link.IsotopicB.refl K) hD' hD
  simpa only [Slope.DegreeBranchesRealized, e] using h

/-- The mirror image satisfies the condition when the lowest degree of the knot, eventually given by
`Q`, has for every `n` a surface of slope `4 a*(n)` and ratio `-2 b*(n)`. -/
theorem satisfiesStrongSlopeConjectureBranchwise_sphereMirror_iff {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {Q : QuadraticQuasiPolynomial}
    (hQ : ∀ᶠ n : ℕ in atTop, minQDegree (toRatFunc (coloredJones D o n)) = Q.eval n) :
    SatisfiesStrongSlopeConjectureBranchwise K.sphereMirror ↔
      ∀ n : ℕ, HasJonesSurface K (4 * Q.a n) (-(2 * Q.b n)) := by
  obtain ⟨π, hπ, ha, hb, hc⟩ := Q.exists_period
  rw [satisfiesStrongSlopeConjectureBranchwise_iff_of_eventually (isDiagramOfSphere_mirror hD)
    (P := ⟨fun n => -Q.a n, fun n => -Q.b n, fun n => -Q.c n, π, hπ,
      fun n => congrArg Neg.neg (ha n), fun n => congrArg Neg.neg (hb n),
      fun n => congrArg Neg.neg (hc n)⟩)
    (hQ.mono fun n hn => by
      have hm : coloredJones D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ n =
          LaurentPolynomial.invert (coloredJones D o n) :=
        coloredJonesSum_unit_T_mirror D o _ rfl n
      have hn : minQDegree (toRatFunc (coloredJones D o n)) = Q.eval n := hn
      rw [hm, (qDegree_toRatFunc_invert _).1, hn]
      simp only [eval]
      ring)]
  exact forall_congr' fun n => by
    rw [hasJonesSurface_sphereMirror_iff]
    simp [mul_neg]

/-- Example: the unknot, through its spanning disc. -/
theorem satisfiesStrongSlopeConjectureBranchwise_greatCircle :
    SatisfiesStrongSlopeConjectureBranchwise SphereTube.greatCircle := fun _ _ hD =>
  (degreeBranchesRealized_greatCircle hD _).2 hasJonesSurface_greatCircle

/-- Values: the trefoil `T(2, 3)` needs a surface of slope `6` and ratio `0`, as the cabling annulus
is, and its mirror image needs that the trefoil has one of slope `0` and ratio `-1`, as the Seifert
surface of genus one is. -/
theorem satisfiesStrongSlopeConjectureBranchwise_torusKnot_two_three_iff (h : Int.gcd 2 3 = 1) :
    (SatisfiesStrongSlopeConjectureBranchwise (torusKnot 2 3 h) ↔
      HasJonesSurface (torusKnot 2 3 h) 6 0) ∧
    (SatisfiesStrongSlopeConjectureBranchwise (torusKnot 2 3 h).sphereMirror ↔
      HasJonesSurface (torusKnot 2 3 h) 0 (-1)) := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link (torusKnot 2 3 h)
  rw [satisfiesStrongSlopeConjectureBranchwise_iff_of_eventually hD
      (P := ofCoeffs (3 / 2) 0 (-3 / 2)),
    satisfiesStrongSlopeConjectureBranchwise_sphereMirror_iff hD
      (Q := ofCoeffs 0 (1 / 2) (-1 / 2))]
  · norm_num [ofCoeffs]
  · exact (eventually_ge_atTop 1).mono fun m hm => by
      rw [(qDegree_coloredJones_torusKnot_two_three h hD hm).2, eval_ofCoeffs]
      ring
  · exact (eventually_ge_atTop 1).mono fun m hm => by
      rw [(qDegree_coloredJones_torusKnot_two_three h hD hm).1, eval_ofCoeffs]
      ring

/-- The fibre surface of the trefoil, a torus with one hole: slope `0 = 0 / 1` and ratio
`χ / (|∂S| β) = -1 / (1 * 1) = -1`. -/
theorem hasJonesSurface_trefoilFibre (h : Int.gcd 2 3 = 1) :
    HasJonesSurface (torusKnot 2 3 h) 0 (-1) := by
  have hC := (TrefoilAngle.trefoilTube h).isSlopeCurve_parallel 0
  have := (Milnor.isOfType_closedFibre_of_coprime (p := 2) (q := 3) (by norm_num) (by norm_num) h
    TrefoilAngle.base).setOf_isPlanarAt.connectedSpace
  have := (TrefoilAngle.levelHomeomorph h).symm.surjective.connectedSpace
    (TrefoilAngle.levelHomeomorph h).symm.continuous
  have : ConnectedSpace ↥(TrefoilAngle.fibre h) :=
    Function.Surjective.connectedSpace (f := (TrefoilAngle.fibreEquivLevel h).invFun)
      (fun z => ⟨(TrefoilAngle.fibreEquivLevel h).toFun z,
        Subtype.ext (TrefoilAngle.retract_incl h z.1)⟩)
      (TrefoilAngle.fibreEquivLevel h).invFun.continuous
  have hE := fun y : ↥(TrefoilAngle.fibre h) =>
    isEmpty_connectedComponent_homeomorph_sphere
      (by rw [TrefoilAngle.eulerCharacteristic_fibre]; norm_num) y
  refine ⟨TrefoilAngle.trefoilTube h, TrefoilAngle.fibre h, TorusKnotTube.isZeroFramed_tube 2 3 h,
    TorusKnotTube.preservesOrientation_tube 2 3 h _,
    (isEssentialSurfaceOfSlope_iff_isSlopeSurface _ _ _ _).2 ⟨Nat.cast_pos.2 (Rat.den_pos _),
      Tube.isSlopeSurface_iff.2 ⟨TorusKnotTube.isZeroFramed_tube 2 3 h,
        TorusKnotTube.preservesOrientation_tube 2 3 h _, TrefoilAngle.isEssentialSurface_fibre h,
        Tube.hasSlopeCurves_of_inter_eq (TrefoilAngle.fibre_inter_boundaryTorus h) hC⟩, hE⟩,
    hE, ?_⟩
  rw [eulerSlopeRatio, TrefoilAngle.eulerCharacteristic_fibre,
    TrefoilAngle.numBoundaryComponents_fibre]
  norm_num

/-- Examples: the trefoil `T(2, 3)`, through its cabling annulus, and its mirror image, through that
of the fibre surface. -/
theorem satisfiesStrongSlopeConjectureBranchwise_torusKnot_two_three :
    SatisfiesStrongSlopeConjectureBranchwise (torusKnot 2 3 (by decide)) ∧
      SatisfiesStrongSlopeConjectureBranchwise (torusKnot 2 3 (by decide)).sphereMirror :=
  ⟨(satisfiesStrongSlopeConjectureBranchwise_torusKnot_two_three_iff _).1.2
      hasJonesSurface_torusKnot_two_three,
    (satisfiesStrongSlopeConjectureBranchwise_torusKnot_two_three_iff _).2.2
      (hasJonesSurface_trefoilFibre _)⟩

/-- Non-example: the surfaces of the unknot do not realise the degree of the trefoil, which asks for
the slope `6`. -/
theorem not_degreeBranchesRealized_greatCircle_trefoil {D : PD} {o : D.Orientation}
    {h : Int.gcd 2 3 = 1} (hD : D.IsDiagramOfSphere o (torusKnot 2 3 h)) :
    ¬ Slope.DegreeBranchesRealized (HasJonesSurface SphereTube.greatCircle) D o := fun H => by
  have h6 := eq_zero_of_hasJonesSurface_greatCircle
    ((degreeBranchesRealized_torusKnot_two_three hD _).1 H)
  norm_num at h6

/-- The strong slope conjecture follows. -/
theorem SatisfiesStrongSlopeConjectureBranchwise.satisfiesStrongSlopeConjecture
    (h : SatisfiesStrongSlopeConjectureBranchwise K) : SatisfiesStrongSlopeConjecture K :=
  fun D o hD => (h D o hD).imp fun _ hP => ⟨hP.1, fun n => ⟨n, hP.2 n⟩⟩

/-- With one linear term the condition is the strong slope conjecture. -/
theorem satisfiesStrongSlopeConjectureBranchwise_iff_strong {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n)
    (hb : ∀ n m : ℕ, P.b n = P.b m) :
    SatisfiesStrongSlopeConjectureBranchwise K ↔ SatisfiesStrongSlopeConjecture K := by
  refine ⟨fun h => h.satisfiesStrongSlopeConjecture, fun h => ?_⟩
  rw [satisfiesStrongSlopeConjectureBranchwise_iff_of_eventually hD hP]
  intro n
  obtain ⟨m, hm⟩ := (satisfiesStrongSlopeConjecture_iff_of_eventually hD hP).1 h n
  rwa [hb n m]

/-- A knot with the highest degree of `8₂₀` needs two surfaces of slope `8 / 3`, with the ratios
`-1` and `-5 / 3`; Conjecture 1.6 needs one of them. -/
theorem satisfiesStrongSlopeConjectureBranchwise_of_degrees_eightTwenty {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o K)
    (h : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) =
      if n % 3 = 0 then 2 / 3 * (n : ℚ) ^ 2 - 5 / 6 * n - 1 / 2
        else 2 / 3 * (n : ℚ) ^ 2 - 1 / 2 * n - 1 / 6) :
    (SatisfiesStrongSlopeConjectureBranchwise K ↔
      HasJonesSurface K (8 / 3) (-1) ∧ HasJonesSurface K (8 / 3) (-(5 / 3))) ∧
    (SatisfiesStrongSlopeConjecture K ↔
      HasJonesSurface K (8 / 3) (-1) ∨ HasJonesSurface K (8 / 3) (-(5 / 3))) := by
  let P : QuadraticQuasiPolynomial :=
    ⟨fun _ => 2 / 3, fun n => if n % 3 = 0 then -5 / 6 else -1 / 2,
      fun n => if n % 3 = 0 then -1 / 2 else -1 / 6, 3, three_pos, fun _ => rfl,
      fun n => by simp [Nat.add_mod_right], fun n => by simp [Nat.add_mod_right]⟩
  have hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n :=
    h.mono fun n hn => by
      rw [hn]
      by_cases h : n % 3 = 0 <;> simp only [eval, P, h, if_true, if_false] <;> ring
  rw [satisfiesStrongSlopeConjectureBranchwise_iff_of_eventually hD hP,
    satisfiesStrongSlopeConjecture_iff_of_eventually hD hP]
  refine ⟨⟨fun h => ?_, fun h n => ?_⟩, fun h => ?_, fun h n => ?_⟩
  · have h0 := h 0
    have h1 := h 1
    norm_num [P] at h0 h1
    exact ⟨h1, h0⟩
  · by_cases h' : n % 3 = 0 <;> norm_num [P, h']
    exacts [h.2, h.1]
  · obtain ⟨m, hm⟩ := h 0
    by_cases h' : m % 3 = 0 <;> norm_num [P, h'] at hm
    exacts [.inr hm, .inl hm]
  · rcases h with h | h
    · exact ⟨1, by norm_num [P]; exact h⟩
    · exact ⟨0, by norm_num [P]; exact h⟩

/-- Non-example: a knot with a slope `4 a(n)` that is no boundary slope fails the condition. -/
theorem not_satisfiesStrongSlopeConjectureBranchwise_of_not_isBoundarySlope {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) {n : ℕ}
    (hn : ¬ IsBoundarySlope (Manifold.sphereOrientation 3) K (4 * P.a n).num (4 * P.a n).den) :
    ¬ SatisfiesStrongSlopeConjectureBranchwise K := fun h =>
  hn ((satisfiesStrongSlopeConjectureBranchwise_iff_of_eventually hD hP).1 h n).isBoundarySlope

/-- The condition on the lowest degree used in the proofs is the condition for the mirror image. -/
theorem hasMinDegreeSurfaces_iff :
    HasMinDegreeSurfaces K ↔ SatisfiesStrongSlopeConjectureBranchwise K.sphereMirror := by
  refine ⟨fun h => ?_, fun h D o hD => ?_⟩
  · obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link K
    obtain ⟨Q, hQ, hS⟩ := h D o hD
    exact (satisfiesStrongSlopeConjectureBranchwise_sphereMirror_iff hD hQ).2 hS
  · obtain ⟨P, hP, -⟩ := h _ _ (isDiagramOfSphere_mirror hD)
    obtain ⟨π, hπ, ha, hb, hc⟩ := P.exists_period
    have hQ : ∀ᶠ n : ℕ in atTop, minQDegree (toRatFunc (coloredJones D o n)) =
        (⟨fun n => -P.a n, fun n => -P.b n, fun n => -P.c n, π, hπ,
          fun n => congrArg Neg.neg (ha n), fun n => congrArg Neg.neg (hb n),
          fun n => congrArg Neg.neg (hc n)⟩ : QuadraticQuasiPolynomial).eval n :=
      hP.mono fun n hn => by
        have hm : coloredJones D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ n =
            LaurentPolynomial.invert (coloredJones D o n) :=
          coloredJonesSum_unit_T_mirror D o _ rfl n
        dsimp only at hn
        rw [hm, (qDegree_toRatFunc_invert _).1] at hn
        simp only [eval] at hn ⊢
        linarith
    exact ⟨_, hQ, (satisfiesStrongSlopeConjectureBranchwise_sphereMirror_iff hD hQ).1 h⟩

end Knot
