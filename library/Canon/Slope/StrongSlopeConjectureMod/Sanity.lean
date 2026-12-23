/-
Tests of the strong slope conjecture with congruent colours.
-/
import Canon.Slope.StrongSlopeConjectureMod
import Canon.Slope.StrongSlopeConjectureBranchwise.Sanity

/-!
# Tests of the strong slope conjecture with congruent colours

For `N = 1` the condition is the strong slope conjecture of Kalfagianni and Tran, and for `N = 0` it
is the one on every branch of the degree: for every `n` a surface of slope `4 a(n)` and ratio
`2 b(n)`, and for the mirror image one of slope `4 a*(n)` and ratio `-2 b*(n)`, as in the theorem on
cables.  The condition modulo a multiple of `N` is stronger, strictly for some sequences, and all of
them are the same if the period of the linear term is prime to `N`, in particular for knots with a
`B`-adequate diagram.  Without a division the ratio says `χ(S) = 2 b(m) |∂S| β` for a surface `S` of
slope `α / β` with `|∂S| ≥ 1`.

The pairs of slope and ratio that are asked for are computed for sequences, for adequate diagrams,
for the unknot and the trefoil, and for knots with the degrees of `8₂₀`, of period three, and of
`9₄₉`.  The unknot satisfies the condition through its spanning disc, the trefoil through its
cabling annulus and the mirror trefoil through the fibre surface; the surfaces of the unknot do not
realise the degrees of the trefoil; a slope that is no boundary slope refutes the condition.
-/

namespace StatementNotions.StrongSlopeModSanity

open scoped Manifold
open Filter Topology QuadraticQuasiPolynomial

/-! ### Sequences -/

/-- Any quasi-polynomial presenting the sequence may be used. -/
theorem slopesRealizedMod_iff_of_eventually (N : ℕ) (R : ℚ → ℚ → Prop) {δ : ℕ → ℚ}
    {P : QuadraticQuasiPolynomial} (hP : ∀ᶠ n : ℕ in atTop, δ n = P.eval n) :
    SlopesRealizedMod N R δ ↔ ∀ n : ℕ, ∃ m : ℕ, m ≡ n [MOD N] ∧ R (4 * P.a n) (2 * P.b m) := by
  refine ⟨?_, fun h => ⟨P, hP, h⟩⟩
  rintro ⟨P', hP', h⟩
  obtain rfl : P' = P :=
    eq_of_eventually_eval_eq ((hP'.and hP).mono fun m hm => hm.1.symm.trans hm.2)
  exact h

/-- Modulo one every colour is admitted: this is the condition of Conjecture 1.6. -/
theorem slopesRealizedMod_one_iff (R : ℚ → ℚ → Prop) (δ : ℕ → ℚ) :
    SlopesRealizedMod 1 R δ ↔ Slope.SlopesRealized R δ :=
  exists_congr fun _ => and_congr_right' (forall_congr' fun _ =>
    exists_congr fun _ => and_iff_right (Nat.modEq_one))

/-- Modulo zero slope and ratio belong to the same colour. -/
theorem slopesRealizedMod_zero_iff (R : ℚ → ℚ → Prop) (δ : ℕ → ℚ) :
    SlopesRealizedMod 0 R δ ↔ Slope.BranchesRealized R δ :=
  exists_congr fun P => and_congr_right' (forall_congr' fun n =>
    ⟨fun ⟨_, hm, h⟩ => Nat.modEq_zero_iff.1 hm ▸ h, fun h => ⟨n, Nat.ModEq.refl n, h⟩⟩)

/-- The condition modulo a multiple of `M` is stronger than that modulo `M`. -/
theorem slopesRealizedMod_of_dvd {M N : ℕ} (hMN : M ∣ N) {R : ℚ → ℚ → Prop} {δ : ℕ → ℚ}
    (h : SlopesRealizedMod N R δ) : SlopesRealizedMod M R δ := by
  obtain ⟨P, hP, hR⟩ := h
  exact ⟨P, hP, fun n => (hR n).imp fun _ hm => ⟨hm.1.of_dvd hMN, hm.2⟩⟩

/-- If the period of the linear term is prime to `N`, the condition is that of Conjecture 1.6. -/
theorem slopesRealizedMod_iff_slopesRealized_of_coprime (R : ℚ → ℚ → Prop) {δ : ℕ → ℚ}
    {P : QuadraticQuasiPolynomial} (hP : ∀ᶠ n : ℕ in atTop, δ n = P.eval n) {N π : ℕ}
    (hπ : N.Coprime π) (hb : Function.Periodic P.b π) :
    SlopesRealizedMod N R δ ↔ Slope.SlopesRealized R δ := by
  rw [← slopesRealizedMod_one_iff]
  refine ⟨slopesRealizedMod_of_dvd (one_dvd N), fun h => ⟨P, hP, fun n => ?_⟩⟩
  obtain ⟨m, -, hm⟩ := (slopesRealizedMod_iff_of_eventually 1 R hP).1 h n
  obtain ⟨k, hkn, hkm⟩ := Nat.chineseRemainder hπ n m
  refine ⟨k, hkn, ?_⟩
  rwa [← hb.map_mod_nat k, show k % π = m % π from hkm, hb.map_mod_nat]

/-- If the linear term has period `N`, the surface of slope `4 a(n)` has the ratio `2 b(n)`. -/
theorem slopesRealizedMod_iff_of_periodic (R : ℚ → ℚ → Prop) {δ : ℕ → ℚ}
    {P : QuadraticQuasiPolynomial} (hP : ∀ᶠ n : ℕ in atTop, δ n = P.eval n) {N : ℕ}
    (hb : Function.Periodic P.b N) :
    SlopesRealizedMod N R δ ↔ ∀ n : ℕ, R (4 * P.a n) (2 * P.b n) := by
  rw [slopesRealizedMod_iff_of_eventually N R hP]
  refine forall_congr' fun n => ⟨?_, fun h => ⟨n, Nat.ModEq.refl n, h⟩⟩
  rintro ⟨m, hmn, h⟩
  rwa [← hb.map_mod_nat n, ← show m % N = n % N from hmn, hb.map_mod_nat]

/-- Period one: the degree `A n² + B n + C` asks for the slope `4 A` with the ratio `2 B`. -/
theorem slopesRealizedMod_polynomial (N : ℕ) (R : ℚ → ℚ → Prop) (A B C : ℚ) :
    SlopesRealizedMod N R (fun n : ℕ => A * (n : ℚ) ^ 2 + B * n + C) ↔ R (4 * A) (2 * B) := by
  rw [slopesRealizedMod_iff_of_periodic R (P := ofCoeffs A B C)
    (Eventually.of_forall fun n => (eval_ofCoeffs A B C n).symm) fun _ => rfl]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- Two linear terms on one slope, for the even and for the odd colours.  With any two colours a
surface for one of them is enough; with colours of the same parity, and with one colour, both need a
surface. -/
theorem slopesRealizedMod_two_linearTerms (R : ℚ → ℚ → Prop) :
    (SlopesRealizedMod 1 R
      (fun n : ℕ => if n % 2 = 0 then (n : ℚ) ^ 2 else (n : ℚ) ^ 2 - n / 2) ↔
        R 4 0 ∨ R 4 (-1)) ∧
    (SlopesRealizedMod 2 R
      (fun n : ℕ => if n % 2 = 0 then (n : ℚ) ^ 2 else (n : ℚ) ^ 2 - n / 2) ↔
        R 4 0 ∧ R 4 (-1)) ∧
    (SlopesRealizedMod 0 R
      (fun n : ℕ => if n % 2 = 0 then (n : ℚ) ^ 2 else (n : ℚ) ^ 2 - n / 2) ↔
        R 4 0 ∧ R 4 (-1)) := by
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
  have key : (∀ n : ℕ, R (4 * P.a n) (2 * P.b n)) ↔ R 4 0 ∧ R 4 (-1) := by
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      norm_num [P] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩ n
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> norm_num [P, h]
      exacts [h0, h1]
  refine ⟨?_, ?_, ?_⟩
  · rw [slopesRealizedMod_iff_of_eventually 1 R hP]
    constructor
    · intro h
      obtain ⟨m, -, hm⟩ := h 0
      rcases Nat.mod_two_eq_zero_or_one m with h' | h' <;> norm_num [P, h'] at hm
      exacts [.inl hm, .inr hm]
    · rintro (h | h) n
      · exact ⟨0, Nat.modEq_one, by norm_num [P]; exact h⟩
      · exact ⟨1, Nat.modEq_one, by norm_num [P]; exact h⟩
  · rw [slopesRealizedMod_iff_of_periodic R hP fun n => by simp [P, Nat.add_mod_right], key]
  · rw [slopesRealizedMod_iff_of_periodic R hP fun _ => rfl, key]

/-- The highest degree of `8₂₀` has period three, with one slope and two linear terms.  As in the
table of Kalfagianni and Tran, a surface for one of them is enough if slope and ratio may come from
any two colours, and also if the colours have the same parity; with one colour both are needed. -/
theorem slopesRealizedMod_eightTwenty (R : ℚ → ℚ → Prop) :
    (∀ N : ℕ, N.Coprime 3 → (SlopesRealizedMod N R (fun n : ℕ =>
        if n % 3 = 0 then 2 / 3 * (n : ℚ) ^ 2 - 5 / 6 * n - 1 / 2
          else 2 / 3 * (n : ℚ) ^ 2 - 1 / 2 * n - 1 / 6) ↔
      R (8 / 3) (-1) ∨ R (8 / 3) (-(5 / 3)))) ∧
    (SlopesRealizedMod 0 R (fun n : ℕ =>
        if n % 3 = 0 then 2 / 3 * (n : ℚ) ^ 2 - 5 / 6 * n - 1 / 2
          else 2 / 3 * (n : ℚ) ^ 2 - 1 / 2 * n - 1 / 6) ↔
      R (8 / 3) (-1) ∧ R (8 / 3) (-(5 / 3))) := by
  let P : QuadraticQuasiPolynomial :=
    ⟨fun _ => 2 / 3, fun n => if n % 3 = 0 then -5 / 6 else -1 / 2,
      fun n => if n % 3 = 0 then -1 / 2 else -1 / 6, 3, three_pos, fun _ => rfl,
      fun n => by simp [Nat.add_mod_right], fun n => by simp [Nat.add_mod_right]⟩
  have hP : ∀ᶠ n : ℕ in atTop, (if n % 3 = 0 then 2 / 3 * (n : ℚ) ^ 2 - 5 / 6 * n - 1 / 2
      else 2 / 3 * (n : ℚ) ^ 2 - 1 / 2 * n - 1 / 6) = P.eval n :=
    Eventually.of_forall fun n => by
      by_cases h : n % 3 = 0 <;> simp only [eval, P, h, if_true, if_false] <;> ring
  constructor
  · intro N hN
    rw [slopesRealizedMod_iff_slopesRealized_of_coprime R hP hN fun n => by
        simp [P, Nat.add_mod_right], Slope.slopesRealized_iff_of_eventually R hP]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := h 0
      by_cases h' : m % 3 = 0 <;> norm_num [P, h'] at hm
      exacts [.inr hm, .inl hm]
    · rintro (h | h) n
      · exact ⟨1, by norm_num [P]; exact h⟩
      · exact ⟨0, by norm_num [P]; exact h⟩
  · rw [slopesRealizedMod_iff_of_periodic R hP fun _ => rfl]
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      norm_num [P] at h0 h1
      exact ⟨h1, h0⟩
    · rintro ⟨h1, h0⟩ n
      by_cases h' : n % 3 = 0 <;> norm_num [P, h']
      exacts [h0, h1]

/-- Only large colours count. -/
theorem slopesRealizedMod_congr (N : ℕ) (R : ℚ → ℚ → Prop) {δ δ' : ℕ → ℚ} (h : δ =ᶠ[atTop] δ') :
    SlopesRealizedMod N R δ ↔ SlopesRealizedMod N R δ' :=
  exists_congr fun _ => and_congr_left' (eventually_congr (h.mono fun _ hn => by rw [hn]))

/-- A cube is no quadratic quasi-polynomial. -/
theorem not_slopesRealizedMod_cube (N : ℕ) :
    ¬ SlopesRealizedMod N (fun _ _ => True) fun n : ℕ => (n : ℚ) ^ 3 := by
  rintro ⟨P, hP, -⟩
  exact not_eventually_eval_eq_cube P (hP.mono fun n hn => hn.symm)

/-! ### Diagrams -/

open Diagram LinkPoly Knot

/-- The coloured Jones polynomials of the unknot ask for the slope `0` and the ratio `1`. -/
theorem degreesRealized_greatCircle {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o SphereTube.greatCircle) (N : ℕ) (R : ℚ → ℚ → Prop) :
    DegreesRealized N R D o ↔ R 0 1 := by
  rw [DegreesRealized, slopesRealizedMod_iff_of_periodic R (P := ofCoeffs 0 (1 / 2) (-1 / 2))
    ((eventually_ge_atTop 1).mono fun n hn => by
      rw [coloredJones_eq_of_isDiagramOfSphere (Link.IsotopicB.refl _) hD
          (PD.isDiagramOfSphere_greatCircle roundCircle roundCircleOrientation rfl rfl) n,
        (Slope.qDegree_coloredJones_roundCircle _ hn).1, eval_ofCoeffs]
      ring) fun _ => rfl]
  norm_num [ofCoeffs]

/-- The coloured Jones polynomials of the trefoil `T(2, 3)` ask for the slope `6` and the ratio
`0`. -/
theorem degreesRealized_torusKnot_two_three {h : Int.gcd 2 3 = 1} {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o (torusKnot 2 3 h)) (N : ℕ) (R : ℚ → ℚ → Prop) :
    DegreesRealized N R D o ↔ R 6 0 := by
  rw [DegreesRealized, slopesRealizedMod_iff_of_periodic R (P := ofCoeffs (3 / 2) 0 (-3 / 2))
    ((eventually_ge_atTop 1).mono fun n hn => by
      rw [(qDegree_coloredJones_torusKnot_two_three h hD hn).1, eval_ofCoeffs]
      ring) fun _ => rfl]
  norm_num [ofCoeffs]

/-- Adequate diagrams of knots: the coloured Jones polynomials of a `B`-adequate diagram ask for the
slope `2 c₊` and the ratio `v_B - c`. -/
theorem degreesRealized_of_isBAdequate (N : ℕ) (R : ℚ → ℚ → Prop) (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) (hB : D.IsBAdequate) :
    DegreesRealized N R D o ↔
      R (2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card)
        ((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) - D.numCrossings) := by
  refine (slopesRealizedMod_iff_of_periodic R (P := ofCoeffs
      (((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ) / 2)
      ((((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ) - D.numCrossings) / 2)
      ((((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℚ) -
        ((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ)) / 2))
    ((eventually_ge_atTop 1).mono fun m hm => ?_) fun _ => rfl).trans ?_
  · have h := Slope.two_mul_maxQDegree_coloredJones_of_isBAdequate D o hD h1 hB hm
    rw [eval_ofCoeffs]
    linarith
  · simp only [ofCoeffs]
    ring_nf
    exact ⟨fun h => h 0, fun h _ => h⟩

/-! ### Knots -/

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Modulo one the condition is the strong slope conjecture of Kalfagianni and Tran. -/
theorem satisfiesStrongSlopeConjectureMod_one_iff :
    SatisfiesStrongSlopeConjectureMod 1 K ↔ SatisfiesStrongSlopeConjecture K :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    slopesRealizedMod_one_iff _ _

/-- Modulo zero the condition is the strong slope conjecture on every branch of the degree. -/
theorem satisfiesStrongSlopeConjectureMod_zero_iff :
    SatisfiesStrongSlopeConjectureMod 0 K ↔ SatisfiesStrongSlopeConjectureBranchwise K :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    slopesRealizedMod_zero_iff _ _

/-- The condition modulo a multiple of `M` is stronger than that modulo `M`; so the strong slope
conjecture follows from each of them, and all follow from the one modulo zero. -/
theorem satisfiesStrongSlopeConjectureMod_of_dvd {M N : ℕ} (hMN : M ∣ N)
    (h : SatisfiesStrongSlopeConjectureMod N K) : SatisfiesStrongSlopeConjectureMod M K :=
  fun D o hD => slopesRealizedMod_of_dvd hMN (h D o hD)

/-- One diagram is enough. -/
theorem satisfiesStrongSlopeConjectureMod_iff_degreesRealized (N : ℕ) {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) :
    SatisfiesStrongSlopeConjectureMod N K ↔ DegreesRealized N (HasJonesSurface K) D o := by
  refine ⟨fun h => h D o hD, fun h D' o' hD' => ?_⟩
  have eq : ∀ n, coloredJones D' o' n = coloredJones D o n :=
    coloredJones_eq_of_isDiagramOfSphere (Link.IsotopicB.refl K) hD' hD
  simpa only [DegreesRealized, eq] using h

/-- Any quasi-polynomial presenting the highest degree may be used. -/
theorem satisfiesStrongSlopeConjectureMod_iff_of_eventually (N : ℕ) {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) :
    SatisfiesStrongSlopeConjectureMod N K ↔
      ∀ n : ℕ, ∃ m : ℕ, m ≡ n [MOD N] ∧ HasJonesSurface K (4 * P.a n) (2 * P.b m) :=
  (satisfiesStrongSlopeConjectureMod_iff_degreesRealized N hD).trans
    (slopesRealizedMod_iff_of_eventually N _ hP)

/-- The conditions of the theorem on cables: for every `n` a surface of slope `4 a(n)` and ratio
`2 b(n)`, and for the mirror image one of slope `4 a*(n)` and ratio `-2 b*(n)`. -/
theorem satisfiesStrongSlopeConjectureMod_zero_iff_of_eventually {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {P Q : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n)
    (hQ : ∀ᶠ n : ℕ in atTop, minQDegree (toRatFunc (coloredJones D o n)) = Q.eval n) :
    (SatisfiesStrongSlopeConjectureMod 0 K ↔
      ∀ n : ℕ, HasJonesSurface K (4 * P.a n) (2 * P.b n)) ∧
    (SatisfiesStrongSlopeConjectureMod 0 K.sphereMirror ↔
      ∀ n : ℕ, HasJonesSurface K (4 * Q.a n) (-(2 * Q.b n))) := by
  simp only [satisfiesStrongSlopeConjectureMod_zero_iff]
  exact ⟨satisfiesStrongSlopeConjectureBranchwise_iff_of_eventually hD hP,
    satisfiesStrongSlopeConjectureBranchwise_sphereMirror_iff hD hQ⟩

/-- If the degree has period at most two, as in the theorem on cables, colours of the same parity
give the same condition as one colour. -/
theorem satisfiesStrongSlopeConjectureMod_two_iff_zero {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n)
    (hP2 : P.period ≤ 2) :
    SatisfiesStrongSlopeConjectureMod 2 K ↔ SatisfiesStrongSlopeConjectureMod 0 K := by
  simp only [satisfiesStrongSlopeConjectureMod_iff_of_eventually _ hD hP,
    ← slopesRealizedMod_iff_of_eventually _ _ hP]
  rw [slopesRealizedMod_iff_of_periodic _ hP (P.period_le_two_iff.1 hP2).2.1,
    slopesRealizedMod_iff_of_periodic _ hP fun _ => rfl]

/-- An essential surface of a given slope has a boundary circle, and only finitely many. -/
theorem numBoundaryComponents_pos {T : Tube K} {S : Set ↥T.exterior} {a b : ℤ}
    (h : IsEssentialSurfaceOfSlope T S a b) : 0 < Surface.numBoundaryComponents ↥S := by
  have hp := h.2.2.2.2.isProperSubmanifold
  have hb : TopManifold.boundary 2 ↥S =
      Subtype.val ⁻¹' (Subtype.val ⁻¹' T.boundaryTorus 0 : Set ↥T.exterior) := by
    rw [hp.boundary_subtype, T.boundary_exterior_knot]
  obtain ⟨_, ⟨x, hx, rfl⟩, hxT⟩ := h.2.2.2.2.2.2.2.1
  have : Nonempty ↥(TopManifold.boundary 2 ↥S) := ⟨⟨⟨x, hx⟩, hb ▸ hxT⟩⟩
  have hm := (hp.isTopologicalManifold h.2.2.1.2.2.2.2).isTopologicalManifold_boundary
  have : LocallyPathConnectedSpace ↥(TopManifold.boundary 2 ↥S) :=
    ⟨fun x => ⟨fun s => ⟨fun hs => by
      rcases hm.2.2 x with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, -⟩
      all_goals
        obtain ⟨t, ht, hc, hts⟩ := TopManifold.exists_isPathConnected_subset_of_mem_source Φ hΦ hs
        exact ⟨t, ⟨ht, hc⟩, hts⟩, fun ⟨u, hu⟩ => Filter.mem_of_superset hu.1.1 hu.2⟩⟩⟩
  obtain ⟨e⟩ := T.nonempty_homeomorph_boundaryTorus 0
  have hT : IsClosed (T.boundaryTorus 0) :=
    (isCompact_iff_compactSpace.2 e.symm.compactSpace).isClosed
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hp.2.1.isCompact
  have : CompactSpace ↥(TopManifold.boundary 2 ↥S) := isCompact_iff_compactSpace.1
    (hb ▸ ((hT.preimage continuous_subtype_val).preimage continuous_subtype_val).isCompact)
  have : Finite (ConnectedComponents ↥(TopManifold.boundary 2 ↥S)) := finite_of_compact_of_discrete
  exact Nat.card_pos

/-- The condition without a division: for each Jones slope `4 a(n) = α / β` there is an essential
surface `S` of that slope, with `|∂S| ≥ 1` boundary circles and no 2-sphere among its components,
and `χ(S) = 2 b(m) |∂S| β` for an `m` congruent to `n` modulo `N`. -/
theorem satisfiesStrongSlopeConjectureMod_iff_eulerCharacteristic (N : ℕ) {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) :
    SatisfiesStrongSlopeConjectureMod N K ↔ ∀ n : ℕ, ∃ m : ℕ, m % N = n % N ∧
      ∃ (T : Tube K) (S : Set ↥T.exterior),
        IsEssentialSurfaceOfSlope T S (4 * P.a n).num (4 * P.a n).den ∧
        (∀ y : ↥S, IsEmpty
          (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
        1 ≤ Surface.numBoundaryComponents ↥S ∧
        (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) =
          2 * P.b m * Surface.numBoundaryComponents ↥S * (4 * P.a n).den := by
  refine (satisfiesStrongSlopeConjectureMod_iff_of_eventually N hD hP).trans (forall_congr' fun n =>
    exists_congr fun m => and_congr_right' (exists_congr fun T => exists_congr fun S => ?_))
  have key : IsEssentialSurfaceOfSlope T S (4 * P.a n).num (4 * P.a n).den →
      (eulerSlopeRatio ↥S (4 * P.a n).den = 2 * P.b m ↔
        (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) =
          2 * P.b m * Surface.numBoundaryComponents ↥S * (4 * P.a n).den) := fun h => by
    have h1 : (Surface.numBoundaryComponents ↥S : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (numBoundaryComponents_pos h).ne'
    have h2 : ((4 * P.a n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (4 * P.a n).den_nz
    rw [eulerSlopeRatio, Int.cast_natCast, div_eq_iff (mul_ne_zero h1 h2), mul_assoc (2 * P.b m)]
  constructor
  · rintro ⟨-, -, h, hS, hx⟩
    exact ⟨h, hS, numBoundaryComponents_pos h, (key h).1 hx⟩
  · rintro ⟨h, hS, -, hx⟩
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h, hS, (key h).2 hx⟩

/-- If the linear term of the highest degree has a period prime to `N`, in particular if it is
constant, the condition is the strong slope conjecture. -/
theorem satisfiesStrongSlopeConjectureMod_iff_of_coprime {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) {N π : ℕ}
    (hπ : N.Coprime π) (hb : Function.Periodic P.b π) :
    SatisfiesStrongSlopeConjectureMod N K ↔ SatisfiesStrongSlopeConjecture K := by
  rw [satisfiesStrongSlopeConjectureMod_iff_of_eventually N hD hP,
    satisfiesStrongSlopeConjecture_iff_of_eventually hD hP,
    ← slopesRealizedMod_iff_of_eventually N _ hP, ← Slope.slopesRealized_iff_of_eventually _ hP]
  exact slopesRealizedMod_iff_slopesRealized_of_coprime _ hP hπ hb

/-- On a knot with a `B`-adequate diagram the condition is the strong slope conjecture. -/
theorem satisfiesStrongSlopeConjectureMod_iff_of_isBAdequate (N : ℕ) {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hB : D.IsBAdequate) :
    SatisfiesStrongSlopeConjectureMod N K ↔ SatisfiesStrongSlopeConjecture K := by
  refine satisfiesStrongSlopeConjectureMod_iff_of_coprime hD (P := ofCoeffs
      (((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ) / 2)
      ((((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ) - D.numCrossings) / 2)
      ((((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℚ) -
        ((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ)) / 2))
    ((eventually_ge_atTop 1).mono fun m hm => ?_) (Nat.coprime_one_right N) fun _ => rfl
  have h := Slope.two_mul_maxQDegree_coloredJones_of_isBAdequate D o hD.isPlanar
    hD.numComponents_eq hB hm
  rw [eval_ofCoeffs]
  linarith

/-- The knot `8₂₀` of Kalfagianni and Tran (Example 4.3 and Table 2).  A knot with this highest
degree satisfies the strong slope conjecture exactly when it has a surface of slope `8 / 3` with the
ratio `-1`, as in the table, or `-5 / 3`; with slope and ratio from one colour it needs both. -/
theorem satisfiesStrongSlopeConjectureMod_of_degrees_eightTwenty {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K)
    (h : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) =
      if n % 3 = 0 then 2 / 3 * (n : ℚ) ^ 2 - 5 / 6 * n - 1 / 2
        else 2 / 3 * (n : ℚ) ^ 2 - 1 / 2 * n - 1 / 6) :
    (SatisfiesStrongSlopeConjectureMod 1 K ↔
      HasJonesSurface K (8 / 3) (-1) ∨ HasJonesSurface K (8 / 3) (-(5 / 3))) ∧
    (SatisfiesStrongSlopeConjectureMod 0 K ↔
      HasJonesSurface K (8 / 3) (-1) ∧ HasJonesSurface K (8 / 3) (-(5 / 3))) := by
  simp only [satisfiesStrongSlopeConjectureMod_iff_degreesRealized _ hD]
  exact ⟨(slopesRealizedMod_congr 1 _ h).trans ((slopesRealizedMod_eightTwenty _).1 1 (by decide)),
    (slopesRealizedMod_congr 0 _ h).trans (slopesRealizedMod_eightTwenty _).2⟩

/-- The knot `9₄₉` of Remark 5.4 of Kalfagianni and Tran has the lowest degree `3 / 2 * n + c`.  The
mirror image of a knot with this lowest degree satisfies the condition exactly when the knot has a
surface of slope `0` and ratio `-3`, like the Seifert surfaces of genus two. -/
theorem satisfiesStrongSlopeConjectureMod_of_degrees_nineFortyNine {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {c : ℚ}
    (h : ∀ᶠ n : ℕ in atTop, minQDegree (toRatFunc (coloredJones D o n)) = 3 / 2 * n + c) :
    SatisfiesStrongSlopeConjectureMod 0 K.sphereMirror ↔ HasJonesSurface K 0 (-3) := by
  rw [satisfiesStrongSlopeConjectureMod_zero_iff,
    satisfiesStrongSlopeConjectureBranchwise_sphereMirror_iff hD (Q := ofCoeffs 0 (3 / 2) c)
      (h.mono fun n hn => by rw [hn, eval_ofCoeffs]; ring)]
  norm_num [ofCoeffs]

/-- Example: the unknot satisfies the condition through its spanning disc, of slope `0` and
ratio `1`. -/
theorem satisfiesStrongSlopeConjectureMod_greatCircle :
    (∀ N : ℕ, SatisfiesStrongSlopeConjectureMod N SphereTube.greatCircle) ∧
      HasJonesSurface SphereTube.greatCircle 0 1 :=
  ⟨fun N _ _ hD => (degreesRealized_greatCircle hD N _).2 hasJonesSurface_greatCircle,
    hasJonesSurface_greatCircle⟩

/-- Example: the trefoil `T(2, 3)` satisfies the condition through its cabling annulus, of slope `6`
and ratio `0`, and its mirror image through the mirror image of the fibre surface, of slope `0` and
ratio `-1`. -/
theorem satisfiesStrongSlopeConjectureMod_torusKnot_two_three (N : ℕ) :
    SatisfiesStrongSlopeConjectureMod N (torusKnot 2 3 (by decide)) ∧
      SatisfiesStrongSlopeConjectureMod N (torusKnot 2 3 (by decide)).sphereMirror :=
  satisfiesStrongSlopeConjectureBranchwise_torusKnot_two_three.imp
    (fun h => satisfiesStrongSlopeConjectureMod_of_dvd (dvd_zero N)
      (satisfiesStrongSlopeConjectureMod_zero_iff.2 h))
    fun h => satisfiesStrongSlopeConjectureMod_of_dvd (dvd_zero N)
      (satisfiesStrongSlopeConjectureMod_zero_iff.2 h)

/-- Value: the surface that the condition asks of the trefoil. -/
theorem satisfiesStrongSlopeConjectureMod_torusKnot_two_three_iff (h : Int.gcd 2 3 = 1) (N : ℕ) :
    SatisfiesStrongSlopeConjectureMod N (torusKnot 2 3 h) ↔
      HasJonesSurface (torusKnot 2 3 h) 6 0 := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link (torusKnot 2 3 h)
  exact ⟨fun H => (degreesRealized_torusKnot_two_three hD N _).1 (H D o hD),
    fun H D' o' hD' => (degreesRealized_torusKnot_two_three hD' N _).2 H⟩

/-- Non-example: the surfaces of the unknot do not realise the highest degrees of the trefoil, which
ask for the slope `6`. -/
theorem not_degreesRealized_greatCircle_trefoil {D : PD} {o : D.Orientation}
    {h : Int.gcd 2 3 = 1} (hD : D.IsDiagramOfSphere o (torusKnot 2 3 h)) (N : ℕ) :
    ¬ DegreesRealized N (HasJonesSurface SphereTube.greatCircle) D o := fun H => by
  have h6 := eq_zero_of_hasJonesSurface_greatCircle
    ((degreesRealized_torusKnot_two_three hD N _).1 H)
  norm_num at h6

/-- Non-example: a knot with a slope `4 a(n)` that is no boundary slope fails the condition. -/
theorem not_satisfiesStrongSlopeConjectureMod_of_not_isBoundarySlope (N : ℕ) {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) {n : ℕ}
    (hn : ¬ IsBoundarySlope (Manifold.sphereOrientation 3) K (4 * P.a n).num (4 * P.a n).den) :
    ¬ SatisfiesStrongSlopeConjectureMod N K := fun h =>
  ((satisfiesStrongSlopeConjectureMod_iff_of_eventually N hD hP).1 h n).elim
    fun _ hm => hn hm.2.isBoundarySlope

end StatementNotions.StrongSlopeModSanity
