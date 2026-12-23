/-
Tests of the strong slope conjecture for a knot.
-/
import Canon.Slope.StrongSlopeConjecture
import Canon.Slope.SlopeConjecture.Sanity
import Canon.Slope.QuasiPolynomial.Sanity
import Canon.Topology.ThreeManifold.EssentialSurface.SlopeRatio.Sanity
import Canon.LinkPoly.QDegree.Sanity
import Canon.Knot.SphereMirror.Sanity
import Canon.Lemmas.Braid.ClosureSurgeryMirror
import Canon.Lemmas.LinkPoly.CableMirror
import Canon.Lemmas.Slope.MirrorSurface
import Canon.Lemmas.Slope.SurfaceRatioBound

/-!
# Tests of the strong slope conjecture for a knot

Sequences: a polynomial degree asks for one pair of numbers; with two linear terms on one slope
either term will do; with two slopes each needs a surface; one exceptional colour does not count.

Surfaces: the spanning disc of the unknot, the cabling annulus of the trefoil `T(2, 3)`, and the
absence of surfaces of non-zero slope for the unknot.

Knots: one diagram is enough; the unknot and the trefoil satisfy the conjecture; for a
`B`-adequate diagram it asks for the slope `2 c₊` and the ratio `v_B - c`; it is the condition of
Conjecture 1.6 of Kalfagianni and Tran written with cluster points, and it puts the Jones slopes of
the highest degree among the boundary slopes; for the mirror image it is the similar statement on
the lowest degree of the knot.
-/

namespace Slope

open Filter Topology QuadraticQuasiPolynomial

/-- Any quasi-polynomial presenting the sequence may be used. -/
theorem slopesRealized_iff_of_eventually (R : ℚ → ℚ → Prop) {δ : ℕ → ℚ}
    {P : QuadraticQuasiPolynomial} (hP : ∀ᶠ n : ℕ in atTop, δ n = P.eval n) :
    SlopesRealized R δ ↔ ∀ n : ℕ, ∃ m : ℕ, R (4 * P.a n) (2 * P.b m) := by
  refine ⟨?_, fun h => ⟨P, hP, h⟩⟩
  rintro ⟨P', hP', h⟩
  obtain rfl : P' = P :=
    eq_of_eventually_eval_eq ((hP'.and hP).mono fun m hm => hm.1.symm.trans hm.2)
  exact h

/-- Period one: the degree `A n² + B n + C` asks for the slope `4 A` with the ratio `2 B`. -/
theorem slopesRealized_polynomial (R : ℚ → ℚ → Prop) (A B C : ℚ) :
    SlopesRealized R (fun n : ℕ => A * (n : ℚ) ^ 2 + B * n + C) ↔ R (4 * A) (2 * B) := by
  rw [slopesRealized_iff_of_eventually R (P := ofCoeffs A B C)
    (Eventually.of_forall fun n => (eval_ofCoeffs A B C n).symm)]
  exact ⟨fun h => (h 0).choose_spec, fun h _ => ⟨0, h⟩⟩

/-- One slope and two linear terms: the ratio may be either of the two. -/
theorem slopesRealized_two_linearTerms (R : ℚ → ℚ → Prop) :
    SlopesRealized R
      (fun n : ℕ => if n % 2 = 0 then (n : ℚ) ^ 2 else (n : ℚ) ^ 2 - n / 2) ↔
        R 4 0 ∨ R 4 (-1) := by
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
  rw [slopesRealized_iff_of_eventually R hP]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h 0
    rcases Nat.mod_two_eq_zero_or_one m with h' | h' <;> norm_num [P, h'] at hm
    exacts [.inl hm, .inr hm]
  · rintro (h | h) n
    · exact ⟨0, by norm_num [P]; exact h⟩
    · exact ⟨1, by norm_num [P]; exact h⟩

/-- Two slopes: each of them needs a surface. -/
theorem slopesRealized_two_slopes (R : ℚ → ℚ → Prop) :
    SlopesRealized R
      (fun n : ℕ => if n % 2 = 0 then (n : ℚ) ^ 2 else (n : ℚ) ^ 2 / 2) ↔ R 4 0 ∧ R 2 0 := by
  let P : QuadraticQuasiPolynomial :=
    ⟨fun n => if n % 2 = 0 then 1 else 1 / 2, fun _ => 0, fun _ => 0, 2, two_pos,
      fun n => by simp [Nat.add_mod_right], fun _ => rfl, fun _ => rfl⟩
  have hP : ∀ᶠ n : ℕ in atTop,
      (if n % 2 = 0 then (n : ℚ) ^ 2 else (n : ℚ) ^ 2 / 2) = P.eval n :=
    Eventually.of_forall fun n => by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · simp [eval, P, h]
      · simp [eval, P, h]
        ring
  rw [slopesRealized_iff_of_eventually R hP]
  constructor
  · intro h
    obtain ⟨m, h0⟩ := h 0
    obtain ⟨m', h1⟩ := h 1
    norm_num [P] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ n
    refine ⟨0, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · norm_num [P, h]
      exact h0
    · norm_num [P, h]
      exact h1

/-- Only large colours count. -/
theorem slopesRealized_of_exception (R : ℚ → ℚ → Prop) :
    SlopesRealized R (fun n : ℕ => if n = 0 then 7 else ((n : ℚ) - 1) / 2) ↔ R 0 1 := by
  have hP : ∀ᶠ n : ℕ in atTop,
      (if n = 0 then 7 else ((n : ℚ) - 1) / 2) = (ofCoeffs 0 (1 / 2) (-1 / 2)).eval n :=
    (eventually_ge_atTop 1).mono fun n hn => by
      rw [if_neg (by omega), eval_ofCoeffs]
      ring
  rw [slopesRealized_iff_of_eventually R hP]
  norm_num [ofCoeffs]

/-- A cube is no quadratic quasi-polynomial. -/
theorem not_slopesRealized_cube :
    ¬ SlopesRealized (fun _ _ => True) fun n : ℕ => (n : ℚ) ^ 3 := by
  rintro ⟨P, hP, -⟩
  exact not_eventually_eval_eq_cube P (hP.mono fun n hn => hn.symm)

/-- A table value of Kalfagianni and Tran: `9₄₈` has the slope `11` and its surface the ratio
`-6 / (2 * 1)`. -/
theorem slopesRealized_table (R : ℚ → ℚ → Prop) (C : ℚ) :
    SlopesRealized R (fun n : ℕ => 11 / 4 * (n : ℚ) ^ 2 + -3 / 2 * n + C) ↔
      R 11 ((-6 : ℚ) / (2 * 1)) := by
  rw [slopesRealized_polynomial R _ _ _]
  norm_num

/-- The set `jx` of Kalfagianni and Tran: the cluster points of a periodic sequence of rational
numbers, such as `2 b(n)`, are its values. -/
theorem mapClusterPt_iff_exists_of_periodic {f : ℕ → ℚ} {π : ℕ} (hπ : 0 < π)
    (hf : Function.Periodic f π) (x : ℝ) :
    MapClusterPt x atTop (fun m : ℕ => ((f m : ℚ) : ℝ)) ↔ ∃ n : ℕ, x = ((f n : ℚ) : ℝ) := by
  constructor
  · intro hx
    by_contra hne
    have hne' : ∀ n : ℕ, x ≠ ((f n : ℚ) : ℝ) := fun n hn => hne ⟨n, hn⟩
    have hfin : (Set.range fun m : ℕ => ((f m : ℚ) : ℝ)).Finite := by
      refine ((Finset.range π).finite_toSet.image fun m : ℕ => ((f m : ℚ) : ℝ)).subset ?_
      rintro _ ⟨m, rfl⟩
      exact ⟨m % π, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hπ)), by
        simp only [hf.map_mod_nat]⟩
    have hmem : (Set.range fun m : ℕ => ((f m : ℚ) : ℝ))ᶜ ∈ 𝓝 x :=
      hfin.isClosed.isOpen_compl.mem_nhds fun ⟨n, hn⟩ => hne' n hn.symm
    obtain ⟨m, hm⟩ := ((mapClusterPt_iff_frequently.1 hx) _ hmem).exists
    exact hm ⟨m, rfl⟩
  · rintro ⟨n, rfl⟩
    rw [mapClusterPt_iff_frequently]
    intro s hs
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨n + N * π, by nlinarith, ?_⟩
    have h3 : f (n + N * π) = f n := by simpa using (hf.nat_mul N) n
    rw [h3]
    exact mem_of_mem_nhds hs

end Slope

namespace Knot

open scoped Manifold
open Filter Topology Diagram LinkPoly QuadraticQuasiPolynomial

/-! ### The surfaces -/

/-- A connected space whose Euler characteristic is not `2` has no component that is a
2-sphere. -/
theorem isEmpty_connectedComponent_homeomorph_sphere {X : Type} [TopologicalSpace X]
    [ConnectedSpace X] (hX : AlgebraicTopology.eulerCharacteristic X ≠ 2) (y : X) :
    IsEmpty (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  refine ⟨fun e => hX ?_⟩
  have h1 : connectedComponent y = Set.univ := PreconnectedSpace.connectedComponent_eq_univ y
  have e' : X ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr h1.symm)).trans e
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv e'.toHomotopyEquiv]
  exact AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_sphere_two

/-- Example: the spanning disc of the unknot, of slope `0 = 0 / 1` and of ratio
`χ / (|∂S| β) = 1 / (1 * 1) = 1`. -/
theorem hasJonesSurface_greatCircle : HasJonesSurface SphereTube.greatCircle 0 1 := by
  refine ⟨SphereTube.tube 0, SphereTube.spanningDisc,
    isEssentialSurfaceOfSlope_spanningDisc.2.2.2.2.1,
    isEssentialSurfaceOfSlope_spanningDisc.2.2.2.2.2.1, isEssentialSurfaceOfSlope_spanningDisc,
    fun y => ?_, eulerSlopeRatio_spanningDisc⟩
  obtain ⟨e⟩ := SphereTube.nonempty_homeomorph_spanningDisc
  have h1 : ConnectedSpace ↥(Metric.closedBall (0 : ℂ) 1) :=
    Subtype.connectedSpace ((convex_closedBall (0 : ℂ) 1).isConnected
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have h2 : ConnectedSpace ↥SphereTube.spanningDisc :=
    e.symm.surjective.connectedSpace e.symm.continuous
  refine isEmpty_connectedComponent_homeomorph_sphere ?_ y
  rw [SphereTube.eulerCharacteristic_spanningDisc]
  norm_num

/-- Non-example: in the exterior of the unknot such a surface has the slope `0`, whatever its
ratio. -/
theorem eq_zero_of_hasJonesSurface_greatCircle {s x : ℚ}
    (h : HasJonesSurface SphereTube.greatCircle s x) : s = 0 := by
  obtain ⟨T, S, -, -, hS, -, -⟩ := h
  exact Rat.zero_of_num_zero (isEssentialSurfaceOfSlope_greatCircle T S _ _ hS).1

/-- Example: the cabling annulus of the trefoil `T(2, 3)`, of slope `6 = 6 / 1` and of ratio
`χ / (|∂S| β) = 0 / (2 * 1) = 0`. -/
theorem hasJonesSurface_torusKnot_two_three :
    HasJonesSurface (torusKnot 2 3 (by decide)) 6 0 := by
  refine ⟨TorusKnotTube.tube 2 3 (by decide) (-(2 * 3)), Subtype.val ⁻¹' cliffordTorus,
    isEssentialSurfaceOfSlope_cliffordAnnulus.2.2.2.2.1,
    isEssentialSurfaceOfSlope_cliffordAnnulus.2.2.2.2.2.1,
    isEssentialSurfaceOfSlope_cliffordAnnulus, fun y => ?_, eulerSlopeRatio_cliffordAnnulus.1⟩
  obtain ⟨e⟩ := TorusKnotTube.nonempty_homeomorph_cliffordAnnulus (by decide)
  have h2 : ConnectedSpace ↥(Subtype.val ⁻¹' cliffordTorus :
      Set ↥(TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior) :=
    e.surjective.connectedSpace e.continuous
  refine isEmpty_connectedComponent_homeomorph_sphere ?_ y
  rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_annulus]
  norm_num

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The slope of such a surface is a boundary slope of the knot. -/
theorem HasJonesSurface.isBoundarySlope {s x : ℚ} (h : HasJonesSurface K s x) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K s.num s.den := by
  obtain ⟨T, S, -, -, hS, -, -⟩ := h
  exact isBoundarySlope_of_isEssentialSurfaceOfSlope T S _ _ hS

/-- The ratio is at most `1`, the ratio of a disc with `β = 1`: each component of the surface that is
no 2-sphere has at most as large an Euler characteristic as it has boundary circles. -/
theorem HasJonesSurface.le_one {s x : ℚ} (h : HasJonesSurface K s x) : x ≤ 1 := by
  obtain ⟨T, S, -, -, hS, -, rfl⟩ := h
  exact eulerSlopeRatio_le_one hS

/-- Non-example: the spanning disc of the unknot together with a small 2-sphere does not count.  Its
ratio would be `(1 + 2) / (1 * 1) = 3`. -/
theorem not_hasJonesSurface_greatCircle_three : ¬ HasJonesSurface SphereTube.greatCircle 0 3 :=
  fun h => absurd h.le_one (by norm_num)

/-- The condition for a slope `α / β` in lowest terms with `β > 0`, with its clauses written
out: an essential surface of boundary slope `α / β`, none of whose components is a 2-sphere,
with `χ(S) / (|∂S| * β) = x`. -/
theorem hasJonesSurface_div_iff {α β : ℤ} (hαβ : IsCoprime α β) (hβ : 0 < β) (x : ℚ) :
    HasJonesSurface K (α / β) x ↔
      ∃ (T : Tube K) (S : Set ↥T.exterior), Manifold3.IsEssentialSurface S ∧
        T.HasBoundarySlope (Manifold.sphereOrientation 3) S α β ∧
        (∀ y : ↥S, IsEmpty
          (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
        (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
          ((Surface.numBoundaryComponents ↥S : ℚ) * β) = x := by
  have hco : Nat.Coprime α.natAbs β.natAbs := Int.isCoprime_iff_gcd_eq_one.1 hαβ
  have hnum : ((α : ℚ) / β).num = α := Rat.num_div_eq_of_coprime hβ hco
  have hden : (((α : ℚ) / β).den : ℤ) = β := Rat.den_div_eq_of_coprime hβ hco
  unfold HasJonesSurface IsEssentialSurfaceOfSlope eulerSlopeRatio
  rw [hnum, hden]
  constructor
  · rintro ⟨T, S, -, -, ⟨-, -, h1, -, h2⟩, h3, h4⟩
    exact ⟨T, S, h1, h2, h3, h4⟩
  · rintro ⟨T, S, h1, h2, h3, h4⟩
    exact ⟨T, S, h2.1, h2.2.1, ⟨hβ, Int.isCoprime_iff_gcd_eq_one.1 hαβ, h1, h3, h2⟩, h3, h4⟩

/-! ### The property of a knot -/

/-- If the degrees of one diagram are eventually given by `P`, the conjecture asks for a surface
of slope `4 a(n)` with one of the ratios `2 b(m)`, for every `n`. -/
theorem satisfiesStrongSlopeConjecture_iff_of_eventually {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) :
    SatisfiesStrongSlopeConjecture K ↔
      ∀ n : ℕ, ∃ m : ℕ, HasJonesSurface K (4 * P.a n) (2 * P.b m) := by
  rw [← Slope.slopesRealized_iff_of_eventually _ hP]
  refine ⟨fun h => h D o hD, fun h D' o' hD' => ?_⟩
  have e : ∀ n, coloredJones D' o' n = coloredJones D o n :=
    coloredJones_eq_of_isDiagramOfSphere (Link.IsotopicB.refl K) hD' hD
  simpa only [e] using h

/-- Example: the unknot, with its spanning disc of slope `0` and ratio `1`. -/
theorem satisfiesStrongSlopeConjecture_greatCircle :
    SatisfiesStrongSlopeConjecture SphereTube.greatCircle := by
  have hD := PD.isDiagramOfSphere_greatCircle roundCircle roundCircleOrientation rfl rfl
  have hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc
      (coloredJones roundCircle roundCircleOrientation n)) =
        (ofCoeffs 0 (1 / 2) (-1 / 2)).eval n :=
    (eventually_ge_atTop 1).mono fun m hm => by
      rw [(Slope.qDegree_coloredJones_roundCircle _ hm).1, eval_ofCoeffs]
      ring
  rw [satisfiesStrongSlopeConjecture_iff_of_eventually hD hP]
  refine fun n => ⟨0, ?_⟩
  norm_num [ofCoeffs]
  exact hasJonesSurface_greatCircle

/-- The sets of slopes and ratios of the conjecture.  A knot which satisfies it has, on every
diagram, its degrees realized by its surfaces; realization asks of a polynomial degree the slope
`4 A` with the ratio `2 B`, of two linear terms either ratio, of two slopes both, and does not see
one exceptional colour. -/
theorem satisfiesStrongSlopeConjecture_slopeSets :
    (∀ (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PD) (o : D.Orientation),
      SatisfiesStrongSlopeConjecture K → D.IsDiagramOfSphere o K →
        Slope.SlopesRealized (HasJonesSurface K) fun n =>
          maxQDegree (toRatFunc (coloredJones D o n))) ∧
    (∀ (R : ℚ → ℚ → Prop) (A B C : ℚ),
      Slope.SlopesRealized R (fun n : ℕ => A * (n : ℚ) ^ 2 + B * n + C) ↔ R (4 * A) (2 * B)) ∧
    (∀ R : ℚ → ℚ → Prop,
      Slope.SlopesRealized R
        (fun n : ℕ => if n % 2 = 0 then (n : ℚ) ^ 2 else (n : ℚ) ^ 2 - n / 2) ↔
        R 4 0 ∨ R 4 (-1)) ∧
    (∀ R : ℚ → ℚ → Prop,
      Slope.SlopesRealized R
        (fun n : ℕ => if n % 2 = 0 then (n : ℚ) ^ 2 else (n : ℚ) ^ 2 / 2) ↔ R 4 0 ∧ R 2 0) ∧
    (∀ R : ℚ → ℚ → Prop,
      Slope.SlopesRealized R (fun n : ℕ => if n = 0 then 7 else ((n : ℚ) - 1) / 2) ↔ R 0 1) :=
  ⟨fun _ D o h hD => h D o hD, Slope.slopesRealized_polynomial,
    Slope.slopesRealized_two_linearTerms, Slope.slopesRealized_two_slopes,
    Slope.slopesRealized_of_exception⟩

/-- The unknot satisfies the conjecture through its spanning disc, whose slope is `0` and whose
ratio is `1`. -/
theorem satisfiesStrongSlopeConjecture_spanningDisc :
    SatisfiesStrongSlopeConjecture SphereTube.greatCircle ∧
      HasJonesSurface SphereTube.greatCircle 0 1 :=
  ⟨satisfiesStrongSlopeConjecture_greatCircle, hasJonesSurface_greatCircle⟩

/-- Value: the degrees of the trefoil.  For every diagram of the torus knot `T(2, 3)` and every
colour `n ≥ 1`, the highest power of `q` in the coloured Jones polynomial is
`3 / 2 * n ^ 2 - 3 / 2` and the lowest is `(n - 1) / 2`. -/
theorem qDegree_coloredJones_torusKnot_two_three (h : Int.gcd 2 3 = 1) {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o (torusKnot 2 3 h)) {n : ℕ} (hn : 1 ≤ n) :
    maxQDegree (toRatFunc (coloredJones D o n)) = 3 / 2 * (n : ℚ) ^ 2 - 3 / 2 ∧
      minQDegree (toRatFunc (coloredJones D o n)) = ((n : ℚ) - 1) / 2 := by
  have hiso : rightTrefoil.toSphere.IsotopicB (torusKnot 2 3 h) :=
    (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)).trans
      (torusKnot_isotopic_swap 3 2 _ _)
  have hD0 := (PD.isDiagramOf_trefoilCode_leftTrefoil.mirror.toSphere).of_isotopic hiso
  rw [coloredJones_eq_of_isDiagramOfSphere (Link.IsotopicB.refl _) hD hD0]
  have hp : (Finset.univ.filter fun c : Fin (Example.trefoilCode true).mirror.numCrossings =>
      (Example.trefoilCode true).mirror.sign
        ⟨(Example.trefoilCodeOrientation true).out, (Example.trefoilCodeOrientation true).out_edge,
          (Example.trefoilCodeOrientation true).out_opp,
          (Example.trefoilCodeOrientation true).loopDir⟩ c = 1).card = 3 := by
    decide
  have hm : (Finset.univ.filter fun c : Fin (Example.trefoilCode true).mirror.numCrossings =>
      (Example.trefoilCode true).mirror.sign
        ⟨(Example.trefoilCodeOrientation true).out, (Example.trefoilCodeOrientation true).out_edge,
          (Example.trefoilCodeOrientation true).out_opp,
          (Example.trefoilCodeOrientation true).loopDir⟩ c = -1).card = 0 := by
    decide
  have hvB : ((Example.trefoilCode true).mirror.numCircles
      fun _ : Fin (Example.trefoilCode true).mirror.numCrossings => true) = 3 := by
    decide
  have hvA : ((Example.trefoilCode true).mirror.numCircles
      fun _ : Fin (Example.trefoilCode true).mirror.numCrossings => false) = 2 := by
    decide
  have hc : (Example.trefoilCode true).mirror.numCrossings = 3 := rfl
  have hmax := Slope.two_mul_maxQDegree_coloredJones_of_isBAdequate
    (Example.trefoilCode true).mirror
    ⟨(Example.trefoilCodeOrientation true).out, (Example.trefoilCodeOrientation true).out_edge,
      (Example.trefoilCodeOrientation true).out_opp,
      (Example.trefoilCodeOrientation true).loopDir⟩ hD0.isPlanar hD0.numComponents_eq
    (by decide) hn
  obtain ⟨hne, -, hmin, -, -, -, -⟩ :=
    (qDegree_coloredJonesRatio_of_isAdequate (Example.trefoilCode true).mirror
      ⟨(Example.trefoilCodeOrientation true).out, (Example.trefoilCodeOrientation true).out_edge,
        (Example.trefoilCodeOrientation true).out_opp,
        (Example.trefoilCodeOrientation true).loopDir⟩ hD0.isPlanar _ _ _ _ rfl rfl rfl rfl).2.2
      hD0.numComponents_eq
  have hmin' := hmin (by decide) n hn
  rw [minQDegree_coloredJonesRatio _ _ hn ((coloredJonesRatio_ne_zero_iff _ _ hn).1 (hne n hn)),
    hp, hm, hvA, hc] at hmin'
  rw [hp, hm, hvB, hc] at hmax
  push_cast at hmax hmin'
  constructor <;> linarith

/-- Example: the trefoil `T(2, 3)` satisfies the conjecture, and for it the conjecture is the
existence of a surface of slope `6` and ratio `0`, as the cabling annulus is. -/
theorem satisfiesStrongSlopeConjecture_torusKnot_two_three (h : Int.gcd 2 3 = 1) :
    SatisfiesStrongSlopeConjecture (torusKnot 2 3 h) ∧
      (SatisfiesStrongSlopeConjecture (torusKnot 2 3 h) ↔
        HasJonesSurface (torusKnot 2 3 h) 6 0) := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link (torusKnot 2 3 h)
  have hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) =
      (ofCoeffs (3 / 2) 0 (-3 / 2)).eval n :=
    (eventually_ge_atTop 1).mono fun m hm => by
      rw [(qDegree_coloredJones_torusKnot_two_three h hD hm).1, eval_ofCoeffs]
      ring
  rw [satisfiesStrongSlopeConjecture_iff_of_eventually hD hP]
  norm_num [ofCoeffs]
  exact hasJonesSurface_torusKnot_two_three

/-- The unknot satisfies the conjecture, so the code of the right-handed trefoil is no diagram of
it: its exterior has no surface of slope `6`. -/
theorem not_isDiagramOfSphere_trefoilCode_greatCircle_of_surfaces :
    ¬ (Example.trefoilCode false).IsDiagramOfSphere (Example.trefoilCodeOrientation false)
      SphereTube.greatCircle := fun hD => by
  have hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones (Example.trefoilCode false)
      (Example.trefoilCodeOrientation false) n)) = (ofCoeffs (3 / 2) 0 (-3 / 2)).eval n :=
    (eventually_ge_atTop 1).mono fun m hm => by
      rw [maxQDegree_coloredJones_trefoilCode m hm, eulerSlopeRatio_cliffordAnnulus.1,
        eval_ofCoeffs]
      ring
  obtain ⟨m, hm⟩ := (satisfiesStrongSlopeConjecture_iff_of_eventually hD hP).1
    satisfiesStrongSlopeConjecture_greatCircle 0
  have h0 := eq_zero_of_hasJonesSurface_greatCircle hm
  norm_num [ofCoeffs] at h0

/-- Kalfagianni–Tran, a `B`-adequate diagram with `c` crossings, `c₊` of them positive, and
`v_B` circles in its all-`B` state: the conjecture is a surface with the
slope `2 c₊` and with `χ / |∂S| = v_B - c`, as the all-`B` state surface has. -/
theorem satisfiesStrongSlopeConjecture_iff_of_isBAdequate {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hB : D.IsBAdequate) :
    SatisfiesStrongSlopeConjecture K ↔ HasJonesSurface K
      (2 * ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ))
      (((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ) - D.numCrossings) := by
  have hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = (ofCoeffs
      (((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ) / 2)
      ((((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ) - D.numCrossings) / 2)
      ((((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℚ) -
        ((D.numCircles fun _ : Fin D.numCrossings => true : ℕ) : ℚ)) / 2)).eval n :=
    (eventually_ge_atTop 1).mono fun m hm => by
      have h := Slope.two_mul_maxQDegree_coloredJones_of_isBAdequate D o hD.isPlanar
        hD.numComponents_eq hB hm
      rw [eval_ofCoeffs]
      linarith
  rw [satisfiesStrongSlopeConjecture_iff_of_eventually hD hP]
  simp only [ofCoeffs]
  refine ⟨fun h => ?_, fun h _ => ⟨0, ?_⟩⟩
  · obtain ⟨m, hm⟩ := h 0
    convert hm using 1 <;> ring
  · convert h using 1 <;> ring

/-- A surface for every slope `4 a(n)` whose ratio is a value of a periodic sequence: the same
as a surface for every `a / b` in lowest terms among these slopes whose ratio is a cluster
point of the sequence. -/
theorem forall_exists_hasJonesSurface_iff (R : QuadraticQuasiPolynomial) {f : ℕ → ℚ} {π : ℕ}
    (hπ : 0 < π) (hf : Function.Periodic f π) :
    (∀ n : ℕ, ∃ m : ℕ, HasJonesSurface K (4 * R.a n) (f m)) ↔
      ∀ a b : ℤ, 0 < b → IsCoprime a b →
        (a : ℝ) / (b : ℝ) ∈ Set.range (fun n : ℕ => ((4 * R.a n : ℚ) : ℝ)) →
        ∃ (T : Tube K) (S : Set ↥T.exterior), IsEssentialSurfaceOfSlope T S a b ∧
          (∀ y : ↥S, IsEmpty
            (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
          MapClusterPt ((eulerSlopeRatio ↥S b : ℚ) : ℝ) atTop
            fun m : ℕ => ((f m : ℚ) : ℝ) := by
  constructor
  · rintro h a b hb hab ⟨n, hn⟩
    have hs : 4 * R.a n = (a : ℚ) / b := by
      have : ((4 * R.a n : ℚ) : ℝ) = (((a : ℚ) / b : ℚ) : ℝ) := by
        rw [show ((4 * R.a n : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) from hn]
        push_cast
        rfl
      exact_mod_cast this
    have hco : Nat.Coprime a.natAbs b.natAbs := Int.isCoprime_iff_gcd_eq_one.1 hab
    obtain ⟨m, T, S, -, -, hS, hsph, hr⟩ := h n
    rw [hs, Rat.num_div_eq_of_coprime hb hco, Rat.den_div_eq_of_coprime hb hco] at hS
    rw [hs, Rat.den_div_eq_of_coprime hb hco] at hr
    refine ⟨T, S, hS, hsph, ?_⟩
    rw [hr]
    exact (Slope.mapClusterPt_iff_exists_of_periodic hπ hf _).2 ⟨m, rfl⟩
  · intro h n
    have hco : IsCoprime (4 * R.a n).num ((4 * R.a n).den : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using (4 * R.a n).reduced)
    obtain ⟨T, S, hS, hsph, hcl⟩ := h (4 * R.a n).num (4 * R.a n).den
      (by exact_mod_cast (4 * R.a n).den_pos) hco
      ⟨n, by
        show ((4 * R.a n : ℚ) : ℝ) = _
        rw [Rat.cast_def]
        push_cast
        rfl⟩
    obtain ⟨m, hm⟩ := (Slope.mapClusterPt_iff_exists_of_periodic hπ hf _).1 hcl
    exact ⟨m, T, S, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS, hsph, by exact_mod_cast hm⟩

/-- Conjecture 1.6 of Kalfagianni and Tran given back: for every cluster point `a / b` of
`4 δ(n) / n²` in lowest terms with `b > 0` there is an essential surface of slope `a / b` whose
ratio is a cluster point of `2 b(n)`. -/
theorem satisfiesStrongSlopeConjecture_iff_forall_mapClusterPt {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) :
    SatisfiesStrongSlopeConjecture K ↔
      ∀ a b : ℤ, 0 < b → IsCoprime a b → (a : ℝ) / (b : ℝ) ∈ Slope.degreeSlopes D o →
        ∃ (T : Tube K) (S : Set ↥T.exterior), IsEssentialSurfaceOfSlope T S a b ∧
          (∀ y : ↥S, IsEmpty
            (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
          MapClusterPt ((eulerSlopeRatio ↥S b : ℚ) : ℝ) atTop
            fun n : ℕ => ((2 * P.b n : ℚ) : ℝ) := by
  obtain ⟨π, hπ, -, hb, -⟩ := P.exists_period
  have hf : Function.Periodic (fun n => 2 * P.b n) π := fun n => by simp only [hb n]
  have eP : Slope.degreeSlopes D o = Set.range fun n : ℕ => ((4 * P.a n : ℚ) : ℝ) := by
    rw [Slope.degreeSlopes_eq_clusterSlopes,
      Slope.clusterSlopes_congr_of_eventuallyEq (e := fun n => (P.eval n : ℝ))
        (hP.mono fun n hn => by rw [hn]), Slope.clusterSlopes_eval]
  rw [eP, ← forall_exists_hasJonesSurface_iff P hπ hf,
    satisfiesStrongSlopeConjecture_iff_of_eventually hD hP]

/-- The Jones slopes of the highest degree of a knot satisfying the conjecture are boundary
slopes. -/
theorem SatisfiesStrongSlopeConjecture.isBoundarySlope (h : SatisfiesStrongSlopeConjecture K)
    {D : PD} {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) {x : ℝ}
    (hx : x ∈ Slope.degreeSlopes D o) :
    ∃ a b : ℤ, b ≠ 0 ∧ x = (a : ℝ) / (b : ℝ) ∧
      IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  obtain ⟨P, hP, hPS⟩ := h D o hD
  rw [Slope.degreeSlopes_eq_clusterSlopes,
    Slope.clusterSlopes_congr_of_eventuallyEq (e := fun n => (P.eval n : ℝ))
      (hP.mono fun n hn => by simp only [hn]), Slope.clusterSlopes_eval] at hx
  obtain ⟨n, rfl⟩ := hx
  obtain ⟨m, hm⟩ := hPS n
  exact ⟨(4 * P.a n).num, (4 * P.a n).den, by exact_mod_cast (4 * P.a n).den_ne_zero,
    by show ((4 * P.a n : ℚ) : ℝ) = _; rw [Rat.cast_def]; push_cast; rfl,
    hm.isBoundarySlope⟩

/-! ### The mirror image -/

/-- The mirror image of a knot is its image under the reflection of the sphere. -/
theorem sphereMirror_eq_mapDiffeo
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    K.sphereMirror = K.mapDiffeo Braid.reflectDiffeomorph := by
  refine Link.ext fun i t => Subtype.ext ?_
  show sphereMirrorMap (K i t) = reflectFour (K i t)
  rw [sphereMirrorMap_apply, reflectFour_apply]

/-- The reflection of a surface: slope `s` goes to slope `-s`, and the ratio stays. -/
theorem HasJonesSurface.sphereMirror {s x : ℚ} (h : HasJonesSurface K s x) :
    HasJonesSurface K.sphereMirror (-s) x := by
  obtain ⟨T, S, -, -, ⟨hpos, hgcd, hess, -, hbd⟩, hsph, hx⟩ := h
  rw [sphereMirror_eq_mapDiffeo]
  obtain ⟨T', e, hT'⟩ := Tube.IsSlopeSurface.exists_mapDiffeo_of_reverses
    Braid.reflectDiffeomorph Braid.reflectDiffeomorph_reverses
    (show T.IsSlopeSurface (Manifold.sphereOrientation 3) S s.num s.den from ⟨hess, hbd⟩)
  have hsph' : ∀ y : ↥(e '' S), IsEmpty
      (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    intro y
    refine ⟨fun g => ?_⟩
    let f : ↥S ≃ₜ ↥(e '' S) := e.image S
    obtain ⟨y₀, rfl⟩ := f.surjective y
    have hcomp : f '' connectedComponent y₀ = connectedComponent (f y₀) := by
      rw [← connectedComponentIn_univ, f.image_connectedComponentIn (Set.mem_univ _),
        Set.image_univ, f.surjective.range_eq, connectedComponentIn_univ]
    exact (hsph y₀).false (((f.image (connectedComponent y₀)).trans
      (Homeomorph.setCongr hcomp)).trans g)
  refine ⟨T', e '' S, hT'.2.1, hT'.2.2.1, ?_, hsph', ?_⟩
  · refine (isEssentialSurfaceOfSlope_iff_isSlopeSurface _ _ _ _).2 ?_
    rw [Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den]
    exact ⟨hpos, hT', hsph'⟩
  · rw [Rat.den_neg_eq_den, ← hx]
    exact (eulerSlopeRatio_eq_of_homeomorph (e.image S) _).symm

/-- Mirror images exchange the surfaces of opposite slopes. -/
theorem hasJonesSurface_sphereMirror_iff (s x : ℚ) :
    HasJonesSurface K.sphereMirror s x ↔ HasJonesSurface K (-s) x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := h.sphereMirror
    rwa [SphereMirrorSanity.sphereMirror_sphereMirror] at h'
  · have h' := h.sphereMirror
    rwa [neg_neg] at h'

/-- The mirror code of a diagram of a knot of the sphere is a diagram of the mirror image. -/
theorem isDiagramOfSphere_mirror {D : PD} {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) :
    D.mirror.IsDiagramOfSphere ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ K.sphereMirror := by
  obtain ⟨L, hL, hLD⟩ := hD
  refine ⟨L.mirror, ?_, hLD.mirror⟩
  rw [SphereMirrorSanity.toSphere_mirror]
  exact SphereMirrorSanity.sphereMirror_isotopic hL

/-- The similar statement for the lowest degree (Kalfagianni–Tran, p. 3 and Remark 5.4): the
mirror image satisfies the conjecture exactly when every `4 a*(n)` is the slope of a surface of
the knot whose ratio is one of the numbers `-2 b*(m)`. -/
theorem satisfiesStrongSlopeConjecture_sphereMirror_iff {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o K) {Q : QuadraticQuasiPolynomial}
    (hQ : ∀ᶠ n : ℕ in atTop, minQDegree (toRatFunc (coloredJones D o n)) = Q.eval n) :
    SatisfiesStrongSlopeConjecture K.sphereMirror ↔
      ∀ n : ℕ, ∃ m : ℕ, HasJonesSurface K (4 * Q.a n) (-(2 * Q.b m)) := by
  obtain ⟨π, hπ, ha, hb, hc⟩ := Q.exists_period
  let R : QuadraticQuasiPolynomial := ⟨fun n => -Q.a n, fun n => -Q.b n, fun n => -Q.c n, π, hπ,
    fun n => congrArg Neg.neg (ha n), fun n => congrArg Neg.neg (hb n),
    fun n => congrArg Neg.neg (hc n)⟩
  have hR : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D.mirror
      ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ n)) = R.eval n :=
    hQ.mono fun n hn => by
      have hm : coloredJones D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ n =
          LaurentPolynomial.invert (coloredJones D o n) :=
        coloredJonesSum_unit_T_mirror D o _ rfl n
      rw [hm, (qDegree_toRatFunc_invert _).1, hn]
      simp only [eval, R]
      ring
  rw [satisfiesStrongSlopeConjecture_iff_of_eventually (isDiagramOfSphere_mirror hD) hR]
  refine forall_congr' fun n => exists_congr fun m => ?_
  rw [hasJonesSurface_sphereMirror_iff]
  simp [R]

end Knot
