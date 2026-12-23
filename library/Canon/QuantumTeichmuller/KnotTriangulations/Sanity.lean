import Canon.Lemmas.FurtherNotions.KnotTriangulations.DoubledRange
import Canon.Lemmas.FurtherNotions.KnotTriangulations.EdgeWeight
import Canon.Lemmas.FurtherNotions.KnotTriangulations.KnotComplement
import Canon.Lemmas.QuantumTeichmuller.BalancedBoundary
import Canon.Lemmas.QuantumTeichmuller.DoubledTetrahedron
import Canon.Lemmas.QuantumTeichmuller.GaugeBoundary
import Canon.Lemmas.QuantumTeichmuller.JoinedCircles
import Canon.Lemmas.QuantumTeichmuller.TrefoilTriangulation
import Canon.Lemmas.QuantumTeichmuller.TrefoilValuePhase
import Canon.Lemmas.QuantumTeichmuller.TriangulatedEdges
import Canon.Lemmas.QuantumTeichmuller.TriangulatedPair
import Canon.Lemmas.QuantumTeichmuller.TrefoilWeightIntegral
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.OrientationPreserving
import Canon.QuantumTeichmuller.KnotTriangulations
import Canon.QuantumTeichmuller.KnotTriangulations.Sanity.FoldedPair
import Canon.QuantumTeichmuller.LeveledMoves.Sanity
import Canon.QuantumTeichmuller.PartitionFunction.Sanity
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Tests of triangulations of knots and their partition values

A positive and a negative tetrahedron glued along their boundaries triangulate the sphere, and a part
of it if vertices are cut off, with their orientation and not with the opposite one, and are no
one-vertex H-triangulation.  Three tetrahedra are an ideal triangulation of the complement of the
knot `5₂`.  An ordered triangulation determines the space that it triangulates, and has its edges.
The join of two circles has two vertices, so it is no one-vertex H-triangulation of the unknot.

The complement of the figure-eight knot is fully balanced by the regular shape and has gauge
invariant functions; the weights of the edges of every triangulation are gauge invariant.  Where the
partition function converges absolutely it is the partition value; the closed formula of the trefoil
gives it for all angles and both signs.
-/

noncomputable section

open Filter MeasureTheory TuraevViro
open scoped Manifold Topology SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation

open DoubledTetrahedron

variable {X : OrderedTriangulation}

/-! ## Fully balanced shapes -/

/-- The complement of the figure-eight knot is fully balanced by the regular shape. -/
theorem figureEight_isFullyBalanced : (regularShape figureEight).IsFullyBalanced := by
  intro d
  obtain ⟨-, hint, hcases, -, hw2, hreg⟩ := figureEight_weights (regularShape figureEight)
  obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep d
  refine ⟨hint _, ?_⟩
  change (regularShape figureEight).weight (figureEight.edge t s) = _
  rcases hcases t s with e | e <;> rw [e]
  · exact hreg
  · rw [hw2]; simp [regularShape]; ring

/-- The knot edge keeps the H-triangulation of the trefoil from being fully balanced. -/
theorem trefoilH_not_isFullyBalanced (α : trefoilH.Shape) : ¬ α.IsFullyBalanced :=
  fun h => (trefoilH_not_balanced α).ne (h _).2

/-- A triangulation with boundary is not fully balanced. -/
theorem oneGluing_not_isFullyBalanced (α : oneGluing.Shape) : ¬ α.IsFullyBalanced :=
  fun h => absurd (((oneGluing_values α).2.2.2.1 e01).1 (h _).1) (by decide)

/-- A fully balanced triangulation is closed, and weights `2π` on every edge are not enough for
a shape to be fully balanced. -/
theorem isFullyBalanced_isClosed :
    (∀ (X : OrderedTriangulation) (α : X.Shape), α.IsFullyBalanced → X.IsClosed) ∧
      ∃ (X : OrderedTriangulation) (α : X.Shape),
        (∀ d, α.weight d = 2 * Real.pi) ∧ ¬ α.IsFullyBalanced :=
  ⟨fun _ _ h => h.isClosed, exists_weight_two_pi_not_isFullyBalanced⟩

/-! ## Gauge invariance -/

/-- A gauge invariant function takes equal values on gauge equivalent angles. -/
theorem isGaugeInvariant_apply {l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ} (hl : X.IsGaugeInvariant l)
    (g : X.Edge → ℝ) (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0) (α β : X.Shape)
    (h : ∀ t j, β.angle t j = α.angle t j + Real.pi * X.cyclicDiff t (X.pairSum g t) j) :
    (∃ ℓ, α.IsBasedGaugeEquivalent β 0 ℓ) ∧ l β.angle = l α.angle :=
  ⟨⟨_, g, hg, h, rfl⟩, hl α β 0 _ ⟨g, hg, h, rfl⟩⟩

/-- The formula of p.6: a linear function is gauge invariant exactly when it vanishes on
`π · ε g` for every function `g` of the edges that is zero on the boundary. -/
theorem isGaugeInvariant_formula (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    X.IsGaugeInvariant l ↔ ∀ g : X.Edge → ℝ, (∀ d, ¬ X.IsInternalEdge d → g d = 0) →
      l (fun t j => Real.pi * X.cyclicDiff t (X.pairSum g t) j) = 0 :=
  isGaugeInvariant_iff_gaugeChange l

/-- The sum of all angles is gauge invariant. -/
theorem isGaugeInvariant_sum : X.IsGaugeInvariant (∑ t, ∑ j,
    (LinearMap.proj j : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
      (LinearMap.proj t : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)) := by
  intro α β _ _ _
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    α.sum_angle, β.sum_angle]

/-- **The weights of the edges are gauge invariant**: each of them is, on the shapes, a linear
function of the angles. -/
theorem isGaugeInvariant_weight (d : X.Edge) :
    ∃ l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ,
      (∀ α : X.Shape, l α.angle = α.weight d) ∧ X.IsGaugeInvariant l :=
  ⟨_, FurtherNotions.KnotTriangulations.weightForm_angle X d,
    FurtherNotions.KnotTriangulations.isGaugeInvariant_weightForm d⟩

/-- For the complement of the figure-eight knot the difference of the angles at `01` of its two
tetrahedra is gauge invariant, and the angle at `01` of one of them is not. -/
theorem figureEight_isGaugeInvariant :
    figureEight.IsGaugeInvariant
      ((LinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
        ((LinearMap.proj (0 : Fin 2) : (Fin 2 → Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) -
          LinearMap.proj (1 : Fin 2))) ∧
    ¬ figureEight.IsGaugeInvariant
      ((LinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
        (LinearMap.proj (0 : Fin 2) : (Fin 2 → Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)) := by
  classical
  have E : ∀ (t : Fin 2) (s : TetEdge), figureEight.edge t s =
      if figureEightClass t s.1 then figureEight.edge 0 e01 else figureEight.edge 0 e02 := by
    intro t s
    split <;> rw [figureEight_edge_eq_iff] <;> revert t s <;> unfold figureEightClass <;> decide
  rw [isGaugeInvariant_iff_gaugeChange, isGaugeInvariant_iff_gaugeChange]
  refine ⟨fun g _ => ?_, fun h => ?_⟩
  · obtain ⟨a, c, G⟩ : ∃ a c, ∀ (t : Fin 2) (s : TetEdge), g (figureEight.edge t s) =
        if figureEightClass t s.1 then a else c :=
      ⟨_, _, fun t s => (congrArg g (E t s)).trans (apply_ite g _ _ _)⟩
    simp +decide [cyclicDiff, pairSum, sum_six, G, figureEightClass, index01, index02, index03,
      index12, index13, index23]
  · have := h (fun d => if d = figureEight.edge 0 e01 then 1 else 0) fun d hd =>
      absurd (fun t i s hb => absurd hb ((by decide : ∀ s, figureEight.partner s ≠ s) _)) hd
    simp +decide [cyclicDiff, pairSum, sum_six, figureEight_edge_eq_iff, figureEightClass,
      index01, index02, index03, index12, index13, index23] at this

/-- On a tetrahedron alone, all of whose edges are in the boundary, every linear function of the
angles is gauge invariant. -/
theorem tetrahedron_isGaugeInvariant (ε : ℤˣ)
    (l : ((tetrahedron ε).Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) : (tetrahedron ε).IsGaugeInvariant l :=
  isGaugeInvariant_of_partner_eq (fun _ => rfl) l

/-! ## Partition values -/

/-- The partition value is unique. -/
theorem hasPartitionValue_unique {α : X.Shape} {b z z' : ℂ} (h : α.HasPartitionValue b z)
    (h' : α.HasPartitionValue b z') : z = z' :=
  tendsto_nhds_unique h.2.2.2.1 h'.2.2.2.1

/-- The partition value is the partition function paired with `1`, also where the integral
converges only as an oscillatory one. -/
theorem hasPartitionValue_eq_partitionFunction {α : X.Shape} {b z : ℂ}
    (h : α.HasPartitionValue b z) : α.partitionFunction b 1 = z := by
  have e := h.2.2.2.1.limUnder_eq
  simpa [Shape.partitionFunction] using e

/-- Where the partition function of a closed triangulation converges, its value is the partition
value. -/
theorem hasPartitionValue_of_isConvergent {α : X.Shape} {b : ℂ} (hX : X.IsClosed)
    (h : α.IsConvergent b) : α.HasPartitionValue b (α.partitionFunction b 1) := by
  have : IsEmpty X.BoundaryFace := ⟨fun s => hX _ s.2⟩
  have hone : HasCompactSupport fun _ : X.BoundaryFace → ℝ => (1 : ℂ) :=
    (Set.subsingleton_of_subsingleton.finite.isCompact : IsCompact (closure _))
  obtain ⟨hi, z, hz⟩ := h.2.1 (hone.toSchwartzMap contDiff_const)
  have e : α.partitionFunction b 1 = z := hz.limUnder_eq
  rw [e]
  exact ⟨hX, h.1, by simpa using hi, by simpa using hz, h.2.2⟩

/-- The partition function of a closed triangulation converges exactly if there is a partition
value. -/
theorem isConvergent_iff_exists_hasPartitionValue {α : X.Shape} {b : ℂ} (hX : X.IsClosed) :
    α.IsConvergent b ↔ ∃ z, α.HasPartitionValue b z := by
  refine ⟨fun h => ⟨_, hasPartitionValue_of_isConvergent hX h⟩, ?_⟩
  rintro ⟨z, -, hs, hi, hz, hb⟩
  have : IsEmpty X.BoundaryFace := ⟨fun s => hX _ s.2⟩
  refine ⟨hs, fun φ => ?_, hb⟩
  have hφ : ∀ (ε : ℝ) (x : X.Face → ℝ), α.integrand b x * φ (X.boundaryValues x) *
      gaussianDamping ε x = φ 0 * (α.integrand b x * gaussianDamping ε x) := fun ε x => by
    rw [Subsingleton.elim (X.boundaryValues x) 0]
    ring
  simp only [hφ, integral_const_mul]
  exact ⟨hi.mono fun ε h => h.const_mul _, _, hz.const_mul _⟩

/-- The partition value of a closed triangulation with independent delta factors is the limit of
the damped integrals and nothing else: these converge absolutely at every shape. -/
theorem hasPartitionValue_iff_tendsto (hX : X.IsClosed) (hs : Function.Surjective X.faceForms)
    {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {α : X.Shape} {z : ℂ} :
    α.HasPartitionValue b z ↔ Tendsto (fun ε : ℝ =>
      ∫ x, α.integrand b x * gaussianDamping ε x ∂X.constraintMeasure) (𝓝[>] 0) (𝓝 z) := by
  refine ⟨fun h => h.2.2.2.1, fun h => ?_⟩
  have : IsEmpty X.BoundaryFace := ⟨fun s => hX _ s.2⟩
  have hc := hasPartitionValue_of_isConvergent hX <|
    (isConvergent_iff_tendsto hQ hb α).2 ⟨hs, fun φ => ⟨φ 0 * z, by
      convert h.const_mul (φ 0) using 2 with ε
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Subsingleton.elim (X.boundaryValues x) 0]
      ring⟩⟩
  exact tendsto_nhds_unique hc.2.2.2.1 h ▸ hc

/-- Where the integral of the product of the weights converges absolutely, it is the partition value
without any damping. -/
theorem hasPartitionValue_integral (hX : X.IsClosed) (hs : Function.Surjective X.faceForms)
    {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {α : X.Shape}
    (h : Integrable (α.integrand b) X.constraintMeasure) :
    α.HasPartitionValue b (∫ x, α.integrand b x ∂X.constraintMeasure) :=
  (hasPartitionValue_iff_tendsto hX hs hQ hb).2 (tendsto_integral_gaussianDamping h)

/-- The damping matters: two tetrahedra, each with two of its sides glued to one another, have a
partition value at every shape although the integral does not converge absolutely. -/
theorem foldedPair_hasPartitionValue (α : foldedPair.Shape) :
    (∃ z, α.HasPartitionValue 1 z) ∧ ¬ Integrable (α.integrand 1) foldedPair.constraintMeasure :=
  have h := foldedPair_isConvergent α (b := 1) (Q := 2) two_pos (by norm_num)
  ⟨⟨_, hasPartitionValue_of_isConvergent (by unfold IsClosed; decide) h.1⟩, h.2⟩

/-- The H-triangulation of the trefoil has a partition value at the angles `π/2, π/4, π/4`. -/
theorem trefoilH_hasPartitionValue : ∃ z, (halfShape trefoilH).HasPartitionValue 1 z :=
  ⟨_, hasPartitionValue_of_isConvergent (by unfold IsClosed; decide) trefoilH_partitionFunction.1⟩

/-- A tetrahedron alone has no partition value. -/
theorem tetrahedron_not_hasPartitionValue (ε : ℤˣ) (α : (tetrahedron ε).Shape) (b z : ℂ) :
    ¬ α.HasPartitionValue b z :=
  fun h => h.1 (0, 0) rfl

/-- A triangulation with boundary has no partition value, even where its damped integrals converge,
as they do for the tetrahedron with two of its sides glued. -/
theorem oneGluing_not_hasPartitionValue (α : oneGluing.Shape) (b z : ℂ) :
    ¬ α.HasPartitionValue b z :=
  fun h => h.1 (0, 2) rfl

/-- The double of a tetrahedron, whose delta factors are dependent, has no partition value. -/
theorem doubled_not_hasPartitionValue (α : doubled.Shape) (b z : ℂ) :
    ¬ α.HasPartitionValue b z :=
  fun h => doubled_dependent.1 h.2.1

/-- The partition value of the H-triangulation of the trefoil at the angles `π/2, π/4, π/4` and
`b = 1` is the closed formula of Andersen and Kashaev, with Faddeev's dilogarithm at `-3i/4`. -/
theorem trefoilH_partitionValue :
    (halfShape trefoilH).HasPartitionValue 1
      (Complex.exp (-(Real.pi * Complex.I / 6)) *
          (Complex.exp (4 * Real.pi * Complex.I * Complex.I ^ 2 * (1 / 8) * (1 / 8 + 1 / 4)) *
            Complex.exp (-(Real.pi * Complex.I * Complex.I ^ 2 * (4 * (1 / 8 - 1 / 4) + 1) / 6))) /
        Complex.faddeevPhiC 1 (-(3 / 4) * Complex.I)) := by
  classical
  have hf : ∀ i, trefoilH.face 0 i = trefoilHFace ((![0, 1, 1, 0] : Fin 4 → Fin 2) i) := by
    intro i; fin_cases i <;> (refine (face_eq_iff _ _ _ _ _).2 ?_; decide)
  have h := hasPartitionValue_of_isConvergent (by unfold IsClosed; decide)
    trefoilH_partitionFunction.1
  have hi : Integrable ((halfShape trefoilH).integrand ((1 : ℝ) : ℂ)) trefoilH.constraintMeasure := by
    simpa using (halfShape trefoilH).integrable_integrand_of_isClosed (b := 1)
      (by unfold IsClosed; decide) (trefoilH_isAbsolutelyConvergent two_pos (by norm_num) _)
  have hv := partitionFunction_trefoil (t₀ := (0 : Fin 1)) (e := trefoilHFace)
    (fun t => Subsingleton.elim (α := Fin 1) t 0) hf rfl (halfShape trefoilH) one_pos hi
  simp only [halfShape, Complex.ofReal_one] at hv h
  rw [hv] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hA : ((Real.pi / 2 : ℝ) : ℂ) / (2 * Real.pi) = 1 / 4 := by
    push_cast; field_simp; norm_num
  have hB : ((Real.pi / 4 : ℝ) : ℂ) / (2 * Real.pi) = 1 / 8 := by
    push_cast; field_simp; norm_num
  simp only [Matrix.cons_val, hA, hB] at h
  have hc : Complex.I * ((1 + 1⁻¹ : ℝ) : ℂ) / 2 = Complex.I := by push_cast; ring
  rw [hc, show 2 * Complex.I * (1 / 8 : ℂ) - Complex.I = -(3 / 4) * Complex.I by ring] at h
  exact h

/-- The opposite triangulation has the complex conjugate partition value. -/
theorem hasPartitionValue_reverse {α : X.Shape} {b z : ℂ} (h : α.HasPartitionValue b z) :
    α.reverse.HasPartitionValue b ((starRingEnd ℂ) z) := by
  have hw : ∀ (t : X.Tet) (x : Fin 4 → ℝ) (a c : ℝ),
      tetrahedralFactor b (-X.sign t) a c x =
        (starRingEnd ℂ) (tetrahedralFactor b (X.sign t) a c x) := by
    intro t x a c
    rcases Int.units_eq_one_or (X.sign t) with e | e <;>
      simp [tetrahedralFactor, e, show ((-1 : ℤˣ) ≠ 1) by decide]
  have hi : ∀ (ε : ℝ) (x : X.Face → ℝ),
      α.reverse.integrand b x * gaussianDamping (X := X.reverse) ε x =
        (starRingEnd ℂ) (α.integrand b x * gaussianDamping ε x) := by
    intro ε x
    rw [map_mul, Complex.conj_ofReal]
    exact congrArg₂ (· * ·) ((Finset.prod_congr rfl fun t _ => hw t _ _ _).trans
      (map_prod (starRingEnd ℂ) _ _).symm) rfl
  obtain ⟨hc, hs, hI, ht, hb⟩ := h
  refine ⟨hc, hs, hI.mono fun ε hε => ?_, ?_, hb⟩
  · exact ((Complex.conjLIE.toContinuousLinearEquiv.integrable_comp_iff).2 hε).congr
      (ae_of_all _ fun x => (hi ε x).symm)
  · refine ((Complex.continuous_conj.tendsto z).comp ht).congr fun ε => ?_
    rw [Function.comp_apply, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun x => (hi ε x).symm)

/-- The formula of Andersen and Kashaev for all three angles: for `b` in `(0, 1]` and the angles
`2πA`, `2πB`, `2πC` at the edges `01`, `02`, `03` the H-triangulation of the trefoil has the value
`exp (-πi/6) ν_{B,A} / Φ_b(2cC - c)`, and the negative tetrahedron, glued in the same way, the
complex conjugate one. -/
theorem trefoilH_partitionValue_angles {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (α : trefoilH.Shape) :
    let A : ℝ := α.angle (0 : Fin 1) 0 / (2 * Real.pi)
    let B : ℝ := α.angle (0 : Fin 1) 1 / (2 * Real.pi)
    let C : ℝ := α.angle (0 : Fin 1) 2 / (2 * Real.pi)
    let c : ℂ := Complex.I * StateIntegral.phiHalfWidth b
    let v : ℂ := Complex.exp (-(Real.pi * Complex.I / 6)) *
      (Complex.exp (4 * Real.pi * Complex.I * c ^ 2 * B * (B + A)) *
        Complex.exp (-(Real.pi * Complex.I * c ^ 2 * (4 * (B - A) + 1) / 6))) /
      Complex.faddeevPhiC b (2 * c * C - c)
    α.HasPartitionValue b v ∧ α.reverse.HasPartitionValue b ((starRingEnd ℂ) v) := by
  intro A B C c v
  obtain ⟨hα, hv⟩ := trefoilH_closed_formula hb hb1 α
  have h := hasPartitionValue_of_isConvergent (by unfold IsClosed; decide) hα
  rw [hv] at h
  simp only [Pi.one_apply, mul_one] at h
  exact ⟨h, hasPartitionValue_reverse h⟩

/-- The value tells the angles apart, and the negative tetrahedron from the positive one: at
`b = 1` the angles `π/2, π/4, π/4` and `π/2, π/6, π/3`, which agree at the edge `01`, have
different values, and neither is real. -/
theorem trefoilH_partitionValue_ne (α β : trefoilH.Shape)
    (hα : ∀ t, α.angle t = ![Real.pi / 2, Real.pi / 4, Real.pi / 4])
    (hβ : ∀ t, β.angle t = ![Real.pi / 2, Real.pi / 6, Real.pi / 3]) :
    ∃ z w : ℂ, α.HasPartitionValue 1 z ∧ β.HasPartitionValue 1 w ∧ z ≠ w ∧
      (starRingEnd ℂ) z ≠ z ∧ (starRingEnd ℂ) w ≠ w := by
  have hc : Complex.I * ((StateIntegral.phiHalfWidth 1 : ℝ) : ℂ) = Complex.I := by
    simp [StateIntegral.phiHalfWidth]
  have h : ∀ (γ : trefoilH.Shape) (A B C : ℝ),
      γ.angle (0 : Fin 1) = ![2 * Real.pi * A, 2 * Real.pi * B, 2 * Real.pi * C] →
      γ.HasPartitionValue 1 (Complex.exp (-(Real.pi * Complex.I / 6)) *
        (Complex.exp (4 * Real.pi * Complex.I * Complex.I ^ 2 * B * (B + A)) *
          Complex.exp (-(Real.pi * Complex.I * Complex.I ^ 2 * (4 * (B - A) + 1) / 6))) /
        Complex.faddeevPhiC 1 (2 * Complex.I * C - Complex.I)) := by
    intro γ A B C hγ
    have := (trefoilH_partitionValue_angles one_pos le_rfl γ).1
    simpa [hγ, hc, Real.pi_ne_zero] using this
  obtain ⟨hz, ez⟩ := trefoilValue_eq_conj_mul (A := 1 / 4) (B := 1 / 8) (C := 1 / 8)
    (by norm_num) (by norm_num)
  obtain ⟨hw, ew⟩ := trefoilValue_eq_conj_mul (A := 1 / 4) (B := 1 / 12) (C := 1 / 6)
    (by norm_num) (by norm_num)
  refine ⟨_, _, h α (1 / 4) (1 / 8) (1 / 8) ?_, h β (1 / 4) (1 / 12) (1 / 6) ?_,
    ne_of_eq_conj_mul hz ez ew (by norm_num) (by norm_num), fun e => ?_, fun e => ?_⟩
  · rw [hα]; ring_nf
  · rw [hβ]; ring_nf
  · refine ne_of_eq_conj_mul hz ez (q' := 0) ?_ (by norm_num) (by norm_num) rfl
    rw [e]; simp
  · refine ne_of_eq_conj_mul hw ew (q' := 0) ?_ (by norm_num) (by norm_num) rfl
    rw [e]; simp

/-- Outside the parameters of `ℏ > 0` there is no partition value. -/
theorem not_hasPartitionValue_regime (α : X.Shape) {b : ℂ} (hb : b.re ≤ 0 ∨ (b + b⁻¹).im ≠ 0)
    (z : ℂ) : ¬ α.HasPartitionValue b z := fun h => by
  rcases hb with hb | hb
  · exact hb.not_gt h.2.2.2.2.1
  · exact hb h.2.2.2.2.2

/-! ## Triangulations of subspaces of a manifold -/

/-- A positive and a negative tetrahedron glued along their boundaries triangulate their image in
the sphere, whichever of the four vertices are cut off.  If none is, that is the whole sphere; if one
is, a part of the sphere with a frontier. -/
theorem doubled_isTriangulationOf (I : Fin 4 → Prop) :
    doubled.IsTriangulationOf (Manifold.sphereOrientation 3) (doubleGlued I)
      (Equiv.refl (Fin 2)) ∧
      ((∀ a, ¬ I a) → Set.range (doublePoint I) = Set.univ) ∧
        ((frontier (Set.range (doublePoint I))).Nonempty ↔ ∃ a, I a) := by
  refine ⟨⟨fun f => ⟨rfl, fun _ => rfl⟩, fun t => ⟨halfMap I t, halfMap_eq t, ?_⟩⟩,
    FurtherNotions.KnotTriangulations.range_doublePoint_eq_univ,
    FurtherNotions.KnotTriangulations.frontier_range_doublePoint_nonempty_iff⟩
  have e : ((doubled.sign t : ℤˣ) : ℤ) = (![1, -1] : Fin 2 → ℤ) t := by fin_cases t <;> rfl
  rw [e]
  exact halfMap_hasLocalSign t

/-- The complement of a hyperbolic knot: for one of the orientations of the sphere, the three
tetrahedra of `5₂` with their vertices cut off are a triangulation of a part of the sphere, of which
the interior is homeomorphic to the complement of the knot. -/
theorem fiveTwo_isTriangulationOf :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (T : GluedTetrahedra ↥S)
      (φ : FurtherTheory.fiveTwoTriangulation.Tet ≃ T.Tet),
      Braid.IsClosedBraid FurtherTheory.BraidComplexPair.fiveTwoWord K ∧
        S ⊆ K.toSphere.carrierᶜ ∧ Nonempty (interior S ≃ₜ ↥K.toSphere.carrierᶜ) ∧ T.IsIdeal ∧
        FurtherTheory.fiveTwoTriangulation.IsTriangulationOf o T φ :=
  FurtherNotions.KnotTriangulations.exists_isTriangulationOf_knotComplement

/-- A triangulation of a subspace is an ideal triangulation as soon as all its vertices are cut
off. -/
theorem isIdeal_iff_of_isTriangulationOf
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : Set M}
    {T : GluedTetrahedra ↥S} {φ : X.Tet ≃ T.Tet} (h : X.IsTriangulationOf o T φ) :
    T.IsIdeal ↔ ∀ t a, T.ideal t a := by
  refine ⟨fun hT => hT.1, fun hT => ⟨hT, ?_⟩⟩
  rintro ⟨t, b, c, hbc, hr⟩
  have key : ∀ x y : T.Tet × Fin 4 × Fin 4, Relation.EqvGen T.DirectedEdgeStep x y →
      (x.2.1 < x.2.2 ↔ y.2.1 < y.2.2) := by
    intro x y hxy
    induction hxy with
    | rel x y hs =>
      obtain ⟨f, -, hb, hc, rfl⟩ := hs
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hb
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hc
      rw [← hk, ← hl]
      change _ ↔ T.perm f _ < T.perm f _
      rw [(h.1 f).2, (h.1 f).2, (Fin.strictMono_succAbove _).lt_iff_lt,
        (Fin.strictMono_succAbove _).lt_iff_lt]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have := key _ _ hr
  simp only at this
  rcases lt_or_gt_of_ne hbc with hlt | hlt
  · exact lt_asymm hlt (this.1 hlt)
  · exact lt_asymm hlt (this.2 hlt)

/-- With the opposite signs the double is no triangulation. -/
theorem doubled_reverse_not_isTriangulationOf (I : Fin 4 → Prop) :
    ¬ doubled.reverse.IsTriangulationOf (Manifold.sphereOrientation 3) (doubleGlued I)
      (Equiv.refl (Fin 2)) := by
  intro h
  obtain ⟨g, hg, hsign⟩ := h.2 (0 : Fin 2)
  have e : g =ᶠ[𝓝 (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ))] halfMap I 0 := by
    filter_upwards [isOpen_innerPiece.mem_nhds centre_mem_innerPiece] with y hy
    rw [halfMap, dif_pos (mem_piece_of_mem_inner hy)]
    exact hg y ⟨_, mem_piece_of_mem_inner hy⟩ fun i => by fin_cases i <;> simp [ConeSign.bary]
  have := Manifold.Orientation.HasLocalSign.unique isOpen_innerPiece (continuousOn_halfMap 0)
    (injOn_halfMap 0) centre_mem_innerPiece (hsign.congr e) (halfMap_hasLocalSign (0 : Fin 2))
  simp [reverse] at this

/-- The gluing maps keep the order of the vertices, so the edges of the triangulated space are those
of the ordered triangulation: two edges of tetrahedra form one edge of the one exactly if they form
one edge of the other. -/
theorem edge_eq_edge_iff_of_isTriangulationOf
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : Set M}
    {T : GluedTetrahedra ↥S} {φ : X.Tet ≃ T.Tet} (h : X.IsTriangulationOf o T φ) {t t' : X.Tet}
    {s s' : TetEdge} : X.edge t s = X.edge t' s' ↔ T.edge (φ t) s = T.edge (φ t') s' :=
  edge_eq_edge_iff_of_gluing h.1

/-- A triangulation of a subspace of a manifold is closed. -/
theorem isClosed_of_isTriangulationOf
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : Set M}
    {T : GluedTetrahedra ↥S} {φ : X.Tet ≃ T.Tet} (h : X.IsTriangulationOf o T φ) :
    X.IsClosed := by
  have key : ∀ f b, X.partner (φ.symm (T.side (f, b)).1, (T.side (f, b)).2) =
      (φ.symm (T.side (f, !b)).1, (T.side (f, !b)).2) := by
    intro f b
    cases b
    · exact (h.1 f).1
    · exact X.partner_involutive.eq_iff.2 (h.1 f).1.symm
  rintro ⟨t, i⟩ hti
  obtain ⟨⟨f, b⟩, hp⟩ := T.side.surjective (φ t, i)
  have := key f b
  rw [hp, φ.symm_apply_apply] at this
  have e : T.side (f, !b) = T.side (f, b) := by
    have e1 := congrArg Prod.fst (this.symm.trans hti)
    have e2 := congrArg Prod.snd (this.symm.trans hti)
    simp only at e1 e2
    rw [hp]
    exact Prod.ext (φ.symm.injective (by rw [e1, φ.symm_apply_apply])) e2
  simpa using congrArg Prod.snd (T.side.injective e)

/-- An ordered triangulation determines the space that it triangulates: two subspaces that it
triangulates are homeomorphic if the same vertices are cut off, such as all or none. -/
theorem homeomorph_of_isTriangulationOf {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'} {S : Set M}
    {S' : Set M'} {T : GluedTetrahedra ↥S}
    {T' : GluedTetrahedra ↥S'} {φ : X.Tet ≃ T.Tet} {φ' : X.Tet ≃ T'.Tet}
    (h : X.IsTriangulationOf o T φ) (h' : X.IsTriangulationOf o' T' φ')
    (hI : ∀ t a, T.ideal (φ t) a ↔ T'.ideal (φ' t) a) : Nonempty (↥S ≃ₜ ↥S') :=
  ⟨T.homeo.symm.trans ((triangulatedHomeomorph h h' hI).trans T'.homeo)⟩

/-- The trefoil's one-tetrahedron triangulation is a one-vertex H-triangulation of the oriented
sphere and a smooth trefoil. -/
theorem trefoilH_isOneVertexHTriangulation :
    trefoilH.IsOneVertexHTriangulation (Manifold.sphereOrientation 3) TrefoilSphere.trefoilKnot
      (trefoilH.edge (0 : Fin 1) e03) :=
  isOneVertexHTriangulation_trefoilKnot trefoilH (0 : Fin 1)
    (fun t => Subsingleton.elim (α := Fin 1) t 0) rfl (fun _ => rfl) e03 rfl

/-- The edge is the knot: two knots with a one-vertex H-triangulation by one ordered triangulation
and one edge have homeomorphic pairs. -/
theorem isOneVertexHTriangulation_pair {X : OrderedTriangulation}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) 1 M'] {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) M'} {K : Knot.Link (𝓡 3) M 1} {K' : Knot.Link (𝓡 3) M' 1}
    {e : X.Edge}
    (h : X.IsOneVertexHTriangulation o K e) (h' : X.IsOneVertexHTriangulation o' K' e) :
    ∃ g : M ≃ₜ M', g '' K.carrier = K'.carrier :=
  exists_homeomorph_image_carrier h h'

/-- The source's condition on `M`: a manifold with a one-vertex H-triangulation of a knot in it is
compact, and nothing else is asked of it, so it may be any closed oriented 3-manifold. -/
theorem compactSpace_of_isOneVertexHTriangulation {X : OrderedTriangulation}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
    {e : X.Edge} (h : X.IsOneVertexHTriangulation o K e) : CompactSpace M := by
  obtain ⟨T, φ, -, -, -, -⟩ := h
  have : ∀ t, CompactSpace (TuraevViro.truncatedTetrahedron (T.ideal t)) := fun t =>
    isCompact_iff_compactSpace.1 (isCompact_piece (T.ideal t))
  have : CompactSpace (GluedSpace T.side T.perm T.ideal) :=
    inferInstanceAs (CompactSpace (Quot _))
  exact (T.homeo.trans (Homeomorph.Set.univ M)).compactSpace

/-- A tetrahedron alone is no one-vertex H-triangulation of any knot in any manifold. -/
theorem tetrahedron_not_isOneVertexHTriangulation
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) (ε : ℤˣ)
    (e : (tetrahedron ε).Edge) : ¬ (tetrahedron ε).IsOneVertexHTriangulation o K e := by
  rintro ⟨T, φ, hT, -⟩
  exact isClosed_of_isTriangulationOf hT (0, 0) rfl

/-- A triangulation has several vertices as soon as vertices with different positions are never
identified: the double of a tetrahedron is no one-vertex H-triangulation. -/
theorem doubled_not_isOneVertexHTriangulation
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1)
    (e : doubled.Edge) : ¬ doubled.IsOneVertexHTriangulation o K e := by
  rintro ⟨T, φ, hT, hI, hV, -⟩
  have hperm : ∀ f b, b ≠ (T.side (f, false)).2 → T.perm f b = b := by
    intro f b hb
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hb
    have h := congrArg Prod.snd (hT.1 f).1
    simp only at h
    rw [(hT.1 f).2, ← h]
  let pos : T.Vertex → Fin 4 := Quot.lift (fun x => x.1.2) fun x y h => by
    obtain ⟨f, -, h2, h3⟩ := h
    rw [h3]
    exact (hperm f _ h2).symm
  have hsurj : Function.Surjective pos := fun a =>
    ⟨Quot.mk _ ⟨(φ 0, a), hI _ _⟩, rfl⟩
  have := Nat.card_le_card_of_surjective pos hsurj
  simp [hV] at this

/-- The join of two circles has an edge that is the unknot, but two vertices: it is no one-vertex
H-triangulation of any knot in any manifold. -/
theorem joined_not_isOneVertexHTriangulation
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) (ε : ℤˣ)
    (e : (JoinedCircles.joined ε).Edge) :
    ¬ (JoinedCircles.joined ε).IsOneVertexHTriangulation o K e :=
  fun ⟨_, _, hT, hI, hV, _⟩ => JoinedCircles.card_vertex_ne_one hT.1 hI hV

end QuantumTeichmuller.OrderedTriangulation

end
