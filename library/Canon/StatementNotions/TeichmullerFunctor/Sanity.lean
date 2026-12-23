/-
Tests of the functor of the Teichmüller TQFT.
-/
import Canon.Lemmas.StatementNotions.TeichmullerFunctor.Exists
import Canon.Lemmas.StatementNotions.TeichmullerFunctor.Unique
import Canon.QuantumTeichmuller.Admissible.Sanity
import Canon.QuantumTeichmuller.TeichmullerTQFT.Sanity
import Canon.StatementNotions.TeichmullerFunctor

/-!
# Tests of the functor of the Teichmüller TQFT

The value of such a functor on an admissible triangulation is the partition function times the phase
of the level: a product of delta functions for the tetrahedron with one gluing of p.26, whose
integral does not converge absolutely, and the closed formula for the H-triangulation of the
trefoil.  On triangulations without 2-cycles the functor is the Teichmüller TQFT.
The zero assignment is none, and the values on triangulations that are not admissible play no role.
-/

noncomputable section

open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped SchwartzMap

namespace StatementNotions

variable {b : ℂ} {Q : ℝ}
  {G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}

/-- At `ℏ = 1/4` there is such a functor. -/
theorem exists_isTeichmullerFunctor_one :
    ∃ G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
      IsTeichmullerFunctor 1 G :=
  (exists_isTeichmullerFunctor two_pos (by norm_num)).imp fun _ hG => hG.1

/-- The value on an admissible triangulation is the partition function times the phase of the
level. -/
theorem IsTeichmullerFunctor.apply_eq_leveledPartitionFunction (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) (hG : IsTeichmullerFunctor b G) {X : OrderedTriangulation}
    (hX : IsAdmissibleTriangulation X) (α : X.Shape) (ℓ : ℝ) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    G X α ℓ φ = leveledPartitionFunction b α ℓ φ := by
  obtain ⟨F, hF, hFZ⟩ := exists_isTeichmullerFunctor hQ hb
  obtain ⟨Z, hZ⟩ := exists_isPartitionDistribution hQ hb (fun w => hX.eq_zero) α
  rw [hG.unique hF hQ hb hX, hFZ X α ℓ Z hX hZ, smul_apply, smul_eq_mul, hZ.apply_eq,
    leveledPartitionFunction, hb]
  congr 2
  push_cast
  ring

/-- On an admissible triangulation, one without 2-cycles as the Teichmüller TQFT asks, the value is
that of every Teichmüller TQFT. -/
theorem IsTeichmullerFunctor.eq_of_isTeichmullerTQFT (hG : IsTeichmullerFunctor 1 G)
    {F : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}
    (hF : IsTeichmullerTQFT 1 F) {X : OrderedTriangulation} (hX : IsAdmissibleTriangulation X)
    (hX' : X.IsAdmissible) (α : X.Shape) (ℓ : ℝ) : G X α ℓ = F X α ℓ :=
  ContinuousLinearMap.ext fun φ => by
    rw [hG.apply_eq_leveledPartitionFunction two_pos (by norm_num) hX,
      isTeichmullerTQFT_eq_leveledPartitionFunction F hF X α ℓ hX']

/-- One tetrahedron with its first two sides glued, whose integral does not converge absolutely, has
the value of p.26: a product of delta functions of the two boundary variables times a constant. -/
theorem IsTeichmullerFunctor.apply_oneGluing (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hG : IsTeichmullerFunctor b G) (α : oneGluing.Shape) :
    ∀ φ, G oneGluing α 0 φ =
      tetrahedralFactor b 1 (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi) 0 * φ 0 := by
  have key : ∀ [i : Fintype oneGluing.BoundaryFace] (φ : 𝓢(oneGluing.BoundaryFace → ℝ, ℂ)),
      α.partitionFunction b φ =
        tetrahedralFactor b 1 (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi) 0 * φ 0 := by
    intro i
    obtain rfl : i = Subtype.fintype _ := Subsingleton.elim _ _
    exact oneGluing_partitionFunction hQ hb α
  intro φ
  rw [hG.apply_eq_leveledPartitionFunction hQ hb
    (isAdmissibleTriangulation_iff_isAdmissible.2 isAdmissible_oneGluing),
    leveledPartitionFunction]
  exact (congrArg (_ * ·) (@key (_) φ)).trans (by simp)

/-- The H-triangulation of the trefoil has the closed formula of p.25. -/
theorem IsTeichmullerFunctor.apply_trefoilH {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hG : IsTeichmullerFunctor b G) (α : trefoilH.Shape) :
    let a : ℝ := α.angle 0 0 / (2 * Real.pi)
    let b' : ℝ := α.angle 0 1 / (2 * Real.pi)
    let c : ℝ := α.angle 0 2 / (2 * Real.pi)
    let cb : ℂ := Complex.I * StateIntegral.phiHalfWidth b
    ∀ φ, G trefoilH α 0 φ =
      Complex.exp (-(Real.pi * Complex.I / 6)) *
        (Complex.exp (4 * Real.pi * Complex.I * cb ^ 2 * b' * (b' + a)) *
          Complex.exp (-(Real.pi * Complex.I * cb ^ 2 * (4 * (b' - a) + 1) / 6))) /
        Complex.faddeevPhiC b (2 * cb * c - cb) * φ 0 := by
  intro a b' c cb φ
  rw [hG.apply_eq_leveledPartitionFunction (Q := b + b⁻¹) (by positivity) (by push_cast; rfl)
    (isAdmissibleTriangulation_iff_isAdmissible.2 isAdmissible_trefoilH), leveledPartitionFunction,
    (trefoilH_closed_formula hb hb1 α).2]
  simp [a, b', c, cb]

/-- The zero assignment is no such functor: a tetrahedron has a value that is not zero. -/
theorem not_isTeichmullerFunctor_zero (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) :
    ¬ IsTeichmullerFunctor b fun _ _ _ => 0 := by
  intro h
  obtain ⟨φ, hφ⟩ := Shape.exists_partitionFunction_ne_zero (X := tetrahedron 1) (b := b)
    (fun _ => rfl) hQ hb (regularShape (tetrahedron 1))
  exact mul_ne_zero (Complex.exp_ne_zero _) hφ
    (h.apply_tetrahedron _ (regularShape (tetrahedron 1)) 0 (Fintype.card_fin 1) (fun _ => rfl)
      φ).symm

/-- The values on triangulations that are not admissible play no role. -/
theorem IsTeichmullerFunctor.congr (hG : IsTeichmullerFunctor b G)
    {F : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}
    (h : ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), IsAdmissibleTriangulation X →
      F X α ℓ = G X α ℓ) : IsTeichmullerFunctor b F where
  apply_tetrahedron X α ℓ h1 hX := by
    rw [h X α ℓ (isAdmissibleTriangulation_of_forall_boundary hX)]
    exact hG.apply_tetrahedron X α ℓ h1 hX
  eq_of_isBasedGaugeEquivalent X α β ℓ ℓ' hX := by
    rw [h X α ℓ hX, h X β ℓ' hX]
    exact hG.eq_of_isBasedGaugeEquivalent X α β ℓ ℓ' hX
  apply_of_isIsomorphism X Y α β ℓ e B hX hY := by
    rw [h X α ℓ hX, h Y β ℓ hY]
    exact hG.apply_of_isIsomorphism X Y α β ℓ e B hX hY
  apply_of_isThreeTwoMove X Y α β ℓ ℓ' B hX hY := by
    rw [h X α ℓ hX, h Y β ℓ' hY]
    exact hG.apply_of_isThreeTwoMove X Y α β ℓ ℓ' B hX hY
  apply_disjointUnion X Y α β ℓ ℓ' hX hY := by
    rw [h X α ℓ hX, h Y β ℓ' hY, h _ _ _ (hX.disjointUnion hY)]
    exact hG.apply_disjointUnion X Y α β ℓ ℓ' hX hY
  tendsto_of_isGluing X Y α β ℓ e hg hX hY := by
    rw [h X α ℓ hX, h Y β ℓ hY]
    exact hG.tendsto_of_isGluing X Y α β ℓ e hg hX hY
  apply_reverse X α ℓ hX := by
    rw [h X α ℓ hX, h _ _ _ hX.reverse]
    exact hG.apply_reverse X α ℓ hX

/-- At `ℏ = 1/4` these functors are the Teichmüller TQFTs. -/
theorem isTeichmullerFunctor_iff_isTeichmullerTQFT :
    IsTeichmullerFunctor 1 G ↔ IsTeichmullerTQFT 1 G := by
  have hb : (1 : ℂ) + 1⁻¹ = (2 : ℝ) := by norm_num
  rw [isTeichmullerTQFT_iff_forall_admissible]
  refine ⟨fun hG X α ℓ hX => hG.apply_eq_leveledPartitionFunction two_pos hb
    (isAdmissibleTriangulation_iff_isAdmissible.2 hX) α ℓ, fun hG => ?_⟩
  obtain ⟨F, hF⟩ := exists_isTeichmullerFunctor_one
  exact hF.congr fun X α ℓ hX => ContinuousLinearMap.ext fun φ => by
    rw [hG X α ℓ (isAdmissibleTriangulation_iff_isAdmissible.1 hX),
      hF.apply_eq_leveledPartitionFunction two_pos hb hX]

end StatementNotions

end
