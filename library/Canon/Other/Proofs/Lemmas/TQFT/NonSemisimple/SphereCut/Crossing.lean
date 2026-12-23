import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Crossing
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ShiftAlong
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Basic

/-!
# A degree shift across a cut sphere

A cut sphere has a crossing function, whose logarithm on the cut cobordism lives near the two
balls. If the incoming surface and the first ball lie on one side and the second ball on the
other, the shift by the degree that is zero above the first side and constant above the second is
the shift of the class along that function.

## Main results

* `Canon.DecoratedCobordism.IsSphereCut.exists_crossing`;
* `Canon.DecoratedCobordism.IsSphereCut.omega_degreeShift`.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Real Manifold ContDiff

namespace Canon.DecoratedCobordism

open Skein (SpacePicture IsPositiveEmbedding)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M M' : DecoratedCobordism S T}
  {φ₁ φ₂ : E3 → M'.Carrier} {e : M'.Carrier → M.Carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- A local diffeomorphism maps the neighbourhoods of a point onto those of its image. -/
private lemma map_nhds_of_isLocalDiffeomorphAt {f : M'.Carrier → M.Carrier} {p : M'.Carrier}
    (hf : IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ f p) : map f (𝓝 p) = 𝓝 (f p) := by
  obtain ⟨Φ, hp, heq⟩ := hf
  rw [heq hp, Filter.map_congr (heq.eventuallyEq_of_mem (Φ.open_source.mem_nhds hp))]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hp

/-- A chart of space misses the boundary. -/
private lemma not_mem_range_of_boundary {φ : E3 → M'.Carrier}
    (hφ : IsPositiveEmbedding M'.bordism.orientation φ) {p : M'.Carrier}
    (hp : p ∈ (collarModel 2).boundary M'.Carrier) : p ∉ range φ := by
  rintro ⟨v, rfl⟩
  exact ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint (φ v)).1
    ((hφ.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hφ.bijective_mfderiv v).2 BoundarylessManifold.isInteriorPoint) hp

/-- The crossing function of a cut sphere, with its logarithm on the cut cobordism. -/
theorem IsSphereCut.exists_crossing (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂) :
    ∃ (L : C(M'.Carrier, ℝ)) (F : C(M.Carrier, {z : ℂ // z ≠ 0})),
      (∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
        (F (e p) : ℂ) = Complex.exp (2 * π * Complex.I * L p)) ∧
      (∀ v ∈ closedBall (0 : E3) 4, L (φ₁ v) = crossingStep ‖v‖ - 1) ∧
      (∀ w ∈ closedBall (0 : E3) 4, L (φ₂ w) = crossingStep (4 / max ‖w‖ 1)) ∧
      ∀ p, p ∉ φ₁ '' closedBall 0 4 → p ∉ φ₂ '' closedBall 0 4 → L p = 0 :=
  Canon.exists_crossing h.chart₁.1 h.chart₂.1 h.disjoint
    (fun p hp ↦ map_nhds_of_isLocalDiffeomorphAt (h.exterior.isLocalDiffeomorphAt p hp))
    h.exterior.image_compl h.eq_iff

/-- The logarithm of a crossing function vanishes on the boundary, and the function is one
there. -/
theorem IsSphereCut.crossing_boundary (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂)
    {L : C(M'.Carrier, ℝ)}
    (hL : ∀ p, p ∉ φ₁ '' closedBall 0 4 → p ∉ φ₂ '' closedBall 0 4 → L p = 0) :
    (∀ y, L (M'.bordism.inFace y) = 0) ∧ ∀ y, L (M'.bordism.outFace y) = 0 :=
  ⟨fun y ↦ hL _
      (fun hy ↦ not_mem_range_of_boundary h.chart₁ (M'.bordism.inFace_mem_boundary y)
        (image_subset_range _ _ hy))
      (fun hy ↦ not_mem_range_of_boundary h.chart₂ (M'.bordism.inFace_mem_boundary y)
        (image_subset_range _ _ hy)),
    fun y ↦ hL _
      (fun hy ↦ not_mem_range_of_boundary h.chart₁ (M'.bordism.outFace_mem_boundary y)
        (image_subset_range _ _ hy))
      (fun hy ↦ not_mem_range_of_boundary h.chart₂ (M'.bordism.outFace_mem_boundary y)
        (image_subset_range _ _ hy))⟩

open Classical in
/-- **A shift above is a shift across the sphere**, when the incoming surface and the first ball
lie on one side of it, and the degree is that on the other side, where the second ball lies. -/
theorem IsSphereCut.omega_degreeShift (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂)
    {L : C(M'.Carrier, ℝ)} {F : C(M.Carrier, {z : ℂ // z ≠ 0})}
    (hF : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      (F (e p) : ℂ) = Complex.exp (2 * π * Complex.I * L p))
    (hL₁ : ∀ v ∈ closedBall (0 : E3) 4, L (φ₁ v) = crossingStep ‖v‖ - 1)
    (hL₂ : ∀ w ∈ closedBall (0 : E3) 4, L (φ₂ w) = crossingStep (4 / max ‖w‖ 1))
    (hL₀ : ∀ p, p ∉ φ₁ '' closedBall 0 4 → p ∉ φ₂ '' closedBall 0 4 → L p = 0)
    {U : Set M'.Carrier} (hU : IsClopen U) (hin : ∀ y, M'.bordism.inFace y ∈ U)
    (h₁ : φ₁ '' closedBall 0 4 ⊆ U) (h₂ : Disjoint (φ₂ '' closedBall 0 4) U) (β : ℂ)
    {ϕ : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hϕ : ∀ y, T.componentDegree ϕ y =
      if M'.bordism.outFace y ∈ U then 0 else QuotientAddGroup.mk β) :
    (M.degreeShift ϕ).omega =
      M.omega + M.windingClass F (CircleWinding.turnDegree (-β)) := by
  set G : M'.Carrier → ℝ := fun p ↦ L p - if p ∈ U then 0 else 1 with hG
  have hGc : Continuous G := L.continuous.sub (continuous_if (p := fun p ↦ p ∈ U)
    (fun p hp ↦ absurd hp (show p ∉ frontier U by simp [hU.frontier_eq]))
    continuousOn_const continuousOn_const)
  have hwell : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      ∀ q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, e p = e q → G p = G q := by
    have key : ∀ v ∈ collarShell, G (φ₁ v) = G (φ₂ (sphereTurn v)) := fun v hv ↦ by
      have hw := sphereTurn_mem_collarShell hv
      have hv4 := mem_closedBall_zero_iff.2 hv.2.le
      have hw4 := mem_closedBall_zero_iff.2 hw.2.le
      simp only [hG]
      rw [if_pos (h₁ ⟨v, hv4, rfl⟩), if_neg (disjoint_left.1 h₂ ⟨_, hw4, rfl⟩), hL₁ v hv4,
        hL₂ _ hw4, max_eq_left hw.1.le, norm_sphereTurn,
        div_div_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)]
      ring
    intro p hp q hq hpq
    rcases h.eq_iff p hp q hq hpq with rfl | ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [rfl, key v hv, (key v hv).symm]
  choose p hpB hpe using fun z : M.Carrier ↦ h.exterior.image_compl.ge (mem_univ z)
  set H : M.Carrier → ℝ := fun z ↦ G (p z) with hH
  have hHe : ∀ q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, H (e q) = G q :=
    fun q hq ↦ hwell _ (hpB _) q hq (hpe _)
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun z ↦ by
    rw [← hpe z, ContinuousAt,
      ← map_nhds_of_isLocalDiffeomorphAt (h.exterior.isLocalDiffeomorphAt _ (hpB z)),
      tendsto_map'_iff, hHe _ (hpB z)]
    exact (hGc.tendsto _).congr' (Filter.mem_of_superset
      (h.exterior.isClosed.isOpen_compl.mem_nhds (hpB z)) fun q hq ↦ (hHe q hq).symm)
  have hexp : ∀ z, (F z : ℂ) = Complex.exp (2 * π * Complex.I * H z) := fun z ↦ by
    rw [← hpe z, hHe _ (hpB z), hF _ (hpB z)]
    simp only [hG]
    split_ifs
    · simp
    · push_cast
      rw [mul_sub, mul_one, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hHin : ∀ y, H (M.bordism.inFace y) = 0 := fun y ↦ by
    rw [← (h.exterior.inFace y).2, hHe _ (h.exterior.inFace y).1]
    simp [hG, hin y, (h.crossing_boundary hL₀).1 y]
  have hHout : ∀ y, H (M.bordism.outFace y) = if M'.bordism.outFace y ∈ U then 0 else -1 :=
    fun y ↦ by
      rw [← (h.exterior.outFace y).2, hHe _ (h.exterior.outFace y).1]
      simp only [hG, (h.crossing_boundary hL₀).2 y]
      split_ifs <;> simp
  refine congrArg (M.omega + ·) (sub_eq_zero.1 ?_)
  refine (map_sub (RelativeCohomologyOne.mk (X := M.Complement)
    (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (s := Subtype.val ⁻¹' M.basePoints)) _ _).symm.trans
      (RelativeCohomologyOne.mk_eq_zero.2 ?_)
  refine ⟨fun σ ↦ RelativeCohomologyOne.extendCochain (M.topFunction ϕ
      M.finite_basePoints) σ -
        CircleWinding.turnDegree (-β) (2 * π * Complex.I * H (σ (stdSimplex.vertex 0)).1),
    mem_relativeCochains.2 fun σ hσ ↦ ?_, ?_⟩
  · have hb : σ (stdSimplex.vertex 0) ∈ (Subtype.val ⁻¹' M.basePoints : Set M.Complement) :=
      hσ ⟨_, rfl⟩
    simp only [RelativeCohomologyOne.extendCochain, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      dif_pos hb]
    show M.topDegree _ (σ (stdSimplex.vertex 0)).1 - _ = 0
    rcases hb with ⟨y, -, hy⟩ | ⟨y, -, hy⟩
    · rw [← hy, topDegree_inFace, hHin]
      simp
    · rw [← hy, topDegree_outFace, hHout, hϕ]
      split_ifs
      · simp
      · rw [show (2 * π * Complex.I * ((-1 : ℝ) : ℂ) : ℂ) = ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) by
          push_cast; ring, CircleWinding.turnDegree_int_mul, neg_one_zsmul, QuotientAddGroup.mk_neg,
          neg_neg, sub_self]
  · refine (map_sub (singularCoboundary M.Complement _ 0)
      (RelativeCohomologyOne.extendCochain _) fun σ : SingularSimplex M.Complement 0 ↦
        CircleWinding.turnDegree (-β) (2 * π * Complex.I * H (σ (stdSimplex.vertex 0)).1)).trans
      (congrArg _ (funext fun σ ↦ ?_))
    have hb := logIncrement_eq (F.comp ⟨Subtype.val, continuous_subtype_val⟩) σ
      ⟨fun u ↦ 2 * π * Complex.I * H (σ u).1, by fun_prop⟩ (fun u ↦ (hexp (σ u).1).symm) 0 1
    show _ = CircleWinding.turnDegree (-β)
      (logIncrement (F.comp ⟨Subtype.val, continuous_subtype_val⟩) σ 0 1)
    rw [hb, map_sub]
    simp [singularCoboundary, SingularSimplex.face, Fin.sum_univ_two, stdSimplex.map_vertex,
      simplexVertex, sub_eq_add_neg]

end Canon.DecoratedCobordism

end
