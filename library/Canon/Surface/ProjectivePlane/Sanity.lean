/-
Tests for the notion of `Canon.Surface.ProjectivePlane`.
-/
import Canon.Surface.ProjectivePlane
import Canon.Manifold3.Incompressible
import Canon.Surface.Basic.Witnesses.ProjectivePlane
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FundamentalGroup.Torus
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Tests for the projective plane

The example is the orbit space of the unit sphere of `ℝ³` under the group `{1, -1}`; the
2-sphere, the closed disc, the circle, the torus, a point and the empty space are not projective
planes.  A projective plane is compact, path-connected and Hausdorff, its fundamental group has
two elements, it is not one of the orientable surfaces of finite type, and any two projective
planes are homeomorphic.  An incompressible surface in the sense of `Manifold3.IsIncompressible`
is not a projective plane.
-/

namespace Surface.ProjectivePlaneSanity

open Topology Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The example -/

/-- The orbit space of the unit sphere of `ℝ³` under the two element group `{1, -1}`, the unit
sphere of `ℝ`, acting by scalar multiplication. -/
abbrev Model : Type :=
  MulAction.orbitRel.Quotient (Metric.sphere (0 : ℝ) 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Two points of the sphere lie in one orbit exactly when they are equal or antipodal. -/
theorem model_mk_eq_iff (v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (Quotient.mk _ v : Model) = Quotient.mk _ w ↔ v = w ∨ v = -w := by
  rw [Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨c, rfl⟩
    rcases coe_unitSphere_real c with hc | hc
    · left
      apply Subtype.ext
      change (c : ℝ) • (w : EuclideanSpace ℝ (Fin 3)) = w
      rw [hc, one_smul]
    · right
      apply Subtype.ext
      change (c : ℝ) • (w : EuclideanSpace ℝ (Fin 3)) = -(w : EuclideanSpace ℝ (Fin 3))
      rw [hc, neg_one_smul]
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨⟨-1, by simp⟩, ?_⟩
      apply Subtype.ext
      change (-1 : ℝ) • (w : EuclideanSpace ℝ (Fin 3)) = -(w : EuclideanSpace ℝ (Fin 3))
      rw [neg_one_smul]

/-- The orbit space of the 2-sphere under the antipodal map is a projective plane. -/
theorem isProjectivePlane_model : IsProjectivePlane Model :=
  ⟨Quotient.mk _, isQuotientMap_quotient_mk', model_mk_eq_iff⟩

/-! ### Properties -/

/-- A projective plane is compact. -/
theorem compactSpace_of_isProjectivePlane (h : IsProjectivePlane X) : CompactSpace X := by
  obtain ⟨q, hq, -⟩ := h
  exact hq.surjective.compactSpace hq.continuous

/-- A projective plane is path-connected. -/
theorem pathConnectedSpace_of_isProjectivePlane (h : IsProjectivePlane X) :
    PathConnectedSpace X := by
  obtain ⟨q, hq, -⟩ := h
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact hq.surjective.pathConnectedSpace hq.continuous

/-- A projective plane is a Hausdorff space: the presenting map is open, and the pairs of points
with the same image form a closed subset of the product. -/
theorem t2Space_of_isProjectivePlane (h : IsProjectivePlane X) : T2Space X := by
  obtain ⟨q, hq, hfib⟩ := h
  have hopen : IsOpenMap q := by
    intro U hU
    rw [← hq.isOpen_preimage]
    have hpre : q ⁻¹' (q '' U) = U ∪ Neg.neg ⁻¹' U := by
      ext v
      constructor
      · rintro ⟨u, hu, huv⟩
        rcases (hfib u v).1 huv with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr (by simpa using hu)
      · rintro (hv | hv)
        · exact ⟨v, hv, rfl⟩
        · exact ⟨-v, hv, (hfib (-v) v).2 (Or.inr rfl)⟩
    rw [hpre]
    exact hU.union (hU.preimage continuous_neg)
  have hoq : IsOpenQuotientMap q := ⟨hq.surjective, hq.continuous, hopen⟩
  rw [t2Space_iff_of_isOpenQuotientMap hoq]
  have hset : {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | q p.1 = q p.2} =
      {p | p.1 = p.2} ∪ {p | p.1 = -p.2} := by
    ext p
    exact hfib p.1 p.2
  rw [hset]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (continuous_neg.comp continuous_snd))

/-- A projective plane is not simply connected. -/
theorem not_simplyConnectedSpace_of_isProjectivePlane (h : IsProjectivePlane X) :
    ¬ SimplyConnectedSpace X := by
  obtain ⟨q, hq, hfib⟩ := h
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact not_simplyConnectedSpace_of_antipodal hq
    (fun x y => by rw [hfib, eq_comm, eq_comm (a := x) (b := -y), neg_eq_iff_eq_neg])

/-- The fundamental group of a projective plane has two elements, at every base point. -/
theorem card_fundamentalGroup_of_isProjectivePlane (h : IsProjectivePlane X) (x : X) :
    Nat.card (FundamentalGroup X x) = 2 := by
  obtain ⟨q, hq, hfib⟩ := h
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨v, rfl⟩ := hq.surjective x
  have hcov := isQuotientCoveringMap_of_antipodal hq
    (fun x y => by rw [hfib, eq_comm, eq_comm (a := x) (b := -y), neg_eq_iff_eq_neg])
  have hcard : Nat.card (Metric.sphere (0 : ℝ) 1) = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨1, ⟨-1, by simp⟩, fun h => ?_, ?_⟩
    · have h1 : (1 : ℝ) = -1 := congrArg Subtype.val h
      norm_num at h1
    · refine Set.eq_univ_of_forall fun c => ?_
      rcases coe_unitSphere_real c with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  rw [Nat.card_congr (hcov.fundamentalGroupEquiv (x := q v) ⟨v, rfl⟩).toEquiv,
    Nat.card_congr MulOpposite.opEquiv.symm, hcard]

/-- A projective plane is not a connected orientable surface of genus `g` with `n` boundary
circles and `p` punctures, whatever `g`, `n` and `p`. -/
theorem not_isOfType_of_isProjectivePlane (h : IsProjectivePlane X) (g n p : ℕ) :
    ¬ IsOfType X g n p := by
  obtain ⟨q, hq, hfib⟩ := h
  refine not_isOfType_of_antipodal hq (fun x y => ?_) g n p
  rw [hfib, eq_comm, eq_comm (a := x) (b := -y), neg_eq_iff_eq_neg]

/-- A space homeomorphic to a projective plane is a projective plane. -/
theorem isProjectivePlane_of_homeomorph (e : X ≃ₜ Y) (h : IsProjectivePlane X) :
    IsProjectivePlane Y := by
  obtain ⟨q, hq, hfib⟩ := h
  exact ⟨e ∘ q, e.isQuotientMap.comp hq, fun v w => by
    rw [Function.comp_apply, Function.comp_apply, e.injective.eq_iff, hfib]⟩

/-- Any two projective planes are homeomorphic. -/
theorem nonempty_homeomorph_of_isProjectivePlane (hX : IsProjectivePlane X)
    (hY : IsProjectivePlane Y) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨p, hp, hpf⟩ := hX
  obtain ⟨q, hq, hqf⟩ := hY
  let p' : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X) := ⟨p, hp.continuous⟩
  let q' : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Y) := ⟨q, hq.continuous⟩
  have hp' : IsQuotientMap p' := hp
  have hq' : IsQuotientMap q' := hq
  have hker : Setoid.ker p' = Setoid.ker q' := by
    ext v w
    change p v = p w ↔ q v = q w
    rw [hpf, hqf]
  exact ⟨hp'.homeomorph.symm.trans (hker ▸ hq'.homeomorph)⟩

/-- A space is a projective plane exactly when it is homeomorphic to the orbit space of the
2-sphere under the antipodal map. -/
theorem isProjectivePlane_iff_nonempty_homeomorph_model :
    IsProjectivePlane X ↔ Nonempty (X ≃ₜ Model) :=
  ⟨fun h => nonempty_homeomorph_of_isProjectivePlane h isProjectivePlane_model,
    fun ⟨e⟩ => isProjectivePlane_of_homeomorph e.symm isProjectivePlane_model⟩

/-! ### Spaces that are not projective planes -/

/-- The 2-sphere is not a projective plane: it is simply connected. -/
theorem not_isProjectivePlane_sphere :
    ¬ IsProjectivePlane (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h =>
  not_simplyConnectedSpace_of_isProjectivePlane h
    (EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl)

/-- The closed disc is not a projective plane: it is contractible. -/
theorem not_isProjectivePlane_closedBall :
    ¬ IsProjectivePlane (Metric.closedBall (0 : ℂ) 1) := by
  intro h
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  exact not_simplyConnectedSpace_of_isProjectivePlane h inferInstance

/-- A one-point space is not a projective plane. -/
theorem not_isProjectivePlane_unit : ¬ IsProjectivePlane Unit := fun h =>
  not_simplyConnectedSpace_of_isProjectivePlane h inferInstance

/-- The torus is not a projective plane. -/
theorem not_isProjectivePlane_torus : ¬ IsProjectivePlane (Circle × Circle) :=
  not_exists_antipodal_quotient_prod_circle Circle

/-- The circle, which is the unit circle modulo its antipodal map, is not a projective plane. -/
theorem not_isProjectivePlane_circle : ¬ IsProjectivePlane Circle :=
  not_exists_antipodal_quotient_of_homeomorph_prod_circle (X := PUnit.{1})
    ⟨(Homeomorph.punitProd Circle).symm⟩

/-- The empty space is not a projective plane. -/
theorem not_isProjectivePlane_pempty : ¬ IsProjectivePlane PEmpty := by
  rintro ⟨q, -, -⟩
  exact (q ⟨EuclideanSpace.single 0 1, by simp⟩).elim

/-! ### Incompressible surfaces -/

/-- An incompressible surface is not a projective plane in the sense of this notion: every
subset that is a projective plane is excluded by `Manifold3.IsIncompressible`. -/
theorem not_isProjectivePlane_of_isIncompressible {M : Type*} [TopologicalSpace M] {S : Set M}
    (h : Manifold3.IsIncompressible S) : ¬ IsProjectivePlane S := by
  rintro ⟨q, hq, hfib⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hS : IsConnected S :=
    isConnected_iff_connectedSpace.2 (hq.surjective.connectedSpace hq.continuous)
  obtain ⟨x, hx⟩ := hS.nonempty
  have hc := h.2.2.2.2.2.2.1 x hx
  rw [hS.isPreconnected.connectedComponentIn hx] at hc
  exact hc ⟨q, hq, hfib⟩

end Surface.ProjectivePlaneSanity
