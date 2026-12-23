import Canon.TangleGeneral.Values.Proofs.Hemispheres.Labels
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Compactness.Lindelof

/-!
# A good cover of the boundary sphere

The points of the boundary sphere with given signs at some coordinates, at least one, form an open
set; two such sets meet in one, and each of them is empty or contractible, as the part of the sphere
in a convex cone.  Over every point of the sphere some path of normal planes starts at the base
plane.

## Main definitions

* `TangleGeneral.Values.signPiece m s`: the points with the signs `s`.

## Main results

* `TangleGeneral.Values.exists_signPiece`, `signPiece_inf`: they cover and are closed under meets.
* `TangleGeneral.Values.signPiece_cases`: each is empty, or contractible with a label at the base.
-/

open Metric TopologicalSpace HigherTangle TangleGeneral.Labels

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- A nonempty set of signs of coordinates. -/
abbrev SignSet : Type :=
  {s : Finset (Fin (m + 1) × Bool) // s.Nonempty}

/-- The sign of a Boolean. -/
abbrev boolSign (b : Bool) : ℝ :=
  cond b 1 (-1)

/-- The convex cone of the vectors with given signs. -/
def signCone (s : SignSet m) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  ⋂ a ∈ s.1, {w | 0 < boolSign a.2 * w a.1}

/-- The cone is convex. -/
theorem convex_signCone (s : SignSet m) : Convex ℝ (signCone m s) :=
  convex_iInter₂ fun a _ => convex_halfSpace_gt
    (f := fun w : EuclideanSpace ℝ (Fin (m + 1)) => boolSign a.2 * w a.1)
    ⟨fun _ _ => mul_add _ _ _, fun t _ => mul_left_comm _ t _⟩ 0

/-- Its vectors are not zero. -/
theorem ne_zero_of_mem_signCone {s : SignSet m} {w : EuclideanSpace ℝ (Fin (m + 1))}
    (hw : w ∈ signCone m s) : w ≠ 0 := by
  obtain ⟨a, ha⟩ := s.2
  rintro rfl
  simpa using Set.mem_iInter₂.1 hw a ha

/-- **The points of the sphere with given signs.** -/
def signPiece (s : SignSet m) : Opens (RadiusSphere m) :=
  ⟨Subtype.val ⁻¹' signCone m s, (isOpen_biInter_finset fun a _ => isOpen_lt continuous_const
    (continuous_const.mul (EuclideanSpace.proj a.1).continuous)).preimage continuous_subtype_val⟩

/-- **They cover the sphere.** -/
theorem exists_signPiece (p : RadiusSphere m) : ∃ s, p ∈ signPiece m s := by
  obtain ⟨i, hi⟩ : ∃ i, p.1 i ≠ 0 := by
    by_contra h
    push Not at h
    exact ne_zero_of_mem_unit_sphere p (by ext i; exact h i)
  obtain ⟨b, hb⟩ : ∃ b, 0 < boolSign b * p.1 i :=
    hi.lt_or_gt.elim (fun h => ⟨false, by simpa using h⟩) fun h => ⟨true, by simpa using h⟩
  refine ⟨⟨{(i, b)}, Finset.singleton_nonempty _⟩, Set.mem_iInter₂.2 fun a ha => ?_⟩
  rw [Finset.mem_singleton.1 ha]
  exact hb

/-- **Two of them meet in one.** -/
theorem signPiece_inf (s t : SignSet m) : ∃ u, signPiece m s ⊓ signPiece m t = signPiece m u :=
  ⟨⟨s.1 ∪ t.1, s.2.inl⟩, Opens.ext (Set.ext fun p => by
    simp only [signPiece, signCone, Opens.coe_inf, Opens.coe_mk, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, Finset.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h a ha => ha.elim (h.1 a) (h.2 a),
      fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩⟩)⟩

/-- A nonempty one is contractible. -/
theorem contractibleSpace_signPiece {s : SignSet m}
    (h : (signPiece m s : Set (RadiusSphere m)).Nonempty) :
    ContractibleSpace (signPiece m s) := by
  have := (convex_signCone m s).contractibleSpace
    (h.image _ |>.mono (Set.image_preimage_subset _ _))
  have hpos : ∀ w : signCone m s, ‖w.1‖⁻¹ • w.1 ∈ signCone m s := fun w =>
    Set.mem_iInter₂.2 fun a ha => by
      have hw := Set.mem_iInter₂.1 w.2 a ha
      have hn := inv_pos.2 (norm_pos_iff.2 (ne_zero_of_mem_signCone m w.2))
      simpa [mul_left_comm] using mul_pos hn hw
  let ι : C(signPiece m s, signCone m s) :=
    ⟨fun p => ⟨p.1.1, p.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hsph : ∀ w : signCone m s,
      ‖w.1‖⁻¹ • w.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := fun w => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (ne_zero_of_mem_signCone m w.2))]
  have hcont : Continuous fun w : signCone m s => ‖w.1‖⁻¹ • w.1 :=
    (continuous_subtype_val.norm.inv₀ fun w =>
      norm_ne_zero_iff.2 (ne_zero_of_mem_signCone m w.2)).smul continuous_subtype_val
  let r : C(signCone m s, signPiece m s) :=
    ⟨fun w => ⟨⟨‖w.1‖⁻¹ • w.1, hsph w⟩, hpos w⟩, (hcont.subtype_mk hsph).subtype_mk hpos⟩
  rw [contractible_iff_id_nullhomotopic]
  have e : ContinuousMap.id (signPiece m s) = r.comp ((ContinuousMap.id _).comp ι) := by
    refine ContinuousMap.ext fun p => Subtype.ext (Subtype.ext ?_)
    simp [r, ι, norm_eq_of_mem_sphere]
  rw [e]
  exact ((id_nullhomotopic (signCone m s)).comp_left _).comp_right _

/-- **A path of normal planes from the base plane to each of them.** -/
theorem exists_label_at (p : RadiusSphere m) :
    ∃ z : PathSpace (spherePlane c m),
      pathStart (spherePlane c m) z = basePoint 0 (c + 1) m ∧ z.1.1 = p := by
  by_cases hp : p ∈ offPole m (centre m)
  · obtain ⟨k, hk₀, hk₁⟩ := exists_contraction_offPole m _ (mem_offPole_self m (centre m))
    let γ : C(unitInterval, RealGrassmannian (0 + (c + 1)) (SliceSpace c m)) :=
      (spherePlaneOn c m (offPole m (centre m))).comp
        (k.comp ⟨fun t => (t, ⟨p, hp⟩), Continuous.prodMk_left _⟩)
    have h₁ : γ 1 = spherePlane c m p := by
      simp only [γ, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hk₁]
    have h₀ : γ 0 = spherePlane c m (centre m) := by
      simp only [γ, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hk₀]
    exact ⟨⟨(p, γ), h₁⟩, h₀.trans (spherePlane_centre c m), rfl⟩
  · have h : spherePlane c m p = basePoint 0 (c + 1) m := eq_basePoint (by
      rw [toSubmodule_spherePlane, not_not.1 hp, map_neg, ← Set.neg_singleton,
        Submodule.span_neg, firstAxes_sup_centre])
    exact ⟨⟨(p, ContinuousMap.const _ (basePoint 0 (c + 1) m)), h.symm⟩, rfl, rfl⟩

/-- **Each piece is empty, or contractible with a label over the base plane.** -/
theorem signPiece_cases (s : SignSet m) :
    signPiece m s = ⊥ ∨ (ContractibleSpace (signPiece m s) ∧
      ∃ z : PathSpace (spherePlane c m),
        pathStart (spherePlane c m) z = basePoint 0 (c + 1) m ∧ z.1.1 ∈ signPiece m s) := by
  rcases (signPiece m s : Set (RadiusSphere m)).eq_empty_or_nonempty with h | h
  · exact Or.inl (Opens.ext h)
  · obtain ⟨p, hp⟩ := h
    obtain ⟨z, hz, rfl⟩ := exists_label_at c m p
    exact Or.inr ⟨contractibleSpace_signPiece m ⟨_, hp⟩, z, hz, hp⟩

end TangleGeneral.Values
