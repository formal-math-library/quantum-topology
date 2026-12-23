import Canon.TangleGeneral.Labels.Proofs.Framed
import Canon.Lemmas.TangleGeneral.AddLinePlane
import Mathlib.Topology.Homotopy.Contractible

/-!
# Labels on the boundary sphere of a cap

The slices above a minimum of a tangle of dimension `m + 1` and codimension `c + 1` are round
spheres in the coordinates `c, …, c + m`.  The normal plane at a point of such a sphere is spanned
by the first `c` unit vectors and the radius.  Off one radius the labels form a contractible space,
over which this plane moves to the base plane, so tangles labelled by a sphere without a point are
framed tangles.

## Main definitions

* `TangleGeneral.Values.radiusEmbed`: the space of the sphere.
* `TangleGeneral.Values.spherePlane`: the normal planes of the sphere.
* `TangleGeneral.Values.sphereLabel`: the labels of the boundary sphere.
* `TangleGeneral.Values.offPole v`: the sphere without the point opposite to `v`.

## Main results

* `TangleGeneral.Values.spherePlane_centre`: the base plane at the first unit vector.
* `TangleGeneral.Values.nonempty_offPole_weakEquivalences`: tangles labelled off a pole are
  framed tangles.
-/

open CategoryTheory Opposite Simplicial Metric Module unitInterval HigherTangle

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Values

open Labels in
/-- **Contractible labels give framed tangles**: for a contraction of the labels and a path from
the plane of its centre to the base plane, two natural levelwise weak equivalences lead to a
common diagram, and a third leads from the last one to the framed tangles. -/
theorem exists_framed_weakEquivalences {r e n : ℕ} {X : Type} [TopologicalSpace X]
    (π : C(X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))) (x₀ : X)
    (k : C(I × X, X)) (hk₀ : ∀ x, k (0, x) = x₀) (hk₁ : ∀ x, k (1, x) = x) {x₁ : X}
    (hx₁ : π x₁ = basePoint r e n) :
    ∃ (H : C(I × X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))
      (h₀ : ∀ p, H (0, p) = π p)
      (h₁ : ∀ p, H (1, p) = ContinuousMap.const X (basePoint r e n) p),
      ∀ K,
        HigherCat.IsWeakEquivalence ((Labelled.map (a := pathStart π) (a' := pathStart H)
          (pathMap (endIncl₀ X) h₀) fun _ => rfl).app K) ∧
        HigherCat.IsWeakEquivalence ((Labelled.map
          (a := pathStart (ContinuousMap.const X (basePoint r e n))) (a' := pathStart H)
          (pathMap (endIncl₁ X) h₁) fun _ => rfl).app K) ∧
        HigherCat.IsWeakEquivalence ((Labelled.map
          (a := pathStart (ContinuousMap.const X (basePoint r e n)))
          (a' := pathStart (baseMap r e n))
          (pathMap (ContinuousMap.const _ PUnit.unit) fun _ => rfl) (fun _ => rfl) ≫
            toTang r e n).app K) := by
  obtain ⟨H, h₀, h₁⟩ := exists_contraction_to_basePoint π x₀ k hk₀ hk₁
    ⟨fun t => π (k (t, x₁)), by fun_prop⟩ (congrArg π (hk₀ _)) ((congrArg π (hk₁ _)).trans hx₁)
  exact ⟨H, h₀, h₁, fun K => ⟨isWeakEquivalence_cylinder_zero H h₀ K,
    isWeakEquivalence_cylinder_one H h₁ K,
    (isWeakEquivalence_collapse _ x₀ k hk₀ hk₁ K).comp (isWeakEquivalence_toTang r e n K)⟩⟩

variable (c m : ℕ)

/-- The Euclidean space of the slices. -/
abbrev SliceSpace : Type :=
  EuclideanSpace ℝ (Fin 0 ⊕ Fin ((c + 1) + m))

/-- The unit sphere of the last `m + 1` coordinates. -/
abbrev RadiusSphere : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

/-- The coordinate `c + i` of the space of the slices. -/
def radiusIndex (i : Fin (m + 1)) : Fin 0 ⊕ Fin ((c + 1) + m) :=
  Sum.inr ⟨c + i, by omega⟩

/-- Different coordinates of the sphere are different coordinates of the slices. -/
theorem radiusIndex_injective : Function.Injective (radiusIndex c m) := fun i l h =>
  Fin.ext (by simpa [radiusIndex] using h)

/-- The unit vectors of the coordinates of the sphere are orthonormal. -/
theorem orthonormal_radiusIndex :
    Orthonormal ℝ fun i =>
      EuclideanSpace.basisFun (Fin 0 ⊕ Fin ((c + 1) + m)) ℝ (radiusIndex c m i) :=
  (EuclideanSpace.basisFun _ ℝ).orthonormal.comp _ (radiusIndex_injective c m)

/-- **The space of the sphere**: the coordinates `c, …, c + m`. -/
def radiusEmbed : EuclideanSpace ℝ (Fin (m + 1)) →ₗᵢ[ℝ] SliceSpace c m :=
  ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.constr ℝ fun i =>
      EuclideanSpace.basisFun (Fin 0 ⊕ Fin ((c + 1) + m)) ℝ
        (radiusIndex c m i)).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis)
    (by simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.orthonormal]) (by
      convert orthonormal_radiusIndex c m using 1
      funext i
      exact Basis.constr_basis _ _ _ i)

/-- The unit vectors of the sphere are those of its coordinates. -/
theorem radiusEmbed_single (i : Fin (m + 1)) :
    radiusEmbed c m (EuclideanSpace.single i 1) = EuclideanSpace.single (radiusIndex c m i) 1 := by
  rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply]
  change (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.constr ℝ
    (fun i => EuclideanSpace.basisFun (Fin 0 ⊕ Fin ((c + 1) + m)) ℝ (radiusIndex c m i))
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) = _
  rw [← OrthonormalBasis.coe_toBasis (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)]
  exact Basis.constr_basis _ _ _ i

/-- The coordinates of a point of the space of the sphere. -/
theorem radiusEmbed_radiusIndex (v : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    radiusEmbed c m v (radiusIndex c m i) = v i := by
  have h := (radiusEmbed c m).inner_map_map (EuclideanSpace.single i 1) v
  simpa [radiusEmbed_single, EuclideanSpace.inner_single_left] using h

/-- The other coordinates vanish. -/
theorem radiusEmbed_of_lt (v : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin ((c + 1) + m))
    (hj : (j : ℕ) < c) : radiusEmbed c m v (Sum.inr j) = 0 := by
  have : (radiusEmbed c m).toLinearMap = ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.smulRight
      (EuclideanSpace.single (radiusIndex c m i) (1 : ℝ)) :=
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.ext fun l => by
      simp [radiusEmbed_single]
  rw [← LinearIsometry.coe_toLinearMap, this]
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [radiusIndex, Fin.ext_iff]
  omega

/-- The first unit vector of the sphere. -/
def centre : RadiusSphere m :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The coordinates before those of the sphere. -/
def firstAxes : Submodule ℝ (SliceSpace c m) where
  carrier := {w | ∀ i, w (radiusIndex c m i) = 0}
  add_mem' h h' i := by simp [h i, h' i]
  zero_mem' i := rfl
  smul_mem' a _ h i := by simp [h i]

/-- They are orthogonal to the space of the sphere. -/
theorem radiusEmbed_mem_orthogonal (v : EuclideanSpace ℝ (Fin (m + 1))) :
    radiusEmbed c m v ∈ (firstAxes c m)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases x with i | j
  · exact i.elim0
  · by_cases hj : (j : ℕ) < c
    · simp [radiusEmbed_of_lt c m v j hj]
    · have h := hw ⟨(j : ℕ) - c, by omega⟩
      rw [radiusIndex, show (⟨c + ((j : ℕ) - c), _⟩ : Fin ((c + 1) + m)) = j from
        Fin.ext (show c + ((j : ℕ) - c) = (j : ℕ) by omega)] at h
      simp [h]

/-- A point of the sphere gives a nonzero vector orthogonal to the first coordinates. -/
theorem radiusEmbed_mem (p : RadiusSphere m) :
    radiusEmbed c m p.1 ∈ (firstAxes c m)ᗮ ∧ radiusEmbed c m p.1 ≠ 0 := by
  refine ⟨radiusEmbed_mem_orthogonal c m p.1, fun h => ?_⟩
  have := congrArg norm h
  rw [(radiusEmbed c m).norm_map, norm_eq_of_mem_sphere, norm_zero] at this
  exact one_ne_zero this

/-- With the first unit vector of the sphere they span the base plane. -/
theorem firstAxes_sup_centre :
    firstAxes c m ⊔ ℝ ∙ radiusEmbed c m (centre m).1 = basePlane 0 (c + 1) m := by
  have key : ∀ i : Fin (m + 1), i ≠ 0 → ∃ j : Fin m,
      radiusIndex c m i = Sum.inr (Fin.natAdd (c + 1) j) := fun i hi =>
    ⟨⟨i - 1, by omega⟩, congrArg Sum.inr (Fin.ext (by
      have := Fin.val_ne_of_ne hi
      simp only [Fin.val_zero] at this
      simp
      omega))⟩
  apply le_antisymm
  · refine sup_le (fun w hw j => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 fun j => ?_)
    · have := hw j.succ
      rwa [radiusIndex, show (⟨c + (j.succ : ℕ), _⟩ : Fin ((c + 1) + m)) = Fin.natAdd (c + 1) j
        from Fin.ext (by simp; omega)] at this
    · simp [centre, radiusEmbed_single, radiusIndex, Fin.ext_iff]
      omega
  · intro w hw
    refine Submodule.mem_sup.2 ⟨w - w (radiusIndex c m 0) • radiusEmbed c m (centre m).1,
      fun i => ?_, _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      sub_add_cancel _ _⟩
    rcases eq_or_ne i 0 with rfl | hi
    · simp [centre, radiusEmbed_single]
    · obtain ⟨j, hj⟩ := key i hi
      have h0 : w (radiusIndex c m i) = 0 := hj ▸ hw j
      simp [centre, radiusEmbed_single, h0, (radiusIndex_injective c m).ne hi]

/-- There are `c` of them. -/
theorem finrank_firstAxes : finrank ℝ (firstAxes c m) + 1 = 0 + (c + 1) := by
  rw [← Submodule.finrank_sup_span_singleton (p := firstAxes c m) fun h =>
      (radiusEmbed_mem c m (centre m)).2
        (inner_self_eq_zero.1 ((radiusEmbed_mem c m (centre m)).1 _ h)),
    firstAxes_sup_centre, finrank_basePlane]

/-- **The normal plane at a point of the sphere**: the first coordinates and the radius. -/
def spherePlane : C(RadiusSphere m, RealGrassmannian (0 + (c + 1)) (SliceSpace c m)) where
  toFun p := addLinePlane (finrank_firstAxes c m) ⟨_, radiusEmbed_mem c m p⟩
  continuous_toFun := (continuous_addLinePlane (finrank_firstAxes c m)).comp
    (((radiusEmbed c m).continuous.comp continuous_subtype_val).subtype_mk _)

/-- Its plane. -/
theorem toSubmodule_spherePlane (p : RadiusSphere m) :
    (spherePlane c m p).toSubmodule = firstAxes c m ⊔ ℝ ∙ radiusEmbed c m p.1 :=
  toSubmodule_addLinePlane (finrank_firstAxes c m) _

/-- At the first unit vector it is the base plane. -/
theorem spherePlane_centre : spherePlane c m (centre m) = basePoint 0 (c + 1) m :=
  Labels.eq_basePoint ((toSubmodule_spherePlane c m _).trans (firstAxes_sup_centre c m))

/-- The plane on a part of the sphere. -/
abbrev spherePlaneOn (U : Set (RadiusSphere m)) :
    C(U, RealGrassmannian (0 + (c + 1)) (SliceSpace c m)) :=
  (spherePlane c m).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- **The labels of the boundary sphere**: a direction with the constant path at its plane. -/
def sphereLabel : C(RadiusSphere m, Labels.PathSpace (spherePlane c m)) where
  toFun p := ⟨(p, ContinuousMap.const I (spherePlane c m p)), rfl⟩
  continuous_toFun := (continuous_id.prodMk
    (ContinuousMap.continuous_const'.comp (spherePlane c m).continuous)).subtype_mk _

/-- They lie over the normal planes. -/
@[simp]
theorem pathStart_sphereLabel (p : RadiusSphere m) :
    Labels.pathStart (spherePlane c m) (sphereLabel c m p) = spherePlane c m p :=
  rfl

/-- **The sphere without the point opposite to `v`.** -/
def offPole (v : RadiusSphere m) : Set (RadiusSphere m) :=
  {p | p.1 ≠ -v.1}

/-- The segment from `v` to a point that is not opposite to it avoids the centre. -/
theorem segment_ne_zero {v : RadiusSphere m} (p : offPole m v) (t : I) :
    (1 - (t : ℝ)) • v.1 + (t : ℝ) • p.1.1 ≠ 0 := fun h => by
  have e := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
    mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2),
    abs_of_nonneg t.2.1] at e
  have ht : (1 - (t : ℝ)) = t := e
  rw [ht, ← smul_add, smul_eq_zero] at h
  rcases h with h | h
  · linarith
  · exact p.2 (eq_neg_of_add_eq_zero_right h)

/-- **The sphere without a point contracts** along the great arcs from the opposite one. -/
theorem exists_contraction_offPole (v : RadiusSphere m) (hv : v ∈ offPole m v) :
    ∃ K : C(I × offPole m v, offPole m v), (∀ p, K (0, p) = ⟨v, hv⟩) ∧ ∀ p, K (1, p) = p := by
  let w : I × offPole m v → EuclideanSpace ℝ (Fin (m + 1)) := fun q =>
    (1 - (q.1 : ℝ)) • v.1 + (q.1 : ℝ) • q.2.1.1
  have hw : ∀ q, w q ≠ 0 := fun q => segment_ne_zero m q.2 q.1
  have hu : ∀ q, ‖w q‖⁻¹ • w q ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := fun q => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw q))]
  have hoff : ∀ q, (⟨_, hu q⟩ : RadiusSphere m) ∈ offPole m v := fun q h => by
    obtain ⟨h0, h1⟩ := q.1.2
    have hq : w q = -(‖w q‖ • v.1) := by
      rw [← smul_neg, ← h, smul_inv_smul₀ (norm_ne_zero_iff.2 (hw q))]
    have hsum : (q.1 : ℝ) • q.2.1.1 = -((1 - (q.1 : ℝ) + ‖w q‖) • v.1) := by
      rw [add_smul, neg_add, ← hq]
      simp only [w]
      abel
    have hn := congrArg norm hsum
    rw [norm_neg, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
      abs_of_nonneg (add_nonneg (sub_nonneg.2 h1) (norm_nonneg _))] at hn
    rw [← hn] at hsum
    rcases eq_or_lt_of_le h0 with ht | ht
    · rw [← ht] at hn
      linarith [norm_nonneg (w q)]
    · exact q.2.2 (smul_right_injective _ ht.ne' (hsum.trans (smul_neg _ _).symm))
  have hcont : Continuous w := ((continuous_const.sub (continuous_subtype_val.comp
    continuous_fst)).smul continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  refine ⟨⟨fun q => ⟨⟨_, hu q⟩, hoff q⟩, ((((hcont.norm.inv₀ fun q =>
    norm_ne_zero_iff.2 (hw q)).smul hcont).subtype_mk _).subtype_mk _)⟩, fun p => ?_, fun p => ?_⟩
  · refine Subtype.ext (Subtype.ext ?_)
    simp [w, norm_eq_of_mem_sphere]
  · refine Subtype.ext (Subtype.ext ?_)
    simp [w, norm_eq_of_mem_sphere]

/-- A point is not its own opposite. -/
theorem mem_offPole_self (v : RadiusSphere m) : v ∈ offPole m v := fun h => by
  have h2 : (2 : ℝ) • v.1 = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact ne_zero_of_mem_unit_sphere v (smul_eq_zero.1 h2 |>.resolve_left two_ne_zero)

open Labels in
/-- **Tangles labelled by the sphere without a pole are framed tangles**, when the centre is not
that pole: two natural levelwise weak equivalences lead to a common diagram, and a third leads
from the last one to the framed tangles. -/
theorem nonempty_offPole_weakEquivalences (v : RadiusSphere m) (hv : centre m ∈ offPole m v) :
    ∃ (H : C(I × offPole m v, RealGrassmannian (0 + (c + 1)) (SliceSpace c m)))
      (h₀ : ∀ p, H (0, p) = spherePlaneOn c m (offPole m v) p)
      (h₁ : ∀ p, H (1, p) = ContinuousMap.const _ (basePoint 0 (c + 1) m) p),
      ∀ K,
        HigherCat.IsWeakEquivalence ((Labelled.map
          (a := pathStart (spherePlaneOn c m (offPole m v))) (a' := pathStart H)
          (pathMap (endIncl₀ _) h₀) fun _ => rfl).app K) ∧
        HigherCat.IsWeakEquivalence ((Labelled.map
          (a := pathStart (ContinuousMap.const (offPole m v) (basePoint 0 (c + 1) m)))
          (a' := pathStart H) (pathMap (endIncl₁ _) h₁) fun _ => rfl).app K) ∧
        HigherCat.IsWeakEquivalence ((Labelled.map
          (a := pathStart (ContinuousMap.const (offPole m v) (basePoint 0 (c + 1) m)))
          (a' := pathStart (baseMap 0 (c + 1) m))
          (pathMap (ContinuousMap.const _ PUnit.unit) fun _ => rfl) (fun _ => rfl) ≫
            toTang 0 (c + 1) m).app K) := by
  obtain ⟨k, hk₀, hk₁⟩ := exists_contraction_offPole m v (mem_offPole_self m v)
  exact exists_framed_weakEquivalences _ ⟨v, mem_offPole_self m v⟩ k hk₀ hk₁
    (x₁ := ⟨centre m, hv⟩) (spherePlane_centre c m)

end TangleGeneral.Values
