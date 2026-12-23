/-
Tests for hypersurfaces oriented by the outward normal.
-/
import Canon.Lemmas.Links2.LevelSurface.SphereNormal
import Canon.Published2.LevelSurface.Outward

/-!
# Tests for hypersurfaces oriented by the outward normal

* Example: the unit sphere of `ℝⁿ⁺¹` with its standard orientation, for the function `‖y‖²`.
* Non-examples: the sphere with the reversed orientation; a constant function.
* Properties: the hypersurface is tangent to the level set; its orientation at the point is
  determined; for a surface in a 3-manifold the normal may come last.
-/

namespace Published2.LevelSurface.OutwardSanity

open Function Module
open scoped Manifold

section General

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J 1 M]
  {oS oS' : Manifold.Orientation I S} {oM : Manifold.Orientation J M} {f : S → M} {g : M → ℝ}
  {x : S}

/-- Property.  The hypersurface is tangent to the level set of the function. -/
theorem mvfderiv_mfderiv_eq_zero [FiniteDimensional ℝ E] (h : IsOutward oS oM f g x)
    (v : TangentSpace I x) : mvfderiv J g (f x) (mfderiv I J f x v) = 0 := by
  obtain ⟨hf, hg, hd, hor⟩ := h
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
  have hb : LinearIndependent ℝ fun i => mfderiv I J f x (b i) :=
    b.linearIndependent.map' (mfderiv I J f x).toLinearMap (LinearMap.ker_eq_bot.2 hf)
  have h0 := eq_zero_of_forall_basis (V := TangentSpace J (f x)) hd hb
    (φ := (mvfderiv J g (f x)).toLinearMap) (hor b)
  have h1 : (mvfderiv J g (f x)).toLinearMap ∘ₗ (mfderiv I J f x).toLinearMap = 0 := b.ext h0
  exact LinearMap.congr_fun h1 v

/-- Property.  The orientation of the hypersurface at the point is determined by the function. -/
theorem toFun_eq [FiniteDimensional ℝ E] (h : IsOutward oS oM f g x)
    (h' : IsOutward oS' oM f g x) : oS.toFun x = oS'.toFun x := by
  have ht := mvfderiv_mfderiv_eq_zero h
  obtain ⟨hf, hg, hd, hor⟩ := h
  obtain ⟨-, -, _, hor'⟩ := h'
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
  have hb : LinearIndependent ℝ fun i => mfderiv I J f x (b i) :=
    b.linearIndependent.map' (mfderiv I J f x).toLinearMap (LinearMap.ker_eq_bot.2 hf)
  obtain ⟨c, hc0, hc⟩ := exists_basis_cons_pos (V := TangentSpace J (f x)) hd hb
    (φ := (mvfderiv J g (f x)).toLinearMap)
    (fun h0 => hg (ContinuousLinearMap.coe_injective h0)) fun i => ht (b i)
  have h1 := (hor b c hc0 hc).trans (hor' b c hc0 hc).symm
  by_cases hb : b.orientation = oS.toFun x
  · rw [← hb, h1.1 hb]
  · have hb' := mt h1.2 hb
    rw [(b.orientation_ne_iff_eq_neg _).1 (Ne.symm hb),
      (b.orientation_ne_iff_eq_neg _).1 (Ne.symm hb')]

/-- Non-example.  With the reversed orientation the hypersurface is not oriented by the outward
normal. -/
theorem not_isOutward_neg [FiniteDimensional ℝ E] (h : IsOutward oS oM f g x) :
    ¬ IsOutward (-oS) oM f g x :=
  fun h' => Module.Ray.ne_neg_self (oS.toFun x) (toFun_eq h h')

/-- Non-example.  A constant function has no regular level set. -/
theorem not_isOutward_const (a : ℝ) : ¬ IsOutward oS oM f (fun _ => a) x :=
  fun h => h.2.1 (mvfderiv_const a)

/-- Property.  For a surface in a 3-manifold the outward normal may also be put last. -/
theorem orientation_eq_iff_normal_last (h : IsOutward oS oM f g x) (h2 : finrank ℝ E = 2)
    (h3 : finrank ℝ E' = 3) (b : Basis (Fin 2) ℝ (TangentSpace I x))
    (c : Basis (Fin 3) ℝ (TangentSpace J (f x))) (h0 : c 0 = mfderiv I J f x (b 0))
    (h1 : c 1 = mfderiv I J f x (b 1)) (hν : 0 < mvfderiv J g (f x) (c 2)) :
    (b.reindex (finCongr h2.symm)).orientation = oS.toFun x ↔
      (c.reindex (finCongr h3.symm)).orientation = oM.toFun (f x) := by
  obtain ⟨-, -, hd, hor⟩ := h
  have key := hor (b.reindex (finCongr h2.symm))
    ((c.reindex (finRotate 3)).reindex (finCongr h3.symm))
  have hrot : (c.reindex (finRotate 3)).orientation = c.orientation := by
    have hs : Equiv.Perm.sign (finRotate 3).symm = 1 := by decide
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_reindex, c.det.map_perm, c.det_self,
      hs, one_smul]
    exact one_pos
  rw [Basis.orientation_reindex, Basis.orientation_reindex, hrot, ← Basis.orientation_reindex,
    ← Basis.orientation_reindex] at key
  have hc (k) : (c.reindex (finRotate 3)).reindex (finCongr h3.symm) k =
      c ((finRotate 3).symm (finCongr h3 k)) := by
    rw [Basis.reindex_apply, Basis.reindex_apply]
    rfl
  have hr {k l : Fin 3} (hkl : k = finRotate 3 l) : (finRotate 3).symm k = l :=
    (Equiv.symm_apply_eq _).2 hkl
  refine key ?_ fun i => ?_
  · have h0' : (finRotate 3).symm (finCongr h3 (Fin.cast hd 0)) = 2 := hr rfl
    rw [hc, h0']
    exact hν
  · obtain ⟨k, rfl⟩ := (finCongr h2.symm).surjective i
    rw [hc, Basis.reindex_apply, finCongr_symm, finCongr_apply, Fin.cast_cast]
    fin_cases k
    · exact (congrArg c (hr (l := 0) rfl)).trans h0
    · exact (congrArg c (hr (l := 1) rfl)).trans h1

end General

section Sphere

variable {n : ℕ} (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Example.  The unit sphere of `ℝⁿ⁺¹` with its standard orientation is oriented by the outward
normal at every point, for the function `‖y‖²`. -/
theorem isOutward_sphere : IsOutward (Manifold.sphereOrientation n)
    (Manifold.Orientation.euclidean (n + 1)) Subtype.val
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) => ‖y‖ ^ 2) x := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨injective_mvfderiv_subtypeVal_sphere x, fun h => ?_, by simp, fun b c hc0 hc =>
    orientation_eq_sphereOrientation_iff x (by simp) b c
      (pos_of_mul_pos_right (hc0.trans_eq (mvfderiv_norm_sq_apply _ _)) zero_le_two) hc⟩
  have h1 : (0 : ℝ) = 2 * inner ℝ x.1 x.1 :=
    (DFunLike.congr_fun h x.1).symm.trans (mvfderiv_norm_sq_apply _ _)
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2] at h1
  norm_num at h1

end Sphere

end Published2.LevelSurface.OutwardSanity
