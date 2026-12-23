/-
Tests for outward vector fields on 3-manifolds with torus ends.
-/
import Canon.Lemmas.EulerStructure.OutwardOfMax
import Canon.Lemmas.Links3.Manifold3.OutwardLine
import Canon.Lemmas.Links3.Manifold3.SolidTorusField
import Canon.Lemmas.Links3.Manifold3.StraightField
import Canon.Lemmas.Manifold.TangentSection
import Canon.Published3.Manifold3.OutwardField

/-!
# Tests for outward vector fields on 3-manifolds with torus ends

* Where the ends are cut off far out, an outward field restricts to a relative vector field of
  Turaev; on a closed manifold the outward fields are the smooth vector fields without zeros.
* The open solid torus has an outward field.
* Every outward field is homologous to one that runs straight out of the ends.
* The negative of an outward field is not outward if there is an end.
-/

namespace Published3.TorusEndedManifold

open Set Filter Topology
open scoped Manifold ContDiff

universe u v

section General

variable {ι : Type v} {M : TorusEndedManifold.{u} ι} {v : ∀ x : M.carrier, TangentSpace (𝓡 3) x}

/-- Let `X` be the compact manifold that remains of `M` when the ends are cut off at a height `c`,
and `f` its inclusion.  If `c` is large, then an outward field restricts to a **relative vector
field** on `X`. -/
theorem exists_forall_isRelativeVectorField (h : M.IsOutwardField v) :
    ∃ C : ℝ, ∀ c, C ≤ c → ∀ (X : Type u) [TopologicalSpace X]
      [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) 1 X] (f : X → M.carrier),
      MDifferentiable (𝓡∂ 3) (𝓡 3) f → (∀ x i p, M.torusEnd i p = f x → p.2 ≤ c) →
      (∀ x ∈ (𝓡∂ 3).boundary X, ∃ i q, M.torusEnd i (q, c) = f x) →
      ∀ u : ∀ x : X, TangentSpace (𝓡∂ 3) x,
        Continuous (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) X)) →
        (∀ x, mfderiv (𝓡∂ 3) (𝓡 3) f x (u x) = v (f x)) →
          SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u := by
  obtain ⟨C, hC⟩ := eventually_atTop.1 h.eventually_torusEnd
  refine ⟨C, fun c hc X _ _ _ f hf hle hb u hu huv => ⟨hu, fun x hx0 => h.ne_zero (f x) ?_,
    fun x hx => ?_⟩⟩
  · rw [← huv, hx0, map_zero]
  obtain ⟨i, q, hq⟩ := hb x hx
  obtain ⟨w, hw, hw'⟩ := hC c hc i q
  have he := M.isLocalDiffeomorph_torusEnd i (q, c)
  let k : M.carrier → ℝ := fun y => (he.localInverse y).2
  have hk : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) k (M.torusEnd i (q, c)) _ :=
    (mdifferentiableAt_snd.comp _ (he.localInverse_mdifferentiableAt (by simp))).hasMFDerivAt
  have hk' : k ∘ M.torusEnd i =ᶠ[𝓝 (q, c)] Prod.snd :=
    he.localInverse_eventuallyEq_left.mono fun p hp => congrArg Prod.snd hp
  have h1 := hasMFDerivAt_unique
    (hk.comp (q, c) (he.mdifferentiableAt (by simp)).hasMFDerivAt)
    ((hasMFDerivAt_snd (q, c)).congr_of_eventuallyEq hk')
  rw [hq] at hk
  refine SmoothEulerStructure.isOutward_of_isLocalMax (hk.comp x (hf x).hasMFDerivAt) ?_ ?_
  · have h2 : k (f x) = c :=
      hq ▸ congrArg Prod.snd (he.localInverse_left_inv he.localInverse_mem_target)
    have h3 := (hf x).continuousAt.eventually
      (hq ▸ he.localInverse.open_source.eventually_mem he.localInverse_mem_source)
    filter_upwards [h3] with z hz
    exact (hle z i _ (he.localInverse_right_inv hz)).trans h2.ge
  · have h2 (y : M.carrier) (hy : M.torusEnd i (q, c) = y) :
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k y (v y) : ℝ) = w.2 := by
      subst hy
      rw [← hw']
      exact DFunLike.congr_fun h1 w
    have h3 : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (f x) (mfderiv (𝓡∂ 3) (𝓡 3) f x (u x)) : ℝ) = w.2 := by
      rw [huv]
      exact h2 _ hq
    exact hw.trans_eq h3.symm

/-- Every outward field is **homologous** to one that runs straight out of the ends. -/
theorem exists_homologous (h : M.IsOutwardField v) :
    ∃ v', M.IsOutwardField v' ∧ SmoothEulerStructure.Homologous (𝓡 3) v v' ∧
      ∃ c : ℝ, ∀ i q t, c ≤ t → v' (M.torusEnd i (q, t)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => M.torusEnd i (q, t)) t (1 : ℝ) := by
  obtain ⟨v', ⟨c, hc⟩, h1⟩ := exists_straight h
  have h2 : M.IsOutwardField v' := by simpa using h1 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨v', h2, fun x => ⟨fun t y => (1 - t) • v y + t • v' y, ?_,
    fun t ht y _ => ⟨(h1 t ht).ne_zero y, fun hy => ?_⟩, fun y _ => ⟨by simp, by simp⟩⟩,
    c, fun i q t ht => hc i (q, t) ht⟩
  · exact Manifold.continuousOn_tangent_smul_add_smul
      (h.contMDiff.continuous.comp continuous_snd).continuousOn
      (h2.contMDiff.continuous.comp continuous_snd).continuousOn
      (continuous_const.sub continuous_fst).continuousOn continuous_fst.continuousOn
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact hy.elim

/-- The negative of an outward field leads into the ends. -/
theorem not_isOutwardField_neg [Nonempty ι] (h : M.IsOutwardField v) :
    ¬ M.IsOutwardField fun x => -v x := by
  intro h'
  obtain ⟨t, ht, ht'⟩ := (h.eventually_torusEnd.and h'.eventually_torusEnd).exists
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨w, hw, h1⟩ := ht i 1
  obtain ⟨w', hw', h2⟩ := ht' i 1
  have h3 : w + w' = 0 := by
    refine ((M.isLocalDiffeomorph_torusEnd i _).mfderivToContinuousLinearEquiv
      (by simp)).injective (((map_add _ w w').trans ?_).trans (map_zero _).symm)
    exact (congrArg₂ (· + ·) h1 h2).trans (add_neg_cancel _)
  have h4 : w.2 + w'.2 = 0 := congrArg Prod.snd h3
  linarith

end General

/-- On a closed manifold there is no condition at infinity. -/
theorem isOutwardField_ofClosed_iff (N : Manifold.OrientedManifold.{u} (𝓡 3))
    [CompactSpace N.carrier] (v : ∀ x : N.carrier, TangentSpace (𝓡 3) x) :
    (ofClosed N).IsOutwardField v ↔
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) N.carrier)) ∧
        ∀ x, v x ≠ 0 :=
  ⟨fun h => ⟨h.contMDiff, h.ne_zero⟩, fun h => ⟨h.1, h.2, .of_forall fun _ i => i.elim⟩⟩

/-- **The open solid torus** has an outward vector field. -/
theorem exists_isOutwardField_solidTorus : ∃ v, greatCircleComplement.IsOutwardField v := by
  obtain ⟨v, h1, h2, h3⟩ := exists_field_greatCircleComplement
  exact ⟨v, isOutwardField_of_eq_line h1 h2 ⟨-1, fun _ => h3⟩⟩

end Published3.TorusEndedManifold
