import Canon.Lemmas.Links2.VectorField.IndexManifold
import Canon.Published2.SingularHomology.WindingNumber.Sanity
import Canon.Published2.VectorField.Index

/-!
# Tests for the index of a vector field

* A vector field which is continuous near a point and has no other zeros there has exactly one index
  at this point. It is the degree of the field on the boundary of a small simplex.
* An invertible linear vector field has as index the sign of its determinant, and in the plane the
  field `zᵐ` has the index `m` at the origin.
* The index is zero where the field has no zero, and the zero field has no index.
* The index is invariant under homotopies without other zeros and under local diffeomorphisms.
-/

noncomputable section

namespace Published2.VectorField.IndexSanity

open AlgebraicTopology Module Topology Set
open Published2.SingularHomology
open scoped Manifold

variable {n : ℕ} {v u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {p : EuclideanSpace ℝ (Fin n)} {k : ℤ}

/-- A vector field which is continuous near a point and has no other zeros there has exactly one
index at this point. -/
theorem existsUnique_hasIndexAt (hv : ∀ᶠ q in 𝓝 p, ContinuousAt v q)
    (h0 : ∀ᶠ q in 𝓝[≠] p, v q ≠ 0) : ∃! k, HasIndexAt v p k := by
  obtain ⟨k, hk⟩ := exists_hasIndexAt hv h0
  exact ⟨k, hk, fun m hm => hm.unique hk⟩

/-- An invertible linear vector field has as index the sign of its determinant. -/
theorem hasIndexAt_linear (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : HasIndexAt (fun x => A (x - p)) p
      (SignType.sign (LinearMap.det
        (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨τ, hτ⟩ := exists_isPositiveSimplex
    (φ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (y := p) trivial
  let f : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => A (x - p), by fun_prop⟩
  obtain ⟨h, hk⟩ := hasIndexAt_iff_localDegree (v := fun x => A (x - p)) (w := f.comp τ) hτ
    (fun _ => rfl) fun s hs => sub_eq_zero.1 (A.map_eq_zero_iff.1 hs)
  obtain ⟨h1, h2⟩ := hτ.localDegree_single 1
  let A' : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ⟨f, A.toLinearEquiv, fun x y => by
      change A (y + x - p) = A y + A (x - p)
      rw [add_sub_assoc, map_add]⟩
  have h3 := localDegree_push (f := f) (p := p) (x := 0) (A := A')
    (A.injective.comp (sub_left_injective (b := p))) (Filter.Eventually.of_forall fun _ => rfl)
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero (by simp [f]) h1 (by
      rw [singularChainPush_single]
      exact h)
  rw [h2, mul_one] at h3
  refine (hk _).2 (Eq.trans ?_ h3)
  exact congrArg _ (Subtype.ext (singularChainPush_single n f (SingularSimplex.ofMap τ) 1).symm)

/-- The field `x - p` has the index one. -/
theorem hasIndexAt_sub (p : EuclideanSpace ℝ (Fin n)) : HasIndexAt (fun x => x - p) p 1 := by
  have h := hasIndexAt_linear (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) p
  have e : SignType.sign (LinearMap.det ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) = 1 :=
    (congrArg _ LinearMap.det_id).trans sign_one
  rwa [e] at h

/-- The field `p - x` has the index `(-1)ⁿ`. -/
theorem hasIndexAt_sub' (p : EuclideanSpace ℝ (Fin n)) :
    HasIndexAt (fun x => p - x) p ((-1) ^ n) := by
  have h := hasIndexAt_linear (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin n))) p
  have e : LinearMap.det ((ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = (-1) ^ n := by
    rw [show ((ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = (-1 : ℝ) • LinearMap.id from
      LinearMap.ext fun x => (neg_one_smul ℝ x).symm, LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace_fin, mul_one]
  rw [e, sign_pow] at h
  simpa using h

/-- The index is zero at a point where the field does not vanish. -/
theorem hasIndexAt_zero (hv : ∀ᶠ q in 𝓝 p, ContinuousAt v q) (h : v p ≠ 0) :
    HasIndexAt v p 0 := by
  obtain ⟨τ, hτ, hU⟩ := exists_isPositiveSimplex_mem
    (hv.and (hv.self_of_nhds.eventually_ne h))
  have hc : Continuous fun s => v (τ s) := continuous_iff_continuousAt.2 fun s =>
    (hU s).1.comp τ.continuous.continuousAt
  obtain ⟨hw, hk⟩ := hasIndexAt_iff_localDegree (v := v) (w := ⟨_, hc⟩) hτ (fun _ => rfl)
    fun s hs => absurd hs (hU s).2
  refine (hk 0).2 (LocalDegreeSanity.localDegree_eq_zero_of_mem _ ?_)
  exact single_mem_singularChainsIn_of_forall_mem _ (fun t => (hU t).2) 1

/-- In positive dimension a zero which is not isolated has no index. -/
theorem not_hasIndexAt_of_frequently (h : ∃ᶠ q in 𝓝[≠] p, v q = 0) : ¬HasIndexAt v p k := by
  intro hk
  obtain ⟨U, hU, -, h0⟩ := hk.exists_mem_nhds
  exact h (eventually_nhdsWithin_iff.2
    (Filter.mem_of_superset hU fun q hq hne hq0 => hne (h0 q hq hq0)))

/-- A map which preserves orientation at a point has there the local degree one. -/
theorem hasIndexAt_of_isOrientationPreservingAt (h : IsOrientationPreservingAt v p) :
    HasIndexAt (fun x => v x - v p) p 1 := by
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := h.exists_ball_homotopy
  refine (hasIndexAt_sub p).of_homotopy (K := fun z => K (1 - z.1, z.2)) (Metric.ball_mem_nhds p hε)
    (hK.comp (by fun_prop) fun z hz => ⟨⟨sub_nonneg.2 hz.1.2, sub_le_self _ hz.1.1⟩, hz.2⟩)
    (fun x hx => ?_) (fun x hx => ?_) fun t ht x hx h0 => ?_
  · simpa using (hK01 x hx).2
  · simpa using (hK01 x hx).1
  · exact (hK0 _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ x hx).1 h0

/-- The index is the degree of the vector field on the boundary of a small simplex. -/
theorem hasIndexAt_iff_mapDegree
    {v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {p : EuclideanSpace ℝ (Fin (n + 1))}
    {τ w : C(stdSimplex ℝ (Fin (n + 2)), EuclideanSpace ℝ (Fin (n + 1)))}
    (hτ : IsPositiveSimplex (OpenPartialHomeomorph.refl _) p τ) (hw : ∀ t, w t = v (τ t))
    (h0 : ∀ t, w t = 0 → τ t = p) :
    HasIndexAt v p k ↔ mapDegree w (singularChainBoundary _ (n + 1)
      (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1)) = k := by
  obtain ⟨h, hk⟩ := hasIndexAt_iff_localDegree hτ hw h0
  have e : singularChainPush (n + 1) w
      (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1) =
      Finsupp.single (SingularSimplex.ofMap w) 1 := singularChainPush_single _ _ _ _
  have h1 : singularChainPush (n + 1) w (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _))
    1) ∈ SingularHomology.relativeCycles ℤ {0}ᶜ (n + 1) := e ▸ h
  rw [hk, mapDegree_boundary w h1]
  exact Eq.congr_left (congrArg _ (Subtype.ext e.symm))

/-- The vector field `zᵐ` on the plane has the index `m` at the origin. -/
theorem hasIndexAt_pow (m : ℕ) :
    HasIndexAt (fun x => Complex.orthonormalBasisOneI.repr
      (Complex.orthonormalBasisOneI.repr.symm x ^ m)) 0 m := by
  obtain ⟨τ, hτ⟩ := exists_isPositiveSimplex
    (φ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) (y := 0) trivial
  rcases eq_or_ne m 0 with rfl | hm
  · refine hasIndexAt_zero (.of_forall fun q => by fun_prop) ?_
    simp
  let f : C(stdSimplex ℝ (Fin 3), ℂ) := ⟨fun s => Complex.orthonormalBasisOneI.repr.symm (τ s),
    by fun_prop⟩
  have hf : ∀ s, f s = 0 → τ s = 0 := fun s hs =>
    (map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.symm.injective).1 hs
  have hfτ : ContinuousMap.comp ⟨_, Complex.orthonormalBasisOneI.repr.continuous⟩ f = τ :=
    ContinuousMap.ext fun s => Complex.orthonormalBasisOneI.repr.apply_symm_apply (τ s)
  obtain ⟨c, hc⟩ : ∃ c : singularChain (stdSimplex ℝ (Fin 3)) 2,
    c = Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1 := ⟨_, rfl⟩
  have hz : singularChainBoundary _ 2 c ∈ singularChainsIn _ {s | f s ≠ 0} 1 := by
    have h := singularChainBoundary_single_mem (SingularSimplex.ofMap (ContinuousMap.id
      (stdSimplex ℝ (Fin 3)))) 1
    rw [← hc, SingularSimplex.toMap_ofMap] at h
    refine singularChainsIn_mono ?_ 1 h
    rintro _ ⟨s, hs, rfl⟩ h0
    exact apply_ne_of_isPositiveSimplex hτ hs (hf s h0)
  have h1 := WindingNumberSanity.mapDegree_pow f m hz
    (singularChainBoundary_singularChainBoundary _ c)
  have h2 := (hasIndexAt_iff_mapDegree (v := fun x => x - 0) (k := 1) hτ
    (fun s => (sub_zero _).symm) fun _ => id).1 (hasIndexAt_sub 0)
  rw [← hc] at h2
  rw [hfτ, h2, mul_one] at h1
  refine (hasIndexAt_iff_mapDegree (w := ContinuousMap.comp
    ⟨_, Complex.orthonormalBasisOneI.repr.continuous⟩ (f ^ m)) hτ (fun _ => rfl)
      fun s hs => ?_).2 ?_
  · refine hf s ((pow_eq_zero_iff hm).1 ?_)
    exact (map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.injective).1 hs
  · rw [← hc]
    exact h1

/-- On `ℝⁿ` the index is the one of the definition. -/
theorem index_of_hasIndexAt (h : HasIndexAt v p k) :
    index 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) v p = k :=
  index_eq h

/-- In positive dimension a zero which is not isolated has by convention the index zero. -/
theorem index_eq_zero_of_frequently (h : ∃ᶠ q in 𝓝[≠] p, v q = 0) :
    index 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) v p = 0 := by
  refine dif_neg ?_
  rintro ⟨k, hk⟩
  rw [mpullbackWithin_extChartAt_self] at hk
  exact not_hasIndexAt_of_frequently h hk

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- The index of a vector field on a manifold is invariant under diffeomorphisms. -/
theorem index_diffeomorph (f : M ≃ₘ^1⟮I, J⟯ N) (W : ∀ y : N, TangentSpace J y) (p : M) :
    index I (VectorField.mpullback I J f W) p = index J W (f p) :=
  index_mpullback (f.isLocalDiffeomorph p) one_ne_zero W

/-- A vector field without zeros near a point has there the index zero. -/
theorem index_eq_zero_of_ne {V : ∀ x : M, TangentSpace I x} {p : M} (h : V p ≠ 0)
    (hV : ∀ᶠ x in 𝓝 p, ContinuousAt (fun x => (⟨x, V x⟩ : TangentBundle I M)) x) :
    index I V p = 0 := by
  refine index_eq_of_hasIndexAt (hasIndexAt_zero (eventually_continuousAt_chart hV) fun h0 => h ?_)
  obtain ⟨A, hA⟩ := isInvertible_mfderivWithin_extChartAt_symm (mem_extChartAt_target (I := I) p)
  rw [VectorField.mpullbackWithin_apply, ← hA, ContinuousLinearMap.inverse_equiv] at h0
  have h1 := A.symm.map_eq_zero_iff.1 h0
  rwa [extChartAt_to_inv] at h1

end Published2.VectorField.IndexSanity

end
