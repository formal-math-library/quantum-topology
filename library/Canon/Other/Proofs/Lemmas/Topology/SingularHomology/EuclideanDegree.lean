import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator

/-!
# The local degree of a chain of Euclidean space at a point

The boundary of a cycle of the dimension modulo the chains missing a point has a degree on the
sphere about the point. It vanishes exactly on the chains null away from the point, is constant
on a convex set that the boundary misses, and is kept by injective maps preserving orientation.
-/

noncomputable section

open Metric Set Module Filter
open scoped Topology

namespace Canon

variable {m : ℕ}

/-- The identification of the top homology of the unit sphere with the integers. -/
def sphereIndex (m : ℕ) :
    ReducedHomology (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) m ≃+ ℤ :=
  Classical.choice (reducedHomology_sphere m (EuclideanSpace ℝ (Fin (m + 1)))
    finrank_euclideanSpace_fin).1

/-- The direction from a point, on the space without it. -/
def directionFrom (a : EuclideanSpace ℝ (Fin (m + 1))) :
    C(↥({a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  (unitSphereRetraction _).comp ⟨fun y ↦ ⟨(y : EuclideanSpace ℝ (Fin (m + 1))) - a,
    sub_ne_zero.2 y.2⟩, (continuous_subtype_val.sub continuous_const).subtype_mk _⟩

/-- The direction from a point inverts the inclusion of the sphere about it. -/
theorem directionFrom_comp_puncturedSphereMap (a : EuclideanSpace ℝ (Fin (m + 1))) :
    (directionFrom a).comp (puncturedSphereMap a) = ContinuousMap.id _ :=
  ContinuousMap.ext fun u ↦ Subtype.ext (by
    simp [directionFrom, puncturedSphereMap, mem_sphere_zero_iff_norm.1 u.2])

variable {a b : EuclideanSpace ℝ (Fin (m + 1))}
  {z z' : singularChains (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)}

/-- The boundary of a cycle away from a point, restricted to the space without the point, is a
reduced cycle. -/
theorem chainRestriction_boundary_mem (hz : IsCycleAway {a} z) :
    chainRestriction ({a}ᶜ : Set _) m (singularBoundary _ m z) ∈
      reducedCycles ↥({a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) m :=
  mem_reducedCycles_of_pushChain (by
    rw [pushChain_chainRestriction (isCycleAway_succ.1 hz)]
    exact singularBoundary_mem_reducedCycles z)

/-- The cycles modulo the chains missing a point, as a group. -/
def cyclesAwayPoint (a : EuclideanSpace ℝ (Fin (m + 1))) :
    AddSubgroup (singularChains (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :=
  (chainsWithin ({a}ᶜ : Set _) m).comap (singularBoundary _ m)

/-- The degree at `a`, as a homomorphism on the cycles modulo the chains missing `a`. -/
def degreeHom (a : EuclideanSpace ℝ (Fin (m + 1))) : cyclesAwayPoint a →+ ℤ :=
  (sphereIndex m).toAddMonoidHom.comp ((reducedMap (directionFrom a) m).comp (reducedClass.comp
    ((((chainRestriction _ m).comp (singularBoundary _ m)).comp
      (cyclesAwayPoint a).subtype).codRestrict _
        fun z ↦ chainRestriction_boundary_mem (isCycleAway_succ.2 z.2))))

open Classical in
/-- The degree at `a` of a cycle modulo the chains missing `a`, and zero for other chains. -/
def degreeAt (a : EuclideanSpace ℝ (Fin (m + 1)))
    (z : singularChains (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) : ℤ :=
  if hz : IsCycleAway {a} z then degreeHom a ⟨z, isCycleAway_succ.1 hz⟩ else 0

/-- The degree is computed by any chain of the punctured space that maps to the boundary. -/
theorem degreeAt_eq (hz : IsCycleAway {a} z)
    {y : singularChains ↥({a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) m}
    (hy : pushChain (subtypeInclusion _) m y = singularBoundary _ m z)
    (hyc : y ∈ reducedCycles ↥({a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) m) :
    degreeAt a z = sphereIndex m (reducedMap (directionFrom a) m (reducedClass ⟨y, hyc⟩)) := by
  rw [degreeAt, dif_pos hz]
  refine congrArg (fun c ↦ sphereIndex m (reducedMap (directionFrom a) m (reducedClass c)))
    (Subtype.ext ?_)
  show chainRestriction _ m (singularBoundary _ m z) = y
  rw [← hy, chainRestriction_pushChain]

/-- The degree is additive. -/
theorem degreeAt_add (hz : IsCycleAway {a} z) (hz' : IsCycleAway {a} z') :
    degreeAt a (z + z') = degreeAt a z + degreeAt a z' := by
  have hs : IsCycleAway {a} (z + z') := by
    rw [IsCycleAway, map_add]
    exact add_mem hz hz'
  rw [degreeAt, dif_pos hs, degreeAt, dif_pos hz, degreeAt, dif_pos hz']
  exact (degreeHom a).map_add ⟨z, isCycleAway_succ.1 hz⟩ ⟨z', isCycleAway_succ.1 hz'⟩

/-- The degree is compatible with multiples. -/
theorem degreeAt_zsmul (hz : IsCycleAway {a} z) (k : ℤ) :
    degreeAt a (k • z) = k * degreeAt a z := by
  have e : (⟨k • z, isCycleAway_succ.1 (hz.zsmul k)⟩ : cyclesAwayPoint a) =
      k • ⟨z, isCycleAway_succ.1 hz⟩ :=
    Subtype.ext (AddSubgroupClass.coe_zsmul (⟨z, isCycleAway_succ.1 hz⟩ : cyclesAwayPoint a) k).symm
  rw [degreeAt, dif_pos (hz.zsmul k), degreeAt, dif_pos hz, e, map_zsmul, smul_eq_mul]

/-- A chain null away from the point has degree zero. -/
theorem degreeAt_eq_zero_of_isNullAway (h : IsNullAway {a} z) : degreeAt a z = 0 := by
  by_cases hz : IsCycleAway {a} z
  · obtain ⟨w, hw⟩ := h
    have hv : pushChain (subtypeInclusion _) m
        (singularBoundary ↥({a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) m
          (chainRestriction _ (m + 1) (z - singularBoundary _ (m + 1) w))) =
        singularBoundary _ m z := by
      rw [pushChain_singularBoundary, pushChain_chainRestriction hw, map_sub,
        singularBoundary_boundary, sub_zero]
    rw [degreeAt_eq hz hv (singularBoundary_mem_reducedCycles _),
      reducedClass_eq_zero.2 ⟨_, rfl⟩, map_zero, map_zero]
  · rw [degreeAt, dif_neg hz]

/-- A cycle away from the point with degree zero is null away from it. -/
theorem isNullAway_of_degreeAt_eq_zero (hz : IsCycleAway {a} z) (h : degreeAt a z = 0) :
    IsNullAway {a} z := by
  rw [degreeAt_eq hz (pushChain_chainRestriction (isCycleAway_succ.1 hz))
    (chainRestriction_boundary_mem hz), map_eq_zero_iff _ (sphereIndex m).injective] at h
  obtain ⟨u, hu⟩ := surjective_reducedMap_puncturedSphereMap a m
    (reducedClass ⟨_, chainRestriction_boundary_mem hz⟩)
  have hu0 : u = 0 := by
    rw [← hu, ← reducedMap_comp, directionFrom_comp_puncturedSphereMap, reducedMap_id] at h
    exact h
  rw [hu0, map_zero, eq_comm, reducedClass_eq_zero] at hu
  obtain ⟨w, hw⟩ := hu
  have hw' : singularBoundary _ m w = chainRestriction _ m (singularBoundary _ m z) := hw
  obtain ⟨c, hc⟩ := exists_boundary_eq_of_cycle
    (z := z - pushChain (subtypeInclusion ({a}ᶜ : Set _)) (m + 1) w)
    (by rw [map_sub, ← pushChain_singularBoundary, hw',
      pushChain_chainRestriction (isCycleAway_succ.1 hz), sub_self])
  refine ⟨c, ?_⟩
  rw [hc, sub_sub_cancel]
  exact pushChain_mem _ (fun p ↦ p.2) _

/-- On a convex set whose complement contains the boundary, the degree is constant. -/
theorem degreeAt_eq_of_convex {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK : Convex ℝ K)
    (hz : IsCycleAway K z) (ha : a ∈ K) (hb : b ∈ K) : degreeAt a z = degreeAt b z := by
  obtain ⟨y, hy⟩ := exists_pushChain_eq (isCycleAway_succ.1 hz)
  have hyc : y ∈ reducedCycles ↥(Kᶜ) m :=
    mem_reducedCycles_of_pushChain (by rw [hy]; exact singularBoundary_mem_reducedCycles z)
  let j : ∀ c ∈ K, C(↥(Kᶜ), ↥({c}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1))))) := fun c hc ↦
    ⟨fun p ↦ ⟨p, fun h ↦ p.2 ((show (p : EuclideanSpace ℝ (Fin (m + 1))) = c from h) ▸ hc)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have key : ∀ c (hc : c ∈ K), degreeAt c z = sphereIndex m
      (reducedMap ((directionFrom c).comp (j c hc)) m (reducedClass ⟨y, hyc⟩)) := fun c hc ↦ by
    rw [degreeAt_eq (hz.mono (singleton_subset_iff.2 hc)) (y := pushChain (j c hc) m y)
      (by rw [← pushChain_comp]; exact hy) (pushChain_mem_reducedCycles _ hyc), reducedMap_comp]
    rfl
  let δ : ∀ c ∈ K, C(↥(Kᶜ), {v : EuclideanSpace ℝ (Fin (m + 1)) // v ≠ 0}) := fun c hc ↦
    ⟨fun p ↦ ⟨(p : EuclideanSpace ℝ (Fin (m + 1))) - c,
      sub_ne_zero.2 fun h ↦ p.2 (h ▸ hc)⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  have hhom : (δ a ha).Homotopic (δ b hb) := homotopic_of_forall_segment _ _ fun p t h ↦ p.2 (by
    have e : (p : EuclideanSpace ℝ (Fin (m + 1))) = (1 - (t : ℝ)) • a + (t : ℝ) • b := by
      rw [← sub_eq_zero]
      refine Eq.trans ?_ h
      show _ = (1 - (t : ℝ)) • ((p : EuclideanSpace ℝ (Fin (m + 1))) - a) +
        (t : ℝ) • ((p : EuclideanSpace ℝ (Fin (m + 1))) - b)
      module
    rw [e]
    exact hK ha hb (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _))
  rw [key a ha, key b hb, show (directionFrom a).comp (j a ha) =
      (unitSphereRetraction _).comp (δ a ha) from rfl,
    show (directionFrom b).comp (j b hb) = (unitSphereRetraction _).comp (δ b hb) from rfl,
    reducedMap_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hhom)]

/-- Near every point there is a chain of degree one supported in a small ball, with the sphere
about the point as its boundary: its image under a map has the class of the image sphere. -/
theorem exists_degreeAt_eq_one (a : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 < r) :
    ∃ g ∈ chainsWithin (closedBall a r) (m + 1), IsCycleAway {a} g ∧ degreeAt a g = 1 ∧
      ∃ (c : reducedCycles (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) m)
        (s : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, EuclideanSpace ℝ (Fin (m + 1)))),
        sphereIndex m (reducedClass c) = 1 ∧
        (∀ u, s u = a + r • (u : EuclideanSpace ℝ (Fin (m + 1)))) ∧
        singularBoundary _ m g = pushChain s m c.1 := by
  obtain ⟨c, hc⟩ := reducedClass_surjective ((sphereIndex m).symm 1)
  have hc' : sphereIndex m (reducedClass c) = 1 := by rw [hc, AddEquiv.apply_symm_apply]
  let s : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ↥(closedBall a r)) :=
    ⟨fun u ↦ ⟨a + r • (u : EuclideanSpace ℝ (Fin (m + 1))), add_smul_mem_closedBall u hr.le le_rfl⟩,
      by fun_prop⟩
  have := (convex_closedBall a r).contractibleSpace ⟨a, mem_closedBall_self hr.le⟩
  have := subsingleton_reducedHomology_of_contractible (X := ↥(closedBall a r)) (n := m)
  obtain ⟨g, hg⟩ := reducedClass_eq_zero.1
    (Subsingleton.elim (reducedClass (reducedCyclesMap s m c)) 0)
  let π : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ↥({a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ⟨fun u ↦ ⟨a + r • (u : EuclideanSpace ℝ (Fin (m + 1))), add_smul_ne u hr a⟩, by fun_prop⟩
  have hd : singularBoundary _ m (pushChain (subtypeInclusion _) (m + 1) g) =
      pushChain ((subtypeInclusion _).comp s) m c.1 := by
    rw [← pushChain_singularBoundary, hg, pushChain_comp]
    rfl
  have hcyc : IsCycleAway {a} (pushChain (subtypeInclusion (closedBall a r)) (m + 1) g) :=
    isCycleAway_succ.2 (by rw [hd]; exact pushChain_mem _ (fun u ↦ add_smul_ne u hr a) _)
  refine ⟨_, pushChain_mem _ (fun p ↦ p.2) _, hcyc, ?_, c, (subtypeInclusion _).comp s, hc',
    fun u ↦ rfl, hd⟩
  rw [degreeAt_eq hcyc (y := pushChain π m c.1) (by rw [hd, ← pushChain_comp]; rfl)
    (pushChain_mem_reducedCycles _ c.2)]
  refine Eq.trans (congrArg (sphereIndex m) ?_) hc'
  show reducedMap _ m (reducedMap π m (reducedClass c)) = _
  rw [← reducedMap_comp, show (directionFrom a).comp π = ContinuousMap.id _ from
    ContinuousMap.ext fun u ↦ Subtype.ext (by
      simp [directionFrom, π, norm_smul, abs_of_pos hr, mem_sphere_zero_iff_norm.1 u.2,
        smul_smul, hr.ne']), reducedMap_id]

/-- A map of an open set that preserves orientation at a point, and takes its value there nowhere
else, keeps the degree. -/
theorem degreeAt_map_eq_of_isolated {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (ha : a ∈ U) (h : C(U, EuclideanSpace ℝ (Fin (m + 1))))
    (hiso : ∀ p : U, h p = h ⟨a, ha⟩ → p = ⟨a, ha⟩)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hf : ∀ p : U, h p = f p) (hor : IsOrientationPreservingAt f a) {z : singularChains U (m + 1)}
    (hz : IsCycleAway (Subtype.val ⁻¹' {a}) z) :
    degreeAt (f a) (pushChain h (m + 1) z) =
      degreeAt a (pushChain (subtypeInclusion U) (m + 1) z) := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ha)
  obtain ⟨r, ⟨G, hG, hGhom⟩, hr, hrR⟩ := (hor.and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨g, hgs, hgc, hg1, c, s, hc, hs, hgd⟩ := exists_degreeAt_eq_one a hr
  obtain ⟨g', hg'⟩ := exists_pushChain_eq
    (chainsWithin_mono ((closedBall_subset_closedBall hrR).trans hRU) hgs)
  have hg'c : IsCycleAway (Subtype.val ⁻¹' {a} : Set U) g' := by
    rw [isCycleAway_succ] at hgc ⊢
    rw [← hg', ← pushChain_singularBoundary] at hgc
    have := chainRestriction_mem_preimage (U := U) hgc
    rwa [chainRestriction_pushChain, preimage_compl] at this
  obtain ⟨k, hk⟩ : ∃ k : ℤ, degreeAt a (pushChain (subtypeInclusion U) (m + 1) z) = k := ⟨_, rfl⟩
  have hzc : IsCycleAway {a} (pushChain (subtypeInclusion U) (m + 1) z) :=
    IsCycleAway.pushChain (B := ({a} : Set (EuclideanSpace ℝ (Fin (m + 1))))) (subtypeInclusion U)
      (fun p hp h ↦ hp h) hz
  have hsum : IsCycleAway (Subtype.val ⁻¹' {a} : Set U) (z + -k • g') := by
    rw [IsCycleAway, map_add]
    exact add_mem hz (hg'c.zsmul (-k))
  have he : pushChain (subtypeInclusion U) (m + 1) (z + -k • g') =
      pushChain (subtypeInclusion U) (m + 1) z + -k • g := by
    rw [map_add, map_zsmul, hg']
  have hpush : IsNullAway ({a} : Set (EuclideanSpace ℝ (Fin (m + 1))))
      (pushChain (subtypeInclusion U) (m + 1) (z + -k • g')) := by
    rw [he]
    refine isNullAway_of_degreeAt_eq_zero (m := m) ?_ ?_
    · rw [IsCycleAway, map_add]
      exact add_mem hzc (hgc.zsmul (-k))
    · rw [degreeAt_add hzc (hgc.zsmul _), degreeAt_zsmul hgc, hg1, hk, mul_one, add_neg_cancel]
  have hsub : ({a} : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ interior U := by
    rw [hU.interior_eq]; exact singleton_subset_iff.2 ha
  have hnull := IsNullAway.of_pushChain (A := ({a} : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    isClosed_singleton hsub hsum hpush
  have hmaps : MapsTo h (Subtype.val ⁻¹' {a})ᶜ {f a}ᶜ := fun p hp hpa ↦ hp (congrArg Subtype.val
    (hiso p ((show h p = f a from hpa).trans (hf ⟨a, ha⟩).symm)))
  have h0 := degreeAt_eq_zero_of_isNullAway (hnull.pushChain h hmaps)
  rw [map_add, map_zsmul, degreeAt_add (hz.pushChain h hmaps) ((hg'c.pushChain h hmaps).zsmul _),
    degreeAt_zsmul (hg'c.pushChain h hmaps)] at h0
  suffices hdeg : degreeAt (f a) (pushChain h (m + 1) g') = 1 by
    rw [hdeg] at h0
    rw [hk]
    linarith
  have hmem : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      a + r • (u : EuclideanSpace ℝ (Fin (m + 1))) ∈ U := fun u ↦
    hRU (add_smul_mem_closedBall u hr.le hrR)
  let σ : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, U) :=
    ⟨fun u ↦ ⟨_, hmem u⟩, by fun_prop⟩
  let π : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ↥({f a}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ⟨fun u ↦ ⟨h (σ u), hmaps fun e ↦ add_smul_ne u hr a e⟩,
      (h.continuous.comp σ.continuous).subtype_mk _⟩
  have hd : singularBoundary U m g' = pushChain σ m c.1 :=
    pushChain_subtypeInclusion_injective U (by
    rw [pushChain_singularBoundary, hg', hgd, ← pushChain_comp]
    exact congrArg (pushChain · m c.1) (ContinuousMap.ext fun u ↦ hs u))
  rw [degreeAt_eq (hg'c.pushChain h hmaps) (y := pushChain π m c.1)
    (by rw [← pushChain_singularBoundary, hd, ← pushChain_comp, ← pushChain_comp]; rfl)
    (pushChain_mem_reducedCycles _ c.2)]
  refine Eq.trans (congrArg (sphereIndex m) ?_) hc
  show reducedMap _ m (reducedMap π m (reducedClass c)) = _
  rw [← reducedMap_comp,
    show (directionFrom (f a)).comp π = (unitSphereRetraction _).comp G from
      ContinuousMap.ext fun u ↦ Subtype.ext (by
        simp [directionFrom, π, σ, hG u, hf]),
    reducedMap_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hGhom),
    show (unitSphereRetraction _).comp (sphereToPunctured (m + 1)) = ContinuousMap.id _ from
      ContinuousMap.ext fun u ↦ Subtype.ext (by
        simp [sphereToPunctured, mem_sphere_zero_iff_norm.1 u.2]),
    reducedMap_id]

/-- An injective map of an open set that preserves orientation at a point keeps the degree. -/
theorem degreeAt_map_eq {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U) (ha : a ∈ U)
    (h : C(U, EuclideanSpace ℝ (Fin (m + 1)))) (hinj : Function.Injective h)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hf : ∀ p : U, h p = f p) (hor : IsOrientationPreservingAt f a) {z : singularChains U (m + 1)}
    (hz : IsCycleAway (Subtype.val ⁻¹' {a}) z) :
    degreeAt (f a) (pushChain h (m + 1) z) =
      degreeAt a (pushChain (subtypeInclusion U) (m + 1) z) :=
  degreeAt_map_eq_of_isolated hU ha h (fun _ e ↦ hinj e) hf hor hz

/-- Outside the dimension a cycle modulo the chains missing a compact convex set is null there. -/
theorem isNullAway_of_convex_of_ne {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {i : ℕ} (hE : finrank ℝ E ≠ 0) (hi : i + 1 ≠ finrank ℝ E) {K : Set E}
    (hK : Convex ℝ K) (hKc : IsCompact K) {z : singularChains E (i + 1)} (hz : IsCycleAway K z) :
    IsNullAway K z := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact isNullAway_empty z
  · exact (isNullAway_singleton_of_ne hE hi (hz.mono (singleton_subset_iff.2 hp))).of_singleton
      hK hKc hp hz

end Canon

end
