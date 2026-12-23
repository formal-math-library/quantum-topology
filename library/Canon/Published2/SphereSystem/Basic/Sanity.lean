/-
Tests for systems of disjoint spheres.
-/
import Canon.Lemmas.Links2.LocallyFlat.Bicollar
import Canon.Lemmas.Links2.SphereSystem.Balls
import Canon.Lemmas.Links2.SphereSystem.Collars
import Canon.Lemmas.Links2.SphereSystem.Examples
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Lemmas.Schoenflies.BallSeparates
import Canon.Lemmas.TopManifold.Closed
import Canon.Published2.SphereSystem.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for sphere systems
-/

namespace Published2.SphereSystem.BasicSanity

open Set Topology Metric

universe u

variable {M : Type u} [TopologicalSpace M]

/-! ### Embedded spheres -/

/-- An embedded 2-sphere is a closed copy of the 2-sphere that has a bicollar. -/
theorem isEmbeddedSphere_iff {S : Set M} :
    IsEmbeddedSphere S ↔ IsClosed S ∧ Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Nonempty (ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c, hc, rfl⟩
    have h : IsEmbedding fun x => c (x, 0) := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    exact ⟨⟨h.toHomeomorph.symm⟩, LocallyFlat.nonempty_bicollar_of_isOpenEmbedding hc rfl⟩
  · rintro ⟨⟨e⟩, ⟨c⟩⟩
    refine ⟨fun p => c.toFun (e.symm p.1, p.2), c.isOpenEmbedding.comp
      (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding, ?_⟩
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_of_eq_of_mem (c.zero (e.symm x)) (e.symm x).2
    · exact fun hy => ⟨e ⟨y, hy⟩, (c.zero _).trans (congrArg Subtype.val (e.symm_apply_apply _))⟩

/-- In a Hausdorff space every level of a collar is an embedded sphere. -/
theorem isEmbeddedSphere_range [T2Space M]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c) (t : ℝ) :
    IsEmbeddedSphere (range fun x => c (x, t)) :=
  ⟨(isCompact_range (hc.continuous.comp (continuous_id.prodMk continuous_const))).isClosed,
    fun p => c (p.1, p.2 + t),
    hc.comp ((Homeomorph.refl _).prodCongr (Homeomorph.addRight t)).isOpenEmbedding, by simp⟩

/-- The round spheres of Euclidean space are embedded spheres. -/
theorem isEmbeddedSphere_sphere (a : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    IsEmbeddedSphere (sphere a r) :=
  ⟨isClosed_sphere, exists_collar_sphere a hr⟩

/-- A point is not an embedded sphere. -/
theorem not_isEmbeddedSphere_singleton (x : M) : ¬ IsEmbeddedSphere {x} := by
  rintro ⟨-, c, hc, hx⟩
  have h : ∀ y, c (y, 0) = x := fun y => hx.subset (mem_range_self y)
  have h1 := congrArg Prod.fst (hc.injective ((h ⟨EuclideanSpace.single 0 1, by simp⟩).trans
    (h ⟨-EuclideanSpace.single 0 1, by simp⟩).symm))
  have h2 := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => y.1 0) h1
  norm_num at h2

/-! ### Sphere systems -/

/-- In a Hausdorff space a sphere system is the same as a finite family of collars `S² × ℝ` with
disjoint images: its members are the middle levels. -/
theorem isSphereSystem_iff [T2Space M] {𝒮 : Set (Set M)} :
    IsSphereSystem 𝒮 ↔ ∃ (n : ℕ) (c : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M),
      (∀ i, IsOpenEmbedding (c i)) ∧ Pairwise (Function.onFun Disjoint fun i => range (c i)) ∧
        𝒮 = range fun i => range fun x => c i (x, 0) := by
  constructor
  · intro h
    have := h.finite.to_subtype
    choose c hc hcS using fun S : 𝒮 => (h.isEmbeddedSphere S S.2).2
    let g := (Finite.equivFin 𝒮).symm
    obtain ⟨c', hc', h0, hd⟩ := exists_disjoint_collars (fun i => hc (g i)) fun i j hij => by
      change Disjoint (range fun x => c (g i) (x, 0)) (range fun x => c (g j) (x, 0))
      rw [hcS, hcS]
      exact h.disjoint (g i).2 (g j).2 fun h => hij (g.injective (Subtype.ext h))
    refine ⟨_, c', hc', hd, ?_⟩
    simp only [h0, hcS]
    rw [range_comp' Subtype.val g, g.range_eq_univ, image_univ, Subtype.range_coe]
  · rintro ⟨n, c, hc, hd, rfl⟩
    refine ⟨finite_range _, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact isEmbeddedSphere_range (hc i) 0
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      refine (hd fun h : i = j => hij (h ▸ rfl)).mono ?_ ?_ <;>
      · rintro _ ⟨x, rfl⟩
        exact mem_range_self _

/-- Spheres of different radii around the origin form a sphere system if there are finitely many of
them, and only then. -/
theorem isSphereSystem_image_sphere_iff {R : Set ℝ} (hR : ∀ r ∈ R, 0 < r) :
    IsSphereSystem (sphere (0 : EuclideanSpace ℝ (Fin 3)) '' R) ↔ R.Finite := by
  refine ⟨fun h => h.finite.of_finite_image fun r hr s _ hrs => ?_, fun h => ⟨h.image _, ?_, ?_⟩⟩
  · have h1 : EuclideanSpace.single 0 r ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) r := by
      simp [abs_of_pos (hR r hr)]
    rw [show sphere (0 : EuclideanSpace ℝ (Fin 3)) r = sphere 0 s from hrs] at h1
    simpa [abs_of_pos (hR r hr)] using h1
  · rintro _ ⟨r, hr, rfl⟩
    exact isEmbeddedSphere_sphere 0 (hR r hr)
  · rintro _ ⟨r, -, rfl⟩ _ ⟨s, -, rfl⟩ hrs
    refine disjoint_left.2 fun x hx hx' => hrs (congrArg _ ?_)
    rw [← mem_sphere.1 hx, ← mem_sphere.1 hx']

/-- Two spheres that touch do not form a sphere system. -/
theorem not_isSphereSystem_pair :
    ¬ IsSphereSystem {sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      sphere (EuclideanSpace.single 0 2) 1} := by
  intro h
  have h1 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≠ sphere (EuclideanSpace.single 0 2) 1 := by
    intro h
    have h2 : EuclideanSpace.single 0 (-1) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp
    rw [h, mem_sphere, PiLp.dist_single_same, Real.dist_eq] at h2
    norm_num at h2
  refine disjoint_left.1 (h.disjoint (Or.inl rfl) (Or.inr rfl) h1)
    (show EuclideanSpace.single 0 1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 by simp) ?_
  rw [id, mem_sphere, PiLp.dist_single_same, Real.dist_eq]
  norm_num

/-- A point does not form a sphere system. -/
theorem not_isSphereSystem_singleton (x : M) : ¬ IsSphereSystem {{x}} := fun h =>
  not_isEmbeddedSphere_singleton x (h.isEmbeddedSphere _ rfl)

/-! ### Capping off -/

/-- The closed manifold `N` is the piece `U` capped off if and only if there is an open embedding of
`U` into `N` that misses finitely many points. -/
theorem isPunctured_iff {N U : Type*} [TopologicalSpace N] [TopologicalSpace U] :
    IsPunctured N U ↔ TopManifold.IsClosedManifold 3 N ∧
      ∃ j : U → N, IsOpenEmbedding j ∧ (range j)ᶜ.Finite := by
  refine and_congr_right fun hN => ?_
  have := hN.2.1
  constructor
  · rintro ⟨F, hF, ⟨h⟩⟩
    have h1 : range (fun u => (h u : N)) = Fᶜ := by
      rw [range_comp' Subtype.val h, h.range_coe, image_univ, Subtype.range_coe]
    exact ⟨fun u => h u, hF.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding,
      by rwa [h1, compl_compl]⟩
  · rintro ⟨j, hj, hF⟩
    exact ⟨_, hF, ⟨hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)⟩⟩

/-- A closed manifold without boundary spheres is itself capped off. -/
theorem isPunctured_self_iff {N : Type*} [TopologicalSpace N] :
    IsPunctured N N ↔ TopManifold.IsClosedManifold 3 N :=
  ⟨And.left, fun h => ⟨h, ∅, finite_empty,
    ⟨(Homeomorph.Set.univ N).symm.trans (Homeomorph.setCongr compl_empty.symm)⟩⟩⟩

/-- Further points of a piece may be removed. -/
theorem isPunctured_of_finite {N U V : Type*} [TopologicalSpace N] [TopologicalSpace U]
    [TopologicalSpace V] (h : IsPunctured N U) {F : Set U} (hF : F.Finite)
    (e : V ≃ₜ (Fᶜ : Set U)) : IsPunctured N V := by
  obtain ⟨hN, j, hj, hG⟩ := isPunctured_iff.1 h
  have := hN.2.1
  have : T2Space U := hj.isEmbedding.t2Space
  refine isPunctured_iff.2 ⟨hN, fun v => j (e v), hj.comp
    (hF.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding),
    (hG.union (hF.image j)).subset fun y hy => ?_⟩
  by_cases hyj : y ∈ range j
  · obtain ⟨u, rfl⟩ := hyj
    exact Or.inr ⟨u, by_contra fun hu => hy ⟨e.symm ⟨u, hu⟩,
      congrArg (fun z : (Fᶜ : Set U) => j z) (e.apply_symm_apply ⟨u, hu⟩)⟩, rfl⟩
  · exact Or.inl hyj

/-- Capping off with balls: a closed 3-manifold `N` is the piece `U` capped off if and only if `U`
is the complement of the union of finitely many disjoint closed balls in `N`. -/
theorem isPunctured_iff_balls {N U : Type*} [TopologicalSpace N] [TopologicalSpace U]
    (hN : TopManifold.IsClosedManifold 3 N) :
    IsPunctured N U ↔ ∃ (n : ℕ) (e : Fin n × EuclideanSpace ℝ (Fin 3) → N), IsOpenEmbedding e ∧
      Nonempty (U ≃ₜ ((e '' univ ×ˢ closedBall 0 1)ᶜ : Set N)) := by
  have := hN.2.1
  let _ := hN.chartedSpace
  constructor
  · rintro ⟨-, F, hF, ⟨h⟩⟩
    obtain ⟨e, he, he0⟩ := exists_isOpenEmbedding_prod hF
    have := hF.to_subtype
    let g : Fin (Nat.card F) ≃ₜ F := Homeomorph.ofDiscrete (Finite.equivFin F).symm
    have he' := he.comp (g.prodCongr (Homeomorph.refl (EuclideanSpace ℝ (Fin 3)))).isOpenEmbedding
    obtain ⟨k⟩ := nonempty_homeomorph_compl_balls he'
    refine ⟨_, _, he', ⟨(h.trans (Homeomorph.setCongr (congrArg _ ?_))).trans k.symm⟩⟩
    ext y
    constructor
    · exact fun hy => ⟨(g.symm ⟨y, hy⟩, 0), ⟨trivial, rfl⟩,
        (congrArg (fun x => e (x, 0)) (g.apply_symm_apply _)).trans (he0 _)⟩
    · rintro ⟨⟨i, z⟩, ⟨-, rfl⟩, rfl⟩
      exact mem_of_eq_of_mem (he0 (g i)) (g i).2
  · rintro ⟨n, e, he, ⟨h⟩⟩
    obtain ⟨k⟩ := nonempty_homeomorph_compl_balls he
    exact ⟨hN, _, ((finite_univ.prod (finite_singleton 0)).image e), ⟨h.trans k⟩⟩

/-- The capped manifold is unique: if two closed 3-manifolds are the piece `U` capped off, then they
are homeomorphic. -/
theorem nonempty_homeomorph_of_isPunctured {N N' U : Type*} [TopologicalSpace N]
    [TopologicalSpace N'] [TopologicalSpace U] (h : IsPunctured N U) (h' : IsPunctured N' U) :
    Nonempty (N ≃ₜ N') := by
  obtain ⟨hN, F, hF, ⟨k⟩⟩ := h
  obtain ⟨hN', G, hG, ⟨k'⟩⟩ := h'
  have := hN.1
  have := hN.2.1
  have := hN'.1
  have := hN'.2.1
  let _ := hN.chartedSpace
  let _ := hN'.chartedSpace
  exact nonempty_homeomorph_of_compl hF hG (fun x _ => exists_isConnected_diff_singleton x)
    (fun x _ => exists_isConnected_diff_singleton x) (k.symm.trans k')

/-- The complement of a point of the 3-sphere is Euclidean space. -/
theorem nonempty_homeomorph_compl_sphere (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Nonempty (({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₜ
      EuclideanSpace ℝ (Fin 3)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ⟨((Homeomorph.setCongr (stereographic'_source v)).symm.trans
    (stereographic' 3 v).toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _))⟩

/-- Example: an open ball, which is a copy of Euclidean space, is thin. -/
theorem isThin_euclideanSpace : IsThin (EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨h⟩ := nonempty_homeomorph_compl_sphere ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨TopManifold.isClosedManifold_sphere 3, _, finite_singleton _, ⟨h.symm⟩⟩

/-- An open ball capped off is a 3-sphere, and nothing else. -/
theorem isPunctured_euclideanSpace_iff {N : Type*} [TopologicalSpace N] :
    IsPunctured N (EuclideanSpace ℝ (Fin 3)) ↔
      Nonempty (N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun h => nonempty_homeomorph_of_isPunctured h isThin_euclideanSpace, fun ⟨e⟩ => ?_⟩
  obtain ⟨-, j, hj, hF⟩ := isPunctured_iff.1 isThin_euclideanSpace
  refine isPunctured_iff.2 ⟨(TopManifold.isClosedManifold_sphere 3).of_homeomorph e.symm,
    e.symm ∘ j, e.symm.isOpenEmbedding.comp hj, ?_⟩
  rw [range_comp, ← e.symm.image_compl]
  exact hF.image _

/-- Example: the region between two parallel spheres is thin. -/
theorem isThin_sphere_prod_real : IsThin (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := by
  obtain ⟨h, -⟩ := Manifold3.RoundSphere.exists_homeomorph_radial (EuclideanSpace ℝ (Fin 3))
  exact isPunctured_of_finite isThin_euclideanSpace (finite_singleton 0) h

/-- A compact piece has no boundary spheres, so it is homeomorphic to the capped manifold. -/
theorem nonempty_homeomorph_of_compactSpace {N U : Type*} [TopologicalSpace N] [TopologicalSpace U]
    [CompactSpace U] (h : IsPunctured N U) : Nonempty (U ≃ₜ N) := by
  obtain ⟨hN, j, hj, hF⟩ := isPunctured_iff.1 h
  have := hN.2.1
  let _ := hN.chartedSpace
  have h1 : range j = univ := by
    refine eq_univ_of_forall fun x => by_contra fun hx => ?_
    obtain ⟨V, -, hV, ⟨⟨y, hy⟩, -⟩, hVF⟩ := exists_isConnected_diff hF
      (fun x _ => exists_isConnected_diff_singleton x) x
      ((isCompact_range hj.continuous).isClosed.isOpen_compl.mem_nhds hx)
    exact hVF hy (hV hy.1)
  exact ⟨(hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h1)).trans (Homeomorph.Set.univ N)⟩

/-! ### Adequate systems -/

/-- Irreducibility is invariant under homeomorphisms. -/
theorem isIrreducible_of_homeomorph {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N)
    (h : Manifold3.IsIrreducible M) : Manifold3.IsIrreducible N := by
  intro c hc
  obtain ⟨f, hf, hfo, hfS⟩ := h (e.symm ∘ c) (e.symm.isOpenEmbedding.comp hc)
  refine ⟨e ∘ f, e.isEmbedding.comp hf, by rw [image_comp]; exact e.isOpenMap _ hfo, ?_⟩
  rw [image_comp, hfS, ← range_comp]
  simp [Function.comp_def]

/-- If the empty system of a closed connected manifold is adequate, then the manifold is
irreducible. -/
theorem isIrreducible_of_isAdequate_empty [CompactSpace M] [ConnectedSpace M]
    (h : IsAdequate (∅ : Set (Set M))) : Manifold3.IsIrreducible M := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨N, _, hN, hNM⟩ := h.2 x (by simp)
  rw [sUnion_empty, compl_empty, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ] at hNM
  have : CompactSpace (univ : Set M) := isCompact_iff_compactSpace.1 isCompact_univ
  obtain ⟨e⟩ := nonempty_homeomorph_of_compactSpace hNM
  exact isIrreducible_of_homeomorph (e.symm.trans (Homeomorph.Set.univ M)) hN

/-- The empty system of a closed connected irreducible 3-manifold is adequate. -/
theorem isAdequate_empty [ConnectedSpace M] (hM : TopManifold.IsClosedManifold 3 M)
    (h : Manifold3.IsIrreducible M) : IsAdequate (∅ : Set (Set M)) := by
  refine ⟨⟨finite_empty, by simp, by simp⟩, fun x _ => ⟨M, inferInstance, h, ?_⟩⟩
  rw [sUnion_empty, compl_empty, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ]
  exact ⟨hM, ∅, finite_empty, ⟨Homeomorph.setCongr compl_empty.symm⟩⟩

/-- Example: the product of the 2-sphere and the circle is not irreducible, so its empty system is
not adequate, but the system of the single sphere over the point one of the circle is. -/
theorem isAdequate_sphere_prod_circle :
    IsAdequate ({univ ×ˢ {1}} : Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))) ∧
      ¬ IsAdequate (∅ : Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))) := by
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hE 0 zero_le_one)
  obtain ⟨c, hc, hc0, hno⟩ := Schoenflies.exists_bicollar_not_ball hE
  refine ⟨⟨⟨finite_singleton _, ?_, by simp⟩, fun x hx => ?_⟩, fun h => hno
    (isIrreducible_of_isAdequate_empty h c hc)⟩
  · rintro _ rfl
    refine ⟨isClosed_univ.prod isClosed_singleton, c, hc, ?_⟩
    ext ⟨s, z⟩
    simp only [hc0, mem_range, Prod.mk.injEq, mem_prod, mem_univ, mem_singleton_iff, true_and]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨s, rfl, h.symm⟩⟩
  · -- the complement is the product of the sphere and a line
    obtain ⟨e⟩ := nonempty_homeomorph_circle
    have h1 : (⋃₀ {univ ×ˢ {1}} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))ᶜ =
        univ ×ˢ {1}ᶜ := by
      ext ⟨s, z⟩
      simp
    have h2 : IsPreconnected ({1}ᶜ : Set Circle) := by
      have := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
      rwa [range_comp, e.symm.range_coe, image_univ, Subtype.range_coe] at this
    rw [h1] at hx ⊢
    rw [(isPreconnected_univ.prod h2).connectedComponentIn hx]
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    obtain ⟨hN, F, hF, ⟨k⟩⟩ := isThin_sphere_prod_real
    exact ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, inferInstance,
      fun c hc => Manifold3.exists_ball_of_bicollar_sphere hc, hN, F, hF,
      ⟨((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ _).prodCongr e)).trans k⟩⟩

/-- The product of the 2-sphere and the circle is not thin. -/
theorem not_isThin_sphere_prod_circle :
    ¬ IsThin (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  intro h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e⟩ := nonempty_homeomorph_of_compactSpace h
  obtain ⟨c, hc, -, hno⟩ := Schoenflies.exists_bicollar_not_ball (E := EuclideanSpace ℝ (Fin 3)) (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num)
  exact hno (isIrreducible_of_homeomorph e.symm
    (fun c hc => Manifold3.exists_ball_of_bicollar_sphere hc) c hc)

end Published2.SphereSystem.BasicSanity
