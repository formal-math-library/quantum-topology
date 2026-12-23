/-
Tests for surgery along 2-spheres with its map, and for adequate collections of 2-spheres.
-/
import Canon.Lemmas.Links3.Manifold3.AddedHandle
import Canon.Lemmas.Links3.Manifold3.CylinderCut
import Canon.Lemmas.Links3.Manifold3.FiniteCaps
import Canon.Lemmas.Links3.Manifold3.SphereSurgeryMap
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Manifold3.Irreducible.Sanity
import Canon.Published3.Manifold3.SphereReduction

/-!
# Tests for `Published3.IsSphereSurgeryMap` and `Published3.IsAdequateCollection`

* Surgery along no spheres is a homeomorphism (`isSphereSurgeryMap_iff_isHomeomorph`), and there are
  two balls for each sphere (`ncard_compl_image`).
* A collection is adequate when the components of the result are irreducible
  (`isAdequateCollection_iff_connectedComponent`), and they may be 3-spheres: the sphere in
  `S¹ × S²` is adequate (`exists_isAdequateCollection_circle_prod_sphere`).  Without it the product
  is not irreducible (`not_isAdequateCollection_id_circle_prod_sphere`).
* The 3-torus with a handle added is cut to the 3-torus (`exists_isAdequateCollection_torus`), and
  the cylinder `S² × ℝ` to two copies of `ℝ³` (`isAdequateCollection_cylinder`).
* The result is that of `Published3.IsSphereSurgery` (`isSphereSurgery`).  For closed 3-manifolds it
  is enough that the map misses finitely many points (`isSphereSurgeryMap_iff_finite`).
-/

namespace Published3.SphereReductionSanity

open Metric Set Topology

/-- **Property.**  Surgery along no spheres changes nothing: its maps are the homeomorphisms. -/
theorem isSphereSurgeryMap_iff_isHomeomorph {ι M N : Type*} [IsEmpty ι] [TopologicalSpace M]
    [TopologicalSpace N] {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} {f : M → N} :
    IsSphereSurgeryMap c f ↔ IsHomeomorph f := by
  have hS : (cutSpheres c)ᶜ = univ := by rw [cutSpheres, iUnion_of_empty, compl_empty]
  have hf : (cutSpheres c)ᶜ.domRestrict f ∘
      ((Homeomorph.setCongr hS).trans (Homeomorph.Set.univ M)).symm = f := rfl
  constructor
  · intro h
    have h' := h.isOpenEmbedding_compl.comp
      ((Homeomorph.setCongr hS).trans (Homeomorph.Set.univ M)).symm.isOpenEmbedding
    rw [hf] at h'
    obtain ⟨b, -, -, hr⟩ := h.exists_ball
    rw [hS, image_univ, range_eq_empty fun k => b k 0, compl_empty_iff, range_eq_univ] at hr
    exact ⟨h'.continuous, h'.isOpenMap, h'.injective, hr⟩
  · intro h
    refine ⟨inferInstance, isEmptyElim, fun i => isEmptyElim i,
      h.isOpenEmbedding.comp (hS ▸ isOpen_univ).isOpenEmbedding_subtypeVal,
      fun k => isEmptyElim k.1, isEmptyElim, isEmptyElim, ?_⟩
    rw [hS, image_univ, h.surjective.range_eq, compl_univ, range_eq_empty]

/-- The middle sphere of the cylinder. -/
theorem cutSpheres_id {ι : Type*} [Nonempty ι] : cutSpheres (fun _ : ι => id) = {p | p.2 = 0} := by
  rw [cutSpheres, iUnion_const]
  ext ⟨x, t⟩
  exact ⟨fun ⟨y, hy⟩ => (congrArg Prod.snd hy).symm, fun ht => ⟨x, Prod.ext rfl (Eq.symm ht)⟩⟩

/-- A space is irreducible when each of its points lies in an open and closed set that is. -/
theorem isIrreducible_of_isClopen {N : Type*} [TopologicalSpace N]
    (h : ∀ y : N, ∃ U : Set N, IsClopen U ∧ y ∈ U ∧ Manifold3.IsIrreducible U) :
    Manifold3.IsIrreducible N := by
  intro c hc
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      simp) 0 zero_le_one)
  obtain ⟨x⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  obtain ⟨U, hU, hx, hi⟩ := h (c (x, 0))
  have hs := (isPreconnected_range hc.continuous).subset_isClopen hU ⟨_, ⟨(x, 0), rfl⟩, hx⟩
  have h' := (hi (fun p => ⟨c p, hs ⟨p, rfl⟩⟩) (.of_comp _ hU.isOpen.isOpenEmbedding_subtypeVal
    hc)).image_of_isOpenEmbedding hU.isOpen.isOpenEmbedding_subtypeVal
  rwa [← range_comp] at h'

/-- **Property.**  The components of the result, which are the labels of the vertices of the sum
graph, are irreducible for an adequate collection, and nothing else is asked. -/
theorem isAdequateCollection_iff_connectedComponent {ι M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [LocallyConnectedSpace N]
    {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} {f : M → N} :
    IsAdequateCollection c f ↔ IsSphereSurgeryMap c f ∧
      ∀ y : N, Manifold3.IsIrreducible (connectedComponent y) :=
  ⟨fun h => ⟨h.toIsSphereSurgeryMap, fun _ =>
    h.isIrreducible.of_isOpenEmbedding_of_isClosed_range
      isOpen_connectedComponent.isOpenEmbedding_subtypeVal
      (Subtype.range_coe.symm ▸ isClosed_connectedComponent)⟩,
  fun h => ⟨h.1, isIrreducible_of_isClopen fun y => ⟨connectedComponent y,
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, mem_connectedComponent, h.2 y⟩⟩⟩

/-- **Example.**  The cylinder `S² × ℝ`, cut along its middle sphere and capped off, is two copies
of `ℝ³`.  So the sphere is an adequate collection. -/
theorem isAdequateCollection_cylinder :
    IsAdequateCollection (fun _ : Unit => id) cylinderToBalls where
  finite := inferInstance
  isOpenEmbedding_collar _ := .id
  disjoint_collar := Subsingleton.pairwise
  isOpenEmbedding_compl := by
    rw [cutSpheres_id]
    exact isOpenEmbedding_domRestrict_cylinderToBalls
  exists_ball := by
    refine ⟨fun k => cond k.2 .inl .inr, ?_, fun i x t ht =>
      ⟨(cylinderToBalls_apply ht).symm, (cylinderToBalls_apply_neg ht).symm⟩, ?_⟩
    · rintro ⟨-, _ | _⟩
      exacts [.inr, .inl]
    · rw [cutSpheres_id]
      refine (compl_eq_comm.1 image_cylinderToBalls.symm).trans (Set.ext fun v => ?_)
      constructor
      · rintro (rfl | rfl)
        exacts [⟨((), true), rfl⟩, ⟨((), false), rfl⟩]
      · rintro ⟨⟨-, _ | _⟩, rfl⟩
        exacts [.inr rfl, .inl rfl]
  isIrreducible := isIrreducible_of_isClopen <| by
    rintro (v | v)
    · exact ⟨range .inl, isClopen_range_inl, ⟨v, rfl⟩,
        Manifold3.isIrreducible_euclideanSpace.of_homeomorph
          IsOpenEmbedding.inl.isEmbedding.toHomeomorph⟩
    · exact ⟨range .inr, isClopen_range_inr, ⟨v, rfl⟩,
        Manifold3.isIrreducible_euclideanSpace.of_homeomorph
          IsOpenEmbedding.inr.isEmbedding.toHomeomorph⟩

/-- **Non-example.**  A sphere cannot be used twice, since the collars have to be disjoint. -/
theorem not_isSphereSurgeryMap_twice :
    ¬ IsSphereSurgeryMap (fun _ : Bool => id) cylinderToBalls := fun h => by
  have h' := h.disjoint_collar Bool.false_ne_true
  rw [range_id, univ_disjoint] at h'
  exact (univ_eq_empty_iff.1 h').false (⟨EuclideanSpace.single 0 1, by simp⟩, 0)

/-- **Non-example.**  The spheres have to be finitely many. -/
theorem not_isSphereSurgeryMap_infinite :
    ¬ IsSphereSurgeryMap (fun n : ℕ => Prod.mk n) (Prod.map id cylinderToBalls) := fun h =>
  not_finite_iff_infinite.2 inferInstance h.finite

/-- **Non-example.**  Two points are no sphere: polar coordinates around two points, one on either
side of height zero, are not a collar. -/
theorem not_isSphereSurgeryMap_points :
    ¬ IsSphereSurgeryMap (fun (_ : Unit) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) =>
      if p.2 = 0 ∧ 0 < p.1.1 0 then .inl 0 else cylinderToBalls p) id := fun h => by
  have h' := @(h.isOpenEmbedding_collar ()).injective (⟨EuclideanSpace.single 1 1, by simp⟩, 0)
    (⟨EuclideanSpace.single 2 1, by simp⟩, 0) (by simp [cylinderToBalls])
  simpa using congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ => p.1.1 1) h'

/-- **Non-example.**  Surgery adds nothing but the balls: the inclusion of `ℝ³` as one of two copies
is not surgery along no spheres. -/
theorem not_isSphereSurgeryMap_inl : ¬ IsSphereSurgeryMap (ι := Empty) (fun i => i.elim)
    (Sum.inl : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :=
  fun h => by
    obtain ⟨v, hv⟩ := (isSphereSurgeryMap_iff_isHomeomorph.1 h).surjective (.inr 0)
    exact Sum.inl_ne_inr hv

/-- **Example.**  The product `S¹ × S²`, cut along the sphere `{1} × S²` and capped off, is the
3-sphere.  So this sphere is an adequate collection: the labels may be 3-spheres. -/
theorem exists_isAdequateCollection_circle_prod_sphere :
    ∃ (c : Unit → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (f : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      cutSpheres c = {1} ×ˢ univ ∧ IsAdequateCollection c f := by
  obtain ⟨c, f, b, hc, hS, hf, hb, hbf, hr⟩ := exists_circle_prod_sphere_cut
  have hS' : cutSpheres (fun _ : Unit => c) = {1} ×ˢ univ := by rw [cutSpheres, iUnion_const, hS]
  refine ⟨fun _ => c, f, hS', ⟨inferInstance, fun _ => hc, Subsingleton.pairwise, hS' ▸ hf,
    fun k => b k.2, fun k => hb k.2, fun _ => hbf, ?_⟩,
    fun _ hc => Manifold3.exists_ball_of_bicollar_sphere hc⟩
  rw [hS', hr]
  exact (Function.Surjective.range_comp (f := fun k : Unit × Bool => k.2)
    (fun e => ⟨((), e), rfl⟩) fun e => b e 0).symm

/-- **Non-example.**  For the product `S¹ × S²` no spheres are not adequate: the sphere `{1} × S²`
bounds no ball. -/
theorem not_isAdequateCollection_id_circle_prod_sphere :
    ¬ IsAdequateCollection (ι := Empty) (fun i => i.elim)
      (id : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) := fun h => by
  have e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = {x | ‖x‖ = 1} := by
    ext x
    simp
  exact Manifold3.not_isIrreducible_circle_prod_sphere
    (h.isIrreducible.of_homeomorph ((Homeomorph.refl _).prodCongr (Homeomorph.setCongr e)))

/-- **Example.**  Two disjoint balls of the 3-torus are replaced by a handle.  This gives a closed
3-manifold.  The sphere in the handle is an adequate collection, which gives back the 3-torus. -/
theorem exists_isAdequateCollection_torus :
    ∃ (M : Type) (_ : TopologicalSpace M)
      (c : Unit → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M)
      (f : M → (Circle × Circle) × Circle), CompactSpace M ∧ T2Space M ∧
      (∀ y : M, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source) ∧
      IsAdequateCollection c f := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℝ × ℝ) × ℝ := .ofFinrankEq (by simp)
  let ν : (Circle × Circle) × Circle ≃ₜ (Circle × Circle) × Circle :=
    (Homeomorph.refl _).prodCongr (.neg Circle)
  have hρ := ((Circle.isOpenEmbedding_arcMap.prodMap Circle.isOpenEmbedding_arcMap).prodMap
    Circle.isOpenEmbedding_arcMap).comp e.toHomeomorph.isOpenEmbedding
  have hν := ν.isOpenEmbedding.comp hρ
  have hre : ∀ t, 0 < (Circle.arcMap t : ℂ).re := fun t => by
    have ht := (Homeomorph.unitBall t).2
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    rw [Circle.arcMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_le_one ht.le
  obtain ⟨M, _, c, f, h₁, h₂, h₃, h⟩ := exists_isSphereSurgeryMap_of_balls (fun y =>
    ⟨(((Homeomorph.mulLeft y).isOpenEmbedding.comp hρ).toOpenPartialHomeomorph _).symm, 0, trivial,
      by simp [Prod.map, Circle.arcMap_zero]⟩) (hρ.sumElim hν (hρ.injective.sumElim hν.injective
    fun v w h => lt_asymm (hre (e v).2) ((congrArg (fun p => (p.2 : ℂ).re) h).trans_lt
      (neg_lt_zero.2 (hre (e w).2)))))
  exact ⟨M, _, c, f, h₁, h₂, h₃, h, Manifold3.isIrreducible_torus⟩

/-- **Property.**  The balls are disjoint: two points of the result for each sphere do not come from
the manifold off the spheres. -/
theorem ncard_compl_image {ι M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} {f : M → N}
    (h : IsSphereSurgeryMap c f) : (f '' (cutSpheres c)ᶜ)ᶜ.ncard = Nat.card ι * 2 := by
  obtain ⟨b, -, hd, -, hr⟩ := h.exists_disjoint_ball
  rw [hr, ← image_univ, ncard_image_of_injective _ fun k l e => hd k l 0 0 e, ncard_univ,
    Nat.card_prod, Nat.card_eq_two_iff.2 ⟨true, false, by simp, by ext e; cases e <;> simp⟩]

/-- **Property.**  The target of a surgery map is the result of surgery along the 2-spheres in the
sense of `Published3.IsSphereSurgery`, where closed balls are glued to the manifold cut along the
spheres. -/
theorem isSphereSurgery {ι M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [T2Space N] {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} {f : M → N}
    (h : IsSphereSurgeryMap c f) : IsSphereSurgery (cutSpheres c) N :=
  h.isSphereSurgery

/-- **Property.**  Between closed 3-manifolds, an open embedding off the spheres is the map of
surgery along them exactly when it misses only finitely many points. -/
theorem isSphereSurgeryMap_iff_finite {ι M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [Finite ι] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
    (hN : ∀ y : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source)
    {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {f : M → N}
    (hf : IsOpenEmbedding ((cutSpheres c)ᶜ.domRestrict f)) :
    IsSphereSurgeryMap c f ↔ (f '' (cutSpheres c)ᶜ)ᶜ.Finite := by
  refine ⟨fun h => ?_, fun h => isSphereSurgeryMap_of_finite hc hd hf h fun y _ => hN y⟩
  obtain ⟨b, -, -, hr⟩ := h.exists_ball
  exact hr ▸ finite_range _

end Published3.SphereReductionSanity
