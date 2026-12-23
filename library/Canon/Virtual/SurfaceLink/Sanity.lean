/-
Tests for `Canon.Virtual.SurfaceLink`: links in thickened closed oriented surfaces and their
regular projections.
-/
import Canon.Virtual.SurfaceLink
import Canon.Lemmas.Virtual.ExampleIsotopies
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Sum
import Canon.Surface.Torus
import Mathlib.Geometry.Manifold.Instances.Real

namespace Virtual

namespace SurfaceLink

namespace Sanity

open scoped Manifold ContDiff
open Module Virtual.Witnesses

attribute [local instance] fact_finrank_three finrank_real_complex_fact' connectedSpace_S2

/-! ### The structure -/

section General

variable (P : SurfaceLink)

/-- The thickened surface is a manifold of dimension three. -/
theorem finrank_thickened : finrank ℝ (P.E × EuclideanSpace ℝ (Fin 1)) = 3 := by
  have : FiniteDimensional ℝ P.E :=
    FiniteDimensional.of_finrank_pos (by rw [P.finrank_eq]; norm_num)
  rw [finrank_prod, P.finrank_eq, finrank_euclideanSpace_fin]

/-- The thickened surface is compact. -/
theorem isCompact_univ_thickened : IsCompact (Set.univ : Set (P.S × unitInterval)) :=
  isCompact_univ

/-- The surface is closed: it is compact, so it is not homeomorphic to the plane. -/
theorem isEmpty_homeomorph_plane : IsEmpty (P.S ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨fun e => ?_⟩
  have h : CompactSpace (EuclideanSpace ℝ (Fin 2)) := e.compactSpace
  exact (noncompact_univ (EuclideanSpace ℝ (Fin 2))) isCompact_univ

/-- The surface has no boundary, and the boundary of the thickened surface consists of its two
ends `S × 0` and `S × 1`. -/
theorem boundary_eq :
    P.model.boundary P.S = ∅ ∧
      (P.model.prod (𝓡∂ 1)).boundary (P.S × unitInterval) = Set.univ ×ˢ {0, 1} := by
  refine ⟨ModelWithCorners.Boundaryless.boundary_eq_empty, ?_⟩
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  rfl

/-- The vector space on which the surface is modelled, of dimension two, is finite-dimensional. -/
theorem finiteDimensional_E : FiniteDimensional ℝ P.E :=
  FiniteDimensional.of_finrank_pos (by rw [P.finrank_eq]; norm_num)

attribute [local instance] finiteDimensional_E

/-- The surface is orientable, and its orientation is a datum of the pair: on a nonempty surface
the opposite orientation is another orientation. -/
theorem isOrientable_and_orientation_ne_neg [hS : Nonempty P.S] :
    Manifold.IsOrientableB P.model P.S ∧ P.orientation ≠ -P.orientation := by
  refine ⟨⟨P.orientation⟩, fun h => ?_⟩
  obtain ⟨x⟩ := hS
  have h1 : P.orientation.toFun x = -(P.orientation.toFun x) :=
    congrArg (fun o : Manifold.Orientation P.model P.S => o.toFun x) h
  exact Module.Ray.ne_neg_self _ h1

/-- The link misses the boundary of the thickened surface, as a manifold with boundary. -/
theorem link_notMem_boundary (i : Fin P.n) (t : ℝ) :
    P.link i t ∉ (P.model.prod (𝓡∂ 1)).boundary (P.S × unitInterval) := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  rintro ⟨-, h | h⟩
  · have h1 := (P.mem_interior i t).1
    have h2 : ((P.link i t).2 : ℝ) = 0 := congrArg Subtype.val h
    linarith
  · have h1 := (P.mem_interior i t).2
    have h2 : ((P.link i t).2 : ℝ) = 1 := congrArg Subtype.val h
    linarith

/-- The projection to the surface and the height are periodic with period `2π`. -/
theorem proj_periodic (i : Fin P.n) : Function.Periodic (P.proj i) (2 * Real.pi) :=
  fun t => congrArg Prod.fst (P.link.periodic i t)

theorem height_periodic (i : Fin P.n) : Function.Periodic (P.height i) (2 * Real.pi) :=
  fun t => congrArg (fun x : P.S × unitInterval => (x.2 : ℝ)) (P.link.periodic i t)

/-- The projection of each component to the surface is a smooth closed curve. -/
theorem contMDiff_proj (i : Fin P.n) : ContMDiff 𝓘(ℝ, ℝ) P.model ∞ (P.proj i) :=
  contMDiff_fst.comp (P.link.contMDiff i)

/-- The projection and the height determine the point of the link: two parameters with the same
projection and the same height are the same point of the same circle. -/
theorem eq_of_proj_eq_of_height_eq {i j : Fin P.n} {s t : ℝ} (h₁ : P.proj i s = P.proj j t)
    (h₂ : P.height i s = P.height j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  P.link.injective (Prod.ext h₁ (Subtype.ext h₂))

/-- Every connected component of the surface contains the shadow of a component of the link. -/
theorem surjective_component :
    Function.Surjective fun i : Fin P.n => (ConnectedComponents.mk (P.proj i 0) :
      ConnectedComponents P.S) := by
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨i, t, hit⟩ := P.meets (x, 0)
  refine ⟨i, ?_⟩
  have h1 : (P.link i t).1 ∈ connectedComponent x := by
    have hpre : IsPreconnected (Prod.fst '' connectedComponent ((x, 0) : P.S × unitInterval)) :=
      isPreconnected_connectedComponent.image _ continuous_fst.continuousOn
    exact hpre.subset_connectedComponent ⟨(x, 0), mem_connectedComponent, rfl⟩ ⟨_, hit, rfl⟩
  have h2 : P.proj i 0 ∈ connectedComponent (P.proj i t) := by
    have hpre : IsPreconnected (Set.range (P.proj i)) :=
      isPreconnected_range (contMDiff_proj P i).continuous
    exact hpre.subset_connectedComponent ⟨t, rfl⟩ ⟨0, rfl⟩
  change ConnectedComponents.mk (P.proj i 0) = ConnectedComponents.mk x
  rw [ConnectedComponents.coe_eq_coe']
  have h3 : connectedComponent (P.proj i t) = connectedComponent x :=
    connectedComponent_eq h1 |>.symm
  rw [← h3]
  exact h2

/-- The link has at least as many components as the surface. -/
theorem card_connectedComponents_le : Nat.card (ConnectedComponents P.S) ≤ P.n := by
  have h := Nat.card_le_card_of_surjective _ (surjective_component P)
  rwa [Nat.card_fin] at h

/-- A nonempty surface carries a link with at least one component: a surface without link is not
allowed. -/
theorem n_pos [hS : Nonempty P.S] : 0 < P.n := by
  obtain ⟨x⟩ := hS
  obtain ⟨i, -⟩ := surjective_component P (ConnectedComponents.mk x)
  exact i.pos

/-- A pair whose link has no component has the empty surface. -/
theorem isEmpty_of_n_eq_zero (h : P.n = 0) : IsEmpty P.S := by
  refine ⟨fun x => ?_⟩
  have := n_pos P (hS := ⟨x⟩)
  omega

end General

/-! ### Examples -/

section Examples

/-- The thickened sphere, with its standard orientation, and a link of at least one component in
its interior. -/
noncomputable def spherePair {n : ℕ}
    (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) (n + 1))
    (h : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := S2
  orientation := Manifold.sphereOrientation 2
  n := n + 1
  link := L
  mem_interior := h
  meets := fun x => ⟨0, 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩

/-- The thickened torus, with its standard orientation, and a link of at least one component in
its interior. -/
noncomputable def torusPair {n : ℕ}
    (L : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) (n + 1))
    (h : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  model := (𝓡 1).prod (𝓡 1)
  finrank_eq := by rw [finrank_prod, finrank_euclideanSpace_fin]
  S := Circle × Circle
  orientation := Surface.torusOrientation
  n := n + 1
  link := L
  mem_interior := h
  meets := fun x => ⟨0, 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩

/-- The unknot in the thickened sphere: the equator at level one half. -/
noncomputable def unknotSphere : SurfaceLink :=
  spherePair unknotS2 unknotS2_mem_interior

/-- The virtual Hopf link in the thickened torus: the meridian above the longitude. -/
noncomputable def virtualHopfTorus : SurfaceLink :=
  torusPair virtualHopf virtualHopf_mem_interior

/-- The split pair of unknots on two spheres: the surface is not connected. -/
noncomputable def unknotsTwoSpheres : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := S2 ⊕ S2
  orientation := (Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)
  n := 2
  link := sumEquators
  mem_interior := sumEquators_mem_interior
  meets := fun x => by
    obtain ⟨p | p, z⟩ := x
    · exact ⟨0, 0, inl_mem_connectedComponent _ _ _ _⟩
    · exact ⟨1, 0, inr_mem_connectedComponent _ _ _ _⟩

/-- The charts of the empty surface: there are none. -/
@[reducible] noncomputable def chartedSpaceEmpty : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Empty :=
  ChartedSpace.empty _ _

attribute [local instance] chartedSpaceEmpty

/-- The empty pair: the empty surface with the link without components. -/
noncomputable def emptyPair : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := Empty
  orientation := Manifold.Orientation.ofIsEmpty
  n := 0
  link := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩
  mem_interior := fun i => i.elim0
  meets := fun x => x.1.elim

/-- There is a knot in a thickened nonempty surface: the unknot in the thickened sphere. -/
theorem exists_knot : ∃ P : SurfaceLink, P.n = 1 ∧ Nonempty P.S :=
  ⟨unknotSphere, rfl, ⟨equator 0⟩⟩

/-- The unknot in the thickened sphere sits at height one half. -/
theorem unknotSphere_height (t : ℝ) : unknotSphere.height (0 : Fin 1) t = 1 / 2 := rfl

/-- The projection of the unknot in the thickened sphere is the equator `(cos t, sin t, 0)`. -/
theorem unknotSphere_proj (t : ℝ) :
    (unknotSphere.proj (0 : Fin 1) t).1 = !₂[Real.cos t, Real.sin t, 0] := by
  change !₂[1 * Real.cos t, 1 * Real.sin t, 0] = _
  rw [one_mul, one_mul]

/-- The first component of the virtual Hopf link is the meridian at height two thirds, the
second one the longitude at height one third. -/
theorem virtualHopfTorus_zero (t : ℝ) :
    virtualHopfTorus.proj (0 : Fin 2) t = (Circle.exp t, 1) ∧
      virtualHopfTorus.height (0 : Fin 2) t = 2 / 3 :=
  ⟨rfl, rfl⟩

theorem virtualHopfTorus_one (t : ℝ) :
    virtualHopfTorus.proj (1 : Fin 2) t = (1, Circle.exp t) ∧
      virtualHopfTorus.height (1 : Fin 2) t = 1 / 3 :=
  ⟨rfl, rfl⟩

/-- The shadows of the two components of the virtual Hopf link meet at one point only, the point
`(1, 1)` of the torus. -/
theorem virtualHopfTorus_proj_eq_iff (s t : ℝ) :
    virtualHopfTorus.proj (0 : Fin 2) s = virtualHopfTorus.proj (1 : Fin 2) t ↔
      Circle.exp s = 1 ∧ Circle.exp t = 1 := by
  change ((Circle.exp s, (1 : Circle)) : Circle × Circle) = (1, Circle.exp t) ↔ _
  rw [Prod.mk.injEq]
  exact and_congr_right fun _ => eq_comm

/-- The surface of a pair need not be connected. -/
theorem not_preconnectedSpace_unknotsTwoSpheres : ¬ PreconnectedSpace unknotsTwoSpheres.S := by
  intro h
  have h' : PreconnectedSpace (S2 ⊕ S2) := h
  have hclopen : IsClopen (Set.range (Sum.inl : S2 → S2 ⊕ S2)) := isClopen_range_inl
  rcases isClopen_iff.1 hclopen with h0 | h1
  · exact (Set.range_nonempty (Sum.inl : S2 → S2 ⊕ S2)).ne_empty h0
  · have hmem : (Sum.inr (equator 0) : S2 ⊕ S2) ∈ Set.range (Sum.inl : S2 → S2 ⊕ S2) := by
      rw [h1]
      trivial
    obtain ⟨x, hx⟩ := hmem
    exact Sum.inl_ne_inr hx

/-- The surface may be empty, and only then is the link empty. -/
theorem emptyPair_n : emptyPair.n = 0 ∧ IsEmpty emptyPair.S :=
  ⟨rfl, inferInstanceAs (IsEmpty Empty)⟩

end Examples

/-! ### Regular projections -/

section Regular

variable {P : SurfaceLink}

/-- At a crossing of a regular projection the tangent lines of the two branches span the tangent
plane of the surface. -/
theorem span_tangent_eq_top_of_isRegular (h : P.IsRegular) {i j : Fin P.n} {s t : ℝ}
    (h₁ : P.proj i s = P.proj j t) (h₂ : P.height i s ≠ P.height j t) :
    Submodule.span ℝ (Set.range ![P.tangent i s, P.tangent j t]) = ⊤ := by
  have hfin : FiniteDimensional ℝ P.E :=
    FiniteDimensional.of_finrank_pos (by rw [P.finrank_eq]; norm_num)
  have hfin' : FiniteDimensional ℝ (TangentSpace P.model (P.proj i s)) := hfin
  refine (h.2.2 i j s t h₁ h₂).span_eq_top_of_card_eq_finrank' ?_
  rw [Fintype.card_fin]
  exact P.finrank_eq.symm

/-- Over a point of the surface a regular projection has at most two points of the link. -/
theorem encard_heights_le_two_of_isRegular (h : P.IsRegular) (x : P.S) :
    {z : ℝ | ∃ i t, P.proj i t = x ∧ P.height i t = z}.encard ≤ 2 := by
  set A : Set ℝ := {z : ℝ | ∃ i t, P.proj i t = x ∧ P.height i t = z} with hA
  by_cases h0 : ∃ a b, a ∈ A ∧ b ∈ A ∧ a ≠ b
  · obtain ⟨a, b, ⟨i, s, hs, rfl⟩, ⟨j, t, ht, rfl⟩, hab⟩ := h0
    have hsub : A ⊆ {P.height i s, P.height j t} := by
      rintro c ⟨k, u, hu, rfl⟩
      rcases h.2.1 i j k s t u (hs.trans ht.symm) (ht.trans hu.symm) with h1 | h1 | h1
      · exact absurd h1 hab
      · exact Or.inr h1.symm
      · exact Or.inl h1.symm
    exact (Set.encard_le_encard hsub).trans (Set.encard_pair hab).le
  · have hsub : A.Subsingleton := fun a ha b hb => by
      by_contra hab
      exact h0 ⟨a, b, ha, hb, hab⟩
    exact (Set.encard_le_one_iff_subsingleton.2 hsub).trans (by norm_num)

/-- A regular projection has finitely many crossings: the parameters in one period through whose
shadow another point of the link passes form a finite set. -/
theorem finite_crossingParams_of_isRegular (h : P.IsRegular) :
    {x : Fin P.n × ℝ | x.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      ∃ j t, P.proj x.1 x.2 = P.proj j t ∧ P.height x.1 x.2 ≠ P.height j t}.Finite := by
  have hfin := Manifold.finite_crossingParams (I := P.model) (T := 2 * Real.pi) (by positivity)
    (n := ∞) (by simp) P.proj (contMDiff_proj P) (proj_periodic P)
    (fun i t h0 => h.1 i t (by rw [tangent, h0]; rfl))
    (fun i j s t hp hns => h.2.2 i j s t hp
      (fun hh => hns (eq_of_proj_eq_of_height_eq P hp hh)))
  refine hfin.subset ?_
  rintro ⟨i, s⟩ ⟨hs, j, t, hp, hh⟩
  refine ⟨hs, j, t, hp, ?_⟩
  rintro ⟨rfl, k, hk⟩
  apply hh
  have h1 : s = t + k * (2 * Real.pi) := by
    simp only at hk
    linarith
  change P.height i s = P.height i t
  rw [h1]
  exact ((height_periodic P i).int_mul k) t

end Regular

/-! ### Regular and non-regular examples -/

section RegularExamples

/-- The unknot in the thickened sphere has a regular projection: an embedded circle. -/
theorem isRegular_unknotSphere : unknotSphere.IsRegular :=
  ⟨fun _ t => mfderiv_apply_one_ne_zero (mfderiv_latitude_ne_zero 1 0 (by norm_num) one_ne_zero t),
    fun _ _ _ _ _ _ _ _ => Or.inl rfl, fun _ _ _ _ _ h => absurd rfl h⟩

/-- The virtual Hopf link has a regular projection, with one transversal double point. -/
theorem isRegular_virtualHopfTorus : virtualHopfTorus.IsRegular :=
  ⟨fun i t => hopfShadow_velocity_ne_zero i t,
    fun i j k _ _ _ _ _ => (hopfLevel_pigeonhole i j k).imp (congrArg _)
      (Or.imp (congrArg _) (congrArg _)),
    fun i j s t _ h => hopfShadow_transversal i j s t fun e => h (congrArg _ e)⟩

/-- The split link in the thickened sphere: two circles of latitude at level one half. -/
noncomputable def splitSphere : SurfaceLink :=
  spherePair splitS2 splitS2_mem_interior

/-- The two components of the split link: the circles of latitude `(4/5 cos t, 4/5 sin t, ±3/5)`
at the height one half. -/
theorem splitSphere_apply (i : Fin 2) (t : ℝ) :
    (splitSphere.proj i t).1 =
        !₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, if i = 0 then 3 / 5 else -(3 / 5)] ∧
      splitSphere.height i t = 1 / 2 :=
  ⟨rfl, rfl⟩

/-- The split link in the thickened sphere has a regular projection, without double points. -/
theorem isRegular_splitSphere : splitSphere.IsRegular :=
  ⟨fun i t => mfderiv_apply_one_ne_zero
      (mfderiv_latitude_ne_zero (4 / 5) (splitHeight i) (splitHeight_sq i) (by norm_num) t),
    fun _ _ _ _ _ _ _ _ => Or.inl rfl, fun _ _ _ _ _ h => absurd rfl h⟩

/-- The split link of the source in its two positions: in the thickened sphere `splitSphere` the
two circles lie in one connected surface, and in the pair `unknotsTwoSpheres` each of them has a
thickened sphere of its own.  Both links have two components; the first surface has one connected
component and the second one two, as many as the link. -/
theorem card_connectedComponents_split :
    (splitSphere.n = 2 ∧ Nat.card (ConnectedComponents splitSphere.S) = 1) ∧
      unknotsTwoSpheres.n = 2 ∧ Nat.card (ConnectedComponents unknotsTwoSpheres.S) = 2 := by
  refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
  · have h1 : Subsingleton (ConnectedComponents S2) := inferInstance
    have h2 : Nonempty (ConnectedComponents S2) := ⟨ConnectedComponents.mk (equator 0)⟩
    exact Nat.card_eq_one_iff_unique.2 ⟨h1, h2⟩
  · have hle := card_connectedComponents_le unknotsTwoSpheres
    have hfin : Finite (ConnectedComponents unknotsTwoSpheres.S) :=
      Finite.of_surjective _ (surjective_component unknotsTwoSpheres)
    have hne : (ConnectedComponents.mk (Sum.inl (equator 0)) : ConnectedComponents (S2 ⊕ S2)) ≠
        ConnectedComponents.mk (Sum.inr (equator 0)) := by
      intro h
      rw [ConnectedComponents.coe_eq_coe'] at h
      have hsub := (isClopen_range_inr (X := S2) (Y := S2)).connectedComponent_subset
        (Set.mem_range_self (equator 0))
      obtain ⟨x, hx⟩ := hsub h
      exact Sum.inr_ne_inl hx
    have hnt : Nontrivial (ConnectedComponents unknotsTwoSpheres.S) := ⟨⟨_, _, hne⟩⟩
    have := Finite.one_lt_card_iff_nontrivial.2 hnt
    change Nat.card (ConnectedComponents unknotsTwoSpheres.S) = 2
    have hn : unknotsTwoSpheres.n = 2 := rfl
    omega

/-- The torus with a small circle which bounds a disc, at level one half. -/
noncomputable def smallCircleTorus : SurfaceLink :=
  torusPair smallCircleLink smallCircleLink_mem_interior

/-- The projection of the knot over the small circle is `(e^{i cos t}, e^{i sin t})`, at the height
one half. -/
theorem smallCircleTorus_apply (t : ℝ) :
    smallCircleTorus.proj (0 : Fin 1) t =
        (Circle.exp (Real.cos t), Circle.exp (Real.sin t)) ∧
      smallCircleTorus.height (0 : Fin 1) t = 1 / 2 :=
  ⟨rfl, rfl⟩

/-- A simple closed curve on the torus which bounds a disc is a regular projection, without
double points. -/
theorem isRegular_smallCircleTorus : smallCircleTorus.IsRegular :=
  ⟨fun _ t => mfderiv_apply_one_ne_zero (mfderiv_torusSmallCircle_ne_zero t),
    fun _ _ _ _ _ _ _ _ => Or.inl rfl, fun _ _ _ _ _ h => absurd rfl h⟩

/-- The meridian knot in the thickened torus, at level one half. -/
noncomputable def meridianTorus : SurfaceLink :=
  torusPair torusMeridianLink torusMeridianLink_mem_interior

/-- A simple closed curve on the torus which does not bound a disc, the meridian, is a regular
projection, without double points. -/
theorem isRegular_meridianTorus : meridianTorus.IsRegular :=
  ⟨fun _ t => mfderiv_apply_one_ne_zero (mfderiv_torusMeridian_ne_zero t),
    fun _ _ _ _ _ _ _ _ => Or.inl rfl, fun _ _ _ _ _ h => absurd rfl h⟩

/-- A diagram on a compact surface with boundary is read on a closed surface which contains the
surface: the annulus `S¹ × [-1, 1]` embeds in the torus by `(z, x) ↦ (z, exp (i x))`, its core
circle `S¹ × {0}` is the projection of the meridian knot, and this projection is regular. -/
theorem isRegular_annulus_core :
    Topology.IsEmbedding
        (fun p : Circle × Set.Icc (-1 : ℝ) 1 => ((p.1, Circle.exp p.2) : Circle × Circle)) ∧
      (∀ i t, meridianTorus.proj i t = (Circle.exp t, Circle.exp 0)) ∧
      meridianTorus.IsRegular := by
  refine ⟨(Continuous.isClosedEmbedding ?_ ?_).isEmbedding,
    fun _ _ => Prod.ext rfl Circle.exp_zero.symm, isRegular_meridianTorus⟩
  · exact continuous_fst.prodMk
      (Circle.exp.continuous.comp (continuous_subtype_val.comp continuous_snd))
  · intro p q h
    have h' : ((p.1, Circle.exp p.2) : Circle × Circle) = (q.1, Circle.exp q.2) := h
    obtain ⟨h1, h3⟩ := Prod.mk.inj h'
    have h2 : (p.2 : ℝ) = q.2 :=
      eq_of_circleExp_eq_of_abs_le_one (abs_le.2 p.2.2) (abs_le.2 q.2.2) h3
    exact Prod.ext h1 (Subtype.ext h2)

/-- A knot in the thickened torus over a figure eight: its projection is the image of the figure
eight `(cos t, sin t cos t)` of the plane under the covering map `(x, y) ↦ (e^{ix}, e^{iy})`, and
its height is `1/2 + sin t / 4`. -/
noncomputable def eightTorus : SurfaceLink :=
  torusPair eightLink eightLink_mem_interior

/-- The projection and the height of the knot over the figure eight. -/
theorem eightTorus_apply (t : ℝ) :
    eightTorus.proj (0 : Fin 1) t =
        (Circle.exp (Real.cos t), Circle.exp (Real.sin t * Real.cos t)) ∧
      eightTorus.height (0 : Fin 1) t = 1 / 2 + Real.sin t / 4 :=
  ⟨rfl, rfl⟩

/-- The knot over the figure eight passes twice over the point `(1, 1)` of the torus, at the
parameters `π / 2` and `3π / 2` and at the heights `3/4` and `1/4`: its projection has a double
point, where the knot crosses itself. -/
theorem eightTorus_crossing :
    eightTorus.proj (0 : Fin 1) (Real.pi / 2) = (1, 1) ∧
      eightTorus.proj (0 : Fin 1) (3 * Real.pi / 2) = (1, 1) ∧
      eightTorus.height (0 : Fin 1) (Real.pi / 2) = 3 / 4 ∧
      eightTorus.height (0 : Fin 1) (3 * Real.pi / 2) = 1 / 4 := by
  have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  have hc : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hs : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (Circle.exp (Real.cos (Real.pi / 2)),
      Circle.exp (Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2))) = _
    rw [Real.cos_pi_div_two, mul_zero, Circle.exp_zero]
  · change (Circle.exp (Real.cos (3 * Real.pi / 2)),
      Circle.exp (Real.sin (3 * Real.pi / 2) * Real.cos (3 * Real.pi / 2))) = _
    rw [hc, mul_zero, Circle.exp_zero]
  · change 1 / 2 + Real.sin (Real.pi / 2) / 4 = 3 / 4
    rw [Real.sin_pi_div_two]
    norm_num
  · change 1 / 2 + Real.sin (3 * Real.pi / 2) / 4 = 1 / 4
    rw [hs]
    norm_num

/-- A knot whose projection crosses itself has a regular projection when the crossing is
transversal: the knot over the figure eight, with one double point. -/
theorem isRegular_eightTorus : eightTorus.IsRegular :=
  ⟨fun _ t => mfderiv_torusEight_apply_one_ne_zero t,
    fun _ _ _ _ _ _ h₁ h₂ => (slowLevel_pigeonhole_of_torusEight_eq h₁ h₂).imp
      (congrArg fun z : unitInterval => (z : ℝ))
      (Or.imp (congrArg fun z : unitInterval => (z : ℝ))
        (congrArg fun z : unitInterval => (z : ℝ))),
    fun _ _ _ _ h hne => torusEight_transversal h fun e =>
      hne (congrArg (fun z : unitInterval => (z : ℝ)) e)⟩

/-- Two copies of the equator of the sphere, at levels one third and two thirds. -/
noncomputable def stackedSphere : SurfaceLink :=
  spherePair stackedS2 stackedS2_mem_interior

/-- The two components of the stacked equators: the equator `(cos t, sin t, 0)` at the heights
`1/3` and `2/3`. -/
theorem stackedSphere_apply (i : Fin 2) (t : ℝ) :
    (stackedSphere.proj i t).1 = !₂[Real.cos t, Real.sin t, 0] ∧
      stackedSphere.height i t = if i = 0 then 1 / 3 else 2 / 3 := by
  constructor
  · change !₂[1 * Real.cos t, 1 * Real.sin t, 0] = _
    rw [one_mul, one_mul]
  · fin_cases i <;> rfl

/-- A projection in which two branches are tangent where they meet is not regular: two copies of
the equator at different levels. -/
theorem not_isRegular_stackedSphere : ¬ stackedSphere.IsRegular := by
  intro h
  refine not_linearIndependent_pair_self (E := EuclideanSpace ℝ (Fin 2)) _
    (h.2.2 (0 : Fin 2) (1 : Fin 2) 0 0 rfl ?_)
  change ((third : unitInterval) : ℝ) ≠ (twoThirds : unitInterval)
  norm_num [third, twoThirds]

/-- Two circles of latitude of the sphere at the heights `1 / √2` and `-1 / √2`, at levels one
third and two thirds. -/
noncomputable def spreadSphere : SurfaceLink :=
  spherePair (spreadS2 1) (spreadS2_mem_interior 1)

/-- The heights of the two circles. -/
theorem spreadSphere_proj_apply_two (i : Fin 2) (t : ℝ) :
    (spreadSphere.proj i t).1 2 = (if i = 0 then 1 else -1) * (Real.sqrt 2)⁻¹ := by
  have h : (spreadSphere.proj i t).1 2 = spreadHeight i 1 :=
    latitude_coord_two (spreadRadius 1) (spreadHeight i 1) (spread_sq i 1) t
  rw [h, spreadHeight]
  norm_num

/-- Two circles of latitude at different heights and at different levels have a regular
projection, without double points. -/
theorem isRegular_spreadSphere : spreadSphere.IsRegular := by
  have hij : ∀ {i j : Fin 2} {s t : ℝ}, spreadSphere.proj i s = spreadSphere.proj j t → i = j :=
    fun h => spreadS2_index_eq one_ne_zero h
  refine ⟨fun i t => mfderiv_apply_one_ne_zero (mfderiv_spreadS2_fst_ne_zero 1 i t),
    fun i j k s t u h₁ _ => Or.inl ?_, fun i j s t h hne => absurd ?_ hne⟩
  · obtain rfl := hij h₁
    rfl
  · obtain rfl := hij h
    rfl

/-- General position in an example: the two stacked equators, whose projection is not regular,
are isotopic in the thickened sphere to a link whose projection is regular; the isotopy moves the
two circles apart, to different latitudes. -/
theorem exists_isotopic_isRegular_stackedSphere :
    ¬ stackedSphere.IsRegular ∧
      ∃ (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 2)
        (h : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1),
        Knot.Link.IsotopicB stackedSphere.link L ∧ (spherePair L h).IsRegular :=
  ⟨not_isRegular_stackedSphere, spreadS2 1, spreadS2_mem_interior 1, isotopic_stackedS2_spreadS2,
    isRegular_spreadSphere⟩

/-- The meridian, the longitude and the diagonal of the torus at three different levels. -/
noncomputable def tripleTorusPair : SurfaceLink :=
  torusPair tripleTorus tripleTorus_mem_interior

/-- The three components: the meridian at the height `2/3`, the longitude at the height `1/3`
and the diagonal at the height `1/2`. -/
theorem tripleTorusPair_apply (t : ℝ) :
    (tripleTorusPair.proj (0 : Fin 3) t = (Circle.exp t, 1) ∧
        tripleTorusPair.height (0 : Fin 3) t = 2 / 3) ∧
      (tripleTorusPair.proj (1 : Fin 3) t = (1, Circle.exp t) ∧
        tripleTorusPair.height (1 : Fin 3) t = 1 / 3) ∧
      tripleTorusPair.proj (2 : Fin 3) t = (Circle.exp t, Circle.exp t) ∧
        tripleTorusPair.height (2 : Fin 3) t = 1 / 2 :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- A projection with a triple point is not regular, even if the three branches are pairwise
transversal. -/
theorem not_isRegular_tripleTorusPair : ¬ tripleTorusPair.IsRegular := by
  intro h
  have h1 := h.2.1 (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) 0 0 0
    ((tripleShadow_zero 0).trans (tripleShadow_zero 1).symm)
    ((tripleShadow_zero 1).trans (tripleShadow_zero 2).symm)
  change ((twoThirds : unitInterval) : ℝ) = (third : unitInterval) ∨
    ((third : unitInterval) : ℝ) = (half : unitInterval) ∨
    ((twoThirds : unitInterval) : ℝ) = (half : unitInterval) at h1
  norm_num [third, half, twoThirds] at h1

/-- The knot over the meridian of the torus run at variable speed. -/
noncomputable def slowMeridianPair : SurfaceLink :=
  torusPair slowMeridianLink slowMeridianLink_mem_interior

/-- The projection of the knot over the slow meridian is `(e^{i (t - sin t)}, 1)`, and its height
is `1/2 + sin t / 4`. -/
theorem slowMeridianPair_apply (t : ℝ) :
    slowMeridianPair.proj (0 : Fin 1) t = (Circle.exp (t - Real.sin t), 1) ∧
      slowMeridianPair.height (0 : Fin 1) t = 1 / 2 + Real.sin t / 4 :=
  ⟨rfl, rfl⟩

/-- The projection of the slow meridian is stationary at the parameter `0`, where its tangent
vector vanishes. -/
theorem tangent_slowMeridianPair_zero : slowMeridianPair.tangent (0 : Fin 1) 0 = 0 :=
  mfderiv_slowMeridian_zero

/-- A projection with a stationary point is not regular: the projected curve is not immersed at
the parameter `0`. -/
theorem not_isRegular_slowMeridianPair : ¬ slowMeridianPair.IsRegular :=
  fun h => h.1 (0 : Fin 1) 0 tangent_slowMeridianPair_zero

/-- A knot in the thickened torus whose projection touches itself: the projection is the image
under the covering map `(x, y) ↦ (e^{ix}, e^{iy})` of the closed curve `(sin t, sin² t cos t)` of
the plane, whose two branches at the origin are the parabolas `y = x²` and `y = -x²`, and the
height is `1/2 + cos t / 4`. -/
noncomputable def kissTorus : SurfaceLink :=
  torusPair kissLink kissLink_mem_interior

/-- The projection and the height of the knot whose projection touches itself. -/
theorem kissTorus_apply (t : ℝ) :
    kissTorus.proj (0 : Fin 1) t =
        (Circle.exp (Real.sin t), Circle.exp (Real.sin t ^ 2 * Real.cos t)) ∧
      kissTorus.height (0 : Fin 1) t = 1 / 2 + Real.cos t / 4 :=
  ⟨rfl, rfl⟩

/-- The knot passes twice over the point `(1, 1)` of the torus, at the parameters `0` and `π` and
at the heights `3/4` and `1/4`, and there the tangent vectors of the two branches of its
projection are opposite. -/
theorem kissTorus_contact :
    kissTorus.proj (0 : Fin 1) 0 = (1, 1) ∧ kissTorus.proj (0 : Fin 1) Real.pi = (1, 1) ∧
      kissTorus.height (0 : Fin 1) 0 = 3 / 4 ∧ kissTorus.height (0 : Fin 1) Real.pi = 1 / 4 ∧
      kissTorus.tangent (0 : Fin 1) Real.pi = -kissTorus.tangent (0 : Fin 1) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (Circle.exp (Real.sin 0), Circle.exp (Real.sin 0 ^ 2 * Real.cos 0)) = _
    rw [Real.sin_zero, zero_pow two_ne_zero, zero_mul, Circle.exp_zero]
  · change (Circle.exp (Real.sin Real.pi),
      Circle.exp (Real.sin Real.pi ^ 2 * Real.cos Real.pi)) = _
    rw [Real.sin_pi, zero_pow two_ne_zero, zero_mul, Circle.exp_zero]
  · change 1 / 2 + Real.cos 0 / 4 = 3 / 4
    rw [Real.cos_zero]
    norm_num
  · change 1 / 2 + Real.cos Real.pi / 4 = 1 / 4
    rw [Real.cos_pi]
    norm_num
  · exact mfderiv_torusKiss_pi.trans (congrArg Neg.neg mfderiv_torusKiss_zero.symm)

/-- A projection which touches itself is not regular, although the projected curve is immersed
and has no triple point: where the two branches meet, their tangent vectors are linearly
dependent. -/
theorem not_isRegular_kissTorus : ¬ kissTorus.IsRegular := by
  intro h
  obtain ⟨h0, hpi, hz0, hzpi, ht⟩ := kissTorus_contact
  have h1 := h.2.2 (0 : Fin 1) (0 : Fin 1) 0 Real.pi (h0.trans hpi.symm)
    (by rw [hz0, hzpi]; norm_num)
  refine not_linearIndependent_pair_neg
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (kissTorus.tangent (0 : Fin 1) 0)
    (linearIndependent_pair_congr (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      rfl ht.symm h1)

end RegularExamples

end Sanity

end SurfaceLink

end Virtual
