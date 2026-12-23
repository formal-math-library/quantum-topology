import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ChangeLagrangian
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion

/-!
# The parts of a decorated surface in clopen sets

A clopen set of a decorated surface carries the points and base points in it and the class
restricted to it. Two complementary parts, with any Lagrangians, make up the surface with some
Lagrangian.

## Main definitions

* `Canon.DecoratedSurface.part`

## Main results

* `Canon.DecoratedSurface.exists_relabelling_parts`
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r) (U : Opens S.surface.carrier)
  (hU : IsClosed (U : Set S.surface.carrier))

/-- The numbering of the marked points in `U`. -/
def partPoint : Fin (Nat.card {i : Fin S.numPoints // (S.point i).proj ∈ U}) ≃
    {i : Fin S.numPoints // (S.point i).proj ∈ U} :=
  (Finite.equivFin _).symm

/-- The marked points in `U`, as points of `U`. -/
def partFramedPoint (i : Fin (Nat.card {i : Fin S.numPoints // (S.point i).proj ∈ U})) :
    TangentBundle (𝓡 2) U :=
  ⟨⟨(S.point (S.partPoint U i)).proj, (S.partPoint U i).2⟩, (S.point (S.partPoint U i)).2⟩

lemma mem_range_partFramedPoint {x : U} :
    x ∈ range (fun i ↦ (S.partFramedPoint U i).proj) ↔ (x : S.surface.carrier) ∈ S.points := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, hi⟩
    refine ⟨(S.partPoint U).symm ⟨i, by simp only at hi; rw [hi]; exact x.2⟩, Subtype.ext ?_⟩
    simpa [partFramedPoint] using hi

/-- The inclusion of the part, off the marked points. -/
def partInclusion : C(↥(range fun i ↦ (S.partFramedPoint U i).proj)ᶜ, S.Punctured) :=
  ⟨fun x ↦ ⟨x.1.1, fun h ↦ x.2 ((S.mem_range_partFramedPoint U).2 h)⟩, by fun_prop⟩

variable {m : ℕ} (b : Fin m → Fin S.numComponents) (hb : Injective b)
  (hbU : ∀ i, S.basePoint i ∈ U ↔ i ∈ range b)

/-- The part of a decorated surface in a clopen set, with the given base points and Lagrangian.
The class is the restriction. -/
@[reducible]
def part (L : Submodule ℝ (RealFirstCohomology (S.surface.part U hU).carrier))
    (hL : IsLagrangian (S.surface.part U hU).cupForm L) : DecoratedSurface r where
  surface := S.surface.part U hU
  lagrangian := L
  isLagrangian := hL
  numComponents := m
  basePoint k := ⟨S.basePoint (b k), (hbU _).2 (mem_range_self k)⟩
  bijective_component := by
    refine ⟨fun k l h ↦ hb (S.bijective_component.1
      (congrArg continuous_subtype_val.connectedComponentsMap h)), fun c ↦ ?_⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi⟩ := S.bijective_component.2 (ConnectedComponents.mk (x : S.surface.carrier))
    have hc := ConnectedComponents.coe_eq_coe'.1 hi
    have hsub : connectedComponent (x : S.surface.carrier) ⊆ U :=
      IsClopen.connectedComponent_subset ⟨hU, U.isOpen⟩ x.2
    obtain ⟨k, rfl⟩ := (hbU i).1 (hsub hc)
    refine ⟨k, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    have hpre : IsPreconnected
        (Subtype.val ⁻¹' connectedComponent (x : S.surface.carrier) : Set U) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      erw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hsub]
      exact isPreconnected_connectedComponent
    exact hpre.subset_connectedComponent mem_connectedComponent hc
  numPoints := _
  point := S.partFramedPoint U
  vector_ne_zero i := S.vector_ne_zero _
  injective_point i j h := (S.partPoint U).injective (Subtype.ext
    (S.injective_point (congrArg Subtype.val h)))
  point_ne_basePoint i k h := S.point_ne_basePoint _ _ (congrArg Subtype.val h)
  sign i := S.sign (S.partPoint U i)
  colour i := S.colour (S.partPoint U i)
  omega := RelativeCohomologyOne.map (S.partInclusion U)
    (s := Subtype.val ⁻¹' range fun k ↦ (⟨S.basePoint (b k), (hbU _).2 (mem_range_self k)⟩ : U))
    (by rintro x ⟨k, hk⟩; exact ⟨b k, congrArg Subtype.val hk⟩) S.omega
  omega_meridian i γ := by
    rintro ⟨φ, hφ, hinj, hor, hP, h0, hw⟩
    refine (congrArg (fun d ↦ UnrolledWeightModule.weightDegree (_ • d) _)
      ((RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans
        (congrArg _ (singularHomologyMap_loopHomologyClass _ _)))).mpr ?_
    have hl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → S.surface.carrier) :=
      fun x ↦ U.isLocalDiffeomorph_val x
    have hor' : IsOrientationPreserving (standardOrientation 2) S.surface.orientation
        (Subtype.val ∘ φ) :=
      IsOrientationPreserving.comp (S.surface.orientation.isOrientationPreserving_restrict U) hor
        (hl.mdifferentiable (by simp)) fun x ↦ (hφ x).mdifferentiableAt (by simp)
    exact S.omega_meridian (S.partPoint U i) _ ⟨Subtype.val ∘ φ,
      fun x ↦ (hφ x).comp (K := 𝓡 2) (P := S.surface.carrier) (hl _),
      Subtype.val_injective.comp hinj, hor',
      fun x ↦ (S.mem_range_partFramedPoint U).symm.trans (hP x),
      congrArg Subtype.val h0, fun w ↦ congrArg Subtype.val (hw w)⟩

variable {S U} {V : Opens S.surface.carrier} {hV : IsClosed (V : Set S.surface.carrier)}

/-- Two complementary parts with any Lagrangians make up the surface with some Lagrangian. -/
theorem exists_relabelling_parts (hUV : IsCompl (U : Set S.surface.carrier) (V : Set _))
    {n : ℕ} (c : Fin n → Fin S.numComponents) (hc : Injective c)
    (hcV : ∀ i, S.basePoint i ∈ V ↔ i ∈ range c) (L₀ hL₀ L₁ hL₁) :
    ∃ (L : Submodule ℝ (RealFirstCohomology S.surface.carrier))
      (hL : IsLagrangian S.surface.cupForm L)
      (e : Relabelling ((S.part U hU b hb hbU L₀ hL₀).disjointUnion
        (S.part V hV c hc hcV L₁ hL₁)) (S.withLagrangian L hL)),
      (∀ x, e.toDiffeomorph (Sum.inl x) = x.1) ∧ ∀ x, e.toDiffeomorph (Sum.inr x) = x.1 := by
  set S₀ := S.part U hU b hb hbU L₀ hL₀
  set S₁ := S.part V hV c hc hcV L₁ hL₁
  obtain ⟨φ, hφ, hor⟩ := S.surface.exists_diffeomorph_parts hU hV hUV
  have hl : ∀ x, φ (Sum.inl x) = x.1 := fun x ↦ congrFun hφ _
  have hr : ∀ x, φ (Sum.inr x) = x.1 := fun x ↦ congrFun hφ _
  have hcases : ∀ x : S.surface.carrier, x ∈ U ∨ x ∈ V := fun x ↦
    hUV.codisjoint.eq_top.ge (mem_univ x)
  let F : RealFirstCohomology (S₀.disjointUnion S₁).surface.carrier ≃ₗ[ℝ]
      RealFirstCohomology S.surface.carrier :=
    LinearEquiv.ofLinearMap (RealFirstCohomology.map ⟨φ.symm, φ.symm.continuous⟩)
      (RealFirstCohomology.map ⟨φ, φ.continuous⟩)
      (LinearMap.ext (RealFirstCohomology.map_map_of_leftInverse _ ⟨φ, φ.continuous⟩
        φ.apply_symm_apply))
      (LinearMap.ext (RealFirstCohomology.map_map_of_leftInverse _
        ⟨φ.symm, φ.symm.continuous⟩ φ.symm_apply_apply))
  let L := (S₀.disjointUnion S₁).lagrangian.map F.toLinearMap
  have hL : IsLagrangian S.surface.cupForm L := by
    ext v
    obtain ⟨u, rfl⟩ := F.surjective v
    have hform : ∀ a b, S.surface.cupForm (F a) (F b) =
        (S₀.disjointUnion S₁).surface.cupForm a b :=
      ClosedOrientedManifold.cupForm_map φ hor
    conv_rhs => rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    conv_rhs => rw [← (S₀.disjointUnion S₁).isLagrangian]
    simp only [LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun h a ha ↦ (hform a u).symm.trans (h _ (Submodule.mem_map_of_mem ha)), ?_⟩
    rintro h _ ⟨a, ha, rfl⟩
    exact (hform a u).trans (h a ha)
  -- the points
  have hpt : ∀ p, ∃! i, S.point i = (⟨φ ((S₀.disjointUnion S₁).point p).proj,
      ((S₀.disjointUnion S₁).point p).2⟩ : TangentBundle (𝓡 2) S.surface.carrier) ∧
      S.sign i = (S₀.disjointUnion S₁).sign p ∧ S.colour i = (S₀.disjointUnion S₁).colour p := by
    intro p
    obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective p
    · rw [disjointUnion_point_inl, disjointUnion_sign, disjointUnion_colour]
      refine ⟨S.partPoint U a, ⟨?_, rfl, rfl⟩, fun j hj ↦ S.injective_point ?_⟩
      · exact Bundle.TotalSpace.ext (hl (S₀.point a).proj).symm HEq.rfl
      · exact (congrArg Bundle.TotalSpace.proj hj.1).trans (hl _)
    · rw [disjointUnion_point_inr, disjointUnion_sign, disjointUnion_colour]
      refine ⟨S.partPoint V a, ⟨?_, rfl, rfl⟩, fun j hj ↦ S.injective_point ?_⟩
      · exact Bundle.TotalSpace.ext (hr (S₁.point a).proj).symm HEq.rfl
      · exact (congrArg Bundle.TotalSpace.proj hj.1).trans (hr _)
  choose f hf _ using hpt
  have hfb : Bijective f := by
    refine ⟨fun p q e ↦ (S₀.disjointUnion S₁).injective_point (φ.injective ?_), fun i ↦ ?_⟩
    · exact (congrArg Bundle.TotalSpace.proj ((hf p).1.symm.trans
        ((congrArg S.point e).trans (hf q).1)))
    · rcases hcases (S.point i).proj with h | h
      · refine ⟨finSumFinEquiv (Sum.inl ((S.partPoint U).symm ⟨i, h⟩)), S.injective_point ?_⟩
        refine (congrArg Bundle.TotalSpace.proj (hf _).1).trans ?_
        rw [disjointUnion_point_inl]
        refine (hl _).trans ?_
        simp [S₀, part, partFramedPoint]
      · refine ⟨finSumFinEquiv (Sum.inr ((S.partPoint V).symm ⟨i, h⟩)), S.injective_point ?_⟩
        refine (congrArg Bundle.TotalSpace.proj (hf _).1).trans ?_
        rw [disjointUnion_point_inr]
        refine (hr _).trans ?_
        simp [S₁, part, partFramedPoint]
  have hdiff : ∀ p, differential (𝓡 2) (𝓡 2) φ ((S₀.disjointUnion S₁).point p).proj
      ((S₀.disjointUnion S₁).point p).2 = ((S₀.disjointUnion S₁).point p).2 := by
    intro p
    have hd := φ.mdifferentiable (by simp)
    obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective p
    · rw [disjointUnion_point_inl]
      refine (differential_sum_inl hd _ _).trans ?_
      rw [show ⇑φ ∘ Sum.inl = Subtype.val from funext hl, differential,
        mfderiv_subtypeVal_opens]
      rfl
    · rw [disjointUnion_point_inr]
      refine (differential_sum_inr hd _ _).trans ?_
      rw [show ⇑φ ∘ Sum.inr = Subtype.val from funext hr, differential,
        mfderiv_subtypeVal_opens]
      rfl
  -- the base points
  have hbase : φ '' range (S₀.sumBasePoint S₁) = range S.basePoint := by
    rw [range_sumBasePoint, image_union, image_image, image_image]
    simp only [hl, hr]
    refine Subset.antisymm ?_ ?_
    · rintro _ (⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩)
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    · rintro _ ⟨i, rfl⟩
      rcases hcases (S.basePoint i) with h | h
      · obtain ⟨k, rfl⟩ := (hbU i).1 h
        exact .inl ⟨_, ⟨k, rfl⟩, rfl⟩
      · obtain ⟨k, rfl⟩ := (hcV i).1 h
        exact .inr ⟨_, ⟨k, rfl⟩, rfl⟩
  have hpts : φ '' (S₀.disjointUnion S₁).points = S.points := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨f p, congrArg Bundle.TotalSpace.proj (hf p).1⟩
    · rintro _ ⟨i, rfl⟩
      obtain ⟨p, rfl⟩ := hfb.2 i
      exact ⟨_, ⟨p, rfl⟩, (congrArg Bundle.TotalSpace.proj (hf p).1).symm⟩
  refine ⟨L, hL,
    { toDiffeomorph := φ
      preserves := hor
      pointEquiv := Equiv.ofBijective f hfb
      range_basePoint := hbase
      point_eq := fun p ↦ (hf p).1.trans
        (Bundle.TotalSpace.ext rfl (heq_of_eq (hdiff p).symm))
      sign_eq := fun p ↦ (hf p).2.1
      colour_eq := fun p ↦ (hf p).2.2
      omega_eq := ?_
      lagrangian_eq := Submodule.map_equiv_eq_comap_symm F _ }, hl, hr⟩
  intro g hg hgφ
  let k : C((S₀.disjointUnion S₁).Punctured, S.Punctured) :=
    ⟨fun x ↦ ⟨φ x.1, fun h ↦ x.2 (φ.injective.mem_set_image.1 (hpts.symm.subset h))⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k (S₀.disjointUnion S₁).baseSet S.baseSet := fun x hx ↦
    hbase.subset (mem_image_of_mem _ hx)
  have hsum : RelativeCohomologyOne.map k hk S.omega = (S₀.disjointUnion S₁).omega := by
    refine map_eq_disjointUnion_omega _ k hk (fun j hj e ↦ ?_) fun j hj e ↦ ?_
    · exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun x ↦ Subtype.ext
        ((e x).choose_spec ▸ hl x.1)) _ _ _
    · exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun x ↦ Subtype.ext
        ((e x).choose_spec ▸ hr x.1)) _ _ _
  rw [← hsum, RelativeCohomologyOne.map_map]
  exact map_omega_of_val _ _ fun x ↦ (congrArg φ (hgφ x)).trans (φ.apply_symm_apply _)

end Canon.DecoratedSurface

end
