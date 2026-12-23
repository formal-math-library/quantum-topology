/-
Tests of piecewise linear extended surfaces and their morphisms: the disc, the torus, two discs,
the empty surface; maps that are not homeomorphisms of extended surfaces; isotopy.
-/
import Canon.Models.PLExtendedSurfaceDiscMappingClass
import Canon.Lemmas.ExtendedSurface.Triangle
import Canon.Models.PLExtendedSurface
import Canon.Topology.PiecewiseLinear.ExtendedSurface
import Canon.Lemmas.SimplicialComplex.TriangleBoundaryCircle
import Canon.Lemmas.Topology.LogChange
import Canon.Models.PLTorus.PolygonSphere

noncomputable section

namespace PLExtendedSurfaceSanity

open Geometry Geometry.SimplicialComplex Set Topology Given_8f384dc2 PLExtendedSurfaceModel
open LagrangianTorusModel CategoryTheory AlgebraicTopology

/-! ### Homology helpers -/

/-- Homotopic maps induce the same map on first homology. -/
theorem realH1Map_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) : realH1Map f = realH1Map g := by
  unfold realH1Map
  exact congrArg ModuleCat.Hom.hom (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of ℝ ℝ) 1)

/-- The first homology of a space with a contraction vanishes. -/
theorem subsingleton_realH1 {X : Type} [TopologicalSpace X] (x₀ : X)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)) : Subsingleton (realH1 X) := by
  have h0 : Subsingleton (realH1 PUnit) :=
    ModuleCat.subsingleton_of_isZero
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℝ) 1 (ModuleCat.of ℝ ℝ) (TopCat.of PUnit) one_ne_zero)
  have key : ∀ z : realH1 X, z = 0 := fun z => by
    have h1 : realH1Map (ContinuousMap.id X) z = z := by rw [realH1Map_id]; rfl
    rw [← h1, realH1Map_eq_of_homotopy H,
      show ContinuousMap.const X x₀ =
        (ContinuousMap.const PUnit x₀).comp (ContinuousMap.const X PUnit.unit) from rfl,
      realH1Map_comp, LinearMap.comp_apply,
      Subsingleton.elim (realH1Map (ContinuousMap.const X PUnit.unit) z) 0, map_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-! ### Extended surfaces -/

open scoped Classical in
theorem disc_space : (Cap.canon (Cap.TD.map Cap.tri)).space = Cap.hullSet Finset.univ := by
  rw [Cap.canon_space]
  ext x
  simp [Cap.TD, Cap.tri, show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ from by decide]

/-- The first homology of the disc vanishes, so `L = 0`: the example `(D², 0)`. -/
theorem disc_lagrangian : disc.lagrangian = ⊥ ∧ Nonempty (disc.boundaryIndex ≃ Fin 1) := by
  have hc : Convex ℝ (Cap.canon (Cap.TD.map Cap.tri)).space :=
    disc_space ▸ Cap.hullSet_convex _
  have hx₀ : Cap.bv (0 : Fin 3) ∈ (Cap.canon (Cap.TD.map Cap.tri)).space := by
    rw [disc_space]
    exact ⟨fun i => by rw [Cap.bv_apply]; split_ifs <;> norm_num, by simp [Cap.bv_apply],
      fun i hi => absurd (Finset.mem_univ i) hi⟩
  have := subsingleton_realH1 (X := disc.carrier) ⟨_, hx₀⟩
    { toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : Cap.E 3) + (p.1 : ℝ) • Cap.bv 0,
        hc p.2.2 hx₀ (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by simp) }
  exact ⟨Submodule.eq_bot_iff _ |>.2 fun x _ => Subsingleton.elim _ _, ⟨Equiv.refl _⟩⟩

/-- The torus is an extended surface without boundary whose Lagrangian is a proper line. -/
theorem torus_lagrangian : IsEmpty torus.boundaryIndex ∧ torus.lagrangian ≠ ⊥ ∧
    torus.lagrangian ≠ ⊤ :=
  ⟨⟨fun i : Empty => i.elim⟩, PLTorusModel.meridianLine_ne.1, PLTorusModel.meridianLine_ne.2⟩

open scoped Classical in
/-- A form satisfying the crossing law of a triangulation and vanishing on a subspace makes the
subspace isotropic. -/
theorem isIsotropic_of_law {X : Type} [TopologicalSpace X] {P : PLManifold 2 X}
    {o : P.complex.Orientation 2} {ω : LinearMap.BilinForm ℝ (realH1 X)}
    (hω : PLIntersection.IsPLIntersectionForm P o ω) {V : Submodule ℝ (realH1 X)}
    (hV : ∀ x ∈ V, ∀ y ∈ V, ω x y = 0) : PLIntersection.IsIsotropic P o V :=
  fun c hc d hd hcm hdm => (hω c hc d hd).symm.trans (hV _ hcm _ hdm)

open scoped Classical in
/-- Not every subspace is isotropic: the whole homology of the torus is not. -/
theorem not_isIsotropic_top :
    ¬ PLIntersection.IsIsotropic torus.pl torus.orientation ⊤ := fun h => by
  obtain ⟨c, d, hc, hd, hne⟩ := exists_crossing_ne_zero torusData.K torusData.faces
    torusData.manifold torusData.coords torusData.angle torusData.orientation torusData.positive
  exact hne (h c hc d hd Submodule.mem_top Submodule.mem_top)

open scoped Classical in
/-- The zero subspace of the homology of the torus is isotropic without being Lagrangian. -/
theorem bot_not_lagrangian : PLIntersection.IsIsotropic torus.pl torus.orientation ⊥ ∧
    ¬ Maximal (PLIntersection.IsIsotropic torus.pl torus.orientation) ⊥ := by
  refine ⟨isIsotropic_of_law torusData.law fun x hx y _ => ?_, fun h => ?_⟩
  · simp [show x = 0 from (Submodule.mem_bot ℝ).1 hx]
  · exact torus_lagrangian.2.1 (le_bot_iff.1 (h.2 torus.isLagrangian.1 bot_le))

open scoped Classical in
/-- On the torus, isotropic means that the intersection form vanishes. -/
theorem isIsotropic_iff (V : Submodule ℝ (realH1 torus2)) :
    PLIntersection.IsIsotropic torus.pl torus.orientation V ↔
      ∀ x ∈ V, ∀ y ∈ V, torusH1Form x y = 0 := by
  refine ⟨fun h x hx y hy => by_contra fun hne => not_isIsotropic_top ?_,
    fun h => isIsotropic_of_law torusData.law h⟩
  suffices hV : V = ⊤ from hV ▸ h
  have : FiniteDimensional ℝ (realH1 torus2) :=
    Module.finite_of_finrank_pos (by rw [finrank_realH1_torus2]; norm_num)
  have hx0 : x ≠ 0 := fun h0 => hne (by simp [h0])
  have hlt : ℝ ∙ x < V := lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
    fun he => by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (he ▸ hy)
      exact hne (by rw [← hr, map_smul, torusH1Form_isAlt x, smul_zero])
  have h1 : Module.finrank ℝ (ℝ ∙ x) = 1 := finrank_span_singleton hx0
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  have h3 := (Submodule.finrank_le V).trans_eq finrank_realH1_torus2
  exact Submodule.eq_top_of_finrank_eq (by rw [finrank_realH1_torus2]; omega)

/-- An extended surface is compact. -/
theorem compactSpace_carrier (Y : PLExtendedSurface) : CompactSpace Y.carrier := by
  have hK : IsCompact Y.pl.complex.space := by
    rw [SimplicialComplex.space]
    exact Y.pl.isCombinatorialManifoldWithBoundary.1.isCompact_biUnion
      fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have := isCompact_iff_compactSpace.1 hK
  exact Y.pl.homeo.compactSpace

open scoped Classical in
/-- The parameterisation must respect the boundary orientation: no extended surface has the
triangle and orientation of the disc with the circle run backwards. -/
theorem not_reversed (Y : PLExtendedSurface) (hc : Y.carrier = disc.carrier)
    (ht : HEq Y.topologicalSpace disc.topologicalSpace) (hp : HEq Y.pl disc.pl)
    (ho : HEq Y.orientation disc.orientation) (i : Y.boundaryIndex) :
    ¬ ∀ s t : stdPLCircle,
      (t : Fin (2 + 1) →₀ ℝ) = Finsupp.equivMapDomain (Equiv.swap 1 2) (s : Fin (2 + 1) →₀ ℝ) →
      HEq (Y.param i s) (disc.param 0 t) := by
  obtain ⟨carrier, pl, o, bI, param, ppl, pdis, pbd, por, L, hL⟩ := Y
  subst hc ht hp ho
  intro hrev
  obtain ⟨S, hcov, hS⟩ := por i
  obtain ⟨xy, hxy, -⟩ := hcov ⟨Finsupp.single 0 1, (Cap.mem_stdBoundary2 _).2
    ⟨fun k => by rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp, 1, by simp⟩⟩
  obtain ⟨⟨j, a, b, ha, hab, hb, hx, hy⟩, q, p, r, hpos, -, a', b', -, hab', -, hx', hy'⟩ :=
    hS xy hxy
  obtain ⟨g, hg, hgs⟩ := Cap.oFun_ne_zero (L := Cap.TD.map Cap.tri) (pz := Cap.posD)
    (f := ![q, p, r]) (by rw [show Cap.oFun _ _ ![q, p, r] = 1 from hpos]; norm_num)
  rw [show Cap.oFun (Cap.TD.map Cap.tri) Cap.posD ![q, p, r] = 1 from hpos] at hgs
  unfold Cap.sgn at hgs
  rw [Cap.sgn3_eq_sgnB] at hgs
  have hp' : p = Cap.bv (g 1) := congrFun hg 1
  have hr' : r = Cap.bv (g 2) := congrFun hg 2
  have key : ∀ x : stdPLCircle, ∀ k : Fin 3,
      (disc.pl.homeo.symm (param i x) : Cap.E 3) k =
        (x : Fin (2 + 1) →₀ ℝ) (Equiv.swap 1 2 k) := by
    intro x k
    have hmem : Finsupp.equivMapDomain (Equiv.swap 1 2) (x : Fin (2 + 1) →₀ ℝ) ∈
        (stdSimplexBoundary 2).space := by
      obtain ⟨h0, h1, l, hl⟩ := (Cap.mem_stdBoundary2 _).1 x.2
      refine (Cap.mem_stdBoundary2 _).2 ⟨fun m => h0 _, ?_, Equiv.swap 1 2 l, ?_⟩
      · simp only [Finsupp.equivMapDomain_apply]
        rwa [Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2).symm (fun m => (x : Fin (2 + 1) →₀ ℝ) m)]
      · simp [hl]
    have he : param i x = disc.param 0 ⟨_, hmem⟩ := eq_of_heq (hrev x ⟨_, hmem⟩ rfl)
    rw [he]
    show (Cap.Pm (Cap.circD 0) _) k = _
    rw [show k = Cap.circD 0 k from by fin_cases k <;> rfl,
      Cap.Pm_coord _ (by decide) _ k]
    simp [Finsupp.equivMapDomain_apply, show Cap.circD 0 k = k from by fin_cases k <;> rfl]
  have hcyc : ∀ a b c : Fin 3, Cap.sgnB Cap.TD Cap.posD a b c = 1 → c = b + 1 := by
    decide +kernel
  have h2 := hcyc _ _ _ hgs
  have ex : ∀ k, (xy.1 : Fin (2 + 1) →₀ ℝ) (Equiv.swap 1 2 k) =
      AffineMap.lineMap (Cap.bv (g 1) : Cap.E 3) (Cap.bv (g 1 + 1)) a' k := fun k => by
    rw [← key, hx', hp', hr', h2]
  have ey : ∀ k, (xy.2 : Fin (2 + 1) →₀ ℝ) (Equiv.swap 1 2 k) =
      AffineMap.lineMap (Cap.bv (g 1) : Cap.E 3) (Cap.bv (g 1 + 1)) b' k := fun k => by
    rw [← key, hy', hp', hr', h2]
  rw [hx] at ex
  rw [hy] at ey
  have ex0 := ex 0
  have ex1 := ex 1
  have ex2 := ex 2
  have ey0 := ey 0
  have ey1 := ey 1
  have ey2 := ey 2
  generalize g 1 = m at ex0 ex1 ex2 ey0 ey1 ey2
  fin_cases m <;> fin_cases j <;>
    simp [AffineMap.lineMap_apply_module, Cap.bv_apply, Equiv.swap_apply_def] at ex0 ex1 ex2 ey0 ey1 ey2 <;>
    linarith

open scoped Classical in
/-- A surface with boundary carries a parameterised circle. -/
theorem nonempty_boundaryIndex (Y : PLExtendedSurface)
    (hb : ∃ x : Y.pl.complex.space, (x : EuclideanSpace ℝ (Fin Y.pl.N)) ∈
      (Y.pl.complex.boundary 2).space) : Nonempty Y.boundaryIndex := by
  obtain ⟨x, hx⟩ := hb
  have : Y.pl.homeo x ∈ ⋃ i, range (Y.param i) := Y.iUnion_range_param.ge ⟨x, hx, rfl⟩
  exact ⟨(Set.mem_iUnion.1 this).choose⟩

open scoped Classical in
/-- A parameterisation is continuous: it takes paths on the standard circle, continuous in each
coordinate, to paths. -/
theorem continuous_param (Y : PLExtendedSurface) (i : Y.boundaryIndex)
    (γ : unitInterval → stdPLCircle)
    (hγ : ∀ j, Continuous fun t => (γ t : Fin (2 + 1) →₀ ℝ) j) :
    Continuous fun t => Y.param i (γ t) := by
  obtain ⟨-, T, hT, hTs, hg⟩ := Y.param_isPLMap i
  have : Finite T.faces := hT.to_subtype
  let Φ : (Fin (2 + 1) →₀ ℝ) ≃ₗ[ℝ] (Fin (2 + 1) → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ _
  have hc : Continuous fun t => Φ (γ t : Fin (2 + 1) →₀ ℝ) := continuous_pi hγ
  have hs : Continuous fun t => (Y.pl.homeo.symm (Y.param i (γ t)) :
      EuclideanSpace ℝ (Fin Y.pl.N)) := by
    refine (locallyFinite_of_finite fun s : T.faces =>
      (fun t => Φ (γ t : Fin (2 + 1) →₀ ℝ)) ⁻¹'
        (Φ '' convexHull ℝ (s.1 : Set (Fin (2 + 1) →₀ ℝ)))).continuous ?_
        (fun s => ?_) fun s => ?_
    · refine Set.eq_univ_of_forall fun t => ?_
      obtain ⟨u, hu, htu⟩ := SimplicialComplex.mem_space_iff.1 (hTs.ge (γ t).2)
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, Set.mem_image_of_mem _ htu⟩
    · rw [show (Φ '' convexHull ℝ (s.1 : Set (Fin (2 + 1) →₀ ℝ))) =
          convexHull ℝ (Φ '' (s.1 : Set (Fin (2 + 1) →₀ ℝ))) from
        Φ.toLinearMap.image_convexHull _]
      exact ((s.1.finite_toSet.image Φ).isClosed_convexHull ℝ).preimage hc
    · obtain ⟨g, hg⟩ := hg s.1 s.2
      refine (((g.comp Φ.symm.toLinearMap.toAffineMap).continuous_of_finiteDimensional).comp
        hc).continuousOn.congr fun t ht => ?_
      obtain ⟨y, hy, hyt⟩ := ht
      show _ = g (Φ.symm (Φ (γ t : Fin (2 + 1) →₀ ℝ)))
      rw [LinearEquiv.symm_apply_apply]
      exact hg (γ t) (Φ.injective hyt ▸ hy)
  have e : (fun t => Y.param i (γ t)) =
      fun t => Y.pl.homeo (Y.pl.homeo.symm (Y.param i (γ t))) := by
    funext t; rw [Homeomorph.apply_symm_apply]
  rw [e]
  exact Y.pl.homeo.continuous.comp (Topology.IsInducing.subtypeVal.continuous_iff.2 hs)

open scoped Classical in
/-- A parameterisation runs once around its circle: it is not the piecewise linear map that takes
the six half edges of the standard circle to a cycle of six edges repeating a vertex after three
steps, as a double covering of a triangle does. -/
theorem not_doubled (Y : PLExtendedSurface) (i : Y.boundaryIndex)
    (p : Fin 6 → EuclideanSpace ℝ (Fin Y.pl.N)) (hp : p 0 = p 3) :
    ¬ ∀ s : stdPLCircle, (Y.pl.homeo.symm (Y.param i s) : EuclideanSpace ℝ (Fin Y.pl.N)) =
      PLTorusModel.PolygonSphere.bwd p (s : Fin (2 + 1) →₀ ℝ) := by
  intro h
  have hval : ∀ j, ∃ s : stdPLCircle, (s : Fin (2 + 1) →₀ ℝ) = PLTorusModel.PolygonSphere.hexPt j ∧
      (Y.pl.homeo.symm (Y.param i s) : EuclideanSpace ℝ (Fin Y.pl.N)) = p j := fun j => by
    have e := AffineMap.lineMap_apply_zero (k := ℝ) (PLTorusModel.PolygonSphere.hexPt j)
      (PLTorusModel.PolygonSphere.hexPt (j + 1))
    refine ⟨⟨_, PLTorusModel.PolygonSphere.mem_bdry_space.2
      ⟨j, 0, left_mem_Icc.2 zero_le_one, e.symm⟩⟩, rfl, ?_⟩
    rw [h, PLTorusModel.PolygonSphere.bwd_eq p (left_mem_Icc.2 zero_le_one) e.symm,
      AffineMap.lineMap_apply_zero]
  obtain ⟨s, hs, hs'⟩ := hval 0
  obtain ⟨t, ht, ht'⟩ := hval 3
  have hst : s = t := (Y.param i).injective (Y.pl.homeo.symm.injective
    (Subtype.ext (hs'.trans (hp.trans ht'.symm))))
  have h0 := DFunLike.congr_fun ((congrArg Subtype.val hst).symm.trans hs) 0
  rw [ht, PLTorusModel.PolygonSphere.hexPt_apply, PLTorusModel.PolygonSphere.hexPt_apply] at h0
  simp [PLTorusModel.PolygonSphere.hexC] at h0

/-! ### Homeomorphisms -/

open PLExtendedSurface

open scoped Classical in
/-- A relabelling of the vertices of the triangle as a homeomorphism of the disc. -/
def discAuto (σ : Equiv.Perm (Fin 3)) :
    (Cap.canon (Cap.TD.map Cap.tri)).space ≃ₜ (Cap.canon (Cap.TD.map Cap.tri)).space :=
  have h : ∀ (τ : Equiv.Perm (Fin 3)) (x : (Cap.canon (Cap.TD.map Cap.tri)).space),
      Cap.pushL τ (x : Cap.E 3) ∈ (Cap.canon (Cap.TD.map Cap.tri)).space := fun τ x => by
    have hx : (x : Cap.E 3) ∈ Cap.hullSet Finset.univ := (Set.ext_iff.1 disc_space _).1 x.2
    refine (Set.ext_iff.1 disc_space _).2 ?_
    have := Cap.pushL_hull τ Finset.univ _ hx
    rwa [Finset.image_univ_of_surjective τ.surjective] at this
  { toFun := fun x => ⟨_, h σ x⟩
    invFun := fun x => ⟨_, h σ.symm x⟩
    left_inv := fun x => Subtype.ext (by
      show Cap.pushL σ.symm (Cap.pushL σ x.1) = x.1
      rw [Cap.pushL_comp, σ.symm_comp_self, Cap.pushL_id])
    right_inv := fun x => Subtype.ext (by
      show Cap.pushL σ (Cap.pushL σ.symm x.1) = x.1
      rw [Cap.pushL_comp, σ.self_comp_symm, Cap.pushL_id])
    continuous_toFun := ((LinearMap.continuous_of_finiteDimensional (Cap.pushL σ)).comp
      continuous_subtype_val).subtype_mk _
    continuous_invFun := ((LinearMap.continuous_of_finiteDimensional (Cap.pushL σ.symm)).comp
      continuous_subtype_val).subtype_mk _ }

open scoped Classical in
theorem isPL_discAuto (σ : Equiv.Perm (Fin 3)) : IsPL disc disc (discAuto σ) :=
  ⟨Cap.canon_faces_finite _, Cap.canon (Cap.TD.map Cap.tri), Cap.canon_faces_finite _, rfl,
    fun _ _ => ⟨(Cap.pushL σ).toAffineMap, fun _ _ => rfl⟩⟩

/-- The identity is a homeomorphism of extended surfaces, and it is the identity map. -/
theorem refl_apply (Y : PLExtendedSurface) (y : Y.carrier) :
    (Homeo.refl Y).toHomeomorph y = y := rfl

/-- A homeomorphism of extended surfaces permutes the boundary circles injectively. -/
theorem map_param_injective {Y₁ Y₂ : PLExtendedSurface} (f : Homeo Y₁ Y₂) {i i' : Y₁.boundaryIndex}
    {j : Y₂.boundaryIndex} (h : ∀ s, f.toHomeomorph (Y₁.param i s) = Y₂.param j s)
    (h' : ∀ s, f.toHomeomorph (Y₁.param i' s) = Y₂.param j s) : i = i' := by
  by_contra hne
  have hs : ∃ s : stdPLCircle, True := ⟨⟨Finsupp.single 0 1, (Cap.mem_stdBoundary2 _).2
    ⟨fun k => by rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp, 1, by simp⟩⟩, trivial⟩
  obtain ⟨s, -⟩ := hs
  exact Set.disjoint_left.1 (Y₁.param_disjoint hne) ⟨s, rfl⟩
    ⟨s, f.toHomeomorph.injective ((h' s).trans (h s).symm)⟩

open scoped Classical in
/-- The rotation of the disc is piecewise linear and preserves orientation, but it moves the
parameterisation of the boundary, so it is not a homeomorphism of extended surfaces. -/
theorem rot_not_homeo : IsPL disc disc (discAuto rotPerm) ∧
    IsOrientationPreserving disc disc ⟨_, (discAuto rotPerm).continuous⟩ ∧
    ∀ f : Homeo disc disc, ⇑f.toHomeomorph ≠ discAuto rotPerm := by
  refine ⟨isPL_discAuto _, fun c hc => ?_, fun f hf => ?_⟩
  · obtain ⟨v, hv, hx⟩ := hc
    obtain ⟨g, rfl, hg⟩ := Cap.oFun_ne_zero (L := Cap.TD.map Cap.tri) (pz := Cap.posD) (f := v)
      (by rw [show Cap.oFun _ _ v = 1 from hv]; norm_num)
    rw [show Cap.oFun (Cap.TD.map Cap.tri) Cap.posD (Cap.bv ∘ g) = 1 from hv] at hg
    refine ⟨_, ⟨Cap.bv ∘ (rotPerm ∘ g), ?_, fun x => ?_⟩, .refl⟩
    · show Cap.oFun _ _ _ = 1
      rw [Cap.oFun_bv]
      unfold Cap.sgn at hg ⊢
      rw [Cap.sgn3_eq_sgnB] at hg ⊢
      exact (show ∀ a b c, Cap.sgnB Cap.TD Cap.posD a b c = 1 →
        Cap.sgnB Cap.TD Cap.posD (rotPerm a) (rotPerm b) (rotPerm c) = 1 by decide +kernel) _ _ _ hg
    · show Cap.pushL rotPerm ((c x : (Cap.canon (Cap.TD.map Cap.tri)).space) : Cap.E 3) = _
      have hx' : ((c x : (Cap.canon (Cap.TD.map Cap.tri)).space) : Cap.E 3) =
          ∑ i, (x : Fin (2 + 1) → ℝ) i • (Cap.bv ∘ g) i := hx x
      rw [hx', map_sum]
      simp [Cap.pushL_bv]
  · obtain ⟨j, hj⟩ := f.2.2.2.1 0
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    let s : stdPLCircle := ⟨Finsupp.single 0 1, (Cap.mem_stdBoundary2 _).2
      ⟨fun k => by rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp, 1, by simp⟩⟩
    have h := congrArg (fun x : (Cap.canon (Cap.TD.map Cap.tri)).space => (x : Cap.E 3) 1) (hj s)
    rw [show f.1 (disc.param 0 s) = discAuto rotPerm (disc.param 0 s) from congrFun hf _] at h
    simp [discAuto, s, Cap.Pm_apply, Cap.circD, Cap.pushL_bv, Cap.bv_apply, rotPerm] at h

/-- The barycentric coordinates of a small circle about the centre of the triangle. -/
def centredLoop (u : unitInterval) : stdPLTriangle :=
  ⟨![1 / 3 + Real.cos (2 * Real.pi * u) / 6,
      1 / 3 + (-Real.cos (2 * Real.pi * u) + Cap.s3 * Real.sin (2 * Real.pi * u)) / 12,
      1 / 3 + (-Real.cos (2 * Real.pi * u) - Cap.s3 * Real.sin (2 * Real.pi * u)) / 12],
    fun i => by
      have h1 := Real.neg_one_le_cos (2 * Real.pi * u)
      have h2 := Real.cos_le_one (2 * Real.pi * u)
      have h3 := Real.sin_le_one (2 * Real.pi * u)
      have h4 := Real.neg_one_le_sin (2 * Real.pi * u)
      have h5 := Cap.s3_pos
      have h6 := Cap.s3_sq
      have h7 : Cap.s3 ≤ 2 := by nlinarith
      fin_cases i <;> simp <;> nlinarith,
    by simp [Fin.sum_univ_three]; ring⟩

theorem centredLoop_apply (u : unitInterval) : (centredLoop u : Fin (2 + 1) → ℝ) =
    ![1 / 3 + Real.cos (2 * Real.pi * u) / 6,
      1 / 3 + (-Real.cos (2 * Real.pi * u) + Cap.s3 * Real.sin (2 * Real.pi * u)) / 12,
      1 / 3 + (-Real.cos (2 * Real.pi * u) - Cap.s3 * Real.sin (2 * Real.pi * u)) / 12] := rfl

/-- The centre of the triangle. -/
def centre : stdPLTriangle := ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num⟩

theorem centredLoop_ne_centre (u : unitInterval) : centredLoop u ≠ centre := fun h => by
  have hc : Real.cos (2 * Real.pi * u) = 0 := by
    have : (centredLoop u).1 0 = centre.1 0 := by rw [h]
    simp [centredLoop, centre] at this
    linarith
  have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  have h1 : (centredLoop u).1 1 = centre.1 1 := by rw [h]
  simp [centredLoop, centre, hc] at h1
  rcases h1 with h1 | h1
  · exact Cap.s3_pos.ne' h1
  · rw [hc, h1] at hs; norm_num at hs

theorem continuous_centredLoop : Continuous centredLoop := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The curve traced in the plane by the small circle, seen from the image of the centre. -/
def turnPath (c : C(stdPLTriangle, disc.carrier)) (u : unitInterval) : ℂ :=
  Cap.lam Cap.posD ((c (centredLoop u) : (Cap.canon (Cap.TD.map Cap.tri)).space) : Cap.E 3) -
    Cap.lam Cap.posD ((c centre : (Cap.canon (Cap.TD.map Cap.tri)).space) : Cap.E 3)

theorem lam_injective {x y : (Cap.canon (Cap.TD.map Cap.tri)).space}
    (h : Cap.lam Cap.posD (x : Cap.E 3) = Cap.lam Cap.posD (y : Cap.E 3)) : x = y := by
  obtain ⟨hU, hV⟩ := Cap.toC_inj h
  exact Subtype.ext (Cap.tiling_inj Cap.posD _ Cap.TD Cap.tilingD _ _ x.2 y.2 hU hV)

/-- Isotopic embedded triangles have the same number of turns. -/
theorem logChange_turnPath_eq {c c' : C(stdPLTriangle, disc.carrier)}
    (h : Relation.ReflTransGen IsotopicThroughEmbeddings c c') :
    Complex.logChange (turnPath c) = Complex.logChange (turnPath c') := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rename_i b b' _
    refine ih.trans ?_
    obtain ⟨H, hemb, h0, h1⟩ := hstep
    let G : unitInterval × unitInterval → ℂ := fun p =>
      Cap.lam Cap.posD ((H (p.1, centredLoop p.2) : (Cap.canon (Cap.TD.map Cap.tri)).space) : Cap.E 3) -
        Cap.lam Cap.posD ((H (p.1, centre) : (Cap.canon (Cap.TD.map Cap.tri)).space) : Cap.E 3)
    have hG : Continuous G := by
      have := continuous_centredLoop
      have := Cap.lam_cont Cap.posD
      exact (this.comp (continuous_subtype_val.comp (H.continuous.comp
          (continuous_fst.prodMk (continuous_centredLoop.comp continuous_snd))))).sub
        (this.comp (continuous_subtype_val.comp (H.continuous.comp
          (continuous_fst.prodMk continuous_const))))
    have hne : ∀ p, G p ≠ 0 := fun p hp =>
      centredLoop_ne_centre p.2 ((hemb p.1).injective (lam_injective (sub_eq_zero.1 hp)))
    have hloop : centredLoop 0 = centredLoop 1 := by
      refine Subtype.ext ?_
      simp [centredLoop, Real.cos_two_pi, Real.sin_two_pi]
    have key := Complex.logChange_boundary hG hne
    have hend : (fun s => G (s, 0)) = fun s => G (s, 1) := by
      funext s; simp only [G, hloop]
    rw [hend, add_comm, add_left_inj] at key
    have e0 : turnPath b = fun u => G (0, u) := by funext u; simp [turnPath, G, h0]
    have e1 : turnPath b' = fun u => G (1, u) := by funext u; simp [turnPath, G, h1]
    rw [e0, e1, key]

/-- The number of turns of the turnPath of an affine triangle with listed vertices `g`. -/
theorem logChange_turnPath_affine {c : C(stdPLTriangle, disc.carrier)} (g : Fin 3 → Fin 3)
    (hc : ∀ x : stdPLTriangle, ((c x : (Cap.canon (Cap.TD.map Cap.tri)).space) : Cap.E 3) =
      ∑ i, (x : Fin (2 + 1) → ℝ) i • Cap.bv (g i)) :
    (g = ![0, 1, 2] ∨ g = ![1, 2, 0] ∨ g = ![2, 0, 1] →
      Complex.logChange (turnPath c) = 2 * Real.pi * Complex.I) ∧
    (g = ![0, 2, 1] → Complex.logChange (turnPath c) = -(2 * Real.pi * Complex.I)) := by
  have h3 := Cap.s3_sq
  have hlam : ∀ w : Fin 3 → ℝ, Cap.lam Cap.posD (∑ i, w i • Cap.bv (g i)) =
      ∑ i, (w i : ℂ) * Cap.lam Cap.posD (Cap.bv (g i)) := by
    intro w
    apply Complex.ext <;>
      simp only [Cap.lam, Cap.toC, Fin.sum_univ_three, map_add, map_smul, smul_eq_mul,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im] <;> ring
  have hv : ∀ k : Fin 3, Cap.lam Cap.posD (Cap.bv k) =
      ![(⟨2, 0⟩ : ℂ), ⟨-1, Cap.s3⟩, ⟨-1, -Cap.s3⟩] k := by
    intro k
    fin_cases k <;> apply Complex.ext <;>
      simp [Cap.lam, Cap.toC, Cap.Ul_apply, Cap.Vl_apply, Cap.bv_apply, Fin.sum_univ_three,
        Cap.posD] <;> ring
  have main : ∀ (K : ℂ) (ε : ℝ), K ≠ 0 →
      (∀ u : unitInterval, ∑ i, (((centredLoop u : Fin (2 + 1) → ℝ) i : ℝ) : ℂ) *
        ![(⟨2, 0⟩ : ℂ), ⟨-1, Cap.s3⟩, ⟨-1, -Cap.s3⟩] (g i) - ∑ i, ((1 / 3 : ℝ) : ℂ) *
        ![(⟨2, 0⟩ : ℂ), ⟨-1, Cap.s3⟩, ⟨-1, -Cap.s3⟩] (g i) =
          K * (⟨Real.cos (2 * Real.pi * u), ε * Real.sin (2 * Real.pi * u)⟩ : ℂ)) →
      (ε = 1 ∨ ε = -1) → Complex.logChange (turnPath c) = ε * (2 * Real.pi * Complex.I) := by
    intro K ε hK hval hε
    have e : turnPath c = fun u : unitInterval => K * Complex.exp ((ε * (2 * Real.pi * u) : ℝ) * Complex.I) := by
      funext u
      unfold turnPath
      rw [hc, hc, hlam, hlam]
      simp only [hv]
      refine (hval u).trans (congrArg (K * ·) ?_)
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rcases hε with rfl | rfl <;> apply Complex.ext <;>
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [e, Complex.logChange_const_mul hK (by fun_prop) (fun _ => Complex.exp_ne_zero _),
      Complex.logChange_exp (by fun_prop)]
    push_cast
    simp
    ring
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · rcases hg with rfl | rfl | rfl
    · have := main (1 / 2) 1 (by norm_num) (fun u => by
        simp only [centredLoop_apply]
        generalize Real.cos (2 * Real.pi * u) = C
        generalize Real.sin (2 * Real.pi * u) = S
        apply Complex.ext <;> simp [Fin.sum_univ_three] <;>
          ring_nf <;> simp only [pow_two, h3] <;> ring) (Or.inl rfl)
      simpa using this
    · have := main ((1 / 4 : ℂ) * ⟨-1, Cap.s3⟩) 1
        (mul_ne_zero (by norm_num) fun h => by simpa using congrArg Complex.re h) (fun u => by
        simp only [centredLoop_apply]
        generalize Real.cos (2 * Real.pi * u) = C
        generalize Real.sin (2 * Real.pi * u) = S
        apply Complex.ext <;> simp [Fin.sum_univ_three] <;>
          ring_nf <;> simp only [pow_two, h3] <;> ring) (Or.inl rfl)
      simpa using this
    · have := main ((1 / 4 : ℂ) * ⟨-1, -Cap.s3⟩) 1
        (mul_ne_zero (by norm_num) fun h => by simpa using congrArg Complex.re h) (fun u => by
        simp only [centredLoop_apply]
        generalize Real.cos (2 * Real.pi * u) = C
        generalize Real.sin (2 * Real.pi * u) = S
        apply Complex.ext <;> simp [Fin.sum_univ_three] <;>
          ring_nf <;> simp only [pow_two, h3] <;> ring) (Or.inl rfl)
      simpa using this
  · subst hg
    have := main (1 / 2) (-1) (by norm_num) (fun u => by
      simp only [centredLoop_apply]
      generalize Real.cos (2 * Real.pi * u) = C
      generalize Real.sin (2 * Real.pi * u) = S
      apply Complex.ext <;> simp [Fin.sum_univ_three] <;>
        ring_nf <;> simp only [pow_two, h3] <;> ring) (Or.inr rfl)
    simpa using this

open scoped Classical in
/-- The reflection of the disc is a piecewise linear homeomorphism that reverses orientation. -/
theorem flip_not_orientationPreserving : IsPL disc disc (discAuto flipPerm) ∧
    ¬ IsOrientationPreserving disc disc ⟨_, (discAuto flipPerm).continuous⟩ := by
  refine ⟨isPL_discAuto _, fun h => ?_⟩
  have hsum : ∀ x : stdPLTriangle, ∑ i, (x : Fin (2 + 1) → ℝ) i • (Cap.bv i : Cap.E 3) ∈
      (Cap.canon (Cap.TD.map Cap.tri)).space := fun x => by
    refine (Set.ext_iff.1 disc_space _).2 ?_
    exact ⟨fun k => by simp [Cap.bv_apply],
      by simp [Cap.bv_apply], fun k hk => absurd (Finset.mem_univ k) hk⟩
  let c₀ : C(stdPLTriangle, disc.carrier) := ⟨fun x => ⟨_, hsum x⟩, Continuous.subtype_mk
    (continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _⟩
  obtain ⟨c', ⟨v, hv, hx⟩, hiso⟩ := h c₀ ⟨Cap.bv, by
    show Cap.oFun _ _ (Cap.bv ∘ id) = 1
    rw [Cap.oFun_bv]; decide +kernel, fun x => rfl⟩
  obtain ⟨g, rfl, hg⟩ := Cap.oFun_ne_zero (L := Cap.TD.map Cap.tri) (pz := Cap.posD) (f := v)
    (by rw [show Cap.oFun _ _ v = 1 from hv]; norm_num)
  rw [show Cap.oFun (Cap.TD.map Cap.tri) Cap.posD (Cap.bv ∘ g) = 1 from hv] at hg
  unfold Cap.sgn at hg
  rw [Cap.sgn3_eq_sgnB] at hg
  have hcases : ∀ g : Fin 3 → Fin 3, Cap.sgnB Cap.TD Cap.posD (g 0) (g 1) (g 2) = 1 →
      g = ![0, 1, 2] ∨ g = ![1, 2, 0] ∨ g = ![2, 0, 1] := by decide +kernel
  have hpos := (logChange_turnPath_affine g hx).1 (hcases g hg)
  have hneg := (logChange_turnPath_affine ![0, 2, 1] (c := (⟨_, (discAuto flipPerm).continuous⟩ :
      C(disc.carrier, disc.carrier)).comp c₀) fun x => by
    show Cap.pushL flipPerm (∑ i, (x : Fin (2 + 1) → ℝ) i • Cap.bv i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Cap.pushL_bv]
    fin_cases i <;> rfl).2 rfl
  have := (hneg.symm.trans (logChange_turnPath_eq hiso)).trans hpos
  have hI := congrArg Complex.im this
  simp at hI
  linarith [Real.pi_pos]

/-! ### Isotopy and extended morphisms -/

variable {Y₁ Y₂ : PLExtendedSurface}

/-- Composition with an affine map of the time turns polytopes over `[0, 1]` into polytopes over
the image interval. -/
def timeMap (a b : ℝ) (N : ℕ) : Cap.E N × ℝ →ᵃ[ℝ] Cap.E N × ℝ :=
  ((LinearMap.fst ℝ (Cap.E N) ℝ).prod (a • LinearMap.snd ℝ (Cap.E N) ℝ)).toAffineMap +
    AffineMap.const ℝ (Cap.E N × ℝ) ((0 : Cap.E N), b)

theorem timeMap_apply (a b : ℝ) (N : ℕ) (p : Cap.E N × ℝ) :
    timeMap a b N p = (p.1, a * p.2 + b) := by
  show (p.1 + 0, a • p.2 + b) = _
  rw [add_zero, smul_eq_mul]

open scoped Classical in
theorem hull_timeMap (a b : ℝ) {N : ℕ} (p : Finset (Cap.E N × ℝ)) :
    convexHull ℝ ((p.image (timeMap a b N) : Finset _) : Set (Cap.E N × ℝ)) =
      timeMap a b N '' convexHull ℝ (p : Set (Cap.E N × ℝ)) := by
  rw [Finset.coe_image, AffineMap.image_convexHull]

open scoped Classical in
/-- Isotopy relative to the boundary is an equivalence relation. -/
theorem equivalence_isotopic : Equivalence (Isotopic (Y₁ := Y₁) (Y₂ := Y₂)) := by
  refine ⟨fun f => ?_, ?_, ?_⟩
  · obtain ⟨-, T, hT, hTs, hTg⟩ := f.2.1
    refine ⟨⟨fun p => f.toHomeomorph p.2, f.toHomeomorph.continuous.comp continuous_snd⟩,
      ⟨hT.toFinset.image fun s => s ×ˢ ({0, 1} : Finset ℝ), ?_, ?_⟩,
      fun _ => rfl, fun _ => rfl, fun _ => ⟨f, fun _ => rfl⟩, fun _ _ _ => rfl⟩
    · rw [← hTs, Finset.set_biUnion_finset_image]
      ext ⟨x, t⟩
      simp only [Set.mem_iUnion, Finset.coe_product, convexHull_prod, Set.mem_prod, exists_prop,
        Set.Finite.mem_toFinset, Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
        segment_eq_Icc (zero_le_one (α := ℝ)), SimplicialComplex.mem_space_iff]
      exact ⟨fun ⟨s, hs, h1, h2⟩ => ⟨⟨s, hs, h1⟩, h2⟩, fun ⟨⟨s, hs, h1⟩, h2⟩ => ⟨s, hs, h1, h2⟩⟩
    · intro p hp
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨g, hg⟩ := hTg s (hT.mem_toFinset.1 hs)
      refine ⟨g.comp AffineMap.fst, fun x t hxt => ?_⟩
      rw [Finset.coe_product, convexHull_prod] at hxt
      exact hg x hxt.1
  · rintro f g ⟨H, ⟨S, hcov, haff⟩, h0, h1, hst, hbd⟩
    refine ⟨⟨fun p => H (unitInterval.symm p.1, p.2), by fun_prop⟩,
      ⟨S.image fun p => p.image (timeMap (-1) 1 _), ?_, ?_⟩, fun y => ?_, fun y => ?_,
      fun t => hst (unitInterval.symm t), fun t i s => ?_⟩
    · rw [Finset.set_biUnion_finset_image]
      ext ⟨x, t⟩
      simp only [hull_timeMap, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨p, hp, ⟨x', t'⟩, h', he⟩
        have hm : (x', t') ∈ Y₁.pl.complex.space ×ˢ Icc (0 : ℝ) 1 :=
          hcov ▸ Set.mem_biUnion hp h'
        rw [timeMap_apply, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨hm.1, by dsimp; linarith [hm.2.2], by dsimp; linarith [hm.2.1]⟩
      · rintro ⟨hx, ht⟩
        have hm : (x, 1 - t) ∈ Y₁.pl.complex.space ×ˢ Icc (0 : ℝ) 1 :=
          ⟨hx, by dsimp; linarith [ht.2], by dsimp; linarith [ht.1]⟩
        obtain ⟨p, hp, h'⟩ := Set.mem_iUnion₂.1 (hcov.symm ▸ hm :)
        exact ⟨p, hp, _, h', by rw [timeMap_apply]; simp⟩
    · intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨a, ha⟩ := haff p hp
      refine ⟨a.comp (timeMap (-1) 1 _), fun x t hxt => ?_⟩
      rw [hull_timeMap] at hxt
      obtain ⟨⟨x', t'⟩, h', he⟩ := hxt
      rw [timeMap_apply, Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have ht' : t' = (unitInterval.symm t : ℝ) := by
        rw [unitInterval.coe_symm_eq]; dsimp at he; linarith
      subst ht'
      rw [AffineMap.comp_apply, timeMap_apply]
      refine (ha x (unitInterval.symm t) h').trans (congrArg a (Prod.ext rfl ?_))
      show (unitInterval.symm t : ℝ) = -1 * (t : ℝ) + 1
      rw [unitInterval.coe_symm_eq]; ring
    · show H (unitInterval.symm 0, y) = _
      rw [unitInterval.symm_zero, h1]
    · show H (unitInterval.symm 1, y) = _
      rw [unitInterval.symm_one, h0]
    · show H (unitInterval.symm t, Y₁.param i s) = _
      rw [hbd, ← h1, hbd]
  · rintro f g k ⟨H, ⟨S, hcov, haff⟩, h0, h1, hst, hbd⟩ ⟨H', ⟨S', hcov', haff'⟩, h0', h1', hst', hbd'⟩
    let pr : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
    let K : unitInterval × Y₁.carrier → Y₂.carrier := fun p =>
      if (p.1 : ℝ) ≤ 1 / 2 then H (pr (2 * p.1), p.2) else H' (pr (2 * p.1 - 1), p.2)
    have hK : Continuous K := by
      refine continuous_if_le (by fun_prop) continuous_const (Continuous.continuousOn ?_)
        (Continuous.continuousOn ?_) fun p hp => ?_
      · exact H.continuous.comp (((continuous_projIcc).comp (by fun_prop)).prodMk continuous_snd)
      · exact H'.continuous.comp (((continuous_projIcc).comp (by fun_prop)).prodMk continuous_snd)
      · have e1 : pr (2 * (p.1 : ℝ)) = 1 := Subtype.ext (by simp [pr, hp])
        have e0 : pr (2 * (p.1 : ℝ) - 1) = 0 := Subtype.ext (by simp [pr, hp])
        rw [e1, e0, h1, h0']
    have lo : ∀ t : unitInterval, ∀ u : unitInterval, (t : ℝ) = u / 2 → ∀ y, K (t, y) = H (u, y) := by
      intro t u htu y
      have hle : (t : ℝ) ≤ 1 / 2 := by linarith [u.2.2]
      have e : pr (2 * (t : ℝ)) = u := by
        rw [show 2 * (t : ℝ) = u by linarith]; exact Set.projIcc_val _ u
      simp only [K, if_pos hle, e]
    have hi : ∀ t : unitInterval, ∀ u : unitInterval, (t : ℝ) = (u + 1) / 2 →
        ∀ y, K (t, y) = H' (u, y) := by
      intro t u htu y
      rcases eq_or_lt_of_le u.2.1 with hu | hu
      · have hu' : u = 0 := Subtype.ext hu.symm
        subst hu'
        rw [lo t 1 (by simp at htu ⊢; linarith) y, h1, h0']
      · have hlt : ¬ (t : ℝ) ≤ 1 / 2 := by linarith
        have e : pr (2 * (t : ℝ) - 1) = u := by
          rw [show 2 * (t : ℝ) - 1 = u by linarith]; exact Set.projIcc_val _ u
        simp only [K, if_neg hlt, e]
    refine ⟨⟨K, hK⟩, ⟨(S.image fun p => p.image (timeMap (1 / 2) 0 _)) ∪
      S'.image fun p => p.image (timeMap (1 / 2) (1 / 2) _), ?_, ?_⟩, fun y => ?_, fun y => ?_,
      fun t => ?_, fun t i s => ?_⟩
    · rw [Finset.set_biUnion_union, Finset.set_biUnion_finset_image, Finset.set_biUnion_finset_image]
      ext ⟨x, t⟩
      simp only [hull_timeMap, Set.mem_union, Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro (⟨p, hp, ⟨x', t'⟩, h', he⟩ | ⟨p, hp, ⟨x', t'⟩, h', he⟩)
        · have hm : (x', t') ∈ Y₁.pl.complex.space ×ˢ Icc (0 : ℝ) 1 :=
            hcov ▸ Set.mem_biUnion hp h'
          rw [timeMap_apply, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨hm.1, by dsimp; linarith [hm.2.1], by dsimp; linarith [hm.2.2]⟩
        · have hm : (x', t') ∈ Y₁.pl.complex.space ×ˢ Icc (0 : ℝ) 1 :=
            hcov' ▸ Set.mem_biUnion hp h'
          rw [timeMap_apply, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨hm.1, by dsimp; linarith [hm.2.1], by dsimp; linarith [hm.2.2]⟩
      · rintro ⟨hx, ht⟩
        rcases le_total t (1 / 2) with h | h
        · have hm : (x, 2 * t) ∈ Y₁.pl.complex.space ×ˢ Icc (0 : ℝ) 1 :=
            ⟨hx, by dsimp; linarith [ht.1], by dsimp; linarith⟩
          obtain ⟨p, hp, h'⟩ := Set.mem_iUnion₂.1 (hcov.symm ▸ hm :)
          exact Or.inl ⟨p, hp, _, h', by rw [timeMap_apply]; simp⟩
        · have hm : (x, 2 * t - 1) ∈ Y₁.pl.complex.space ×ˢ Icc (0 : ℝ) 1 :=
            ⟨hx, by dsimp; linarith, by dsimp; linarith [ht.2]⟩
          obtain ⟨p, hp, h'⟩ := Set.mem_iUnion₂.1 (hcov'.symm ▸ hm :)
          exact Or.inr ⟨p, hp, _, h', by rw [timeMap_apply]; simp; ring⟩
    · intro p' hp'
      rcases Finset.mem_union.1 hp' with hp' | hp' <;>
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      · obtain ⟨a, ha⟩ := haff p hp
        refine ⟨a.comp (timeMap 2 0 _), fun x t hxt => ?_⟩
        rw [hull_timeMap] at hxt
        obtain ⟨⟨x', t'⟩, h', he⟩ := hxt
        have hm : (x', t') ∈ Y₁.pl.complex.space ×ˢ Icc (0 : ℝ) 1 := hcov ▸ Set.mem_biUnion hp h'
        rw [timeMap_apply, Prod.mk.injEq] at he
        obtain ⟨rfl, he⟩ := he
        have := ha x ⟨t', hm.2⟩ h'
        rw [← lo t ⟨t', hm.2⟩ (by dsimp at he ⊢; linarith)] at this
        rw [AffineMap.comp_apply, timeMap_apply]
        refine this.trans (congrArg a (Prod.ext rfl ?_))
        dsimp at he ⊢; linarith
      · obtain ⟨a, ha⟩ := haff' p hp
        refine ⟨a.comp (timeMap 2 (-1) _), fun x t hxt => ?_⟩
        rw [hull_timeMap] at hxt
        obtain ⟨⟨x', t'⟩, h', he⟩ := hxt
        have hm : (x', t') ∈ Y₁.pl.complex.space ×ˢ Icc (0 : ℝ) 1 := hcov' ▸ Set.mem_biUnion hp h'
        rw [timeMap_apply, Prod.mk.injEq] at he
        obtain ⟨rfl, he⟩ := he
        have := ha x ⟨t', hm.2⟩ h'
        rw [← hi t ⟨t', hm.2⟩ (by dsimp at he ⊢; linarith)] at this
        rw [AffineMap.comp_apply, timeMap_apply]
        refine this.trans (congrArg a (Prod.ext rfl ?_))
        dsimp at he ⊢; linarith
    · exact (lo 0 0 (by simp) y).trans (h0 y)
    · exact (hi 1 1 (by norm_num) y).trans (h1' y)
    · rcases le_or_gt (t : ℝ) (1 / 2) with h | h
      · obtain ⟨l, hl⟩ := hst ⟨2 * t, by linarith [t.2.1], by linarith⟩
        exact ⟨l, fun y => (lo t ⟨2 * t, _⟩ (by simp) y).trans (hl y)⟩
      · obtain ⟨l, hl⟩ := hst' ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩
        exact ⟨l, fun y => (hi t ⟨2 * t - 1, _⟩ (by simp) y).trans (hl y)⟩
    · rcases le_or_gt (t : ℝ) (1 / 2) with h | h
      · exact (lo t ⟨2 * t, by linarith [t.2.1], by linarith⟩ (by simp) _).trans (hbd _ i s)
      · refine (hi t ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩ (by simp) _).trans ?_
        rw [hbd', ← h1, hbd]

/-- Two mapping classes are equal only for isotopic homeomorphisms. -/
theorem mk_eq_mk_iff {f g : Homeo Y₁ Y₂} :
    (Quot.mk _ f : MappingClass Y₁ Y₂) = Quot.mk _ g ↔ Isotopic f g := by
  rw [Quot.eq, Equivalence.eqvGen_iff equivalence_isotopic]

/-- An isotopy does not move the boundary. -/
theorem isotopic_apply_param {f g : Homeo Y₁ Y₂} (h : Isotopic f g) (i : Y₁.boundaryIndex)
    (s : stdPLCircle) : f.toHomeomorph (Y₁.param i s) = g.toHomeomorph (Y₁.param i s) := by
  obtain ⟨H, -, -, h1, -, hbd⟩ := h
  rw [← h1, hbd]

/-- Isotopic homeomorphisms act alike on homology. -/
theorem isotopic_realH1Map {f g : Homeo Y₁ Y₂} (h : Isotopic f g) :
    realH1MapHomeomorph f.toHomeomorph = realH1MapHomeomorph g.toHomeomorph := by
  obtain ⟨H, -, h0, h1, -, -⟩ := h
  exact realH1Map_eq_of_homotopy { toFun := H, map_zero_left := h0, map_one_left := h1 }

open scoped Classical in
/-- Exchanging two discs is not isotopic to the identity: two different mapping classes. -/
theorem exchange_ne_refl :
    (Quot.mk _ exchange : MappingClass twoDiscs twoDiscs) ≠ Quot.mk _ (Homeo.refl twoDiscs) := by
  intro h
  let s : stdPLCircle := ⟨Finsupp.single 0 1, (Cap.mem_stdBoundary2 _).2
    ⟨fun k => by rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp, 1, by simp⟩⟩
  have := congrArg (fun x : (Cap.canon (TTwo.map Cap.tri)).space => (x : Cap.E 6) 0)
    (isotopic_apply_param (mk_eq_mk_iff.1 h) 0 s)
  simp [exchange, pushHomeo, Homeo.refl, Homeo.toHomeomorph, s, Cap.pushC, Cap.Pm_apply, circTwo, Cap.pushL_bv,
    Cap.bv_apply, exchangePerm, Equiv.swap_apply_def] at this

open scoped Classical in
/-- Two discs have more than one mapping class. -/
theorem nontrivial_mappingClass : Nontrivial (MappingClass twoDiscs twoDiscs) :=
  ⟨⟨_, _, exchange_ne_refl⟩⟩

/-- The morphism `([id], n)`. -/
def shift (Y : PLExtendedSurface) (n : ℤ) : Morphism Y Y := ⟨Quot.mk _ (Homeo.refl Y), n⟩

/-- On the disc `([id], 1)` differs from `([id], 0)`, and more generally `n` can be read off. -/
theorem shift_injective : Function.Injective (shift disc) := fun _ _ h => congrArg Morphism.framing h

open scoped Classical in
/-- Any two homeomorphisms of the disc are isotopic. -/
theorem isotopic_disc (f g : Homeo disc disc) : Isotopic f g :=
  equivalence_isotopic.trans (equivalence_isotopic.symm (DiscMappingClass.isotopic_refl f))
    (DiscMappingClass.isotopic_refl g)

open scoped Classical in
/-- Two homeomorphisms with different underlying maps can be isotopic: the disc has a map that
moves its centre. -/
theorem exists_ne_isotopic : ∃ (Y : PLExtendedSurface) (f g : Homeo Y Y),
    (∃ y, f.toHomeomorph y ≠ g.toHomeomorph y) ∧ Isotopic f g :=
  ⟨disc, DiscMappingClass.tentHomeo, Homeo.refl disc, DiscMappingClass.tentHomeo_ne,
    isotopic_disc _ _⟩

open scoped Classical in
/-- The extended automorphisms of `(D², 0)` are the integers. -/
theorem morphism_disc_bijective :
    Function.Bijective fun m : Morphism disc disc => m.framing := by
  refine ⟨fun ⟨c, n⟩ ⟨c', n'⟩ h => ?_, fun n => ⟨shift disc n, rfl⟩⟩
  obtain ⟨f, rfl⟩ := Quot.exists_rep c
  obtain ⟨f', rfl⟩ := Quot.exists_rep c'
  obtain rfl : n = n' := h
  rw [mk_eq_mk_iff.2 (isotopic_disc f f')]

/-- The extended automorphisms of the empty surface are the integers: there is one mapping
class. -/
theorem morphism_empty_bijective :
    Function.Bijective fun m : Morphism PLExtendedSurface.emptySurface
      PLExtendedSurface.emptySurface => m.framing := by
  have hsub : ∀ f g : Homeo PLExtendedSurface.emptySurface PLExtendedSurface.emptySurface, f = g := by
    intro f g
    apply Subtype.ext
    ext x
    exact (x : Empty).elim
  refine ⟨fun ⟨c, n⟩ ⟨c', n'⟩ h => ?_, fun n => ⟨⟨Quot.mk _ (Homeo.refl _), n⟩, rfl⟩⟩
  obtain ⟨f, rfl⟩ := Quot.exists_rep c
  obtain ⟨f', rfl⟩ := Quot.exists_rep c'
  obtain rfl : n = n' := h
  rw [hsub f f']

end PLExtendedSurfaceSanity

end
