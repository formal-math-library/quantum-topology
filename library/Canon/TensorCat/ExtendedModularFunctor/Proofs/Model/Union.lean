/-
Smooth models of disjoint unions and the cobordisms of disjoint unions of morphisms.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.Universal.Category
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Core
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Cylinder

/-!
# Models of disjoint unions

Smooth models of two extended surfaces give one of each of their disjoint unions, whose decorated
surface is the disjoint union of theirs, and the cobordism of a disjoint union of morphisms is
the tensor product of their cobordisms.

## Main definitions

* `BordismPresentation.ModularFunctor.unionModel P X Y`.
* `BordismPresentation.ModularFunctor.unionModelIso`: its decorated surface is the union.

## Main results

* `BordismPresentation.ModularFunctor.IsWeightedCylinder.homMk_comp_ofIso`,
  `ofIso_comp_homMk`: weighted cylinders absorb isomorphisms of decorated surfaces.
* `BordismPresentation.ModularFunctor.cylinderMor_union`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Filter AlgebraicTopology BordismB BordismB.ParametrizedSurface
  CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The disjoint union of two paths of maps. -/
def sumPath {A A' B B' : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
    [TopologicalSpace B'] (H : C(unitInterval × A, B)) (K : C(unitInterval × A', B')) :
    C(unitInterval × (A ⊕ A'), B ⊕ B') :=
  ⟨Sum.map H K ∘ Homeomorph.prodSumDistrib,
    (H.continuous.sumMap K.continuous).comp Homeomorph.prodSumDistrib.continuous⟩

/-- It is the disjoint union at every time. -/
theorem sumPath_slice {A A' B B' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] (H : C(unitInterval × A, B))
    (K : C(unitInterval × A', B')) (t : unitInterval) :
    (fun x => sumPath H K (t, x)) = Sum.map (fun x => H (t, x)) fun x => K (t, x) :=
  funext fun x => by cases x <;> rfl

/-- Disjoint unions of orientation-preserving homeomorphisms of closed surfaces preserve
orientation. -/
theorem homeomorphPreserves_sumCongr {M M' N N' : ClosedOrientedManifold 2}
    {b : M.carrier ≃ₜ N.carrier} {b' : M'.carrier ≃ₜ N'.carrier}
    (hb : M.orientation.HomeomorphPreserves N.orientation b)
    (hb' : M'.orientation.HomeomorphPreserves N'.orientation b') :
    (M.sum M').orientation.HomeomorphPreserves (N.sum N').orientation (b.sumCongr b') := by
  obtain ⟨g, H, hH, h0, h1, -⟩ := exists_diffeomorph_path b isCompact_empty
    fun x hx => absurd hx (notMem_empty x)
  obtain ⟨g', K, hK, k0, k1, -⟩ := exists_diffeomorph_path b' isCompact_empty
    fun x hx => absurd hx (notMem_empty x)
  have hd := ClosedOrientedManifold.preserves_sumCongr (preserves_of_path hb H hH h0 h1)
    (preserves_of_path hb' K hK k0 k1)
  refine homeomorphPreserves_of_path
    ((preserves_iff_homeomorphPreserves _).1 hd)
    ((sumPath H K).comp ((⟨unitInterval.symm, unitInterval.continuous_symm⟩ :
      C(unitInterval, unitInterval)).prodMap (ContinuousMap.id _))) (fun t => ?_)
    (fun x => ?_) fun x => ?_
  · exact (congrArg Bijective (sumPath_slice H K (unitInterval.symm t))).mpr ((hH _).sumMap (hK _))
  · show sumPath H K (unitInterval.symm 0, x) = _
    rw [unitInterval.symm_zero]
    rcases x with x | x
    · exact congrArg Sum.inl (h1 x)
    · exact congrArg Sum.inr (k1 x)
  · show sumPath H K (unitInterval.symm 1, x) = _
    rw [unitInterval.symm_one]
    rcases x with x | x
    · exact congrArg Sum.inl (h0 x)
    · exact congrArg Sum.inr (k0 x)

variable {S T U S' T' U' : ParametrizedSurface}

/-- The homeomorphism onto the union of two models. -/
def unionHomeo (P : Union S T U) (X : SmoothModel S) (Y : SmoothModel T) :
    U.surface.carrier ≃ₜ (X.surface.sum Y.surface).carrier :=
  P.homeo.trans (X.homeo.sumCongr Y.homeo)

/-- It carries the Lagrangian subspace to the direct sum. -/
theorem comap_unionHomeo (P : Union S T U) (X : SmoothModel S) (Y : SmoothModel T) :
    U.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        (unionHomeo P X Y : C(U.surface.carrier, (X.surface.sum Y.surface).carrier))) =
      sumLagrangian X.lagrangian Y.lagrangian := by
  have hinj : Injective (singularCohomologyB.map ℝ ℝ 1
      (P.homeo : C(U.surface.carrier, (S.surface.sum T.surface).carrier))) := by
    refine LeftInverse.injective (g := singularCohomologyB.map ℝ ℝ 1
      (P.homeo.symm : C((S.surface.sum T.surface).carrier, U.surface.carrier))) fun c => ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (P.homeo : C(U.surface.carrier, (S.surface.sum T.surface).carrier)).comp P.homeo.symm =
        ContinuousMap.id _ from ContinuousMap.ext P.homeo.apply_symm_apply,
      singularCohomologyB.map_id, LinearMap.id_apply]
  let w : C((S.surface.sum T.surface).carrier, (X.surface.sum Y.surface).carrier) :=
    ⟨X.homeo.sumCongr Y.homeo, (X.homeo.sumCongr Y.homeo).continuous⟩
  rw [show (unionHomeo P X Y : C(U.surface.carrier, (X.surface.sum Y.surface).carrier)) =
      w.comp P.homeo from ContinuousMap.ext fun _ => rfl,
    singularCohomologyB.map_comp, Submodule.comap_comp, P.lagrangian_eq,
    Submodule.comap_map_eq_of_injective hinj]
  ext a
  refine and_congr (Iff.of_eq (congrArg (· ∈ S.lagrangian) ?_))
    (Iff.of_eq (congrArg (· ∈ T.lagrangian) ?_))
  · exact (map_map_singularCohomology _ _ a).trans (map_map_singularCohomology
      (X.homeo : C(S.surface.carrier, X.surface.carrier)) ContinuousMap.sumInl a).symm
  · exact (map_map_singularCohomology _ _ a).trans (map_map_singularCohomology
      (Y.homeo : C(T.surface.carrier, Y.surface.carrier)) ContinuousMap.sumInr a).symm

/-- On the discs of the first part it is their parametrisation. -/
theorem unionHomeo_disc_inl (P : Union S T U) (X : SmoothModel S) (Y : SmoothModel T)
    (i : S.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    unionHomeo P X Y (U.disc (P.indexEquiv.symm (.inl i)) z) = .inl (X.disc i z) := by
  show (X.homeo.sumCongr Y.homeo) (P.homeo (U.disc (P.indexEquiv.symm (.inl i)) z)) = _
  rw [P.disc_inl i z hz]
  rfl

/-- On the discs of the second part it is their parametrisation. -/
theorem unionHomeo_disc_inr (P : Union S T U) (X : SmoothModel S) (Y : SmoothModel T)
    (i : T.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    unionHomeo P X Y (U.disc (P.indexEquiv.symm (.inr i)) z) = .inr (Y.disc i z) := by
  show (X.homeo.sumCongr Y.homeo) (P.homeo (U.disc (P.indexEquiv.symm (.inr i)) z)) = _
  rw [P.disc_inr i z hz]
  rfl

/-- **The model of a disjoint union** given by models of the parts. -/
def unionModel (P : Union S T U) (X : SmoothModel S) (Y : SmoothModel T) : SmoothModel U where
  surface := X.surface.sum Y.surface
  homeo := unionHomeo P X Y
  preserves := P.preserves.trans_of_isInteriorPoint
    (homeomorphPreserves_sumCongr X.preserves Y.preserves)
    fun _ _ => BoundarylessManifold.isInteriorPoint
  smooth i z hz := by
    have hz' : ∀ᶠ w in 𝓝 z, w ∈ closedBall (0 : ℂ) 1 := eventually_of_mem
      (isOpen_ball.mem_nhds hz) fun w hw =>
        ball_subset_closedBall (ball_subset_ball (by norm_num) hw)
    obtain ⟨i | i, rfl⟩ := P.indexEquiv.symm.surjective i
    · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
        ((X.smooth i z hz).comp (K := 𝓡 2) (P := (X.surface.sum Y.surface).carrier)
          (isLocalDiffeomorphAt_inl _)) (hz'.mono fun w hw => unionHomeo_disc_inl P X Y i hw)
    · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
        ((Y.smooth i z hz).comp (K := 𝓡 2) (P := (X.surface.sum Y.surface).carrier)
          (isLocalDiffeomorphAt_inr _)) (hz'.mono fun w hw => unionHomeo_disc_inr P X Y i hw)
  isLagrangian := by
    rw [comap_unionHomeo]
    exact X.isLagrangian.sum Y.isLagrangian

variable {C : Type u}

/-- The marks of the union of two models at the circles of the first part. -/
theorem mark_unionModel_inl (P : Union S T U) (X : SmoothModel S) (Y : SmoothModel T)
    (i : S.index) (V : C) :
    (unionModel P X Y).mark (P.indexEquiv.symm (.inl i)) V = (X.mark i V).inl := by
  have hev : (unionModel P X Y).disc (P.indexEquiv.symm (.inl i)) =ᶠ[𝓝 0]
      Sum.inl ∘ X.disc i :=
    eventually_of_mem (closedBall_mem_nhds _ one_pos) fun w hw => unionHomeo_disc_inl P X Y i hw
  refine MarkedPoint.ext_of hev.self_of_nhds rfl ?_ rfl
  exact congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (-Complex.I))
    (hev.mfderiv_eq.trans (Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℂ))
      (M' := Y.surface.carrier) (X.disc i) 0))

/-- The marks of the union of two models at the circles of the second part. -/
theorem mark_unionModel_inr (P : Union S T U) (X : SmoothModel S) (Y : SmoothModel T)
    (i : T.index) (V : C) :
    (unionModel P X Y).mark (P.indexEquiv.symm (.inr i)) V = (Y.mark i V).inr := by
  have hev : (unionModel P X Y).disc (P.indexEquiv.symm (.inr i)) =ᶠ[𝓝 0]
      Sum.inr ∘ Y.disc i :=
    eventually_of_mem (closedBall_mem_nhds _ one_pos) fun w hw => unionHomeo_disc_inr P X Y i hw
  refine MarkedPoint.ext_of hev.self_of_nhds rfl ?_ rfl
  exact congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (-Complex.I))
    (hev.mfderiv_eq.trans (Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℂ))
      (M := X.surface.carrier) (Y.disc i) 0))

/-- **The decorated surface of the model of a disjoint union is the disjoint union** of those of
the parts, by the identity. -/
def unionModelIso (P : Union S T U) (X : SmoothModel S) (Y : SmoothModel T) {n : U.index → C}
    {l : S.index → C} {m : T.index → C} (hn : n = unionLab P l m) :
    SurfaceIso ((unionModel P X Y).decorate n) ((X.decorate l).sum (Y.decorate m)) where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) (X.surface.sum Y.surface).carrier ∞
  preserves := Manifold.Orientation.Preserves.id _
  image_marks := by
    refine ((image_congr fun p _ => MarkedPoint.map_refl p).trans (image_id' _)).trans ?_
    show range (fun i => (unionModel P X Y).mark i (n i)) =
      MarkedPoint.inl '' range (fun i => X.mark i (l i)) ∪
        MarkedPoint.inr '' range fun i => Y.mark i (m i)
    rw [← P.indexEquiv.symm.surjective.range_comp, Sum.range_eq, ← range_comp, ← range_comp]
    congr 1 <;> refine congrArg range (funext fun i => ?_)
    · show (unionModel P X Y).mark (P.indexEquiv.symm (.inl i)) _ = (X.mark i (l i)).inl
      rw [mark_unionModel_inl, hn]
      simp [unionLab]
      rfl
    · show (unionModel P X Y).mark (P.indexEquiv.symm (.inr i)) _ = (Y.mark i (m i)).inr
      rw [mark_unionModel_inr, hn]
      simp [unionLab]
      rfl
  comap_lagrangian := by
    show (U.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        (unionHomeo P X Y : C(U.surface.carrier, (X.surface.sum Y.surface).carrier)))).comap
      (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) = _
    rw [singularCohomologyB.map_id, Submodule.comap_id, comap_unionHomeo]
    rfl

/-- The union of representatives represents the union of the homeomorphisms. -/
theorem represents_unionModel {P : Union S T U} {P' : Union S' T' U'} {X : SmoothModel S}
    {Y : SmoothModel T} {X' : SmoothModel S'} {Y' : SmoothModel T'} {σ : S.index ≃ S'.index}
    {τ : T.index ≃ T'.index} {ρ : U.index ≃ U'.index} {h : DiscHomeo σ} {h' : DiscHomeo τ}
    {k : DiscHomeo ρ} (hk : ∀ x, P'.homeo (k.1 x) = Sum.map h.1 h'.1 (P.homeo x))
    {d : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X'.surface.carrier}
    {e : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier} (hd : X.Represents X' h d)
    (he : Y.Represents Y' h' e) :
    (unionModel P X Y).Represents (unionModel P' X' Y') k
      (ClosedOrientedManifold.sumCongr d e) := by
  obtain ⟨H, hH, h0, h1, hf⟩ := hd
  obtain ⟨K, hK, k0, k1, kf⟩ := he
  refine ⟨sumPath H K, fun t => ?_, fun x => ?_, fun x => ?_, fun i => ?_⟩
  · exact (congrArg Bijective (sumPath_slice H K t)).mpr ((hH t).sumMap (hK t))
  · show sumPath H K (0, x) =
      (X'.homeo.sumCongr Y'.homeo) (P'.homeo (k.1 ((unionHomeo P X Y).symm x)))
    rw [hk]
    rcases x with x | x
    · show Sum.inl (H (0, x)) = (X'.homeo.sumCongr Y'.homeo) (Sum.map h.1 h'.1
        (P.homeo (P.homeo.symm (Sum.inl (X.homeo.symm x)))))
      refine (congrArg Sum.inl (h0 x)).trans (Eq.symm ?_)
      exact congrArg (fun z => (X'.homeo.sumCongr Y'.homeo) (Sum.map h.1 h'.1 z))
        (P.homeo.apply_symm_apply (Sum.inl (X.homeo.symm x)))
    · show Sum.inr (K (0, x)) = (X'.homeo.sumCongr Y'.homeo) (Sum.map h.1 h'.1
        (P.homeo (P.homeo.symm (Sum.inr (Y.homeo.symm x)))))
      refine (congrArg Sum.inr (k0 x)).trans (Eq.symm ?_)
      exact congrArg (fun z => (X'.homeo.sumCongr Y'.homeo) (Sum.map h.1 h'.1 z))
        (P.homeo.apply_symm_apply (Sum.inr (Y.homeo.symm x)))
  · rcases x with x | x
    · exact congrArg Sum.inl (h1 x)
    · exact congrArg Sum.inr (k1 x)
  · obtain ⟨i | i, rfl⟩ := P.indexEquiv.symm.surjective i
    · rw [show (unionModel P X Y).disc (P.indexEquiv.symm (.inl i)) 0 = Sum.inl (X.disc i 0) from
        unionHomeo_disc_inl P X Y i (mem_closedBall_self zero_le_one)]
      refine eventually_of_mem (isOpenMap_inl.image_mem_nhds (hf i)) ?_
      rintro _ ⟨y, hy, rfl⟩ t
      exact congrArg Sum.inl (hy t)
    · rw [show (unionModel P X Y).disc (P.indexEquiv.symm (.inr i)) 0 = Sum.inr (Y.disc i 0) from
        unionHomeo_disc_inr P X Y i (mem_closedBall_self zero_le_one)]
      refine eventually_of_mem (isOpenMap_inr.image_mem_nhds (kf i)) ?_
      rintro _ ⟨y, hy, rfl⟩ t
      exact congrArg Sum.inr (hy t)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace IsWeightedCylinder

variable {A B Z : Cob (cobordismLaws C)}
  {f : A.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.surface.surface.carrier} {n : ℤ}

/-- An isomorphism after a weighted cylinder is absorbed by it. -/
theorem homMk_comp_ofIso {M : DecoratedCobordism A.surface B.surface}
    (hf : A.surface.surface.orientation.Preserves B.surface.surface.orientation f)
    (hfm : MarkedPoint.map f '' A.surface.marks = B.surface.marks) (hM : IsWeightedCylinder M f n)
    (g : SurfaceIso B.surface Z.surface) {M' : DecoratedCobordism A.surface Z.surface}
    (hM' : IsWeightedCylinder M' (f.trans g.toDiffeomorph) n) :
    Cob.homMk M hM.isAdmissible ≫ Cob.ofIso g = Cob.homMk M' hM'.isAdmissible := by
  obtain ⟨N, hN, hcyl⟩ := (cobordismLaws C).exists_cylinder g
  obtain ⟨G, hG⟩ := DecoratedCobordism.exists_isGluing M N
  obtain ⟨β, hβ, hL⟩ := Z.surface.isLagrangian
  rw [Cob.ofIso_eq_homMk g hN hcyl,
    Cob.homMk_comp hM.isAdmissible hN (hG.isAdmissible hM.isAdmissible hN) hG]
  have h := hM.of_isGluing hf hfm g.preserves g.image_marks (.of_isMappingCylinder hcyl) hG hβ
  rw [g.comap_lagrangian, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right _ _
    (fun a ha b hb => hL.apply_eq_zero ha hb), sub_zero, zero_add] at h
  exact Cob.homMk_congr _ _ (h.isDiffeomorphic hM')

/-- An isomorphism before a weighted cylinder is absorbed by it. -/
theorem ofIso_comp_homMk {M : DecoratedCobordism A.surface B.surface}
    (hf : A.surface.surface.orientation.Preserves B.surface.surface.orientation f)
    (hfm : MarkedPoint.map f '' A.surface.marks = B.surface.marks) (hM : IsWeightedCylinder M f n)
    (g : SurfaceIso Z.surface A.surface) {M' : DecoratedCobordism Z.surface B.surface}
    (hM' : IsWeightedCylinder M' (g.toDiffeomorph.trans f) n) :
    Cob.ofIso g ≫ Cob.homMk M hM.isAdmissible = Cob.homMk M' hM'.isAdmissible := by
  obtain ⟨N, hN, hcyl⟩ := (cobordismLaws C).exists_cylinder g
  obtain ⟨G, hG⟩ := DecoratedCobordism.exists_isGluing N M
  obtain ⟨β, hβ, -⟩ := B.surface.isLagrangian
  obtain ⟨α, hα, hLA⟩ := A.surface.isLagrangian
  rw [Cob.ofIso_eq_homMk g hN hcyl,
    Cob.homMk_comp hN hM.isAdmissible (hG.isAdmissible hN hM.isAdmissible) hG]
  have h := (IsWeightedCylinder.of_isMappingCylinder hcyl).of_isGluing g.preserves g.image_marks
    hf hfm hM hG hβ
  rw [g.comap_lagrangian, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem _
    (fun a ha b hb => ?_) (fun x hx _ _ _ => hx), sub_zero, add_zero] at h
  · exact Cob.homMk_congr _ _ (h.isDiffeomorphic hM')
  · rw [← ClosedOrientedManifold.IsCupPairing.apply_map_map (k := 1) hα hβ f hf a b]
    exact hLA.apply_eq_zero ha hb

end IsWeightedCylinder

/-- **The cobordism of a disjoint union of morphisms is the tensor product of theirs.** -/
theorem cylinderMor_union (P : Union S T U) (P' : Union S' T' U') (X : SmoothModel S)
    (Y : SmoothModel T) (X' : SmoothModel S') (Y' : SmoothModel T') (f : Morphism S S')
    (g : Morphism T T') (k : Morphism U U') {hf : S.surface.carrier ≃ₜ S'.surface.carrier}
    {hg : T.surface.carrier ≃ₜ T'.surface.carrier} {hk : U.surface.carrier ≃ₜ U'.surface.carrier}
    (hfr : f.IsRepresentedBy hf) (hgr : g.IsRepresentedBy hg) (hkr : k.IsRepresentedBy hk)
    (hcomm : ∀ x, P'.homeo (hk x) = Sum.map hf hg (P.homeo x))
    (hw : k.weight = f.weight + g.weight) (l : S'.index → C) (m : T'.index → C)
    (hl : unionLab P (fun i => l (f.perm i)) (fun i => m (g.perm i)) =
      fun i => unionLab P' l m (k.perm i)) :
    cylinderMor (unionModel P X Y) (unionModel P' X' Y') k (unionLab P' l m) ≫
        Cob.ofIso (L := cobordismLaws C)
          (S := ⟨(unionModel P' X' Y').decorate (unionLab P' l m)⟩)
          (T := ⟨(X'.decorate l).sum (Y'.decorate m)⟩) (unionModelIso P' X' Y' rfl) =
      Cob.ofIso (L := cobordismLaws C)
          (S := ⟨(unionModel P X Y).decorate fun i => unionLab P' l m (k.perm i)⟩)
          (T := ⟨(X.decorate fun i => l (f.perm i)).sum (Y.decorate fun i => m (g.perm i))⟩)
          (unionModelIso P X Y hl.symm) ≫
        (cylinderMor X X' f l ⊗ₘ cylinderMor Y Y' g m) := by
  obtain ⟨hf', hfe⟩ := hfr
  obtain ⟨hg', hge⟩ := hgr
  obtain ⟨hk', hke⟩ := hkr
  obtain ⟨d, A, hd, hA⟩ := exists_cylinder_represents X X' (σ := f.perm) ⟨hf, hf'⟩ f.weight l
  obtain ⟨e, B, he, hB⟩ := exists_cylinder_represents Y Y' (σ := g.perm) ⟨hg, hg'⟩ g.weight m
  have hD := represents_unionModel (k := (⟨hk, hk'⟩ : DiscHomeo k.perm)) hcomm hd he
  let D := ClosedOrientedManifold.sumCongr d e
  let J := unionModelIso P X Y (n := fun i => unionLab P' l m (k.perm i)) hl.symm
  let J' := unionModelIso P' X' Y' (n := unionLab P' l m) rfl
  have hDm := hD.image_marks (unionLab P' l m)
  have hsum : MarkedPoint.map D ''
      ((X.decorate fun i => l (f.perm i)).sum (Y.decorate fun i => m (g.perm i))).marks =
        ((X'.decorate l).sum (Y'.decorate m)).marks := by
    refine (MarkedPoint.image_sum D (fun p => (MarkedPoint.map d p).inl)
      (fun p => (MarkedPoint.map e p).inr) (fun p => MarkedPoint.map_inl _ p rfl rfl rfl ?_)
      fun p => MarkedPoint.map_inr _ p rfl rfl rfl ?_).trans ?_
    · exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
        (Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := Y'.surface.carrier) (⇑d) p.pt)
    · exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
        (Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := X'.surface.carrier) (⇑e) p.pt)
    · exact congrArg₂ (· ∪ ·)
        ((image_image MarkedPoint.inl (MarkedPoint.map d) _).symm.trans
          (congrArg (image MarkedPoint.inl) (hd.image_marks l)))
        ((image_image MarkedPoint.inr (MarkedPoint.map e) _).symm.trans
          (congrArg (image MarkedPoint.inr) (he.image_marks m)))
  have hDp : (X.surface.sum Y.surface).orientation.Preserves
      (X'.surface.sum Y'.surface).orientation D :=
    ClosedOrientedManifold.preserves_sumCongr hd.preserves he.preserves
  have hmix : MarkedPoint.map D ''
      ((unionModel P X Y).decorate fun i => unionLab P' l m (k.perm i)).marks =
        ((X'.decorate l).sum (Y'.decorate m)).marks := by
    rw [← hsum, ← J.image_marks]
    exact congrArg _ (by
      exact ((image_congr fun p _ => MarkedPoint.map_refl p).trans (image_id' _)).symm)
  obtain ⟨Z₀, hZ₀⟩ := IsWeightedCylinder.exists_of_image_marks
    (S := (unionModel P X Y).decorate fun i => unionLab P' l m (k.perm i))
    (T := (unionModel P' X' Y').decorate (unionLab P' l m)) (f := D) hDp hDm k.weight
  obtain ⟨Z₁, hZ₁⟩ := IsWeightedCylinder.exists_of_image_marks
    (S := (unionModel P X Y).decorate fun i => unionLab P' l m (k.perm i))
    (T := (X'.decorate l).sum (Y'.decorate m)) (f := D) hDp hmix k.weight
  obtain ⟨Z₂, hZ₂⟩ := IsWeightedCylinder.exists_of_image_marks
    (S := (X.decorate fun i => l (f.perm i)).sum (Y.decorate fun i => m (g.perm i)))
    (T := (X'.decorate l).sum (Y'.decorate m)) (f := D) hDp hsum k.weight
  have hU : A.IsDisjointUnion B Z₂ := by
    obtain ⟨Ψ, h1, h2, h3, -⟩ := hA.1.isDisjointUnion hB.1 hZ₂.1
    exact ⟨Ψ, h1, h2, h3, by rw [hZ₂.2, hA.2, hB.2, hw]⟩
  rw [cylinderMor_eq_homMk k _ hke hD hZ₀, cylinderMor_eq_homMk f l hfe hd hA,
    cylinderMor_eq_homMk g m hge he hB]
  refine (IsWeightedCylinder.homMk_comp_ofIso
    (A := ⟨(unionModel P X Y).decorate fun i => unionLab P' l m (k.perm i)⟩)
    (B := ⟨(unionModel P' X' Y').decorate (unionLab P' l m)⟩)
    (Z := ⟨(X'.decorate l).sum (Y'.decorate m)⟩) hDp hDm hZ₀ J' (M' := Z₁) ?_).trans ?_
  · exact (congrArg (IsWeightedCylinder Z₁ · k.weight)
      (Diffeomorph.ext fun x => rfl : D.trans J'.toDiffeomorph = D)).mpr hZ₁
  · refine Eq.trans ?_ (congrArg (Cob.ofIso J ≫ ·) (Cob.homMk_tensor hA.isAdmissible
      hB.isAdmissible hZ₂.isAdmissible hU)).symm
    refine (IsWeightedCylinder.ofIso_comp_homMk
      (A := ⟨(X.decorate fun i => l (f.perm i)).sum (Y.decorate fun i => m (g.perm i))⟩)
      (B := ⟨(X'.decorate l).sum (Y'.decorate m)⟩)
      (Z := ⟨(unionModel P X Y).decorate fun i => unionLab P' l m (k.perm i)⟩) hDp hsum hZ₂ J
      (M' := Z₁) ?_).symm
    exact (congrArg (IsWeightedCylinder Z₁ · k.weight)
      (Diffeomorph.ext fun x => rfl : J.toDiffeomorph.trans D = D)).mpr hZ₁

end BordismPresentation.ModularFunctor

end
