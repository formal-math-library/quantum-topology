/-
Tests for framed surfaces and derived surfaces in 4-manifolds.
-/
import Canon.TopManifold.FramedSurface
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.FramingWinding
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.TorusFirstCohomology
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Surface.Basic.Sanity
import Canon.TopManifold.LocalOrientation.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Tests for framed surfaces

The zero section of the trivial plane bundle over a closed surface is a framed surface for the
whole fundamental group.  Over the sphere it is one for the trivial subgroup, so an `(n)`-surface
for every `n`; over the torus it is a `(0)`-surface but none for the trivial subgroup and no
`(1)`-surface.  One base point suffices when the subgroups are carried into one another by paths,
as the derived subgroups and the transports of a normal subgroup are.  The predicates are exactly
the underlying sets of surfaces with the full data of the source, an orientation, an embedding with
trivial normal bundle and a whisker from the base point, and neither datum restricts the set.
The plane, which is not compact, is no framed surface of Euclidean 4-space.  Two complementary
coordinate planes meet transversely in one point; a plane and itself, two parallel planes, and a
plane and one of its points do not, nor do a plane and a paraboloid tangent to it, whose only
common point is the point of contact.  Meeting once transversely is symmetric and invariant under
homeomorphisms.  The whole sphere is no framed surface of itself, and over the projective plane,
which is not orientable, or two spheres, which are not connected, the zero section is none; a
framed surface in a 4-manifold misses the boundary.  The loops on an `(n)`-surface die in every homomorphism to a group of derived
length at most `n`.

The framed surfaces are the images of closed smooth oriented surfaces under embeddings that extend
to open embeddings of the product with the plane, and smoothly embedded surfaces with product
neighbourhoods in a smooth 4-manifold are among them.  The two sphere factors of `S² × S²` are
`(n)`-surfaces for every `n` and meet transversely in one point, though no chart covers the whole
manifold; a plane and two parallel complementary planes share two points, so do not meet once.
-/

namespace TopManifold.FramedSurfaceSanity

open Topology Metric CategoryTheory
open scoped Manifold ContDiff

/-- The zero section of `X × ℝ²`. -/
def zeroSection (X : Type) [TopologicalSpace X] : Set (X × EuclideanSpace ℝ (Fin 2)) :=
  {p | p.2 = 0}

/-- The zero section is a copy of the base. -/
def zeroSectionHomeomorph (X : Type) [TopologicalSpace X] : zeroSection X ≃ₜ X where
  toFun p := p.1.1
  invFun x := ⟨(x, 0), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The zero section over a closed surface is a framed surface for the whole fundamental
group. -/
theorem isFramedSurface_zeroSection (X : Type) [TopologicalSpace X] (g : ℕ)
    (hX : Surface.IsOfType X g 0 0) : IsFramedSurface (fun _ => ⊤) (zeroSection X) := by
  refine ⟨⟨g, (Surface.BasicSanity.isOfType_congr (zeroSectionHomeomorph X) g 0 0).2 hX⟩,
    ⟨fun q => (zeroSectionHomeomorph X q.1, q.2), ?_, fun s => Prod.ext rfl s.2.symm⟩,
    fun _ => le_top⟩
  exact ((zeroSectionHomeomorph X).prodCongr (Homeomorph.refl _)).isOpenEmbedding

/-- The plane in Euclidean 4-space is not a framed surface: it is not compact. -/
theorem not_isFramedSurface_plane :
    ¬ IsFramedSurface (fun _ => ⊤) {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0} := by
  rintro ⟨⟨g, hg⟩, -⟩
  have := Surface.BasicSanity.compactSpace_of_isOfType hg
  have hc : IsCompact {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0} :=
    isCompact_iff_compactSpace.2 this
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  have hx : EuclideanSpace.single (0 : Fin 4) (|R| + 1) ∈
      {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0} := by simp
  have h := hR hx
  rw [mem_closedBall, dist_zero_right] at h
  simp at h
  have h1 : |R| + 1 ≤ R := le_trans (le_abs_self _) h
  linarith [le_abs_self R]

/-- A point is not a framed surface. -/
theorem not_isFramedSurface_singleton :
    ¬ IsFramedSurface (fun _ => ⊤) ({0} : Set (EuclideanSpace ℝ (Fin 4))) := by
  rintro ⟨⟨g, hg⟩, -⟩
  obtain ⟨e⟩ := hg.nonempty_homeomorph_standard
  have h1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Surface.standard g :=
    Surface.BasicSanity.outer_point_mem g
  have h2 : (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Surface.standard g := by
    simp [Surface.standard]
  have := e.symm.injective (Subsingleton.elim (e.symm ⟨_, h1⟩) (e.symm ⟨_, h2⟩))
  have := congrArg (fun q : Surface.standard g => (q : EuclideanSpace ℝ (Fin 3)) 0) this
  simp at this
  norm_num at this

/-- The zero section over the projective plane is no framed surface: the plane is not orientable. -/
theorem not_isFramedSurface_projectivePlane :
    ¬ IsFramedSurface (fun _ => ⊤) (zeroSection (MulAction.orbitRel.Quotient
      (sphere (0 : ℝ) 1) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  rintro ⟨⟨g, hg⟩, -⟩
  exact Surface.BasicSanity.not_isOfType_sphere_mod_antipodal g 0 0
    ((Surface.BasicSanity.isOfType_congr (zeroSectionHomeomorph _) g 0 0).1 hg)

/-- Two spheres together are no framed surface: a surface is connected. -/
theorem not_isFramedSurface_two_spheres :
    ¬ IsFramedSurface (fun _ => ⊤) (zeroSection (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  rintro ⟨⟨g, hg⟩, -⟩
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ((NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))).2 zero_le_one).to_subtype
  exact Surface.BasicSanity.not_isOfType_sum g 0 0
    ((Surface.BasicSanity.isOfType_congr (zeroSectionHomeomorph _) g 0 0).1 hg)

/-- A framed surface has a flat chart at each of its points, so lies off the boundary of a
4-manifold. -/
theorem disjoint_boundary_of_isFramedSurface {W : Type} [TopologicalSpace W]
    {N : ∀ x : W, Subgroup (FundamentalGroup W x)} {S : Set W} (h : IsFramedSurface N S) :
    Disjoint S (boundary 4 W) := by
  obtain ⟨⟨g, hg⟩, ⟨ν, hν, hν0⟩, -⟩ := h
  refine Set.disjoint_left.2 fun w hw => ?_
  obtain ⟨e, he⟩ := hg.isPlanarAt_of_closed ⟨w, hw⟩
  have : Nonempty (↥S × EuclideanSpace ℝ (Fin 2)) := ⟨(⟨w, hw⟩, 0)⟩
  let ν' := hν.toOpenPartialHomeomorph ν
  refine notMem_boundary_of_mem_source (n := 4)
    ((ν'.symm.trans (e.prod (OpenPartialHomeomorph.refl _))).transHomeomorph
      (euclideanAppend 2 2)) ?_
  refine ⟨⟨(⟨w, hw⟩, 0), trivial, hν0 _⟩, ?_⟩
  have hw' : ν'.symm w = (⟨w, hw⟩, 0) := by
    conv_lhs => rw [show w = ν' (⟨w, hw⟩, 0) from (hν0 ⟨w, hw⟩).symm]
    exact ν'.left_inv trivial
  show ν'.symm w ∈ (e.prod (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2)))).source
  rw [hw']
  exact ⟨he, trivial⟩

/-- The whole 2-sphere is not a framed surface of itself: no room is left for a normal plane. -/
theorem not_isFramedSurface_univ_sphere :
    ¬ IsFramedSurface (fun _ => ⊤) (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  rintro ⟨-, ⟨ν, hν, hν0⟩, -⟩
  have hv : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := fun h => by
    simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))).2
    (zero_le_one : (0 : ℝ) ≤ 1)
  have h : ν (⟨_, trivial⟩, 0) = ν (⟨⟨x, hx⟩, trivial⟩, EuclideanSpace.single (0 : Fin 2) 1) :=
    hν0 ⟨ν (⟨⟨x, hx⟩, trivial⟩, EuclideanSpace.single (0 : Fin 2) 1), trivial⟩
  exact hv (congrArg Prod.snd (hν.injective h)).symm

/-- The zero section over the sphere is a framed surface for the trivial subgroup. -/
theorem isFramedSurface_bot_sphere :
    IsFramedSurface (fun _ => ⊥) (zeroSection (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨hg, hν, -⟩ := isFramedSurface_zeroSection _ 0 Surface.BasicSanity.isOfType_sphere
  refine ⟨hg, hν, fun x => ?_⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (zeroSection (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    (zeroSectionHomeomorph _).toHomotopyEquiv.simplyConnectedSpace
  rintro _ ⟨p, rfl⟩
  rw [Subsingleton.elim p 1, map_one]
  exact one_mem _

/-- The zero section over the sphere is an `(n)`-surface for every `n`. -/
theorem isFramedDerivedSurface_sphere (n : ℕ) :
    IsFramedDerivedSurface n (zeroSection (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨hg, hν, h⟩ := isFramedSurface_bot_sphere
  exact ⟨hg, hν, fun x => (h x).trans bot_le⟩

/-- The zero section over the torus is a `(0)`-surface. -/
theorem isFramedDerivedSurface_zero_torus :
    IsFramedDerivedSurface 0 (zeroSection (Circle × Circle)) :=
  isFramedSurface_zeroSection _ 1 Surface.BasicSanity.isOfType_torus

/-- The zero section over the torus `ℝ²/ℤ²` is not a framed surface for the trivial subgroup. -/
theorem not_isFramedSurface_bot_torus :
    ¬ IsFramedSurface (fun _ => ⊥) (zeroSection (UnitAddCircle × UnitAddCircle)) := by
  rintro ⟨-, -, h⟩
  let X := UnitAddCircle × UnitAddCircle
  let b : X := (0, 0)
  let inc : C(zeroSection X, X × EuclideanSpace ℝ (Fin 2)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let pr : C(X × EuclideanSpace ℝ (Fin 2), X) := ⟨Prod.fst, continuous_fst⟩
  let sec : C(X, zeroSection X) :=
    ⟨(zeroSectionHomeomorph X).symm, (zeroSectionHomeomorph X).symm.continuous⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Path b b, FundamentalGroup.fromPath ⟦γ⟧ ≠ 1 := by
    by_contra! hc
    have h1 := AlgebraicTopology.TorusCup.windOne_loopOne
    have : AlgebraicTopology.TorusCup.loopOne = 0 := by
      apply Additive.toMul.injective
      exact hc _
    rw [this, map_zero] at h1
    exact zero_ne_one h1
  let p := FundamentalGroup.map sec b (FundamentalGroup.fromPath ⟦γ⟧)
  have h2 : FundamentalGroup.map inc (sec b) p = 1 :=
    Subgroup.mem_bot.1 (h (sec b) ⟨p, rfl⟩)
  have h3 : FundamentalGroup.map pr (inc (sec b)) (FundamentalGroup.map inc (sec b) p) =
      FundamentalGroup.fromPath ⟦γ⟧ := by
    change FundamentalGroup.fromPath ⟦((γ.map sec.continuous).map inc.continuous).map pr.continuous⟧
      = FundamentalGroup.fromPath ⟦γ⟧
    rfl
  rw [h2, map_one] at h3
  exact hγ h3.symm

/-- The zero section over the torus `ℝ²/ℤ²` is not a `(1)`-surface, the fundamental group of the
torus being abelian. -/
theorem not_isFramedDerivedSurface_one_torus :
    ¬ IsFramedDerivedSurface 1 (zeroSection (UnitAddCircle × UnitAddCircle)) := by
  rintro ⟨hg, hν, h⟩
  refine not_isFramedSurface_bot_torus ⟨hg, hν, fun x => (h x).trans ?_⟩
  change derivedSeries _ 1 ≤ ⊥
  rw [derivedSeries_succ, derivedSeries_zero, le_bot_iff,
    Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro p _
  refine Subgroup.mem_centralizer_iff.2 fun q _ => ?_
  let pr : C((UnitAddCircle × UnitAddCircle) × EuclideanSpace ℝ (Fin 2),
      UnitAddCircle × UnitAddCircle) := ⟨Prod.fst, continuous_fst⟩
  have hinj : Function.Injective (FundamentalGroup.map pr x.1) := fun u v huv => by
    apply (FundamentalGroup.prodMulEquiv x.1.1 x.1.2).injective
    exact Prod.ext huv (Subsingleton.elim _ _)
  apply hinj
  rw [map_mul, map_mul]
  apply (FundamentalGroup.prodMulEquiv _ _).injective
  rw [map_mul, map_mul]
  refine Prod.ext ?_ ?_ <;>
    exact (AddCircle.fundamentalGroupEquiv 1 _).injective
      ((map_mul _ _ _).trans ((mul_comm _ _).trans (map_mul _ _ _).symm))

/-- An `(n+1)`-surface is an `(n)`-surface, and the `(0)`-surfaces are the framed surfaces for
the whole fundamental group. -/
theorem isFramedDerivedSurface_antitone {W : Type} [TopologicalSpace W] (S : Set W) (n : ℕ) :
    (IsFramedDerivedSurface (n + 1) S → IsFramedDerivedSurface n S) ∧
      (IsFramedSurface (fun _ => ⊤) S ↔ IsFramedDerivedSurface 0 S) :=
  ⟨fun h => ⟨h.1, h.2.1, fun x => (h.2.2 x).trans (derivedSeries_antitone _ n.le_succ)⟩,
    Iff.rfl⟩

/-- The loops on an `(n)`-surface die in every solvable quotient of derived length at most `n`. -/
theorem isFramedDerivedSurface_kills_solvable : ∀ (W : Type) (_ : TopologicalSpace W) (S : Set W)
    (n : ℕ) (H : Type) (_ : Group H), derivedSeries H n = ⊥ → IsFramedDerivedSurface n S →
      ∀ (x : S) (f : FundamentalGroup W (x : W) →* H) (p : FundamentalGroup S x),
        f (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, W)) x p) = 1 := by
  intro W _ S n H _ hH hS x f p
  have h := map_derivedSeries_le_derivedSeries f n
    (Subgroup.mem_map_of_mem f (hS.2.2 x ⟨p, rfl⟩))
  rwa [hH, Subgroup.mem_bot] at h

/-- One base point suffices: on a closed framed surface the loops lie in `N` at every point as
soon as they do at one, if the transport along any path carries `N` into `N`. -/
theorem isFramedSurface_of_basePoint {W : Type} [TopologicalSpace W] {S : Set W}
    {N : ∀ x : W, Subgroup (FundamentalGroup W x)}
    (hN : ∀ (a b : W) (γ : Path a b),
      (N a).map (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom ≤ N b)
    (h : IsFramedSurface (fun _ => ⊤) S) (x : S)
    (hx : (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, W)) x).range ≤ N x) :
    IsFramedSurface N S := by
  obtain ⟨⟨g, hg⟩, hν, -⟩ := h
  refine ⟨⟨g, hg⟩, hν, fun y => ?_⟩
  obtain ⟨e⟩ := hg.nonempty_homeomorph_standard
  have : PathConnectedSpace (Surface.standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
  have : PathConnectedSpace S := e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨γ⟩ := this.joined x y
  rintro _ ⟨q, rfl⟩
  obtain ⟨p, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective q
  refine hN x y (γ.map continuous_subtype_val) ⟨_, hx ⟨p, rfl⟩, ?_⟩
  induction p using Quotient.ind with
  | _ δ =>
    change ⟦(γ.map continuous_subtype_val).symm.trans
        ((δ.map continuous_subtype_val).trans (γ.map continuous_subtype_val))⟧ =
      (⟦(γ.symm.trans (δ.trans γ)).map continuous_subtype_val⟧ :
        Path.Homotopic.Quotient (y : W) y)
    simp [Path.map_symm, Path.map_trans]
    rfl

/-- The derived subgroups are carried into one another by paths, so for `(n)`-surfaces one base
point suffices. -/
theorem isFramedDerivedSurface_of_basePoint {W : Type} [TopologicalSpace W] {S : Set W} {n : ℕ}
    (h : IsFramedSurface (fun _ => ⊤) S) (x : S)
    (hx : (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, W)) x).range ≤
      derivedSeries (FundamentalGroup W x) n) :
    IsFramedDerivedSurface n S :=
  isFramedSurface_of_basePoint
    (fun _ _ _ => map_derivedSeries_le_derivedSeries _ n) h x hx

/-- A normal subgroup at one point gives the same subgroup at another whichever path carries it,
so surfaces for it need no whisker. -/
theorem map_normal_eq_of_paths {W : Type} [TopologicalSpace W] {a b : W}
    (N : Subgroup (FundamentalGroup W a)) [N.Normal] (γ δ : Path a b) :
    N.map (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom =
      N.map (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom := by
  let c : FundamentalGroup W a := FundamentalGroup.fromPath ⟦γ.trans δ.symm⟧
  have key : ∀ p, FundamentalGroup.fundamentalGroupMulEquivOfPath γ p =
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ (c * p * c⁻¹) := fun p => by
    let u : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := ⟦γ⟧
    let v : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := ⟦δ⟧
    change Groupoid.inv u ≫ p ≫ u =
      Groupoid.inv v ≫ (Groupoid.inv (u ≫ Groupoid.inv v) ≫ p ≫ (u ≫ Groupoid.inv v)) ≫ v
    simp [Groupoid.inv_eq_inv]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨c * p * c⁻¹, Subgroup.Normal.conj_mem ‹_› p hp c, (key p).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨c⁻¹ * p * c, Subgroup.Normal.conj_mem' ‹_› p hp c, ?_⟩
    refine (key _).trans (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath δ) ?_)
    group

/-- Two complementary coordinate planes of `ℝ⁴` meet transversely in one point. -/
theorem meetOnceTransversely_planes :
    MeetOnceTransversely {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
      {y | y 0 = 0 ∧ y 1 = 0} := by
  refine ⟨0, ?_, OpenPartialHomeomorph.refl _, Set.mem_univ _, by simp, by simp⟩
  ext y
  refine ⟨fun ⟨⟨h2, h3⟩, h0, h1⟩ => ?_, fun h => by simp_all⟩
  exact PiLp.ext fun i => by fin_cases i <;> simp [h0, h1, h2, h3]

/-- A plane does not meet itself transversely in one point. -/
theorem not_meetOnceTransversely_self :
    ¬ MeetOnceTransversely {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
      {y | y 2 = 0 ∧ y 3 = 0} := by
  rintro ⟨p, hp, -⟩
  rw [Set.inter_self] at hp
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ({p} : Set _) := hp ▸ by simp
  have h1 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ ({p} : Set _) := hp ▸ by simp
  rw [Set.mem_singleton_iff] at h0 h1
  simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) (h0.trans h1.symm)

/-- Two parallel planes do not meet. -/
theorem not_meetOnceTransversely_parallel :
    ¬ MeetOnceTransversely {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
      {y | y 2 = 1 ∧ y 3 = 0} := by
  rintro ⟨p, hp, -⟩
  have h : p ∈ ({p} : Set _) := rfl
  rw [← hp] at h
  exact zero_ne_one (h.1.1.symm.trans h.2.1)

/-- Two planes sharing a line do not meet in one point only. -/
theorem not_meetOnceTransversely_line :
    ¬ MeetOnceTransversely {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
      {y | y 1 = 0 ∧ y 3 = 0} := by
  rintro ⟨p, hp, -⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ({p} : Set _) := hp ▸ by simp
  have h1 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ ({p} : Set _) := hp ▸ by simp
  rw [Set.mem_singleton_iff] at h0 h1
  simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) (h0.trans h1.symm)

/-- A plane and one of its points share exactly that point but do not meet transversely. -/
theorem not_meetOnceTransversely_singleton :
    ¬ MeetOnceTransversely {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0} {0} := by
  rintro ⟨p, hp, Φ, hps, -, hT⟩
  have hpm : p ∈ {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0} ∩ {0} := hp ▸ rfl
  have hq : Φ p ∈ Φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0} := hT ▸ ⟨p, ⟨hps, hpm.2⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ p) hq.1
  have hzT : Φ p + EuclideanSpace.single (2 : Fin 4) (ε / 2) ∈ Φ.target := by
    apply hball
    simp [abs_of_pos hε, div_lt_self hε one_lt_two]
  have h1 : Φ p + EuclideanSpace.single (2 : Fin 4) (ε / 2) ∈
      Φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0} := ⟨hzT, by simpa using hq.2⟩
  rw [← hT] at h1
  obtain ⟨a, ha, hae⟩ := h1
  rw [(Set.mem_singleton_iff.1 ha.2).trans (Set.mem_singleton_iff.1 hpm.2).symm] at hae
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) hae
  simp at this
  linarith

/-- Meeting once transversely is symmetric. -/
theorem meetOnceTransversely_symm {W : Type} [TopologicalSpace W] {S T : Set W}
    (h : MeetOnceTransversely S T) : MeetOnceTransversely T S := by
  obtain ⟨p, hp, Φ, hps, hS, hT⟩ := h
  let P : EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun y => !₂[y 2, y 3, y 0, y 1]
      invFun := fun y => !₂[y 2, y 3, y 0, y 1]
      left_inv := fun y => PiLp.ext fun i => by fin_cases i <;> rfl
      right_inv := fun y => PiLp.ext fun i => by fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have key : ∀ A : Set W, ∀ U V : Set (EuclideanSpace ℝ (Fin 4)),
      Φ '' (Φ.source ∩ A) = Φ.target ∩ U → P.symm ⁻¹' U = V →
        Φ.transHomeomorph P '' ((Φ.transHomeomorph P).source ∩ A) =
          (Φ.transHomeomorph P).target ∩ V := by
    rintro A U V hA rfl
    show (P ∘ Φ) '' (Φ.source ∩ A) = P.symm ⁻¹' Φ.target ∩ P.symm ⁻¹' U
    rw [Set.image_comp, hA, Homeomorph.image_eq_preimage_symm, Set.preimage_inter]
  refine ⟨p, by rw [Set.inter_comm, hp], Φ.transHomeomorph P, hps, key T _ _ hT ?_, key S _ _ hS ?_⟩
  · rfl
  · rfl

/-- Meeting once transversely is invariant under homeomorphisms. -/
theorem meetOnceTransversely_image_iff {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    (e : W ≃ₜ W') (S T : Set W) :
    MeetOnceTransversely (e '' S) (e '' T) ↔ MeetOnceTransversely S T := by
  have key : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) (A B : Set X),
      MeetOnceTransversely A B → MeetOnceTransversely (f '' A) (f '' B) := by
    intro X Y _ _ f A B h
    obtain ⟨p, hp, Φ, hps, hA, hB⟩ := h
    refine ⟨f p, by rw [← Set.image_inter f.injective, hp, Set.image_singleton],
      f.symm.toOpenPartialHomeomorph.trans Φ, by simpa using hps, ?_, ?_⟩
    all_goals
      simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_apply,
        Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_target,
        Set.univ_inter, Set.inter_univ, Set.preimage_univ, Set.image_comp, Homeomorph.image_symm,
        Set.preimage_inter, Set.preimage_preimage, f.symm_apply_apply, Set.preimage_id',
        Set.preimage_image_eq _ f.injective]
    exacts [hA, hB]
  refine ⟨fun h => ?_, key e S T⟩
  simpa [Set.image_image] using key e.symm _ _ h

/-- A plane and a paraboloid tangent to it meet in their point of contact alone, but not
transversely: a chart would make the punctured paraboloid wind once about the plane, although it
lies in a convex region off the plane. -/
theorem not_meetOnceTransversely_tangent :
    ¬ MeetOnceTransversely {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
      {y | y 2 = y 0 ^ 2 + y 1 ^ 2 ∧ y 3 = 0} := by
  rintro ⟨p, hp, Φ, hps, hS, hT⟩
  obtain rfl : p = 0 := by
    have h : p ∈ ({p} : Set _) := rfl
    rw [← hp] at h
    obtain ⟨⟨h2, h3⟩, h4, -⟩ := h
    rw [h2] at h4
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [h2, h3] <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hA : ∀ z ∈ Φ.source, Φ z 2 = 0 → Φ z 3 = 0 → z 2 = 0 := fun z hz h2 h3 => by
    obtain ⟨a, ⟨ha, haS⟩, hae⟩ := hS.ge ⟨Φ.map_source hz, h2, h3⟩
    rw [Φ.injOn ha hz hae] at haS
    exact haS.1
  have hp0 : Φ 0 = 0 := by
    have h1 := (hS.le ⟨0, ⟨hps, by simp⟩, rfl⟩).2
    have h2 := (hT.le ⟨0, ⟨hps, by simp⟩, rfl⟩).2
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 Φ.open_source 0 hps
  have h0T : (0 : EuclideanSpace ℝ (Fin 4)) ∈ Φ.target := hp0 ▸ Φ.map_source hps
  have h00 : Φ.symm 0 = 0 := by simpa [hp0] using Φ.left_inv hps
  have hopen : IsOpen (Φ.symm.source ∩ Φ.symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 4)) δ) :=
    Φ.symm.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨η, hη, hηball⟩ := Metric.isOpen_iff.1 hopen 0
    ⟨h0T, by simp [h00, hδ]⟩
  -- the circle of radius `r` in the plane that corresponds to the paraboloid
  let r : ℝ := η / 2
  have hr : 0 < r := half_pos hη
  let d : ℝ → EuclideanSpace ℝ (Fin 4) := fun s =>
    !₂[0, 0, r * Real.cos (2 * Real.pi * s), r * Real.sin (2 * Real.pi * s)]
  have hd : ∀ s, d s ∈ Φ.symm.source ∩ Φ.symm ⁻¹' ball 0 δ := fun s => hηball <| by
    have hn : ‖d s‖ = r := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) hr.le]
      simp [Fin.sum_univ_four, d, mul_pow, ← mul_add]
    rw [mem_ball_zero_iff, hn]
    exact half_lt_self hη
  let c : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => Φ.symm (d s)
  have hc : Continuous c :=
    Φ.symm.continuousOn.comp_continuous (by fun_prop) fun s => (hd s).1
  have hpos : ∀ s, 0 < c s 2 := fun s => by
    obtain ⟨a, ⟨ha, h2, h3⟩, hae⟩ := hT.ge ⟨(hd s).1, by simp [d], by simp [d]⟩
    have hca : c s = a := by rw [show c s = Φ.symm (d s) from rfl, ← hae, Φ.left_inv ha]
    rw [hca, h2]
    by_contra h
    have h01 : a 0 = 0 ∧ a 1 = 0 := by
      constructor <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have : a = 0 := PiLp.ext fun i => by fin_cases i <;> simp [h2, h3, h01.1, h01.2]
    rw [this, hp0] at hae
    have h2' := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) hae
    have h3' := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) hae
    simp [d, hr.ne'] at h2' h3'
    simpa [h2', h3'] using Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  let z : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 4) := fun q =>
    (1 - (q.1 : ℝ)) • c 0 + (q.1 : ℝ) • c q.2
  have hz : ∀ q, z q ∈ Φ.source ∧ 0 < z q 2 := fun q => by
    have hK : Convex ℝ (ball (0 : EuclideanSpace ℝ (Fin 4)) δ ∩
        {y : EuclideanSpace ℝ (Fin 4) | 0 < y 2}) :=
      (convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).toLinearMap)
    obtain ⟨h1, h2⟩ : z q ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) δ ∩
        {y : EuclideanSpace ℝ (Fin 4) | 0 < y 2} :=
      hK ⟨(hd 0).2, hpos 0⟩ ⟨(hd _).2, hpos _⟩ (sub_nonneg.2 q.1.2.2) q.1.2.1
        (sub_add_cancel 1 (q.1 : ℝ))
    exact ⟨hball h1, h2⟩
  let H : unitInterval × unitInterval → ℂ := fun q => ⟨Φ (z q) 2 / r, Φ (z q) 3 / r⟩
  refine Complex.not_exists_loop_homotopy_one_exp H ?_ ?_ ?_ ?_ ?_
  · have : Continuous fun q => Φ (z q) :=
      Φ.continuousOn.comp_continuous (by fun_prop) fun q => (hz q).1
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _ |>.comp this)).div_const r).prodMk
        (((continuous_apply 3).comp (PiLp.continuous_ofLp 2 _ |>.comp this)).div_const r))).congr
      fun q => by simp [H, Complex.ext_iff]
  · intro q h
    have h2 := congrArg Complex.re h
    have h3 := congrArg Complex.im h
    simp [H, hr.ne'] at h2 h3
    exact (hz q).2.ne' (hA _ (hz q).1 h2 h3)
  · intro t
    simp [H, z, c, d]
  · intro s
    have : z (0, s) = c 0 := by simp [z]
    simp only [H, this, c, Φ.right_inv (hd 0).1]
    apply Complex.ext <;> simp [d, hr.ne']
  · intro s
    have : z (1, s) = c s := by simp [z]
    simp only [H, this, c, Φ.right_inv (hd s).1]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (s : ℝ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    apply Complex.ext <;> simp [d, hr.ne', Complex.exp_re, Complex.exp_im]

/-- Framed surfaces in the parametrised form: the images of the closed oriented standard surfaces
under maps that extend to open embeddings of the product with the plane. -/
theorem isFramedSurface_range {W : Type} [TopologicalSpace W]
    {N : ∀ x : W, Subgroup (FundamentalGroup W x)} {g : ℕ}
    (ν : Surface.standard g × EuclideanSpace ℝ (Fin 2) → W) (hν : IsOpenEmbedding ν)
    (f : C(Surface.standard g, W)) (hf : ∀ x, f x = ν (x, 0))
    (hN : ∀ x, (FundamentalGroup.map f x).range ≤ N (f x)) :
    IsFramedSurface N (Set.range f) := by
  have hemb : IsEmbedding f := by
    have : (⇑f) = ν ∘ fun x => (x, 0) := funext hf
    rw [this]
    exact hν.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let e : Surface.standard g ≃ₜ Set.range f := hemb.toHomeomorph
  refine ⟨⟨g, (Surface.BasicSanity.isOfType_congr e.symm g 0 0).2
      ((Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)))⟩, ⟨fun q => ν (e.symm q.1, q.2), ?_, fun s => ?_⟩,
    fun s => ?_⟩
  · exact hν.comp (e.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
  · show ν (e.symm s, 0) = s
    rw [← hf (e.symm s)]
    exact congrArg Subtype.val (e.apply_symm_apply s)
  · obtain ⟨x, rfl⟩ := e.surjective s
    rintro _ ⟨q, rfl⟩
    obtain ⟨p, rfl⟩ : ∃ p, FundamentalGroup.map (⟨e, e.continuous⟩ :
        C(Surface.standard g, Set.range f)) x p = q := by
      induction q using Quotient.ind with
      | _ δ =>
        refine ⟨FundamentalGroup.fromPath
          ⟦(δ.map e.symm.continuous).cast (e.symm_apply_apply x).symm
            (e.symm_apply_apply x).symm⟧, congrArg (fun γ => (⟦γ⟧ :
              Path.Homotopic.Quotient (e x) (e x))) ?_⟩
        ext t
        exact congrArg Subtype.val (e.apply_symm_apply (δ t))
    have key : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.range f, W))
        (e x) (FundamentalGroup.map (⟨e, e.continuous⟩ : C(Surface.standard g, Set.range f)) x p) =
        FundamentalGroup.map f x p := by
      induction p using Quotient.ind with
      | _ δ => rfl
    rw [key]
    exact hN x ⟨p, rfl⟩

/-- A framed surface is the image of an embedding of a closed smooth oriented surface that extends
to an open embedding of the product with the plane. -/
theorem exists_oriented_embedding {W : Type} [TopologicalSpace W]
    {N : ∀ x : W, Subgroup (FundamentalGroup W x)} {S : Set W} (h : IsFramedSurface N S) :
    ∃ (g : ℕ) (ν : Surface.standard g × EuclideanSpace ℝ (Fin 2) → W),
      Nonempty (Manifold.Orientation (𝓡 2) (Surface.standard g)) ∧ IsOpenEmbedding ν ∧
        Set.range (fun x => ν (x, 0)) = S := by
  obtain ⟨⟨g, hg⟩, ⟨ν, hν, hν0⟩, -⟩ := h
  obtain ⟨e⟩ := hg.nonempty_homeomorph_standard
  refine ⟨g, fun q => ν (e.symm q.1, q.2), ⟨Surface.standardOrientation g⟩,
    hν.comp (e.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding, ?_⟩
  ext w
  simp only [Set.mem_range, hν0]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ (e.symm x).2, fun hw => ⟨e ⟨w, hw⟩, by simp⟩⟩

/-- The source's notion is a special case: in a smooth 4-manifold, a smoothly embedded closed
oriented surface with a smooth product neighbourhood whose loops lie in `N` is a framed
surface for `N`. -/
theorem isFramedSurface_of_smooth {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
    {N : ∀ x : W, Subgroup (FundamentalGroup W x)} {g : ℕ}
    (ν : Surface.standard g × EuclideanSpace ℝ (Fin 2) → W)
    (hν : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ ν) (hinj : Function.Injective ν)
    (f : C(Surface.standard g, W)) (hf : ∀ x, f x = ν (x, 0))
    (hN : ∀ x, (FundamentalGroup.map f x).range ≤ N (f x)) :
    IsFramedSurface N (Set.range f) :=
  isFramedSurface_range ν
    (.of_continuous_injective_isOpenMap hν.isLocalHomeomorph.continuous hinj
      hν.isLocalHomeomorph.isOpenMap) f hf hN

/-- The data of the source's framed embedded surface for a subgroup `N` at the base point `x₀`,
with image `S`: an oriented model of the closed surface with a point on it, its embedding with
trivial normal bundle, and a whisker from `x₀` to the image of the point, along which the loops
of the surface land in `N`. -/
structure WhiskeredSurface {W : Type} [TopologicalSpace W] (x₀ : W)
    (N : Subgroup (FundamentalGroup W x₀)) (S : Set W) where
  /-- The genus of the surface. -/
  genus : ℕ
  /-- The orientation of the surface. -/
  orientation : TopManifold.Orientation 2 (Surface.standard genus)
  /-- The base point of the surface. -/
  base : Surface.standard genus
  /-- The embedding. -/
  map : C(Surface.standard genus, W)
  /-- The image. -/
  range_eq : Set.range map = S
  /-- The normal bundle is trivial. -/
  exists_framing : ∃ ν : Surface.standard genus × EuclideanSpace ℝ (Fin 2) → W,
    IsOpenEmbedding ν ∧ ∀ x, map x = ν (x, 0)
  /-- The whisker. -/
  whisker : Path x₀ (map base)
  /-- The loops at the base point, carried back along the whisker, lie in `N`. -/
  loops_le : (FundamentalGroup.map map base).range.map
    (FundamentalGroup.fundamentalGroupMulEquivOfPath whisker).symm.toMonoidHom ≤ N

/-- The standard closed surfaces are orientable in local homology. -/
theorem nonempty_orientation_standard (g : ℕ) :
    Nonempty (TopManifold.Orientation 2 (Surface.standard g)) := by
  have h := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 2)
    (M := Surface.standard g)).1 ⟨Surface.standardOrientation g⟩
  simpa only [finrank_euclideanSpace_fin] using h

/-- Every closed surface has, with each orientation, the opposite one, which differs from it at
every point: an orientation is a datum of the surface, not a property. -/
theorem exists_orientation_neg {g : ℕ} (o : TopManifold.Orientation 2 (Surface.standard g)) :
    ∃ o' : TopManifold.Orientation 2 (Surface.standard g),
      ∀ x, (o'.toFun x).val = -(o.toFun x).val ∧ (o'.toFun x).val ≠ (o.toFun x).val := by
  refine ⟨⟨fun x => ⟨-(o.toFun x).val, ?_⟩, fun x => ?_⟩, fun x => ⟨rfl, ?_⟩⟩
  · rw [← Set.neg_singleton, Submodule.span_neg]
    exact (o.toFun x).span_eq_top
  · obtain ⟨e, he, ht, r, hr, μ, hμ, hy⟩ := o.locally_consistent x
    refine ⟨e, he, ht, r, hr, -μ, by rw [← Set.neg_singleton, Submodule.span_neg]; exact hμ,
      fun y hy' => ?_⟩
    rw [map_neg, hy y hy']
  · obtain ⟨e, he, -⟩ := o.locally_consistent x
    exact neg_localOrientation_int_ne e he (o.toFun x)

/-- The image of a surface of the source's kind is framed for any family of subgroups into which
paths carry the given one: a whisker and an orientation may be forgotten. -/
theorem WhiskeredSurface.isFramedSurface {W : Type} [TopologicalSpace W] {x₀ : W}
    {N : Subgroup (FundamentalGroup W x₀)} {S : Set W} (F : WhiskeredSurface x₀ N S)
    (M : ∀ x : W, Subgroup (FundamentalGroup W x))
    (hM₀ : ∀ (b : W) (γ : Path x₀ b),
      N.map (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom ≤ M b) :
    IsFramedSurface M S := by
  obtain ⟨ν, hν, hf⟩ := F.exists_framing
  have hS : PathConnectedSpace (Surface.standard F.genus) :=
    isPathConnected_iff_pathConnectedSpace.1
      (Surface.StandardModel.isPathConnected_carrier F.genus)
  refine F.range_eq ▸ isFramedSurface_range ν hν F.map hf fun y => ?_
  obtain ⟨δ⟩ := hS.joined F.base y
  rintro _ ⟨q, rfl⟩
  obtain ⟨p, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).surjective q
  refine hM₀ _ (F.whisker.trans (δ.map F.map.continuous)) ⟨_, F.loops_le ⟨_, ⟨p, rfl⟩, rfl⟩, ?_⟩
  let u : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (F.map F.base) := ⟦F.whisker⟧
  let v : FundamentalGroupoid.mk (F.map F.base) ⟶ FundamentalGroupoid.mk (F.map y) :=
    ⟦δ.map F.map.continuous⟧
  have hmap : FundamentalGroup.map F.map y (FundamentalGroup.fundamentalGroupMulEquivOfPath δ p) =
      Groupoid.inv v ≫ FundamentalGroup.map F.map F.base p ≫ v := by
    induction p using Quotient.ind with
    | _ ε =>
      change (⟦(δ.symm.trans (ε.trans δ)).map F.map.continuous⟧ :
          Path.Homotopic.Quotient (F.map y) (F.map y)) =
        ⟦(δ.map F.map.continuous).symm.trans
          ((ε.map F.map.continuous).trans (δ.map F.map.continuous))⟧
      simp [Path.map_symm, Path.map_trans]
      rfl
  refine Eq.trans ?_ hmap.symm
  change Groupoid.inv (u ≫ v) ≫ (u ≫ FundamentalGroup.map F.map F.base p ≫ Groupoid.inv u) ≫
    (u ≫ v) = _
  simp [Groupoid.inv_eq_inv]

/-- A framed surface has the source's data: with any point of it as base point, any orientation
and, for a family that paths preserve, any whisker. -/
theorem exists_whiskeredSurface {W : Type} [TopologicalSpace W] {S : Set W}
    {M : ∀ x : W, Subgroup (FundamentalGroup W x)} (h : IsFramedSurface M S) :
    ∃ (g : ℕ) (f : C(Surface.standard g, W)), Set.range f = S ∧
      ∀ (o : TopManifold.Orientation 2 (Surface.standard g)) (b : Surface.standard g) (x₀ : W)
        (γ : Path x₀ (f b)) (N : Subgroup (FundamentalGroup W x₀)),
        (M (f b)).map (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom ≤ N →
          ∃ F : WhiskeredSurface x₀ N S, F.genus = g ∧ HEq F.orientation o ∧ HEq F.whisker γ := by
  obtain ⟨⟨g, hg⟩, ⟨ν, hν, hν0⟩, hπ⟩ := h
  obtain ⟨e⟩ := hg.nonempty_homeomorph_standard
  let i : C(S, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(Surface.standard g, W) := ⟨fun x => (e.symm x : W), by fun_prop⟩
  have hr : Set.range f = S := by
    ext w
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (e.symm x).2, fun hw => ⟨e ⟨w, hw⟩, by simp [f]⟩⟩
  refine ⟨g, f, hr, fun o b x₀ γ N hN => ?_⟩
  refine ⟨⟨g, o, b, f, hr, ⟨fun q => ν (e.symm q.1, q.2),
    hν.comp (e.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding,
    fun x => (hν0 (e.symm x)).symm⟩, γ, ?_⟩, rfl, HEq.rfl, HEq.rfl⟩
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  refine hN ⟨FundamentalGroup.map f b p, hπ (e.symm b)
    ⟨FundamentalGroup.map (⟨e.symm, e.symm.continuous⟩ : C(Surface.standard g, S)) b p, ?_⟩,
    rfl⟩
  induction p using Quotient.ind with
  | _ ε => rfl

/-- **The source's `(n)`-surfaces.**  A set is a framed derived surface exactly when it is the
image of an oriented embedded surface with trivial normal bundle and a whisker from some base
point along which its loops land in the `n`-th derived subgroup. -/
theorem isFramedDerivedSurface_iff_whiskered {W : Type} [TopologicalSpace W] (n : ℕ)
    (S : Set W) :
    IsFramedDerivedSurface n S ↔
      ∃ x₀ : W, Nonempty (WhiskeredSurface x₀ (derivedSeries (FundamentalGroup W x₀) n) S) := by
  constructor
  · intro h
    obtain ⟨g, f, -, hF⟩ := exists_whiskeredSurface h
    obtain ⟨o⟩ := nonempty_orientation_standard g
    let b : Surface.standard g := ⟨!₂[1, 0, 0], Surface.BasicSanity.outer_point_mem g⟩
    obtain ⟨F, -⟩ := hF o b (f b) (Path.refl _) _
      (map_derivedSeries_le_derivedSeries _ n)
    exact ⟨f b, ⟨F⟩⟩
  · rintro ⟨x₀, ⟨F⟩⟩
    exact F.isFramedSurface _ fun b γ => map_derivedSeries_le_derivedSeries _ n

/-- From one base point of a path connected space every whisker will do for an `(n)`-surface. -/
theorem isFramedDerivedSurface_iff_whiskered_at {W : Type} [TopologicalSpace W]
    [PathConnectedSpace W] (n : ℕ) (S : Set W) (x₀ : W) :
    IsFramedDerivedSurface n S ↔
      Nonempty (WhiskeredSurface x₀ (derivedSeries (FundamentalGroup W x₀) n) S) := by
  refine ⟨fun h => ?_, fun h => (isFramedDerivedSurface_iff_whiskered n S).2 ⟨x₀, h⟩⟩
  obtain ⟨g, f, -, hF⟩ := exists_whiskeredSurface h
  obtain ⟨o⟩ := nonempty_orientation_standard g
  let b : Surface.standard g := ⟨!₂[1, 0, 0], Surface.BasicSanity.outer_point_mem g⟩
  obtain ⟨F, -⟩ := hF o b x₀ (PathConnectedSpace.somePath x₀ (f b)) _
    (map_derivedSeries_le_derivedSeries _ n)
  exact ⟨F⟩

/-- **The source's `N`-surfaces.**  In a path connected space with base point `x₀` and a normal
subgroup `N` there, a set is the image of a whiskered oriented framed `N`-surface exactly when it
is a framed surface for the family that any choice of paths from `x₀` makes out of `N`; the paths
and the whisker are immaterial. -/
theorem isFramedSurface_iff_whiskered {W : Type} [TopologicalSpace W] {x₀ : W}
    (N : Subgroup (FundamentalGroup W x₀)) [N.Normal] (γ : ∀ x, Path x₀ x) (S : Set W) :
    IsFramedSurface
        (fun x => N.map (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ x)).toMonoidHom) S ↔
      Nonempty (WhiskeredSurface x₀ N S) := by
  constructor
  · intro h
    obtain ⟨g, f, -, hF⟩ := exists_whiskeredSurface h
    obtain ⟨o⟩ := nonempty_orientation_standard g
    let b : Surface.standard g := ⟨!₂[1, 0, 0], Surface.BasicSanity.outer_point_mem g⟩
    obtain ⟨F, -⟩ := hF o b x₀ (γ (f b)) N (by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      simpa using hp)
    exact ⟨F⟩
  · rintro ⟨F⟩
    exact F.isFramedSurface _ fun b δ => (map_normal_eq_of_paths N δ (γ b)).le

/-- A whiskered surface for a normal subgroup stays one with the whisker replaced by any other
and with the orientation reversed. -/
theorem whiskeredSurface_change {W : Type} [TopologicalSpace W] {x₀ : W}
    {N : Subgroup (FundamentalGroup W x₀)} [N.Normal] {S : Set W} (F : WhiskeredSurface x₀ N S)
    (δ : Path x₀ (F.map F.base)) :
    ∃ F' : WhiskeredSurface x₀ N S, F'.genus = F.genus ∧ HEq F'.whisker δ ∧
      ¬ HEq F'.orientation F.orientation := by
  obtain ⟨o, ho⟩ := exists_orientation_neg F.orientation
  refine ⟨⟨F.genus, o, F.base, F.map, F.range_eq, F.exists_framing, δ, ?_⟩, rfl, HEq.rfl, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hpq⟩ : q ∈ N.map
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom := by
      rw [← map_normal_eq_of_paths N F.whisker δ]
      exact ⟨_, F.loops_le ⟨q, hq, rfl⟩, by simp⟩
    rw [← hpq]
    simpa using hp
  · intro h
    obtain rfl : o = F.orientation := eq_of_heq h
    have hmem : F.base ∈ manifoldInterior 2 (Surface.standard F.genus) := by
      intro _
      have hb : boundary 2 (Surface.standard F.genus) = ∅ :=
        boundary_eq_empty_of_forall_exists_chart fun x =>
          ⟨chartAt _ x, mem_chart_source _ x⟩
      simp [hb]
    exact (ho ⟨F.base, hmem⟩).2 rfl


/-- A point slice of a simply connected product of two surfaces, the first closed, is an
`(n)`-surface for every `n`. -/
theorem isFramedDerivedSurface_slice {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] {g : ℕ} (hX : Surface.IsOfType X g 0 0)
    (b : Y) (ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2))) (hb : b ∈ ψ.source)
    (hψ : ψ.target = Set.univ) (n : ℕ) :
    IsFramedDerivedSurface n {q : X × Y | q.2 = b} := by
  obtain ⟨e⟩ := hX.nonempty_homeomorph_standard
  have hψs : IsOpenEmbedding fun v => ψ.symm (v + ψ b) :=
    (ψ.symm.isOpenEmbedding (by simp [hψ])).comp (Homeomorph.addRight (ψ b)).isOpenEmbedding
  have hr : {q : X × Y | q.2 = b} = Set.range fun x : Surface.standard g => (e.symm x, b) :=
    Set.ext fun q => ⟨fun h => ⟨e q.1, Prod.ext (e.symm_apply_apply _) h.symm⟩,
      fun ⟨x, hx⟩ => hx ▸ rfl⟩
  rw [hr]
  refine isFramedSurface_range (fun q => (e.symm q.1, ψ.symm (q.2 + ψ b)))
    (e.symm.isOpenEmbedding.prodMap hψs) ⟨fun x => (e.symm x, b), by fun_prop⟩
    (fun x => by simp [ψ.left_inv hb]) fun x => ?_
  have : SimplyConnectedSpace (X × Y) := SimplyConnectedSpace.prod
  rintro _ ⟨p, rfl⟩
  rw [Subsingleton.elim (FundamentalGroup.map _ _ p) 1]
  exact one_mem _

/-- The coordinates of a point of `ℝ² × ℝ²` in `ℝ⁴`. -/
theorem euclideanAppend_two_two (u v : EuclideanSpace ℝ (Fin 2)) :
    (euclideanAppend 2 2 (u, v) : EuclideanSpace ℝ (Fin 4)) 0 = u 0 ∧
      (euclideanAppend 2 2 (u, v) : EuclideanSpace ℝ (Fin 4)) 1 = u 1 ∧
      (euclideanAppend 2 2 (u, v) : EuclideanSpace ℝ (Fin 4)) 2 = v 0 ∧
      (euclideanAppend 2 2 (u, v) : EuclideanSpace ℝ (Fin 4)) 3 = v 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two complementary slices of a product meet transversely in one point, whatever the shape of
the factors. -/
theorem meetOnceTransversely_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {a : X}
    {b : Y} (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2))) (ha : a ∈ φ.source)
    (ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2))) (hb : b ∈ ψ.source) :
    MeetOnceTransversely {q : X × Y | q.2 = b} {q | q.1 = a} := by
  refine ⟨(a, b), Set.ext fun q => ⟨fun h => Prod.ext h.2 h.1, fun h => h ▸ ⟨rfl, rfl⟩⟩,
    ((φ.transHomeomorph (Homeomorph.addRight (-φ a))).prod
      (ψ.transHomeomorph (Homeomorph.addRight (-ψ b)))).transHomeomorph (euclideanAppend 2 2),
    ⟨ha, hb⟩, ?_, ?_⟩
  all_goals
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff]
    constructor
  · rintro ⟨q, ⟨hq, hqb⟩, rfl⟩
    refine ⟨OpenPartialHomeomorph.map_source _ hq, ?_⟩
    have : q.2 = b := hqb
    simp [euclideanAppend_two_two, this]
  · rintro ⟨hy, h2, h3⟩
    refine ⟨_, ⟨OpenPartialHomeomorph.map_target _ hy, ?_⟩,
      OpenPartialHomeomorph.right_inv _ hy⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := (euclideanAppend 2 2).surjective y
    have hv : v = 0 := PiLp.ext fun i => by
      fin_cases i
      · simpa [euclideanAppend_two_two] using h2
      · simpa [euclideanAppend_two_two] using h3
    simp [hv, Homeomorph.addRight, ψ.left_inv hb]
  · rintro ⟨q, ⟨hq, hqa⟩, rfl⟩
    refine ⟨OpenPartialHomeomorph.map_source _ hq, ?_⟩
    have : q.1 = a := hqa
    simp [euclideanAppend_two_two, this]
  · rintro ⟨hy, h0, h1⟩
    refine ⟨_, ⟨OpenPartialHomeomorph.map_target _ hy, ?_⟩,
      OpenPartialHomeomorph.right_inv _ hy⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := (euclideanAppend 2 2).surjective y
    have hu : u = 0 := PiLp.ext fun i => by
      fin_cases i
      · simpa [euclideanAppend_two_two] using h0
      · simpa [euclideanAppend_two_two] using h1
    simp [hu, Homeomorph.addRight, φ.left_inv ha]

/-- A sphere factor of `S² × S²` is an `(n)`-surface for every `n`. -/
theorem isFramedDerivedSurface_sphereFactor (b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    IsFramedDerivedSurface n
      {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        q.2 = b} :=
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  isFramedDerivedSurface_slice Surface.BasicSanity.isOfType_sphere b (chartAt _ b)
    (mem_chart_source _ b) (stereographic'_target (n := 2) _) n

/-- The two factors of `S² × S²`, the basic hyperbolic pair, meet transversely in one point. -/
theorem meetOnceTransversely_sphereProduct (a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    MeetOnceTransversely
        {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          q.2 = b} {q | q.1 = a} :=
  meetOnceTransversely_prod (chartAt _ a) (mem_chart_source _ a) (chartAt _ b)
    (mem_chart_source _ b)

/-- No chart covers all of `S² × S²`, so a chart at the point of intersection is all that
meeting transversely asks. -/
theorem not_exists_global_chart_sphereProduct :
    ¬ ∃ Φ : OpenPartialHomeomorph
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (EuclideanSpace ℝ (Fin 4)), Φ.source = Set.univ := by
  rintro ⟨Φ, hΦ⟩
  have hc : IsCompact Φ.target := by
    rw [← Φ.image_source_eq_target, hΦ]
    exact isCompact_univ.image_of_continuousOn (hΦ ▸ Φ.continuousOn)
  obtain ⟨x⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))).2
    (zero_le_one : (0 : ℝ) ≤ 1) |>.to_subtype
  have hne : Φ.target.Nonempty := ⟨Φ (x, x), Φ.map_source (hΦ ▸ Set.mem_univ _)⟩
  have huniv : Φ.target = Set.univ := IsClopen.eq_univ ⟨hc.isClosed, Φ.open_target⟩ hne
  exact noncompact_univ _ (huniv ▸ hc)

/-- A plane and two parallel planes complementary to it share two points, so do not meet
transversely in one point. -/
theorem not_meetOnceTransversely_two_points :
    ¬ MeetOnceTransversely {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}
      {y | (y 0 = 0 ∨ y 0 = 1) ∧ y 1 = 0} := by
  rintro ⟨p, hp, -⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ({p} : Set _) := hp ▸ by simp
  have h1 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ ({p} : Set _) := hp ▸ by simp
  rw [Set.mem_singleton_iff] at h0 h1
  simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) (h0.trans h1.symm)

end TopManifold.FramedSurfaceSanity
