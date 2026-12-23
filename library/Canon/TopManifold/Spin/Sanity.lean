/-
Tests for spin topological 4-manifolds.
-/
import Canon.TopManifold.Spin
import Canon.TopManifold.Basic.Sanity
import Canon.TopManifold.Boundary.Sanity
import Canon.TopManifold.Orientation.Sanity
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.SignClass
import Canon.Lemmas.CircleFibration.SphereDiscFibre
import Canon.Lemmas.CyclicCover.GermChains
import Canon.Lemmas.Kirby.ProjectivePlaneOddSquare
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.SpincFour.Existence.FrameCover
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.RelativeCohomology.VectorSpace
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.MixedLemmas.HalfSolvable.CycleDual
import Canon.Lemmas.TopManifold.BoundaryNotKlein
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.PuncturedProjectivePlane
import Canon.Lemmas.TopManifold.SphereDisc
import Canon.Lemmas.TopManifold.SphereProductSpin

/-!
# Tests for spin 4-manifolds

A compact topological 4-manifold, with boundary or without, is spin exactly when it is orientable
and the second Stiefel–Whitney class of its interior is zero.  For closed smooth manifolds this is
the class of the tangent bundle.  For closed connected smooth manifolds whose first homology has no
elements of order two, being spin is the existence of a spin structure: of lifts of the changes of
frames to `Spin(4) = SU(2) × SU(2)` that form a cocycle.

The closed 4-ball is a spin 4-manifold with boundary, and so is `S² × D²`, whose relative second
cohomology is not zero.  The closed manifold `S² × S²` is spin, though its integral squares do not
all vanish: they only have to be even.  Euclidean 4-space, which is not compact, a point, which is
no 4-manifold, and the complex projective plane, which has odd squares, are not.  Nor is `ℂP²` with
an open ball removed, which has a boundary and only even squares of absolute classes.  The product
of a closed 3-manifold and an interval is spin exactly when it is orientable, which it is not for
the non-orientable sphere bundle over the circle.  Being spin is invariant under homeomorphisms, and
the integral intersection form of a spin manifold is even.
-/

namespace TopManifold.SpinSanity

open AlgebraicTopology Metric

/-- The closed unit ball of `ℝ⁴`. -/
abbrev ball4 := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Every relative 2-cocycle of the ball modulo its boundary is a relative coboundary. -/
theorem mem_relativeCoboundaries_ball
    {φ : singularCochain ball4 (ZMod 2) 2}
    (hφ : φ ∈ relativeCocycles (ZMod 2) ball4 (ZMod 2) (boundary 4 ball4) 2) :
    φ ∈ relativeCoboundaries (ZMod 2) ball4 (ZMod 2) (boundary 4 ball4) 2 := by
  have hmem : ∀ q : unitInterval × ball4,
      (1 - (q.1 : ℝ)) • (q.2 : EuclideanSpace ℝ (Fin 4)) ∈ ball4 := fun q => by
    rw [mem_closedBall_zero_iff, norm_smul]
    exact mul_le_one₀ (by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [q.1.2.1, q.1.2.2]) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 q.2.2)
  have hH : Subsingleton (relativeCohomology (ZMod 2) ball4 (ZMod 2) (∅ : Set ball4) 2) :=
    relativeCohomology.subsingleton_of_contraction (ZMod 2) (ZMod 2) rfl
      ⟨fun q : unitInterval × ball4 =>
        (⟨(1 - (q.1 : ℝ)) • (q.2 : EuclideanSpace ℝ (Fin 4)), hmem q⟩ : ball4),
        Continuous.subtype_mk (by fun_prop) hmem⟩
      ⟨0, by simp⟩ (fun x => by ext; simp) (fun x => by ext; simp) two_ne_zero
  let e : boundary 4 ball4 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (Homeomorph.setCongr (t := {x : ball4 | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1})
      boundary_closedBall).trans
      { toFun := fun x => ⟨x.1.1, mem_sphere_zero_iff_norm.2 x.2⟩
        invFun := fun y => ⟨⟨y.1, sphere_subset_closedBall y.2⟩, mem_sphere_zero_iff_norm.1 y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace (boundary 4 ball4) := e.toHomotopyEquiv.simplyConnectedSpace
  have h1 : Subsingleton (singularCohomologyB (ZMod 2) (boundary 4 ball4) (ZMod 2) 1) :=
    subsingleton_singularCohomology_one _ _ _
  obtain ⟨c', hc'⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero
    (ZMod 2) (ZMod 2) (T := (∅ : Set ball4)) 1 (fun _ h => h.elim) (Submodule.Quotient.mk ⟨φ, hφ⟩)
    (Subsingleton.elim (h := hH) _ _)
  have : c' = 0 := by
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    rw [relativeCohomology.mk_eq_zero_iff]
    obtain ⟨ζ, hζ⟩ : (ψ : singularCochain (boundary 4 ball4) (ZMod 2) 1) ∈
        singularCoboundariesB (ZMod 2) (boundary 4 ball4) (ZMod 2) 1 :=
      singularCohomologyB.mk_eq_zero_iff.1 (@Subsingleton.elim _ h1
        (Submodule.Quotient.mk (⟨ψ.1, ψ.2.2⟩ :
          singularCocyclesB (ZMod 2) (boundary 4 ball4) (ZMod 2) 1) :
          singularCohomologyB (ZMod 2) (boundary 4 ball4) (ZMod 2) 1) 0)
    refine mem_relativeCoboundaries_succ_iff.2 ⟨ζ, ?_, hζ⟩
    rw [mem_relativeCochains_iff_forall]
    intro σ hσ
    exact (hσ (Classical.arbitrary _)).elim
  rw [this, map_zero] at hc'
  exact (relativeCohomology.mk_eq_zero_iff (φ := (⟨φ, hφ⟩ :
    relativeCocycles (ZMod 2) ball4 (ZMod 2) (boundary 4 ball4) 2))).1 hc'.symm

/-- The closed 4-ball is a spin 4-manifold. -/
theorem isSpinFourManifold_closedBall : IsSpinFourManifold ball4 := by
  refine ⟨isTopologicalManifold_closedBall, isCompact_iff_compactSpace.1 (isCompact_closedBall _ _),
    ?_, fun φ hφ => ?_⟩
  · have hint : ∀ x : ↥(manifoldInterior 4 ball4), ‖(x.1 : EuclideanSpace ℝ (Fin 4))‖ < 1 := by
      intro x
      have hx : x.1 ∉ boundary 4 ball4 := x.2
      rw [boundary_closedBall] at hx
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.1.2) hx
    have hemb : Topology.IsOpenEmbedding
        (fun x : ↥(manifoldInterior 4 ball4) => (x.1 : EuclideanSpace ℝ (Fin 4))) := by
      refine ⟨Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal, ?_⟩
      suffices h : Set.range (fun x : ↥(manifoldInterior 4 ball4) =>
          (x.1 : EuclideanSpace ℝ (Fin 4))) = ball 0 1 by
        rw [h]; exact Metric.isOpen_ball
      ext y
      refine ⟨?_, fun hy => ?_⟩
      · rintro ⟨x, rfl⟩
        exact mem_ball_zero_iff.2 (hint x)
      · have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
        refine ⟨⟨⟨y, mem_closedBall_zero_iff.2 hy1.le⟩, fun hb => ?_⟩, rfl⟩
        rw [boundary_closedBall] at hb
        exact hy1.ne hb
    exact nonempty_orientation_of_isOpenEmbedding _ hemb
  · exact cochainCupAux_mem_relativeCoboundaries_left _ (mem_relativeCoboundaries_ball hφ) hφ 4 rfl

/-- Euclidean 4-space is not a compact spin 4-manifold. -/
theorem not_isSpinFourManifold_euclideanSpace :
    ¬ IsSpinFourManifold (EuclideanSpace ℝ (Fin 4)) := fun h =>
  (NoncompactSpace.noncompact_univ (X := EuclideanSpace ℝ (Fin 4))) h.2.1.isCompact_univ

/-- A point is not a 4-manifold, so not a spin one. -/
theorem not_isSpinFourManifold_punit : ¬ IsSpinFourManifold PUnit.{1} := fun h =>
  (isEmpty_orientation_punit 4).false h.2.2.1.some

/-- The complex projective plane, a closed orientable 4-manifold, is not spin. -/
theorem not_isSpinFourManifold_projectivePlane :
    ¬ IsSpinFourManifold Kirby.ProjectivePlane := fun h => by
  obtain ⟨φ, hφ, hn⟩ := Kirby.ProjectivePlane.exists_mod_two_cocycle_cup_self_notMem
  have hb : boundary 4 Kirby.ProjectivePlane = ∅ := boundary_eq_empty_of_chartedSpace
  refine hn ?_
  have := h.2.2.2 φ (by rw [hb]; exact hφ)
  rwa [hb] at this

/-- The product `S² × D²` is spin, and some of its relative 2-cocycles are no coboundaries: the
squares vanish without the classes vanishing. -/
theorem exists_isSpinFourManifold_relative_class_ne_zero :
    IsSpinFourManifold SphereDisc ∧
      ∃ φ ∈ relativeCocycles (ZMod 2) SphereDisc (ZMod 2) (boundary 4 SphereDisc) 2,
        φ ∉ relativeCoboundaries (ZMod 2) SphereDisc (ZMod 2) (boundary 4 SphereDisc) 2 := by
  obtain ⟨g, hg⟩ := SphereDisc.exists_isOpenEmbedding
  exact ⟨⟨SphereDisc.isTopologicalManifold, inferInstance,
      nonempty_orientation_of_isOpenEmbedding g hg,
      fun _ => SphereDisc.cochainCup_self_mem_relativeCoboundaries _⟩,
    SphereDisc.exists_relativeCocycle_notMem_relativeCoboundaries⟩

/-- The product of two spheres is spin.  The square of the sum of its two factor classes is twice a
generator, which vanishes modulo two but not with integral coefficients. -/
theorem isSpinFourManifold_sphereProduct :
    IsSpinFourManifold (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  SphereProduct.isSpinFourManifold

/-- `ℂP²` with an open ball removed is a compact orientable 4-manifold with boundary, but is
not spin. -/
theorem not_isSpinFourManifold_puncturedPlane : ¬ IsSpinFourManifold puncturedPlane := fun h => by
  obtain ⟨φ, hφ, hn⟩ := PuncturedPlane.exists_relativeCocycle_cup_self_notMem
  exact hn (h.2.2.2 φ hφ)

/-- The boundary of that manifold is not empty. -/
theorem nonempty_boundary_puncturedPlane : (boundary 4 puncturedPlane).Nonempty := by
  have h : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 := by simp
  refine ⟨⟨Kirby.ProjectivePlane.chartInv 2 (EuclideanSpace.single 0 1),
    PuncturedPlane.chartInv_mem_iff.2 h.ge⟩, ?_⟩
  rw [PuncturedPlane.boundary_eq]
  exact ⟨_, mem_closedBall_zero_iff.2 h.le, rfl⟩

/-- The product of a closed 3-manifold and the unit interval is spin as soon as it is orientable:
it deforms into its boundary, so all the squares vanish. -/
theorem isSpinFourManifold_prod_unitInterval_iff {X : Type} [TopologicalSpace X]
    (hX : IsClosedManifold 3 X) :
    IsSpinFourManifold (X × unitInterval) ↔ Nonempty (Orientation 4 (X × unitInterval)) := by
  have := hX.1
  refine ⟨fun h => h.2.2.1, fun h => ⟨(isClosedManifold_iff_isTopologicalManifold.1 hX).1.prod_one
    isTopologicalManifold_unitInterval, inferInstance, h, fun φ hφ =>
      cochainCup_self_mem_relativeCoboundaries_of_homotopic_into _ ⟨fun p => (p.1, 0), by fun_prop⟩
        (fun p => hX.boundary_prod_unitInterval.ge (Or.inl rfl)) ⟨?_⟩ hφ⟩⟩
  exact
    { toFun := fun q => (q.2.1, unitInterval.symm q.1 * q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp }

/-- The product of the non-orientable sphere bundle over the circle and the unit interval is not
orientable, so it is not spin: an end of it is a component of the boundary without third
homology. -/
theorem exists_not_isSpinFourManifold_prod_unitInterval :
    ∃ (X : Type) (_ : TopologicalSpace X), IsClosedManifold 3 X ∧
      ¬ IsSpinFourManifold (X × unitInterval) := by
  obtain ⟨ρ, hρ⟩ := Homeomorph.exists_sphere_reflection
  have hX : IsClosedManifold 3 (MappingTorusB ρ) := by
    refine isClosedManifold_iff_of_compactSpace.2 ⟨inferInstance, inferInstance, fun y => ?_⟩
    obtain ⟨a, rfl⟩ := MappingTorusB.mk_surjective ρ y
    obtain ⟨e, ha, he⟩ := MappingTorusB.isLocalHomeomorph_mk ρ a
    obtain ⟨φ, hφ⟩ := exists_chart_prod (k := 2) (m := 1)
      ((exists_sphere_euclideanChart a.1).imp fun _ h => h.1) (Real.exists_chart_euclideanSpace a.2)
    refine ⟨e.symm.trans φ, ?_⟩
    rw [he, OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source ha, by rwa [Set.mem_preimage, e.left_inv ha]⟩
  refine ⟨_, _, hX, fun h => ?_⟩
  have hb := hX.boundary_prod_unitInterval
  obtain ⟨μ, -⟩ := exists_rOrientation_of_orientation h.2.2.1.some
  rw [manifoldInterior_eq_compl_boundary] at μ
  have hf : Topology.IsClosedEmbedding fun x : MappingTorusB ρ => (x, (0 : unitInterval)) :=
    Continuous.isClosedEmbedding (by fun_prop) fun _ _ h => congrArg Prod.fst h
  have : Subsingleton (singularHomology ℤ 3 (MappingTorusB ρ)) :=
    (MappingTorusB.isPresentation_mk ρ).subsingleton_homology_three_reflection ρ hρ
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine not_subsingleton_homology_boundary_part h.1 μ hf.isClosed_range
    ⟨_, MappingTorusB.mk ρ (x, 0), rfl⟩ (Set.range_subset_iff.2 fun x => hb.ge (Or.inl rfl)) ?_
    (singularHomologyCongr ℤ hf.isEmbedding.toHomeomorph 3).toEquiv.symm.subsingleton
  convert show IsOpen {p : ↥(boundary 4 (MappingTorusB ρ × unitInterval)) | p.1.2 ≠ 1} from
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  ext ⟨⟨y, t⟩, hp⟩
  refine ⟨?_, fun h1 => ⟨y, Prod.ext rfl ((hb.le hp).resolve_right h1).symm⟩⟩
  rintro ⟨x, hx⟩
  obtain rfl : 0 = t := congrArg Prod.snd hx
  exact zero_ne_one

/-- **The intersection form of a spin manifold is even**: the square of an integral class modulo
the boundary takes an even value on every relative 4-cycle, in particular on a fundamental one. -/
theorem even_cup_self {W : Type} [TopologicalSpace W] (h : IsSpinFourManifold W)
    {α : singularCochain W ℤ 2} (hα : α ∈ relativeCocycles ℤ W ℤ (boundary 4 W) 2)
    {c : singularChain W 4}
    (hc : singularChainBoundary W 4 c ∈ singularChainsIn W (boundary 4 W) 3) :
    Even (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 α α) c) := by
  have hmod : (fun σ => (α σ : ZMod 2)) ∈
      relativeCocycles (ZMod 2) W (ZMod 2) (boundary 4 W) 2 := by
    refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, mem_singularCocycles_iff.2 ?_⟩
    · rw [mem_relativeCochains_iff_forall.1 hα.1 σ hσ, Int.cast_zero]
    · funext σ
      have h0 := congrFun (mem_singularCocycles_iff.1 hα.2) σ
      simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul, Pi.zero_apply] at h0 ⊢
      simpa using congrArg (Int.cast : ℤ → ZMod 2) h0
  obtain ⟨η, hη, he⟩ := mem_relativeCoboundaries_succ_iff.1 (h.2.2.2 _ hmod)
  refine even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_)
  have h0 : Finsupp.linearCombination ℤ (singularCoboundary (ZMod 2) W (ZMod 2) 3 η) c = 0 := by
    rw [linearCombination_singularCoboundary_eq (R := ZMod 2)]
    exact linearCombination_eq_zero_of_mem_relativeCochains hη hc
  rw [he] at h0
  refine Eq.trans ?_ h0
  simp [Finsupp.linearCombination_apply, Finsupp.sum, cochainCup, Int.cast_sum, zsmul_eq_mul]

section SpinStructures

open Bundle Set CechDeRham Manifold.SpincStructureFour
open ComparisonTheorems.QuadraticLinking StableMappingClass.Moduli MixedLemmas.Duality
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M}
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}

/-- A spin structure gives lifts of the changes of frames that compose without a sign. -/
theorem exists_frameLifts_of_det_eq_one {S : Manifold.SpincStructureFour g o}
    (hS : ∀ i j, ∀ x ∈ S.baseSet i ∩ S.baseSet j,
      (S.coordPlus i j x).det = 1 ∧ (S.coordMinus i j x).det = 1)
    (hc : ∀ i, ∀ x ∈ S.baseSet i, ∀ v, (S.clifford i x v).det = (g.inner x v v : ℂ))
    {ι : Type} {O : ι → Set M} (hO : ∀ i, IsOpen (O i))
    (a : ι → S.Index) (ha : ∀ i, O i ⊆ S.baseSet (a i)) :
    ∃ L : Existence.FrameLifts g o ι, L.baseSet = O ∧ ∀ i j k, L.sign i j k = 0 :=
  have h2 : ∀ {i j x}, x ∈ O i ∩ O j → x ∈ S.baseSet (a i) ∩ S.baseSet (a j) :=
    fun hx => ⟨ha _ hx.1, ha _ hx.2⟩
  have h3 : ∀ {i j k x}, x ∈ O i ∩ O j ∩ O k →
      x ∈ S.baseSet (a i) ∩ S.baseSet (a j) ∩ S.baseSet (a k) :=
    fun hx => ⟨h2 hx.1, ha _ hx.2⟩
  ⟨{  baseSet := O
      isOpen_baseSet := hO
      plus := fun i j => S.coordPlus (a i) (a j)
      minus := fun i j => S.coordMinus (a i) (a j)
      plus_mem := fun i j x hx =>
        ⟨S.coordPlus_mem_unitaryGroup _ _ x (h2 hx), (hS _ _ x (h2 hx)).1⟩
      minus_mem := fun i j x hx =>
        ⟨S.coordMinus_mem_unitaryGroup _ _ x (h2 hx), (hS _ _ x (h2 hx)).2⟩
      contMDiffOn_plus := fun i j k l => (S.contMDiffOn_coordPlus _ _ k l).mono fun _ => h2
      contMDiffOn_minus := fun i j k l => (S.contMDiffOn_coordMinus _ _ k l).mono fun _ => h2
      sign := fun _ _ _ => 0
      plus_mul := fun i j k x hx => by
        rw [S.coordPlus_mul _ _ _ x (h3 hx)]; simp
      minus_mul := fun i j k x hx => by
        rw [S.coordMinus_mul _ _ _ x (h3 hx)]; simp
      clifford := fun i => S.clifford (a i)
      contMDiffOn_clifford := fun i k l =>
        (S.contMDiffOn_clifford _ k l).mono (preimage_mono (ha i))
      clifford_change := fun i j x hx => S.clifford_coordChange _ _ x (h2 hx)
      conjTranspose_clifford_mul := fun i x hx => S.conjTranspose_clifford_mul _ x (ha i hx)
      det_clifford := fun i x hx => hc _ x (ha i hx)
      clifford_orientation := fun i x hx => S.clifford_orientation _ x (ha i hx) }, rfl,
    fun _ _ _ => rfl⟩

variable [T2Space M] [CompactSpace M]

/-- On a closed 4-manifold with a spin structure the squares of integral classes are even. -/
theorem even_square_of_det_eq_one {S : Manifold.SpincStructureFour g o}
    (hS : ∀ i j, ∀ x ∈ S.baseSet i ∩ S.baseSet j,
      (S.coordPlus i j x).det = 1 ∧ (S.coordMinus i j x).det = 1)
    (hc : ∀ i, ∀ x ∈ S.baseSet i, ∀ v, (S.clifford i x v).det = (g.inner x v v : ℂ))
    [Nonempty M] {φ : singularCochain M ℤ 2}
    (hφ : φ ∈ singularCocyclesB ℤ M ℤ 2) {μ : singularChain M (2 + 2)}
    (hμ : Manifold.IsFundamentalCycle o μ) :
    Even (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ φ) μ) := by
  obtain ⟨R⟩ := Retract.nonempty (n := 4) (M := M)
  let N : BordismB.ClosedOrientedManifold (2 + 2) := { carrier := M, orientation := o }
  have h := even_self_sub_of_sign (M := N) (g := g) R (W := fun p => S.baseSet (S.indexAt p))
    (sgn := fun _ _ _ => 0) (fun p => ⟨S.isOpen_baseSet _, S.mem_baseSet_at p⟩)
    (fun ι pt O hO hz => by
      choose z _ hOz using hz
      obtain ⟨L, hL, hL0⟩ := exists_frameLifts_of_det_eq_one hS hc hO
        (fun i => S.indexAt (z i)) hOz
      exact ⟨L, hL, fun i j k _ => hL0 i j k⟩) one_pos (χ := 0) (φ := φ) (Submodule.zero_mem _)
    (fun σ _ => by simp [toSingular]) hφ hμ
  simpa using h

/-- Let the first homology of a closed oriented 4-manifold have no elements of order two.  Then every
cocycle modulo two of degree two is an integral cocycle modulo two. -/
theorem exists_integral_lift {μ : singularChain M (2 + 2)} (hμ : Manifold.IsFundamentalCycle o μ)
    (h1 : ∀ b : singularChain M 1, singularChainBoundary M 1 b = 0 →
      (∃ f, singularChainBoundary M 2 f = (2 : ℤ) • b) → ∃ e, singularChainBoundary M 2 e = b)
    {a : singularCochain M (ZMod 2) 2} (ha : a ∈ singularCocyclesB ℤ M (ZMod 2) 2) :
    ∃ φ ∈ singularCocyclesB ℤ M ℤ 2, ∀ σ, ((φ σ : ℤ) : ZMod 2) = a σ := by
  let A : singularCochain M ℤ 2 := fun σ => (a σ).val
  have hA : ∀ σ, ((A σ : ℤ) : ZMod 2) = a σ := fun σ => by simp [A]
  have hAa : (Int.castAddHom (ZMod 2) ∘ A : singularCochain M (ZMod 2) 2) = a := funext hA
  have hev : ∀ τ, (2 : ℤ) ∣ singularCoboundary ℤ M ℤ 2 A τ := fun τ => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    have e := congrFun (singularCoboundary_comp_addMonoidHom_ringChange ℤ ℤ
      (Int.castAddHom (ZMod 2)) A) τ
    rw [hAa, mem_singularCocycles_iff.1 ha] at e
    exact e.symm
  let β : singularCochain M ℤ 3 := fun τ => singularCoboundary ℤ M ℤ 2 A τ / 2
  have hβ : singularCoboundary ℤ M ℤ 2 A = (2 : ℤ) • β :=
    funext fun τ => (Int.mul_ediv_cancel' (hev τ)).symm
  have hβ0 : singularCoboundary ℤ M ℤ 3 β = 0 := by
    have e := singularCoboundary_singularCoboundary (R := ℤ) (X := M) 2 A
    rw [hβ, map_smul] at e
    exact (smul_eq_zero.1 e).resolve_left two_ne_zero
  have hμ0 : singularChainBoundary M 4 μ = 0 := hμ.boundary_eq_zero
  obtain ⟨e, he⟩ := h1 (capChain 1 3 4 β μ)
    (singularChainBoundary_capChain_eq_zero 1 3 4 rfl β hβ0 μ hμ0) ⟨capChain 2 2 4 A μ, by
      rw [singularChainBoundary_capChain 1 2 4 rfl, hμ0, map_zero, hβ, capChain_zsmul_left]
      norm_num⟩
  obtain ⟨γ, hγ⟩ := ComparisonTheorems.QuadraticLinking.exists_singularCoboundary_eq hμ
    (p := 1) (q := 2) rfl hβ0 he
  refine ⟨A - (2 : ℤ) • γ, mem_singularCocycles_iff.2 ?_, fun σ => ?_⟩
  · rw [map_sub, map_smul, hβ, hγ, sub_self]
  · have h2 : (2 : ZMod 2) = 0 := rfl
    simp [hA, h2]

/-- A path-connected closed 4-manifold: an integral cocycle of the top degree with an even value on
the fundamental cycle is modulo two a coboundary. -/
theorem exists_coboundary_eq_intCast [ConnectedSpace M] {μ : singularChain M (2 + 2)}
    (hμ : Manifold.IsFundamentalCycle o μ) {β : singularCochain M ℤ 4}
    (hβ : singularCoboundary ℤ M ℤ 4 β = 0) (h : Even (Finsupp.linearCombination ℤ β μ)) :
    ∃ ζ : singularCochain M (ZMod 2) 3,
      singularCoboundary (ZMod 2) M (ZMod 2) 3 ζ = fun σ => ((β σ : ℤ) : ZMod 2) := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 4) M
  obtain ⟨k, hk⟩ := h
  obtain ⟨b⟩ := (inferInstance : Nonempty M)
  obtain ⟨α, hα, f, hf⟩ := exists_cocycle_capChain_sub_eq hμ (p := 0) (q := 4) rfl
    (z := Finsupp.single (SingularSimplex.vertexAt b) 1) rfl
  have h1 : coefficientSum M 0 (capChain 0 4 4 α μ) = 1 := by
    rw [← sub_eq_zero]
    refine Eq.trans ?_ ((congrArg (coefficientSum M 0) hf).symm.trans (coefficientSum_succBoundary f))
    rw [map_sub]
    simp [coefficientSum]
  obtain ⟨w, -, hw⟩ := exists_succBoundary_eq_of_isPathConnected (X := M) (S := univ)
    isPathConnected_univ (z := capChain 0 4 4 (β - (k + k) • α) μ)
    ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) (by
      rw [capChain_sub_left, capChain_zsmul_left, map_sub, map_smul, h1, coefficientSum_capChain,
        hk, smul_eq_mul, mul_one, sub_self])
  obtain ⟨γ, hγ⟩ := exists_singularCoboundary_eq hμ (p := 0) (q := 3) rfl
    (β := β - (k + k) • α) (by rw [map_sub, map_smul, hβ, hα, smul_zero, sub_zero]) (f := w) hw
  refine ⟨Int.castAddHom (ZMod 2) ∘ γ, ?_⟩
  rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ (ZMod 2), hγ]
  refine funext fun σ => ?_
  have h2 : ((k + k : ℤ) : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨k, (two_mul k).symm⟩
  show ((β σ - (k + k) • α σ : ℤ) : ZMod 2) = _
  rw [Int.cast_sub, smul_eq_mul, Int.cast_mul, h2, zero_mul, sub_zero]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The cycles of degree one of a space without first homology classes of order two: a cycle
is a boundary if twice it is one. -/
theorem exists_boundary_of_two_smul (hH : ∀ x : SingularHomology.integralH1 M, x + x = 0 → x = 0)
    {b : singularChain M 1} (hb : singularChainBoundary M 1 b = 0)
    (h : ∃ f, singularChainBoundary M 2 f = (2 : ℤ) • b) : ∃ e, singularChainBoundary M 2 e = b := by
  obtain ⟨L, -, -, hL⟩ := FarTopology.Rank.exists_classMap (X := M) 1
  let x : LinearMap.ker (singularChainBoundary M 1) := ⟨b, hb⟩
  refine (hL x).1 (hH (L x) ((map_add L x x).symm.trans ((hL (x + x)).2 ?_)))
  exact h.imp fun f hf => hf.trans (two_smul ℤ b)

/-- Let the first homology of a closed connected oriented 4-manifold have no elements of order two.
If the manifold has a spin structure, it is spin. -/
theorem isSpinFourManifold_of_det_eq_one [ConnectedSpace M]
    (hH : ∀ x : SingularHomology.integralH1 M, x + x = 0 → x = 0)
    {S : Manifold.SpincStructureFour g o}
    (hS : ∀ i j, ∀ x ∈ S.baseSet i ∩ S.baseSet j,
      (S.coordPlus i j x).det = 1 ∧ (S.coordMinus i j x).det = 1)
    (hc : ∀ i, ∀ x ∈ S.baseSet i, ∀ v, (S.clifford i x v).det = (g.inner x v v : ℂ)) :
    IsSpinFourManifold M := by
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) _
  have ho := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 4) (M := M)).1 ⟨o⟩
  rw [finrank_euclideanSpace_fin] at ho
  refine ⟨IsTopologicalManifold.of_chartedSpace_euclideanSpace, inferInstance, ho, fun a ha => ?_⟩
  rw [boundary_eq_empty_of_chartedSpace] at ha ⊢
  have ha' : a ∈ singularCocyclesB ℤ M (ZMod 2) 2 := mem_singularCocycles_iff.2
    ((singularCoboundary_comp_addMonoidHom_ringChange (ZMod 2) ℤ (AddMonoidHom.id _) a).trans
      (congrArg _ (mem_singularCocycles_iff.1 ha.2)))
  obtain ⟨φ, hφ, hφa⟩ := exists_integral_lift hμ
    (fun b hb h => exists_boundary_of_two_smul hH hb h) ha'
  obtain ⟨ζ, hζ⟩ := exists_coboundary_eq_intCast hμ
    (β := cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ φ)
    (mem_singularCocycles_iff.1 (cochainCup_mem_singularCocycles _ hφ hφ))
    (even_square_of_det_eq_one hS hc hφ hμ)
  refine mem_relativeCoboundaries_succ_iff.2 ⟨ζ, mem_relativeCochains_empty ζ, hζ.trans ?_⟩
  funext σ
  obtain rfl : (fun σ => ((φ σ : ℤ) : ZMod 2)) = a := funext hφa
  exact Int.cast_mul _ _

omit [T2Space M] [CompactSpace M] in
/-- Lifts of the changes of frames whose signs are a coboundary can be changed by signs to a spin
structure. -/
theorem exists_spinStructure_of_sign_eq {ι : Type} (L : Existence.FrameLifts g o ι)
    (hL : ∀ x, ∃ i, x ∈ L.baseSet i) (ε : ι → ι → ZMod 2)
    (hε : ∀ i j k, ∀ x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k,
      L.sign i j k = ε j k - ε i k + ε i j) :
    ∃ S : Manifold.SpincStructureFour g o,
      (∀ i j, ∀ x ∈ S.baseSet i ∩ S.baseSet j,
        (S.coordPlus i j x).det = 1 ∧ (S.coordMinus i j x).det = 1) ∧
      ∀ i, ∀ x ∈ S.baseSet i, ∀ v, (S.clifford i x v).det = (g.inner x v v : ℂ) := by
  have key : ∀ a b c : ZMod 2,
      (-1 : ℤ) ^ a.val * (-1) ^ b.val * (-1) ^ (b - c + a).val = (-1) ^ c.val := by decide
  have keyC : ∀ a b c : ZMod 2,
      (-1 : ℂ) ^ a.val * (-1) ^ b.val * (-1) ^ (b - c + a).val = (-1) ^ c.val := fun a b c => by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (key a b c)
  have hn : ∀ a : ZMod 2, ‖(-1 : ℂ) ^ a.val‖ = 1 := fun a => by simp
  have hsq : ∀ (a : ZMod 2) (A : Matrix (Fin 2) (Fin 2) ℂ), A.det = 1 →
      ((-1 : ℂ) ^ a.val • A).det = 1 := fun a A hA => by
    rw [Matrix.det_smul, hA, Fintype.card_fin, mul_one, ← pow_mul, mul_comm, pow_mul]
    simp
  choose at' hat using hL
  refine ⟨{
    Index := ι
    baseSet := L.baseSet
    isOpen_baseSet := L.isOpen_baseSet
    indexAt := at'
    mem_baseSet_at := hat
    coordPlus := fun i j x => (-1 : ℂ) ^ (ε i j).val • L.plus i j x
    coordMinus := fun i j x => (-1 : ℂ) ^ (ε i j).val • L.minus i j x
    coordPlus_mem_unitaryGroup := fun i j x hx =>
      Existence.smul_mem_unitaryGroup (hn _) (L.plus_mem i j x hx).1
    coordMinus_mem_unitaryGroup := fun i j x hx =>
      Existence.smul_mem_unitaryGroup (hn _) (L.minus_mem i j x hx).1
    coordPlus_mul := fun i j k x hx => by
      rw [Matrix.smul_mul, Matrix.mul_smul, L.plus_mul i j k x hx, smul_smul, smul_smul,
        hε i j k x hx, keyC]
    coordMinus_mul := fun i j k x hx => by
      rw [Matrix.smul_mul, Matrix.mul_smul, L.minus_mul i j k x hx, smul_smul, smul_smul,
        hε i j k x hx, keyC]
    contMDiffOn_coordPlus := fun i j a b =>
      ((((-1 : ℂ) ^ (ε i j).val) • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp_contMDiffOn
        (L.contMDiffOn_plus i j a b)).congr fun _ _ => rfl
    contMDiffOn_coordMinus := fun i j a b =>
      ((((-1 : ℂ) ^ (ε i j).val) • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp_contMDiffOn
        (L.contMDiffOn_minus i j a b)).congr fun _ _ => rfl
    clifford := L.clifford
    contMDiffOn_clifford := L.contMDiffOn_clifford
    clifford_coordChange := fun i j x hx v => by
      rw [Matrix.mul_smul, Matrix.smul_mul, L.clifford_change i j x hx v]
    conjTranspose_clifford_mul := L.conjTranspose_clifford_mul
    clifford_orientation := L.clifford_orientation }, fun i j x hx =>
      ⟨hsq _ _ (L.plus_mem i j x hx).2, hsq _ _ (L.minus_mem i j x hx).2⟩, L.det_clifford⟩

/-- Let the first homology of a closed connected oriented 4-manifold have no elements of order two.
If the manifold is spin, it has a spin structure for every Riemannian metric: the sign of the lifts
of the changes of frames is a cocycle that pairs to zero with every class, so a coboundary. -/
theorem exists_spinStructure [ConnectedSpace M]
    (hH : ∀ x : SingularHomology.integralH1 M, x + x = 0 → x = 0) (h : IsSpinFourManifold M)
    (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x)) (o : Manifold.Orientation (𝓡 4) M) :
    ∃ S : Manifold.SpincStructureFour g o,
      (∀ i j, ∀ x ∈ S.baseSet i ∩ S.baseSet j,
        (S.coordPlus i j x).det = 1 ∧ (S.coordMinus i j x).det = 1) ∧
      ∀ i, ∀ x ∈ S.baseSet i, ∀ v, (S.clifford i x v).det = (g.inner x v v : ℂ) := by
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  obtain ⟨W, sgn, hW, hcoc, hlift⟩ := Existence.exists_frameLifts g o
  obtain ⟨R⟩ := Retract.nonempty (n := 4) (M := M)
  obtain ⟨δ₁, hδ₁, hball⟩ := exists_preimage_ball_subset R hW
  obtain ⟨s, hs, hsa⟩ := R.exists_cocycle_eq_toSingular hδ₁
    (fun v : Fin 3 → M => sgn (v 0) (v 1) (v 2)) fun v hv => by
      obtain ⟨z, hz⟩ := hball (v 0)
      have hmem : ∀ i, v i ∈ W z := fun i => hz (hv i 0)
      rw [show v = ![v 0, v 1, v 2, v 3] by funext i; fin_cases i <;> rfl, coboundary_four]
      exact hcoc z (v 0) (v 1) (v 2) (v 3) (hmem 0) (hmem 1) (hmem 2) (hmem 3)
  have hs' : s ∈ singularCocyclesB ℤ M (ZMod 2) 2 := mem_singularCocycles_iff.2
    ((singularCoboundary_comp_addMonoidHom_ringChange (ZMod 2) ℤ (AddMonoidHom.id _) s).trans
      (congrArg _ (mem_singularCocycles_iff.1 hs)))
  have hlifts {a : singularCochain M (ZMod 2) 2} (ha : a ∈ singularCocyclesB ℤ M (ZMod 2) 2) :=
    exists_integral_lift hμ (fun b hb h => exists_boundary_of_two_smul hH hb h) ha
  obtain ⟨χ, hχ, hχs⟩ := hlifts hs'
  let N : BordismB.ClosedOrientedManifold (2 + 2) := { carrier := M, orientation := o }
  obtain ⟨E, hE⟩ := mem_singularCoboundaries_succ_iff.1
    (mem_singularCoboundaries_of_forall_cochainCup_eq_zero hμ hs' fun a ha => by
      obtain ⟨φ, hφ, hφa⟩ := hlifts ha
      have h1 := even_self_sub_of_sign (M := N) R hW hlift hδ₁ hχ
        (fun σ hσ => (hχs σ).trans (hsa σ hσ)) hφ hμ
      have h2 := even_cup_self h (α := φ) (c := μ)
        ⟨by rw [boundary_eq_empty_of_chartedSpace]; exact mem_relativeCochains_empty φ, hφ⟩
        (by rw [hμ.boundary_eq_zero]; exact Submodule.zero_mem _)
      have h3 : ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ χ :
          singularCochain M ℤ (2 + 2)) μ : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (even_iff_two_dvd.1 ((Int.even_sub.1 h1).1 h2))
      refine Eq.trans ?_ h3
      obtain rfl : (fun σ => ((φ σ : ℤ) : ZMod 2)) = a := funext hφa
      obtain rfl : (fun σ => ((χ σ : ℤ) : ZMod 2)) = s := funext hχs
      simp [Finsupp.linearCombination_apply, Finsupp.sum, cochainCup, Int.cast_sum, zsmul_eq_mul])
  obtain ⟨δ₂, hδ₂, hδ₂r, hstr⟩ := R.exists_isSmallSimplex_straight hδ₁
  have hr : 0 < min δ₁ δ₂ / 2 := half_pos (lt_min hδ₁ hδ₂)
  obtain ⟨L, hL, hLs⟩ := hlift M id (fun x => R.emb ⁻¹' ball (R.emb x) (min δ₁ δ₂ / 2))
    (fun x => isOpen_ball.preimage R.smooth_emb.continuous) fun x => by
      obtain ⟨z, hz⟩ := hball x
      exact ⟨z, hz (mem_ball_self hδ₁), fun y hy => hz (ball_subset_ball
        (by linarith [min_le_left δ₁ δ₂]) hy)⟩
  refine exists_spinStructure_of_sign_eq L (fun x => ⟨x, hL ▸ mem_ball_self hr⟩)
    (fun i j => R.pull E ![i, j]) fun i j k x hx => ?_
  rw [hL] at hx
  have hv : R.Near δ₂ ![i, j, k] := by
    have hd : ∀ l : Fin 3, dist (R.emb x) (R.emb (![i, j, k] l)) < min δ₁ δ₂ / 2 := fun l => by
      fin_cases l
      exacts [hx.1.1, hx.1.2, hx.2]
    exact fun l m => (dist_triangle_left _ _ (R.emb x)).trans_lt
      (by linarith [hd l, hd m, min_le_right δ₁ δ₂])
  rw [hLs i j k ⟨x, hx⟩]
  have h1 := (hsa _ (hstr 2 _ hv)).trans
    (R.pull_toSingular (fun v => sgn (v 0) (v 1) (v 2)) (hv.mono hδ₂r))
  have h2 := R.coboundary_pull E (hv.mono hδ₂r)
  rw [show singularCoboundary (ZMod 2) M (ZMod 2) 1 E = s from
    (singularCoboundary_comp_addMonoidHom_ringChange ℤ (ZMod 2) (AddMonoidHom.id _) E).trans hE] at h2
  refine h1.symm.trans (h2.symm.trans ?_)
  rw [coboundary, Fin.sum_univ_three]
  have e0 : Fin.removeNth (0 : Fin 3) ![i, j, k] = ![j, k] := by funext l; fin_cases l <;> rfl
  have e1 : Fin.removeNth (1 : Fin 3) ![i, j, k] = ![i, k] := by funext l; fin_cases l <;> rfl
  have e2 : Fin.removeNth (2 : Fin 3) ![i, j, k] = ![i, j] := by funext l; fin_cases l <;> rfl
  rw [e0, e1, e2]
  simp [sub_eq_add_neg]

/-- **Agreement with spin structures.**  Let the first integral homology of a closed connected
oriented smooth 4-manifold have no elements of order two.  Then the manifold is spin exactly when it
has a spin structure, for any Riemannian metric: two spinor bundles with transition matrices in
`SU(2)`, which are a cocycle with values in `Spin(4) = SU(2) × SU(2)`, and a Clifford multiplication
that identifies the tangent spaces with the quaternions, on which the determinant is the squared
norm. -/
theorem isSpinFourManifold_iff_exists_spinStructure [ConnectedSpace M]
    (hH : ∀ x : SingularHomology.integralH1 M, x + x = 0 → x = 0)
    (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x)) (o : Manifold.Orientation (𝓡 4) M) :
    IsSpinFourManifold M ↔ ∃ S : Manifold.SpincStructureFour g o,
      (∀ i j, ∀ x ∈ S.baseSet i ∩ S.baseSet j,
        (S.coordPlus i j x).det = 1 ∧ (S.coordMinus i j x).det = 1) ∧
      ∀ i, ∀ x ∈ S.baseSet i, ∀ v, (S.clifford i x v).det = (g.inner x v v : ℂ) :=
  ⟨fun h => exists_spinStructure hH h g o, fun ⟨_, hS, hc⟩ =>
    isSpinFourManifold_of_det_eq_one hH hS hc⟩

end SpinStructures

/-- Being spin passes along a homeomorphism. -/
theorem isSpinFourManifold_of_homeomorph {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    (e : W ≃ₜ W') (h : IsSpinFourManifold W) : IsSpinFourManifold W' := by
  obtain ⟨hM, hK, ⟨o⟩, hw⟩ := h
  have := hM.2.1
  have hM' : IsTopologicalManifold 4 W' := hM.of_homeomorph e
  have := hM'.2.1
  have := e.compactSpace
  have hint : e.symm '' manifoldInterior 4 W' = manifoldInterior 4 W := by
    rw [manifoldInterior_eq_compl_boundary, manifoldInterior_eq_compl_boundary,
      Set.image_compl_eq e.symm.bijective, image_boundary]
  let g : ↥(manifoldInterior 4 W') ≃ₜ ↥(manifoldInterior 4 W) :=
    (e.symm.image _).trans (Homeomorph.setCongr hint)
  obtain ⟨ν, -⟩ := exists_rOrientation_of_orientation o
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq g g.isOpenEmbedding ν
  have hchart : ∀ x : ↥(manifoldInterior 4 W'),
      ∃ f : OpenPartialHomeomorph ↥(manifoldInterior 4 W') (EuclideanSpace ℝ (Fin 4)),
        x ∈ f.source := fun x => by
    obtain ⟨f, hf⟩ := exists_chart_of_orientation o (g x)
    exact ⟨g.toOpenPartialHomeomorph.trans f, by simpa using hf⟩
  obtain ⟨o', -⟩ := exists_orientation_of_rOrientation hchart ρ
  refine ⟨hM', ‹_›, ⟨o'⟩, fun φ hφ => ?_⟩
  let f : C(W, W') := e
  let f' : C(W', W) := e.symm
  have hf : Set.MapsTo f (boundary 4 W) (boundary 4 W') := fun x hx =>
    (image_boundary e).le ⟨x, hx, rfl⟩
  have hf' : Set.MapsTo f' (boundary 4 W') (boundary 4 W) := fun x hx =>
    (image_boundary e.symm).le ⟨x, hx, rfl⟩
  obtain ⟨η, hη, he⟩ := mem_relativeCoboundaries_succ_iff.1
    (hw _ (relativeCocycleMap (ZMod 2) (ZMod 2) 2 f hf ⟨φ, hφ⟩).2)
  refine mem_relativeCoboundaries_succ_iff.2 ⟨singularCochainMap (ZMod 2) (ZMod 2) 3 f' η,
    singularCochainMap_mem_relativeCochains_of_mapsTo (ZMod 2) (ZMod 2) 3 _ hf' hη, ?_⟩
  rw [← singularCochainMap_singularCoboundary, he]
  refine (singularCochainMap_cochainCup f' _ 2 2 _ _).trans ?_
  have hid : singularCochainMap (ZMod 2) (ZMod 2) 2 f'
      (singularCochainMap (ZMod 2) (ZMod 2) 2 f φ) = φ := by
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp,
      show f.comp f' = ContinuousMap.id W' from ContinuousMap.ext e.apply_symm_apply,
      singularCochainMap_id, LinearMap.id_apply]
  exact congrArg₂ (fun a b => cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 a b) hid hid

end TopManifold.SpinSanity
