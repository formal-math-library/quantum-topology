/-
Tests for cyclic slopes.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.PantsProduct
import Canon.Lemmas.Surgery.SolidTorusLensSpace
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.TorusFilling.Sanity
import Canon.Published3.Manifold3.CyclicSlope
import Mathlib.Tactic

/-!
# Tests for cyclic slopes

* One filling decides, and a slope does not depend on the direction of the curve or on the curve
  within its isotopy class.
* Every slope of the solid torus is cyclic.
* The slope along which the product of a pair of pants and a circle is filled to the product of a
  torus and an interval is not cyclic.
-/

namespace Published3.CyclicSlopeSanity

universe u

open Set Metric Topology Manifold3

variable {M : Type u} [TopologicalSpace M] {T : Set M} {c : Circle → M}

/-- **One filling decides**: all fillings along a slope are homeomorphic. -/
theorem isCyclicSlope_iff_of_isDehnFilling {N : Type u} [TopologicalSpace N] [PathConnectedSpace N]
    (h : IsDehnFilling M (fun _ : Unit => T) (fun _ => c) N) (x : N) :
    IsCyclicSlope T c ↔ IsCyclic (FundamentalGroup N x) := by
  refine ⟨?_, fun hc => ⟨N, _, x, h, hc⟩⟩
  rintro ⟨N', _, x', h', hc⟩
  obtain ⟨f⟩ := h'.nonempty_homeomorph h
  exact ((MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective f x')).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (f x') x))).isCyclic.1 hc

/-- A slope of a connected 3-manifold is cyclic exactly when it has a filling and all its fillings
have cyclic fundamental group. -/
theorem isCyclicSlope_iff [ConnectedSpace M] : IsCyclicSlope T c ↔
    (∃ (N : Type u) (_ : TopologicalSpace N), IsDehnFilling M (fun _ : Unit => T) (fun _ => c) N) ∧
      ∀ (N : Type u) [TopologicalSpace N] (x : N),
        IsDehnFilling M (fun _ : Unit => T) (fun _ => c) N → IsCyclic (FundamentalGroup N x) := by
  refine ⟨fun h => ⟨?_, fun N _ x hN => ?_⟩, ?_⟩
  · obtain ⟨N, _, -, hN, -⟩ := h
    exact ⟨N, _, hN⟩
  · have := hN.connectedSpace_filling
    have := hN.isTopologicalManifold_filling.pathConnectedSpace
    exact (isCyclicSlope_iff_of_isDehnFilling hN x).1 h
  · rintro ⟨⟨N, _, hN⟩, h⟩
    have := hN.connectedSpace_filling
    obtain ⟨x⟩ : Nonempty N := inferInstance
    exact ⟨N, _, x, hN, h N x hN⟩

/-- The direction of the curve and its parametrisation do not matter. -/
theorem isCyclicSlope_comp_iff (ρ : Circle ≃ₜ Circle) :
    IsCyclicSlope T (fun u => c (ρ u)) ↔ IsCyclicSlope T c := by
  suffices h : ∀ (ρ : Circle ≃ₜ Circle) (c : Circle → M), IsCyclicSlope T c →
      IsCyclicSlope T fun u => c (ρ u) from
    ⟨fun h' => by simpa using h ρ.symm _ h', h ρ c⟩
  rintro ρ c ⟨N, _, x, hN, hx⟩
  exact ⟨N, _, x, hN.comp_homeomorph fun _ => ρ, hx⟩

/-- A curve that is isotopic to `c` on the torus has the same slope. -/
theorem isCyclicSlope_of_isotopy (h : IsCyclicSlope T c) {c' : Circle → M}
    (H : unitInterval × T → T) (hH : Continuous H)
    (hbij : ∀ t, Function.Bijective fun x => H (t, x)) (h0 : ∀ x, H (0, x) = x)
    (hc : ∀ u, ∃ y : T, (y : M) = c u ∧ (H (1, y) : M) = c' u) : IsCyclicSlope T c' := by
  obtain ⟨N, _, x, hN, hx⟩ := h
  exact ⟨N, _, x, hN.of_isotopy (fun _ => H) (fun _ => hH) (fun _ => hbij) (fun _ => h0)
    fun _ => hc, hx⟩

/-- **Values.**  Every slope of the solid torus is cyclic; it is given by the curve
`u ↦ (u ^ a, u ^ b)` of the boundary torus for coprime `a` and `b`. -/
theorem isCyclicSlope_solidTorus_iff (a b : ℤ) :
    IsCyclicSlope {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} (fun u =>
      (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b)) ↔
        IsCoprime a b := by
  have hM := isDehnFilling_solidTorus_meridian.1
  have hb : range IsTorusFillingTest.boundaryTorus ⊆
      TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) := by
    obtain ⟨x, hx, hT⟩ := isDehnFilling_solidTorus_meridian.2.1 ()
    rw [IsTorusFillingTest.range_boundaryTorus]
    exact hT.subset.trans (connectedComponentIn_subset _ _)
  have := connectedSpace_closedBall_prod_circle
  have he := IsTorusFillingTest.isEmbedding_boundaryTorus
  have hex := exists_isDehnFilling_zpow_iff hM (he.continuous.isClosedEmbedding he.injective) hb a b
  rw [IsTorusFillingTest.range_boundaryTorus] at hex
  refine isCyclicSlope_iff.trans ((and_iff_left_of_imp ?_).trans hex)
  intro _ N _ x hN
  obtain ⟨-, h⟩ :=
    Surgery.Unknot.pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling
      (hN.reindex (Equiv.equivPUnit (Fin 1)))
  obtain ⟨f⟩ := h x
  exact f.isCyclic.2 inferInstance

/-- **Non-example.**  Filling the product of a pair of pants and a circle along a curve that meets
the circles once gives the product of a torus and an interval, which has the fundamental group
`ℤ²`. -/
theorem not_isCyclicSlope_pants :
    ¬ IsCyclicSlope (PantsProduct.torus 2 (1 / 2)) PantsProduct.slope := by
  let e := PantsProduct.torusHomeomorph 0 one_pos PantsProduct.circle_mem_pants_one
  have : PathConnectedSpace (PantsProduct.torus 0 1) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let x := e.symm (1, 1)
  have hZ : ∀ z : Circle, Infinite (FundamentalGroup Circle z) := fun z =>
    (Circle.fundamentalGroupEquiv z).toEquiv.infinite_iff.2 inferInstance
  rw [isCyclicSlope_iff_of_isDehnFilling PantsProduct.isDehnFilling (x, 0),
    ((FundamentalGroup.fstMulEquiv x 0).trans
      ((MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)).trans
        (FundamentalGroup.prodMulEquiv (e x).1 (e x).2))).isCyclic]
  exact not_isCyclic_prod_of_infinite_nontrivial _ _

end Published3.CyclicSlopeSanity
