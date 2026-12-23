/-
Tests for transverse double points and for the parallel copies of framed immersed spheres.
-/
import Canon.Lemmas.DiscEmbedding.GeneralData
import Canon.Manifold.ImmersedSurface.Sanity
import Canon.Published2.ImmersedSurface
import Canon.Topology.Surface.Curve.GoldmanBracket.Sanity
import Canon.TopologicalFour.Immersion.GenericImmersion

/-!
# Tests for transverse double points and parallel copies

Two lines that cross in the plane have a transverse double point, a line taken twice has not, and
neither have three lines through one point.  Generic immersions of curves and of surfaces have only
transverse double points.  The parallel copies of the round sphere in a half-space are round
spheres.
-/

namespace Published2.ImmersedSurface.Sanity

open Set Function Filter Topology
open scoped Manifold ContDiff

section DoublePoints

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {A M : Type*} [TopologicalSpace A]
  [ChartedSpace H A] [TopologicalSpace M] [ChartedSpace H' M] {f : A → M} {s t : Set A}

/-- For maps to a 4-manifold with boundary these are the transverse double points of immersed discs
and spheres. -/
theorem hasTransverseDoublePointsOn_iff_manifold {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) N] {f : A → N} :
    HasTransverseDoublePointsOn I (𝓡∂ 4) f s ↔ Manifold.HasTransverseDoublePointsOn I f s :=
  Iff.rfl

/-- An injective map has no double points. -/
theorem hasTransverseDoublePointsOn_of_injOn (h : InjOn f s) :
    HasTransverseDoublePointsOn I J f s :=
  ⟨fun _ => le_trans (encard_le_one_iff_subsingleton.2 fun _ hx _ hy =>
    h hx.1 hy.1 (hx.2.trans hy.2.symm)) one_le_two,
    fun _ hx _ hy hne he => absurd (h hx hy he) hne⟩

/-- The condition passes to subsets. -/
theorem hasTransverseDoublePointsOn_mono (h : HasTransverseDoublePointsOn I J f s) (hts : t ⊆ s) :
    HasTransverseDoublePointsOn I J f t :=
  ⟨fun p => (encard_le_encard (inter_subset_inter_left _ hts)).trans (h.1 p),
    fun x hx y hy => h.2 x (hts hx) y (hts hy)⟩

/-- There are no triple points. -/
theorem no_triple_point (h : HasTransverseDoublePointsOn I J f s) {x y z : A} (hx : x ∈ s)
    (hy : y ∈ s) (hz : z ∈ s) (hxy : f x = f y) (hxz : f x = f z) : x = y ∨ x = z ∨ y = z := by
  by_contra! hne
  have h1 : ({x, y, z} : Set A) ⊆ s ∩ f ⁻¹' {f x} := by
    rintro w (rfl | rfl | rfl)
    exacts [⟨hx, rfl⟩, ⟨hy, hxy.symm⟩, ⟨hz, hxz.symm⟩]
  have h2 := (encard_le_encard h1).trans (h.1 (f x))
  rw [encard_insert_of_notMem (by simp [hne.1, hne.2.1]), encard_pair hne.2.2] at h2
  exact absurd h2 (by norm_num)

/-- **Curves in surfaces.**  A smooth curve in a surface with injective differential is a generic
immersion exactly when it has only transverse double points. -/
theorem isGenericImmersion_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {C : Type*}
    [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C]
    {f : C → S} :
    IsGenericImmersion f ↔ ContMDiff (𝓡 1) (𝓡 2) ∞ f ∧
      (∀ x, Injective (mfderiv (𝓡 1) (𝓡 2) f x)) ∧
        HasTransverseDoublePointsOn (𝓡 1) (𝓡 2) f univ := by
  refine ⟨fun h => ⟨h.contMDiff, h.injective_mfderiv, fun p => ?_, fun x _ y _ hne he => ?_⟩,
    fun h => ⟨h.1, h.2.1, fun p => ?_, fun x y hne he => ?_⟩⟩
  · rw [univ_inter]
    exact h.encard_fiber_le p
  · exact LinearMap.range_eq_top.1 ((LinearMap.range_coprod _ _).trans (h.transverse x y hne he))
  · rw [← univ_inter (f ⁻¹' {p})]
    exact h.2.2.1 p
  · exact (LinearMap.range_coprod _ _).symm.trans
      (LinearMap.range_eq_top.2 (h.2.2.2 x (mem_univ x) y (mem_univ y) hne he))

/-- **Surfaces in 4-manifolds.**  A generic immersion of a surface in a 4-manifold has only
transverse double points. -/
theorem hasTransverseDoublePointsOn_of_isGenericImmersion {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {A : Type*} [TopologicalSpace A]
    [ChartedSpace H A] {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
    {f : A → N} (h : TopologicalFour.IsGenericImmersion I f) :
    HasTransverseDoublePointsOn I (𝓡∂ 4) f univ := by
  refine ⟨fun p => ?_, fun x _ y _ => h.transverse_of_eq x y⟩
  rcases (univ ∩ f ⁻¹' {p}).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0, encard_empty]
    exact zero_le
  · rw [← encard_sdiff_singleton_add_one hx, ← one_add_one_eq_two]
    refine add_le_add_left (encard_le_one_iff_subsingleton.2 fun y hy z hz => ?_) 1
    exact ((h.no_triple x y z (hx.2.trans hy.1.2.symm) (hx.2.trans hz.1.2.symm)).resolve_left
      fun h1 => hy.2 h1.symm).resolve_left fun h1 => hz.2 h1.symm

/-- Two lines that cross in the plane have one double point, and it is transverse. -/
theorem hasTransverseDoublePointsOn_planeCross :
    HasTransverseDoublePointsOn (𝓡 1) (𝓡 2) Manifold.planeCross univ :=
  (isGenericImmersion_iff.1 CurveSanity.planeCross_generic).2.2

/-- The two branches of a line taken twice are not transverse. -/
theorem not_hasTransverseDoublePointsOn_doubleLine :
    ¬ HasTransverseDoublePointsOn (𝓡 1) (𝓡 2) Manifold.doubleLine univ := fun h => by
  obtain ⟨h1, h2⟩ := Manifold.immersion_sumElim_planeLine (Manifold.single_one_ne_zero 0)
    (Manifold.single_one_ne_zero 0)
  exact CurveSanity.not_isGenericImmersion_doubleLine (isGenericImmersion_iff.2 ⟨h1, h2, h⟩)

/-- Three lines through one point have a triple point. -/
theorem not_hasTransverseDoublePointsOn_threeLines :
    ¬ HasTransverseDoublePointsOn (𝓡 1) (𝓡 2) Manifold.threeLines univ := fun h => by
  have h1 := no_triple_point h (x := Sum.inl 0) (y := Sum.inr (Sum.inl 0))
    (z := Sum.inr (Sum.inr 0)) (mem_univ _) (mem_univ _) (mem_univ _)
    (by simp [Manifold.threeLines, Manifold.planeLine])
    (by simp [Manifold.threeLines, Manifold.planeLine])
  simp at h1

end DoublePoints

section Pushoff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] (g : Manifold.FramedImmersedSphere M) (v : EuclideanSpace ℝ (Fin 2))

/-- The parallel copy is the pushoff through which intersection numbers are read. -/
theorem pushoff_eq : pushoff g v = g.pushoff v :=
  rfl

/-- The parallel copy at the vector zero is the immersed sphere itself. -/
theorem pushoff_zero : pushoff g 0 = g.core :=
  rfl

/-- The parallel copies are smooth. -/
theorem contMDiff_pushoff : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (pushoff g v) :=
  g.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- The parallel copies are immersed. -/
theorem injective_mfderiv_pushoff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Injective (mfderiv (𝓡 2) (𝓡∂ 4) (pushoff g v) x) := by
  have h1 : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) g.toFun (x, v) :=
    g.contMDiff.mdifferentiable (by simp) _
  have h2 : MDifferentiableAt (𝓡 2) ((𝓡 2).prod (𝓡 2))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (y, v)) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  intro u w h
  have h3 := mfderiv_comp x h1 h2
  rw [mfderiv_prod_left] at h3
  have h4 := (g.bijective_mfderiv (x, v)).1
    (((DFunLike.congr_fun h3 u).symm.trans h).trans (DFunLike.congr_fun h3 w))
  exact congrArg Prod.fst h4

/-- Near every point, the parallel copies at small vectors are disjoint from the sphere. -/
theorem eventually_ne_core [T2Space M] (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ U ∈ 𝓝 x, ∀ᶠ w in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), ∀ y ∈ U, ∀ z ∈ U,
      pushoff g w y ≠ g.core z := by
  obtain ⟨W, hW, hinj⟩ := DiscEmbedding.exists_injOn g (x, 0)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  refine ⟨U, hU, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [hV] with w hw hw0 y hy z hz h
  exact hw0 (congrArg Prod.snd (hinj (hUV ⟨hy, hw⟩) (hUV ⟨hz, mem_of_mem_nhds hV⟩) h))

/-- **The round sphere.**  The round sphere of radius `1` at the height `1` of the half-space is
framed by the radius and the height: its parallel copies are the round spheres of all radii at all
heights. -/
theorem pushoff_roundSphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (pushoff Manifold.ImmersedSurfaceSanity.roundSphere v x).1 =
      !₂[Real.exp (v 1), Real.exp (v 0) * x.1 0, Real.exp (v 0) * x.1 1,
        Real.exp (v 0) * x.1 2] :=
  Manifold.HalfSpace.SphereModel.val_framed (x, v)

end Pushoff

end Published2.ImmersedSurface.Sanity
