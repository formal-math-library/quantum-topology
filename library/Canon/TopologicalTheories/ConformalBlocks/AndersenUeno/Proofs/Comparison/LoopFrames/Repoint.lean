/-
Glueing data with other marked points, and the glueing of a sphere at two of its points.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.LoopFrames.DoubleGlueing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairSpheres
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SourceTransport
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.PushLagrangian

/-!
# Glueing data with other marked points

Glueing data remain glueing data when the marked points away from the two glued ones are changed,
and when the Lagrangian subgroup of the surface which is glued is changed, the subgroup of the
glued surface following.  As two spheres with two marked points are diffeomorphic, one glueing of
a sphere at two points gives one of every sphere at two of its points.

## Main results

* `FarTopology.ConformalBlocks.SkeinVacua.exists_glueing_pullback`: glueing data pulled back along a
  diffeomorphism, with the subgroup of the glued surface adapted.
* `FarTopology.ConformalBlocks.SkeinVacua.exists_glueing_repoint`: glueing data with other
  marked points.
* `FarTopology.ConformalBlocks.SkeinVacua.exists_glueing_sphere_pair`: spheres glue at two of
  their points.
-/

open BordismB BordismB.MarkedSurface AlgebraicTopology Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.SkeinVacua

open CurveGlueing

private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {S T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Glueing data pulled back along a diffeomorphism**, the subgroup of the glued surface
following that of the new surface. -/
theorem exists_glueing_pullback (G : S.Glueing p q c T) {X : MarkedSurface}
    (f : Morphism.MarkedDiffeo X S) :
    ∃ (L : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1))
      (hL : T.surface.IsCupLagrangian L) (u w : X.points)
      (a : Module.RaySpace (TangentSpace (𝓡 2) (u : X.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (w : X.surface.carrier)))
      (G' : X.Glueing u w a { T with lagrangian := L, isIntegralLagrangian := hL }),
      f.1 u = p ∧ f.1 w = q ∧ ∀ y, f.1 (G'.collapse y) = G.collapse y := by
  obtain ⟨φ, i, ε, hc, hφ, hφi, -, hφs, -, hi1, hi0, -, -⟩ :=
    exists_isCutAlong_of_glueing G isOpen_univ (subset_univ _) isOpen_univ (mem_univ _)
      (mem_univ _) (one_lt_two (α := ℝ))
  have hk := hc.continuous_pinch fun x hx =>
    hφ ⟨x, sphere_subset_shell one_lt_two hx⟩
  set L₀ := Morphism.push (Quot.mk _ f) X.lagrangian
  have hL₀ : S.surface.IsCupLagrangian L₀ := isCupLagrangian_push _ X.isIntegralLagrangian
  set L := (L₀.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)))).map
    (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk⟩)
  have hL : T.surface.IsCupLagrangian L :=
    hc.isCupLagrangian_induced one_lt_two hφ hφi hk hL₀
  let S₀ : MarkedSurface := { S with lagrangian := L₀, isIntegralLagrangian := hL₀ }
  let T₀ : MarkedSurface := { T with lagrangian := L, isIntegralLagrangian := hL }
  let G₀ : S₀.Glueing p q c T₀ :=
    { isGlueingMap := G.isGlueingMap
      seam := G.seam
      collapse := G.collapse
      injective_seam := G.injective_seam
      collapse_seam := G.collapse_seam
      bijOn_collapse := G.bijOn_collapse
      contMDiffOn_collapse := G.contMDiffOn_collapse
      preservesAt_collapse := G.preservesAt_collapse
      exists_polar := G.exists_polar
      continuous_pinch := G.continuous_pinch
      mem_points_iff := G.mem_points_iff
      ray_eq := G.ray_eq
      lagrangian_eq := induced_congr hi1 hi0 hk G.continuous_pinch L₀ }
  let f₀ : Morphism.MarkedDiffeo X S₀ := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩
  obtain ⟨u, w, a, G', hu, hw, hG'⟩ := exists_glueing_of_source_markedDiffeo_of_push G₀
    (⟨f₀.1.symm, f₀.2.symm⟩ : Morphism.MarkedDiffeo S₀ X)
    ((Morphism.push_compClass (Morphism.invClass (Quot.mk _ f₀)) (Quot.mk _ f₀) _).symm.trans
      (by rw [Morphism.invClass_compClass, Morphism.push_oneClass]))
  refine ⟨L, hL, u, w, a, G', ?_, ?_, fun y => ?_⟩
  · rw [← hu]
    exact f.1.apply_symm_apply _
  · rw [← hw]
    exact f.1.apply_symm_apply _
  · rw [hG' y]
    exact f.1.apply_symm_apply _

/-- **Glueing data with other marked points**: any finite set of points with rays which keeps the
two glued points and their rays is glued likewise. -/
theorem exists_glueing_repoint (G : S.Glueing p q c T) (P : Finset S.surface.carrier)
    (r : ∀ x : P, Module.RaySpace (TangentSpace (𝓡 2) (x : S.surface.carrier)))
    (hp : (p : S.surface.carrier) ∈ P) (hq : (q : S.surface.carrier) ∈ P)
    (hrp : r ⟨p, hp⟩ = S.ray p) (hrq : r ⟨q, hq⟩ = S.ray q) :
    ∃ (T' : MarkedSurface)
      (_ : Glueing ⟨S.surface, P, r, S.lagrangian, S.isIntegralLagrangian⟩ ⟨p, hp⟩ ⟨q, hq⟩ c T'),
      ∀ k, HasRankLE k T → HasRankLE k T' := by
  classical
  have hfin : {y | y ∉ range G.seam ∧ G.collapse y ∈ P}.Finite :=
    Set.Finite.of_finite_image (P.finite_toSet.subset (image_subset_iff.2 fun _ hy => hy.2))
      (G.bijOn_collapse.injOn.mono fun _ hy => hy.1)
  let D : ∀ y : hfin.toFinset, TangentSpace (𝓡 2) (y : T.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (G.collapse y) := fun y =>
    ((isLocalDiffeomorphAt_collapse G (hfin.mem_toFinset.1 y.2).1).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv
  let T' : MarkedSurface := ⟨T.surface, hfin.toFinset, fun y =>
    Module.Ray.map (D y).symm (r ⟨G.collapse y, (hfin.mem_toFinset.1 y.2).2⟩), T.lagrangian,
    T.isIntegralLagrangian⟩
  refine ⟨T', ?_, fun k hk => hk⟩
  exact
    { isGlueingMap := by
        obtain ⟨hpq, A, hA, hAo, hAr⟩ := G.isGlueingMap
        exact ⟨fun h => hpq (Subtype.ext (congrArg Subtype.val h :)), A, hA, hAo,
          (congrArg c hrp).trans (hAr.trans hrq.symm)⟩
      seam := G.seam
      collapse := G.collapse
      injective_seam := G.injective_seam
      collapse_seam := G.collapse_seam
      bijOn_collapse := G.bijOn_collapse
      contMDiffOn_collapse := G.contMDiffOn_collapse
      preservesAt_collapse := G.preservesAt_collapse
      exists_polar := G.exists_polar
      continuous_pinch := G.continuous_pinch
      mem_points_iff := fun _ => hfin.mem_toFinset
      ray_eq := by
        rintro y ⟨x, hx⟩ rfl
        exact ⟨D y, fun _ => rfl, (Module.Ray.map (D y)).apply_symm_apply _⟩
      lagrangian_eq := G.lagrangian_eq }

/-- A surface with only two of its points marked. -/
def twoPointed (X : MarkedSurface) (x y : X.points) : MarkedSurface :=
  haveI := Classical.decEq X.surface.carrier
  ⟨X.surface, {(x : X.surface.carrier), (y : X.surface.carrier)}, fun z => X.ray ⟨z.1, by
    rcases Finset.mem_insert.1 z.2 with h | h
    · exact h.symm.subst x.2
    · exact (Finset.mem_singleton.1 h).symm.subst y.2⟩, X.lagrangian, X.isIntegralLagrangian⟩

/-- A sphere with only two of its points marked is the standard sphere with two points. -/
theorem exists_markedDiffeo_twoPointed {X : MarkedSurface} (hX : IsSphere X) {x y : X.points}
    (hxy : x ≠ y) :
    ∃ f : Morphism.MarkedDiffeo (twoPointed X x y) (standardSphere 2),
      f.1 x.1 = standardPoint 2 0 ∧ f.1 y.1 = standardPoint 2 1 := by
  classical
  have : ConnectedSpace (twoPointed X x y).surface.carrier := hX.1
  let x' : (twoPointed X x y).points := ⟨x.1, @Finset.mem_insert_self _ (Classical.decEq _) _ _⟩
  let y' : (twoPointed X x y).points :=
    ⟨y.1, @Finset.mem_insert_of_mem _ (Classical.decEq _) _ _ _ (Finset.mem_singleton_self _)⟩
  have he : Bijective ![x', y'] := by
    refine ⟨fun i j h => ?_, ?_⟩
    · have h' := congrArg Subtype.val h
      fin_cases i <;> fin_cases j
      exacts [rfl, (hxy (Subtype.ext h')).elim, (hxy (Subtype.ext h'.symm)).elim, rfl]
    · rintro ⟨z, hz⟩
      have hz' : z = x.1 ∨ z = y.1 :=
        ((@Finset.mem_insert _ (Classical.decEq _) _ _ _).1 hz).imp_right
        Finset.mem_singleton.1
      rcases hz' with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  obtain ⟨f, hf⟩ := exists_markedDiffeo_standardSphere (Y := twoPointed X x y) hX.2 2
    (Equiv.ofBijective _ he)
  exact ⟨f, hf 0, hf 1⟩

/-- **Spheres glue at two of their points**, once one sphere does. -/
theorem exists_glueing_sphere_pair (G : S.Glueing p q c T) (hS : IsSphere S) {Z : MarkedSurface}
    (hZ : IsSphere Z) {a b : Z.points} (hab : a ≠ b) :
    ∃ (T' : MarkedSurface)
      (c' : Module.RaySpace (TangentSpace (𝓡 2) (a : Z.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (b : Z.surface.carrier)))
      (_ : Z.Glueing a b c' T'), ∀ k, HasRankLE k T → HasRankLE k T' := by
  classical
  obtain ⟨f, hfp, hfq⟩ := exists_markedDiffeo_twoPointed hS G.isGlueingMap.1
  obtain ⟨g, hga, hgb⟩ := exists_markedDiffeo_twoPointed hZ hab
  let ψ : Morphism.MarkedDiffeo (twoPointed Z a b) (twoPointed S p q) := g.trans (symmDiffeo f)
  let φ : Z.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier := ψ.1
  have hφa : φ (a : Z.surface.carrier) = p := by
    show f.1.symm (g.1 a.1) = _
    rw [hga, ← hfp]
    exact f.1.symm_apply_apply _
  have hφb : φ (b : Z.surface.carrier) = q := by
    show f.1.symm (g.1 b.1) = _
    rw [hgb, ← hfq]
    exact f.1.symm_apply_apply _
  have hψ : ∀ (x : Z.points) (y : S.points), x = a ∨ x = b → y = p ∨ y = q → φ x = y →
      (Module.Ray.map (φ.mfderivToContinuousLinearEquiv (by simp)
        (x : Z.surface.carrier)).toLinearEquiv (Z.ray x) : Module.Ray ℝ E₂) = S.ray y := by
    intro x y hx hy hxy
    have hx' : (x : Z.surface.carrier) ∈ (twoPointed Z a b).points := by
      rcases hx with rfl | rfl
      exacts [@Finset.mem_insert_self _ (Classical.decEq _) _ _,
        @Finset.mem_insert_of_mem _ (Classical.decEq _) _ _ _ (Finset.mem_singleton_self _)]
    obtain ⟨hm, hr⟩ := ψ.2.ray_eq ⟨x.1, hx'⟩
    refine Eq.trans (α := Module.Ray ℝ E₂) hr.symm ?_
    have hy' : (y : S.surface.carrier) ∈ (twoPointed S p q).points := by
      rcases hy with rfl | rfl
      exacts [@Finset.mem_insert_self _ (Classical.decEq _) _ _,
        @Finset.mem_insert_of_mem _ (Classical.decEq _) _ _ _ (Finset.mem_singleton_self _)]
    exact Morphism.ray_congr (twoPointed S p q) hxy hm hy'
  let P := Z.points.map φ.toEquiv.toEmbedding
  have hmem : ∀ x : P, φ.symm x ∈ Z.points := fun x => by
    obtain ⟨y, hy, hx⟩ := Finset.mem_map.1 x.2
    rw [← hx]
    exact (φ.symm_apply_apply y).symm ▸ hy
  let r : ∀ x : P, Module.RaySpace (TangentSpace (𝓡 2) (x : S.surface.carrier)) := fun x =>
    Module.Ray.map (φ.mfderivToContinuousLinearEquiv (by simp) (φ.symm x)).toLinearEquiv
      (Z.ray ⟨φ.symm x, hmem x⟩)
  have hkey : ∀ (z : Z.points) (y : S.surface.carrier) (h : y ∈ P), φ z = y → (r ⟨y, h⟩ :
      Module.Ray ℝ E₂) = Module.Ray.map (φ.mfderivToContinuousLinearEquiv (by simp)
        (z : Z.surface.carrier)).toLinearEquiv (Z.ray z) := by
    rintro z _ h rfl
    have key : ∀ (y : Z.surface.carrier) (hy : y ∈ Z.points), y = (z : Z.surface.carrier) →
        (Module.Ray.map (φ.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv
          (Z.ray ⟨y, hy⟩) : Module.Ray ℝ E₂) =
        Module.Ray.map (φ.mfderivToContinuousLinearEquiv (by simp)
          (z : Z.surface.carrier)).toLinearEquiv (Z.ray z) := by
      rintro y hy rfl
      rfl
    exact key _ (hmem ⟨φ z, h⟩) (φ.symm_apply_apply _)
  have hpP : (p : S.surface.carrier) ∈ P := hφa ▸ Finset.mem_map_of_mem _ a.2
  have hqP : (q : S.surface.carrier) ∈ P := hφb ▸ Finset.mem_map_of_mem _ b.2
  obtain ⟨T', G', hT'⟩ := exists_glueing_repoint G P r hpP hqP
    ((hkey a _ hpP hφa).trans (hψ a p (Or.inl rfl) (Or.inl rfl) hφa))
    ((hkey b _ hqP hφb).trans (hψ b q (Or.inr rfl) (Or.inr rfl) hφb))
  have hmk : Morphism.IsMarkedDiffeo Z ⟨S.surface, P, r, S.lagrangian, S.isIntegralLagrangian⟩ φ :=
    ⟨ψ.2.1, (Finset.coe_map φ.toEquiv.toEmbedding Z.points).symm, fun z hz => hkey z _ hz rfl⟩
  have := hS.subsingleton_cohomology
  have := hZ.subsingleton_cohomology
  obtain ⟨a', b', c', G'', ha', hb', -⟩ := exists_glueing_of_source_markedDiffeo_of_push G'
    ⟨φ.symm, hmk.symm⟩ (SetLike.ext fun v => by simp [Subsingleton.elim v 0])
  obtain rfl : a' = a := Subtype.ext (ha'.symm.trans (φ.injective
    ((φ.apply_symm_apply _).trans hφa.symm)))
  obtain rfl : b' = b := Subtype.ext (hb'.symm.trans (φ.injective
    ((φ.apply_symm_apply _).trans hφb.symm)))
  exact ⟨T', c', G'', hT'⟩

end FarTopology.ConformalBlocks.SkeinVacua

end
