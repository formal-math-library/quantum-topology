/-
Tests for essential annuli in 3-manifolds.
-/
import Canon.Lemmas.Manifold3.AnnulusEssential
import Canon.Lemmas.Manifold3.DiameterParallel
import Canon.Lemmas.Manifold3.EssentialSurfaceImage
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Slope.TrefoilAnnulus
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.ProdCircle
import Canon.Published3.Manifold3.EssentialAnnulus

/-!
# Tests for `Published3.IsEssentialAnnulus`

Examples:

* `isEssentialAnnulus_cablingAnnulus_trefoil`: the cabling annulus of the trefoil is an essential
  annulus of its exterior;
* `isEssentialAnnulus_verticalAnnulus`: the vertical annulus `(S¹ × {1}) × [0, 1]` of the thickened
  torus `(S¹ × S¹) × [0, 1]`, which joins the two boundary tori;
* `isEssentialAnnulus_range`: a criterion for annuli with a product neighbourhood.

Non-examples:

* `not_isEssentialAnnulus_diameterAnnulus`: the annulus `{re z = 0}` of the solid torus is
  properly embedded, two-sided and incompressible, but it is parallel to the boundary torus;
* `torusSlice_not_isEssentialAnnulus`: the torus `(S¹ × S¹) × {1}` of the 3-torus is an essential
  surface, but not an annulus.

Properties: a two-sided annulus is essential exactly when it is properly embedded, incompressible
and boundary incompressible; then it is not parallel to the boundary; homeomorphisms carry
essential annuli to essential annuli.
-/

namespace Published3

open Set Topology unitInterval

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : Set M}

/-! ### General facts -/

/-- A two-sided annulus in a 3-manifold is essential exactly when it is properly embedded,
incompressible and boundary incompressible. -/
theorem isEssentialAnnulus_iff_of_isTwoSided (hM : TopManifold.IsTopologicalManifold 3 M)
    (hA : Manifold3.IsTwoSided A) :
    IsEssentialAnnulus A ↔ Nonempty (A ≃ₜ Circle × I) ∧ TopManifold.IsProperSubmanifold 3 2 A ∧
      Manifold3.IsLoopIncompressible A ∧ Manifold3.IsBoundaryIncompressible A :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.1 hA⟩, fun h => ⟨h.1, h.2.1,
    h.1.elim fun e => ⟨_, (e.symm (1, 0)).2⟩, fun _ => h.2.2, fun hn => absurd hA hn, hM⟩⟩

/-- A continuous map from the interval to itself which takes the values `0` and `1` only is
constant. -/
theorem eq_of_forall_eq_zero_or_eq_one {f : I → I} (hf : Continuous f)
    (h : ∀ t, f t = 0 ∨ f t = 1) (s t : I) : f s = f t := by
  have h2 : ∀ a b : I, f a = 0 → f b = 1 → False := fun a b ha hb => by
    obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hf
      (c := ⟨1 / 2, by norm_num, by norm_num⟩)
      ⟨a, by rw [ha]; exact unitInterval.nonneg'⟩ ⟨b, by rw [hb]; exact unitInterval.le_one'⟩
    have h3 := congrArg (Subtype.val : I → ℝ) hc
    rcases h c with h4 | h4 <;> rw [h4] at h3 <;> norm_num at h3
  rcases h s with hs | hs <;> rcases h t with ht | ht
  · rw [hs, ht]
  · exact (h2 s t hs ht).elim
  · exact (h2 t s ht hs).elim
  · rw [hs, ht]

/-- A two-sided essential annulus is not parallel to the boundary of the 3-manifold. -/
theorem IsEssentialAnnulus.not_isBoundaryParallel (h : IsEssentialAnnulus A)
    (hA : Manifold3.IsTwoSided A) : ¬ Manifold3.IsBoundaryParallel A := by
  rintro ⟨k, hk, hk0, hk1, hkb⟩
  obtain ⟨e⟩ := h.1
  have hb : ∀ p : A, p ∈ TopManifold.boundary 2 A ↔ (e p).2 = 0 ∨ (e p).2 = 1 := fun p => by
    rw [← TopManifold.preimage_boundary e, TopManifold.boundary_circle_prod_unitInterval]
    rfl
  have hbM : ∀ p : A, p ∈ TopManifold.boundary 2 A → (p : M) ∈ TopManifold.boundary 3 M := by
    intro p hp
    rw [h.2.1.boundary_subtype] at hp
    exact hp
  have h0 : e.symm (1, 0) ∈ TopManifold.boundary 2 A := (hb _).2 (by simp)
  have h1 : e.symm (1, 1) ∈ TopManifold.boundary 2 A := (hb _).2 (by simp)
  obtain ⟨H, hH, hH1, hHs⟩ :=
    (h.2.2.2.1 hA).2
      ⟨fun t => e.symm (1, t), by fun_prop⟩
      (e.symm.isEmbedding.comp (isEmbedding_prodMkRight (1 : Circle))) h0 h1
      ⟨⟨fun q => k (e.symm (1, q.1), q.2), hk.continuous.comp (by fun_prop)⟩,
        fun t => hk0 _, fun t => hk1 _,
        fun s => ⟨hkb _ (hbM _ h0) s, hkb _ (hbM _ h1) s⟩⟩
  have e0 := eq_of_forall_eq_zero_or_eq_one (f := fun s => (e (H (0, s))).2) (by fun_prop)
    (fun s => (hb _).1 (hHs s).1) 0 1
  have e1 := eq_of_forall_eq_zero_or_eq_one (f := fun s => (e (H (1, s))).2) (by fun_prop)
    (fun s => (hb _).1 (hHs s).2) 0 1
  have e2 := eq_of_forall_eq_zero_or_eq_one (f := fun t => (e (H (t, 1))).2) (by fun_prop)
    (fun s => (hb _).1 (hH1 s)) 0 1
  simp only [hH, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at e0 e1
  exact zero_ne_one (e0.trans (e2.trans e1.symm))

/-- A homeomorphism carries essential annuli to essential annuli. -/
theorem IsEssentialAnnulus.image (h : IsEssentialAnnulus A) (e : M ≃ₜ N) :
    IsEssentialAnnulus (e '' A) :=
  ⟨h.1.map fun f => (e.image A).symm.trans f, h.2.image e⟩

/-! ### Annuli with a product neighbourhood -/

/-- The zero level of an open embedding `c` of `(S¹ × [0, 1]) × ℝ` into a 3-manifold `M` is an
essential annulus if it is closed in `M`, if some map of `M` to the circle has a degree `n ≠ 0` on
the circles of the annulus, and if an arc across the annulus cannot be pushed into the boundary of
`M` with fixed end points. -/
theorem isEssentialAnnulus_range (hM : TopManifold.IsTopologicalManifold 3 M)
    {c : (Circle × I) × ℝ → M} (hc : IsOpenEmbedding c)
    (hcl : IsClosed (range fun y : Circle × I => c (y, 0)))
    (ρ : C(M, Circle)) {n : ℤ} (hn : n ≠ 0) (g : C(I, Circle))
    (hρ : ∀ (z : Circle) (u : I), ρ (c ((z, u), 0)) = z ^ n * g u) (z₀ : Circle)
    (H : ∀ β : Path (c ((z₀, 0), 0)) (c ((z₀, 1), 0)), range β ⊆ TopManifold.boundary 3 M →
      ¬ (Manifold3.annulusArc hc.continuous z₀).Homotopic β) :
    IsEssentialAnnulus (range fun y : Circle × I => c (y, 0)) :=
  ⟨⟨(hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.symm⟩,
    Manifold3.isEssentialSurface_range_annulus hM hc hcl ρ hn g hρ z₀ H⟩

/-- The cabling annulus of the trefoil, the part of the Clifford torus `x₀² + x₁² = x₂² + x₃²` in
the exterior of the torus knot `T(2, 3)`, is an essential annulus of this exterior. -/
theorem isEssentialAnnulus_cablingAnnulus_trefoil :
    IsEssentialAnnulus
      ({y | y.1.1 0 ^ 2 + y.1.1 1 ^ 2 = y.1.1 2 ^ 2 + y.1.1 3 ^ 2} :
        Set ↥(Knot.TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior) := by
  refine ⟨?_, Knot.TorusKnotTube.isEssentialSurface_cliffordAnnulus_two_three (by decide)⟩
  obtain ⟨c, hc, -, hr⟩ := Knot.TorusKnotTube.exists_cliffordCollar (by decide)
  have e := (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph
  exact ⟨(Homeomorph.setCongr hr.symm).trans e.symm⟩

/-- The vertical annulus `(S¹ × {1}) × [0, 1]` of the thickened torus `(S¹ × S¹) × [0, 1]` is an
essential annulus.  The arc across it leads from one boundary torus to the other. -/
theorem isEssentialAnnulus_verticalAnnulus :
    IsEssentialAnnulus ({p | p.1.2 = 1} : Set ((Circle × Circle) × I)) := by
  let c : (Circle × I) × ℝ → (Circle × Circle) × I := fun q =>
    ((q.1.1, Circle.exp (Real.arctan q.2)), q.1.2)
  have hc : IsOpenEmbedding c := by
    have h1 : IsOpenEmbedding (Prod.map id fun t : ℝ => Circle.exp (Real.arctan t) :
        (Circle × I) × ℝ → (Circle × I) × Circle) :=
      IsOpenEmbedding.id.prodMap Manifold3.TorusSlice.isOpenEmbedding_circle_exp_arctan
    let e : (Circle × I) × Circle ≃ₜ (Circle × Circle) × I :=
      { toFun := fun q => ((q.1.1, q.2), q.1.2)
        invFun := fun q => ((q.1.1, q.2), q.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.isOpenEmbedding.comp h1
  have hr : (range fun y : Circle × I => c (y, 0)) = {p | p.1.2 = 1} := by
    ext ⟨⟨z, w⟩, u⟩
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨rfl, rfl⟩ : z = y.1 ∧ w = 1 := by
        have := Prod.mk.inj (Prod.mk.inj hy).1
        exact ⟨this.1.symm, by rw [← this.2]; simp⟩
      rfl
    · rintro (rfl : w = 1)
      exact ⟨(z, u), by simp [c]⟩
  rw [← hr]
  refine isEssentialAnnulus_range (TopManifold.isTopologicalManifold_torus.prod_one
    TopManifold.isTopologicalManifold_unitInterval) hc ?_ ⟨fun p => p.1.1, by fun_prop⟩
    one_ne_zero ⟨fun _ => 1, by fun_prop⟩ (fun z u => by simp [c]) 1 fun β hβ _ => ?_
  · rw [hr]
    exact isClosed_eq (by fun_prop) continuous_const
  · rw [TopManifold.boundary_torus_prod_unitInterval] at hβ
    have h1 := eq_of_forall_eq_zero_or_eq_one (f := fun t => (β t).2) (by fun_prop)
      (fun t => hβ (mem_range_self t)) 0 1
    simp only [Path.source, Path.target, c] at h1
    exact zero_ne_one h1

/-! ### Surfaces that are not essential annuli -/

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹`, the product of a diameter of the disc
with the circle, is properly embedded, two-sided and incompressible, but it is parallel to the
boundary torus; so it is not an essential annulus. -/
theorem not_isEssentialAnnulus_diameterAnnulus :
    ¬ IsEssentialAnnulus
      ({p | (p.1 : ℂ).re = 0} : Set (Metric.closedBall (0 : ℂ) 1 × Circle)) := fun h =>
  h.not_isBoundaryParallel Manifold3.BoundaryArcs.isTwoSided_diameterAnnulus
    Manifold3.BoundaryArcs.isBoundaryParallel_diameterAnnulus

/-- The torus `(S¹ × S¹) × {1}` of the 3-torus is an essential surface, but it is not an annulus:
it has no boundary. -/
theorem torusSlice_not_isEssentialAnnulus :
    Manifold3.IsEssentialSurface ((univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle)) ∧
      ¬ IsEssentialAnnulus ((univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle)) := by
  have hX := TopManifold.exists_chart_circle_prod_circle
  have hB := Manifold3.boundary_prod_circle_eq_empty hX
  have hS := Manifold3.isProperSubmanifold_slice hX 1
  have hbi : Manifold3.IsBoundaryIncompressible
      ((univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle)) := by
    intro α _ h0
    rw [hS.boundary_subtype] at h0
    have h1 : (α 0 : (Circle × Circle) × Circle) ∈
        TopManifold.boundary 3 ((Circle × Circle) × Circle) := h0
    rw [hB] at h1
    exact absurd h1 (Set.notMem_empty _)
  refine ⟨⟨hS, ⟨((1, 1), 1), mem_univ _, rfl⟩,
    fun _ => ⟨Manifold3.Slice.isLoopIncompressible_univ_prod_singleton _ 1
        fun _ hC => hC.boundsDisk_torus, hbi⟩,
    fun h => absurd (Manifold3.Slice.isTwoSided_univ_prod_singleton_of_boundary_eq_empty hB 1) h,
    TopManifold.isTopologicalManifold_prod_circle hX⟩, ?_⟩
  rintro ⟨⟨e⟩, -⟩
  have f : Circle × Circle ≃ₜ Circle × I := ((Homeomorph.Set.univ _).symm.trans
    (Manifold3.Slice.prodSingletonHomeomorph (Circle × Circle) 1 univ).symm).trans e
  have h : f.symm (1, 0) ∈ TopManifold.boundary 2 (Circle × Circle) := by
    rw [← TopManifold.preimage_boundary f, TopManifold.boundary_circle_prod_unitInterval]
    simp
  rw [TopManifold.boundary_eq_empty_of_forall_exists_chart hX] at h
  exact h

end Published3
