/-
The straightening of singular chains of a complete hyperbolic manifold.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.Lemmas.Links3.Hyperbolic.Uniformization
import Canon.Published3.Hyperbolic.StraightSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# The straightening of singular chains

A complete hyperbolic manifold `M` is given with its universal covering `Hⁿ → M` by a structure
`U : Hyperboloid.Uniformization n M`; for `M = Hⁿ` this is the identity, `identityUniformization n`.

The straightening of the singular simplices of `M` commutes with the maps of the simplex category,
and so do the geodesic homotopies from the simplices to their straightenings. They are a map of the
singular simplicial set of `M` to itself and a simplicial homotopy from the identity to this map,
and induce a chain map and a chain homotopy.

## Main definitions

* `Published3.Hyperbolic.straightenChain`: the straightening of the singular chains of `M`.
* `Published3.Hyperbolic.straightenChainHomotopy`: the chain homotopy from the identity to it.
-/

noncomputable section

open CategoryTheory Simplicial Hyperboloid MonoidalCategory AlgebraicTopology

universe u v

namespace Published3.Hyperbolic

variable {n : ℕ} {M : TopCat.{u}} (U : Uniformization n M) (R : Type v) [CommRing R]

/-- The straightening of the singular simplices of a complete hyperbolic manifold `M`, a map of the
singular simplicial set of `M` to itself. A singular simplex of `M` is lifted to `Hⁿ`, and its
straightening is the projection to `M` of the straight simplex with the same vertices as the lift.
-/
def straightenMap : TopCat.toSSet.obj M ⟶ TopCat.toSSet.obj M where
  app K := ↾ fun τ => U.straightenSimplex (k := K.unop.len) τ
  naturality _ _ θ := by
    ext τ
    exact (map_straightenSimplex U θ.unop τ).symm

/-- The **straightening of the singular chains** of a complete hyperbolic manifold `M`: the chain
map from the singular chain complex of `M` to itself that sends every singular simplex to its
straightening. The simplex is lifted to `Hⁿ`, the lift is replaced by the straight simplex with the
same vertices, and this is projected to `M`.

See more: standard textbooks
See more: thurston-gt3m-notes p.137
Convention: the coefficients lie in any commutative ring, in the source in the real numbers. -/
def straightenChain : (TopCat.singularChainComplexOver R).obj M ⟶
    (TopCat.singularChainComplexOver R).obj M :=
  (alternatingFaceMapComplex _).map
    (Functor.whiskerRight (straightenMap U) (TopCat.freeModuleFunctor R))

/-- The geodesic homotopy between two maps `f` and `g` to hyperbolic space: a point `x` runs along
the geodesic segment from `f x` to `g x`, the straight simplex with these two vertices. -/
def geodesicHomotopy {X : Type*} [TopologicalSpace X] (f g : C(X, sheet n)) : f.Homotopy g where
  toFun p := straightSimplex ![f p.2, g p.2] (stdSimplexHomeomorphUnitInterval.symm p.1)
  continuous_toFun := by
    have h1 : Continuous fun p : unitInterval × X => (![f p.2, g p.2] : Fin 2 → sheet n) :=
      continuous_pi (Fin.forall_fin_two.2 ⟨f.continuous.comp continuous_snd,
        g.continuous.comp continuous_snd⟩)
    have h2 := continuous_straightSimplex.comp
      (h1.prodMk (stdSimplexHomeomorphUnitInterval.symm.continuous.comp continuous_fst))
    exact h2
  map_zero_left x := by
    have h : stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex (S := ℝ) (0 : Fin 2) :=
      stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 stdSimplexHomeomorphUnitInterval_zero.symm
    have h1 := straightSimplex_vertex_eq ![f x, g x] 0
    rw [← h] at h1
    exact h1
  map_one_left x := by
    have h : stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex (S := ℝ) (1 : Fin 2) :=
      stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 stdSimplexHomeomorphUnitInterval_one.symm
    have h1 := straightSimplex_vertex_eq ![f x, g x] 1
    rw [← h] at h1
    exact h1

/-- The geodesic homotopy from a singular simplex `σ` of hyperbolic space to its straightening,
along a map `a` of the vertices of the simplex to `0` and `1`: the point with the barycentric
coordinates `tᵢ` is taken at the time `∑ a i * tᵢ`. -/
def straightenTrack {k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)) (a : Fin (k + 1) → Fin 2) :
    C(stdSimplex ℝ (Fin (k + 1)), sheet n) :=
  (geodesicHomotopy σ (straighten σ)).toContinuousMap.comp
    ⟨fun t => (stdSimplexHomeomorphUnitInterval (stdSimplex.map a t), t), by
      exact (stdSimplexHomeomorphUnitInterval.continuous.comp (stdSimplex.continuous_map a)).prodMk
        continuous_id⟩

/-- The value of a simplex of the geodesic homotopy. -/
theorem straightenTrack_apply {k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n))
    (a : Fin (k + 1) → Fin 2) (t : stdSimplex ℝ (Fin (k + 1))) :
    straightenTrack σ a t = straightSimplex ![σ t, straighten σ t] (stdSimplex.map a t) :=
  congrArg (straightSimplex ![σ t, straighten σ t])
    (stdSimplexHomeomorphUnitInterval.symm_apply_apply (stdSimplex.map a t))

/-- The geodesic homotopy starts at the given simplex. -/
theorem straightenTrack_zero {k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)) :
    straightenTrack σ (fun _ => 0) = σ := ContinuousMap.ext fun t => by
  rw [straightenTrack_apply, stdSimplex_map_const (m := 1)]
  exact straightSimplex_vertex_eq ![σ t, straighten σ t] 0

/-- The geodesic homotopy ends at the straightening. -/
theorem straightenTrack_one {k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)) :
    straightenTrack σ (fun _ => 1) = straighten σ := ContinuousMap.ext fun t => by
  rw [straightenTrack_apply, stdSimplex_map_const (m := 1)]
  exact straightSimplex_vertex_eq ![σ t, straighten σ t] 1

/-- The projections to `M` of the simplices of the geodesic homotopy do not depend on the lift. -/
theorem cover_straightenTrack {k m : ℕ} {σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)}
    {ρ : C(stdSimplex ℝ (Fin (m + 1)), sheet n)} (f : Fin (m + 1) → Fin (k + 1))
    (h : ∀ t, U.cover (ρ t) = U.cover (σ (stdSimplex.map f t))) (a : Fin (k + 1) → Fin 2)
    (t : stdSimplex ℝ (Fin (m + 1))) :
    U.cover (straightenTrack ρ (a ∘ f) t) = U.cover (straightenTrack σ a (stdSimplex.map f t)) := by
  rw [straightenTrack_apply, straightenTrack_apply, stdSimplex.map_comp_apply]
  exact cover_segment_eq U f h t _

/-- The simplicial homotopy from the identity to the straightening of the singular simplices of a
complete hyperbolic manifold `M`: a singular simplex of `M` is lifted to `Hⁿ`, and the geodesic
homotopy from the lift to its straightening is projected to `M`. -/
def straightenHomotopy : SSet.Homotopy (𝟙 (TopCat.toSSet.obj M)) (straightenMap U) where
  h :=
    { app K := ↾ fun x => (M.toSSetObjEquiv K).symm (U.cover.comp
        (straightenTrack (exists_lift U (M.toSSetObjEquiv K x.1)).choose
          (SSet.stdSimplex.objEquiv x.2).toOrderHom))
      naturality K L θ := by
        ext x
        refine (M.toSSetObjEquiv L).injective (ContinuousMap.ext fun t => ?_)
        have hσ := (exists_lift U (M.toSSetObjEquiv K x.1)).choose_spec
        have hρ :=
          (exists_lift U (M.toSSetObjEquiv L ((TopCat.toSSet.obj M).map θ x.1))).choose_spec
        exact cover_straightenTrack U θ.unop.toOrderHom (fun t => (hρ t).trans (hσ _).symm)
          (SSet.stdSimplex.objEquiv x.2).toOrderHom t }
  h₀ := by
    ext K τ
    refine (M.toSSetObjEquiv K).injective (ContinuousMap.ext fun t => ?_)
    have hσ := (exists_lift U (M.toSSetObjEquiv K τ)).choose_spec
    exact (congrArg U.cover (DFunLike.congr_fun (straightenTrack_zero _) t)).trans (hσ t)
  h₁ := by
    ext K τ
    refine (M.toSSetObjEquiv K).injective (ContinuousMap.ext fun t => ?_)
    have hσ := (exists_lift U (M.toSSetObjEquiv K τ)).choose_spec
    exact (congrArg U.cover (DFunLike.congr_fun (straightenTrack_one _) t)).trans
      (DFunLike.congr_fun (straightenSimplex_eq_of_lift U hσ) t).symm
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

/-- The **chain homotopy from the identity to the straightening** of the singular chains of a
complete hyperbolic manifold `M`. The geodesic homotopy from a singular `k`-simplex of `M` to its
straightening is a map of the prism `Δᵏ × [0, 1]`; the prism is cut into `k + 1` simplices of
dimension `k + 1`, on which this map gives the chain that the homotopy assigns to the simplex.

See more: thurston-gt3m-notes p.137
Convention: of the homotopies from a simplex to its straightening this is the one along the geodesic segments of `Hⁿ`, parametrised as projections of the segments of `ℝⁿ⁺¹`. The coefficients lie in any commutative ring, in the source in the real numbers. -/
def straightenChainHomotopy : Homotopy (𝟙 ((TopCat.singularChainComplexOver R).obj M))
    (straightenChain U R) :=
  (Homotopy.ofEq (((SimplicialObject.whiskering _ _).obj (TopCat.freeModuleFunctor R) ⋙
    alternatingFaceMapComplex _).map_id _).symm).trans
      ((straightenHomotopy U).toSimplicialObjectHomotopy.whiskerRight
        (TopCat.freeModuleFunctor R)).toChainHomotopy

end Published3.Hyperbolic

end
