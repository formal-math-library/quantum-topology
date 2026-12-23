import Canon.AlgebraicTopology.SingularHomology.GromovNorm.Sanity
import Canon.Geometry.Hyperbolic.StraightenedMap.Sanity
import Canon.Published3.Hyperbolic.ChainStraightening
import Canon.Published3.Hyperbolic.StraightSimplex.Sanity

/-!
# Tests for the straightening of singular chains

The straightening of a simplex is the projection of the straightening of any lift. It keeps the
vertices, is idempotent, and does not increase the norm of a chain. On the hyperbolic line it is not
the identity, and on a hyperbolic cylinder it sends a loop around the cylinder to the closed
geodesic.

The chain homotopy is computed on every simplex: the points run along geodesic segments. It shows
that the straightening is the identity on homology. -/

namespace Published3.Hyperbolic

open CategoryTheory Simplicial Hyperboloid

universe u v

variable {n k : ℕ} {M : TopCat.{u}} (U : Uniformization n M) (R : Type v) [CommRing R]

/-! ### The straightening -/

/-- The straightening of a singular simplex of `M` is the projection of the straightening of any
lift to hyperbolic space. -/
theorem straightenMap_eq {τ : (TopCat.toSSet.obj M) _⦋k⦌}
    {σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)} (h : ∀ t, U.cover (σ t) = M.toSSetObjEquiv _ τ t) :
    M.toSSetObjEquiv _ ((straightenMap U).app _ τ) = U.cover.comp (straighten σ) :=
  straightenSimplex_eq_of_lift U h

/-- The chain map sends a singular simplex to its straightening. -/
theorem straightenChain_single (τ : (TopCat.toSSet.obj M) _⦋k⦌) (r : R) :
    ((straightenChain U R).f k).hom (Finsupp.single τ r) =
      Finsupp.single ((straightenMap U).app _ τ) r :=
  Finsupp.mapDomain_single

/-- On real chains the chain map is the linear map of `Hyperboloid.Uniformization.straighten`. -/
theorem straightenChain_real (k : ℕ) : ((straightenChain U ℝ).f k).hom = U.straighten k :=
  rfl

/-- The straightening keeps the vertices of a singular simplex. -/
theorem straightenMap_vertex (τ : (TopCat.toSSet.obj M) _⦋k⦌) (i : Fin (k + 1)) :
    M.toSSetObjEquiv _ ((straightenMap U).app _ τ) (stdSimplex.vertex i) =
      M.toSSetObjEquiv _ τ (stdSimplex.vertex i) := by
  obtain ⟨σ, hσ⟩ := exists_lift U (M.toSSetObjEquiv _ τ)
  rw [straightenMap_eq U hσ, ContinuousMap.comp_apply, straighten_vertex, hσ]

/-- A simplex that has been straightened is straight. -/
theorem straightenMap_comp_straightenMap : straightenMap U ≫ straightenMap U = straightenMap U := by
  ext K τ
  obtain ⟨σ, hσ⟩ := exists_lift U (M.toSSetObjEquiv K τ)
  have h := straightenMap_eq U (k := K.unop.len) hσ
  refine (M.toSSetObjEquiv K).injective ?_
  refine (straightenMap_eq U (k := K.unop.len) (σ := straighten σ)
    fun t => (DFunLike.congr_fun h t).symm).trans (Eq.trans ?_ h.symm)
  exact congrArg U.cover.comp (straighten_straightSimplex _)

/-- The straightening does not change the chains of dimension zero. -/
theorem straightenChain_zero (c : ((TopCat.singularChainComplexOver R).obj M).X 0) :
    ((straightenChain U R).f 0).hom c = c := by
  have h : ∀ τ : (TopCat.toSSet.obj M) _⦋0⦌, (straightenMap U).app _ τ = τ := fun τ =>
    (M.toSSetObjEquiv _).injective (ContinuousMap.ext fun t => by
      rw [Subsingleton.elim t (stdSimplex.vertex 0)]
      exact straightenMap_vertex U τ 0)
  exact (congrArg (fun f => Finsupp.mapDomain f c) (funext h)).trans Finsupp.mapDomain_id

/-- The straightening does not increase the norm of a real chain. -/
theorem l1Norm_straightenChain_le (c : M.RealSingularChain k) :
    TopCat.l1Norm (((straightenChain U ℝ).f k).hom c : M.RealSingularChain k) ≤
      TopCat.l1Norm c := by
  have h : (((straightenChain U ℝ).f k).hom c : M.RealSingularChain k) =
      ∑ τ ∈ c.support, Finsupp.single ((straightenMap U).app _ τ) (c τ) := rfl
  rw [h]
  refine (TopCat.l1Norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun τ _ => ?_))
  simp [TopCat.l1Norm, Finsupp.sum_single_index]

/-- In hyperbolic space itself a singular simplex goes to the straight simplex with the same
vertices. -/
theorem straightenMap_identity (τ : (TopCat.toSSet.obj (TopCat.of (sheet n))) _⦋k⦌) :
    (TopCat.of (sheet n)).toSSetObjEquiv _ ((straightenMap (identityUniformization n)).app _ τ) =
      straighten ((TopCat.of (sheet n)).toSSetObjEquiv _ τ) :=
  straightenMap_eq (identityUniformization n) fun _ => rfl

/-- On the hyperbolic line the straightening is not the identity: a path that is not constant and
returns to its start becomes constant. -/
theorem straightenChain_ne_id : straightenChain (identityUniformization 1) ℝ ≠ 𝟙 _ := fun h => by
  obtain ⟨σ, hσ, hb⟩ := (straighten_loop (n := 1)).2
  let τ : (TopCat.toSSet.obj (TopCat.of (sheet 1))) _⦋1⦌ :=
    ((TopCat.of (sheet 1)).toSSetObjEquiv _).symm σ
  have h0 := straightenChain_single (identityUniformization 1) ℝ τ 1
  rw [h] at h0
  have h1 := straightenMap_identity τ
  rw [← Finsupp.single_left_injective one_ne_zero h0, Equiv.apply_symm_apply] at h1
  have h2 := DFunLike.congr_fun h1 stdSimplex.barycenter
  rw [straighten_loop.1 σ hσ] at h2
  exact hb (Eq.trans (by simp) h2)

open Given_feabb7fa.GivenExample in
/-- On the hyperbolic cylinder every loop whose lift runs from the base point to its translate is
straightened to the closed geodesic. -/
theorem straightenMap_cylinder (τ : (TopCat.toSSet.obj Sol.M) _⦋1⦌)
    (σ : C(stdSimplex ℝ (Fin 2), sheet 2)) (hσ : ∀ t, Sol.cover (σ t) = Sol.M.toSSetObjEquiv _ τ t)
    (h0 : σ (stdSimplex.vertex 0) = Sol.basePt) (h1 : σ (stdSimplex.vertex 1) = Sol.nextPt) :
    Sol.M.toSSetObjEquiv _ ((straightenMap Sol.U).app _ τ) = Sol.cover.comp Sol.lift := by
  refine (straightenMap_eq Sol.U hσ).trans (congrArg Sol.cover.comp ?_)
  exact congrArg straightSimplex (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))

/-! ### The homotopy -/

/-- In the geodesic homotopy a point runs along the geodesic segment: the triangle inequality for
its ends is an equality. -/
theorem hyperbolicDist_geodesicHomotopy {X : Type*} [TopologicalSpace X] (f g : C(X, sheet n))
    (s : unitInterval) (x : X) :
    Hyperboloid.hyperbolicDist (f x : Fin (n + 1) → ℝ) (geodesicHomotopy f g (s, x)) +
      Hyperboloid.hyperbolicDist (geodesicHomotopy f g (s, x) : Fin (n + 1) → ℝ) (g x) =
        Hyperboloid.hyperbolicDist (f x : Fin (n + 1) → ℝ) (g x) :=
  (mem_range_straightSimplex_pair _ _ _).1 ⟨_, rfl⟩

/-- At the time `s` the geodesic homotopy is on the ray of `(1 - s) f + s g`. -/
theorem exists_smul_geodesicHomotopy {X : Type*} [TopologicalSpace X] (f g : C(X, sheet n))
    (s : unitInterval) (x : X) : ∃ c : ℝ, 0 < c ∧
      (1 - s : ℝ) • (f x : Fin (n + 1) → ℝ) + (s : ℝ) • (g x : Fin (n + 1) → ℝ) =
        c • (geodesicHomotopy f g (s, x) : Fin (n + 1) → ℝ) :=
  exists_smul_straightSimplex_pair (f x) (g x) (stdSimplexHomeomorphUnitInterval.symm s)

/-- The chain homotopy of a singular simplex `τ` with the lift `σ`. The `i`-th simplex of the prism
has the vertices `0, …, i` at the bottom and `i, …, k` at the top; its point `t` lies over the point
`p` of the standard simplex, at the height `s`, the sum of the barycentric coordinates of the
vertices at the top. It is sent to the point of the geodesic segment from `σ p` to the straightening
of `σ` at `p`. -/
theorem straightenChainHomotopy_single (τ : (TopCat.toSSet.obj M) _⦋k⦌)
    {σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)} (h : ∀ t, U.cover (σ t) = M.toSSetObjEquiv _ τ t) :
    ∃ P : Fin (k + 1) → (TopCat.toSSet.obj M) _⦋k + 1⦌,
      ((straightenChainHomotopy U R).hom k (k + 1)).hom (Finsupp.single τ 1) =
        -∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (P i) (1 : R) ∧
      ∀ i t, M.toSSetObjEquiv _ (P i) t =
        U.cover (straightSimplex ![σ (stdSimplex.map i.predAbove t),
          straighten σ (stdSimplex.map i.predAbove t)]
            (stdSimplex.map (fun j => if j ≤ i.castSucc then (0 : Fin 2) else 1) t)) := by
  refine ⟨fun i => (straightenHomotopy U).toSimplicialObjectHomotopy.h i τ, ?_, fun i t => ?_⟩
  · have h1 : (straightenChainHomotopy U R).hom k (k + 1) =
      -∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) • (TopCat.freeModuleFunctor R).map
        ((straightenHomotopy U).toSimplicialObjectHomotopy.h i) :=
      (zero_add (SimplicialObject.Homotopy.ToChainHomotopy.hom
        ((straightenHomotopy U).toSimplicialObjectHomotopy.whiskerRight
          (TopCat.freeModuleFunctor R)) k (k + 1))).trans
            (SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ k)
    have h2 (X Y : ModuleCat R) (f : Fin (k + 1) → (X ⟶ Y)) (x : X) :
        (-∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • f i).hom x =
          -∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • (f i).hom x := by
      simp
    rw [h1]
    refine (h2 _ _ _ _).trans (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_))
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) Finsupp.mapDomain_single
  · let f : Fin (k + 2) → Fin (k + 1) := i.predAbove
    let a : Fin (k + 2) → Fin 2 := fun j => if j ≤ i.castSucc then 0 else 1
    have ha : (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{u} i.succ.castSucc)).toOrderHom =
        a := funext fun j =>
      if_congr (Fin.castSucc_lt_castSucc_iff.trans Fin.le_castSucc_iff.symm) rfl rfl
    have hρ := (exists_lift U (M.toSSetObjEquiv _ ((TopCat.toSSet.obj M).σ i τ))).choose_spec
    have h1 : M.toSSetObjEquiv _ ((straightenHomotopy U).toSimplicialObjectHomotopy.h i τ) =
        U.cover.comp (straightenTrack (exists_lift U (M.toSSetObjEquiv _
          ((TopCat.toSSet.obj M).σ i τ))).choose (SSet.stdSimplex.objEquiv
            (SSet.stdSimplex.objMk₁.{u} i.succ.castSucc)).toOrderHom) := rfl
    rw [h1, ha, ContinuousMap.comp_apply, straightenTrack_apply]
    exact cover_segment_eq U f (fun t => (hρ t).trans (h (stdSimplex.map f t)).symm) t
      (stdSimplex.map a t)

/-- The chain homotopy sends a point to the constant path at the point, with the sign that belongs
to a homotopy from the identity. -/
theorem straightenChainHomotopy_zero (x : M) : ((straightenChainHomotopy U R).hom 0 1).hom
    (Finsupp.single ((M.toSSetObjEquiv (.op ⦋0⦌)).symm (.const _ x)) 1) =
      -Finsupp.single ((M.toSSetObjEquiv (.op ⦋1⦌)).symm (.const _ x)) 1 := by
  obtain ⟨y, hy⟩ := U.surjective x
  obtain ⟨P, h1, h2⟩ := straightenChainHomotopy_single (k := 0) U R
    ((M.toSSetObjEquiv (.op ⦋0⦌)).symm (.const _ x)) (σ := .const _ y) fun _ => by
      simp [hy]
  have hc (m : ℕ) (t : stdSimplex ℝ (Fin (m + 1))) : straightSimplex (fun _ => y) t = y :=
    straightSimplex_eq one_pos (by rw [← Finset.sum_smul, stdSimplex.sum_eq_one])
  have h3 : P 0 = (M.toSSetObjEquiv (.op ⦋1⦌)).symm (.const _ x) :=
    (M.toSSetObjEquiv _).injective (ContinuousMap.ext fun t => by
      have h4 : straightSimplex
          ![y, straightSimplex (fun _ => y) (stdSimplex.map (Fin.predAbove 0) t)]
            (stdSimplex.map (fun j => if j ≤ Fin.castSucc 0 then (0 : Fin 2) else 1) t) = y := by
        rw [hc, show ![y, y] = fun _ => y from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
        exact hc 1 _
      rw [Equiv.apply_symm_apply]
      exact (h2 0 t).trans ((congrArg U.cover h4).trans hy))
  rw [h1, ← h3]
  exact congrArg Neg.neg ((Finset.sum_singleton _ _).trans (one_smul _ _))

/-- The straightening induces the identity on the homology. -/
theorem homologyMap_straightenChain (i : ℕ) :
    HomologicalComplex.homologyMap (straightenChain U R) i = 𝟙 _ :=
  ((straightenChainHomotopy U R).homologyMap_eq i).symm.trans
    (HomologicalComplex.homologyMap_id _ i)

end Published3.Hyperbolic
