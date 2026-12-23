import Canon.Lemmas.Links2.LocalCoefficients.Homotopy
import Canon.Published2.LocalCoefficients.Homotopy
import Canon.Published2.LocalCoefficients.Monodromy.Sanity
import Canon.Published2.Prism.Basic.Sanity
import Canon.Published2.SingularHomology.Prism.Sanity

/-!
# Tests for homotopies and singular chains with local coefficients

* The isomorphism of the pullbacks: its value, the constant homotopy, and a homotopy from a map to
  itself whose isomorphism is not the identity.
* The homotopy formula: the prism operator is a chain homotopy from the map which `f` induces to the
  map at the end of the homotopy, so that the two agree on homology.
* The prism operator sends a point with a coefficient to its track with the same coefficient.
* With constant coefficients the prism operator is the usual one.
-/

namespace Published2.LocalCoefficients.HomotopyTests

open CategoryTheory Opposite

universe u u' v w

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type u'}
  [TopologicalSpace Y] {f g : C(X, Y)}

/-- The isomorphism of the pullbacks is the transport along the tracks. -/
theorem homotopyIso_hom_app (F : f.Homotopy g) (L : LocalSystem.{u', v, w} R Y) (x : X) :
    (homotopyIso F L).hom.app ⟨x⟩ = L.map (FundamentalGroupoid.fromPath (.mk (F.evalAt x))) :=
  rfl

/-- The constant homotopy gives the identity. -/
theorem homotopyIso_refl (f : C(X, Y)) (L : LocalSystem.{u', v, w} R Y) :
    homotopyIso (.refl f) L = Iso.refl _ :=
  Iso.ext (NatTrans.ext (funext fun x => L.map_id ⟨f x.as⟩))

/-- A loop, as a homotopy from a constant map to itself, acts on the fibre by the monodromy. -/
theorem homotopyIso_loop (L : LocalSystem.{u', v, w} R Y) {y : Y} (γ : Path y y)
    (a : L.obj ⟨y⟩) : (homotopyIso (γ.toHomotopyConst (Y := Unit)) L).hom.app ⟨()⟩ a =
      monodromy L y (FundamentalGroup.fromPath (.mk γ)) a :=
  rfl

open scoped Classical in
/-- The map at the end of a homotopy on a single simplex. -/
theorem mapEnd_single (F : f.Homotopy g) (L : LocalSystem.{u', v, w} R Y) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : (pullback f L).obj ⟨σ (stdSimplex.vertex 0)⟩) :
    mapEnd F L n (DFinsupp.single σ a) = DFinsupp.single (g.comp σ)
      (L.map (FundamentalGroupoid.fromPath (.mk (F.evalAt (σ (stdSimplex.vertex 0))))) a) :=
  map_single g _ σ a

open scoped Classical in
/-- The boundary of the prism over a simplex, as an alternating sum of alternating sums. -/
theorem boundary_prismOperator_single (L : LocalSystem.{u', v, w} R Y) (K : C(unitInterval × X, Y))
    {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : L.obj ⟨K (0, σ (stdSimplex.vertex 0))⟩) :
    boundary L n (prismOperator (endsHomotopy K) L n (DFinsupp.single σ a)) =
      Prism.operator (PrismTests.boundary fun u =>
        modelSingle L (K.comp ((ContinuousMap.id unitInterval).prodMap σ)) (0, stdSimplex.vertex 0)
          (SingularHomology.prismSimplex u) a) (fun k => (0, k)) (fun k => (1, k)) := by
  refine (congrArg (boundary L n) (prismOperator_single L K σ a)).trans ?_
  rw [Prism.operator, map_sum]
  refine Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans (congrArg _ ?_)
  refine (boundary_modelSingle L _ (0, stdSimplex.vertex 0) _ _).trans
    (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  exact congrArg (fun θ => modelSingle L (K.comp ((ContinuousMap.id unitInterval).prodMap σ))
    (0, stdSimplex.vertex 0) θ a) (SingularHomology.prismSimplex_comp _ j.succAbove)

/-- **The homotopy formula** `∂P + P∂ = (map at the end) - f_*` in positive degrees. -/
theorem boundary_prismOperator (F : f.Homotopy g) (L : LocalSystem.{u', v, w} R Y) (n : ℕ)
    (c : Chain (pullback f L) (n + 1)) :
    boundary L (n + 1) (prismOperator F L (n + 1) c) +
        prismOperator F L n (boundary (pullback f L) n c) =
      mapEnd F L (n + 1) c - map f (𝟙 (pullback f L)) (n + 1) c := by
  classical
  obtain ⟨K, h0, h1⟩ := F
  obtain rfl : K.curry 0 = f := ContinuousMap.ext h0
  obtain rfl : K.curry 1 = g := ContinuousMap.ext h1
  refine LinearMap.congr_fun (f := boundary L (n + 1) ∘ₗ prismOperator (endsHomotopy K) L (n + 1) +
    prismOperator (endsHomotopy K) L n ∘ₗ boundary (pullback (K.curry 0) L) n)
    (g := mapEnd (endsHomotopy K) L (n + 1) - map (K.curry 0) (𝟙 _) (n + 1))
    (DFinsupp.lhom_ext fun σ a => ?_) c
  have h : prismOperator (endsHomotopy K) L n
      (boundary (pullback (K.curry 0) L) n (DFinsupp.single σ a)) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • Prism.operator (fun u => modelSingle L
        (K.comp ((ContinuousMap.id unitInterval).prodMap σ)) (0, stdSimplex.vertex 0)
          (SingularHomology.prismSimplex u) a)
        (fun k => (0, j.succAbove k)) (fun k => (1, j.succAbove k)) := by
    refine (congrArg (prismOperator (endsHomotopy K) L n) (boundary_single _ σ a)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_zsmul _ _ _).trans
      (congrArg _ (prismOperator_face L K σ a j))
  refine (congrArg₂ (· + ·) (boundary_prismOperator_single L K σ a) h).trans ?_
  rw [PrismTests.operator_boundary]
  exact (sub_add_cancel _ _).trans
    (congrArg₂ (· - ·) (modelSingle_top L K σ a) (modelSingle_bottom L K σ a))

/-- The homotopy formula `∂P = (map at the end) - f_*` in degree zero. -/
theorem boundary_prismOperator_zero (F : f.Homotopy g) (L : LocalSystem.{u', v, w} R Y)
    (c : Chain (pullback f L) 0) :
    boundary L 0 (prismOperator F L 0 c) = mapEnd F L 0 c - map f (𝟙 (pullback f L)) 0 c := by
  classical
  obtain ⟨K, h0, h1⟩ := F
  obtain rfl : K.curry 0 = f := ContinuousMap.ext h0
  obtain rfl : K.curry 1 = g := ContinuousMap.ext h1
  refine LinearMap.congr_fun (f := boundary L 0 ∘ₗ prismOperator (endsHomotopy K) L 0)
    (g := mapEnd (endsHomotopy K) L 0 - map (K.curry 0) (𝟙 _) 0)
    (DFinsupp.lhom_ext fun σ a => ?_) c
  refine (boundary_prismOperator_single L K σ a).trans (.trans ?_
    (congrArg₂ (· - ·) (modelSingle_top L K σ a) (modelSingle_bottom L K σ a)))
  have h (s : Fin 2) : (fun k : Fin 1 => (s, k)) = ![(s, 0)] :=
    funext fun k => by rw [Subsingleton.elim k 0]; rfl
  rw [h, h, PrismTests.operator_boundary_point]

/-- **Homotopy invariance**: on a cycle, the map at the end of the homotopy and the map which `f`
induces differ by a boundary. -/
theorem exists_boundary_eq (F : f.Homotopy g) (L : LocalSystem.{u', v, w} R Y) {n : ℕ}
    {c : Chain (pullback f L) n} (hc : c ∈ cycles (pullback f L) n) :
    ∃ b, boundary L n b = mapEnd F L n c - map f (𝟙 (pullback f L)) n c := by
  refine ⟨prismOperator F L n c, ?_⟩
  cases n with
  | zero => exact boundary_prismOperator_zero F L c
  | succ n => rw [← boundary_prismOperator, LinearMap.mem_ker.1 hc, map_zero, add_zero]

/-- Over a point, the two triangles of the prism over an edge have the same image and opposite
signs, so that the prism operator on `1`-chains is zero. -/
theorem prismOperator_unit (L : LocalSystem.{0, v, w} R Unit) :
    prismOperator (.refl (.id Unit)) L 1 = 0 := by
  classical
  let K : C(unitInterval × Unit, Unit) := ⟨Prod.snd, continuous_snd⟩
  refine @DFinsupp.lhom_ext _ R _ _ _ _ _ _ _ (fun _ _ => Classical.propDecidable _) _ _
    fun σ a => (prismOperator_single L K σ a).trans ?_
  let θ (i : Fin 2) : C(stdSimplex ℝ (Fin 3), unitInterval × stdSimplex ℝ (Fin 2)) :=
    SingularHomology.prismSimplex (Prism.vertices (fun k => (0, k)) (fun k => (1, k)) i)
  let Q := K.comp ((ContinuousMap.id unitInterval).prodMap σ)
  have h (i : Fin 2) : modelTransport L Q (0, stdSimplex.vertex 0) (θ i (stdSimplex.vertex 0)) a =
      a :=
    (LinearMap.congr_fun (modelTransport_of_eq L Q
      (SingularHomology.prismSimplex_vertices_vertex_zero i).symm rfl) a).trans
      (congrArg (fun f => f.hom a) (L.map_id ⟨()⟩))
  have h' : modelSingle L Q (0, stdSimplex.vertex 0) (θ 0) a =
      modelSingle L Q (0, stdSimplex.vertex 0) (θ 1) a :=
    (modelSingle_apply L Q _ (θ 0) a).trans ((congrArg _ ((h 0).trans (h 1).symm)).trans
      (modelSingle_apply L Q _ (θ 1) a).symm)
  rw [Prism.operator, Fin.sum_univ_two]
  refine (congrArg (fun b => (-1 : ℤ) ^ (0 : ℕ) • b + (-1 : ℤ) ^ (1 : ℕ) •
    modelSingle L Q (0, stdSimplex.vertex 0) (θ 1) a) h').trans ?_
  simp

open scoped Classical Simplicial in
/-- With constant coefficients the prism operator is the usual one. -/
theorem prismOperator_constant {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : R)
    (τ : C(stdSimplex ℝ (Fin (n + 2)), Y)) :
    (prismOperator F (constant Y (ModuleCat.of R R)) n
      (DFinsupp.single σ (a : (pullback f (constant Y (ModuleCat.of R R))).obj
        ⟨σ (stdSimplex.vertex 0)⟩)) τ : R) =
      SingularHomology.PrismSanity.prism R F n
        (Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) a)
        (((TopCat.of Y).toSSetObjEquiv (op ⦋n + 1⦌)).symm τ) := by
  obtain ⟨K, h0, h1⟩ := F
  obtain rfl : K.curry 0 = f := ContinuousMap.ext h0
  obtain rfl : K.curry 1 = g := ContinuousMap.ext h1
  rw [SingularHomology.PrismSanity.prism_single, Finsupp.finsetSum_apply]
  refine (congrArg (fun c : Chain (constant Y (ModuleCat.of R R)) (n + 1) => c τ)
    (prismOperator_single (constant Y (ModuleCat.of R R)) K σ a)).trans ?_
  refine (DFinsupp.finsetSum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [SingularHomology.PrismSanity.simplicialHomotopy_h, Finsupp.single_apply,
    Equiv.apply_eq_iff_eq, Equiv.apply_symm_apply, DFinsupp.smul_apply]
  split_ifs with h
  · subst h
    refine (congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (DFinsupp.single_eq_same
      (β := fun τ => (constant Y (ModuleCat.of R R)).obj ⟨τ (stdSimplex.vertex 0)⟩)
      (b := a))).trans ?_
    change (-1 : ℤ) ^ (i : ℕ) • a = _
    simp
  · exact (congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (DFinsupp.single_eq_of_ne (Ne.symm h))).trans
      (smul_zero _)

end Published2.LocalCoefficients.HomotopyTests
