import Canon.Other.Proofs.Lemmas.Topology.ConeCells
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere

/-!
# The chains of the cells of the cone of a wedge of spheres

The chain of a cell is its characteristic map pushed from the chain of the cube. Its boundary is
the chain of the attaching loop subtracted from the constant chain, and in the collapse to a cell
it is the chain of the identity loop for that cell and null away from the centre for the others.
The chains of loops are cycles, and above its dimension the cycles of a sphere bound.

## Main statements

* `Canon.MappingCone.singularBoundary_cellChain`: the boundary of the chain of a cell.
* `Canon.MappingCone.pushChain_cellCollapse_cellChain`,
  `Canon.MappingCone.isNullAway_cellCollapse_cellChain`: the local degrees of a cell.
* `Canon.CubeLoop.singularBoundary_pushChain_extend`: the chain of a loop is a cycle.
* `Canon.CubeLoop.exists_boundary_eq_of_sphereWedge`: cycles above the dimension of a sphere bound.
-/

noncomputable section

open Set Module
open scoped unitInterval Topology.Homotopy

namespace Canon

open LinkHomology

namespace CubeLoop

variable {N : ℕ} {X : Type} [TopologicalSpace X] {x : X}

/-- The facets of the cube in the boundary of the unit cube. -/
theorem toUnitCube_facetMap_mem_boundary (i : Fin (N + 1)) {ε : ℝ} (hε : ε = 0 ∨ ε = 1)
    (y : Fin N → ℝ) : toUnitCube (N + 1) (facetMap N i ε y) ∈ Cube.boundary (Fin (N + 1)) := by
  refine ⟨i, hε.imp (fun h => ?_) fun h => ?_⟩ <;>
    refine Subtype.ext ?_ <;>
    show (projIcc (0 : ℝ) 1 zero_le_one (facetMap N i ε y i) : ℝ) = _ <;>
    rw [facetMap_apply_same, h] <;> norm_num

/-- The chain of a loop is a cycle. -/
theorem singularBoundary_pushChain_extend (f : Ω^ (Fin (N + 1)) X x) :
    singularBoundary X N (pushChain (extend f) (N + 1) (cubeChain (N + 1))) = 0 := by
  rw [← pushChain_singularBoundary, singularBoundary_cubeChain]
  simp only [map_sum, map_zsmul, map_sub, ← pushChain_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : ∀ {ε : ℝ}, (ε = 0 ∨ ε = 1) → (extend f).comp
    (facetMap N i ε) = ContinuousMap.const _ x :=
    fun hε => ContinuousMap.ext fun y => f.2 _ (toUnitCube_facetMap_mem_boundary i hε y)
  rw [h (.inr rfl), h (.inl rfl), sub_self, zsmul_zero]

/-- Above the dimension of the sphere with collapsed cube its cycles bound. -/
theorem exists_boundary_eq_of_sphereWedge {k : ℕ} (hk : N < k + 1)
    {z : singularChains (SphereWedge N Unit) (k + 1)}
    (hz : singularBoundary (SphereWedge N Unit) k z = 0) :
    ∃ w, singularBoundary (SphereWedge N Unit) (k + 1) w = z := by
  let e := sphereWedgeHomeomorphSphere N
  let f : C(SphereWedge N Unit, Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :=
    ⟨e, e.continuous⟩
  let b : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1, SphereWedge N Unit) :=
    ⟨e.symm, e.symm.continuous⟩
  have hbf : b.comp f = ContinuousMap.id _ := ContinuousMap.ext e.symm_apply_apply
  have := (reducedHomology_sphere N (EuclideanSpace ℝ (Fin (N + 1))) finrank_euclideanSpace_fin).2
    (k + 1) (Nat.ne_of_gt hk)
  have hz' : singularBoundary _ k (pushChain f (k + 1) z) = 0 := by
    rw [← pushChain_singularBoundary, hz, map_zero]
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 (Subsingleton.elim
    (reducedClass (⟨pushChain f (k + 1) z, hz'⟩ : reducedCycles _ (k + 1))) 0)
  refine ⟨pushChain b (k + 2) w, ?_⟩
  rw [← pushChain_singularBoundary]
  refine (congrArg (pushChain b (k + 1)) hw).trans ?_
  show pushChain b (k + 1) (pushChain f (k + 1) z) = z
  rw [← pushChain_comp, hbf, pushChain_id]

end CubeLoop

namespace MappingCone

open CubeLoop

variable {p : ℕ} {R X : Type} [TopologicalSpace X] {g : C(SphereWedge p R, X)} {x₀ : X}

/-- The chain of a cell. -/
def cellChain (g : C(SphereWedge p R, X)) (x₀ : X) (r : R) :
    singularChains (MappingCone g SphereWedge.base x₀) (p + 1) :=
  pushChain ((cell g x₀ r).comp (toUnitCube (p + 1))) (p + 1) (cubeChain (p + 1))

/-- The chain along which a cell is attached: the constant chain less that of the loop. -/
def attachChain (g : C(SphereWedge p R, X)) (x₀ : X) (r : R) : singularChains X p :=
  pushChain (ContinuousMap.const _ x₀) p (cubeChain p) -
    pushChain ((g.comp ⟨SphereWedge.mk r, SphereWedge.continuous_mk r⟩).comp (toUnitCube p)) p
      (cubeChain p)

/-- The boundary of the chain of a cell is its attaching chain in the target. -/
theorem singularBoundary_cellChain (r : R) :
    singularBoundary _ p (cellChain g x₀ r) =
      pushChain (ofTarget g SphereWedge.base x₀) p (attachChain g x₀ r) := by
  rw [cellChain, ← pushChain_singularBoundary, singularBoundary_cubeChain, attachChain]
  simp only [map_sum, map_zsmul, map_sub, ← pushChain_comp]
  have hside : ∀ (i : Fin (p + 1)) {ε : ℝ}, (ε = 0 ∨ ε = 1) → (i = 0 → ε = 1) →
      ((cell g x₀ r).comp (toUnitCube (p + 1))).comp (facetMap p i ε) =
        (ofTarget g SphereWedge.base x₀).comp (ContinuousMap.const _ x₀) := fun i ε hε hi =>
    ContinuousMap.ext fun y => cell_eq_base r <| by
      cases i using Fin.cases with
      | zero =>
        refine .inl (projIcc_of_right_le zero_le_one ?_)
        rw [facetMap_apply_same, hi rfl]
      | succ k =>
        refine .inr ⟨k, hε.imp (fun h => ?_) fun h => ?_⟩
        · exact projIcc_of_le_left zero_le_one (by rw [facetMap_apply_same, h])
        · exact projIcc_of_right_le zero_le_one (by rw [facetMap_apply_same, h])
  rw [Finset.sum_eq_single_of_mem (0 : Fin (p + 1)) (Finset.mem_univ _) fun i _ hi => by
    rw [hside i (.inr rfl) (fun _ => rfl), hside i (.inl rfl) (fun h => absurd h hi), sub_self,
      zsmul_zero]]
  rw [Fin.val_zero, pow_zero, one_smul, hside 0 (.inr rfl) fun _ => rfl]
  refine congrArg₂ (· - ·) rfl (congrArg
    (fun F : C(Fin p → ℝ, MappingCone g SphereWedge.base x₀) => pushChain F p (cubeChain p)) ?_)
  refine ContinuousMap.ext fun y => ?_
  have h : toUnitCube (p + 1) (facetMap p 0 0 y) = Fin.cons 0 (toUnitCube p y) := by
    refine funext fun i => ?_
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact projIcc_of_le_left zero_le_one (by rw [facetMap_apply_same])
    | succ k =>
      rw [Fin.cons_succ]
      exact congrArg (projIcc (0 : ℝ) 1 zero_le_one)
        (show facetMap p 0 0 y k.succ = y k by simp [facetMap, Fin.insertNth_zero'])
  exact (congrArg (cell g x₀ r) h).trans (cell_cons_zero r _)

/-- In its own collapse the chain of a cell is that of the identity loop. -/
theorem pushChain_cellCollapse_cellChain (r : R) :
    pushChain (cellCollapse g x₀ r) (p + 1) (cellChain g x₀ r) =
      loopChain (identityLoop (p + 1)) := by
  rw [cellChain, ← pushChain_comp]
  rw [show (cellCollapse g x₀ r).comp ((cell g x₀ r).comp (toUnitCube (p + 1))) =
    extend (identityLoop (p + 1)) from ContinuousMap.ext fun (y : Fin (p + 1) → ℝ) =>
      cellCollapse_cell_self (g := g) (x₀ := x₀) r (toUnitCube (p + 1) y)]
  rfl

/-- In the collapse to another cell the chain of a cell is null away from the centre. -/
theorem isNullAway_cellCollapse_cellChain {r s : R} (hs : s ≠ r) :
    IsNullAway {centre (p + 1)} (pushChain (cellCollapse g x₀ r) (p + 1) (cellChain g x₀ s)) := by
  rw [cellChain, ← pushChain_comp]
  refine isNullAway_of_mem (pushChain_mem _ (fun y => ?_) _)
  show cellCollapse g x₀ r (cell g x₀ s (toUnitCube (p + 1) y)) ∉ ({centre (p + 1)} : Set _)
  rw [cellCollapse_cell_of_ne hs]
  exact base_ne_centre _

/-- The chains of the target are null away from the centre in every collapse. -/
theorem isNullAway_cellCollapse_target (r : R) {n : ℕ} (c : singularChains X n) :
    IsNullAway {centre (p + 1)} (pushChain (cellCollapse g x₀ r) n
      (pushChain (ofTarget g SphereWedge.base x₀) n c)) := by
  rw [← pushChain_comp]
  exact isNullAway_of_mem (pushChain_mem _ (fun _ => base_ne_centre _) _)

/-- The collapse of the chain of a loop of the cone is the chain of the collapsed loop. -/
theorem pushChain_cellCollapse_extend (r : R)
    (l : Ω^ (Fin (p + 1)) (MappingCone g SphereWedge.base x₀) (ofTarget g SphereWedge.base x₀ x₀)) :
    pushChain (cellCollapse g x₀ r) (p + 1) (pushChain (extend l) (p + 1) (cubeChain (p + 1))) =
      loopChain (cellCollapseLoop g x₀ r l) :=
  (pushChain_comp _ _ _).symm

end MappingCone

end Canon

end
