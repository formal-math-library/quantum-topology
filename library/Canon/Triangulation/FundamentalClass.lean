/-
The fundamental class of an oriented triangulation.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Triangulation.Simplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# The fundamental class of an oriented triangulation

Every simplex of a triangulation `T` of a space `X` is a singular simplex of `X`, affine in the
increasing order of its vertices.  An orientation `o` of `T` in dimension `d` weights the
`d`-simplices by signs; the resulting integral singular `d`-chain `o.chain = ∑ sign Δ • Δ` is a
cycle, and its class `T.fundamentalClass o` in the singular homology group `H_d(X; ℤ)` is the
fundamental class.  For a triangulated closed oriented `d`-manifold this is its fundamental class.

Singular chains are those of Mathlib's chain complex of the singular simplicial set of `X`, with
coefficients in the `ℤ`-module `ℤ` (lifted to the universe of `X`); a chain is handled as a
morphism from the coefficient module to the module of chains.

## Main definitions

* `TriangulationB.Simplex.toSSet`: a simplex of the triangulation as a singular simplex.
* `TriangulationB.Orientation.chain`: the chain `∑ sign Δ • Δ` of an orientation.
* `TriangulationB.fundamentalClass`: the homology class of this chain.

## Main results

* `TriangulationB.Simplex.toSSet_δ`: the singular faces of a simplex of the triangulation are its
  faces in the triangulation.
* `TriangulationB.Orientation.chain_comp_d`: the chain of an orientation is a cycle.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The simplex `s` as a `d`-simplex of Mathlib's singular simplicial set of the space. -/
noncomputable def Simplex.toSSet (s : T.Simplex d) : (TopCat.toSSet.obj (TopCat.of X)) _⦋d⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋d⦌)).symm s.toSingular

/-- The integral singular `d`-chain `∑ sign Δ • Δ` of an oriented triangulation, the sum over the
`d`-simplices `Δ`, each taken as a singular simplex in its increasing vertex order. -/
noncomputable def Orientation.chain (o : T.Orientation d) :
    ModuleCat.of ℤ (ULift.{u} ℤ) ⟶
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).X d :=
  ∑ᶠ s : T.Simplex d,
    ((o.sign s : ℤˣ) : ℤ) • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex s.toSSet

/-- The vertices of the `i`-th face of a simplex are the vertices of the simplex other than the
`i`-th one, in the same order. -/
theorem Simplex.face_vertex (s : T.Simplex (d + 1)) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    (s.face i).vertex j = s.vertex (i.succAbove j) := by
  have h := Finset.orderEmbOfFin_unique (s := (s.face i).1) (s.face i).2.2
    (f := fun j => s.vertex (i.succAbove j))
    (fun x => Finset.mem_erase.2 ⟨fun h => Fin.succAbove_ne i x (s.vertex.injective h),
      Finset.orderEmbOfFin_mem _ _ _⟩)
    (fun a b hab => s.vertex.strictMono (Fin.strictMono_succAbove i hab))
  exact (congrFun h j).symm

/-- The `i`-th singular face of a simplex of a triangulation is its `i`-th face. -/
theorem Simplex.toSSet_δ (s : T.Simplex (d + 1)) (i : Fin (d + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i s.toSSet = (s.face i).toSSet := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋d⦌)).injective
  rw [Simplex.toSSet, Simplex.toSSet, Equiv.apply_symm_apply]
  ext x
  have h1 : (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋d⦌))
      ((TopCat.toSSet.obj (TopCat.of X)).δ i
        ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋d + 1⦌)).symm s.toSingular)) x =
      s.toSingular (stdSimplex.map (Fin.succAbove i) x) := rfl
  rw [h1]
  simp only [Simplex.toSingular, ContinuousMap.coe_mk]
  congr 2
  rw [stdSimplex.map_comp_apply]
  exact congrArg (fun f => (stdSimplex.map f x : Fin T.numVertices → ℝ))
    (funext fun j => (s.face_vertex i j).symm)

/-- The boundary of the fundamental chain of an oriented triangulation vanishes. -/
theorem Orientation.chain_comp_d (o : T.Orientation d) (j : ℕ) :
    o.chain ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
      (ModuleCat.of ℤ (ULift.{u} ℤ))).d d j = 0 := by
  classical
  by_cases hj : j + 1 = d
  · subst hj
    rw [Orientation.chain, finsum_eq_sum_of_fintype, Preadditive.sum_comp]
    have key : ∀ s : T.Simplex (j + 1),
        (((o.sign s : ℤˣ) : ℤ) • (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex s.toSSet) ≫
          ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
            (ModuleCat.of ℤ (ULift.{u} ℤ))).d (j + 1) j =
        ∑ t : T.Simplex j, (∑ i : Fin (j + 2),
          (if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((o.sign s : ℤˣ) : ℤ) else 0)) •
            (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
              (R := ModuleCat.of ℤ (ULift.{u} ℤ)) t.toSSet := by
      intro s
      rw [Preadditive.zsmul_comp]
      rw [SSet.ιChainComplex_d]
      simp_rw [Simplex.toSSet_δ, Finset.sum_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (s.face i)]
      · rw [if_pos (show s.1.erase (s.vertex i) = (s.face i).1 from rfl), smul_smul, mul_comm]
      · intro t _ ht
        rw [if_neg (fun h => ht (Subtype.ext h.symm)), zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun s _ => key s, Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Finset.sum_smul]
    have := o.boundary_eq_zero t.1 t.2.1
    rw [finsum_eq_sum_of_fintype] at this
    rw [this, zero_smul]
  · rw [HomologicalComplex.shape _ _ _ (by simpa using hj), Limits.comp_zero]

/-- The **fundamental class** `[X] ∈ H_d(X; ℤ)` of a space `X` with a triangulation `T` oriented
by `o` in dimension `d`: the singular homology class of the cycle `∑ sign Δ • Δ`, where `Δ` runs
over the `d`-simplices of `T`, each taken as the singular simplex that is affine in the increasing
order of its vertices, and `sign Δ = ±1` is the sign given to `Δ` by the orientation.  Singular
homology is that of Mathlib, with integer coefficients.

An orientation in this sense exists only when the boundaries of the `d`-simplices cancel, as on a
closed manifold, so the class is the absolute one.

See more: standard textbooks
Convention: integer coefficients; simplicial homology is read as the isomorphic singular homology; the class is that of a closed oriented triangulated manifold, so absolute, and is kept for every triangulated space and degree `d` as the class of the cycle that the signs give. -/
noncomputable def fundamentalClass (T : TriangulationB X) {d : ℕ} (o : T.Orientation d) :
    AlgebraicTopology.singularHomology ℤ d X :=
  (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).liftCycles
      o.chain _ rfl (o.chain_comp_d _) ≫
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
      (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyπ d).hom (ULift.up 1)

end TriangulationB
