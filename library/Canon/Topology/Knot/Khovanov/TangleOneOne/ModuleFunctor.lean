/-
The functor `F_M` on the cobordisms with one interval.
-/
import Canon.Topology.Knot.Khovanov.TangleOneOne.Basic
import Canon.Topology.Knot.Khovanov.TangleOneOne.IntervalCobordism
import Canon.Lemmas.BarNatan.IntervalMatrix
import Mathlib.LinearAlgebra.Pi

/-!
# The functor `F_M : M1 ⥤ A-mod`

Let `R = ℤ[c]`, `A = R[X]/(X²)` with the deformed comultiplication and counit, and `M` a graded
`A`-module.  The functor `F_M` sends `n` circles and one interval to `A^{⊗n} ⊗ M`, here written in
the basis of pure tensors of `1` and `X` in the factors of the circles.

## Main definitions

* `Khovanov.GradedAModule.statesModule`: the graded module of states with values in `M`.
* `Khovanov.GradedAModule.intervalFunctor`: the functor `F_M`.
-/

noncomputable section

open CategoryTheory BarNatan

universe u

namespace Khovanov.GradedAModule

/-- The graded `A`-module `A^{⊗n} ⊗ M` of `n` circles and an interval, in the basis of the states:
the vector with value `m` at the state `S` stands for the tensor of `X` on the circles in `S`, of
`1` on the others and of `m`, and has degree `n - 2|S|` more than `m`. `A` acts on the values. -/
def statesModule (M : GradedAModule.{u}) (O : Smoothing 2) : GradedAModule.{u} where
  carrier := Finset O.Loop → M.carrier
  grading j := Submodule.pi Set.univ fun S => M.grading (j - O.loopDegree S)
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have hM := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
    refine ⟨iSupIndep_def.2 fun j => Submodule.disjoint_def.2 fun v hv hv' => funext fun S => ?_,
      ?_⟩
    · refine Submodule.disjoint_def.1 (iSupIndep_def.1 hM.1 (j - O.loopDegree S)) _
        (hv S (Set.mem_univ _)) ?_
      have hle : (⨆ (i) (_ : i ≠ j),
          Submodule.pi Set.univ fun S => M.grading (i - O.loopDegree S)) ≤
          (⨆ (k) (_ : k ≠ j - O.loopDegree S), M.grading k).comap
            (LinearMap.proj S : (Finset O.Loop → M.carrier) →ₗ[ℤ] M.carrier) :=
        iSup₂_le fun i hi w hw =>
          (le_iSup₂_of_le (f := fun k (_ : k ≠ j - O.loopDegree S) => M.grading k)
            (i - O.loopDegree S) (by omega) le_rfl) (hw S (Set.mem_univ _))
      exact hle hv'
    · rw [Submodule.eq_top_iff']
      intro v
      rw [← Finset.univ_sum_single v]
      refine Submodule.sum_mem _ fun S _ => ?_
      refine Submodule.iSup_induction _ (motive := fun y => (Pi.single S y : Finset O.Loop → M.carrier) ∈
        ⨆ j, Submodule.pi Set.univ fun S => M.grading (j - O.loopDegree S))
        (hM.2 ▸ Submodule.mem_top : v S ∈ ⨆ k, M.grading k) (fun k y hy => ?_) ?_ ?_
      · refine Submodule.mem_iSup_of_mem (k + O.loopDegree S) fun T _ => ?_
        by_cases h : T = S
        · subst h
          rw [Pi.single_eq_same]
          change y ∈ M.grading (k + O.loopDegree T - O.loopDegree T)
          rw [add_sub_cancel_right]
          exact hy
        · rw [Pi.single_eq_of_ne h]
          exact zero_mem _
      · rw [Pi.single_zero]
        exact zero_mem _
      · intro y y' hy hy'
        rw [Pi.single_add]
        exact add_mem hy hy'
  gradedSMul := ⟨fun i j r v hr hv S hS => by
    have h := M.gradedSMul.smul_mem hr (hv S hS)
    rw [vadd_eq_add] at h ⊢
    rwa [← add_sub_assoc] at h⟩
  eps_smul_mem := fun j v hv S hS => by
    have h := M.eps_smul_mem (hv S hS)
    rwa [show j - O.loopDegree S - 2 = j - 2 - O.loopDegree S by ring] at h

variable (M : GradedAModule.{u})

/-- The `A`-linear map of a surface: the matrix of its coefficients. -/
def surfaceMap {O O' : Smoothing 2} (C : BarNatan.Cobordism O O') :
    (Finset O.Loop → M.carrier) →ₗ[DualNumber GroundRing] (Finset O'.Loop → M.carrier) :=
  LinearMap.pi fun S' => ∑ S : Finset O.Loop,
    C.intervalEntry GroundRing.c S S' •
      (LinearMap.proj S : (Finset O.Loop → M.carrier) →ₗ[DualNumber GroundRing] M.carrier)

theorem surfaceMap_apply {O O' : Smoothing 2} (C : BarNatan.Cobordism O O')
    (v : Finset O.Loop → M.carrier) (S' : Finset O'.Loop) :
    M.surfaceMap C v S' = ∑ S, C.intervalEntry GroundRing.c S S' • v S := by
  simp [surfaceMap]

theorem surfaceMap_id (O : Smoothing 2) : M.surfaceMap (BarNatan.Cobordism.id O) = LinearMap.id :=
  LinearMap.ext fun v => funext fun S' => by
    simp [surfaceMap_apply, BarNatan.Cobordism.intervalEntry_id, ite_smul]

theorem surfaceMap_comp {O O' O'' : Smoothing 2} (C : BarNatan.Cobordism O O')
    (C' : BarNatan.Cobordism O' O'') :
    M.surfaceMap (C.comp C') = M.surfaceMap C' ∘ₗ M.surfaceMap C :=
  LinearMap.ext fun v => funext fun S'' => by
    simp only [surfaceMap_apply, LinearMap.comp_apply, BarNatan.Cobordism.intervalEntry_comp,
      Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun S _ => by rw [mul_comm]

/-- A surface raises the degrees by the degree of its closure. -/
theorem surfaceMap_mem {O O' : Smoothing 2} (C : BarNatan.Cobordism O O') {j : ℤ}
    {v : Finset O.Loop → M.carrier} (hv : v ∈ (M.statesModule O).grading j) :
    M.surfaceMap C v ∈ (M.statesModule O').grading (C.closeInterval.deg + j) := by
  intro S' _
  rw [surfaceMap_apply]
  refine sum_mem fun S _ => ?_
  have hc : GroundRing.c ∈ GroundRing.grading 2 :=
    MvPolynomial.isWeightedHomogeneous_X ℤ (fun _ : Unit => (2 : ℤ)) ()
  have h1 := BarNatan.Cobordism.deformedEntry_mem_grading GroundRing.c GroundRing.grading hc
    C.closeInterval (Smoothing.plainState S) (Smoothing.plainState S')
  have h2 := BarNatan.Cobordism.deformedEntry_mem_grading GroundRing.c GroundRing.grading hc
    C.closeInterval (Smoothing.plainState S) (Smoothing.markedState S')
  rw [BarNatan.Cobordism.stateDegree_plainState] at h1 h2
  rw [BarNatan.Cobordism.stateDegree_plainState] at h1
  rw [BarNatan.Cobordism.stateDegree_markedState] at h2
  have m1 := M.gradedSMul.smul_mem h1 (hv S (Set.mem_univ _))
  have m2 := M.gradedSMul.smul_mem h2 (M.eps_smul_mem (hv S (Set.mem_univ _)))
  rw [vadd_eq_add] at m1 m2
  have hinl : ∀ (r : GroundRing) (y : M.carrier),
      (TrivSqZeroExt.inl r : DualNumber GroundRing) • y = r • y := fun r y =>
    IsScalarTower.algebraMap_smul (DualNumber GroundRing) r y
  have hinr : ∀ (r : GroundRing) (y : M.carrier),
      (TrivSqZeroExt.inr r : DualNumber GroundRing) • y =
        r • ((DualNumber.eps : DualNumber GroundRing) • y) := fun r y => by
    rw [← smul_assoc]
    congr 1
    rw [DualNumber.eps, ← TrivSqZeroExt.inr_smul, smul_eq_mul, mul_one]
  unfold BarNatan.Cobordism.intervalEntry
  rw [add_smul, hinl, hinr]
  refine add_mem ?_ ?_
  · convert m1 using 2
    ring
  · convert m2 using 2
    ring

/-- The morphism of `A-mod` of a surface. -/
def surfaceHom {O O' : Smoothing 2} (C : BarNatan.Cobordism O O') :
    AllDegrees.mk (M.statesModule O) ⟶ AllDegrees.mk (M.statesModule O') :=
  ⟨(M.surfaceMap C).restrictScalars GroundRing, AddSubgroup.subset_closure
    ⟨C.closeInterval.deg, ⟨⟨(M.surfaceMap C).restrictScalars GroundRing,
      fun _ _ hv => M.surfaceMap_mem C hv⟩, fun v => (M.surfaceMap C).map_smul _ v⟩, rfl⟩⟩

/-- **The functor `F_M : M1 ⥤ A-mod`** of a graded `A`-module `M`.

`n` circles and one interval go to `A^{⊗n} ⊗ M` with `A` acting on the factor `M`, in the basis of
pure tensors: the `M`-valued functions of the states, a state being the set of circles that carry
`X`. A surface goes to a matrix of elements of `A` acting on `M`, the product over its components
of the following factors. A circle is marked when it carries `X` at the bottom or `1` at the top;
a component of genus `g` with `m` marks and `b` outgoing circles has the factor `f(g, m, b)`,
which is `2^g` if `g + m = 1`, `(b - 1) c` if `g + m = 0` and `0` otherwise; the component of the
interval has the factor `f(g, m + 1, b + 1) + f(g, m, b + 1) X`.

So `T1`, `T2` and the six elementary surfaces of circles go to `Δ_M`, `m_M`, `m`, `Δ`, `ι`, `ε`,
the transposition and the identity, and disjoint unions to tensor products; since every surface
is a composite of building blocks, the functor is the one that these values determine.

See more: standard textbooks
Convention: `A^{⊗n} ⊗ M` is written in the basis of pure tensors of `1` and `X` over `M`, without an order of the circles; the degree of `1` is `1` and that of `X` is `-1`, as in the grading of `A`; the functor is given in closed form by its matrices in this basis, which are those of `Δ_M`, `m_M` and the values of `F` on the elementary surfaces, multiply under disjoint union and compose, so that they are the ones these values determine. -/
def intervalFunctor : IntervalCob ⥤ AllDegrees.{u} where
  obj α := ⟨M.statesModule α.smoothing⟩
  map f := M.surfaceHom (IntervalCob.surface f)
  map_id α := Subtype.ext (congrArg (LinearMap.restrictScalars GroundRing)
    (M.surfaceMap_id α.smoothing))
  map_comp f g := Subtype.ext (congrArg (LinearMap.restrictScalars GroundRing)
    (M.surfaceMap_comp (IntervalCob.surface f) (IntervalCob.surface g)))

end Khovanov.GradedAModule
