import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterOrder
import Canon.Other.Proofs.Lemmas.StateSum.DouglasReutter
import Canon.Other.Proofs.QuantumInvariant.StateSum.DouglasReutter
import Mathlib.GroupTheory.Perm.Sign

/-!
# Proof of the agreement of the Douglas–Reutter and the Crane–Yetter state sums
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u t

open StateSum in
/-- The state sum of the unfolded 2-category is the Crane–Yetter–Kauffman invariant, in the given
order of the vertices and for every skeleton.

Route: the source's direct comparison of the two state sums: `tenJPos_eq_fifteenJPos` and `tenJNeg_eq_fifteenJNeg` turn the 10j symbols into the networks, `tenJAction_eq_sum` expands the copairings through the simple objects, and `craneYetterSum_eq_of_isCompleteSimpleFamily` changes the skeleton. The detour through the Cui invariant is not used. -/
theorem ribbonDouglasReutterStateSum_eq (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]
    [NeZero (sphericalDim k C)] {V : Type t} [DecidableEq V]
    [Fintype V] (M : OrientedCombinatorialFourManifold V) (ι : Type u) [Fintype ι]
    [DecidableEq ι] (J : ι → C)
    (hJ : IsCompleteSimpleFamily k (C := C) J) :
    ribbonDouglasReutterStateSum k (C := C) J hJ M = craneYetterInvariant k C M := by
  classical
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have hN : familyDimension k J ≠ 0 := by
    rw [hJ.familyDimension_eq (isCompleteSimpleFamily_rep k)]
    convert sphericalDim_ne_zero (k := k) (C := C) using 1
    simp only [familyDimension, sphericalDim]
  unfold ribbonDouglasReutterStateSum craneYetterInvariant
  rw [douglasReutterSum_eq_craneYetterSum hJ hN fun _ _ _ => Module.finBasis k _]
  convert! craneYetterSum_eq_of_isCompleteSimpleFamily hJ (isCompleteSimpleFamily_rep k) _ _

/-- The state sum of the unfolded 2-category is the Crane–Yetter–Kauffman invariant, and it
depends neither on the skeleton nor on the order of the vertices.

Route: the equality is `ribbonDouglasReutterStateSum_eq`, the direct comparison of the two state sums, which also gives the independence of the skeleton. For the order of the vertices the source's piecewise-linear invariance, proved there by bistellar moves, is replaced by `craneYetterInvariant_eq_of_order`, the invariance under exchanges of adjacent vertices. -/
theorem ribbonDouglasReutterStateSum_eq_craneYetterInvariant_proved (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] {V : Type t} [DecidableEq V]
    [Fintype V] (M : OrientedCombinatorialFourManifold V) (ι : Type u) [Fintype ι]
    [DecidableEq ι] (J : letI := deloopingTwoCategory C; ι → (() ⟶ ()))
    (hJ : IsCompleteSimpleFamily k (C := C) J) :
    haveI : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
    ribbonDouglasReutterStateSum k J hJ M = craneYetterInvariant k C M ∧
      (∀ (ι' : Type u) [Fintype ι'] [DecidableEq ι']
        (J' : letI := deloopingTwoCategory C; ι' → (() ⟶ ()))
        (hJ' : IsCompleteSimpleFamily k (C := C) J'),
          ribbonDouglasReutterStateSum k J' hJ' M = ribbonDouglasReutterStateSum k J hJ M) ∧
      ∀ M' : OrientedCombinatorialFourManifold V, M'.faces = M.faces →
        (∀ (x : M.Simplex 4) (y : M'.Simplex 4) (e : Equiv.Perm (Fin 5)),
          (∀ i, y.1 i = x.1 (e i)) → M'.sign y = M.sign x * Equiv.Perm.sign e) →
        ribbonDouglasReutterStateSum k J hJ M' = ribbonDouglasReutterStateSum k J hJ M := by
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
  have h := ribbonDouglasReutterStateSum_eq k C M ι J hJ
  refine ⟨h, fun ι' _ _ J' hJ' => ?_, fun M' hfaces hsign => ?_⟩
  · rw [h, ribbonDouglasReutterStateSum_eq k C M ι' J' hJ']
  · rw [h, ribbonDouglasReutterStateSum_eq k C M' ι J hJ,
      craneYetterInvariant_eq_of_order k C M M' hfaces hsign]

end Canon
