/-
Tests for the delta-grading on the reduced Khovanov complex.
-/
import Canon.Published3.Khovanov.DeltaGrading
import Canon.Khovanov.QuantumGrading.Sanity
import Canon.Khovanov.Reduced.Sanity

/-!
# Tests for the `δ`-grading on the reduced Khovanov complex

The pieces of the `δ`-grading form a direct sum decomposition of the reduced complex.  The chains of
bidegree `(i, j)`, from which the reduced Khovanov homology of this bidegree is built, have
`δ`-degree `j - 2 i`, and the differential of a planar diagram lowers the `δ`-degree by two.  The
`δ`-degrees of all generators are listed for a diagram of the unknot with one crossing and for the
Hopf link.  The reduced homology of the right-handed trefoil is built from chains of `δ`-degree `2`
alone.
-/

namespace Published3.Khovanov.DeltaGradingSanity

open Diagram KhovanovB KhovanovB.ReducedSanity KhovanovB.QuantumGradingSanity
open scoped DirectSum

/-- The chains of height `h` and of degree `k` in the reduced complex, before the shifts, have
`δ`-degree `k - 2 h + n₊`, where `n₊` is the number of positive crossings: the negative crossings do
not enter. -/
theorem reducedPiece_le (R : Type) [CommRing R] (D : PD) (o : D.Orientation) (p : D.Edge) (h k : ℤ)
    :
    reducedPiece R D p h k ≤ reducedDeltaGrading R D o p
      (k - 2 * h + (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card) := by
  unfold reducedDeltaGrading
  rw [ModuleComplex.span_basisFun_image_eq_supportedOn R
    fun x : ReducedState D p => x.1.quantumDegree o - 1 - 2 * x.1.homologicalDegree o]
  intro f hf
  rw [ModuleComplex.mem_supportedOn]
  intro x hx
  by_contra hne
  obtain ⟨h1, h2⟩ := hf x hne
  refine hx ?_
  rw [quantumDegree_eq_qDegree]
  unfold EnhancedState.homologicalDegree
  unfold EnhancedState.height at h1
  omega

variable (R : Type) [CommRing R] (D : PD) (o : D.Orientation) (p : D.Edge)

/-- A chain has `δ`-degree `c` exactly when its coefficient vanishes at every generator `x` for
which `gr_q(x) - 2 gr_h(x)` is not `c`. -/
theorem mem_reducedDeltaGrading_iff (c : ℤ) (f : ReducedState D p → R) :
    f ∈ reducedDeltaGrading R D o p c ↔
      ∀ x, f x ≠ 0 → x.1.quantumDegree o - 1 - 2 * x.1.homologicalDegree o = c := by
  unfold reducedDeltaGrading
  rw [ModuleComplex.span_basisFun_image_eq_supportedOn R
    (fun x : ReducedState D p => x.1.quantumDegree o - 1 - 2 * x.1.homologicalDegree o) c,
    ModuleComplex.mem_supportedOn]
  exact forall_congr' fun x => not_imp_comm

/-- The `δ`-degree of a generator from its height and its degree before the shifts: these are
shifted by `n₋` and by `n₊ - 2 n₋`, so that only the number `n₊` of positive crossings enters. -/
theorem deltaDegree_eq (x : EnhancedState D) :
    x.quantumDegree o - 1 - 2 * x.homologicalDegree o =
      x.qDegree - 1 - 2 * x.height + nPos D o := by
  have h := quantumDegree_eq_qDegree o x
  unfold EnhancedState.homologicalDegree EnhancedState.height nPos
  have h2 : ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) =
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card := rfl
  omega

/-- The pieces of the `δ`-grading form a direct sum decomposition of the reduced complex. -/
theorem isInternal_reducedDeltaGrading :
    DirectSum.IsInternal (reducedDeltaGrading R D o p) := by
  have h : reducedDeltaGrading R D o p = ModuleComplex.supportedOn R
      fun x : ReducedState D p => x.1.quantumDegree o - 1 - 2 * x.1.homologicalDegree o :=
    funext fun c => ModuleComplex.span_basisFun_image_eq_supportedOn R _ c
  rw [h]
  exact DirectSum.Decomposition.isInternal _

/-- The chains of homological degree `i` and quantum degree `j` of the reduced complex, from which
`KhovanovB.reducedHomology R D o p i j` is built, have `δ`-degree `j - 2 i`. -/
theorem reducedPiece_le_reducedDeltaGrading (i j : ℤ) :
    reducedPiece R D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o) ≤
      reducedDeltaGrading R D o p (j - 2 * i) := by
  intro f hf
  rw [mem_reducedDeltaGrading_iff]
  intro x hx
  obtain ⟨h1, h2⟩ := hf x hx
  rw [deltaDegree_eq]
  omega

/-- For a planar diagram the differential of the reduced complex lowers the `δ`-degree by two: it
raises the homological degree by one and keeps the quantum degree. -/
theorem reducedDifferential_mem_reducedDeltaGrading (hD : D.IsPlanar) (c : ℤ)
    (f : ReducedState D p → R) (hf : f ∈ reducedDeltaGrading R D o p c) :
    reducedDifferential R D p f ∈ reducedDeltaGrading R D o p (c - 2) := by
  rw [mem_reducedDeltaGrading_iff] at hf ⊢
  intro y hy
  rw [reducedDifferential_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hfx := hf x fun h => hx (by rw [h, zero_mul])
  obtain ⟨h1, h2⟩ := reducedIncidence_ne_zero hD p (x := x) (y := y)
    fun h => hx (by rw [h, Int.cast_zero, mul_zero])
  rw [deltaDegree_eq] at hfx ⊢
  omega

/-- Reversing the orientation of every component does not change the `δ`-grading. -/
theorem reducedDeltaGrading_reverse (c : ℤ) :
    reducedDeltaGrading R D (BasicTest.reverse o) p c = reducedDeltaGrading R D o p c := by
  ext f
  simp only [mem_reducedDeltaGrading_iff, deltaDegree_eq, nPos, BasicTest.sign_reverse]

/-! ### Values -/

/-- Over a ring that is not zero, the generator of a reduced state `x` has `δ`-degree `c` exactly
when `gr_q(x) - 2 gr_h(x) = c`. -/
theorem single_mem_reducedDeltaGrading_iff [Nontrivial R] (x : ReducedState D p) (c : ℤ) :
    Pi.single x 1 ∈ reducedDeltaGrading R D o p c ↔
      x.1.quantumDegree o - 1 - 2 * x.1.homologicalDegree o = c := by
  rw [mem_reducedDeltaGrading_iff]
  refine ⟨fun h => h x (by rw [Pi.single_eq_same]; exact one_ne_zero), fun h y hy => ?_⟩
  obtain rfl : y = x := by
    by_contra hne
    exact hy (Pi.single_eq_of_ne hne 1)
  exact h

set_option maxRecDepth 100000 in
/-- The three generators of the unknot diagram with one positive crossing have the `δ`-degrees `2`,
`0` and `0`.  The first two belong to the 0-smoothing, which has two circles. -/
theorem kinkGen_mem (i : Fin 3) (c : ℤ) :
    (Pi.single (kinkGen i) 1 : ReducedState Example.kink kinkArc → ℤ) ∈
      reducedDeltaGrading ℤ Example.kink Example.kinkOrientation kinkArc c ↔
      ![(2 : ℤ), 0, 0] i = c := by
  rw [single_mem_reducedDeltaGrading_iff]
  have h : ∀ i, (kinkGen i).1.quantumDegree Example.kinkOrientation - 1 -
      2 * (kinkGen i).1.homologicalDegree Example.kinkOrientation = ![(2 : ℤ), 0, 0] i := by
    decide +kernel
  rw [h]

set_option maxRecDepth 100000 in
/-- The six generators of the Hopf link diagram with two positive crossings have the `δ`-degrees
`3, 1, 1, 1, 1, -1`. -/
theorem hopfGen_mem (i : Fin 6) (c : ℤ) :
    (Pi.single (hopfGen i) 1 : ReducedState Example.hopf hopfArc → ℤ) ∈
      reducedDeltaGrading ℤ Example.hopf Example.hopfOrientation hopfArc c ↔
      ![(3 : ℤ), 1, 1, 1, 1, -1] i = c := by
  rw [single_mem_reducedDeltaGrading_iff]
  have h : ∀ i, (hopfGen i).1.quantumDegree Example.hopfOrientation - 1 -
      2 * (hopfGen i).1.homologicalDegree Example.hopfOrientation =
        ![(3 : ℤ), 1, 1, 1, 1, -1] i := by
    decide +kernel
  rw [h]

/-- The right-handed trefoil is thin: its reduced Khovanov homology is built from chains of
`δ`-degree `2` alone.  In every other bidegree `(i, j)`, that is when `j - 2 i` is not `2`, it
vanishes. -/
theorem subsingleton_reducedHomology_trefoilRight (i j : ℤ)
    (h : ¬ reducedPiece ℤ Example.trefoilRight trefoilRightArc
        (i + nNeg Example.trefoilRight Example.trefoilRightOrientation)
        (j - nPos Example.trefoilRight Example.trefoilRightOrientation +
          2 * nNeg Example.trefoilRight Example.trefoilRightOrientation) ≤
      reducedDeltaGrading ℤ Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc 2) :
    Subsingleton (reducedHomology ℤ Example.trefoilRight Example.trefoilRightOrientation
      trefoilRightArc i j) := by
  refine (reducedHomology_trefoilRight_values ℤ).2.2.2 i j ?_ ?_ ?_ <;>
  · rintro heq
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
    exact h (reducedPiece_le_reducedDeltaGrading ℤ Example.trefoilRight
      Example.trefoilRightOrientation trefoilRightArc _ _)

end Published3.Khovanov.DeltaGradingSanity
