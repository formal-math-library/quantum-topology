/-
Tests for the differential of the grid complex with all variables set to zero.
-/
import Canon.Lemmas.GridConcordance.Mirror.TildeComplex
import Canon.Lemmas.Links3.Grid.AssociatedGraded
import Canon.Published3.Grid.TildeDifferential
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for `tildeDifferential`

The differential on diagrams of the unknot of grid number two and three, and the quotient of the
grid complex by its variables. The part that keeps the Alexander grading is the differential that
leaves out the rectangles with an `X`.
-/

namespace Published3.Grid

open Equiv MvPolynomial

variable {n : ℕ}

/-- The coefficient of the differential from `x` to `y` is the number, modulo two, of the empty
rectangles without `O` from `x` to `y`. -/
theorem tildeDifferential_single_apply (G : Grid.Diagram n) (x y : Grid.State n) :
    tildeDifferential G (Finsupp.single x 1) y =
      ((Finset.univ.filter fun r : Grid.EmptyRectB n =>
        r.src = x ∧ r.tgt = y ∧ ∀ i, r.rect.chain (i, G.O i) = 0).card : ZMod 2) :=
  GridConcordance.tildeDifferential_single_apply G x y

/-- On the diagram of the unknot with the `O`s on the diagonal and the `X` of each column `i` in the
row `i + 1`, of grid number three, the state `i ↦ i + 1` at the lower left corners of the `X`s goes
to the sum of the three states `(0 1)`, `(1 2)`, `(0 2)`.  The three rectangles contain an `X` each,
so the differential of the associated graded complex is zero on this state. -/
theorem tildeDifferential_unknot_three :
    tildeDifferential ⟨1, finRotate 3, by decide⟩ (Finsupp.single (finRotate 3) 1) =
      Finsupp.single (swap 0 1) 1 + Finsupp.single (swap 1 2) 1 + Finsupp.single (swap 0 2) 1 := by
  ext y
  rw [tildeDifferential_single_apply]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  revert y
  decide +kernel

/-- On the diagram of the unknot of grid number two the differential is zero: two rectangles without
`O` go from the state `(0 1)` to the identity, and they cancel modulo two. -/
theorem tildeDifferential_unknot_two :
    tildeDifferential (n := 2) ⟨1, swap 0 1, by decide⟩ (Finsupp.single (swap 0 1) 1) = 0 ∧
      tildeDifferential (n := 2) ⟨1, swap 0 1, by decide⟩ (Finsupp.single 1 1) = 0 := by
  constructor <;>
  · ext y
    rw [tildeDifferential_single_apply, Finsupp.zero_apply]
    revert y
    decide +kernel

/-- The multiples of the variables are killed when the variables are set to zero. -/
theorem setVarsZero_X_smul (i : Fin n) (v : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) :
    GridConcordance.setVarsZero n ((X i : MvPolynomial (Fin n) (ZMod 2)) • v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, ha, hb, add_zero]
  | single x p =>
    rw [Finsupp.smul_single]
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [smul_add, Finsupp.single_add, map_add, hp, hq, add_zero]
    | monomial a c =>
      rw [smul_eq_mul, X, monomial_mul, GridConcordance.setVarsZero_single_monomial, if_neg]
      intro h
      simpa using DFunLike.congr_fun h i

/-- An element of the grid complex vanishes when the variables are set to zero exactly when it is a
combination of multiples of the variables. -/
theorem setVarsZero_eq_zero_iff (v : Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) :
    GridConcordance.setVarsZero n v = 0 ↔ v ∈ ⨆ i, LinearMap.range
      (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2))
        (Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) (X i)) := by
  constructor
  · intro h
    have hx : ∀ x, v x ∈ Ideal.span (X '' (Set.univ : Set (Fin n)) :
        Set (MvPolynomial (Fin n) (ZMod 2))) := fun x => by
      rw [mem_ideal_span_X_image]
      intro m hm
      have h0 : coeff 0 (v x) = 0 := DFunLike.congr_fun h x
      by_contra! hc
      have : m = 0 := Finsupp.ext fun i => hc i (Set.mem_univ i)
      exact (mem_support_iff.1 hm) (this ▸ h0)
    rw [← Finsupp.sum_single v]
    refine Submodule.sum_mem _ fun x _ => ?_
    have hp := hx x
    generalize v x = p at hp ⊢
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨i, -, rfl⟩ := hp
      refine Submodule.mem_iSup_of_mem i ⟨Finsupp.single x 1, ?_⟩
      simp
    | zero => simp
    | add p q _ _ hp hq => rw [Finsupp.single_add]; exact Submodule.add_mem _ hp hq
    | smul a p _ hp => rw [← Finsupp.smul_single]; exact Submodule.smul_mem _ a hp
  · intro h
    induction h using Submodule.iSup_induction' with
    | mem i x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact setVarsZero_X_smul i w
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]

/-- `C̃(G)` is the grid complex `C⁻(G)` over the field with two elements modulo the relations that
every variable is zero: a linear map of `C⁻(G)` onto it carries the differential to the
differential, the grid states to the grid states, and has the combinations of multiples of the
variables as its kernel. -/
theorem exists_quotientMap (G : Grid.Diagram n) :
    ∃ π : (Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[ZMod 2] (Grid.State n →₀ ZMod 2),
      Function.Surjective π ∧ (∀ x, π (Finsupp.single x 1) = Finsupp.single x 1) ∧
      (∀ v, π (G.gridDifferential (ZMod 2) (fun _ => 1) v) = tildeDifferential G (π v)) ∧
      ∀ v, π v = 0 ↔ v ∈ ⨆ i, LinearMap.range
        (LinearMap.lsmul (MvPolynomial (Fin n) (ZMod 2))
          (Grid.State n →₀ MvPolynomial (Fin n) (ZMod 2)) (X i)) := by
  refine ⟨GridConcordance.setVarsZero n, GridConcordance.setVarsZero_surjective n, fun x => ?_,
    fun v => ?_, setVarsZero_eq_zero_iff⟩
  · exact (GridConcordance.setVarsZero_single_monomial x 0 1).trans (if_pos rfl)
  · rw [G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)]
    exact GridConcordance.setVarsZero_differential G v

/-- The part of the differential that keeps the Alexander grading is the differential of the
associated graded complex, which leaves out the rectangles with an `X`. -/
theorem gridTilde_differential_eq (G : Grid.Diagram n) (S : Grid.SignAssignment n)
    (x y : Grid.State n) :
    Published2.GridTilde.differential (ZMod 2) G S (Finsupp.single x 1) y =
      if G.alexander y = G.alexander x then tildeDifferential G (Finsupp.single x 1) y else 0 :=
  gridTilde_differential_single_apply G S x y

end Published3.Grid
