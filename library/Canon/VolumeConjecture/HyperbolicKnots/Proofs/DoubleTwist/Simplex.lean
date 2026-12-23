import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.SineFactor

/-!
# The potential of a double twist knot on a simplex

The invariants of a double twist knot are a sum over the lattice points `(a, b, s)` of a simplex.
Its terms are a Gaussian in the colours `a`, `b` of the two bands times the inverse squares of four
products of sines, one for each corner of the simplex.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.corner`: the barycentric coordinates of the simplex.
* `KashaevVolumeConjecture.DoubleTwist.simplexPotential`: the exponential rate of the terms.
* `KashaevVolumeConjecture.DoubleTwist.simplexTerm`: the terms as a holomorphic function.
-/

noncomputable section

open Complex Finset
open WRT.FigureEightAsymptotics (factorExponent lob)
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots

variable {N : ℕ} {k l : ℤ} {z : Fin 3 → ℂ}

/-- The barycentric coordinates of a point of the simplex. -/
def corner (z : Fin 3 → ℂ) : Fin 4 → ℂ := ![z 2 - z 0, z 2 - z 1, z 0 + z 1 - z 2, 1 - z 2]

/-- The difference between the barycentric coordinates of a lattice point and the arguments of its
products of sines. -/
def cornerOffset (N : ℕ) : Fin 4 → ℂ := ![1 / (2 * N), 1 / (2 * N), 0, 0]

/-- The points over the interior of the simplex. -/
def simplexDomain : Set (Fin 3 → ℂ) := {z | ∀ i, 0 < (corner z i).re}

/-- The exponential rate of the products of sines. -/
def simplexRate (z : Fin 3 → ℂ) : ℂ := (∑ i, lob (π * corner z i)) / π

/-- The exponential rate of the terms. -/
def simplexPotential (k l : ℤ) (z : Fin 3 → ℂ) : ℂ :=
  simplexRate z + π * I * (k * (z 0 - 1 / 2) ^ 2 + l * (z 1 - 1 / 2) ^ 2)

/-- The terms as a holomorphic function. -/
def simplexTerm (N : ℕ) (k l : ℤ) (z : Fin 3 → ℂ) : ℂ :=
  sin (2 * π * z 0) * sin (2 * π * z 1) *
    cexp (π * I * N * (k * (z 0 - 1 / 2) ^ 2 + l * (z 1 - 1 / 2) ^ 2)) *
      ∏ i, cexp (factorExponent (2 * N) (π * (corner z i + cornerOffset N i))) ^ 2

/-- The corner coordinates of the simplex add up to `1`. -/
theorem sum_corner (z : Fin 3 → ℂ) : ∑ i, corner z i = 1 := by
  simp only [corner, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- The corner coordinates of the simplex are entire. -/
@[fun_prop]
theorem differentiable_corner (i : Fin 4) : Differentiable ℂ fun z => corner z i := by
  fin_cases i <;> simp only [corner, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

/-- The domain of the summand over the simplex is open. -/
theorem isOpen_simplexDomain : IsOpen simplexDomain := by
  simp only [simplexDomain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_re.comp (differentiable_corner i).continuous)

/-- Over the interior of the simplex the angles are in the strip of the Lobachevsky function. -/
theorem pi_mul_corner_mem (hz : z ∈ simplexDomain) (i : Fin 4) :
    (π * corner z i : ℂ) ∈ angleStrip := by
  have h1 : (corner z i).re < 1 := by
    have h := congrArg re (sum_corner z)
    rw [re_sum, one_re, ← add_sum_erase univ (fun i => (corner z i).re) (mem_univ i)] at h
    have h2 : 0 < ∑ j ∈ univ.erase i, (corner z j).re := by
      refine sum_pos (fun j _ => hz j) ⟨i + 1, ?_⟩
      simp
    linarith
  constructor <;> rw [re_ofReal_mul]
  · exact mul_pos Real.pi_pos (hz i)
  · simpa using mul_lt_mul_of_pos_left h1 Real.pi_pos

/-- The rate is holomorphic over the interior of the simplex. -/
theorem differentiableOn_simplexRate : DifferentiableOn ℂ simplexRate simplexDomain := by
  unfold simplexRate
  simp only [div_eq_mul_inv]
  refine DifferentiableOn.mul_const (.fun_sum fun i _ z hz => ?_) _
  have h := pi_mul_corner_mem hz i
  exact ((WRT.FigureEightAsymptotics.hasDerivAt_lob h.1 h.2).differentiableAt.comp z
    ((differentiable_corner i z).const_mul _)).differentiableWithinAt

/-- The potential is holomorphic over the interior of the simplex. -/
theorem differentiableOn_simplexPotential (k l : ℤ) :
    DifferentiableOn ℂ (simplexPotential k l) simplexDomain :=
  differentiableOn_simplexRate.add (by fun_prop)

end KashaevVolumeConjecture.DoubleTwist

end
