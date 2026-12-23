import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.BraidGrading


noncomputable section

open scoped DirectSum TensorProduct

namespace QuantumGroup.DrinfeldJimbo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

section RootVector

variable {k : Type*} [Field k]

variable (A) in
def braidDegree (l : List ι) (μ : ι → ℤ) : ι → ℤ :=
  l.foldr (fun i ν => simpleReflection A A 1 i ν) μ

end RootVector

end QuantumGroup.DrinfeldJimbo

namespace RootPairing.Base

open QuantumGroup QuantumGroup.DrinfeldJimbo

variable {ιR M N : Type*} [AddCommGroup M] [AddCommGroup N] {Pr : RootPairing ιR ℤ M N}
  (b : Pr.Base) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A P C : Matrix ι ι ℤ} (w : List ι) {k : Type*} [Field k]
  (ζ : kˣ) (p : ℕ) (e : b.support ≃ ι)

def rootLatticeToWeight : (ι → ℤ) →+ M where
  toFun ν := ∑ i, ν i • Pr.root (e.symm i)
  map_zero' := by simp
  map_add' ν ν' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem rootLatticeToWeight_single (α : b.support) :
    b.rootLatticeToWeight e (Pi.single (e α) 1) = Pr.root α := by
  show ∑ i, (Pi.single (e α) 1 : ι → ℤ) i • Pr.root (e.symm i) = _
  rw [Finset.sum_eq_single (e α) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul,
    Equiv.symm_apply_apply]

variable (d : Pr.RootSymmetriser)

end RootPairing.Base
