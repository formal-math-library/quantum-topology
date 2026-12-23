import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Published3.Cluster.TropicalReflection
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic

/-!
# Tests for the piecewise-linear reflections

The involutions have the printed values in type `A₂` and are products of simple reflections on
vectors without negative coefficients.
-/

namespace Published3.Cluster

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The printed values in type `A₂`, the vertex `1` of sign `+` and the vertex `2` of sign `-`:
`-α₁ ↔ α₁ ↔ α₁ + α₂ ↔ α₂ ↔ -α₂`. -/
theorem tropicalReflection_A_two :
    let τ := tropicalReflection (CartanMatrix.A 2) ![1, -1]
    τ 1 ![-1, 0] = ![1, 0] ∧ τ (-1) ![1, 0] = ![1, 1] ∧ τ 1 ![1, 1] = ![0, 1] ∧
      τ (-1) ![0, 1] = ![0, -1] ∧ τ (-1) ![-1, 0] = ![-1, 0] ∧ τ 1 ![0, -1] = ![0, -1] := by
  decide

/-- For a bipartite diagram they are involutions. -/
theorem tropicalReflection_tropicalReflection {A : Matrix I I ℤ} {ε : I → ℤˣ}
    (hA : ∀ i j, i ≠ j → ε i = ε j → A i j = 0) (s : ℤˣ) (γ : I → ℤ) :
    tropicalReflection A ε s (tropicalReflection A ε s γ) = γ := by
  funext i
  by_cases hi : ε i = s
  · have h : ∑ j ∈ Finset.univ.erase i, A i j * max (tropicalReflection A ε s γ j) 0 =
        ∑ j ∈ Finset.univ.erase i, A i j * max (γ j) 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hj' : ε j = s
      · rw [hA i j (Finset.ne_of_mem_erase hj).symm (hi.trans hj'.symm), zero_mul, zero_mul]
      · rw [tropicalReflection, if_neg hj']
    rw [tropicalReflection, if_pos hi, h, tropicalReflection, if_pos hi]
    ring
  · rw [tropicalReflection, if_neg hi, tropicalReflection, if_neg hi]

/-- The product of the simple reflections at vertices without edges between them. -/
theorem wordProd_apply_of_commute (C : CartanDatum I) (γ : I →₀ ℤ) {w : List I} (hw : w.Nodup)
    (h : ∀ i ∈ w, ∀ j ∈ w, i ≠ j → C.cartan i j = 0) (i : I) :
    C.wordProd w γ i = if i ∈ w then γ i - ∑ j, C.cartan i j * γ j else γ i := by
  induction w generalizing i with
  | nil => simp [CartanDatum.wordProd]
  | cons k w ih =>
    obtain ⟨hk, hw⟩ := List.nodup_cons.1 hw
    have ih (i : I) := ih hw (fun i hi j hj => h i (.tail _ hi) j (.tail _ hj)) i
    have hc : C.simpleCoroot k (C.wordProd w γ) = ∑ j, C.cartan k j * γ j := by
      rw [CartanDatum.simpleCoroot_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ w
      · rw [h k (.head _) j (.tail _ hj) fun e => hk (e ▸ hj), mul_zero, zero_mul]
      · rw [ih, if_neg hj, mul_comm]
    rw [CartanDatum.wordProd_cons, AddMonoidHom.comp_apply, CartanDatum.rootLatticeReflection_apply,
      Finsupp.sub_apply, hc, ih]
    rcases eq_or_ne i k with rfl | hi
    · simp [hk]
    · simp [hi]

/-- On vectors without negative coefficients they are products of simple reflections. -/
theorem tropicalReflection_eq_wordProd (C : CartanDatum I) {ε : I → ℤˣ}
    (hC : ∀ i j, i ≠ j → ε i = ε j → C.cartan i j = 0) (s : ℤˣ) (γ : I →₀ ℤ) (hγ : ∀ i, 0 ≤ γ i)
    {w : List I} (hw : w.Nodup) (hs : ∀ i, i ∈ w ↔ ε i = s) :
    tropicalReflection C.cartan ε s γ = C.wordProd w γ := by
  funext i
  rw [wordProd_apply_of_commute C γ hw fun i hi j hj hij => hC i j hij
    (((hs i).1 hi).trans ((hs j).1 hj).symm), tropicalReflection]
  refine if_congr (hs i).symm ?_ rfl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), C.cartan_diag]
  simp only [max_eq_left (hγ _)]
  ring

end Published3.Cluster
