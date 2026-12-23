import Canon.Other.Proofs.Lemmas.QuantumGroup.PositiveRoots
import Canon.Other.Proofs.QuantumGroup.Alcove

/-!
# The Cartan datum of type `G₂`

Its positive roots, Coxeter number and lacing number.
-/

namespace Canon.CartanDatum

open Finsupp

/-- The Cartan datum of type `G₂`, with short root `α₀` and long root `α₁`. -/
def typeG2 : CartanDatum (Fin 2) where
  a := ![![2, -3], ![-1, 2]]
  d := ![1, 3]
  d_pos i := by fin_cases i <;> simp
  a_self i := by fin_cases i <;> simp
  a_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢
  symmetrizable i j := by fin_cases i <;> fin_cases j <;> simp

/-- The element `m α₀ + n α₁` of the root lattice. -/
private noncomputable def vec (m n : ℤ) : Fin 2 →₀ ℤ := single 0 m + single 1 n

private lemma reflect_vec (m n : ℤ) :
    typeG2.simpleReflection 0 (vec m n) = vec (-m + 3 * n) n ∧
      typeG2.simpleReflection 1 (vec m n) = vec m (m - n) := by
  constructor <;>
  · ext k
    fin_cases k <;> simp [vec, map_add, simpleReflection_single, typeG2] <;> ring

private lemma vec_inj {m n m' n' : ℤ} : vec m n = vec m' n' ↔ m = m' ∧ n = n' := by
  simp [vec, Finsupp.ext_iff, Fin.forall_fin_two]

private lemma neg_vec (m n : ℤ) : -vec m n = vec (-m) (-n) := by
  ext k; fin_cases k <;> simp [vec]

private lemma single_eq_vec : single (0 : Fin 2) (1 : ℤ) = vec 1 0 ∧
    single (1 : Fin 2) (1 : ℤ) = vec 0 1 := by
  simp [vec]

/-- The six positive roots of `G₂`. -/
lemma positiveRoots_G2 :
    typeG2.positiveRoots =
      (fun p : ℤ × ℤ => single 0 p.1 + single 1 p.2) ''
        {(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)} := by
  change _ = (fun p : ℤ × ℤ => vec p.1 p.2) '' _
  simp only [Set.image_insert_eq, Set.image_singleton]
  refine positiveRoots_eq _ _ ?_ ?_ ?_ ?_
  · intro x hx k
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;> simp [vec]
  · intro i
    fin_cases i <;> simp [single_eq_vec, vec_inj]
  · intro i x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [reflect_vec, neg_vec, vec_inj]
  · rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨[], 0, single_eq_vec.1⟩
    · exact ⟨[], 1, single_eq_vec.2⟩
    · exact ⟨[1], 0, by simp [wordProd, single_eq_vec, reflect_vec, vec_inj]⟩
    · exact ⟨[0, 1], 0, by simp [wordProd, single_eq_vec, reflect_vec, vec_inj]⟩
    · exact ⟨[0], 1, by simp [wordProd, single_eq_vec, reflect_vec, vec_inj]⟩
    · exact ⟨[1, 0], 1, by simp [wordProd, single_eq_vec, reflect_vec, vec_inj]⟩

/-- The Coxeter number of `G₂` is six. -/
lemma coxeterNumber_G2 : typeG2.coxeterNumber = 6 := by
  have h : ∀ m n : ℤ, ((single (0 : Fin 2) m + single 1 n).sum fun _ c => c) = m + n := by
    intro m n
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    simp
  simp only [coxeterNumber, positiveRoots_G2, Set.image_insert_eq, Set.image_singleton, h]
  simp [csSup_insert]

/-- The lacing number of `G₂` is three. -/
lemma lacingNumber_G2 : typeG2.lacingNumber = 3 := by
  have : {n | ∃ i j : Fin 2, i ≠ j ∧ (typeG2.a i j).natAbs = n} = {1, 3} := by
    ext n
    simp [Fin.exists_fin_two, typeG2, eq_comm, or_comm]
  rw [lacingNumber, this]
  simp [csSup_insert]

end Canon.CartanDatum
