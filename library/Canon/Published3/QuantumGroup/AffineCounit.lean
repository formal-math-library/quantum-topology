/-
The counit of a quantum affine algebra and the trivial representation.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation

/-!
# The counit of a quantum affine algebra

## Main definitions

* `Published3.QuantumAffine.counit C q`: the counit, on Drinfeld's generators.
* `Published3.trivialRep ε`: the trivial representation of an algebra with a counit `ε`, such as a
  quantum affine algebra.
-/

noncomputable section

namespace Published3

namespace QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type*}

/-- The values of the counit on Drinfeld's generators: `0` on the `x^±_{i,r}` and the `h_{i,r}`,
and `1` on the `k_i^{±1}` and on `c^{±1/2}`. -/
def counitGen : Gen I → ℂ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

@[simp]
private theorem lift_freeX (s : ℤˣ) (i : I) (r : ℤ) :
    FreeAlgebra.lift ℂ counitGen (freeX s i r) = 0 := by
  simp [freeX, counitGen]

@[simp]
private theorem lift_freeH (i : I) (r : {r : ℤ // r ≠ 0}) :
    FreeAlgebra.lift ℂ counitGen (freeH i r) = 0 := by
  simp [freeH, counitGen]

@[simp]
private theorem lift_freeK (s : ℤˣ) (i : I) :
    FreeAlgebra.lift ℂ counitGen (freeK s i) = 1 := by
  simp [freeK, counitGen]

@[simp]
private theorem lift_freeC (s : ℤˣ) :
    FreeAlgebra.lift ℂ counitGen (freeC s : FreeAlgebra ℂ (Gen I)) = 1 := by
  simp [freeC, counitGen]

@[simp]
private theorem lift_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ counitGen (freeCPow n : FreeAlgebra ℂ (Gen I)) = 1 := by
  unfold freeCPow
  split_ifs <;> simp

private theorem lift_freePhi (C : CartanDatum I) (q : ℂˣ) (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ counitGen (freePhi C q s i n) = if n = 0 then 1 else 0 := by
  have hs : ((s : ℤ) * n).toNat = 0 ↔ (s : ℤ) * n ≤ 0 := Int.toNat_eq_zero
  have h0 : (s : ℤ) * n = 0 ↔ n = 0 := by simp
  unfold freePhi
  split_ifs with h1 h2 h2
  · simp [h2, expCoeff_zero]
  · rw [map_mul, map_expCoeff, lift_freeK, one_mul]
    rw [expCoeff_ratio _ 1 1 (fun m hm => by simp [hm])]
    rw [if_neg (fun h => h2 (h0.1 (le_antisymm (hs.1 h) h1)))]
    simp
  · exact absurd (by simp [h2]) h1
  · simp

private theorem lift_freeSerre (C : CartanDatum I) (q : ℂˣ) (s : ℤˣ) (i j : I) {m : ℕ}
    (r : Fin m → ℤ) (l : ℤ) : FreeAlgebra.lift ℂ counitGen (freeSerre C q s i j r l) = 0 := by
  simp [freeSerre]

private theorem lift_eq_of_rel (C : CartanDatum I) (q : ℂˣ) (u v : FreeAlgebra ℂ (Gen I))
    (h : Rel C q u v) : FreeAlgebra.lift ℂ counitGen u = FreeAlgebra.lift ℂ counitGen v := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, -, rfl, rfl⟩ | ⟨s, i, j, r, l, -, rfl, rfl⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · split_ifs <;> simp
  · simp
  · simp
  · simp [lift_freePhi]
  · simp
  · rw [lift_freeSerre, map_zero]

/-- The **counit** `ε` of the quantum affine algebra, given on Drinfeld's generators: the algebra
homomorphism to `ℂ` that sends the `x^±_{i,r}` and the `h_{i,r}` to `0` and the `k_i^{±1}` and
`c^{±1/2}` to `1`. It is the action on the trivial one-dimensional representation.

See more: chari-a-n-pressley-quantum-affine-algebras p.7
Convention: the source gives ε on the Drinfeld–Jimbo generators; it sends c to 1, and of the two roots ±1 the value of c^{1/2} is 1. -/
def counit (C : CartanDatum I) (q : ℂˣ) : QuantumAffine C q →ₐ[ℂ] ℂ :=
  QuantumAffine.lift counitGen (lift_eq_of_rel C q)

end QuantumAffine

/-- The **trivial representation** of a `k`-algebra `A` with a counit `ε`: an element `a` of `A`
acts on the scalars `k` as multiplication by `ε a`.

See more: bpw-quantum-link-homology p.68
Convention: the source has U_q(sl_2) with its counit, where this has any algebra with a homomorphism `ε` to `k`. -/
def trivialRep {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] (ε : A →ₐ[k] k) :
    A →ₐ[k] Module.End k k :=
  (Algebra.lmul k k).comp ε

end Published3
