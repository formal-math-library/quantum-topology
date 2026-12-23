import Canon.Other.Proofs.Lemmas.LinearAlgebra.Alternant
import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Discriminant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.ResidueSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.TracelessForm

/-!
# The kernels of the modular group on weights of `SU(n)`

For a meridian `(p, q)` the column at `ρ` of the representation of the modular group at `r` is,
up to a factor, the kernel
`∑ σ sign σ ∑ γ exp (-πi (q |l + r γ|² + 2 ⟨l + r γ, σ ρ⟩) / (p r))`,
`γ` over the root lattice modulo `p`. Sectors have `γ` of coordinate sum `j`.

## Main definitions

* `Canon.weilKernel`

## Main results

* `Canon.weilKernel_add_smul`, `Canon.weilKernel_comp_perm`, `Canon.weilKernel_eq_zero`
-/

noncomputable section

open Finset

namespace Canon

variable {m : ℕ}

theorem expPiI_eq_of_sub {a b : ℚ} (k : ℤ) (h : a = b + 2 * k) : expPiI a = expPiI b := by
  rw [h, AddChar.map_add_eq_mul, expPiI_two_mul, mul_one]

/-- The summand of the kernel at `u`, the permuted Weyl vector being `w`. -/
def weilWave (p : ℕ) (q : ℤ) (r : ℕ) (u w : Fin (m + 1) → ℤ) : ℂ :=
  expPiI (-((q * tracelessForm u u + 2 * tracelessForm u w) / (p * r)))

/-- The kernel of `(p, q)` in the sector `j`. -/
def weilKernel (p : ℕ) (q j : ℤ) (r : ℕ) (l : Fin (m + 1) → ℤ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin (m + 1)), (σ.sign : ℂ) * ∑ x : Fin m → Fin p,
    weilWave p q r (l + (r : ℤ) • vectorOfSum j fun i => (x i : ℤ)) (staircaseWeight (m + 1) ∘ σ)

variable {p r : ℕ} (q : ℤ)

theorem weilWave_add_smul (hp : 0 < p) (hr : 0 < r) (l w v b : Fin (m + 1) → ℤ)
    (hb : ∑ i, b i = 0) :
    weilWave p q r (l + (r : ℤ) • (v + (p : ℤ) • b)) w =
      weilWave p q r (l + (r : ℤ) • v) w := by
  obtain ⟨k, hk⟩ := exists_tracelessForm_self_eq_two_mul hb
  set u := l + (r : ℤ) • v
  have e : l + (r : ℤ) • (v + (p : ℤ) • b) = u + ((r : ℤ) * p) • b := by
    funext i
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine expPiI_eq_of_sub
    (-(q * ∑ i, u i * b i) - q * r * p * k - ∑ i, w i * b i) ?_
  simp only [e, tracelessForm_add_left, tracelessForm_add_right, tracelessForm_smul_left,
    tracelessForm_smul_right, tracelessForm_comm b u, tracelessForm_comm b w, hk,
    tracelessForm_of_sum_eq_zero u hb, tracelessForm_of_sum_eq_zero w hb]
  push_cast
  field_simp
  ring

variable (j : ℤ)

/-- A translation by `r β` moves the sector by the coordinate sum of `β`. -/
theorem weilKernel_add_smul (hp : 0 < p) (hr : 0 < r) (l β : Fin (m + 1) → ℤ) :
    weilKernel p q j r (l + (r : ℤ) • β) = weilKernel p q (j + ∑ i, β i) r l := by
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  refine Eq.trans ?_ (sum_vectorOfSum_add hp j β
    (f := fun v => weilWave p q r (l + (r : ℤ) • v) (staircaseWeight (m + 1) ∘ σ))
    fun v b hb => weilWave_add_smul q hp hr l _ v b hb)
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [smul_add, add_right_comm, add_assoc]

theorem weilKernel_add_const (l : Fin (m + 1) → ℤ) (c : ℤ) :
    weilKernel p q j r (l + fun _ => c) = weilKernel p q j r l := by
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have hc : ∀ a b : Fin (m + 1) → ℤ,
      tracelessForm (a + fun _ => c) b = tracelessForm a b := fun a b => by
    rw [tracelessForm_add_left, tracelessForm_const, add_zero]
  rw [weilWave, weilWave, add_right_comm, hc, hc, tracelessForm_comm _ (_ + fun _ => c), hc]

theorem weilKernel_comp_perm (hp : 0 < p) (hr : 0 < r) (l : Fin (m + 1) → ℤ)
    (π : Equiv.Perm (Fin (m + 1))) :
    weilKernel p q j r (l ∘ π) = (π.sign : ℂ) * weilKernel p q j r l := by
  rw [weilKernel, weilKernel, ← Equiv.sum_comp (Equiv.mulRight π), mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc,
    mul_comm ((π.sign : ℤ) : ℂ)]
  congr 1
  refine ((sum_vectorOfSum_comp_perm hp j π (f := fun v => weilWave p q r
    (l ∘ π + (r : ℤ) • v) (staircaseWeight (m + 1) ∘ ⇑(σ * π)))
    fun v b hb => weilWave_add_smul q hp hr _ _ v b hb).symm).trans
    (sum_congr rfl fun x _ => ?_)
  simp only [weilWave]
  congr 2
  rw [show l ∘ π + (r : ℤ) • (vectorOfSum j (fun i => (x i : ℤ)) ∘ π) =
      (l + (r : ℤ) • vectorOfSum j fun i => (x i : ℤ)) ∘ π from rfl,
    show staircaseWeight (m + 1) ∘ ⇑(σ * π) = (staircaseWeight (m + 1) ∘ σ) ∘ π from rfl,
    tracelessForm_comp_perm, tracelessForm_comp_perm]

/-- The kernel vanishes on the walls of the alcoves. -/
theorem weilKernel_eq_zero (hp : 0 < p) (hr : 0 < r) {l : Fin (m + 1) → ℤ} {a b : Fin (m + 1)}
    (hab : a ≠ b) (h : (r : ℤ) ∣ l a - l b) : weilKernel p q j r l = 0 := by
  obtain ⟨z, hz⟩ := h
  set β : Fin (m + 1) → ℤ := Pi.single a (-z) + Pi.single b z
  have hβ : ∑ i, β i = 0 := by simp [β, sum_add_distrib]
  have e : l + (r : ℤ) • β = l ∘ Equiv.swap a b := by
    funext i
    rcases eq_or_ne i a with rfl | hia
    · simp [β, hab, Equiv.swap_apply_left]
      linarith
    · rcases eq_or_ne i b with rfl | hib
      · simp [β, hia, Equiv.swap_apply_right]
        linarith
      · simp [β, hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]
  have h := weilKernel_comp_perm q j hp hr l (Equiv.swap a b)
  rw [← e, weilKernel_add_smul q j hp hr, hβ, add_zero, Equiv.Perm.sign_swap hab] at h
  push_cast at h
  linear_combination (1 / 2 : ℂ) * h

end Canon
