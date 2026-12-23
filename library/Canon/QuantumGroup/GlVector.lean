/-
The quantum group of gl_N and its vector representation.
-/
import Canon.QuantumGroup.GlCartan
import Canon.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.Presentation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The quantum group `U_q(gl_N)` and its vector representation

`U_q(gl_N)` is the quantum group `QuantumGroup.Uq` of the Cartan datum of type `A_{N-1}` with the
lattice data `QuantumGroup.glLattice N`: the torus is indexed by `ℤ^N`, `K_a` is `K` of the `a`-th
unit vector, and the simple root `α_i` is `e_i - e_(i+1)`.

## Main definitions

* `QuantumGroup.glLattice N`: the lattice data of `gl_N`.
* `QuantumGroup.glVectorRep q N hq`: the vector representation of `U_q(gl_N)` on `k^N`.
-/

namespace QuantumGroup

/-- The lattice data of `gl_N`: the group `ℤ^N` of exponent vectors of the torus generators
`K_1, …, K_N`, in which `K_i K_(i+1)⁻¹` is `K` of the vector `e_i - e_(i+1)`, for `i < N`, and
where the pairing of `μ` with the `i`-th simple root is `μ_i - μ_(i+1)`. Thus the quantum group of
these data is `U_q(gl_N)`, with `K_a E_i K_a⁻¹ = q^(δ_(a,i) - δ_(a,i+1)) E_i`.

See more: standard textbooks
Convention: indices start at 0, so `E_i` and `F_i` are indexed by `Fin (N - 1)` and `K_a` by `Fin N`. -/
def glLattice (N : ℕ) : LatticeDatum (glCartan N) (Fin N → ℤ) :=
  LatticeDatum.mk
    (fun i => Pi.single (⟨i, by have := i.isLt; omega⟩ : Fin N) 1 -
      Pi.single (⟨i + 1, by have := i.isLt; omega⟩ : Fin N) 1)
    (fun i => Pi.evalAddMonoidHom (fun _ => ℤ) (⟨i, by have := i.isLt; omega⟩ : Fin N) -
      Pi.evalAddMonoidHom (fun _ => ℤ) (⟨i + 1, by have := i.isLt; omega⟩ : Fin N))
    (fun i j => by
      simp only [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply,
        AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply, Pi.sub_apply, Pi.single_apply,
        Fin.ext_iff, Nat.cast_one, one_mul]
      split_ifs <;> omega)

variable {k : Type*} [Field k]

open Matrix in
/-- The vector representation of `U_q(gl_N)` on `V = k^N` with basis `v_a`: the generator `K_μ`
multiplies `v_a` by `q^(μ_a)`, so that `K_a` is `1 + (q - 1) E_(aa)`, and `E_i`, `F_i` act as the
matrix units `E_(i,i+1)`, `E_(i+1,i)`: `E_i v_(i+1) = v_i` and `F_i v_i = v_(i+1)`.

See more: standard textbooks
Convention: `q² ≠ 1` is assumed, as the presentation divides by `q - q⁻¹`; indices start at 0. -/
noncomputable def glVectorRep (q : kˣ) (N : ℕ) (hq : q ^ 2 ≠ 1) :
    Uq k q (glLattice N) →ₐ[k] Module.End k (Fin N → k) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp <| Uq.lift (R := glLattice N) (B := Matrix (Fin N) (Fin N) k)
    (fun i => single (⟨i, by have := i.isLt; omega⟩ : Fin N) ⟨i + 1, by have := i.isLt; omega⟩ 1)
    (fun i => single (⟨i + 1, by have := i.isLt; omega⟩ : Fin N) ⟨i, by have := i.isLt; omega⟩ 1)
    (fun μ => diagonal fun a => ((q ^ μ a : kˣ) : k))
    (by simp)
    (fun μ ν => by simp [diagonal_mul_diagonal, zpow_add])
    (fun μ i => by
      ext a b
      simp only [diagonal_mul, mul_diagonal, single_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        rw [mul_one, one_mul, ← Units.val_mul, ← zpow_add]
        simp [glLattice]
      · simp)
    (fun μ i => by
      ext a b
      simp only [diagonal_mul, mul_diagonal, single_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        rw [mul_one, one_mul, ← Units.val_mul, ← zpow_add]
        simp [glLattice]
      · simp)
    (fun i => by
      have hne : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := fun e => hq <| by
        rw [pow_two, ← eq_inv_iff_mul_eq_one]
        exact Units.ext (sub_eq_zero.1 e)
      rw [single_mul_single_same, single_mul_single_same, one_mul]
      ext a b
      rcases eq_or_ne a b with rfl | h
      · have hr : (glLattice N).root i a =
            (Pi.single (⟨i, by have := i.isLt; omega⟩ : Fin N) 1 : Fin N → ℤ) a -
            (Pi.single (⟨i + 1, by have := i.isLt; omega⟩ : Fin N) 1 : Fin N → ℤ) a := rfl
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq,
          diagonal_apply_eq, Pi.neg_apply, hr]
        simp only [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, smul_eq_mul, single_apply, and_self,
          pow_one, Pi.single_apply, Fin.ext_iff]
        rw [Units.val_inv_eq_inv_val] at hne
        split_ifs <;>
          first
            | omega
            | (simp [hne]; done)
            | (simp; rw [← neg_sub (q : k), mul_neg, inv_mul_cancel₀ hne])
      · simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_ne _ h, sub_zero, smul_zero,
          single_apply]
        rw [if_neg fun e => h (e.1.symm.trans e.2), if_neg fun e => h (e.1.symm.trans e.2),
          sub_zero])
    (fun i j hij => by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [single_mul_single_of_ne _ _ _ _ (by simpa [Fin.ext_iff] using this),
        single_mul_single_of_ne _ _ _ _ (by simpa [Fin.ext_iff] using this.symm)])
    (fun i j hij => by
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [qSerre]
      refine Finset.sum_eq_zero fun l hl => ?_
      simp only [Finset.mem_range] at hl
      simp only [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanDatum.serreExp, CartanMatrix.A,
        Matrix.of_apply, hij, if_false] at hl ⊢
      split_ifs at hl ⊢ with h
      · rcases l with _ | _ | _ | l <;> try omega
        all_goals simp [pow_two, single_mul_single_of_ne, single_apply, Fin.ext_iff]
        rw [if_neg (by omega)]
        simp
      · obtain ⟨h₁, h₂⟩ := not_or.1 h
        rcases l with _ | _ | l <;> try omega
        all_goals simp [single_mul_single_of_ne, Fin.ext_iff, h₁, h₂])
    (fun i j hij => by
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [qSerre]
      refine Finset.sum_eq_zero fun l hl => ?_
      simp only [Finset.mem_range] at hl
      simp only [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanDatum.serreExp, CartanMatrix.A,
        Matrix.of_apply, hij, if_false] at hl ⊢
      split_ifs at hl ⊢ with h
      · rcases l with _ | _ | _ | l <;> try omega
        all_goals simp [pow_two, single_mul_single_of_ne, single_apply, Fin.ext_iff]
        rw [if_neg (by omega)]
        simp
      · obtain ⟨h₁, h₂⟩ := not_or.1 h
        rcases l with _ | _ | l <;> try omega
        all_goals simp [single_mul_single_of_ne, Fin.ext_iff, Ne.symm h₁, Ne.symm h₂])

end QuantumGroup
