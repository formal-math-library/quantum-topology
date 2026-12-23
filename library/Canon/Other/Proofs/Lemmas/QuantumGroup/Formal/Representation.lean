import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup

/-!
# Representations of the quantum group over formal power series by matrices

A representation of `U_ℏ` on `k[[ℏ]]^n` is given on the symbols, as a series of matrices, and
kills the relations.

## Main definitions

* `Canon.FormalQuantumGroup.MatrixRep`: such representations.
* `Canon.FormalQuantumGroup.MatrixRep.toHom`: the homomorphism out of `U_ℏ`.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

/-- A representation of `U_ℏ` on `k[[ℏ]]^n`: an action of the symbols by series of matrices which
kills the relators. -/
structure MatrixRep (a : I → I → ℤ) (d : I → kˣ) (n : ℕ) where
  /-- The action of the symbols. -/
  action : Free I k →ₐ[k] PowerSeries (Matrix (Fin n) (Fin n) k)
  /-- The relators act as zero. -/
  rel : ∀ r, Rel d a r → HAdic.extend action r = 0

namespace MatrixRep

variable {a : I → I → ℤ} {d : I → kˣ} {n : ℕ} (φ : MatrixRep a d n)

/-- The continuous extension of a representation kills the ideal of relations. -/
theorem extend_eq_zero {x : PowerSeries (Free I k)} (hx : x ∈ definingIdeal a d) :
    HAdic.extend φ.action x = 0 := by
  refine HAdic.map_eq_zero_of_mem_closedSpan (HAdic.extend φ.action).toRingHom φ.rel
    (fun N m hm ↦ ?_) hx
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, HAdic.coeff_extend]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have := Finset.mem_antidiagonal.1 hp
  rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
  simp

/-- The representation as a homomorphism out of the quantum group. -/
def toHom : FormalQuantumGroup a d →ₐ[k] PowerSeries (Matrix (Fin n) (Fin n) k) where
  toFun := Quotient.lift (HAdic.extend φ.action) fun x y h ↦ by
    rw [← sub_eq_zero, ← map_sub]
    exact φ.extend_eq_zero ((TwoSidedIdeal.rel_iff _ _ _).1 h)
  map_one' := map_one (HAdic.extend φ.action)
  map_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    exact map_mul (HAdic.extend φ.action) x y
  map_zero' := map_zero (HAdic.extend φ.action)
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    exact map_add (HAdic.extend φ.action) x y
  commutes' c := (HAdic.extend φ.action).commutes c

/-- The homomorphism at the class of a series is the extension of the action. -/
@[simp] theorem toHom_mk (x : PowerSeries (Free I k)) :
    φ.toHom (FormalQuantumGroup.mk a d x) = HAdic.extend φ.action x := rfl

end MatrixRep

end Canon.FormalQuantumGroup

end
