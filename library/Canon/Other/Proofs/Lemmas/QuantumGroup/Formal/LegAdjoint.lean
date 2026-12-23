import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps

/-!
# Elements of the tensor powers of `U_√ℏ` fixed by the adjoint action

The generators act on a completed tensor power through the iterated comultiplication and the
adjoint action in each leg. An element is fixed when they act on it by the counit, which is zero
on them: `∑ⱼ K_{<j} (ad Eᵢ)ⱼ x K_{<j}⁻¹ = 0`, and likewise for `Fᵢ` and `Hᵢ`.

## Main definitions

* `Canon.FormalQuantumGroup.legsProduct`: one element of `U_ℏ` in each of some legs.
* `Canon.FormalQuantumGroup.IsAdjointFixed`: the fixed elements.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {n : ℕ}

/-- The element `u` in each of the legs in `L`, multiplied in the order of `L`. -/
def legsProduct (a : I → I → ℤ) (d : I → kˣ) (L : List (Fin n)) (u : FormalQuantumGroup a d) :
    RootPower a d n :=
  (L.map fun l ↦ rootLeg a d l u).prod

/-- The element `K_i ^ ±1` of `U_ℏ`, at the sign of `up`. -/
def kElement (a : I → I → ℤ) (d : I → kˣ) (i : I) (up : Bool) : FormalQuantumGroup a d :=
  FormalQuantumGroup.mk a d (kSeries d i (if up then freeH i else -freeH i))

/-- The adjoint action of the generators, through the iterated comultiplication, vanishes on `x`:
for `E i` the leg `j` has `ad (E i)` and the legs before it `ad (K i)`, for `F i` the leg `j` has
`ad (F i)` and the legs after it `ad (K i)⁻¹`. -/
structure IsAdjointFixed (a : I → I → ℤ) (d : I → kˣ) (x : RootPower a d n) : Prop where
  adjoint_H : ∀ i, ∑ j, (rootLeg a d j (H a d i) * x - x * rootLeg a d j (H a d i)) = 0
  adjoint_E : ∀ i, ∑ j, legsProduct a d ((List.finRange n).filter (· < j)) (kElement a d i true) *
      (rootLeg a d j (E a d i) * x - rootLeg a d j (kElement a d i true) * x *
        rootLeg a d j (kElement a d i false * E a d i)) *
      legsProduct a d ((List.finRange n).filter (· < j)) (kElement a d i false) = 0
  adjoint_F : ∀ i, ∑ j, legsProduct a d ((List.finRange n).filter (j < ·)) (kElement a d i false) *
      (rootLeg a d j (F a d i) * x * rootLeg a d j (kElement a d i true) -
        x * rootLeg a d j (F a d i * kElement a d i true)) *
      legsProduct a d ((List.finRange n).filter (j < ·)) (kElement a d i true) = 0

end Canon.FormalQuantumGroup

end
