/-
One-dimensional representations of a quantum group given by a weight that vanishes on the coroots.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Published3.QuantumGroup.WeightRep

/-!
# One-dimensional representations of a quantum group

A weight `x` on which every simple coroot vanishes is a character of the reductive group, and the
quantum group acts on a line of weight `x`: the element `K_μ` as `q ^ ⟨μ, x⟩`, the `E_i` and the
`F_i` by zero.  For `x = 0` this is the trivial representation, and for the general linear group the
powers of the determinant are of this kind.

## Main definitions

* `Published3.QuantumGroup.WeightRep.characterLine`: the line as a weight representation.
* `Published3.QuantumGroup.characterLine`: the line as a representation of Lusztig's integral form.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The **one-dimensional weight representation** of a weight `x` with `⟨h i, x⟩ = 0` for every `i`:
the module `k`, all of it of weight `x`, on which the `E_i` and the `F_i` act by zero.

See more: standard textbooks -/
def WeightRep.characterLine {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
    {h : I → X →+ ℤ} (D : ∀ i j, h i (α j) = C.cartan i j) (k : Type u) [CommRing k] (q : kˣ)
    {x : X} (hx : ∀ i, h i x = 0) : WeightRep D k q where
  V := k
  weight := singleDegree k k x
  iSupIndep_weight := iSupIndep_singleDegree k k x
  iSup_weight := iSup_singleDegree k k x
  E _ := 0
  F _ := 0
  E_mem _ _ _ _ := zero_mem _
  F_mem _ _ _ _ := zero_mem _
  lie_self i y v hv := by
    by_cases hy : y = x
    · rw [hy, hx i, qInt_zero, zero_smul, sub_self]
    · rw [eq_zero_of_mem_singleDegree k k hy hv, smul_zero, sub_self]
  lie_of_ne _ _ _ := rfl
  serre_E _ _ _ := by simp [qSerre]
  serre_F _ _ _ := by simp [qSerre]

/-- The **one-dimensional representation** of Lusztig's integral form of the quantum group of a
connected reductive group `G` given by a character of `G`, that is, by a weight `x` with
`⟨x, α_i^∨⟩ = 0` for every simple coroot: the module `k`, all of it of weight `x`, on which `K_μ`
acts as `q ^ ⟨x, μ⟩` and the divided powers `E_i^(r)` and `F_i^(r)` with `r ≠ 0` by zero.

See more: standard textbooks -/
def characterLine {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ) {x : Λ}
    (hx : ∀ i, G.coroot i x = 0) : FreeLusztigRep G k q :=
  ⟨LusztigRep.ofCharacter G k q hx k, inferInstanceAs (Module.Finite k k),
    inferInstanceAs (Module.Free k k)⟩

end Published3.QuantumGroup

end
