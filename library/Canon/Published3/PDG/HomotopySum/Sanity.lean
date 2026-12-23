import Canon.Lemmas.PDG.Fixture
import Canon.Lemmas.PDG.Homotopy
import Canon.Published3.PDG.HomotopySum

/-!
# Tests for the map of a homotopy

* The null-homotopic maps are the maps of the homotopies of the right degree.
* The map of a homotopy commutes with the differentials. For `p = 2` it is `∂ ∘ h + h ∘ ∂`, and in
  characteristic `p` it is the image of `h` under the power `p - 1` of the differential of the
  linear maps.
* If `∂ b = 1` in the algebra, then `b ^ (p - 1)` gives the map `-1`, so that all modules are
  contractible.
-/

namespace Published3.PDG.HomotopySumSanity

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ}

/-- Property. The maps that are null-homotopic over the ground ring are those of the `k`-linear maps
that lower the degrees by `(p - 1) δ`. -/
theorem isNullHomotopic_iff (M N : PDG.Mod A) (f : M.carrier →ₗ[k] N.carrier) :
    PDG.IsNullHomotopic k f ↔ ∃ h : M.carrier →ₗ[k] N.carrier,
      (∀ i, ∀ m ∈ M.grading i, h m ∈ N.grading (i - ((p : ℤ) - 1) * δ)) ∧
        f = homotopySum M N h := by
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun m => ?_
  rw [homotopySum, LinearMap.sum_apply, ← Finset.sum_range_reflect]
  refine Eq.congr_right (Finset.sum_congr rfl fun i hi => ?_)
  rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))]
  rfl

/-- Property. The map of a homotopy commutes with the differentials. -/
theorem comp_homotopySum (M : PDG.Mod A) (N : PDG.Mod B) (h : M.carrier →ₗ[k] N.carrier) :
    N.d ∘ₗ homotopySum M N h = homotopySum M N h ∘ₗ M.d := by
  let a : ℕ → M.carrier →ₗ[k] N.carrier := fun i => (N.d ^ (p - i)) ∘ₗ h ∘ₗ (M.d ^ i)
  have h0 : a 0 = 0 := by
    show (N.d ^ p) ∘ₗ h ∘ₗ (M.d ^ 0) = 0
    rw [N.pow_eq_zero, LinearMap.zero_comp]
  have hp : a p = 0 := by
    show (N.d ^ (p - p)) ∘ₗ h ∘ₗ (M.d ^ p) = 0
    rw [M.pow_eq_zero, LinearMap.comp_zero, LinearMap.comp_zero]
  have hl : N.d ∘ₗ homotopySum M N h = ∑ i ∈ Finset.range p, a i := by
    refine LinearMap.ext fun m => ?_
    rw [LinearMap.comp_apply, homotopySum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : p - i = p - 1 - i + 1 := by
      have := Finset.mem_range.1 hi
      omega
    show _ = (N.d ^ (p - i)) (h ((M.d ^ i) m))
    rw [this, pow_succ']
    rfl
  have hr : homotopySum M N h ∘ₗ M.d = ∑ i ∈ Finset.range p, a (i + 1) := by
    refine LinearMap.ext fun m => ?_
    rw [LinearMap.comp_apply, homotopySum, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = (N.d ^ (p - (i + 1))) (h ((M.d ^ (i + 1)) m))
    rw [pow_succ, Nat.sub_add_eq, Nat.sub_right_comm]
    rfl
  rw [hl, hr, ← add_zero (∑ i ∈ Finset.range p, a i), ← hp, ← Finset.sum_range_succ,
    Finset.sum_range_succ', h0, add_zero]

/-- Property. For `p = 2` the map of a homotopy is `∂ ∘ h + h ∘ ∂`. -/
theorem homotopySum_two {A B : PDG.Alg k 2 δ} (M : PDG.Mod A) (N : PDG.Mod B)
    (h : M.carrier →ₗ[k] N.carrier) : homotopySum M N h = N.d ∘ₗ h + h ∘ₗ M.d := by
  simp [homotopySum, Finset.sum_range_succ]
  rfl

/-- Property. In characteristic `p` the map of a homotopy `h` is the image of `h` under the power
`p - 1` of the differential `f ↦ ∂ ∘ f - f ∘ ∂` of the linear maps. -/
theorem homotopySum_eq_iterate [Fact p.Prime] [CharP k p] (M : PDG.Mod A) (N : PDG.Mod B)
    (h : M.carrier →ₗ[k] N.carrier) :
    homotopySum M N h = (fun f => N.d ∘ₗ f - f ∘ₗ M.d)^[p - 1] h :=
  PComplex.sum_homotopy_eq_iterate M.d N.d Fact.out (CharP.cast_eq_zero k p) h

/-- Property. If `∂ b = 1` in the algebra, then the multiplication by `b ^ (p - 1)` is a homotopy
from `-1` to `0`. -/
theorem homotopySum_lsmul_pow [Fact p.Prime] [CharP k p] (M : PDG.Mod A) {b : A.carrier}
    (hb : A.d b = 1) : homotopySum M M (Algebra.lsmul k k M.carrier (b ^ (p - 1))) = -1 := by
  have h := PComplex.sum_homotopy_of_commutator_eq_one (Fact.out : p.Prime) (CharP.cast_eq_zero k p)
    M.d (L := Algebra.lsmul k k M.carrier b) (LinearMap.ext fun m => by
      show M.d (b • m) - b • M.d m = m
      rw [M.leibniz, hb, one_smul, add_sub_cancel_right])
  rw [← h, homotopySum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, map_pow]

end Published3.PDG.HomotopySumSanity
