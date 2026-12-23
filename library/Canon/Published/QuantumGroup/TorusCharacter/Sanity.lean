import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Published.QuantumGroup.TorusCharacter
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.IntegralForm
import Canon.QuantumGroup.WeightModule

/-!
# Tests for the characters of the torus part

The character of the weight `λ` gives the action of the torus part on every vector of weight `λ`.
For the root lattice and the weight with coordinates `m` in the fundamental weights its value at
`K_i` is `q_i ^ (m_i)`.  If `q` is not a root of unity, different weights have different
characters.  The character with `K_μ ↦ ±1` of the generic quantum group is not given by a weight,
and a character of a weight that is not orthogonal to every simple root does not extend to the
whole quantum group.
-/

namespace Published.QuantumGroup.TorusCharacterSanity

open _root_.QuantumGroup

variable {I Λ k : Type*} [AddCommGroup Λ] [Field k] {C : CartanDatum I} (q : kˣ)
  (R : LatticeDatum C Λ)

/-- The generators `K_μ` lie in the torus part. -/
theorem K_mem (μ : Λ) : Uq.K k q R μ ∈ Uq.cartanPart k q R :=
  Algebra.subset_adjoin ⟨μ, rfl⟩

/-- The value of the character at `K_μ` is `q ^ (wt μ)`. -/
theorem torusCharacter_K (wt : Λ →+ ℤ) (μ : Λ) :
    torusCharacter q R wt ⟨Uq.K k q R μ, K_mem q R μ⟩ = ((q ^ wt μ : kˣ) : k) :=
  (existsUnique_torusCharacter q R wt).choose_spec.1 μ

/-- The torus part acts on the vectors of weight `wt` of a module through the character. -/
theorem smul_eq_torusCharacter_smul {V : Type*} [AddCommGroup V] [Module k V]
    [Module (Uq k q R) V] [IsScalarTower k (Uq k q R) V] {wt : Λ →+ ℤ} {v : V}
    (hv : v ∈ weightSpace q R V wt) (u : Uq.cartanPart k q R) :
    (u : Uq k q R) • v = torusCharacter q R wt u • v := by
  refine Algebra.adjoin_induction (s := Set.range (Uq.K k q R))
    (p := fun x hx => x • v = torusCharacter q R wt ⟨x, hx⟩ • v) ?_ (fun r => ?_)
    (fun x y hx hy ihx ihy => ?_) (fun x y hx hy ihx ihy => ?_) u.2
  · rintro _ ⟨μ, rfl⟩
    exact (hv μ).trans (congrArg (· • v) (torusCharacter_K q R wt μ).symm)
  · exact (algebraMap_smul (Uq k q R) r v).trans
      (congrArg (· • v) ((torusCharacter q R wt).commutes r).symm)
  · rw [add_smul, ihx, ihy, ← add_smul]
    exact congrArg (· • v) (map_add (torusCharacter q R wt) ⟨x, hx⟩ ⟨y, hy⟩).symm
  · rw [mul_smul, ihy, smul_comm, ihx, smul_comm, ← mul_smul]
    exact congrArg (· • v) (map_mul (torusCharacter q R wt) ⟨x, hx⟩ ⟨y, hy⟩).symm

/-- For the root lattice and the weight `∑ m_i ϖ_i` the value at `K_i` is `q_i ^ (m_i)`, where
`q_i = q ^ d i`. -/
theorem torusCharacter_weight (C : CartanDatum I) (m : I → ℤ) (i : I) :
    torusCharacter q (RootDatum.rootLattice C) (C.weight m)
        ⟨Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1), K_mem q _ _⟩ =
      (((q ^ C.d i) ^ m i : kˣ) : k) := by
  rw [torusCharacter_K, ← zpow_natCast q, ← zpow_mul]
  simp [CartanDatum.weight]

/-- For the generic quantum `𝔰𝔩₂` and the fundamental weight the value at `K` is `q`. -/
theorem torusCharacter_slTwo :
    torusCharacter (genericParameter ℚ) (RootDatum.rootLattice CartanDatum.slTwo)
      (CartanDatum.slTwo.weight 1) ⟨Uq.K _ _ _ (Finsupp.single 0 1), K_mem _ _ _⟩ =
        RatFunc.X := by
  have hd : CartanDatum.slTwo.d 0 = 1 := rfl
  rw [torusCharacter_weight, hd, pow_one, Pi.one_apply, zpow_one]
  rfl

/-- If `q` is not a root of unity, different weights have different characters. -/
theorem torusCharacter_injective (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) :
    Function.Injective (torusCharacter q R) := by
  intro wt wt' h
  ext μ
  have h1 := AlgHom.congr_fun h ⟨Uq.K k q R μ, K_mem q R μ⟩
  rw [torusCharacter_K, torusCharacter_K, Units.val_inj] at h1
  exact sub_eq_zero.mp (hq _ (by rw [zpow_sub, h1, mul_inv_cancel]))

/-- The character of the torus part with `K_μ ↦ (-1) ^ s μ` is not given by a weight, if `s` takes
an odd value and `-1` is no power of `q`. -/
theorem signHom_comp_val_ne (hq : ∀ n : ℤ, q ^ n ≠ -1) (s : Λ →+ ℤ) {μ : Λ} (hμ : Odd (s μ))
    (wt : Λ →+ ℤ) :
    (Uq.signHom q R s).comp (Uq.cartanPart k q R).val ≠ torusCharacter q R wt := by
  intro h
  have h1 := AlgHom.congr_fun h ⟨Uq.K k q R μ, K_mem q R μ⟩
  rw [torusCharacter_K, AlgHom.comp_apply, Subalgebra.val_apply, Uq.signHom_K, Units.val_inj,
    hμ.neg_one_zpow] at h1
  exact hq _ h1.symm

/-- If `q` is not a root of unity, the character of a weight that is not orthogonal to a simple
root is not the restriction of an algebra map from the whole quantum group. -/
theorem comp_val_ne_torusCharacter (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (wt : Λ →+ ℤ) {i : I}
    (hi : wt (R.root i) ≠ 0) (φ : Uq k q R →ₐ[k] k) :
    φ.comp (Uq.cartanPart k q R).val ≠ torusCharacter q R wt := by
  intro h
  have h1 : ∀ μ, φ (Uq.K k q R μ) = ((q ^ wt μ : kˣ) : k) := fun μ =>
    (AlgHom.congr_fun h ⟨Uq.K k q R μ, K_mem q R μ⟩).trans (torusCharacter_K q R wt μ)
  have h2 := congrArg φ (Uq.E_mul_F_sub (k := k) (q := q) (R := R) i)
  rw [map_sub, map_mul, map_mul, mul_comm, sub_self, map_smul, map_sub, h1, h1, smul_eq_mul,
    eq_comm, mul_eq_zero, inv_eq_zero, sub_eq_zero, sub_eq_zero, Units.val_inj, Units.val_inj,
    map_neg] at h2
  obtain h3 | h3 := h2
  · exact val_sub_val_inv_ne_zero (q ^ C.d i) (pow_zpow_eq_one q hq (C.d_pos i).ne')
      (sub_eq_zero.mpr (congrArg Units.val h3))
  · have h4 := hq (wt (R.root i) - -wt (R.root i)) (by rw [zpow_sub, h3, mul_inv_cancel])
    omega

end Published.QuantumGroup.TorusCharacterSanity
