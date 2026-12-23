/-
Tests for weight spaces, type 1 modules, highest weight modules and characters of `U_q(𝔤)`.
-/
import Canon.QuantumGroup.WeightModule
import Canon.QuantumGroup.Verma
import Canon.QuantumGroup.RestrictedWeight
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.Lemmas.QuantumGroup.HighestWeight.TensorCharacter
import Canon.Lemmas.QuantumGroup.HighestWeight.Weights
import Canon.Lemmas.QuantumGroup.WeightBasis
import Canon.RootSystem.Alcove
import Canon.RootSystem.Witnesses.SmallRank
import Canon.Lemmas.QuantumGroup.TypeOne
import Mathlib

/-!
# Tests for weight modules of `U_q(𝔤)`

* Dominant weights and the weight with given coordinates: values, the link with the coordinates
  of `Canon.RootSystem`.
* The trivial module, the sign modules and the Weyl modules of a quantum group of rank one:
  their weight spaces, highest weight vectors and characters.
* Highest weight modules over the root lattice datum: they are of type 1, their weights lie below
  the highest weight, whose weight space is a line, and the highest weight is unique.
* The character is additive in short exact sequences and multiplicative on tensor products; in
  the tensor square of the module of dimension two of quantum `𝔰𝔩₂` the weight `0` has
  multiplicity two.
* The highest weight modules of a given highest weight are the non-zero quotients of the Verma
  module; in rank one the Verma module of a dominant weight is neither simple nor
  finite-dimensional.
* Link with the weight spaces and type 1 representations of the restricted quantum group.
* Rank two: the vector module of quantum `𝔰𝔩₃`, its three weight lines, its highest weight
  vectors and its character, which is not invariant under `wt ↦ -wt`.
-/

namespace QuantumGroup

namespace WeightModuleSanity

/-! ### Dominant weights -/

section Dominant

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The zero weight is dominant, and the sum of two dominant weights is dominant. -/
theorem isDominant_zero_and_add :
    R.IsDominant 0 ∧
      ∀ wt wt' : Λ →+ ℤ, R.IsDominant wt → R.IsDominant wt' → R.IsDominant (wt + wt') := by
  refine ⟨fun _ => ⟨0, by simp⟩, fun wt wt' h h' i => ?_⟩
  obtain ⟨n, hn⟩ := h i
  obtain ⟨m, hm⟩ := h' i
  refine ⟨n + m, ?_⟩
  rw [AddMonoidHom.add_apply, hn, hm]
  push_cast
  ring

/-- A weight is dominant exactly when its value on every simple root `root i` is a multiple of
the symmetrizer `d i` and is not negative. -/
theorem isDominant_iff_dvd_and_nonneg (wt : Λ →+ ℤ) :
    R.IsDominant wt ↔ ∀ i, (C.d i : ℤ) ∣ wt (R.root i) ∧ 0 ≤ wt (R.root i) := by
  have hd : ∀ i, (0 : ℤ) < C.d i := fun i => by exact_mod_cast C.d_pos i
  constructor
  · intro h i
    obtain ⟨n, hn⟩ := h i
    exact ⟨⟨n, hn⟩, by rw [hn]; exact mul_nonneg (hd i).le (Int.natCast_nonneg n)⟩
  · intro h i
    obtain ⟨⟨m, hm⟩, h0⟩ := h i
    have hm0 : 0 ≤ m := by
      rw [hm] at h0
      exact nonneg_of_mul_nonneg_right h0 (hd i)
    exact ⟨m.toNat, by rw [hm, Int.toNat_of_nonneg hm0]⟩

/-- The opposite of a dominant weight is dominant only if the weight vanishes on every simple
root. -/
theorem isDominant_neg_iff {wt : Λ →+ ℤ} (h : R.IsDominant wt) :
    R.IsDominant (-wt) ↔ ∀ i, wt (R.root i) = 0 := by
  rw [isDominant_iff_dvd_and_nonneg]
  rw [isDominant_iff_dvd_and_nonneg] at h
  constructor
  · intro h' i
    have h1 := (h i).2
    have h2 := (h' i).2
    rw [AddMonoidHom.neg_apply] at h2
    omega
  · intro h' i
    rw [AddMonoidHom.neg_apply, h' i]
    simp

/-- The simple root `α_j`, as the weight `R.pairing j`, is dominant exactly when the `j`-th
column of the Cartan matrix has no negative entry. -/
theorem isDominant_pairing_iff (j : I) :
    R.IsDominant (R.pairing j) ↔ ∀ i, 0 ≤ C.cartan i j := by
  have hd : ∀ i, (0 : ℤ) < C.d i := fun i => by exact_mod_cast C.d_pos i
  rw [isDominant_iff_dvd_and_nonneg]
  constructor
  · intro h i
    have h1 := (h i).2
    rw [R.pairing_root] at h1
    exact nonneg_of_mul_nonneg_right h1 (hd i)
  · intro h i
    rw [R.pairing_root]
    exact ⟨Dvd.intro _ rfl, mul_nonneg (hd i).le (h i)⟩

/-- In rank one, with symmetrizer `d`, the weight taking the value `m` on the simple root is
dominant exactly when `m` is a non-negative multiple of `d`. -/
theorem isDominant_rankOne_iff (d : ℕ) (hd : 0 < d) (m : ℤ) :
    (RootDatum.rootLattice (CartanDatum.rankOne d hd)).IsDominant
        (m • Finsupp.applyAddHom ()) ↔ (d : ℤ) ∣ m ∧ 0 ≤ m := by
  rw [isDominant_iff_dvd_and_nonneg]
  have e : (m • (Finsupp.applyAddHom () : (Unit →₀ ℤ) →+ ℤ))
      ((RootDatum.rootLattice (CartanDatum.rankOne d hd)).root ()) = m := by
    simp
  constructor
  · intro h
    have := h ()
    rwa [e] at this
  · intro h i
    rw [e]
    exact h

/-- For the rank one datum with symmetrizer `1`, the fundamental weight, which takes the value
`1` on the simple root, is dominant. -/
theorem isDominant_rankOne_fundamental :
    (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)).IsDominant
      (Finsupp.applyAddHom ()) := by
  have h := (isDominant_rankOne_iff 1 Nat.one_pos 1).mpr ⟨by simp, by simp⟩
  rwa [one_smul] at h

/-- For the rank one datum with symmetrizer `1`, the opposite of the fundamental weight is not
dominant. -/
theorem not_isDominant_rankOne_neg_fundamental :
    ¬ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)).IsDominant
      (-Finsupp.applyAddHom ()) := by
  intro h
  have h1 : (-(Finsupp.applyAddHom () : (Unit →₀ ℤ) →+ ℤ)) =
      (-1 : ℤ) • (Finsupp.applyAddHom () : (Unit →₀ ℤ) →+ ℤ) := by simp
  rw [h1, isDominant_rankOne_iff] at h
  omega

/-- For the rank one datum with symmetrizer `2`, the weight taking the value `1` on the simple
root is not integral, hence not dominant, while the one taking the value `2` is dominant. -/
theorem isDominant_rankOne_two :
    ¬ (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos)).IsDominant
        (Finsupp.applyAddHom ()) ∧
      (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos)).IsDominant
        ((2 : ℤ) • Finsupp.applyAddHom ()) := by
  constructor
  · intro h
    have h1 : (Finsupp.applyAddHom () : (Unit →₀ ℤ) →+ ℤ) =
        (1 : ℤ) • (Finsupp.applyAddHom () : (Unit →₀ ℤ) →+ ℤ) := by simp
    rw [h1, isDominant_rankOne_iff] at h
    omega
  · rw [isDominant_rankOne_iff]
    exact ⟨by simp, by simp⟩

end Dominant

/-! ### The weight with given coordinates -/

section Weight

variable {I : Type*} (C : CartanDatum I)

/-- The value of the weight with coordinates `x` on a multiple of a simple root. -/
theorem weight_single (x : I → ℤ) (i : I) (m : ℤ) :
    C.weight x (Finsupp.single i m) = m * ((C.d i : ℤ) * x i) := by
  simp [CartanDatum.weight]

/-- The value of the weight with coordinates `x` on the `i`-th simple root is `d i * x i`. -/
theorem weight_root (x : I → ℤ) (i : I) :
    C.weight x ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * x i := by
  have h := weight_single C x i 1
  rwa [one_mul] at h

/-- The value of the weight with coordinates `x` on a general element of the root lattice. -/
theorem weight_apply (x : I → ℤ) (μ : I →₀ ℤ) :
    C.weight x μ = μ.sum fun i m => m * ((C.d i : ℤ) * x i) := by
  rw [CartanDatum.weight, Finsupp.liftAddHom_apply]
  refine Finsupp.sum_congr fun i _ => ?_
  simp

/-- The weight with coordinates `x` is the pairing with `x` for the invariant form of
`Canon.RootSystem`. -/
theorem weight_eq_form [Fintype I] (x : I → ℤ) (μ : I →₀ ℤ) :
    C.weight x μ = C.form μ x := by
  rw [weight_apply, CartanDatum.form, Finsupp.sum_fintype]
  intro i
  simp

/-- The weight depends additively on its coordinates. -/
theorem weight_add (x y : I → ℤ) : C.weight (x + y) = C.weight x + C.weight y := by
  ext i
  simp [CartanDatum.weight, mul_add]

/-- A weight determines its coordinates. -/
theorem weight_injective : Function.Injective C.weight := by
  intro x y h
  funext i
  have h1 := weight_root C x i
  rw [h, weight_root] at h1
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  exact (mul_left_cancel₀ hd h1).symm

/-- The simple root `α_j`, whose coordinates form the `j`-th column of the Cartan matrix, is the
weight `pairing j` of the root lattice datum. -/
theorem weight_simpleRoot (j : I) :
    C.weight (C.simpleRoot j) = (RootDatum.rootLattice C).pairing j := by
  ext i
  simp [CartanDatum.weight, CartanDatum.simpleRoot, RootDatum.rootLattice]

/-- The simple root `α_i` has square length `(α_i | α_i) = 2 d i` for the form that defines the
weights: the weight of `α_i` takes the value `2 d i` on `α_i`. -/
theorem weight_simpleRoot_root (i : I) :
    C.weight (C.simpleRoot i) ((RootDatum.rootLattice C).root i) = 2 * (C.d i : ℤ) := by
  rw [weight_root]
  simp [CartanDatum.simpleRoot, C.cartan_diag, mul_comm]

/-- At an index with symmetrizer `1`, a short root for the minimal symmetrizer, the simple root
has square length 2 and the value of a weight on it is the coordinate itself,
`(α_i | λ) = ⟨λ, α_i^∨⟩`: the normalisation of the sources. -/
theorem weight_root_of_d_eq_one (x : I → ℤ) {i : I} (hi : C.d i = 1) :
    C.weight (C.simpleRoot i) ((RootDatum.rootLattice C).root i) = 2 ∧
      C.weight x ((RootDatum.rootLattice C).root i) = x i := by
  rw [weight_simpleRoot_root, weight_root, hi]
  simp

/-- The fundamental weight `ϖ_j` is the weight with coordinates `Pi.single j 1`: its pairing
`(α_i, ϖ_j)` with the simple root `α_i` is `d i` for `i = j` and `0` otherwise. -/
theorem weight_fundamental_root [DecidableEq I] (i j : I) :
    C.weight (Pi.single j 1) ((RootDatum.rootLattice C).root i) =
      if i = j then (C.d i : ℤ) else 0 := by
  rw [weight_root]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The coordinates of a weight are its pairings with the simple coroots,
`x i = ⟨λ, α_i^∨⟩ = 2 (α_i, λ) / (α_i, α_i)`: here in the form
`x i * (α_i, α_i) = 2 * (α_i, λ)`. -/
theorem coord_mul_weight_simpleRoot_root (x : I → ℤ) (i : I) :
    x i * C.weight (C.simpleRoot i) ((RootDatum.rootLattice C).root i) =
      2 * C.weight x ((RootDatum.rootLattice C).root i) := by
  rw [weight_simpleRoot_root, weight_root]
  ring

/-- The square lengths `(α_i, α_i)` of the simple roots are positive even integers, and
`(α_i, α_j) ≤ 0` for `i ≠ j`. -/
theorem weight_simpleRoot_root_sign (i j : I) :
    0 < C.weight (C.simpleRoot i) ((RootDatum.rootLattice C).root i) ∧
      Even (C.weight (C.simpleRoot i) ((RootDatum.rootLattice C).root i)) ∧
      (i ≠ j → C.weight (C.simpleRoot j) ((RootDatum.rootLattice C).root i) ≤ 0) := by
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [weight_simpleRoot_root]
    omega
  · rw [weight_simpleRoot_root]
    exact even_two_mul _
  · rw [weight_root]
    exact mul_nonpos_of_nonneg_of_nonpos hd.le (C.cartan_nonpos i j h)

/-- Example: for the datum of type `B₂` with its minimal symmetrizer `(2, 1)`, the weights give
the form of the sources, normalised at the short root.  The simple roots are the columns
`(2, -2)` and `(-1, 2)` of the Cartan matrix; the long root has square length `4`, the short root
`2`, and their product is `-2`. -/
theorem weight_typeB2_roots :
    CartanDatum.Witness.typeB2.weight ![2, -2] (Finsupp.single 0 1) = 4 ∧
      CartanDatum.Witness.typeB2.weight ![-1, 2] (Finsupp.single 1 1) = 2 ∧
      CartanDatum.Witness.typeB2.weight ![-1, 2] (Finsupp.single 0 1) = -2 ∧
      CartanDatum.Witness.typeB2.weight ![2, -2] (Finsupp.single 1 1) = -2 := by
  simp [CartanDatum.Witness.typeB2]

/-- Example: for the datum of type `B₂` with its minimal symmetrizer `(2, 1)`, the fundamental
weights pair with the simple roots by `(α_i | ϖ_j) = d i` for `i = j` and `0` otherwise. -/
theorem weight_typeB2_fundamental :
    CartanDatum.Witness.typeB2.weight ![1, 0] (Finsupp.single 0 1) = 2 ∧
      CartanDatum.Witness.typeB2.weight ![0, 1] (Finsupp.single 1 1) = 1 ∧
      CartanDatum.Witness.typeB2.weight ![1, 0] (Finsupp.single 1 1) = 0 ∧
      CartanDatum.Witness.typeB2.weight ![0, 1] (Finsupp.single 0 1) = 0 := by
  simp [CartanDatum.Witness.typeB2]

/-- The weights with coordinates are exactly the integral weights of the root lattice datum:
those whose value on each simple root `α_i` is a multiple of `d i`. -/
theorem exists_weight_eq_iff (wt : (I →₀ ℤ) →+ ℤ) :
    (∃ x, wt = C.weight x) ↔ ∀ i, (C.d i : ℤ) ∣ wt ((RootDatum.rootLattice C).root i) := by
  constructor
  · rintro ⟨x, rfl⟩ i
    rw [weight_root]
    exact Dvd.intro _ rfl
  · intro h
    refine ⟨fun i => wt (Finsupp.single i 1) / (C.d i : ℤ), ?_⟩
    ext i
    show wt (Finsupp.single i 1) = C.weight _ (Finsupp.single i 1)
    rw [weight_single, one_mul]
    exact (Int.mul_ediv_cancel' (h i)).symm

/-- The weight with coordinates `x` is dominant exactly when all the coordinates are
non-negative, that is, when `x` is dominant in the sense of `Canon.RootSystem`. -/
theorem isDominant_weight_iff [Fintype I] (x : I → ℤ) :
    (RootDatum.rootLattice C).IsDominant (C.weight x) ↔ C.IsDominant x := by
  have hd : ∀ i, (0 : ℤ) < C.d i := fun i => by exact_mod_cast C.d_pos i
  rw [isDominant_iff_dvd_and_nonneg]
  constructor
  · intro h i
    have h1 := (h i).2
    rw [weight_root] at h1
    exact nonneg_of_mul_nonneg_right h1 (hd i)
  · intro h i
    rw [weight_root]
    exact ⟨Dvd.intro _ rfl, mul_nonneg (hd i).le (h i)⟩


/-- On the root lattice the dominant weights are the `μ ↦ (μ | λ)` of exactly one dominant
integral weight `λ`, given by its coordinates `⟨λ, α_i^∨⟩`. -/
theorem isDominant_rootLattice_iff_existsUnique [Fintype I] (wt : (I →₀ ℤ) →+ ℤ) :
    (RootDatum.rootLattice C).IsDominant wt ↔ ∃! x, C.IsDominant x ∧ C.weight x = wt := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (exists_weight_eq_iff C wt).mpr fun i => ⟨_, (h i).choose_spec⟩
    refine ⟨x, ⟨(isDominant_weight_iff C x).mp (hx ▸ h), hx.symm⟩, fun y hy => funext fun i => ?_⟩
    have e := DFunLike.congr_fun (hy.2.trans hx) ((RootDatum.rootLattice C).root i)
    rw [weight_root, weight_root] at e
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (C.d_pos i).ne') e
  · rintro ⟨x, ⟨hx, rfl⟩, -⟩
    exact (isDominant_weight_iff C x).mpr hx

/-- On any lattice a weight is dominant exactly when its restriction along the map from the root
lattice is. -/
theorem isDominant_iff_comp_rootLattice {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
    (wt : Λ →+ ℤ) :
    R.IsDominant wt ↔ (RootDatum.rootLattice C).IsDominant
      (wt.comp (Finsupp.liftAddHom fun i => zmultiplesHom Λ (R.root i))) := by
  refine forall_congr' fun i => ?_
  simp [RootDatum.rootLattice]

end Weight

/-! ### General properties -/

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- `E i` raises the weight by the simple root `α_i`, which is the weight `R.pairing i`. -/
theorem E_smul_mem_weightSpace_add {wt : Λ →+ ℤ} {v : V} (hv : v ∈ weightSpace q R V wt)
    (i : I) : Uq.E k q R i • v ∈ weightSpace q R V (wt + R.pairing i) :=
  E_smul_mem_weightSpace hv i

/-- `F i` lowers the weight by the simple root `α_i`, which is the weight `R.pairing i`. -/
theorem F_smul_mem_weightSpace_sub {wt : Λ →+ ℤ} {v : V} (hv : v ∈ weightSpace q R V wt)
    (i : I) : Uq.F k q R i • v ∈ weightSpace q R V (wt - R.pairing i) :=
  F_smul_mem_weightSpace hv i

/-- If `q` is not a root of unity, the weight spaces of two different weights meet in `0`. -/
theorem weightSpace_disjoint (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {wt wt' : Λ →+ ℤ}
    (h : wt ≠ wt') : Disjoint (weightSpace q R V wt) (weightSpace q R V wt') :=
  disjoint_iff.mpr (weightSpace_inf_eq_bot_of_ne hq h)

/-- For the root lattice datum, the weight space of the weight with coordinates `x` consists of
the vectors on which each `K_i` acts as `q_i ^ (x i)`, where `q_i = q ^ (d i)`. -/
theorem mem_weightSpace_weight_iff {W : Type*} [AddCommGroup W] [Module k W]
    [Module (Uq k q (RootDatum.rootLattice C)) W]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) W] (x : I → ℤ) (v : W) :
    v ∈ weightSpace q (RootDatum.rootLattice C) W (C.weight x) ↔
      ∀ i, Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) • v =
        (((q ^ C.d i) ^ x i : kˣ) : k) • v := by
  rw [mem_weightSpace_rootLattice_iff]
  refine forall_congr' fun i => ?_
  rw [weight_single, one_mul, zpow_mul, zpow_natCast]

/-- For the root lattice datum, a module is of type 1 exactly when it is spanned by the vectors
on which every `K_i` acts as a power `q_i ^ (m i)` of `q_i = q ^ (d i)`. -/
theorem isTypeOne_iff_span {W : Type*} [AddCommGroup W] [Module k W]
    [Module (Uq k q (RootDatum.rootLattice C)) W]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) W] :
    IsTypeOne q (RootDatum.rootLattice C) W ↔
      Submodule.span k {v : W | ∃ m : I → ℤ, ∀ i,
        Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) • v =
          (((q ^ C.d i) ^ m i : kˣ) : k) • v} = ⊤ := by
  rw [isTypeOne_rootLattice_iff]
  have e : ∀ (m : I → ℤ) (i : I), ((q ^ ((C.d i : ℤ) * m i) : kˣ) : k) =
      (((q ^ C.d i) ^ m i : kˣ) : k) := by
    intro m i
    rw [zpow_mul, zpow_natCast]
  simp only [e]

/-- The zero vector is not a highest weight vector. -/
theorem not_isHighestWeightVector_zero (wt : Λ →+ ℤ) :
    ¬ IsHighestWeightVector q R V wt 0 := fun h => h.1 rfl

/-- If `q` is not a root of unity, a highest weight vector has only one weight. -/
theorem isHighestWeightVector_weight_unique (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {wt wt' : Λ →+ ℤ} {v : V} (h : IsHighestWeightVector q R V wt v)
    (h' : IsHighestWeightVector q R V wt' v) : wt = wt' := by
  by_contra hne
  have h0 : v ∈ weightSpace q R V wt ⊓ weightSpace q R V wt' := ⟨h.2.1, h'.2.1⟩
  rw [weightSpace_inf_eq_bot_of_ne hq hne] at h0
  exact h.1 ((Submodule.mem_bot k).mp h0)

/-- On a highest weight vector of weight `wt`, the operator `E_i F_i` acts as the scalar
`(q ^ m - q ^ (-m)) / (q_i - q_i⁻¹)`, where `m = wt (root i)` and `q_i = q ^ (d i)`. -/
theorem E_smul_F_smul_of_isHighestWeightVector {wt : Λ →+ ℤ} {v : V}
    (h : IsHighestWeightVector q R V wt v) (i : I) :
    Uq.E k q R i • Uq.F k q R i • v =
      ((((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹ *
        (((q ^ wt (R.root i) : kˣ) : k) - ((q ^ (-wt (R.root i)) : kˣ) : k))) • v := by
  have h1 : Uq.E k q R i • Uq.F k q R i • v =
      (Uq.E k q R i * Uq.F k q R i - Uq.F k q R i * Uq.E k q R i) • v := by
    rw [sub_smul, mul_smul, mul_smul, h.2.2 i, smul_zero, sub_zero]
  rw [h1, Uq.E_mul_F_sub, smul_assoc, sub_smul, h.2.1 (R.root i), h.2.1 (-R.root i), map_neg,
    ← sub_smul, smul_smul]

/-- Isomorphic modules have the same character. -/
theorem character_congr {W : Type*} [AddCommGroup W] [Module k W] [Module (Uq k q R) W]
    [IsScalarTower k (Uq k q R) W] (e : V ≃ₗ[Uq k q R] W) :
    character q R V = character q R W :=
  _root_.QuantumGroup.character_congr e

end General

/-! ### The trivial module -/

section Trivial

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V]

/-- Every vector of a trivial module has weight `0`. -/
theorem weightSpace_trivial_zero :
    weightSpace q R (RepModule (Uq.scalarRep V (Uq.trivialHom q R))) 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _ μ
  obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
  simp

/-- If `q` is not a root of unity, a trivial module has no non-zero vector of a non-zero
weight. -/
theorem weightSpace_trivial_of_ne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {wt : Λ →+ ℤ} (h : wt ≠ 0) :
    weightSpace q R (RepModule (Uq.scalarRep V (Uq.trivialHom q R))) wt = ⊥ := by
  have e := weightSpace_inf_eq_bot_of_ne (V := RepModule (Uq.scalarRep V (Uq.trivialHom q R)))
    (R := R) hq h
  rw [weightSpace_trivial_zero, inf_top_eq] at e
  exact e

/-- At `q = 1` every vector of a trivial module has every weight: the weight is not determined
when `q` is a root of unity. -/
theorem weightSpace_trivial_one (wt : Λ →+ ℤ) :
    weightSpace (1 : kˣ) R (RepModule (Uq.scalarRep V (Uq.trivialHom (1 : kˣ) R))) wt = ⊤ := by
  rw [eq_top_iff]
  intro v _ μ
  obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
  simp

/-- A trivial module is of type 1. -/
theorem isTypeOne_trivial : IsTypeOne q R (RepModule (Uq.scalarRep V (Uq.trivialHom q R))) := by
  rw [isTypeOne_iff_iSup]
  rw [eq_top_iff, ← weightSpace_trivial_zero q R V]
  exact le_iSup₂_of_le (0 : Λ →+ ℤ) (fun i => by simp) le_rfl

/-- In a trivial module, the highest weight vectors of weight `0` are the non-zero vectors. -/
theorem isHighestWeightVector_trivial_iff
    (v : RepModule (Uq.scalarRep V (Uq.trivialHom q R))) :
    IsHighestWeightVector q R (RepModule (Uq.scalarRep V (Uq.trivialHom q R))) 0 v ↔ v ≠ 0 := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_, fun i => ?_⟩
    · rw [weightSpace_trivial_zero]
      trivial
    · obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
      simp

/-- The trivial module of dimension one is a highest weight module of highest weight `0`. -/
theorem isHighestWeightModule_trivial :
    IsHighestWeightModule q R (RepModule (Uq.scalarRep k (Uq.trivialHom q R))) 0 := by
  refine ⟨RepModule.of _ 1, (isHighestWeightVector_trivial_iff q R k _).mpr ?_, ?_⟩
  · intro h
    have h1 : (1 : k) = 0 := (RepModule.of (Uq.scalarRep k (Uq.trivialHom q R))).injective
      (by rw [map_zero]; exact h)
    exact one_ne_zero h1
  · rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := (RepModule.of (Uq.scalarRep k (Uq.trivialHom q R))).surjective y
    have h1 := Submodule.smul_mem
      (Submodule.span (Uq k q R) {RepModule.of (Uq.scalarRep k (Uq.trivialHom q R)) 1})
      (algebraMap k (Uq k q R) x) (Submodule.subset_span rfl)
    rw [algebraMap_smul, ← map_smul, smul_eq_mul, mul_one] at h1
    exact h1

/-- The trivial module of dimension two is not a highest weight module: a module on which the
quantum group acts by scalars is generated by one vector only if its dimension is at most one. -/
theorem not_isHighestWeightModule_trivial_plane (wt : Λ →+ ℤ) :
    ¬ IsHighestWeightModule q R (RepModule (Uq.scalarRep (Fin 2 → k) (Uq.trivialHom q R)))
      wt := by
  rintro ⟨v, -, hv⟩
  obtain ⟨x, rfl⟩ := (RepModule.of (Uq.scalarRep (Fin 2 → k) (Uq.trivialHom q R))).surjective v
  have key : ∀ y : RepModule (Uq.scalarRep (Fin 2 → k) (Uq.trivialHom q R)),
      y ∈ Submodule.span (Uq k q R)
        {RepModule.of (Uq.scalarRep (Fin 2 → k) (Uq.trivialHom q R)) x} →
      ∃ c : k, y = RepModule.of _ (c • x) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact ⟨1, by rw [Set.mem_singleton_iff.mp hy, one_smul]⟩
    | zero => exact ⟨0, by rw [zero_smul, map_zero]⟩
    | add y z _ _ hy hz =>
      obtain ⟨c, rfl⟩ := hy
      obtain ⟨c', rfl⟩ := hz
      exact ⟨c + c', by rw [add_smul, map_add]⟩
    | smul a y _ hy =>
      obtain ⟨c, rfl⟩ := hy
      exact ⟨Uq.trivialHom q R a * c, by
        rw [RepModule.smul_of, Uq.scalarRep_apply, smul_smul]⟩
  obtain ⟨c, hc⟩ := key (RepModule.of _ ![1, 0]) (by rw [hv]; trivial)
  obtain ⟨c', hc'⟩ := key (RepModule.of _ ![0, 1]) (by rw [hv]; trivial)
  have e := (RepModule.of (Uq.scalarRep (Fin 2 → k) (Uq.trivialHom q R))).injective hc
  have e' := (RepModule.of (Uq.scalarRep (Fin 2 → k) (Uq.trivialHom q R))).injective hc'
  have h00 := congrFun e 0
  have h01 := congrFun e 1
  have h10 := congrFun e' 0
  have h11 := congrFun e' 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    at h00 h01 h10 h11
  have hx1 : x 1 = 0 := by
    rcases mul_eq_zero.mp h01.symm with h | h
    · rw [h, zero_mul] at h00
      exact absurd h00 one_ne_zero
    · exact h
  rw [hx1, mul_zero] at h11
  exact one_ne_zero h11

/-- If `q` is not a root of unity, the character of a trivial module is its dimension times
`e^0`. -/
theorem character_trivial (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    character q R (RepModule (Uq.scalarRep V (Uq.trivialHom q R))) =
      AddMonoidAlgebra.single 0 (Module.finrank k V : ℤ) := by
  unfold character
  rw [finsum_eq_single _ (0 : Λ →+ ℤ), weightSpace_trivial_zero, finrank_top]
  · rfl
  · intro wt h
    rw [weightSpace_trivial_of_ne q R V hq h, finrank_bot]
    simp

end Trivial

/-! ### Sign modules -/

section Sign

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V]

/-- If `q` is not a root of unity and `2 ≠ 0`, a module on which some `K μ` acts as `-1` has no
non-zero weight vector: `-1` is not a power of `q`. -/
theorem weightSpace_sign_eq_bot (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {s : Λ →+ ℤ} {μ₀ : Λ} (hs : Odd (s μ₀)) (wt : Λ →+ ℤ) :
    weightSpace q R (RepModule (Uq.scalarRep V (Uq.signHom q R s))) wt = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨x, rfl⟩ := (RepModule.of (Uq.scalarRep V (Uq.signHom q R s))).surjective v
  have h1 := hv μ₀
  rw [RepModule.smul_of, Uq.scalarRep_apply, Uq.signHom_K, hs.neg_one_zpow, Units.val_neg,
    Units.val_one, ← map_smul, (RepModule.of _).injective.eq_iff] at h1
  have h3 : (((q ^ wt μ₀ : kˣ) : k) + 1) • x = 0 := by
    rw [add_smul, ← h1]
    simp
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exfalso
    have h5 : ((q ^ wt μ₀ : kˣ) : k) = -1 := eq_neg_of_add_eq_zero_left h4
    have h6 : ((q ^ (2 * wt μ₀) : kˣ) : k) = ((q ^ (0 : ℤ) : kˣ) : k) := by
      rw [two_mul, zpow_add, Units.val_mul, h5, zpow_zero, Units.val_one]
      ring
    have h7 : wt μ₀ = 0 := by
      have := val_zpow_injective hq h6
      omega
    rw [h7, zpow_zero, Units.val_one] at h5
    apply h2
    have h8 : (2 : k) = 1 + 1 := by norm_num
    rw [h8]
    nth_rewrite 1 [h5]
    ring
  · rw [h4, map_zero]
    exact Submodule.zero_mem _

/-- If `q` is not a root of unity and `2 ≠ 0`, a non-zero module on which some `K μ` acts as
`-1` is not of type 1. -/
theorem not_isTypeOne_sign [Nontrivial V] (h2 : (2 : k) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {s : Λ →+ ℤ} {μ₀ : Λ} (hs : Odd (s μ₀)) :
    ¬ IsTypeOne q R (RepModule (Uq.scalarRep V (Uq.signHom q R s))) := by
  have : Nontrivial (RepModule (Uq.scalarRep V (Uq.signHom q R s))) :=
    inferInstanceAs (Nontrivial V)
  rw [isTypeOne_iff_iSup]
  simp only [weightSpace_sign_eq_bot q R V h2 hq hs, iSup_bot]
  exact bot_ne_top

end Sign

/-! ### Roots of unity -/

section RootOfUnity

/-- At `q = 1` the character of the trivial module of a quantum group of rank one is `0`:
infinitely many weight spaces are non-zero, and the sum defining the character is not finite. -/
theorem character_trivial_one_eq_zero (k : Type*) [Field k] :
    character (1 : kˣ) (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))
      (RepModule (Uq.scalarRep k (Uq.trivialHom (1 : kˣ)
        (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))))) = 0 := by
  unfold character
  apply finsum_of_infinite_support
  have hsupp : Function.support (fun wt : (Unit →₀ ℤ) →+ ℤ =>
      (AddMonoidAlgebra.single wt (Module.finrank k (weightSpace (1 : kˣ)
        (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))
        (RepModule (Uq.scalarRep k (Uq.trivialHom (1 : kˣ)
          (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))))) wt) : ℤ) :
        AddMonoidAlgebra ℤ ((Unit →₀ ℤ) →+ ℤ))) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro wt
    rw [Function.mem_support, weightSpace_trivial_one, finrank_top]
    have h1 : Module.finrank k (RepModule (Uq.scalarRep k (Uq.trivialHom (1 : kˣ)
        (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))))) = 1 :=
      Module.finrank_self k
    rw [h1]
    intro h
    have h2 := AddMonoidAlgebra.single_eq_zero.mp h
    norm_num at h2
  rw [hsupp]
  have hinj : Function.Injective
      (fun m : ℤ => m • (Finsupp.applyAddHom () : (Unit →₀ ℤ) →+ ℤ)) := by
    intro a b hab
    have := DFunLike.congr_fun hab (Finsupp.single () 1)
    simpa using this
  have := Infinite.of_injective _ hinj
  exact Set.infinite_univ

attribute [local instance] fact_prime_seven

/-- Over the field with `7` elements, for `q = 3` and the rank one datum with symmetrizer `2`,
the module on which `K_α` acts as `-1` is a weight module: `-1 = q ^ 3`, and every vector has
the weight that takes the value `3` on the simple root. -/
theorem weightSpace_sign_zmod :
    weightSpace unitThree (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos))
      (RepModule (Uq.scalarRep (ZMod 7) (Uq.signHom unitThree
        (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos)) (Finsupp.applyAddHom ()))))
      ((3 : ℤ) • Finsupp.applyAddHom ()) = ⊤ := by
  rw [eq_top_iff]
  intro v _ μ
  obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
  have e : ((3 : ℤ) • (Finsupp.applyAddHom () : (Unit →₀ ℤ) →+ ℤ)) μ = 3 * μ () := by simp
  rw [RepModule.smul_of, Uq.scalarRep_apply, Uq.signHom_K, e, zpow_mul, unitThree_zpow_three,
    ← map_smul]
  rfl

/-- Over the field with `7` elements, for `q = 3` and the rank one datum with symmetrizer `2`,
the module on which `K_α` acts as `-1` is not of type 1, although it is a weight module: `-1`
is a power of `q` but not of `q_α = q ^ 2`. -/
theorem not_isTypeOne_sign_zmod :
    ¬ IsTypeOne unitThree (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos))
      (RepModule (Uq.scalarRep (ZMod 7) (Uq.signHom unitThree
        (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos))
        (Finsupp.applyAddHom ())))) := by
  have key : ∀ wt : (Unit →₀ ℤ) →+ ℤ,
      (∀ i, ((CartanDatum.rankOne 2 Nat.two_pos).d i : ℤ) ∣
        wt ((RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos)).root i)) →
      weightSpace unitThree (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos))
        (RepModule (Uq.scalarRep (ZMod 7) (Uq.signHom unitThree
          (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos))
          (Finsupp.applyAddHom ())))) wt = ⊥ := by
    intro wt hwt
    obtain ⟨m, hm⟩ := hwt ()
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
    have h1 := hv (Finsupp.single () 1)
    have hm' : wt (Finsupp.single () 1) = 2 * m := hm
    rw [RepModule.smul_of, Uq.scalarRep_apply, Uq.signHom_K, hm', zpow_mul, ← map_smul,
      (RepModule.of _).injective.eq_iff] at h1
    have h3 : ((((unitThree ^ (2 : ℤ)) ^ m : (ZMod 7)ˣ) : ZMod 7)) + 1 ≠ 0 := by
      intro h
      apply unitThree_sq_zpow_ne m
      apply Units.ext
      rw [Units.val_neg, Units.val_one]
      exact eq_neg_of_add_eq_zero_left h
    have h4 : (((((unitThree ^ (2 : ℤ)) ^ m : (ZMod 7)ˣ) : ZMod 7)) + 1) • x = 0 := by
      rw [add_smul, ← h1]
      simp
    rcases smul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 h3
    · rw [h5, map_zero]
      exact Submodule.zero_mem _
  have : Nontrivial (RepModule (Uq.scalarRep (ZMod 7) (Uq.signHom unitThree
      (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos))
      (Finsupp.applyAddHom ())))) := inferInstanceAs (Nontrivial (ZMod 7))
  rw [isTypeOne_iff_iSup]
  intro h
  have h0 : (⨆ (wt : (Unit →₀ ℤ) →+ ℤ)
      (_ : ∀ i, ((CartanDatum.rankOne 2 Nat.two_pos).d i : ℤ) ∣
        wt ((RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos)).root i)),
      weightSpace unitThree (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos))
        (RepModule (Uq.scalarRep (ZMod 7) (Uq.signHom unitThree
          (RootDatum.rootLattice (CartanDatum.rankOne 2 Nat.two_pos))
          (Finsupp.applyAddHom ())))) wt) = ⊥ := by
    rw [eq_bot_iff]
    exact iSup₂_le fun wt hwt => (key wt hwt).le
  rw [h0] at h
  exact bot_ne_top h

end RootOfUnity

/-! ### The Weyl modules of a quantum group of rank one -/

section Weyl

open Sl2Weyl

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {wt : Λ →+ ℤ} {n : ℕ}
variable (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
  (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ))

/-- The basis vector `e_j` of the Weyl module of highest weight `wt` has weight `wt - j α`,
where the simple root `α` is the weight `R.pairing default`. -/
theorem basisVec_mem_weightSpace (j : Fin (n + 1)) :
    basisVec q R wt n hv hwt j ∈
      weightSpace q R (WeylModule q R wt n hv hwt) (wt - (j : ℕ) • R.pairing default) :=
  Sl2Weyl.basisVec_mem_weightSpace hv hwt j

/-- The weights `wt - j α` are pairwise different. -/
theorem sub_nsmul_pairing_injective {a b : ℕ}
    (h : wt - a • R.pairing default = wt - b • R.pairing default) : a = b :=
  Sl2Weyl.sub_nsmul_pairing_injective h

/-- If `q` is not a root of unity, a vector of the Weyl module has weight `wt'` exactly when all
its non-zero coordinates sit at indices `j` with `wt' = wt - j α`. -/
theorem of_mem_weightSpace_weylModule_iff (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (wt' : Λ →+ ℤ)
    (x : Fin (n + 1) → k) :
    RepModule.of (columnRep (rep q R wt n hv hwt)) x ∈
        weightSpace q R (WeylModule q R wt n hv hwt) wt' ↔
      ∀ j : Fin (n + 1), x j ≠ 0 → wt' = wt - (j : ℕ) • R.pairing default :=
  Sl2Weyl.of_mem_weightSpace_weylModule_iff hv hwt hq wt' x

/-- If `q` is not a root of unity, the weight space of weight `wt - j α` of the Weyl module is
the line spanned by `e_j`. -/
theorem weightSpace_weylModule (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (j : Fin (n + 1)) :
    weightSpace q R (WeylModule q R wt n hv hwt) (wt - (j : ℕ) • R.pairing default) =
      Submodule.span k {basisVec q R wt n hv hwt j} :=
  Sl2Weyl.weightSpace_weylModule hv hwt hq j

/-- If `q` is not a root of unity, the weight spaces of the Weyl module at weights other than the
`wt - j α`, `0 ≤ j ≤ n`, are zero. -/
theorem weightSpace_weylModule_eq_bot (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) {wt' : Λ →+ ℤ}
    (h : ∀ j : Fin (n + 1), wt' ≠ wt - (j : ℕ) • R.pairing default) :
    weightSpace q R (WeylModule q R wt n hv hwt) wt' = ⊥ :=
  Sl2Weyl.weightSpace_weylModule_eq_bot hv hwt hq h

/-- If `q` is not a root of unity, the weight spaces of the Weyl module at the weights
`wt - j α` have dimension one. -/
theorem finrank_weightSpace_weylModule (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (j : Fin (n + 1)) :
    Module.finrank k
      (weightSpace q R (WeylModule q R wt n hv hwt) (wt - (j : ℕ) • R.pairing default)) = 1 :=
  Sl2Weyl.finrank_weightSpace_weylModule hv hwt hq j

/-- If `q` is not a root of unity, the character of the Weyl module of highest weight `wt` and
dimension `n + 1` is `e^wt + e^(wt - α) + ⋯ + e^(wt - n α)`. -/
theorem character_weylModule (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    character q R (WeylModule q R wt n hv hwt) =
      ∑ j : Fin (n + 1), AddMonoidAlgebra.single (wt - (j : ℕ) • R.pairing default) (1 : ℤ) :=
  Sl2Weyl.character_weylModule hv hwt hq

/-- The Weyl modules are of type 1. -/
theorem isTypeOne_weylModule : IsTypeOne q R (WeylModule q R wt n hv hwt) := by
  rw [isTypeOne_iff_iSup]
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := (RepModule.of (columnRep (rep q R wt n hv hwt))).surjective y
  rw [of_eq_sum]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (wt - (j : ℕ) • R.pairing default)
    (Submodule.mem_iSup_of_mem (fun i => ?_) (basisVec_mem_weightSpace hv hwt j))
  rw [Unique.eq_default i, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, hwt,
    R.pairing_root, C.cartan_diag, nsmul_eq_mul]
  exact ⟨(n : ℤ) - ((j : ℕ) : ℤ) * 2, by ring⟩

/-- The basis vector `e_0` of the Weyl module is a highest weight vector of weight `wt`. -/
theorem isHighestWeightVector_basisVec_zero :
    IsHighestWeightVector q R (WeylModule q R wt n hv hwt) wt (basisVec q R wt n hv hwt 0) := by
  refine ⟨basisVec_ne_zero 0, ?_, fun i => E_smul_basisVec_zero i⟩
  have h := basisVec_mem_weightSpace hv hwt (0 : Fin (n + 1))
  simpa using h

/-- If `q` is not a root of unity, the highest weight vectors of the Weyl module are the
non-zero multiples of `e_0`, and their weight is `wt`. -/
theorem isHighestWeightVector_weylModule_iff (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (wt' : Λ →+ ℤ) (y : WeylModule q R wt n hv hwt) :
    IsHighestWeightVector q R (WeylModule q R wt n hv hwt) wt' y ↔
      wt' = wt ∧ ∃ c : k, c ≠ 0 ∧ y = c • basisVec q R wt n hv hwt 0 := by
  have hE : ∀ m : ℕ, 1 ≤ m → m ≤ n → qInt (q ^ C.d default) (m : ℤ) ≠ 0 := fun m hm _ =>
    qInt_pow_ne_zero hq (C.d_pos default) (by omega)
  constructor
  · rintro ⟨hy0, hy, hE0⟩
    obtain ⟨x, rfl⟩ := (RepModule.of (columnRep (rep q R wt n hv hwt))).surjective y
    have h1 := (E_smul_of_eq_zero_iff hE default x).mp (hE0 default)
    have h2 : x = x 0 • Pi.single 0 1 := by
      funext l
      by_cases hl : l = 0
      · subst hl
        simp
      · simp [h1 l hl, Pi.single_eq_of_ne hl]
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hy0
      rw [h2, h0, zero_smul, map_zero]
    refine ⟨?_, x 0, hx0, by rw [h2, map_smul]; simp [basisVec]⟩
    have h3 := (of_mem_weightSpace_weylModule_iff hv hwt hq wt' x).mp hy 0 hx0
    simpa using h3
  · rintro ⟨rfl, c, hc, rfl⟩
    have h0 := isHighestWeightVector_basisVec_zero hv hwt
    refine ⟨smul_ne_zero hc h0.1, Submodule.smul_mem _ _ h0.2.1, fun i => ?_⟩
    rw [smul_comm, h0.2.2 i, smul_zero]

/-- If `q` is not a root of unity, the basis vector `e_1` of the Weyl module of dimension two is
not a highest weight vector, of any weight. -/
theorem not_isHighestWeightVector_basisVec_one (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    {wt₁ : Λ →+ ℤ} (hv₁ : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
    (hwt₁ : wt₁ (R.root default) = (C.d default : ℤ) * ((1 : ℕ) : ℤ)) (wt' : Λ →+ ℤ) :
    ¬ IsHighestWeightVector q R (WeylModule q R wt₁ 1 hv₁ hwt₁) wt'
      (basisVec q R wt₁ 1 hv₁ hwt₁ 1) := by
  intro h
  obtain ⟨-, c, -, hc⟩ := (isHighestWeightVector_weylModule_iff hv₁ hwt₁ hq wt' _).mp h
  have h1 := (RepModule.of (columnRep (rep q R wt₁ 1 hv₁ hwt₁))).injective
    (by rw [map_smul]; exact hc : RepModule.of (columnRep (rep q R wt₁ 1 hv₁ hwt₁))
      (Pi.single 1 1) = RepModule.of _ (c • Pi.single 0 1))
  have h2 := congrFun h1 1
  simp at h2

/-- If `q` is not a root of unity, the Weyl module is a highest weight module of highest weight
`wt`. -/
theorem isHighestWeightModule_weylModule (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    IsHighestWeightModule q R (WeylModule q R wt n hv hwt) wt :=
  ⟨basisVec q R wt n hv hwt 0, isHighestWeightVector_basisVec_zero hv hwt,
    span_basisVec_zero fun m hm _ => qInt_pow_ne_zero hq (C.d_pos default) (by omega)⟩

/-- If `q` is not a root of unity, the Weyl module of highest weight `wt` is not a highest weight
module of any other highest weight. -/
theorem not_isHighestWeightModule_weylModule (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    {wt' : Λ →+ ℤ} (h : wt' ≠ wt) :
    ¬ IsHighestWeightModule q R (WeylModule q R wt n hv hwt) wt' := by
  rintro ⟨y, hy, -⟩
  exact h ((isHighestWeightVector_weylModule_iff hv hwt hq wt' y).mp hy).1

/-- The highest weight of a Weyl module is dominant: in rank one, a weight whose value on the
simple root is `d * m` for a natural number `m` is dominant. -/
theorem isDominant_of_weylModule {m : ℕ}
    (h : wt (R.root default) = (C.d default : ℤ) * (m : ℤ)) : R.IsDominant wt := by
  intro i
  rw [Unique.eq_default i]
  exact ⟨m, h⟩

end Weyl

/-! ### Quantum `𝔰𝔩₂` over the rational numbers at `q = 2` -/

section Rational

open Sl2Weyl

/-- The weights `n ϖ - j α` of quantum `𝔰𝔩₂` are the weights `(n - 2 j) ϖ`. -/
theorem ratWeight_sub_nsmul (n : ℤ) (j : ℕ) :
    ratWeight n - j • ratDatum.pairing default = ratWeight (n - 2 * (j : ℤ)) := by
  rw [ratDatum_pairing]
  ext
  simp [ratWeight]
  ring

/-- The weight `n ϖ` of quantum `𝔰𝔩₂` is the weight with coordinate `n`. -/
theorem weight_rankOne (n : ℤ) :
    (CartanDatum.rankOne 1 Nat.one_pos).weight (fun _ => n) = ratWeight n := by
  ext
  simp [CartanDatum.weight, CartanDatum.rankOne, ratWeight]

/-- For the rank one datum with symmetrizer `2`, the weight with coordinate `1` takes the value
`2` on the simple root. -/
theorem weight_rankOne_two :
    (CartanDatum.rankOne 2 Nat.two_pos).weight (fun _ => 1) (Finsupp.single () 1) = 2 := by
  simp [CartanDatum.weight, CartanDatum.rankOne]

/-- The weight `n ϖ` of quantum `𝔰𝔩₂` is dominant exactly when `n` is not negative. -/
theorem isDominant_ratWeight_iff (n : ℤ) : ratDatum.IsDominant (ratWeight n) ↔ 0 ≤ n := by
  have h := isDominant_rankOne_iff 1 Nat.one_pos n
  rw [show (n • (Finsupp.applyAddHom () : (Unit →₀ ℤ) →+ ℤ)) = ratWeight n from rfl] at h
  rw [h]
  simp

/-- In the module of dimension two of quantum `𝔰𝔩₂`, the vector `e_0` has weight `ϖ`. -/
theorem ratBasisVec_zero_mem_weightSpace :
    ratBasisVec 1 0 ∈ weightSpace unitTwo ratDatum (RatWeylModule 1) (ratWeight 1) :=
  (isHighestWeightVector_basisVec_zero ratWeyl_hv (ratWeyl_hwt 1)).2.1

/-- In the module of dimension two of quantum `𝔰𝔩₂`, the vector `e_1` has weight `-ϖ`, and the
vector `e_0` does not. -/
theorem ratBasisVec_mem_weightSpace_neg :
    ratBasisVec 1 1 ∈ weightSpace unitTwo ratDatum (RatWeylModule 1) (ratWeight (-1)) ∧
      ratBasisVec 1 0 ∉ weightSpace unitTwo ratDatum (RatWeylModule 1) (ratWeight (-1)) := by
  refine ⟨?_, fun h => ?_⟩
  · have h := basisVec_mem_weightSpace ratWeyl_hv (ratWeyl_hwt 1) (1 : Fin 2)
    rw [ratWeight_sub_nsmul] at h
    exact h
  · have h0 : ratBasisVec 1 0 ∈ weightSpace unitTwo ratDatum (RatWeylModule 1) (ratWeight 1) ⊓
        weightSpace unitTwo ratDatum (RatWeylModule 1) (ratWeight (-1)) :=
      ⟨ratBasisVec_zero_mem_weightSpace, h⟩
    have hne : ratWeight 1 ≠ ratWeight (-1) := by
      intro e
      have := DFunLike.congr_fun e (Finsupp.single () 1)
      simp [ratWeight] at this
    rw [weightSpace_inf_eq_bot_of_ne unitTwo_pow_ne_one hne] at h0
    exact ratBasisVec_ne_zero 1 0 ((Submodule.mem_bot ℚ).mp h0)

/-- In the module of dimension two of quantum `𝔰𝔩₂`, the vector `e_0` is a highest weight vector
of weight `ϖ`. -/
theorem isHighestWeightVector_ratBasisVec_zero :
    IsHighestWeightVector unitTwo ratDatum (RatWeylModule 1) (ratWeight 1) (ratBasisVec 1 0) :=
  isHighestWeightVector_basisVec_zero ratWeyl_hv (ratWeyl_hwt 1)

/-- In the module of dimension two of quantum `𝔰𝔩₂`, the vector `e_1` is not a highest weight
vector: it is not killed by `E`. -/
theorem not_isHighestWeightVector_ratBasisVec_one (wt' : (Unit →₀ ℤ) →+ ℤ) :
    ¬ IsHighestWeightVector unitTwo ratDatum (RatWeylModule 1) wt' (ratBasisVec 1 1) :=
  not_isHighestWeightVector_basisVec_one unitTwo_pow_ne_one ratWeyl_hv (ratWeyl_hwt 1) wt'

/-- The module of dimension two of quantum `𝔰𝔩₂` is a highest weight module of highest weight
`ϖ`. -/
theorem isHighestWeightModule_ratWeylModule :
    IsHighestWeightModule unitTwo ratDatum (RatWeylModule 1) (ratWeight 1) :=
  isHighestWeightModule_weylModule ratWeyl_hv (ratWeyl_hwt 1) unitTwo_pow_ne_one

/-- The trivial module of dimension two of quantum `𝔰𝔩₂` over the rational numbers at `q = 2` is
not a highest weight module of weight `0`, although each of its non-zero vectors is a highest
weight vector of weight `0`: no single vector generates it. -/
theorem not_isHighestWeightModule_rat_trivial_plane :
    ¬ IsHighestWeightModule unitTwo ratDatum
      (RepModule (Uq.scalarRep (Fin 2 → ℚ) (Uq.trivialHom unitTwo ratDatum))) 0 :=
  not_isHighestWeightModule_trivial_plane unitTwo ratDatum 0

/-- The character of the module of dimension `n + 1` of quantum `𝔰𝔩₂` is
`e^(n ϖ) + e^((n - 2) ϖ) + ⋯ + e^(-n ϖ)`. -/
theorem character_ratWeylModule (n : ℕ) :
    character unitTwo ratDatum (RatWeylModule n) =
      ∑ j : Fin (n + 1), AddMonoidAlgebra.single (ratWeight ((n : ℤ) - 2 * ((j : ℕ) : ℤ)))
        (1 : ℤ) := by
  rw [character_weylModule ratWeyl_hv (ratWeyl_hwt n) unitTwo_pow_ne_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ratWeight_sub_nsmul]

/-- The character of the module of dimension two of quantum `𝔰𝔩₂` is `e^ϖ + e^(-ϖ)`. -/
theorem character_ratWeylModule_one :
    character unitTwo ratDatum (RatWeylModule 1) =
      AddMonoidAlgebra.single (ratWeight 1) (1 : ℤ) +
        AddMonoidAlgebra.single (ratWeight (-1)) (1 : ℤ) := by
  rw [character_ratWeylModule, Fin.sum_univ_two]
  norm_num

/-- In the group ring of the weight lattice `ℤ` of `𝔰𝔩₂`, the character of the module of
dimension `n + 1` is the classical one, `e^n + e^(n - 2) + ⋯ + e^(-n)`. -/
theorem character_ratWeylModule_coordinates (n : ℕ) :
    character unitTwo ratDatum (RatWeylModule n) =
      AddMonoidAlgebra.mapDomain (CartanDatum.rankOne 1 Nat.one_pos).weight
        (∑ j : Fin (n + 1),
          AddMonoidAlgebra.single (fun _ : Unit => (n : ℤ) - 2 * ((j : ℕ) : ℤ)) (1 : ℤ)) := by
  have hsum := map_sum (AddMonoidHom.mk'
    (AddMonoidAlgebra.mapDomain (R := ℤ) (CartanDatum.rankOne 1 Nat.one_pos).weight)
    (AddMonoidAlgebra.mapDomain_add _))
    (fun j : Fin (n + 1) =>
      AddMonoidAlgebra.single (fun _ : Unit => (n : ℤ) - 2 * ((j : ℕ) : ℤ)) (1 : ℤ)) Finset.univ
  rw [character_ratWeylModule]
  refine Eq.trans ?_ hsum.symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddMonoidHom.mk'_apply, AddMonoidAlgebra.mapDomain_single, weight_rankOne]

/-- The trivial module of dimension one of quantum `𝔰𝔩₂` over `ℚ` at `q = 2` is of type 1: its
vectors have weight `0`, whose value `0` on the simple root is a multiple of the symmetrizer. -/
theorem isTypeOne_trivial_rat :
    IsTypeOne unitTwo ratDatum (RepModule (Uq.scalarRep ℚ (Uq.trivialHom unitTwo ratDatum))) :=
  isTypeOne_trivial unitTwo ratDatum ℚ

end Rational

/-! ### Highest weight modules over the root lattice datum: first properties -/

section HighestWeight

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]

/-- A highest weight module of the quantum group of the root lattice whose highest weight `λ` is
integral is of type 1: it is the sum of its weight spaces at the weights `λ - ν`, for `ν` a sum of
simple roots; in coordinates, at the weights `y i - ∑ j, ν j * a i j` with all `ν j ≥ 0`. -/
theorem isTypeOne_of_isHighestWeightModule {y : I → ℤ}
    (h : IsHighestWeightModule q (RootDatum.rootLattice C) V (C.weight y)) :
    IsTypeOne q (RootDatum.rootLattice C) V ∧
      ⨆ wt ∈ {wt : (I →₀ ℤ) →+ ℤ | ∃ ν : I → ℕ,
          wt = C.weight fun i => y i - ∑ j, (ν j : ℤ) * C.cartan i j},
        weightSpace q (RootDatum.rootLattice C) V wt = ⊤ := by
  obtain ⟨v, ⟨-, hv, hE⟩, hspan⟩ := h
  refine ⟨Uq.isTypeOne_of_span hv hE hspan, ?_⟩
  rw [eq_top_iff, ← Uq.iSup_weightSpace_of_span_multiset hv hE hspan]
  refine iSup₂_le fun wt hwt => ?_
  obtain ⟨ν, rfl⟩ := hwt
  refine le_iSup₂_of_le _ ⟨fun i => ν.count i, ?_⟩ le_rfl
  congr 1
  funext i
  simp [CartanDatum.toWeight_apply]

/-- In a highest weight module of highest weight `λ`, for a datum of finite type and `q` not a
root of unity, the weight space of `λ` is a line, and every weight is `λ - ν` for a sum `ν` of
simple roots. -/
theorem weightSpace_of_isHighestWeightModule (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {y : I → ℤ}
    (h : IsHighestWeightModule q (RootDatum.rootLattice C) V (C.weight y)) :
    Module.finrank k (weightSpace q (RootDatum.rootLattice C) V (C.weight y)) = 1 ∧
      ∀ z : I → ℤ, weightSpace q (RootDatum.rootLattice C) V (C.weight z) ≠ ⊥ →
        ∃ ν : I → ℕ, ∀ i, z i = y i - ∑ j, (ν j : ℤ) * C.cartan i j := by
  obtain ⟨v, ⟨hv0, hv, hE⟩, hspan⟩ := h
  refine ⟨?_, fun z hz => ?_⟩
  · rw [Uq.weightSpace_highest_eq_span hC hq hv hE hspan]
    exact finrank_span_singleton hv0
  · obtain ⟨ν, rfl⟩ := Uq.exists_of_weightSpace_ne_bot hq hv hE hspan hz
    exact ⟨fun i => ν.count i, fun i => by simp [CartanDatum.toWeight_apply]⟩

/-- The highest weight of a highest weight module is unique, for a datum of finite type and `q`
not a root of unity. -/
theorem isHighestWeightModule_weight_unique (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {y z : I → ℤ}
    (hy : IsHighestWeightModule q (RootDatum.rootLattice C) V (C.weight y))
    (hz : IsHighestWeightModule q (RootDatum.rootLattice C) V (C.weight z)) : y = z := by
  have hne : ∀ {x : I → ℤ}, IsHighestWeightModule q (RootDatum.rootLattice C) V (C.weight x) →
      weightSpace q (RootDatum.rootLattice C) V (C.weight x) ≠ ⊥ := by
    rintro x ⟨v, ⟨hv0, hv, -⟩, -⟩ hbot
    rw [hbot] at hv
    exact hv0 ((Submodule.mem_bot _).mp hv)
  obtain ⟨ν, hν⟩ := (weightSpace_of_isHighestWeightModule hC hq hy).2 z (hne hz)
  obtain ⟨ν', hν'⟩ := (weightSpace_of_isHighestWeightModule hC hq hz).2 y (hne hy)
  have h0 : C.toWeight (fun j => ((ν j + ν' j : ℕ) : ℤ)) = 0 := by
    funext i
    rw [CartanDatum.toWeight_apply]
    have h1 := hν i
    have h2 := hν' i
    simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, Pi.zero_apply]
    linarith
  have h1 := hC.toWeight_injective (h0.trans C.toWeight_zero.symm)
  funext i
  have h2 : ∀ j, ν j = 0 := fun j => by
    have := congrFun h1 j
    simp only [Pi.zero_apply] at this
    omega
  rw [hν i]
  simp [h2]

end HighestWeight

/-! ### The character is additive -/

section Additive

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The character is additive in short exact sequences: for `q` not a root of unity and a
finite-dimensional module `V` that is the sum of its weight spaces at finitely many weights, the
character of `V` is the sum of the characters of a submodule `N` and of the quotient `V ⧸ N`. -/
theorem character_eq_add_of_submodule (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) [FiniteDimensional k V]
    (s : Finset (Λ →+ ℤ)) (hV : ⨆ wt ∈ s, weightSpace q R V wt = ⊤)
    (N : Submodule (Uq k q R) V) :
    character q R V = character q R N + character q R (V ⧸ N) := by
  have hV' : ⨆ wt ∈ (s : Set (Λ →+ ℤ)), weightSpace q R V wt = ⊤ := by simpa using hV
  have hN : ⨆ wt ∈ s, weightSpace q R N wt = ⊤ := by
    simpa using iSup_weightSpace_submodule hq hV' N
  have hQ : ⨆ wt ∈ s, weightSpace q R (V ⧸ N) wt = ⊤ := by
    simpa using iSup_weightSpace_quotient hV' N
  rw [character_eq_sum hq s hV, character_eq_sum hq s hN, character_eq_sum hq s hQ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun wt _ => ?_
  rw [finrank_weightSpace_eq_add hq hV' N wt, Nat.cast_add, AddMonoidAlgebra.single_add]

/-- On the domain of the definition the character is the honest finite sum: for `q` not a root of
unity a finite-dimensional module has finitely many non-zero weight spaces and the coefficient of
the character at each weight is the dimension of its weight space. -/
theorem character_coeff_eq_finrank (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) [FiniteDimensional k V] :
    {wt : Λ →+ ℤ | weightSpace q R V wt ≠ ⊥}.Finite ∧
      ∀ wt : Λ →+ ℤ,
        (character q R V).coeff wt = Module.finrank k (weightSpace q R V wt) :=
  ⟨WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq), coeff_character hq⟩

/-- For `q` not a root of unity, the multiplicities in the character of a finite-dimensional
module of type 1 add up to the dimension of the module. -/
theorem sum_character_coeff_eq_finrank (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) [FiniteDimensional k V]
    (h : IsTypeOne q R V) :
    ((character q R V).coeff.sum fun _ n => n) = Module.finrank k V := by
  obtain ⟨n, b, wt, hb⟩ :=
    exists_basis_mem_weightSpace hq (S := {wt : Λ →+ ℤ | ∀ i, (C.d i : ℤ) ∣ wt (R.root i)})
      ((isTypeOne_iff_iSup q R V).1 h)
  rw [character_eq_sum_of_basis hq b wt fun i => (hb i).2, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl),
    Module.finrank_eq_card_basis b]
  simp

/-- The character is multiplicative: for `q` not a root of unity, the character of the tensor
product of two finite-dimensional modules of type 1, on which the quantum group acts through its
coproduct, is the product of their characters. -/
theorem character_tensorRep {W : Type*} [AddCommGroup W] [Module k W] [Module (Uq k q R) W]
    [IsScalarTower k (Uq k q R) W] [FiniteDimensional k V] [FiniteDimensional k W]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hV : IsTypeOne q R V) (hW : IsTypeOne q R W) :
    character q R (RepModule (Hopf.tensorRep (Algebra.lsmul k k V) (Algebra.lsmul k k W) :
      Uq k q R →ₐ[k] Module.End k (TensorProduct k V W))) = character q R V * character q R W :=
  _root_.QuantumGroup.character_tensorRep hq hV hW

end Additive

/-! ### A weight of multiplicity two -/

section TensorSquare

open Sl2Weyl

/-- The character of the tensor square of the module of dimension two of quantum `𝔰𝔩₂`, on which
the quantum group acts through its coproduct, is `e^(2ϖ) + 2 e^0 + e^(-2ϖ)`: the weight `0` has
multiplicity two. -/
theorem character_ratWeylModule_one_tensor_self :
    character unitTwo ratDatum
        (RepModule (Hopf.tensorRep (Algebra.lsmul ℚ ℚ (RatWeylModule 1))
          (Algebra.lsmul ℚ ℚ (RatWeylModule 1)) :
          Uq ℚ unitTwo ratDatum →ₐ[ℚ]
            Module.End ℚ (TensorProduct ℚ (RatWeylModule 1) (RatWeylModule 1)))) =
      AddMonoidAlgebra.single (ratWeight 2) (1 : ℤ) + AddMonoidAlgebra.single 0 (2 : ℤ) +
        AddMonoidAlgebra.single (ratWeight (-2)) (1 : ℤ) := by
  have hfin : FiniteDimensional ℚ (RatWeylModule 1) :=
    Module.Finite.equiv (RepModule.of (columnRep (rep unitTwo ratDatum (ratWeight 1) 1
      ratWeyl_hv (ratWeyl_hwt 1))))
  have h2 : ratWeight 1 + ratWeight 1 = ratWeight 2 := by
    ext; simp [ratWeight]
  have h0 : ratWeight 1 + ratWeight (-1) = 0 := by
    ext; simp [ratWeight]
  have h0' : ratWeight (-1) + ratWeight 1 = 0 := by
    ext; simp [ratWeight]
  have hm : ratWeight (-1) + ratWeight (-1) = ratWeight (-2) := by
    ext; simp [ratWeight]
  have hd : AddMonoidAlgebra.single (0 : (Unit →₀ ℤ) →+ ℤ) (2 : ℤ) =
      AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 0 1 := by
    rw [← AddMonoidAlgebra.single_add]
    rfl
  rw [character_tensorRep unitTwo_pow_ne_one (isTypeOne_weylModule ratWeyl_hv (ratWeyl_hwt 1))
    (isTypeOne_weylModule ratWeyl_hv (ratWeyl_hwt 1)), character_ratWeylModule_one,
    mul_add, add_mul, add_mul, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, h2, h0, h0', hm, hd, mul_one]
  ac_rfl

end TensorSquare

/-! ### Verma modules: highest weight modules that are neither simple nor finite-dimensional -/

section Verma

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ) (wt : Λ →+ ℤ)
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The highest weight modules of highest weight `wt` are the non-zero quotients of the Verma
module of `wt`; in particular the Verma module itself is one, for every weight. -/
theorem isHighestWeightModule_iff_exists_surjective :
    IsHighestWeightModule q R V wt ↔
      Nontrivial V ∧ ∃ f : VermaModuleB q R wt →ₗ[Uq k q R] V, Function.Surjective f := by
  constructor
  · rintro ⟨w, ⟨hw0, hK, hE⟩, hw⟩
    exact ⟨⟨⟨w, 0, hw0⟩⟩, VermaModuleB.lift q R wt w hE hK, VermaModuleB.lift_surjective hw⟩
  · rintro ⟨hV, f, hf⟩
    have hspan : Submodule.span (Uq k q R) {f (vermaVac q R wt)} = ⊤ := by
      rw [← Set.image_singleton, ← Submodule.map_span, span_vermaVac, Submodule.map_top,
        LinearMap.range_eq_top.mpr hf]
    refine ⟨f (vermaVac q R wt), ⟨fun h0 => ?_, fun μ => ?_, fun i => ?_⟩, hspan⟩
    · rw [h0, Submodule.span_zero_singleton] at hspan
      exact bot_ne_top hspan
    · rw [← map_smul, QuantumGroup.K_smul_vermaVac, ← IsScalarTower.algebraMap_smul (Uq k q R),
        map_smul, IsScalarTower.algebraMap_smul]
    · rw [← map_smul, QuantumGroup.E_smul_vermaVac, map_zero]

/-- In rank one, for `q` not a root of unity and a dominant weight (`wt (root) = d * n` with `n`
a natural number), the Verma module is a highest weight module that is neither
finite-dimensional nor simple. -/
theorem isHighestWeightModule_vermaModule_rankOne [Unique I] (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (n : ℕ) (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ)) :
    IsHighestWeightModule q R (VermaModuleB q R wt) wt ∧
      ¬ Module.Finite k (VermaModuleB q R wt) ∧
      ¬ IsSimpleModule (Uq k q R) (VermaModuleB q R wt) := by
  classical
  have hfin : ¬ Module.Finite k (VermaModuleB q R wt) := VermaModuleB.not_finiteDimensional q R wt
  refine ⟨(isHighestWeightModule_iff_exists_surjective q R wt).mpr
    ⟨⟨⟨vermaVac q R wt, 0, vermaVac_ne_zero q R wt⟩⟩, LinearMap.id,
      Function.surjective_id⟩, hfin, fun hs => ?_⟩
  have hv := val_pow_sub_inv_ne_zero hq (C.d_pos default)
  set f := SimpleModule.toWeylModule q R wt n hv hwt with hf
  have hker : LinearMap.ker f = ⊥ := by
    rcases eq_bot_or_eq_top (LinearMap.ker f) with h | h
    · exact h
    · exfalso
      have h1 : vermaVac q R wt ∈ LinearMap.ker f := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, hf, SimpleModule.toWeylModule, VermaModuleB.lift_vermaVac] at h1
      exact Sl2Weyl.basisVec_ne_zero _ h1
  have hfin' : Module.Finite k (Sl2Weyl.WeylModule q R wt n hv hwt) :=
    Module.Finite.equiv (RepModule.of (columnRep (Sl2Weyl.rep q R wt n hv hwt)))
  have hinj : Function.Injective (f.restrictScalars k) :=
    (LinearMap.ker_eq_bot.mp hker : Function.Injective f)
  exact hfin (Module.Finite.of_injective (f.restrictScalars k) hinj)

end Verma

/-! ### The restricted quantum group -/

section Restricted

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] (ζ : kˣ)
variable {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k ζ (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k ζ (RootDatum.rootLattice C)) V]

/-- Link with the weight spaces and the type 1 representations of the restricted quantum group
at `ζ` (`QuantumGroup.RestrictedUq.weightSpace`, `QuantumGroup.RestrictedUq.IsTypeOne`).  Let
`ρ` be a representation of the restricted quantum group on the space of a `U_ζ`-module `V`, in
which every `K_i` acts as it does in the module.  Then the vectors of weight `x` for `ρ` have
weight `C.weight x` in the module, and if `ρ` is of type 1 then so is the module. -/
theorem restricted_weightSpace_le_weightSpace
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (hK : ∀ (i : I) (v : V),
      ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i)) v =
        Uq.K k ζ (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • v) :
    (∀ x : I → ℤ,
      RestrictedUq.weightSpace ρ x ≤ weightSpace ζ (RootDatum.rootLattice C) V (C.weight x)) ∧
      (RestrictedUq.IsTypeOne ρ → IsTypeOne ζ (RootDatum.rootLattice C) V) := by
  have hle : ∀ x : I → ℤ,
      RestrictedUq.weightSpace ρ x ≤ weightSpace ζ (RootDatum.rootLattice C) V (C.weight x) := by
    intro x v hv
    rw [mem_weightSpace_rootLattice_iff]
    intro i
    have h := (hv i).1
    rw [hK] at h
    rw [CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast]
    exact h
  refine ⟨hle, fun h => ?_⟩
  rw [isTypeOne_iff_iSup, eq_top_iff, ← h]
  refine iSup_le fun x => (hle x).trans ?_
  refine le_iSup₂_of_le (C.weight x) (fun i => ?_) le_rfl
  rw [LatticeDatum.rootLattice_root, CartanDatum.weight_single, one_mul]
  exact dvd_mul_right _ _

end Restricted

/-! ### Rank two: the vector module of quantum `𝔰𝔩₃` -/

section Sl3

variable {k : Type*} [Field k] {q : kˣ}

/-- Rank two: the vector module of quantum `𝔰𝔩₃`, for `q` not a root of unity.  It is a highest
weight module of highest weight `ϖ_1`, and its weight spaces at the weights `ϖ_1`, `ϖ_2 - ϖ_1` and
`-ϖ_2` are the lines through the basis vectors `e_0`, `e_1`, `e_2`. -/
theorem sl3_vectorModule (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hq' : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) :
    IsHighestWeightModule q (RootDatum.rootLattice (CartanDatum.typeA 2))
        (Sl3Vector.VectorModule q hq') ((CartanDatum.typeA 2).weight ![1, 0]) ∧
      ∀ j, weightSpace q (RootDatum.rootLattice (CartanDatum.typeA 2))
          (Sl3Vector.VectorModule q hq')
          ((CartanDatum.typeA 2).weight (Sl3Vector.weightCoord j)) =
        Submodule.span k {Sl3Vector.basisVec q hq' j} :=
  ⟨Sl3Vector.isHighestWeightModule_vectorModule, fun j => Sl3Vector.weightSpace_vectorModule hq j⟩

/-- Rank two, continued: in the vector module of quantum `𝔰𝔩₃`, for `q` not a root of unity, the
highest weight vectors are the non-zero multiples of `e_0`, of weight `ϖ_1`, and the character is
the sum of the three weights `ϖ_1`, `ϖ_2 - ϖ_1` and `-ϖ_2`. -/
theorem sl3_vectorModule_character (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hq' : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) :
    (∀ wt w, IsHighestWeightVector q (RootDatum.rootLattice (CartanDatum.typeA 2))
          (Sl3Vector.VectorModule q hq') wt w ↔
        wt = (CartanDatum.typeA 2).weight ![1, 0] ∧
          ∃ c : k, c ≠ 0 ∧ w = c • Sl3Vector.basisVec q hq' 0) ∧
      character q (RootDatum.rootLattice (CartanDatum.typeA 2)) (Sl3Vector.VectorModule q hq') =
        ∑ j, AddMonoidAlgebra.single
          ((CartanDatum.typeA 2).weight (Sl3Vector.weightCoord j)) (1 : ℤ) :=
  ⟨Sl3Vector.isHighestWeightVector_vectorModule_iff hq, Sl3Vector.character_vectorModule hq⟩

open Sl2Weyl in
/-- The character of the vector module of quantum `𝔰𝔩₃` over `ℚ` at `q = 2` is
`e^(ϖ_1) + e^(ϖ_2 - ϖ_1) + e^(-ϖ_2)`.  It is not invariant under `wt ↦ -wt`: the opposite weights
`-ϖ_1`, `ϖ_1 - ϖ_2` and `ϖ_2` are those of the dual module. -/
theorem character_sl3_vectorModule_rat
    (hq' : ((unitTwo : ℚˣ) : ℚ) - ((unitTwo⁻¹ : ℚˣ) : ℚ) ≠ 0) :
    character unitTwo (RootDatum.rootLattice (CartanDatum.typeA 2))
        (Sl3Vector.VectorModule unitTwo hq') =
      AddMonoidAlgebra.single ((CartanDatum.typeA 2).weight ![1, 0]) (1 : ℤ) +
        AddMonoidAlgebra.single ((CartanDatum.typeA 2).weight ![-1, 1]) (1 : ℤ) +
        AddMonoidAlgebra.single ((CartanDatum.typeA 2).weight ![0, -1]) (1 : ℤ) := by
  rw [Sl3Vector.character_vectorModule unitTwo_pow_ne_one, Fin.sum_univ_three]
  rfl

end Sl3

/-! ### Examples and non-examples in closed form -/

section Closed

open Sl2Weyl

universe u

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type u} [Field k] {q : kˣ} (R : LatticeDatum C Λ)

/-- A real example: for a datum of rank one, `q` not a root of unity and a weight `wt` with
`⟨wt, α^∨⟩ = n`, there is a module of dimension `n + 1` that is of type 1, that is a highest
weight module of highest weight `wt` and of no other weight, whose highest weight vectors are the
non-zero multiples of one vector, whose weight spaces at the `n + 1` weights `wt - j α` are
lines while all others are zero, and whose character is the sum of the `e^(wt - j α)`. -/
theorem exists_highestWeightModule_rankOne [Unique I] (wt : Λ →+ ℤ) (n : ℕ)
    (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ)) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Module (Uq k q R) V)
      (_ : IsScalarTower k (Uq k q R) V),
      Module.finrank k V = n + 1 ∧ IsTypeOne q R V ∧
      (∀ wt' : Λ →+ ℤ, IsHighestWeightModule q R V wt' ↔ wt' = wt) ∧
      (∃ v : V, ∀ (wt' : Λ →+ ℤ) (w : V), IsHighestWeightVector q R V wt' w ↔
        wt' = wt ∧ ∃ c : k, c ≠ 0 ∧ w = c • v) ∧
      (∀ j : Fin (n + 1),
        Module.finrank k (weightSpace q R V (wt - (j : ℕ) • R.pairing default)) = 1) ∧
      (∀ wt' : Λ →+ ℤ, (∀ j : Fin (n + 1), wt' ≠ wt - (j : ℕ) • R.pairing default) →
        weightSpace q R V wt' = ⊥) ∧
      character q R V =
        ∑ j : Fin (n + 1), AddMonoidAlgebra.single (wt - (j : ℕ) • R.pairing default) (1 : ℤ) := by
  have hv := val_pow_sub_inv_ne_zero hq (C.d_pos default)
  refine ⟨WeylModule q R wt n hv hwt, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, isTypeOne_weylModule hv hwt, fun wt' => ⟨fun h => ?_, fun h => ?_⟩,
    ⟨basisVec q R wt n hv hwt 0, fun wt' w => isHighestWeightVector_weylModule_iff hv hwt hq wt' w⟩,
    finrank_weightSpace_weylModule hv hwt hq,
    fun wt' h => weightSpace_weylModule_eq_bot hv hwt hq h, character_weylModule hv hwt hq⟩
  · rw [← (RepModule.of (columnRep (rep q R wt n hv hwt))).finrank_eq, Module.finrank_fin_fun]
  · by_contra hne
    exact not_isHighestWeightModule_weylModule hv hwt hq hne h
  · rw [h]
    exact isHighestWeightModule_weylModule hv hwt hq

/-- Two non-examples: for every datum and every `q` there is a module of dimension two which is
of type 1, all of whose vectors have weight `0`, and which is a highest weight module for no
weight; and when `2 ≠ 0` in `k`, `q` is not a root of unity and the lattice has an additive map
to `ℤ` with an odd value, there is a module of dimension one without any weight vector other than
`0`, which is therefore not of type 1. -/
theorem exists_not_isHighestWeightModule_and_not_isTypeOne :
    (∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Module (Uq k q R) V)
      (_ : IsScalarTower k (Uq k q R) V),
      Module.finrank k V = 2 ∧ IsTypeOne q R V ∧ weightSpace q R V 0 = ⊤ ∧
        ∀ wt : Λ →+ ℤ, ¬ IsHighestWeightModule q R V wt) ∧
    ((2 : k) ≠ 0 → (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) → ∀ (s : Λ →+ ℤ) (μ₀ : Λ), Odd (s μ₀) →
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Module (Uq k q R) V)
        (_ : IsScalarTower k (Uq k q R) V),
        Module.finrank k V = 1 ∧ (∀ wt : Λ →+ ℤ, weightSpace q R V wt = ⊥) ∧
          ¬ IsTypeOne q R V) := by
  refine ⟨⟨RepModule (Uq.scalarRep (Fin 2 → k) (Uq.trivialHom q R)), inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, isTypeOne_trivial q R _, weightSpace_trivial_zero q R _,
    not_isHighestWeightModule_trivial_plane q R⟩, fun h2 hq s μ₀ hs =>
    ⟨RepModule (Uq.scalarRep k (Uq.signHom q R s)), inferInstance, inferInstance, inferInstance,
      inferInstance, ?_, weightSpace_sign_eq_bot q R k h2 hq hs,
      not_isTypeOne_sign q R k h2 hq hs⟩⟩
  · rw [← (RepModule.of (Uq.scalarRep (Fin 2 → k) (Uq.trivialHom q R))).finrank_eq,
      Module.finrank_fin_fun]
  · rw [← (RepModule.of (Uq.scalarRep k (Uq.signHom q R s))).finrank_eq, Module.finrank_self]

end Closed

end WeightModuleSanity

end QuantumGroup
