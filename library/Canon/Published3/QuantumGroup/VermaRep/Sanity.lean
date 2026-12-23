/-
Tests of the Verma module on the negative part and of its universal property.
-/
import Canon.Published3.QuantumGroup.VermaRep
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.VermaLift
import Mathlib

/-!
# The Verma module on the negative part, tested

* The isomorphism `x ↦ x v_λ` with the official Verma module respects the actions.
* The values that the source prescribes for `F i`, `E i` and `K μ`, and the uniqueness of the
  action with these values.
* Rank one: `E (F ^ (m + 1)) = [m + 1] [n - m] F ^ m`; two numerical values.
* The universal map sends the generator to the prescribed vector, and it is the only such map;
  there is no map that sends the generator to `F v_λ` in rank one at the weight `1`.
-/

namespace Published3.VermaRepSanity

open _root_.QuantumGroup Published3.QuantumGroup

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
variable (q : kˣ) (R : LatticeDatum C Λ) (wt : Λ →+ ℤ)

/-- Under `x ↦ x v_λ` the action on the negative part corresponds to that on the official Verma
module: `(u · x) v_λ = u (x v_λ)`. -/
theorem vermaRep_smul_vermaVac (u : Uq k q R) (x : Uq.negPart k q R) :
    ((vermaRep q R wt u x : Uq.negPart k q R) : Uq k q R) • vermaVac q R wt =
      u • ((x : Uq k q R) • vermaVac q R wt) := by
  have h : negPartEquiv q R wt (vermaRep q R wt u x) = u • negPartEquiv q R wt x :=
    (negPartEquiv q R wt).apply_symm_apply _
  exact h

/-- An element of the negative part is determined by what it does to the generator of the Verma
module. -/
theorem ext_of_smul {x y : Uq.negPart k q R}
    (h : (x : Uq k q R) • vermaVac q R wt = (y : Uq k q R) • vermaVac q R wt) : x = y :=
  (negPartEquiv q R wt).injective h

/-- The generator `F i` acts by left multiplication. -/
theorem vermaRep_F (i : I) (x : Uq.negPart k q R) :
    vermaRep q R wt (Uq.F k q R i) x = ⟨Uq.F k q R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ * x :=
  ext_of_smul q R wt <| by rw [vermaRep_smul_vermaVac, Subalgebra.coe_mul, mul_smul]

/-- The generator `E i` kills the unit. -/
theorem vermaRep_E_one (i : I) : vermaRep q R wt (Uq.E k q R i) 1 = 0 :=
  ext_of_smul q R wt <| by
    rw [vermaRep_smul_vermaVac, Subalgebra.coe_one, one_smul, E_smul_vermaVac, Subalgebra.coe_zero,
      zero_smul]

/-- The generator `K μ` multiplies the unit by `q ^ (wt μ)`. -/
theorem vermaRep_K_one (μ : Λ) :
    vermaRep q R wt (Uq.K k q R μ) 1 = ((q ^ wt μ : kˣ) : k) • (1 : Uq.negPart k q R) :=
  ext_of_smul q R wt <| by
    rw [vermaRep_smul_vermaVac, Subalgebra.coe_one, one_smul, K_smul_vermaVac, Subalgebra.coe_smul,
      Subalgebra.coe_one, smul_assoc, one_smul]

/-- The action on the negative part is the only one for which each `F i` acts by left
multiplication, each `E i` kills the unit and `K μ` multiplies the unit by `q ^ (wt μ)`. -/
theorem eq_vermaRep (ρ : Uq k q R →ₐ[k] Module.End k (Uq.negPart k q R))
    (hF : ∀ i x, ρ (Uq.F k q R i) x = ⟨Uq.F k q R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ * x)
    (hE : ∀ i, ρ (Uq.E k q R i) 1 = 0)
    (hK : ∀ μ, ρ (Uq.K k q R μ) 1 = ((q ^ wt μ : kˣ) : k) • (1 : Uq.negPart k q R)) :
    ρ = vermaRep q R wt := by
  set f : VermaModuleB q R wt →ₗ[Uq k q R] RepModule ρ :=
    VermaModuleB.lift q R wt (RepModule.of ρ 1)
      (fun i => by rw [RepModule.smul_of, hE, map_zero])
      (fun μ => by rw [RepModule.smul_of, hK, map_smul]) with hf
  have hx : ∀ x : Uq.negPart k q R, f ((x : Uq k q R) • vermaVac q R wt) = RepModule.of ρ x := by
    have hmul : ∀ u ∈ Uq.negPart k q R, ∀ (h : u ∈ Uq.negPart k q R) (y : Uq.negPart k q R),
        ρ u y = ⟨u, h⟩ * y := by
      intro u hu
      induction hu using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        exact fun _ y => hF i y
      | algebraMap c =>
        intro h y
        rw [AlgHom.commutes, Module.algebraMap_end_apply]
        exact Subtype.ext (by simp [Algebra.smul_def])
      | add u v hu hv h1 h2 =>
        intro h y
        rw [map_add, LinearMap.add_apply, h1 hu, h2 hv, ← add_mul]
        rfl
      | mul u v hu hv h1 h2 =>
        intro h y
        rw [map_mul, Module.End.mul_apply, h2 hv, h1 hu, ← mul_assoc]
        rfl
    intro x
    rw [map_smul, hf, VermaModuleB.lift_vermaVac, RepModule.smul_of, hmul x x.2 x.2, mul_one]
  refine AlgHom.ext fun u => LinearMap.ext fun x => (RepModule.of ρ).injective ?_
  rw [← RepModule.smul_of, ← hx, ← map_smul, ← vermaRep_smul_vermaVac, hx]

/-- The action of `E i` on the powers of `F i`, when `wt (root i) = d i * n`:
`E i (F i ^ (m + 1)) = [m + 1] [n - m] F i ^ m`, with quantum integers at `q_i = q ^ (d i)`. -/
theorem vermaRep_E_F_pow (i : I)
    (hv : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) {n : ℤ}
    (hn : wt (R.root i) = (C.d i : ℤ) * n) (m : ℕ) :
    vermaRep q R wt (Uq.E k q R i) (⟨Uq.F k q R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ ^ (m + 1)) =
      (qInt (q ^ C.d i) ((m + 1 : ℕ) : ℤ) * qInt (q ^ C.d i) (n - m)) •
        (⟨Uq.F k q R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ ^ m : Uq.negPart k q R) :=
  ext_of_smul q R wt <| by
    rw [vermaRep_smul_vermaVac, Subalgebra.coe_pow, Subalgebra.coe_smul, Subalgebra.coe_pow,
      smul_assoc]
    exact Uq.E_smul_F_pow_succ_smul (K_smul_vermaVac q R wt) (E_smul_vermaVac q R wt i) hv hn m

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The universal map sends the generator of the Verma module to the prescribed vector. -/
theorem vermaLift_vermaVac
    (w : {w : V // w ∈ weightSpace q R V wt ∧ ∀ i, Uq.E k q R i • w = 0}) :
    vermaLift q R V wt w (vermaVac q R wt) = w :=
  congrArg Subtype.val ((vermaLift q R V wt).left_inv w)

/-- A map of modules with the prescribed value on the generator is the universal map. -/
theorem eq_vermaLift (w : {w : V // w ∈ weightSpace q R V wt ∧ ∀ i, Uq.E k q R i • w = 0})
    (f : VermaModuleB q R wt →ₗ[Uq k q R] V) (hf : f (vermaVac q R wt) = w) :
    f = vermaLift q R V wt w :=
  ((vermaLift q R V wt).right_inv f).symm.trans (congrArg _ (Subtype.ext hf))

/-- The vector that belongs to a map of modules is the image of the generator. -/
theorem vermaLift_symm_apply (f : VermaModuleB q R wt →ₗ[Uq k q R] V) :
    ((vermaLift q R V wt).symm f : V) = f (vermaVac q R wt) := by
  rw [← vermaLift_vermaVac q R wt, Equiv.apply_symm_apply]

/-- The generator belongs to the identity map of the Verma module. -/
theorem vermaLift_symm_id :
    ((vermaLift q R (VermaModuleB q R wt) wt).symm LinearMap.id : VermaModuleB q R wt) =
      vermaVac q R wt :=
  vermaLift_symm_apply q R wt _

end General

/-! ### Quantum `𝔰𝔩₂` over `ℚ` at `q = 2` -/

/-- The unit `2` of `ℚ`. -/
noncomputable abbrev two : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- The root lattice datum of `𝔰𝔩₂`. -/
noncomputable abbrev slTwo : LatticeDatum (CartanDatum.rankOne 1 one_pos) (Unit →₀ ℤ) :=
  RootDatum.rootLattice (CartanDatum.rankOne 1 one_pos)

/-- The weight of `𝔰𝔩₂` whose value on the coroot is `n`. -/
noncomputable abbrev slTwoWeight (n : ℤ) : (Unit →₀ ℤ) →+ ℤ :=
  (CartanDatum.rankOne 1 one_pos).weight fun _ => n

/-- The weight `n` takes the value `n` on the root. -/
theorem slTwoWeight_root (n : ℤ) : slTwoWeight n (slTwo.root ()) =
    ((CartanDatum.rankOne 1 one_pos).d () : ℤ) * n := by
  simp [slTwoWeight, CartanDatum.weight, RootDatum.rootLattice]

/-- The number `2 - 1/2` is not zero. -/
theorem two_sub_inv_ne_zero : ((two ^ (CartanDatum.rankOne 1 one_pos).d () : ℚˣ) : ℚ) -
    (((two ^ (CartanDatum.rankOne 1 one_pos).d ())⁻¹ : ℚˣ) : ℚ) ≠ 0 := by
  simp only [CartanDatum.rankOne, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0]
  norm_num

/-- In the Verma module of highest weight `1`, the generator `K` doubles the unit. -/
theorem vermaRep_K_slTwo : vermaRep two slTwo (slTwoWeight 1) (Uq.K ℚ two slTwo (slTwo.root ())) 1 =
    (2 : ℚ) • (1 : Uq.negPart ℚ two slTwo) := by
  rw [vermaRep_K_one, slTwoWeight_root]
  simp [CartanDatum.rankOne]

/-- In the Verma module of highest weight `1`, the generator `E` sends `F` to `1`. -/
theorem vermaRep_E_F : vermaRep two slTwo (slTwoWeight 1) (Uq.E ℚ two slTwo ())
    ⟨Uq.F ℚ two slTwo (), Algebra.subset_adjoin ⟨(), rfl⟩⟩ = 1 := by
  have h := vermaRep_E_F_pow two slTwo (slTwoWeight 1) () two_sub_inv_ne_zero
    (slTwoWeight_root 1) 0
  simpa using h

/-- In the Verma module of highest weight `1`, the generator `E` kills `F ^ 2`. -/
theorem vermaRep_E_F_sq : vermaRep two slTwo (slTwoWeight 1) (Uq.E ℚ two slTwo ())
    (⟨Uq.F ℚ two slTwo (), Algebra.subset_adjoin ⟨(), rfl⟩⟩ ^ 2) = 0 := by
  have h := vermaRep_E_F_pow two slTwo (slTwoWeight 1) () two_sub_inv_ne_zero
    (slTwoWeight_root 1) 1
  simpa using h

/-- For the Verma module of highest weight `0`, the generator belongs to the identity map. -/
theorem vermaLift_symm_id_slTwo :
    ((vermaLift two slTwo (VermaModuleB two slTwo (slTwoWeight 0)) (slTwoWeight 0)).symm
      LinearMap.id : VermaModuleB two slTwo (slTwoWeight 0)) = vermaVac two slTwo (slTwoWeight 0) :=
  vermaLift_symm_id two slTwo (slTwoWeight 0)

/-- There is a map of modules from the Verma module of highest weight `-2` to that of highest
weight `0` that sends the generator to `F v`, because `E` kills `F v`. -/
theorem exists_vermaLift_F :
    ∃ f : VermaModuleB two slTwo (slTwoWeight 0 - slTwo.pairing ()) →ₗ[Uq ℚ two slTwo]
        VermaModuleB two slTwo (slTwoWeight 0),
      f (vermaVac two slTwo _) = Uq.F ℚ two slTwo () • vermaVac two slTwo (slTwoWeight 0) := by
  refine ⟨vermaLift two slTwo _ _ ⟨Uq.F ℚ two slTwo () • vermaVac two slTwo (slTwoWeight 0),
    F_smul_mem_weightSpace (K_smul_vermaVac two slTwo _) (), fun i => ?_⟩,
    vermaLift_vermaVac two slTwo _ _⟩
  have h := Uq.E_smul_F_pow_succ_smul (K_smul_vermaVac two slTwo (slTwoWeight 0))
    (E_smul_vermaVac two slTwo (slTwoWeight 0) ()) two_sub_inv_ne_zero (slTwoWeight_root 0) 0
  simpa using h

/-- No map of modules from a Verma module sends the generator to `F v` in the Verma module of
highest weight `1`, because `E` does not kill `F v`. -/
theorem not_exists_map_F (wt : (Unit →₀ ℤ) →+ ℤ) :
    ¬ ∃ f : VermaModuleB two slTwo wt →ₗ[Uq ℚ two slTwo] VermaModuleB two slTwo (slTwoWeight 1),
      f (vermaVac two slTwo wt) =
        Uq.F ℚ two slTwo () • vermaVac two slTwo (slTwoWeight 1) := by
  rintro ⟨f, hf⟩
  have h0 := ((vermaLift two slTwo _ wt).symm f).2.2 ()
  rw [vermaLift_symm_apply, hf] at h0
  have h := Uq.E_smul_F_pow_succ_smul (K_smul_vermaVac two slTwo (slTwoWeight 1))
    (E_smul_vermaVac two slTwo (slTwoWeight 1) ()) two_sub_inv_ne_zero (slTwoWeight_root 1) 0
  rw [zero_add, pow_one, h0, pow_zero, one_smul] at h
  refine vermaVac_ne_zero two slTwo (slTwoWeight 1) ?_
  simpa using h.symm

end Published3.VermaRepSanity
