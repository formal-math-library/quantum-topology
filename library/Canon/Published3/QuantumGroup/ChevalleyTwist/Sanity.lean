/-
Tests of the twist of a module by the Chevalley involution.
-/
import Canon.Published3.QuantumGroup.ChevalleyTwist
import Canon.QuantumGroup.Verma
import Canon.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.VermaLift
import Mathlib

/-!
# The twist by the Chevalley involution, tested

* The action of the generators; twisting twice gives the module back; weights change their sign.
* The twist of a Verma module: its generator is killed by the `F i` and has the opposite weight.
  In rank one `E` acts injectively on it, so that it has no highest weight vector and is not
  isomorphic to a Verma module.
-/

namespace Published3.ChevalleyTwistSanity

open _root_.QuantumGroup Published3.QuantumGroup

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
variable (q : kˣ) (R : LatticeDatum C Λ)
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- An element acts on the twist as its image under the involution acts on the module. -/
theorem smul_of (u : Uq k q R) (v : V) :
    u • ChevalleyTwist.of q R V v = ChevalleyTwist.of q R V (chevalleyInvolution k q R u • v) :=
  rfl

/-- The generator `E i` acts on the twist as `F i` on the module. -/
theorem E_smul_of (i : I) (v : V) :
    Uq.E k q R i • ChevalleyTwist.of q R V v = ChevalleyTwist.of q R V (Uq.F k q R i • v) := by
  rw [smul_of]
  exact congrArg (fun u => ChevalleyTwist.of q R V (u • v)) (Uq.chevalleyHom_E i)

/-- The generator `F i` acts on the twist as `E i` on the module. -/
theorem F_smul_of (i : I) (v : V) :
    Uq.F k q R i • ChevalleyTwist.of q R V v = ChevalleyTwist.of q R V (Uq.E k q R i • v) := by
  rw [smul_of]
  exact congrArg (fun u => ChevalleyTwist.of q R V (u • v)) (Uq.chevalleyHom_F i)

/-- The generator `K μ` acts on the twist as `K (-μ)` on the module. -/
theorem K_smul_of (μ : Λ) (v : V) :
    Uq.K k q R μ • ChevalleyTwist.of q R V v = ChevalleyTwist.of q R V (Uq.K k q R (-μ) • v) := by
  rw [smul_of]
  exact congrArg (fun u => ChevalleyTwist.of q R V (u • v)) (Uq.chevalleyHom_K μ)

/-- Twisting twice gives the module back. -/
theorem exists_equiv_twist_twist :
    ∃ e : V ≃ₗ[Uq k q R] ChevalleyTwist q R (ChevalleyTwist q R V),
      ∀ v, e v = ChevalleyTwist.of q R _ (ChevalleyTwist.of q R V v) := by
  refine ⟨{ toFun v := ChevalleyTwist.of q R _ (ChevalleyTwist.of q R V v)
            invFun w := (ChevalleyTwist.of q R V).symm ((ChevalleyTwist.of q R _).symm w)
            map_add' _ _ := rfl
            map_smul' u v := ?_
            left_inv _ := rfl
            right_inv _ := rfl }, fun _ => rfl⟩
  rw [RingHom.id_apply, smul_of, smul_of]
  exact congrArg (fun u : Uq k q R => ChevalleyTwist.of q R _ (ChevalleyTwist.of q R V (u • v)))
    (DFunLike.congr_fun (Uq.chevalleyHom_comp_self (k := k) (q := q) (R := R)) u).symm

/-- A vector of weight `wt` has the weight `-wt` in the twist, and conversely. -/
theorem of_mem_weightSpace_iff {wt : Λ →+ ℤ} {v : V} :
    ChevalleyTwist.of q R V v ∈ weightSpace q R (ChevalleyTwist q R V) (-wt) ↔
      v ∈ weightSpace q R V wt := by
  have key : ∀ μ : Λ, Uq.K k q R μ • ChevalleyTwist.of q R V v =
      ((q ^ (-wt) μ : kˣ) : k) • ChevalleyTwist.of q R V v ↔
        Uq.K k q R (-μ) • v = ((q ^ wt (-μ) : kˣ) : k) • v := fun μ => by
    rw [K_smul_of, ← map_smul, (ChevalleyTwist.of q R V).injective.eq_iff, AddMonoidHom.neg_apply,
      map_neg]
  exact ⟨fun h μ => by simpa using (key (-μ)).mp (h (-μ)), fun h μ => (key μ).mpr (h (-μ))⟩

end General

/-! ### The twist of a Verma module of quantum `𝔰𝔩₂` over `ℚ` at `q = 2` -/

/-- The unit `2` of `ℚ`. -/
noncomputable abbrev two : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- The root lattice datum of `𝔰𝔩₂`. -/
noncomputable abbrev slTwo : LatticeDatum (CartanDatum.rankOne 1 one_pos) (Unit →₀ ℤ) :=
  RootDatum.rootLattice (CartanDatum.rankOne 1 one_pos)

/-- The generator of the twist of a Verma module is killed by `F`: it is a lowest weight vector. -/
theorem F_smul_of_vermaVac :
    Uq.F ℚ two slTwo () •
      ChevalleyTwist.of two slTwo (VermaModuleB two slTwo 0) (vermaVac two slTwo 0) = 0 := by
  rw [F_smul_of, E_smul_vermaVac, map_zero]

/-- The generator of the twist of a Verma module is not killed by `E`. -/
theorem E_smul_of_vermaVac_ne_zero :
    Uq.E ℚ two slTwo () •
      ChevalleyTwist.of two slTwo (VermaModuleB two slTwo 0) (vermaVac two slTwo 0) ≠ 0 := by
  rw [E_smul_of, ne_eq, LinearEquiv.map_eq_zero_iff]
  have := (VermaModuleB.linearIndependent_F_pow_smul_vermaVac two slTwo 0).ne_zero 1
  rwa [pow_one] at this

/-- On the twist of a Verma module `E` acts injectively, so that it has no highest weight vector. -/
theorem not_isHighestWeightVector (wt : (Unit →₀ ℤ) →+ ℤ)
    (w : ChevalleyTwist two slTwo (VermaModuleB two slTwo 0)) :
    ¬ IsHighestWeightVector two slTwo (ChevalleyTwist two slTwo (VermaModuleB two slTwo 0)) wt
      w := by
  rintro ⟨hw, -, hE⟩
  obtain ⟨v, rfl⟩ := (ChevalleyTwist.of two slTwo (VermaModuleB two slTwo 0)).surjective w
  have h1 := hE ()
  rw [E_smul_of, LinearEquiv.map_eq_zero_iff] at h1
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (VermaModuleB.span_F_pow_smul_vermaVac two slTwo 0 ▸ Submodule.mem_top :
      v ∈ Submodule.span ℚ (Set.range fun j : ℕ => Uq.F ℚ two slTwo () ^ j • vermaVac two slTwo 0))
  have h2 : c.sum (fun j a => a • Uq.F ℚ two slTwo () ^ (j + 1) • vermaVac two slTwo 0) = 0 := by
    rw [← h1, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ', mul_smul, smul_comm (Uq.F ℚ two slTwo ()) (c j)]
  have h3 := (VermaModuleB.linearIndependent_F_pow_smul_vermaVac two slTwo 0).comp _
    (add_left_injective 1)
  have h4 : c = 0 := linearIndependent_iff.mp h3 c h2
  exact hw (by rw [h4, Finsupp.sum_zero_index, map_zero])

end Published3.ChevalleyTwistSanity
