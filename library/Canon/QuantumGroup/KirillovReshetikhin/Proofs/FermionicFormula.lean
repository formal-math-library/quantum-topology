import Canon.Lemmas.Fermionic.KirillovReshetikhin
import Canon.Lemmas.QuantumAffine.WeightBound
import Canon.Lemmas.QuantumGroup.HighestWeight.Multiplicity
import Canon.Lemmas.RootSystem.WeylMultiplicity
import Canon.QuantumGroup.KirillovReshetikhin.Proofs.QSystem
import Canon.QuantumGroup.KirillovReshetikhin.Statements

/-!
# The fermionic formula

Multiplicities in tensor products of Kirillov–Reshetikhin modules are fermionic sums.
-/

namespace QuantumGroup

open AddMonoidAlgebra in
/-- The fermionic formula.

Route: Hernandez quotes that the Q-system (`QuantumGroup.kirillovReshetikhin_qSystem_proved`) and a
convergence property of the normalised characters give the formula. Here the convergence is a bound
on the weight multiplicities at a fixed depth (`QuantumGroup.QuantumAffine.finrank_weightSpace_le`),
which with the Q-system makes the coefficients stationary (`Fermionic.QSystem.coeff_succ_eq`); the
fermionic series is then the product of the normalised characters and the Jacobian of the characters
for `k = 1`, by an inversion formula in truncated polynomials
(`Fermionic.QSystem.sum_binomial_eq_coeff`), and this Jacobian is the Weyl denominator
(`QuantumGroup.CartanDatum.IsFiniteType.weylAlternant_rho_eq_det`); both together are
`QuantumGroup.CartanDatum.IsFiniteType.fermionicSum_eq_coeff`. The multiplicities are read off the
character by Weyl's character formula (`QuantumGroup.Uq.exists_weylCharacter_multiplicity`,
`QuantumGroup.CartanDatum.IsFiniteType.weylAlternant_rho_mul_weylCharacter`). -/
theorem kirillovReshetikhin_fermionicFormula_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (q : ℂˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    (∀ (i : I) (m : ℕ+) (a : ℂˣ), ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : Module (QuantumAffine C q) V) (_ : IsScalarTower ℂ (QuantumAffine C q) V),
      QuantumAffine.IsKirillovReshetikhin C q V i m a) ∧
    ∀ (l : ℕ) (i : Fin l → I) (m : Fin l → ℕ+) (a : Fin l → ℂˣ) (V : Fin l → Type)
      [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)] [∀ p, Module (QuantumAffine C q) (V p)]
      [∀ p, IsScalarTower ℂ (QuantumAffine C q) (V p)] [∀ p, Module.Finite ℂ (V p)],
      (∀ p, QuantumAffine.IsKirillovReshetikhin C q (V p) (i p) (m p) (a p)) →
        ∀ y : I → ℤ, (∀ j, 0 ≤ y j) →
          (Uq.multiplicity q (RootDatum.rootLattice C)
              (Hopf.FDRep.tensorList (List.ofFn fun p => QuantumAffine.restrict C q (V p)))
              (C.weight y) : ℚ) =
            C.fermionicSum (∑ p, Finsupp.single (i p, m p) 1) y := by
  classical
  have hfin : C.IsFiniteType := hC.1
  have hq' : ¬ IsOfFinOrder q := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    exact hq n hn.ne' h1
  obtain ⟨Q, hex, hchar, h0, hrec⟩ := kirillovReshetikhin_qSystem_proved C hC q hq
  refine ⟨fun i m a => hex i m a, fun l i m a V _ _ _ _ _ hV y hy => ?_⟩
  -- the characters are the coefficients of the family `Q`
  have hcoeff : ∀ (i : I) (k : ℕ),
      (∀ μ, (Q i k).coeff μ ≠ 0 → ∃ d, μ = Pi.single i (k : ℤ) - C.natWeight d) ∧
        (Q i k).coeff (Pi.single i (k : ℤ)) = 1 ∧
        ∀ d : I →₀ ℕ, |(Q i k).coeff (Pi.single i (k : ℤ) - C.natWeight d)| ≤
          ((∏ r ∈ Finset.range (∑ j, (d j : ℤ)).toNat, Fintype.card I * (2 * r + 1) : ℕ) : ℤ) := by
    intro i k
    obtain ⟨W, _, _, _, _, hW⟩ := hex i k 1
    have := hW.1
    obtain ⟨hb, htop, hbd⟩ := QuantumAffine.finrank_weightSpace_le hq' hfin hW
    have hQ : ∀ μ, (Q i k).coeff μ =
        Module.finrank ℂ (QuantumAffine.weightSpace C q W μ) := fun μ => by
      rw [← hchar i k 1 W hW]
      exact (QuantumAffine.isTypeOne_character_restrict hq hW.2.1).2.2 μ
    refine ⟨fun μ hμ => ?_, by rw [hQ, htop, Nat.cast_one], fun d => ?_⟩
    · by_contra hd
      refine hμ ?_
      rw [hQ, hb μ fun β hβ hμβ => hd ⟨Finsupp.equivFunOnFinite.symm fun j => (β j).toNat, ?_⟩,
        finrank_bot, Nat.cast_zero]
      rw [hμβ, CartanDatum.natWeight]
      congr 2
      funext j
      exact (Int.toNat_of_nonneg (hβ j)).symm
    · rw [hQ, Nat.abs_cast, Int.ofNat_le]
      exact hbd _ fun j => Int.natCast_nonneg _
  -- invariance under the Weyl group
  have hinv : ∀ i s μ, (Q i 1).coeff (C.simpleReflection s μ) = (Q i 1).coeff μ := by
    intro i s μ
    obtain ⟨W, _, _, _, _, hW⟩ := hex i 1 1
    have := hW.1
    obtain ⟨h1, h2, -⟩ := QuantumAffine.isTypeOne_character_restrict hq hW.2.1
    obtain ⟨n, z, -, hz, -⟩ := Uq.exists_weylCharacter_multiplicity hfin hq _ h1
    have hsum : Q i 1 = ∑ j, C.weylCharacter (z j) :=
      mapDomain_injective C.weight_injective (by rw [← hchar i 1 1 W hW, ← h2, hz])
    rw [hsum, coeff_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← C.mapDomain_weylCharacter ⟨_, C.simpleReflectionEquiv_mem s⟩ (z j)]
    rw [← C.simpleReflectionEquiv_apply]
    exact Finsupp.mapDomain_apply (LinearEquiv.injective _) _ _
  -- the tensor product
  set M := fun p => QuantumAffine.restrict C q (V p)
  let f : Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice C)) → AddMonoidAlgebra ℤ (I → ℤ) :=
    fun N => Function.invFun (AddMonoidAlgebra.mapDomain C.weight)
      (character q (RootDatum.rootLattice C) (RepModule N.ρ))
  have hM : ∀ p, f (M p) = Q (i p) (m p) := fun p => by
    have h2 := (QuantumAffine.isTypeOne_character_restrict hq (hV p).2.1).2.1
    simp only [f, M, h2, hchar (i p) (m p) (a p) (V p) (hV p)]
    exact Function.leftInverse_invFun (mapDomain_injective C.weight_injective) _
  obtain ⟨hT1, hT2⟩ := Uq.isTypeOne_character_tensorList hq (List.ofFn M) f fun N hN => by
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hN
    refine ⟨(QuantumAffine.isTypeOne_character_restrict hq (hV p).2.1).1, ?_⟩
    rw [hM, ← hchar (i p) (m p) (a p) (V p) (hV p)]
    exact (QuantumAffine.isTypeOne_character_restrict hq (hV p).2.1).2.1
  obtain ⟨n, z, hz, hz1, hz2⟩ := Uq.exists_weylCharacter_multiplicity hfin hq _ hT1
  have hprod : ∏ p, Q (i p) (m p) = ∑ j, C.weylCharacter (z j) := by
    refine mapDomain_injective C.weight_injective ?_
    rw [← hz1, hT2, List.map_ofFn, List.prod_ofFn]
    congr 1
    exact Finset.prod_congr rfl fun p _ => (hM p).symm
  rw [hfin.fermionicSum_eq_coeff h0 hrec (fun i k => (hcoeff i k).1) (fun i k => (hcoeff i k).2.1)
    (fun i d => ⟨_, fun k => (hcoeff i k).2.2 d⟩) hinv,
    ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finset.prod_congr rfl fun p _ => show _ = Q (i p) (m p) by
      rw [Finsupp.prod_single_index] <;> simp,
    hprod, hz2 y hy, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply]
  simp only [mul_comm (C.weylCharacter _), hfin.weylAlternant_rho_mul_weylCharacter]
  have hpos : ∀ x : I → ℤ, C.IsDominant x → ∀ s, 0 < (x + C.rho) s := fun x hx s => by
    have : 0 ≤ x s := hx s
    rw [Pi.add_apply, CartanDatum.rho]
    omega
  rw [Finset.sum_congr rfl fun j _ =>
    hfin.coeff_weylAlternant_of_pos (hpos _ (hz j)) (hpos y hy)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Int.cast_natCast]
  simp

end QuantumGroup
