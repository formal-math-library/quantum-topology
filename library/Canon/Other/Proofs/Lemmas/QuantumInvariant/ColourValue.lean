import Canon.Other.Proofs.Lemmas.QuantumGroup.ConnectionIndex
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModuleAtOne
import Canon.Other.Proofs.QuantumInvariant.ColourValue

/-!
# Coloured links at the level one

At the level one the R-matrix is the identity and the pivotal element is one, so the value of a
coloured link is the product over its components of the dimensions of their colours.
-/

noncomputable section

open Module

namespace Canon

namespace CartanDatum

open LusztigSpecialisation (WeylModule)

variable {I : Type*} {D : CartanDatum I}

/-- At `v = 1` the quantum dimension is the dimension. -/
lemma quantumDimension_one {k : Type*} [Field k] [CharZero k] (w : I → ℕ)
    [FiniteDimensional k (WeylModule D (1 : kˣ) w)] :
    D.weylQuantumDimension (1 : kˣ) w = finrank k (WeylModule D (1 : kˣ) w) := by
  rw [weylQuantumDimension, quantumDimension, show DistribSMul.toLinearMap k (WeylModule D (1 : kˣ) w)
      (LusztigSpecialisation.pivotalElement D (1 : kˣ)) = LinearMap.id from LinearMap.ext fun v =>
        LusztigSpecialisation.pivotalElement_smul_one
          (LusztigSpecialisation.isTypeOne_weylModule D 1 w) v, LinearMap.trace_id]

variable [Fintype I] {n : ℕ} {J : Type*} [Fintype J] {β : BraidGroup n} {component : Fin n → J}

omit [Fintype I] [Fintype J] in
/-- A surjective labelling that is constant on the cycles of the braid and separates them numbers
the components. -/
lemma componentLabelling_iff :
    (Function.Surjective component ∧
        ∀ p q, component p = component q ↔ (BraidGroup.toPerm β).SameCycle p q) ↔
      Function.Surjective component ∧ (∀ p, component (BraidGroup.toPerm β p) = component p) ∧
        ∀ p q, component p = component q → (BraidGroup.toPerm β).SameCycle p q := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun p => (h _ _).2 ?_, fun p q => (h p q).1⟩,
    fun h p q => ⟨h.2 p q, fun hpq => ?_⟩⟩
  · exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)
  · obtain ⟨i, -, rfl⟩ := hpq.exists_pow_eq'
    clear hpq
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h.1, ih]

/-- At the level one, with the components the cycles of the braid, the value is the product of the
dimensions of the colours. -/
lemma isColourValue_one_iff (hsurj : Function.Surjective component)
    (hcomp : ∀ p, component (BraidGroup.toPerm β p) = component p)
    (hcycle : ∀ p q, component p = component q → (BraidGroup.toPerm β).SameCycle p q)
    {C : J → Colour I ℂ} [∀ w : I → ℕ, FiniteDimensional ℂ (WeylModule D (1 : ℂˣ) w)]
    (hD : D.IsFiniteType) (hlongest : ∃ word : List I, D.IsLongestWord word) (x : ℂ) :
    D.IsColourValue 1 β component C x ↔
      x = ∏ j, (C j).sum fun w c => c * finrank ℂ (WeylModule D (1 : ℂˣ) w) := by
  classical
  have hone : ∀ q r : ℂˣ, q = 1 → r = 1 → ∀ (g : J → I → ℕ) (y : ℂ),
      LusztigSpecialisation.IsColouredInvariant D q r
          (fun j => WeylModule D q (g j)) β component y ↔
        y = ∏ j, (finrank ℂ (WeylModule D (1 : ℂˣ) (g j)) : ℂ) := by
    rintro q r rfl rfl g y
    rw [LusztigSpecialisation.isColouredInvariant_one_iff
      (fun j => LusztigSpecialisation.isTypeOne_weylModule D 1 _) hcomp hsurj hcycle]
    exact and_iff_right ⟨hD, hlongest⟩
  simp only [IsColourValue, hone (D.quantumParameter 1) (D.rMatrixRoot 1) (one_pow _) (one_pow _)]
  have key : ∀ value : (J → I → ℕ) → ℂ,
      (∀ g ∈ Fintype.piFinset fun j => (C j).support,
        value g = ∏ j, (finrank ℂ (WeylModule D (1 : ℂˣ) (g j)) : ℂ)) →
      ∑ g ∈ Fintype.piFinset (fun j => (C j).support), (∏ j, C j (g j)) * value g =
        ∏ j, (C j).sum fun w c => c * finrank ℂ (WeylModule D (1 : ℂˣ) w) := fun value h => by
    simp only [Finsupp.sum, Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun g hg => by rw [h g hg, ← Finset.prod_mul_distrib]
  exact ⟨fun h => by obtain ⟨-, value, hv, rfl⟩ := h; exact key value hv,
    fun h => ⟨componentLabelling_iff.2 ⟨hsurj, hcomp, hcycle⟩, _, fun g _ => rfl,
      h.trans (key _ fun g _ => rfl).symm⟩⟩

/-- The parameter of the R-matrix is a root of `v` of order the denominator of the form. -/
lemma IsFiniteType.rMatrixRoot_pow (h : D.IsFiniteType) (ζ : ℂˣ) :
    D.rMatrixRoot ζ ^ D.weightDenominator = D.quantumParameter ζ := by
  rw [rMatrixRoot, quantumParameter, ← pow_mul,
    Nat.div_mul_cancel h.weightDenominator_dvd_connectionIndex]

end CartanDatum

end Canon

end
