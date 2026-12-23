import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.ParameterOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.TrivialTilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterTypeA
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleRankOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylPivotTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PermutationTrace

/-!
# Links of `sl₂` coloured by multiples of the trivial module

At every level the R-matrix on trivial modules is the identity, so a link with a multiple of the
trivial module on each component has the product of the multipliers as its only value.
-/

noncomputable section

open TensorProduct Module

namespace Canon.LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type*} [Field k] [CharZero k] {q s : kˣ} {J : Type*} [Fintype J]

/-- Copies of the trivial module, one for each colour. -/
abbrev TrivialPower (q : kˣ) (J : Type*) := J → WeylModule (typeA 1) q (0 : Fin 1 → ℕ)

/-- Type `A₁` has one reduced word of the longest element. -/
lemma longestWord_typeA_one {w : List (Fin 1)} (hw : (typeA 1).IsLongestWord w) : w = [0] := by
  rcases w with _ | ⟨a, w⟩
  · have h := hw.2 0 0
    simp at h
  rcases w with _ | ⟨b, w⟩
  · exact congrArg (fun x => [x]) (Subsingleton.elim a 0)
  · refine absurd (hw.1 w ?_) (by simp)
    obtain rfl := Subsingleton.elim a b
    rw [CartanDatum.wordProd_cons, CartanDatum.wordProd_cons, ← mul_assoc,
      CartanDatum.simpleReflection_mul_self, one_mul]

omit [Fintype J] in
lemma ofForm_dividedE_smul_trivial {r : ℕ} (hr : r ≠ 0) (x : TrivialPower q J) :
    ofForm (typeA 1) q (lusztigForm.dividedE (typeA 1) 0 r) • x = 0 := funext fun j => by
  obtain ⟨c, hc⟩ := exists_smul_weylVector_zero (x j)
  rw [Pi.smul_apply, ← hc, smul_comm, dividedE_smul_weylVector 0 hr, smul_zero, Pi.zero_apply]

omit [Fintype J] in
lemma weight_trivial {μ : Fin 1 → ℤ} {x : TrivialPower q J}
    (hx : x ∈ weightSpace (typeA 1) q (TrivialPower q J) μ) (hne : x ≠ 0) : μ 0 = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  obtain ⟨r, hr, e⟩ := exists_weight_weylModule (0 : Fin 1) fun h =>
    hj ((Submodule.mem_bot k).1 (h ▸ mem_weightSpace_pi.1 hx j))
  simp at hr
  simpa [hr] using e

lemma isTypeOne_trivial : IsTypeOne (typeA 1) q (TrivialPower q J) :=
  isTypeOne_pi fun _ => isTypeOne_weylModule _ _ _

lemma isRMatrixAction_trivial (hs : s ^ 2 = q) :
    IsRMatrixAction (typeA 1) q s [0] (TrivialPower q J) (TrivialPower q J) LinearMap.id := by
  refine ⟨by rw [NaturalModule.weightDenominator_A1, hs], NaturalModule.isLongestWord_A1,
    isTypeOne_trivial, isTypeOne_trivial,
    fun μ ν x hx y hy => ?_⟩
  have hne : ∀ m : Fin [(0 : Fin 1)].length → ℕ, m ≠ 0 →
      rMatrixTerm (typeA 1) q s [0] (TrivialPower q J) (TrivialPower q J) m μ ν x y = 0 := fun m hm => by
    have h0 : m 0 ≠ 0 := fun e => hm (funext fun r => by fin_cases r; exact e)
    rw [rMatrixTerm, NaturalModule.formMonomialE_eq, ofForm_dividedE_smul_trivial h0, TensorProduct.zero_tmul, smul_zero]
  refine ⟨(Set.finite_singleton 0).subset fun m hm => by_contra fun h => hm (hne m h), ?_⟩
  rw [finsum_eq_single _ 0 hne, rMatrixTerm, formMonomialE_zero, formMonomialF_zero, map_one,
    one_smul, one_smul]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rw [NaturalModule.symmetriserGcd_A1, NaturalModule.weightExponent_A1, Nat.cast_one, one_mul]
  simp [rMatrixCoefficient, monomialWeight, weight_trivial hx hx0, weight_trivial hy hy0,
    qFactorial]

omit [Fintype J] in
lemma colouredPivot_trivial [DecidableEq J] (j : J) :
    colouredPivot (typeA 1) q (fun _ : J => WeylModule (typeA 1) q (0 : Fin 1 → ℕ)) j =
      LinearMap.single k _ j ∘ₗ LinearMap.proj j := LinearMap.ext fun x => by
  obtain ⟨c, hc⟩ := exists_smul_weylVector_zero (x j)
  have hp : pivotalElement (typeA 1) q • weylVector (typeA 1) q (0 : Fin 1 → ℕ) =
      weylVector (typeA 1) q 0 := by
    have h2 : (typeA 1).twoRho = Finsupp.single 0 1 := by
      rw [CartanDatum.twoRho, CartanDatum.positiveRoots_A1, finsum_mem_singleton]
    rw [pivotalElement, h2, (mem_weightSpace.1 (weylVector_mem_weightSpace (D := typeA 1)
      (ζ := q) (n := (0 : Fin 1 → ℕ)))).1 0]
    simp
  rw [colouredPivot_apply, ← hc, smul_comm, hp, hc]
  simp

variable {n : ℕ} {β : BraidGroup n} {colour : Fin n → J}

/-- Coloured by trivial modules every link has the number one, and no other. -/
theorem isColouredInvariant_trivial_iff (hs : s ^ 2 = q) (hsurj : Function.Surjective colour)
    (hcomp : ∀ p, colour (BraidGroup.toPerm β p) = colour p)
    (hcycle : ∀ p q, colour p = colour q → (BraidGroup.toPerm β).SameCycle p q) (y : k) :
    IsColouredInvariant (typeA 1) q s
        (fun _ : J => WeylModule (typeA 1) q (0 : Fin 1 → ℕ)) β colour y ↔ y = 1 := by
  classical
  have : FiniteDimensional k (WeylModule (typeA 1) q (0 : Fin 1 → ℕ)) :=
    finite_weylModule q (0 : Fin 1)
  have hrep : ∀ i : Fin (n - 1),
      ((((factorPermutation k (TrivialPower q J) (Fin n)).comp BraidGroup.toPerm) (BraidGroup.σ i) :
          (Module.End k (⨂[k] _ : Fin n, TrivialPower q J))ˣ) :
        Module.End k (⨂[k] _ : Fin n, TrivialPower q J)) =
        pairMap ((TensorProduct.comm k (TrivialPower q J) (TrivialPower q J)).toLinearMap
          ∘ₗ LinearMap.id)
          (EnhancedYangBaxterOperator.left_ne_right i) := fun i => by
    rw [MonoidHom.comp_apply, BraidGroup.toPerm_σ,
      factorPermutation_swap (EnhancedYangBaxterOperator.left_ne_right i), LinearMap.comp_id]
  have hval : LinearMap.trace k (⨂[k] _ : Fin n, TrivialPower q J)
      ((factorPermutation k (TrivialPower q J) (Fin n) (BraidGroup.toPerm β) :
          Module.End k (⨂[k] _ : Fin n, TrivialPower q J)) *
        PiTensorProduct.map fun p => colouredPivot (typeA 1) q
          (fun _ : J => WeylModule (typeA 1) q (0 : Fin 1 → ℕ)) (colour p)) = 1 := by
    simp only [colouredPivot_trivial]
    rw [trace_factorPermutation_mul_projection _ colour hcomp hsurj hcycle]
    simp [finrank_weylModule q (0 : Fin 1)]
  constructor
  · intro h
    obtain ⟨-, -, -, -, word, R, ρ, hR, hρ, rfl⟩ := h.exists_eq_trace
    obtain rfl := longestWord_typeA_one hR.2.1
    obtain rfl := IsRMatrixAction.unique hR
      (isRMatrixAction_trivial hs)
    obtain rfl : ρ = (factorPermutation k (TrivialPower q J) (Fin n)).comp BraidGroup.toPerm :=
      BraidGroup.hom_ext fun i => Units.ext ((hρ i).trans (hrep i).symm)
    exact hval
  · rintro rfl
    exact .of_trace ⟨CartanDatum.TypeA.isFiniteType, inferInstance,
      fun _ => isTypeOne_weylModule _ _ _, hcomp, [0], LinearMap.id, _,
      isRMatrixAction_trivial hs, hrep,
      hval.symm⟩

end Canon.LusztigSpecialisation

namespace Canon.CartanDatum

variable {n : ℕ} {J : Type*} [Fintype J] {β : BraidGroup n} {component : Fin n → J}

/-- A link with the multiple `c` of the trivial module of `sl₂` on each component has the value
`c` to the power of its number of components, and no other. -/
lemma isColourValue_trivial_iff {ζ : ℂˣ} (hsurj : Function.Surjective component)
    (hcomp : ∀ p, component (BraidGroup.toPerm β p) = component p)
    (hcycle : ∀ p q, component p = component q → (BraidGroup.toPerm β).SameCycle p q) (c : ℂ)
    (hc : c ≠ 0) (x : ℂ) :
    (typeA 1).IsColourValue ζ β component (fun _ : J => Finsupp.single 0 c) x ↔
      x = c ^ Fintype.card J := by
  classical
  have hN : (typeA 1).connectionIndex = 2 := by
    rw [TypeA.isFiniteType.connectionIndex_eq_natAbs_det]
    simp [typeA, CartanMatrix.A]
  have hs : (typeA 1).rMatrixRoot ζ ^ 2 = (typeA 1).quantumParameter ζ := by
    simp [rMatrixRoot, quantumParameter, hN, NaturalModule.weightDenominator_A1]
  have hmem : ∀ g : J → Fin 1 → ℕ,
      (g ∈ Fintype.piFinset fun _ : J => (Finsupp.single (0 : Fin 1 → ℕ) c).support) ↔
        g = fun _ => 0 := fun g => by
    simp only [Fintype.mem_piFinset]
    exact ⟨fun h => funext fun u => by simpa using Finsupp.support_single_subset (h u),
      fun h u => by simp [h, hc]⟩
  have key := fun y => LusztigSpecialisation.isColouredInvariant_trivial_iff (J := J) hs
    hsurj hcomp hcycle y
  constructor
  · rintro ⟨-, value, hv, rfl⟩
    rw [Finset.sum_eq_single (fun _ => 0)
        (fun g hg hne => absurd ((hmem g).1 (by convert hg)) hne)
        fun h => absurd (by convert (hmem _).2 rfl) h,
      (key _).1 (hv (fun _ => 0) (by convert (hmem _).2 rfl))]
    simp
  · rintro rfl
    refine ⟨componentLabelling_iff.2 ⟨hsurj, hcomp, hcycle⟩, fun _ => 1, fun g hg => ?_, ?_⟩
    · obtain rfl := (hmem g).1 (by convert hg)
      exact (key _).2 rfl
    · rw [Finset.sum_eq_single (fun _ => 0)
        (fun g hg hne => absurd ((hmem g).1 (by convert hg)) hne)
        fun h => absurd (by convert (hmem _).2 rfl) h]
      simp

end Canon.CartanDatum

end
