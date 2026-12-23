import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.SmallQuantumGroup


noncomputable section

open scoped Matrix

namespace Matrix.Realization

variable {I : Type*} [Fintype I] {A : Matrix I I ℤ} {𝕜 H : Type*} [Field 𝕜] [CharZero 𝕜]
  [AddCommGroup H] [Module 𝕜 H] (R : A.Realization 𝕜 H) (hA : A.IsGeneralizedCartan)

def IsReducedWord (w : R.weylGroup hA) (l : List I) : Prop :=
  (l.map (R.simpleReflection hA)).prod = w ∧
    ∀ l' : List I, (l'.map (R.simpleReflection hA)).prod = w → l.length ≤ l'.length

def reducedWord (w : R.weylGroup hA) : List I :=
  Classical.choose (p := R.IsReducedWord hA w) <| by
    classical
    have hex : ∃ m, ∃ l : List I, l.length = m ∧ (l.map (R.simpleReflection hA)).prod = w := by
      obtain ⟨l, hl⟩ : ∃ l : List I, (l.map (R.simpleReflection hA)).prod = w :=
        Subgroup.closure_induction (k := Set.range (R.simpleReflection hA))
          (p := fun g _ => ∃ l : List I, (l.map (R.simpleReflection hA)).prod = g)
          (fun _ ⟨i, hi⟩ => ⟨[i], by
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hi]⟩)
          ⟨[], by simp only [List.map_nil, List.prod_nil]⟩
          (fun _ _ _ _ ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ => ⟨l₁ ++ l₂, by
            simp only [List.map_append, List.prod_append, h₁, h₂]⟩)
          (fun _ _ ⟨l, h⟩ => ⟨l.reverse, by
            rw [← h, List.prod_inv_reverse, List.map_reverse, List.map_map]
            rfl⟩) w.2
      exact ⟨_, l, rfl, hl⟩
    obtain ⟨l, hl, hw⟩ := Nat.find_spec hex
    exact ⟨l, hw, fun l' hl' => hl ▸ Nat.find_min' hex ⟨l', rfl, hl'⟩⟩

end Matrix.Realization

namespace QuantumGroup.DrinfeldJimbo

section CaseTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}
  (w : List ι) (R : Type*) [CommRing R] (ζ : Rˣ) (p : ℕ)

local notation "𝕌" => DrinfeldJimbo ℚ A P C
local notation "𝕧" => ratParam ℚ

def cartanBracket (ν : ι → ℤ) (c : ℤ) : 𝕌 :=
  let d := (ν ⬝ᵥ A *ᵥ ν) / 2
  (((𝕧 ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((𝕧 ^ (-d) : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ •
    (((𝕧 ^ (d * c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • K (∑ a, ν a • C a) -
      ((𝕧 ^ (-(d * c)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • K (-∑ a, ν a • C a))

end CaseTwo

section Extremal

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ)
  {M : Type*} [AddCommGroup M] [Module (DrinfeldJimbo k A P C) M]

local notation "𝕧" => ratParam k

def simpleReflectionWeight (i : ι) (n : ι → ℤ) : ι → ℤ := fun j => n j - n i * cartanOfGram A i j

def lusztigBraidWordOperator : List ι → (ι → ℤ) → M → M
  | [], _, x => x
  | i :: l, n, x => lusztigBraidOperator k A P C i ((l.foldr (simpleReflectionWeight A) n) i)
      (lusztigBraidWordOperator l n x)

structure HighestWeightVector (M : Type*) [AddCommGroup M] [Module (DrinfeldJimbo k A P C) M]
    (n : ι → ℤ) where
  vec : M
  vec_ne_zero : vec ≠ 0
  E_smul_vec (i : ι) : (E i : DrinfeldJimbo k A P C) • vec = 0
  K_smul_vec (i : ι) : (K (C i) : DrinfeldJimbo k A P C) • vec =
    algebraMap (RatFunc k) (DrinfeldJimbo k A P C)
      ((𝕧 ^ (A i i / 2 * n i) : (RatFunc k)ˣ) : RatFunc k) • vec

variable {k A P C} in
def HighestWeightVector.extremalVector {n : ι → ℤ} (x : HighestWeightVector k A P C M n)
    (l : List ι) : M :=
  lusztigBraidWordOperator k A P C l n x.vec

section Weyl

variable {𝕜 H : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup H] [Module 𝕜 H]
  (Rz : (cartanOfGram A)ᵀ.Realization 𝕜 H) (hA : (cartanOfGram A)ᵀ.IsGeneralizedCartan)

def lusztigWeylOperator (w : Rz.weylGroup hA) (n : ι → ℤ) (x : M) : M :=
  lusztigBraidWordOperator k A P C (Rz.reducedWord hA w) n x

variable {k A P C} in
def HighestWeightVector.weylExtremalVector {n : ι → ℤ} (x : HighestWeightVector k A P C M n)
    (w : Rz.weylGroup hA) : M :=
  lusztigWeylOperator k A P C Rz hA w n x.vec

end Weyl

end Extremal

end QuantumGroup.DrinfeldJimbo
