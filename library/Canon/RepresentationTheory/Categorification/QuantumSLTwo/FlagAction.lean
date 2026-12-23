import Canon.RepresentationTheory.Categorification.QuantumSLTwo.Relations
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

open MvPolynomial Finset

noncomputable section

namespace KhovanovLauda

inductive FlagVar (N ℓ : ℕ) : Type
  | u (i : Fin ℓ) (j : Fin N)
  | q (i : Fin ℓ) (j : Fin N)
  | xi (i : Fin ℓ)

def FlagWeights (N : ℕ) (ns : List ℤ) : Prop :=
  ns ≠ [] ∧ (∀ n ∈ ns, (n + N) % 2 = 0 ∧ -(N : ℤ) ≤ n ∧ n ≤ N) ∧
    ∀ i i' : Fin ns.length, i'.val = i.val + 1 → ns.get i' = ns.get i + 2 ∨ ns.get i = ns.get i' + 2

variable (N : ℕ) {ℓ : ℕ}

def flagChernU (i : Fin ℓ) : ℕ → MvPolynomial (FlagVar N ℓ) ℚ
  | 0 => 1
  | j + 1 => if h : j < N then X (.u i ⟨j, h⟩) else 0

def flagChernQ (i : Fin ℓ) : ℕ → MvPolynomial (FlagVar N ℓ) ℚ
  | 0 => 1
  | j + 1 => if h : j < N then X (.q i ⟨j, h⟩) else 0

def flagRelations (ns : List ℤ) : Set (MvPolynomial (FlagVar N ns.length) ℚ) :=
  {r | (∃ i d, r = ∑ j ∈ range (d + 2), flagChernU N i j * flagChernQ N i (d + 1 - j)) ∨
    (∃ (i i' : Fin ns.length) (d : ℕ), i'.val = i.val + 1 ∧ r =
      if ns.get i' = ns.get i + 2 then
        flagChernU N i' (d + 1) - (flagChernU N i (d + 1) + X (.xi i) * flagChernU N i d)
      else flagChernU N i (d + 1) - (flagChernU N i' (d + 1) + X (.xi i) * flagChernU N i' d)) ∨
    (∃ (i : Fin ns.length) (j : Fin N), ns.get i + N ≤ 2 * (j : ℤ) ∧ r = X (.u i j)) ∨
    (∃ (i : Fin ns.length) (j : Fin N), N - ns.get i ≤ 2 * (j : ℤ) ∧ r = X (.q i j)) ∨
    (∃ i : Fin ns.length, i.val + 1 = ns.length ∧ r = X (.xi i)) ∨
    (¬ FlagWeights N ns ∧ r = 1)}

abbrev FlagRing (ns : List ℤ) : Type :=
  MvPolynomial (FlagVar N ns.length) ℚ ⧸ Ideal.span (flagRelations N ns)

def weightIndex (n : ℤ) : ℤ := (n + N) / 2

def flagVarAt (p : Fin ℓ) : FlagVar N 1 → MvPolynomial (FlagVar N ℓ) ℚ
  | .u _ j => X (.u p j)
  | .q _ j => X (.q p j)
  | .xi _ => 0

def flagDegree : FlagVar N ℓ → ℤ
  | .u _ j => 2 * ((j : ℕ) + 1 : ℤ)
  | .q _ j => 2 * ((j : ℕ) + 1 : ℤ)
  | .xi _ => 2

namespace FlagRing

variable {N} {ns : List ℤ}

def chernU (i : Fin ns.length) (d : ℤ) : FlagRing N ns :=
  if d < 0 then 0 else Ideal.Quotient.mk _ (flagChernU N i d.toNat)

def chernQ (i : Fin ns.length) (d : ℤ) : FlagRing N ns :=
  if d < 0 then 0 else Ideal.Quotient.mk _ (flagChernQ N i d.toNat)

def xi (i : Fin ns.length) : FlagRing N ns := Ideal.Quotient.mk _ (X (.xi i))

def gradedPiece (d : ℤ) : Submodule ℚ (FlagRing N ns) :=
  (weightedHomogeneousSubmodule ℚ (flagDegree N) d).map (Ideal.Quotient.mkₐ ℚ _).toLinearMap

def positionHom (p : Fin ns.length) {n : ℤ} (hp : ns.get p = n) :
    FlagRing N [n] →+* FlagRing N ns :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (aeval (flagVarAt N p)).toRingHom) (by
    have hU (i : Fin 1) (j : ℕ) : aeval (flagVarAt N p) (flagChernU N i j) = flagChernU N p j := by
      cases j with
      | zero => simp only [flagChernU, map_one]
      | succ j => simp only [flagChernU]; split_ifs <;> simp only [aeval_X, flagVarAt, map_zero]
    have hQ (i : Fin 1) (j : ℕ) : aeval (flagVarAt N p) (flagChernQ N i j) = flagChernQ N p j := by
      cases j with
      | zero => simp only [flagChernQ, map_one]
      | succ j => simp only [flagChernQ]; split_ifs <;> simp only [aeval_X, flagVarAt, map_zero]
    have hn (i : Fin [n].length) : [n].get i = n := List.mem_singleton.1 (List.get_mem _ i)
    intro a ha
    rw [← RingHom.mem_ker]
    refine Ideal.span_le.2 (fun r hr => ?_) ha
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rcases hr with ⟨i, d, rfl⟩ | ⟨i, i', d, h, rfl⟩ | ⟨i, j, hj, rfl⟩ | ⟨i, j, hj, rfl⟩ |
      ⟨i, -, rfl⟩ | ⟨hw, rfl⟩
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, hU, hQ]
      exact Ideal.subset_span (Or.inl ⟨p, d, rfl⟩)
    · have := i'.2
      simp only [List.length_singleton] at this
      omega
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, flagVarAt]
      exact Ideal.subset_span (Or.inr (Or.inr (Or.inl ⟨p, j, by rw [hp]; rwa [hn] at hj, rfl⟩)))
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, flagVarAt]
      exact Ideal.subset_span
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, j, by rw [hp]; rwa [hn] at hj, rfl⟩))))
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, flagVarAt]
      exact Ideal.zero_mem _
    · rw [map_one]
      refine Ideal.subset_span (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fun h => hw ?_, rfl⟩)))))
      refine ⟨List.cons_ne_nil _ _, fun m hm => ?_, fun i i' hi => ?_⟩
      · rw [List.mem_singleton.1 hm, ← hp]
        exact h.2.1 _ (List.get_mem ns p)
      · have := i'.2
        simp only [List.length_singleton] at this
        omega)

def headHom {n : ℤ} (h : ns.head? = some n) : FlagRing N [n] →+* FlagRing N ns :=
  positionHom ⟨0, List.length_pos_iff.2 (by rintro rfl; cases h)⟩ (by
    cases ns with
    | nil => cases h
    | cons a l => exact Option.some.inj h)

def lastHom {n : ℤ} (h : ns.getLast? = some n) : FlagRing N [n] →+* FlagRing N ns :=
  positionHom ⟨ns.length - 1,
    Nat.sub_lt (List.length_pos_iff.2 (by rintro rfl; cases h)) Nat.one_pos⟩ (by
    obtain ⟨_, h'⟩ := List.getElem?_eq_some_iff.1 (List.getLast?_eq_getElem?.symm.trans h)
    exact h')

end FlagRing

open FlagRing

def regions {a : Weight} : {b : Weight} → Quiver.Path a b → List ℤ
  | _, .nil => [(a : ℤ)]
  | b, .cons p _ => regions p ++ [show ℤ from b]

def Gen.gammaShift : {a b : Weight} → Gen a b → ℤ
  | _, _, .E n => 1 - N + weightIndex N n
  | _, _, .F n => 1 - weightIndex N (n + 2)

def wordGammaShift {a : Weight} : {b : Weight} → Quiver.Path a b → ℤ
  | _, .nil => 0
  | _, .cons p g => wordGammaShift p + g.gammaShift N

abbrev GammaOneCarrier {a b : Weight} (x : OneMorphism a b) : Type :=
  ∀ i : Fin (List.length x), FlagRing N (regions (x.get i).1)

def gammaOneShift {a b : Weight} (x : OneMorphism a b) (i : Fin (List.length x)) : ℤ :=
  (x.get i).2 + wordGammaShift N (x.get i).1

def GammaOne {a b : Weight} (x : OneMorphism a b) (j : ℤ) : Submodule ℚ (GammaOneCarrier N x) :=
  Submodule.pi Set.univ fun i => gradedPiece (j - gammaOneShift N x i)

def gammaDot (n : ℤ) : FlagRing N [n, n + 2] →ₗ[ℚ] FlagRing N [n, n + 2] :=
  LinearMap.mulLeft ℚ (xi ⟨0, Nat.zero_lt_succ _⟩)

def gammaDotF (n : ℤ) : FlagRing N [n + 2, n] →ₗ[ℚ] FlagRing N [n + 2, n] :=
  LinearMap.mulLeft ℚ (xi ⟨0, Nat.zero_lt_succ _⟩)

def divDiff {A : Type*} [CommRing A] (a b : A) (m₁ m₂ : ℕ) : A :=
  a ^ m₂ * ∑ j ∈ range m₁, b ^ j * a ^ (m₁ - 1 - j) -
    a ^ m₁ * ∑ j ∈ range m₂, b ^ j * a ^ (m₂ - 1 - j)

def gammaCross (n : ℤ) (m₁ m₂ : ℕ) : FlagRing N [n, n + 2, n + 4] :=
  divDiff (xi ⟨1, Nat.one_lt_succ_succ _⟩) (xi ⟨0, Nat.zero_lt_succ _⟩) m₁ m₂

def gammaCrossF (n : ℤ) (m₁ m₂ : ℕ) : FlagRing N [n + 4, n + 2, n] :=
  divDiff (xi ⟨1, Nat.one_lt_succ_succ _⟩) (xi ⟨0, Nat.zero_lt_succ _⟩) m₂ m₁

def IsGammaCross (n : ℤ) (f : FlagRing N [n, n + 2, n + 4] →ₗ[ℚ] FlagRing N [n, n + 2, n + 4]) :
    Prop :=
  (∀ (a : FlagRing N [n]) x, f (headHom rfl a * x) =
    headHom rfl a * f x) ∧
  (∀ (a : FlagRing N [n + 4]) x, f (lastHom rfl a * x) =
    lastHom rfl a * f x) ∧
  ∀ m₁ m₂ : ℕ, f (xi ⟨1, by exact Nat.one_lt_succ_succ _⟩ ^ m₁ *
      xi ⟨0, by exact Nat.zero_lt_succ _⟩ ^ m₂) =
    gammaCross N n m₁ m₂

def IsGammaCrossF (n : ℤ) (f : FlagRing N [n + 4, n + 2, n] →ₗ[ℚ] FlagRing N [n + 4, n + 2, n]) :
    Prop :=
  (∀ (a : FlagRing N [n + 4]) x, f (headHom rfl a * x) =
    headHom rfl a * f x) ∧
  (∀ (a : FlagRing N [n]) x, f (lastHom rfl a * x) =
    lastHom rfl a * f x) ∧
  ∀ m₁ m₂ : ℕ, f (xi ⟨1, by exact Nat.one_lt_succ_succ _⟩ ^ m₁ *
      xi ⟨0, by exact Nat.zero_lt_succ _⟩ ^ m₂) =
    gammaCrossF N n m₁ m₂

def gammaCupEF (n : ℤ) : FlagRing N [n, n + 2, n] :=
  let K := (weightIndex N n).toNat
  ∑ l ∈ range (K + 1), ∑ j ∈ range (K - l + 1),
    (-1) ^ l * xi ⟨0, by exact Nat.zero_lt_succ _⟩ ^ (K - l - j) *
      xi ⟨1, by exact Nat.one_lt_succ_succ _⟩ ^ j * chernU ⟨1, by exact Nat.one_lt_succ_succ _⟩ l

def gammaCupFE (m : ℤ) : FlagRing N [m + 2, m, m + 2] :=
  let K := (N - weightIndex N (m + 2)).toNat
  ∑ l ∈ range (K + 1), ∑ j ∈ range (K - l + 1),
    (-1) ^ l * xi ⟨0, by exact Nat.zero_lt_succ _⟩ ^ (K - l - j) *
      xi ⟨1, by exact Nat.one_lt_succ_succ _⟩ ^ j * chernQ ⟨1, by exact Nat.one_lt_succ_succ _⟩ l

def gammaCapEF (n : ℤ) (m₁ m₂ : ℕ) : FlagRing N [n] :=
  let d : ℤ := m₁ + m₂ + weightIndex N n - N + 1
  (-1) ^ d.natAbs * chernU ⟨0, by exact Nat.zero_lt_succ _⟩ d

def IsGammaCapEF (n : ℤ) (f : FlagRing N [n, n + 2, n] →ₗ[ℚ] FlagRing N [n]) : Prop :=
  (∀ (a : FlagRing N [n]) x, f (headHom rfl a * x) = a * f x) ∧
  (∀ (a : FlagRing N [n]) x, f (lastHom rfl a * x) = a * f x) ∧
  ∀ m₁ m₂ : ℕ, f (xi ⟨0, by exact Nat.zero_lt_succ _⟩ ^ m₁ *
      xi ⟨1, by exact Nat.one_lt_succ_succ _⟩ ^ m₂) =
    gammaCapEF N n m₁ m₂

def gammaCapFE (m : ℤ) (m₁ m₂ : ℕ) : FlagRing N [m + 2] :=
  let d : ℤ := m₁ + m₂ + 1 - weightIndex N (m + 2)
  (-1) ^ d.natAbs * chernQ ⟨0, by exact Nat.zero_lt_succ _⟩ d

def IsGammaCapFE (m : ℤ) (f : FlagRing N [m + 2, m, m + 2] →ₗ[ℚ] FlagRing N [m + 2]) : Prop :=
  (∀ (a : FlagRing N [m + 2]) x, f (headHom rfl a * x) = a * f x) ∧
  (∀ (a : FlagRing N [m + 2]) x, f (lastHom rfl a * x) = a * f x) ∧
  ∀ m₁ m₂ : ℕ, f (xi ⟨0, by exact Nat.zero_lt_succ _⟩ ^ m₁ *
      xi ⟨1, by exact Nat.one_lt_succ_succ _⟩ ^ m₂) =
    gammaCapFE N m m₁ m₂

def gammaCwBubble (n : ℤ) (α : ℕ) : FlagRing N [n] :=
  (-1) ^ α * ∑ l ∈ range (min α (N - weightIndex N n).toNat + 1),
    chernQ ⟨0, by exact Nat.zero_lt_succ _⟩ l * chernQ ⟨0, by exact Nat.zero_lt_succ _⟩ (α - l : ℕ)

def gammaCcwBubble (n : ℤ) (α : ℕ) : FlagRing N [n] :=
  (-1) ^ α * ∑ l ∈ range (min α (weightIndex N n).toNat + 1),
    chernU ⟨0, by exact Nat.zero_lt_succ _⟩ l * chernU ⟨0, by exact Nat.zero_lt_succ _⟩ (α - l : ℕ)

end KhovanovLauda

end
