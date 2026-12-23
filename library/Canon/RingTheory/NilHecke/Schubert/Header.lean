import Canon.RingTheory.NilHecke.Polynomial

noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial.Schubert

variable (R : Type*) [CommRing R] [IsDomain R] (n : ℕ)

/-- The staircase monomial `x^δ = X₀ⁿ X₁ⁿ⁻¹ ⋯ X_{n-1}` of `schubertPolynomial`. -/
def stair : MvPolynomial (Fin (n + 1)) R := ∏ k : Fin (n + 1), X k ^ (n - (k : ℕ))

/-- (C1, row T1) The bridge: the library's Schubert polynomial is `∂_{w⁻¹ w₀} x^δ`, by `rfl`. -/
theorem schubertPolynomial_eq_stair (w : Perm (Fin (n + 1))) :
    schubertPolynomial R w =
      divDiffOfPerm R (w⁻¹ * Perm.longestElement n) (stair R n) := rfl

/-- The number of inversions of `w`: pairs `p < q` with `w q < w p`. -/
def inversionCount (w : Perm (Fin (n + 1))) : ℕ :=
  (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- A0. The chosen word `reducedWord n w` is reduced and has product `w` (every `w` has a word:
the adjacent transpositions generate). -/
def HWordSpec : Prop := ∀ w : Perm (Fin (n + 1)),
  Perm.IsReducedWord n (Perm.reducedWord n w) ∧
    ((Perm.reducedWord n w).map (Perm.coxeterGen n)).prod = w

/-- A1. The Coxeter length is the inversion number (a tool of layer A, not a leaf). -/
def HLenInv : Prop := ∀ w : Perm (Fin (n + 1)), Perm.coxeterLength n w = inversionCount n w

/-- A2. Left multiplication by `sᵢ` changes the length by exactly one. -/
def HGenMul : Prop := ∀ (i : Fin n) (w : Perm (Fin (n + 1))),
  Perm.coxeterLength n (Perm.coxeterGen n i * w) = Perm.coxeterLength n w + 1 ∨
    Perm.coxeterLength n (Perm.coxeterGen n i * w) + 1 = Perm.coxeterLength n w

/-- A3. The chosen longest element is the order reversal, and `ℓ(w⁻¹ w₀) + ℓ(w) = ℓ(w₀)`. -/
def HLongest : Prop := Perm.longestElement n = Fin.revPerm ∧
  ∀ w : Perm (Fin (n + 1)), Perm.coxeterLength n (w⁻¹ * Perm.longestElement n) +
    Perm.coxeterLength n w = Perm.coxeterLength n (Perm.longestElement n)

/-- A4. Only the identity has length `0`. -/
def HLenZero : Prop := ∀ w : Perm (Fin (n + 1)), Perm.coxeterLength n w = 0 → w = 1

/-- A5. Two far left descents `i + 1 < j` of `w`: `ℓ(sᵢ sⱼ w) = ℓ(w) - 2`. -/
def HDesc2 : Prop := ∀ (i j : Fin n) (w : Perm (Fin (n + 1))), (i : ℕ) + 1 < j →
  Perm.coxeterLength n (Perm.coxeterGen n i * w) + 1 = Perm.coxeterLength n w →
  Perm.coxeterLength n (Perm.coxeterGen n j * w) + 1 = Perm.coxeterLength n w →
  Perm.coxeterLength n (Perm.coxeterGen n i * (Perm.coxeterGen n j * w)) + 2 =
    Perm.coxeterLength n w

/-- A6. Two adjacent left descents `j = i + 1` of `w`: `ℓ(sᵢ sⱼ sᵢ w) = ℓ(w) - 3`. -/
def HDesc3 : Prop := ∀ (i j : Fin n) (w : Perm (Fin (n + 1))), (j : ℕ) = i + 1 →
  Perm.coxeterLength n (Perm.coxeterGen n i * w) + 1 = Perm.coxeterLength n w →
  Perm.coxeterLength n (Perm.coxeterGen n j * w) + 1 = Perm.coxeterLength n w →
  Perm.coxeterLength n
      (Perm.coxeterGen n i * (Perm.coxeterGen n j * (Perm.coxeterGen n i * w))) + 3 =
    Perm.coxeterLength n w

/-- B0. Any word: `∂_{i₁} ⋯ ∂_{iₘ}` is `∂_{s_{i₁} ⋯ s_{iₘ}}` if the word is reduced, `0` if not.
So the choice of `reducedWord` under `divDiffOfPerm` is immaterial. -/
def HWord : Prop := ∀ l : List (Fin n),
  (l.map (divDiff R)).prod =
    if Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod = l.length
    then divDiffOfPerm R (l.map (Perm.coxeterGen n)).prod else 0

/-- B1. `∂_u ∂_v = ∂_{uv}` when lengths add, `0` otherwise. -/
def HMul : Prop := ∀ u v : Perm (Fin (n + 1)),
  divDiffOfPerm R u * divDiffOfPerm R v =
    if Perm.coxeterLength n (u * v) = Perm.coxeterLength n u + Perm.coxeterLength n v
    then divDiffOfPerm R (u * v) else 0

/-- B2. `∂_{w₀} x^δ = 1`, i.e. `𝔖_1 = 1`. -/
def HTop : Prop := divDiffOfPerm R (Perm.longestElement n) (stair R n) = 1

/-- B3. `⋂ᵢ ker ∂ᵢ ⊆ Λ_{n+1}`. -/
def HKer : Prop := ∀ f : MvPolynomial (Fin (n + 1)) R, (∀ i : Fin n, divDiff R i f = 0) →
  f ∈ symmetricSubalgebra (Fin (n + 1)) R

/-- B4. Each `∂_u` is `Λ_{n+1}`-linear. -/
def HLin : Prop := ∀ (u : Perm (Fin (n + 1))) (c : symmetricSubalgebra (Fin (n + 1)) R)
  (f : MvPolynomial (Fin (n + 1)) R),
  divDiffOfPerm R u ((c : MvPolynomial (Fin (n + 1)) R) * f) = c * divDiffOfPerm R u f

/-- B5. `∂_{sᵢ} = ∂ᵢ`. -/
def HGen : Prop := ∀ i : Fin n, divDiffOfPerm R (Perm.coxeterGen n i) = divDiff R i

/-- B6. `∂_1 = 1`. -/
def HOne : Prop := divDiffOfPerm R (1 : Perm (Fin (n + 1))) = 1

/-- C1. Lauda (3.17) over `R`, without a cast: `∂_u 𝔖_w = 𝔖_{w u⁻¹}` if
`ℓ(w u⁻¹) + ℓ(u) = ℓ(w)`, else `0`. -/
def HTrans : Prop := ∀ u w : Perm (Fin (n + 1)),
  divDiffOfPerm R u (schubertPolynomial R w) =
    if Perm.coxeterLength n (w * u⁻¹) + Perm.coxeterLength n u = Perm.coxeterLength n w
    then schubertPolynomial R (w * u⁻¹) else 0

/-- C2. Independence (not a printed sentence of Prop. 3.4; with C3, the ungraded clause of the
paragraph after it). -/
def HLI : Prop :=
  LinearIndependent (symmetricSubalgebra (Fin (n + 1)) R) (schubertPolynomial R (n := n))

/-- C3. Spanning (not a printed sentence of Prop. 3.4; with C2, the ungraded clause of the
paragraph after it). Stated as `⊤ ≤ span`, equivalent to `span = ⊤`. -/
def HSp : Prop := ⊤ ≤ Submodule.span (symmetricSubalgebra (Fin (n + 1)) R)
  (Set.range (schubertPolynomial R (n := n)))

/-- Step B1: the word and nil property from the descents (a Matsumoto-free induction
on the length: two reduced words `i :: a`, `j :: b` of `w` meet through `HDesc2` / `HDesc3`). -/
def StepWord : Prop := HWordSpec n → HGenMul n → HDesc2 n → HDesc3 n → HWord R n

/-- Step B1': `HMul` from `HWord` (proved in `Calculus.lean`). -/
def StepMul : Prop := HWordSpec n → HWord R n → HMul R n

/-- Step C1: the transition rule from A3 and B1 (proved in `Calculus.lean`). -/
def StepTrans : Prop := HLongest n → HMul R n → HTrans R n

/-- Step C2: independence by `∂_v` at a nonzero coefficient of top length. -/
def StepLI : Prop := HTrans R n → HTop R n → HLin R n → HLenZero n → HLI R n

/-- Step C3: spanning by the descending `∂`-expansion (`f_k`, killed by every `∂_u`,
`ℓ(u) ≥ k`; `∂_u f_k ∈ Λ` for `ℓ(u) = k - 1` by B3; ends at `f₀ = 0` by B6). -/
def StepSp : Prop :=
  HTrans R n → HTop R n → HLin R n → HKer R n → HMul R n → HGen R n → HOne R n → HGenMul n →
    HLongest n → HLenZero n → HSp R n

/-- The leaves of the proof: what is left once `Calculus.lean` and `Steps.lean` stand (StepLI,
StepSp, StepTrans, StepMul and A0, A4, B3–B6 are proved there for all `n`). Every field is
proved in `Leaves.lean` (`leaves`); the leaf builds the basis from it. -/
structure Leaves : Prop where
  /-- A2. -/
  genMul : HGenMul n
  /-- A3. -/
  longest : HLongest n
  /-- A5. -/
  desc2 : HDesc2 n
  /-- A6. -/
  desc3 : HDesc3 n
  /-- B2. -/
  top : HTop R n
  /-- Step B1. -/
  stepWord : StepWord R n

end MvPolynomial.Schubert
