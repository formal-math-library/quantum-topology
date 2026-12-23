import Canon.Skein.Planar.Presentation
import Canon.Skein.TemperleyLieb.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Metric TensorProduct

noncomputable section

namespace PlanarAlgebra

variable (K : Type*) [Field K]

/-- `P_k^⊗ = End(V ⊗ V̂ ⊗ ⋯)` (`k` factors, `V = ι → K`): tensors, the index at mark `a`.
See more: jones-planar-algebras-i, Example 2.6.
Catalogue: qt-def-the-tensor-planar-algebra-p. -/
abbrev Tensor (ι : Type*) (k : ℕ) : Type _ := (Fin (2 * k) → ι) → K

variable {K} in
open Classical in
/-- Planar contraction `Z(T)(x)(f) = Σ_σ Πᵢ xᵢ(σ at Dᵢ)`, `σ` constant on strings, `f` at `∂D₀`.
See more: jones-planar-algebras-i, §0, unnumbered, p.5.
Catalogue: qt-con-planar-algebra-of-tensors-tensor-contraction-planar-algebra. -/
def tensorContraction {ι : Type*} [Fintype ι] (T : PlanarTangle)
    (x : ∀ i : Fin T.diagram.n, Tensor K ι (T.diagram.colour i.succ)) :
    Tensor K ι (T.diagram.colour 0) := fun f =>
  ∑ σ : Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l → ι,
    ∑ g : ∀ i : Fin T.diagram.n, Fin (2 * T.diagram.colour i.succ) → ι,
      if ∀ e : Fin T.diagram.curves.m × Bool, (∀ a : Fin _, T.IsMark 0 a
          (T.diagram.curves.endpoint e) → f a = σ (.inl e.1)) ∧ ∀ i (a : Fin _),
          T.IsMark i.succ a (T.diagram.curves.endpoint e) → g i a = σ (.inl e.1)
      then ∏ i, x i (g i) else 0
/-- The presenting map `Φ : P_k(L) → P_k^⊗`, `L_k = P_k^⊗`: contraction at a representative.
See more: jones-planar-algebras-i, Example 2.6.
Catalogue: qt-def-the-tensor-planar-algebra-p. -/
def tensorPresentingMap (ι : Type*) [Fintype ι] (k : ℕ) :
    PlanarTangleAlgebra K (Tensor K ι) k →ₗ[K] Tensor K ι k :=
  Finsupp.linearCombination K (fun t : TangleClasses (Tensor K ι) k =>
    t.out.2.1 ▸ tensorContraction t.out.1.toPlanarTangle t.out.1.label) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
/-- `P_n^σ`: `End(V^{⊗n/2})` (`n` even), `End(V^{⊗(n-1)/2}) ⊗ Δ ⊆ End(V^{⊗(n+1)/2})` (`n` odd),
`V = K^Q` with basis the spins, `Δ` the diagonal maps; `P₀^σ = K`.
See more: jones-planar-algebras-i, Example 2.8, p. 45-46.
Catalogue: qt-con-spin-model. -/
def spinModel (Q n : ℕ) :
    Subalgebra K (Matrix (Fin ((n + 1) / 2) → Fin Q) (Fin ((n + 1) / 2) → Fin Q) K) :=
  if h : Even n then ⊤ else Subalgebra.centralizer K (range fun d : Fin Q → K =>
    Matrix.diagonal fun s => d (s ⟨n / 2, by rw [Nat.not_even_iff_odd, Nat.odd_iff] at h; omega⟩))
/-- `P_n^σ → ({1, …, Q}^n → K)`, basic-tensor coefficients: the value at `(i₁, …, i_n)` is the
entry with top row `i₁ … i_m`, bottom row `i_n … i_{m+1}` (`n = 2m`); for `n = 2m + 1` top row
`i₁ … i_{m+1}`, bottom row `i_n … i_{m+2}`, one entry fewer (the last factor is diagonal).
See more: jones-planar-algebras-i, Example 2.8, p. 45-46.
Catalogue: qt-con-spin-model. -/
def spinModelCoeff (Q n : ℕ) : spinModel K Q n →ₗ[K] ((Fin n → Fin Q) → K) where
  toFun A i := A.1 (fun j => i ⟨j, by have := j.isLt; omega⟩)
    fun j => i ⟨n - 1 - j, by have := j.isLt; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Black regions. See more: jones-planar-algebras-i, p. 46, prose ('First planar structure on P^σ').
Catalogue: qt-con-the-first-planar-structure-0-on-p-potts-model. -/
def BlackRegion (T : PlanarTangle) : Type :=
  {C : Set ℂ // ∃ z ∈ T.black, C = connectedComponentIn T.diagram.complement z}

variable {K} in
open Classical in
/-- `Φ₀(T)(f) = Σ_σ Π_B σ(B)`: spins `σ` on black regions, `f j` at the `j`-th black segment.
See more: jones-planar-algebras-i, p. 46, prose ('First planar structure on P^σ').
Catalogue: qt-con-the-first-planar-structure-0-on-p-potts-model. -/
def pottsValue {Q : ℕ} (T : LabelledPlanarTangle fun k => (Fin k → Fin Q) → K)
    (f : Fin (T.diagram.colour 0) → Fin Q) : K :=
  ∑ᶠ σ : BlackRegion T.1 → Fin Q,
    ∑ g : ∀ i : Fin T.diagram.n, Fin (T.diagram.colour i.succ) → Fin Q,
    if ∀ (C : BlackRegion T.1) (p : ℂ), p ∈ closure C.1 → (∀ j : Fin _, T.IsMark 0 (2 * j) p →
        σ C = f j) ∧ ∀ i (j : Fin _), T.IsMark i.succ (2 * j) p → σ C = g i j
    then ∏ i, T.label i (g i) else 0
variable {K} in
/-- `Φ₀ : P_k(L) → P_k^σ`, `L_k = ({1, …, Q}^k → K)`: `Φ₀(T)` at a representative.
See more: jones-planar-algebras-i, p. 46, prose ('First planar structure on P^σ').
Catalogue: qt-con-the-first-planar-structure-0-on-p-potts-model. -/
def pottsPresentingMap (Q k : ℕ) :
    PlanarTangleAlgebra K (fun k => (Fin k → Fin Q) → K) k →ₗ[K] ((Fin k → Fin Q) → K) :=
  Finsupp.linearCombination K (fun t : TangleClasses (fun k => (Fin k → Fin Q) → K) k =>
    t.out.2.1 ▸ pottsValue t.out.1) ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- `S` is `T` with every internal disc filled by parallel through-strands (`T̃`).
See more: jones-planar-algebras-i, p. 47, prose ('Second planar structure on P^σ').
Catalogue: qt-con-the-normalisation-factor-f-and-the-smoothing-t. -/
inductive PlanarTangle.IsSmoothing : PlanarTangle → PlanarTangle → Prop
  | refl (T S : PlanarTangle) : T.diagram.n = 0 → T.Equiv S → PlanarTangle.IsSmoothing T S
  | fill (T U R S : PlanarTangle) : U.diagram.n = 0 → U.diagram.curves.l = 0 →
      U.IsLeftStraight (U.diagram.colour 0) → T.IsComposite 1 U R → PlanarTangle.IsSmoothing R S →
      PlanarTangle.IsSmoothing T S
/-- A closed string is positive: white just inside it (inside: bounded complementary part).
See more: jones-planar-algebras-i, p. 47, prose ('Second planar structure on P^σ').
Catalogue: qt-con-the-normalisation-factor-f-and-the-smoothing-t. -/
def PlanarTangle.IsPositiveLoop (S : PlanarTangle) (c : Fin S.diagram.curves.l) : Prop :=
  ∃ ε > 0, ∀ z ∉ S.strings (.inr c), Bornology.IsBounded (connectedComponentIn
    (S.strings (.inr c))ᶜ z) → infDist z (S.strings (.inr c)) < ε → z ∉ S.black

open Classical in
/-- `2(n₊ - n₋) + (n∂₊ - n∂₋)` of a disc-free `S` (a semicircle `a < b` is positive iff `a` odd).
See more: jones-planar-algebras-i, p. 47, prose ('Second planar structure on P^σ').
Catalogue: qt-con-the-normalisation-factor-f-and-the-smoothing-t. -/
def PlanarTangle.smoothingExponent (S : PlanarTangle) : ℤ :=
  2 * ∑ c, (if S.IsPositiveLoop c then 1 else -1) + ∑ a : Fin (2 * S.diagram.colour 0),
    ∑ b : Fin (2 * S.diagram.colour 0), if a < b ∧ ((b : ℕ) < S.diagram.colour 0 ∨
      S.diagram.colour 0 ≤ a) ∧ S.Joins 0 a 0 b then (if Odd (a : ℕ) then 1 else -1) else 0

variable {K} in
/-- `f(T) = z`: `z = q ^ e(T̃)` for a smoothing `T̃`, `q⁴ = Q`, i.e. `Q^{½(n₊-n₋)+¼(n∂₊-n∂₋)}`.
See more: jones-planar-algebras-i, p. 47, prose ('Second planar structure on P^σ').
Catalogue: qt-con-the-normalisation-factor-f-and-the-smoothing-t. -/
def PlanarTangle.IsNormalisationFactor (q : K) (T : PlanarTangle) (z : K) : Prop :=
  ∃ S, T.IsSmoothing S ∧ z = q ^ S.smoothingExponent
/-- `k` side-by-side `1`-discs, `D_{a+1}` on the `a`-th through-strand (upright or upside down).
See more: jones-planar-algebras-i, Example 2.10, unnumbered.
Catalogue: qt-def-alternating-tensor-power-u-k-of-an-invertible-element. -/
def PlanarTangle.IsAlternatingTangle (k : ℕ) (T : PlanarTangle) : Prop :=
  T.diagram.n = k ∧ T.diagram.colour 0 = k ∧ T.discColour 0 = Colour.ofNat k ∧
    T.diagram.curves.l = 0 ∧ ∀ (a : ℕ) (d : Fin (T.diagram.n + 1)), (d : ℕ) = a + 1 →
      T.diagram.colour d = 1 ∧ (T.Joins 0 a d 0 ∧ T.Joins d 1 0 (2 * k - 1 - a) ∨
        T.Joins 0 a d 1 ∧ T.Joins d 0 0 (2 * k - 1 - a))

variable {K} in
/-- `y = u^{⊗k}`: `u`, `u' = u⁻¹` alternate on the discs of an alternating tangle (`u` first).
See more: jones-planar-algebras-i, Example 2.10, unnumbered.
Catalogue: qt-def-alternating-tensor-power-u-k-of-an-invertible-element. -/
def IsAlternatingPower {V : Colour → Type*} [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)]
    (P : PlanarAlgebra K V) (u u' : V (.pos 0)) (k : ℕ) (y : V (Colour.ofNat k)) : Prop :=
  ∃ (T : PlanarTangle) (x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)),
    T.IsAlternatingTangle k ∧ (∀ i, x i ≍ if Even (i : ℕ) then u else u') ∧ P.Z T x ≍ y

end PlanarAlgebra
