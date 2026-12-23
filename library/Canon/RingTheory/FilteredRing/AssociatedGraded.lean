import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

noncomputable section

open Polynomial
universe u v

namespace FilteredRing
variable {D : Type u} [Ring D] (F : ℕ → AddSubgroup D) {F_lt : ℕ → AddSubgroup D}
  [IsRingFiltration F F_lt]

/-- The Rees ring `R(D) = {∑ zⁱ Pᵢ | Pᵢ ∈ F i} ⊆ D[z]`; `R(D)/(z - 1) ≅ D`, `R(D)/(z) ≅ Gr D`.
See more: Donagi–Pantev, *Langlands duality for Hitchin systems*, §2, unnumbered, p. 13.
Catalogue: rt-con-rees-construction-filtered-ring-sheaf. -/
def rees : Subring D[X] where
  carrier := {f | ∀ n, f.coeff n ∈ F n}
  mul_mem' {f g} hf hg n := by
    rw [coeff_mul]; refine sum_mem fun ij hij => ?_
    rw [← Finset.mem_antidiagonal.mp hij]; exact SetLike.mul_mem_graded (hf _) (hg _)
  one_mem' n := by
    rcases n with _ | n
    · simpa using SetLike.one_mem_graded F
    · rw [coeff_one, if_neg (Nat.succ_ne_zero n)]; exact zero_mem _
  add_mem' {f g} hf hg n := by rw [coeff_add]; exact add_mem (hf n) (hg n)
  zero_mem' n := by rw [coeff_zero]; exact zero_mem _
  neg_mem' {f} hf n := by rw [coeff_neg]; exact neg_mem (hf n)

@[simp]
theorem mem_rees (f : D[X]) : f ∈ rees F ↔ ∀ n, f.coeff n ∈ F n := Iff.rfl

/-- The deformation parameter `z ∈ R(D)` (it lies in `R(D)` as `1 ∈ F 1`).
See more: Donagi–Pantev, *Langlands duality for Hitchin systems*, §2, unnumbered, p. 13.
Catalogue: rt-con-rees-construction-filtered-ring-sheaf. -/
def reesX : rees F :=
  ⟨X, fun n => by
    rcases n with _ | _ | n
    · rw [coeff_X_zero]; exact zero_mem _
    · rw [coeff_X_one]; exact IsFiltration.mono (F := F) zero_le_one (SetLike.one_mem_graded F)
    · rw [coeff_X_of_ne_one (by omega)]; exact zero_mem _⟩

/-- The associated graded ring `Gr D = ⊕ₙ F n / F (n - 1)` (`F (-1) = 0`), realised as the Rees
ring modulo the two-sided ideal `(z)`; its degree-`n` part is the image of `F n zⁿ`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, p. 9, prose, unnumbered.
Catalogue: rt-con-associated-graded-ring-2. -/
abbrev AssociatedGraded : Type u :=
  (TwoSidedIdeal.span {reesX F}).ringCon.Quotient

/-- The symbol `σₙ(a) ∈ Grⁿ D` of `a ∈ F n`: the class of `a zⁿ`; `Grⁿ D` is the range of `σₙ`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, p. 9, prose, unnumbered.
Catalogue: rt-con-associated-graded-ring-2. -/
def symbol (n : ℕ) (a : F n) : AssociatedGraded F :=
  RingCon.mk' _ ⟨monomial n (a : D), fun m => by
    rw [coeff_monomial]; split_ifs with h; exacts [h ▸ a.2, zero_mem _]⟩

/-- Under property (v), `[F p, F q] ⊆ F_lt (p + q) = F (p+q-1)` (`F_lt 0 = 0`), `Gr D` is
commutative.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, p. 9, prose, unnumbered.
Catalogue: rt-con-associated-graded-ring-2. -/
@[reducible]
def commRing (hv : ∀ {p q : ℕ} {a b : D}, a ∈ F p → b ∈ F q → a * b - b * a ∈ F_lt (p + q)) :
    CommRing (AssociatedGraded F) where
  __ := (inferInstance : Ring (AssociatedGraded F))
  mul_comm x y := by
    obtain ⟨f, rfl⟩ := RingCon.mk'_surjective (c := (TwoSidedIdeal.span {reesX F}).ringCon) x
    obtain ⟨g, rfl⟩ := RingCon.mk'_surjective (c := (TwoSidedIdeal.span {reesX F}).ringCon) y
    have hswap (n : ℕ) : (g.1 * f.1).coeff n =
        ∑ x ∈ Finset.antidiagonal n, g.1.coeff x.2 * f.1.coeff x.1 := by
      rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]; rfl
    have hc : ∀ n, (f.1 * g.1 - g.1 * f.1).coeff n ∈ F_lt n := fun n => by
      rw [coeff_sub, coeff_mul, hswap, ← Finset.sum_sub_distrib]
      refine sum_mem fun ij hij => ?_
      rw [← Finset.mem_antidiagonal.mp hij]; exact hv (f.2 ij.1) (g.2 ij.2)
    have h0 : (f.1 * g.1 - g.1 * f.1).coeff 0 = 0 := AddSubgroup.mem_bot.1 <|
      IsFiltration.is_sup (F := F) ⊥ 0 (fun i hi => absurd hi (Nat.not_lt_zero i)) (hc 0)
    have hh : divX (f.1 * g.1 - g.1 * f.1) ∈ rees F := fun n => by
      rw [coeff_divX]; exact IsFiltration.is_sup (F := F) (F n) (n + 1)
        (fun i hi => IsFiltration.mono (F := F) (Nat.lt_succ_iff.mp hi)) (hc (n + 1))
    have heq : f * g - g * f = reesX F * ⟨_, hh⟩ := Subtype.ext <| by
      have := X_mul_divX_add (f.1 * g.1 - g.1 * f.1)
      rw [h0, C_0, add_zero] at this; exact this.symm
    rw [← map_mul, ← map_mul]; refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)
    rw [heq]; exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl)

variable {M : Type v} [AddCommGroup M] [Module D M] (FM : ℤ → AddSubgroup M)

/-- `Ann_{Gr D}(Gr M)` pulled back to the Rees ring: `∑ zᵖ aₚ` kills `Gr M = ⊕_q F q M/F (q-1) M`
iff `aₚ (F q M) ⊆ F (p+q-1) M` for all `p, q`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §7, unnumbered, p. 26.
Catalogue: rt-def-characteristic-ideal. -/
def reesAnnihilator
    (hFM : ∀ {p : ℕ} {q : ℤ} {a : D} {m : M}, a ∈ F p → m ∈ FM q → a • m ∈ FM (p + q)) :
    Ideal (rees F) where
  carrier := {f | ∀ (p : ℕ) (q : ℤ) (m : M), m ∈ FM q → f.1.coeff p • m ∈ FM (p + q - 1)}
  add_mem' {f g} hf hg p q m hm := by
    rw [Subring.coe_add, coeff_add, add_smul]; exact add_mem (hf p q m hm) (hg p q m hm)
  zero_mem' p q m _ := by rw [ZeroMemClass.coe_zero, coeff_zero, zero_smul]; exact zero_mem _
  smul_mem' g f hf p q m hm := by
    change (g.1 * f.1).coeff p • m ∈ _; rw [coeff_mul, Finset.sum_smul]
    refine sum_mem fun ⟨i, j⟩ hij => ?_
    have e : ((p : ℤ) + q - 1) = i + (j + q - 1) := by
      rw [← Finset.mem_antidiagonal.mp hij]; push_cast; ring
    rw [e, mul_smul]; exact hFM (g.2 i) (hf j q m hm)

/-- See more: Miličić, *Lectures on algebraic theory of D-modules*, §7, unnumbered, p. 26.
Catalogue: rt-def-characteristic-ideal. -/
def characteristicIdeal
    (hv : ∀ {p q : ℕ} {a b : D}, a ∈ F p → b ∈ F q → a * b - b * a ∈ F_lt (p + q))
    (hFM : ∀ {p : ℕ} {q : ℤ} {a : D} {m : M}, a ∈ F p → m ∈ FM q → a • m ∈ FM (p + q)) :
    letI := commRing F hv; Ideal (AssociatedGraded F) :=
  letI := commRing F hv
  (Ideal.map (RingCon.mk' _) (reesAnnihilator F FM hFM)).radical

end FilteredRing

namespace MvPolynomial
variable (σ : Type*) (R : Type*) [CommRing R]

/-- The degree filtration `A_n = {∑ c_I x^I | |I| ≤ n}` of `A = R[X_i : i ∈ σ]` (total degree).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §4, p. 14, prose, unnumbered.
Catalogue: rt-con-degree-filtration-polynomial-ring-instance-filtered-ring. -/
def degreeFiltration (n : ℕ) : AddSubgroup (MvPolynomial σ R) :=
  (restrictTotalDegree σ R n).toAddSubgroup

@[simp]
theorem mem_degreeFiltration {n : ℕ} (p : MvPolynomial σ R) :
    p ∈ degreeFiltration σ R n ↔ p.totalDegree ≤ n := mem_restrictTotalDegree σ n p

/-- The degree filtration is a ring filtration, with `F_lt 0 = 0` and `F_lt n = A_{n-1}`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §4, p. 14, prose, unnumbered.
Catalogue: rt-con-degree-filtration-polynomial-ring-instance-filtered-ring. -/
instance isRingFiltration_degreeFiltration : IsRingFiltration (degreeFiltration σ R)
    (fun n => if n = 0 then ⊥ else degreeFiltration σ R (n - 1)) where
  mono _ _ h p hp := (mem_degreeFiltration σ R p).2 (((mem_degreeFiltration σ R p).1 hp).trans h)
  is_le {i j} h p hp := by
    rw [if_neg (by omega), mem_degreeFiltration]; rw [mem_degreeFiltration] at hp; omega
  is_sup B j hB := by
    split_ifs with hj; exacts [bot_le, hB (j - 1) (by omega)]
  one_mem := (mem_degreeFiltration σ R 1).2 (by rw [totalDegree_one])
  mul_mem {i j a b} ha hb := (mem_degreeFiltration σ R _).2 ((totalDegree_mul a b).trans
    (add_le_add ((mem_degreeFiltration σ R a).1 ha) ((mem_degreeFiltration σ R b).1 hb)))

end MvPolynomial

/-- A nonnegative additive function `λ` on finitely generated `R₀`-modules: `λ(N₂) = λ(N₁) + λ(N₃)`
for `0 → N₁ → N₂ → N₃ → 0` exact, `N₂` finitely generated (other values unconstrained).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 12, prose, unnumbered.
Catalogue: rt-def-dimension-multiplicity-module-filtered-ring. -/
structure Module.AdditiveFunction (R₀ : Type u) [Ring R₀] : Type (max u (v + 1)) where
  /-- The value `λ(N)`. -/
  toFun : ∀ (N : Type v) [AddCommGroup N] [Module R₀ N], ℕ
  /-- Additivity on short exact sequences with finitely generated middle term. -/
  map_exact : ∀ {N₁ N₂ N₃ : Type v} [AddCommGroup N₁] [Module R₀ N₁] [AddCommGroup N₂]
    [Module R₀ N₂] [AddCommGroup N₃] [Module R₀ N₃] [Module.Finite R₀ N₂] (f : N₁ →ₗ[R₀] N₂)
    (g : N₂ →ₗ[R₀] N₃), Function.Injective f → Function.Surjective g → Function.Exact f g →
      toFun N₂ = toFun N₁ + toFun N₃

namespace FilteredModule
variable {R₀ : Type u} [Ring R₀] {M : Type v} [AddCommGroup M] [Module R₀ M]
  (ℓ : Module.AdditiveFunction.{u, v} R₀) (FM : ℤ → Submodule R₀ M)

/-- The Hilbert polynomial of a filtration: the `P ∈ ℚ[X]` with `λ(F n M) = P(n)` for `n ≫ 0`
(`0` if `n ↦ λ(F n M)` is not eventually polynomial).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 12, prose, unnumbered.
Catalogue: rt-def-dimension-multiplicity-module-filtered-ring. -/
def hilbertPolynomial : ℚ[X] := by
  classical exact if h : ∃ P : ℚ[X], ∀ᶠ n in Filter.atTop, (ℓ.toFun (FM n) : ℚ) = P.eval (n : ℚ)
    then h.choose else 0

/-- The dimension `d_λ(M)`: the degree of the Hilbert polynomial (`⊥` when it is `0`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 12, prose, unnumbered.
Catalogue: rt-def-dimension-multiplicity-module-filtered-ring. -/
def dimension : WithBot ℕ := (hilbertPolynomial ℓ FM).degree

/-- The multiplicity `e_λ(M) = d! · (leading coefficient of the Hilbert polynomial)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 12, prose, unnumbered.
Catalogue: rt-def-dimension-multiplicity-module-filtered-ring. -/
def multiplicity : ℚ :=
  ((hilbertPolynomial ℓ FM).natDegree.factorial : ℚ) * (hilbertPolynomial ℓ FM).leadingCoeff

end FilteredModule

end
