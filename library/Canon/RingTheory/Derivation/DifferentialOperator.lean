import Canon.AlgebraicGeometry.DModule.DifferentialOperator
import Canon.RingTheory.FilteredRing.GoodFiltration
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Ideal.Cotangent

noncomputable section

namespace Algebra

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The commutator `[T, b] = T ∘ b − b ∘ T` of a `k`-linear `T : A → A` with multiplication by
`b ∈ A`, as a `k`-linear map in `T` (Miličić's sign: `[∂, b]` is multiplication by `∂ b`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 19, prose.
Catalogue: rt-con-iterated-bracket-map-n-differential-operator. -/
def mulCommutator (b : A) : Module.End k A →ₗ[k] Module.End k A :=
  LinearMap.mulRight k (LinearMap.mulLeft k b) - LinearMap.mulLeft k (LinearMap.mulLeft k b)

/-- The iterated bracket `T ↦ [⋯[[T, a₀], a₁], ⋯, a_{n-1}]` of `T` with `a : Fin n → A`, the
innermost bracket taken with `a₀`; the identity for `n = 0`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 19, prose.
Catalogue: rt-con-iterated-bracket-map-n-differential-operator. -/
def iteratedBracket : {n : ℕ} → (Fin n → A) → Module.End k A →ₗ[k] Module.End k A
  | 0, _ => LinearMap.id
  | _ + 1, a => iteratedBracket (Fin.tail a) ∘ₗ mulCommutator k A (a 0)

/-- The differential operators `T : A → A` of order `≤ n` (Grothendieck): order `≤ 0` means
`[T, b] = 0` for all `b` (`T` is `A`-linear, i.e. multiplication by `T 1`), order `≤ n + 1` means
`[T, b]` has order `≤ n` for all `b`; equivalently the iterated commutators with
`f₀, …, f_n` vanish. A `k`-submodule of `End_k(A)`.
See more: Bernstein, *Algebraic theory of D-modules*, §1.2, unnumbered.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 18, prose.
Catalogue: rt-def-differential-operator. -/
def diffOpOfOrderLE : ℕ → Submodule k (Module.End k A)
  | 0 => ⨅ b : A, LinearMap.ker (mulCommutator k A b)
  | n + 1 => ⨅ b : A, (diffOpOfOrderLE n).comap (mulCommutator k A b)

/-- `σ_n(T)(a₁, …, a_n) = [⋯[[T, a₁], a₂], ⋯, a_n]` for `T` of order `≤ n`: the iterated bracket
has order `≤ 0`, so it is multiplication by its value at `1`, which is `σ_n(T)(a)` (`A = F_0`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 19, prose.
Catalogue: rt-con-iterated-bracket-map-n-differential-operator. -/
def iteratedBracketMap {n : ℕ} (T : diffOpOfOrderLE k A n) (a : Fin n → A) : A :=
  iteratedBracket k A a T 1

/-- The order filtration `D^0 ⊆ D^1 ⊆ ⋯` of `End_k(A)` is a ring filtration (orders add under
composition: `[P Q, b] = P [Q, b] + [P, b] Q`), with `F_lt n = ⨆ i < n, D^i`.
See more: Bernstein, *Algebraic theory of D-modules*, §1.2, unnumbered.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 18, prose.
Catalogue: rt-def-differential-operator. -/
instance isRingFiltration_diffOpOfOrderLE :
    IsRingFiltration (fun n => (diffOpOfOrderLE k A n).toAddSubgroup)
      (fun n => ⨆ i < n, (diffOpOfOrderLE k A i).toAddSubgroup) := by
  have h0 (T : Module.End k A) :
      T ∈ diffOpOfOrderLE k A 0 ↔ ∀ b, mulCommutator k A b T = 0 := Submodule.mem_iInf _
  have hs (n : ℕ) (T : Module.End k A) : T ∈ diffOpOfOrderLE k A (n + 1) ↔
      ∀ b, mulCommutator k A b T ∈ diffOpOfOrderLE k A n := Submodule.mem_iInf _
  have hc (P Q : Module.End k A) (b : A) : mulCommutator k A b (P * Q) =
      P * mulCommutator k A b Q + mulCommutator k A b P * Q := by
    simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, mul_sub, sub_mul, mul_assoc]
    abel
  have hmono (n : ℕ) : diffOpOfOrderLE k A n ≤ diffOpOfOrderLE k A (n + 1) := by
    induction n with
    | zero => exact fun T hT => (hs 0 T).2 fun b => by rw [(h0 T).1 hT b]; exact zero_mem _
    | succ n ih => exact fun T hT => (hs _ T).2 fun b => ih ((hs n T).1 hT b)
  have hmul (N : ℕ) : ∀ m n (P Q : Module.End k A), m + n = N → P ∈ diffOpOfOrderLE k A m →
      Q ∈ diffOpOfOrderLE k A n → P * Q ∈ diffOpOfOrderLE k A N := by
    induction N with
    | zero =>
      intro m n P Q h hP hQ
      obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      exact (h0 _).2 fun b => by rw [hc, (h0 P).1 hP b, (h0 Q).1 hQ b, mul_zero, zero_mul, add_zero]
    | succ N ih =>
      intro m n P Q h hP hQ
      refine (hs N _).2 fun b => ?_
      rw [hc]
      refine add_mem ?_ ?_
      · rcases n with _ | n
        · rw [(h0 Q).1 hQ b, mul_zero]; exact zero_mem _
        · exact ih m n P _ (by omega) hP ((hs n Q).1 hQ b)
      · rcases m with _ | m
        · rw [(h0 P).1 hP b, zero_mul]; exact zero_mem _
        · exact ih m n _ Q (by omega) ((hs m P).1 hP b) hQ
  exact
    { mono := monotone_nat_of_le_succ fun n _ hT => hmono n hT
      is_le := fun {i _} h => le_iSup₂_of_le i h le_rfl
      is_sup := fun _ _ h => iSup₂_le h
      one_mem := (h0 1).2 fun b => by
        simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
          LinearMap.mulLeft_apply, one_mul, mul_one, sub_self]
      mul_mem := by
        intro i j P Q hP hQ
        exact hmul _ i j P Q rfl hP hQ }

/-- The symbol algebra `Σ = ⊕_{i ≥ 0} D^i / D^{i-1}` (`D^{-1} = 0`): the associated graded ring of
the order filtration (Canon's `FilteredRing.AssociatedGraded`, the Rees ring modulo `z`); only
operators of finite order enter, so this is `gr` of the ring `D_A = ⋃ D^i`.
See more: Bernstein, *Algebraic theory of D-modules*, §8, unnumbered.
Catalogue: rt-def-symbol-algebra-ring-differential-operators. -/
abbrev symbolAlgebra : Type _ :=
  FilteredRing.AssociatedGraded (fun n => (diffOpOfOrderLE k A n).toAddSubgroup)

/-- See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 73, prose.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules for a semisimple Lie algebra in
prime characteristic*, §1.2, prose (after Lemma 1.2.1).
Catalogue: rt-def-principal-symbol-differential-operator. -/
def principalSymbol (n : ℕ) (T : diffOpOfOrderLE k A n) :
    FilteredRing.AssociatedGraded (fun n => (diffOpOfOrderLE k A n).toAddSubgroup) :=
  FilteredRing.symbol _ n ⟨T.1, T.2⟩

variable {k A} in
/-- Miličić's `p`-symbol `Symb_p(T)(x, ω) = (1/p!) σ_p(T)(f, …, f)(x)` of `T` of order `≤ p`, at
a `k`-point `x : A → k` and a cotangent vector `ω ∈ 𝔪_x/𝔪_x²` (`𝔪_x = ker x`), where `f ∈ 𝔪_x` is
a chosen lift of `ω` (`df(x) = ω`);
Characteristic zero, as in the source.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 73, prose.
Catalogue: rt-def-principal-symbol-differential-operator. -/
def pSymbol {K : Type*} [Field K] [CharZero K] [Algebra K A] (p : ℕ) (T : diffOpOfOrderLE K A p)
    (x : A →ₐ[K] K) (ω : (RingHom.ker x).Cotangent) : K :=
  (p.factorial : K)⁻¹ *
    x (iteratedBracketMap K A T fun _ => ((RingHom.ker x).toCotangent_surjective ω).choose)

end Algebra

namespace MvPolynomial

variable (σ R : Type*) [CommRing R]

/-- The Euler operator `E = Σᵢ yᵢ ∂/∂yᵢ` on the affine space with coordinates `(yᵢ)_{i ∈ σ}`, as a
vector field (a derivation of `R[yᵢ]`): the derivation with `E(yᵢ) = yᵢ`, so `[E, yᵢ] = yᵢ`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §5, unnumbered, p. 91.
Catalogue: rt-con-euler-operator. -/
def eulerOperator : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) := mkDerivation R X

end MvPolynomial
