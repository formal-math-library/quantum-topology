import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation.Model
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator
import Canon.Other.Proofs.Lemmas.Skein.Threading.TrivialCircle
import Canon.Other.Proofs.Skein.ChebyshevFrobenius
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Chebyshev homomorphism by threading

Let `A⁴` be a primitive `N`-th root of unity and suppose that threading `T_N` resolves crossings
with `ε = A ^ (N²)` in place of `A`. Then threading is a linear map from the skein module at `ε`
to the skein module at `A`, and on a thickened surface a Chebyshev–Frobenius homomorphism.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

variable {A : ℂˣ} {N : ℕ}

/-- The Chebyshev value of the trivial circle at `A` is the trivial circle at `A ^ (N²)`. -/
theorem eval_chebyshev_loopValue (hN : 0 < N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N) :
    (Chebyshev.C ℂ (N : ℤ)).eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) =
      -(((A ^ N ^ 2 : ℂˣ) : ℂ) ^ 2 + (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) ^ 2) := by
  set a : ℂ := (A : ℂ) ^ (2 * N) with ha
  have ha2 : a ^ 2 = 1 := by
    rw [ha, ← pow_mul, show 2 * N * 2 = 4 * N by ring, pow_mul, hA.pow_eq_one]
  have key : (-1 : ℂ) ^ N * a = -a ^ N := by
    rcases Nat.even_or_odd N with he | ho
    · have hne : a ≠ 1 := fun h1 => by
        obtain ⟨m, hm⟩ := he
        have : ((A : ℂ) ^ 4) ^ m = 1 := by
          rw [← pow_mul, show 4 * m = 2 * N by omega]; exact h1
        have := Nat.le_of_dvd (by omega) (hA.dvd_of_pow_eq_one m this)
        omega
      rw [(sq_eq_one_iff.1 ha2).resolve_left hne, he.neg_one_pow]
      norm_num
    · rcases sq_eq_one_iff.1 ha2 with h | h <;> simp [h, ho.neg_one_pow]
  have e₁ : -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) = -(A : ℂ) ^ 2 + (-(A : ℂ) ^ 2)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, inv_neg, inv_pow]; ring
  have e₂ : ((A ^ N ^ 2 : ℂˣ) : ℂ) ^ 2 = a ^ N := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, ha, ← pow_mul]
    congr 1
    ring
  have hinv : ∀ z : ℂ, z ^ 2 = 1 → z⁻¹ = z := fun z hz => by
    rcases sq_eq_one_iff.1 hz with rfl | rfl <;> norm_num
  have e₃ : (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) ^ 2 = a ^ N := by
    rw [Units.val_inv_eq_inv_val, inv_pow, e₂]
    exact hinv _ (by rw [← pow_mul, mul_comm, pow_mul, ha2, one_pow])
  have e₄ : (-(A : ℂ) ^ 2) ^ N = (-1) ^ N * a := by
    rw [neg_pow, ← pow_mul]
  rw [e₁, SkewCommModel.eval_C_add_inv (neg_ne_zero.2 (pow_ne_zero _ A.ne_zero)), e₂, e₃, e₄, key,
      inv_neg,
    hinv _ (by rw [← pow_mul, mul_comm, pow_mul, ha2, one_pow])]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

namespace SkeinModule

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M}

/-- If threaded crossings resolve at `A ^ (N²)`, threading `T_N` is a linear map of skein
modules. -/
theorem exists_linearMap_isThreading (hN : 0 < N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N)
    (hK : ∀ L LA LB x xA xB, Skein.IsKauffmanTriple o L LA LB →
      IsThreading o A (Chebyshev.C ℂ (N : ℤ)) L x →
      IsThreading o A (Chebyshev.C ℂ (N : ℤ)) LA xA →
      IsThreading o A (Chebyshev.C ℂ (N : ℤ)) LB xB →
      x = ((A ^ N ^ 2 : ℂˣ) : ℂ) • xA + (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • xB) :
    ∃ Ch : SkeinModule o ℂ (A ^ N ^ 2) →ₗ[ℂ] SkeinModule o ℂ A,
      ∀ L, IsThreading o A (Chebyshev.C ℂ (N : ℤ)) L (Ch (mk o ℂ _ L)) := by
  have hex := fun L => existsUnique_isThreading o A (Chebyshev.C ℂ (N : ℤ)) L
  choose f hf huniq using hex
  refine ⟨lift f (fun L L' h => huniq L' _ ((isThreading_congr (.rel _ _ h)).1 (hf L)))
    (fun L LA LB h => hK L LA LB _ _ _ h (hf L) (hf LA) (hf LB))
    (fun L L' h => ?_), fun L => by rw [lift_mk]; exact hf L⟩
  rw [← eval_chebyshev_loopValue hN hA]
  exact (huniq L' _ ((hf L).of_trivialCircleExtension h)).symm

end SkeinModule

namespace SkeinAlgebra

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F}

/-- If threaded crossings resolve at `A ^ (N²)`, threading `T_N` is a homomorphism of skein
algebras and a Chebyshev–Frobenius homomorphism. -/
theorem exists_chebyshevFrobenius_isThreading (hN : 0 < N)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N)
    (hK : ∀ L LA LB x xA xB, Skein.IsKauffmanTriple (Skein.thickeningOrientation o) L LA LB →
      SkeinModule.IsThreading (Skein.thickeningOrientation o) A (Chebyshev.C ℂ (N : ℤ)) L x →
      SkeinModule.IsThreading (Skein.thickeningOrientation o) A (Chebyshev.C ℂ (N : ℤ)) LA xA →
      SkeinModule.IsThreading (Skein.thickeningOrientation o) A (Chebyshev.C ℂ (N : ℤ)) LB xB →
      x = ((A ^ N ^ 2 : ℂˣ) : ℂ) • xA + (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • xB) :
    ∃ Ch : SkeinAlgebra o ℂ (A ^ N ^ 2) →ₐ[ℂ] SkeinAlgebra o ℂ A, IsChebyshevThreading N Ch ∧
      ∀ L, SkeinModule.IsThreading (Skein.thickeningOrientation o) A (Chebyshev.C ℂ (N : ℤ)) L
        (Ch (mk o ℂ _ L)) := by
  obtain ⟨f, hf⟩ := SkeinModule.exists_linearMap_isThreading hN hA hK
  let g : SkeinAlgebra o ℂ (A ^ N ^ 2) →ₗ[ℂ] SkeinAlgebra o ℂ A := f
  have hg : ∀ L, SkeinModule.IsThreading (Skein.thickeningOrientation o) A
      (Chebyshev.C ℂ (N : ℤ)) L (g (mk o ℂ _ L)) := hf
  have hone : g 1 = 1 := (hg (FramedLink.emptyLink _ _)).unique
    (SkeinModule.isThreading_of_numComponents_eq_zero rfl)
  have hmul : ∀ x y, g (x * y) = g x * g y := by
    intro x y
    induction x using induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [add_mul, ha, hb]
    | hmk r L =>
      induction y using induction_on with
      | h0 => simp
      | hadd a b ha hb => simp_all [mul_add]
      | hmk s K =>
        simp only [smul_mul_smul_comm, map_smul, mk_mul_mk]
        exact congrArg _ ((hg (L.stack K)).unique (isThreading_stack (hg L) (hg K)))
  exact ⟨AlgHom.ofLinearMap g hone hmul,
    fun γ => (hg γ.flatLift).unique (isThreading_flatLift γ), hg⟩

end SkeinAlgebra

end Canon

end
