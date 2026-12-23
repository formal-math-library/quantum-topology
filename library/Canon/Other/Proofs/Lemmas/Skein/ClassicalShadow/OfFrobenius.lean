import Canon.Other.Proofs.Lemmas.Algebra.Schur
import Canon.Other.Proofs.Lemmas.Skein.ClassicalShadow.Character
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.AlgebraPoints
import Canon.Other.Proofs.Skein.ChebyshevFrobenius
import Canon.Other.Proofs.Skein.ClassicalShadow
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Classical shadows from the Chebyshev homomorphism

An irreducible finite-dimensional representation sends central elements to scalars. So, composed
with a Chebyshev–Frobenius homomorphism whose values on simple curves are central, it is a
character of the skein algebra at `A = -1`, that is, a classical shadow. The shadow is unique
when the simple curves generate, and it determines the Chebyshev polynomial of each puncture
invariant.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Module

namespace Canon

open CharacterVariety Skein

section Root

/-- For `N` odd and `A ^ N = -1`, also `A ^ (N ^ 2) = -1`. -/
theorem units_pow_sq_eq_neg_one {A : ℂˣ} {N : ℕ} (hN : Odd N) (hA : (A : ℂ) ^ N = -1) :
    A ^ N ^ 2 = -1 := by
  ext
  rw [sq, pow_mul]
  simp [hA, hN.neg_one_pow]

/-- If `N` is odd and the least positive exponent with `A ^ N = -1`, then `A ^ 2` is a primitive
`N`-th root of unity. -/
theorem isPrimitiveRoot_sq_of_minimal {A : ℂ} {N : ℕ} (hN : Odd N) (hA : A ^ N = -1)
    (hmin : ∀ n, 0 < n → n < N → A ^ n ≠ -1) : IsPrimitiveRoot (A ^ 2) N := by
  refine (IsPrimitiveRoot.iff hN.pos).2
    ⟨by rw [← pow_mul, mul_comm, pow_mul, hA, neg_one_sq], fun l hl hlN h => ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, sq_eq_one_iff] at h
  refine h.elim (fun h1 => hmin (N - l) (by omega) (by omega) ?_) (hmin l hl hlN)
  rw [← Nat.sub_add_cancel hlN.le, pow_add, h1, mul_one] at hA
  exact hA

end Root

/-- An irreducible finite-dimensional representation restricted along a homomorphism with central
values is given by a character. -/
theorem exists_algHom_of_central {B C : Type*} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : B →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible (ρ : B →* Module.End ℂ V)) (f : C →ₐ[ℂ] B)
    (hf : ∀ u, f u ∈ Subalgebra.center ℂ B) :
    ∃ φ : C →ₐ[ℂ] ℂ, ∀ u, ρ (f u) = φ u • 1 := by
  obtain ⟨τ, hτ⟩ := exists_algHom_center hρ
  exact ⟨τ.comp (f.codRestrict _ hf), fun u =>
    (hτ ⟨f u, hf u⟩).trans (Algebra.algebraMap_eq_smul_one _)⟩

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] [PathConnectedSpace F]
  {o : ManifoldOrientation I F} {x₀ : F} {A : ℂˣ} {N : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The trace homomorphism of a representation takes minus the trace on a simple closed curve. -/
theorem traceHom_skein (σ : FundamentalGroup F x₀ →* SL(2, ℂ)) (γ : SimpleClosedCurve I F)
    {g : FundamentalGroup F x₀} (hg : LoopRepresents γ g) :
    traceHom σ o (γ.skein o ℂ (-1)) = -character σ g :=
  (traceHom_mk σ o γ.flatLift (fun _ => g) (fun _ => hg)).trans (Fin.prod_univ_one _)

/-- A representation has a classical shadow if it is irreducible and a Chebyshev–Frobenius
homomorphism from the skein algebra at `-1` has central values. -/
theorem exists_isClassicalShadow_of_chebyshevFrobenius [FiniteDimensional ℂ V]
    (hE : finrank ℝ E = 2) [Group.FG (FundamentalGroup F x₀)]
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N)
    (Ch : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] SkeinAlgebra o ℂ A) (hCh : IsChebyshevThreading N Ch)
    (hcentral : ∀ u, Ch u ∈ Subalgebra.center ℂ (SkeinAlgebra o ℂ A))
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ V)) :
    ∃ r : characterVariety (FundamentalGroup F x₀), IsClassicalShadow ρ r := by
  obtain ⟨φ, hφ⟩ := exists_algHom_of_central ρ hρ Ch hcentral
  obtain ⟨σ, rfl⟩ := exists_eq_traceHom (x := x₀) hE φ
  refine ⟨⟨character σ, σ, rfl⟩, fun γ g hg => ?_⟩
  rw [← hA.eq_orderOf, Polynomial.aeval_algHom_apply]
  show ρ (Polynomial.aeval (γ.skein o ℂ A) (Polynomial.Chebyshev.C ℂ N)) = _
  rw [← hCh γ, hφ, traceHom_skein σ γ hg]
  rfl

/-- There is at most one classical shadow when the simple curves generate the skein algebra at
`-1`. -/
theorem isClassicalShadow_unique [Nontrivial V] (hE : finrank ℝ E = 2)
    (hgen : Algebra.adjoin ℂ
      (Set.range fun γ : SimpleClosedCurve I F => γ.skein o ℂ (-1)) = ⊤)
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V}
    {r r' : characterVariety (FundamentalGroup F x₀)} (h : IsClassicalShadow ρ r)
    (h' : IsClassicalShadow ρ r') : r = r' := by
  obtain ⟨_, σ, rfl⟩ := r
  obtain ⟨_, σ', rfl⟩ := r'
  refine Subtype.ext (character_eq_of_traceHom_eq (o := o) hE
    (AlgHom.ext_of_adjoin_eq_top hgen ?_))
  rintro _ ⟨γ, rfl⟩
  obtain ⟨g, hg⟩ := exists_loopRepresents
    ⟨γ.toFun, γ.contMDiff_toFun.continuous⟩ γ.periodic x₀
  rw [traceHom_skein σ γ hg, traceHom_skein σ' γ hg]
  exact smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ V))
    ((h γ g hg).symm.trans (h' γ g hg))

/-- **Classical shadow theorem, reduced.** An irreducible finite-dimensional representation has
exactly one classical shadow, given a Chebyshev–Frobenius homomorphism from the skein algebra at
`-1`, centrality of the Chebyshev polynomials of simple curves, and generation by these curves. -/
theorem existsUnique_isClassicalShadow_of_chebyshevFrobenius [FiniteDimensional ℂ V]
    (hE : finrank ℝ E = 2) [Group.FG (FundamentalGroup F x₀)]
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N)
    (Ch : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] SkeinAlgebra o ℂ A) (hCh : IsChebyshevThreading N Ch)
    (hcentral : ∀ γ : SimpleClosedCurve I F,
      Polynomial.aeval (γ.skein o ℂ A) (Polynomial.Chebyshev.C ℂ N) ∈
        Subalgebra.center ℂ (SkeinAlgebra o ℂ A))
    (hgen : Algebra.adjoin ℂ
      (Set.range fun γ : SimpleClosedCurve I F => γ.skein o ℂ (-1)) = ⊤)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ V)) :
    ∃! r : characterVariety (FundamentalGroup F x₀), IsClassicalShadow ρ r := by
  have hc : ∀ u, Ch u ∈ Subalgebra.center ℂ (SkeinAlgebra o ℂ A) := fun u => by
    have hle : Algebra.adjoin ℂ
        (Set.range fun γ : SimpleClosedCurve I F => γ.skein o ℂ (-1)) ≤
        (Subalgebra.center ℂ (SkeinAlgebra o ℂ A)).comap Ch := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨γ, rfl⟩
      show Ch _ ∈ Subalgebra.center ℂ (SkeinAlgebra o ℂ A)
      rw [hCh γ]
      exact hcentral γ
    exact hle (hgen ▸ Algebra.mem_top)
  obtain ⟨r, hr⟩ := exists_isClassicalShadow_of_chebyshevFrobenius (x₀ := x₀) hE hA Ch hCh hc ρ hρ
  have : Nontrivial V := nontrivial_of_isIrreducible hρ
  exact ⟨r, hr, fun r' hr' => isClassicalShadow_unique hE hgen hr' hr⟩

/-- The Chebyshev polynomial of a puncture invariant is minus the trace of the shadow around the
puncture. -/
theorem eval_chebyshev_of_isPunctureInvariant {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] {U : TopologicalSpace.Opens S} [PathConnectedSpace U] [Nontrivial V]
    {oU : ManifoldOrientation I U} {u₀ : U} (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N)
    {ρ : SkeinAlgebra oU ℂ A →ₐ[ℂ] Module.End ℂ V}
    {r : characterVariety (FundamentalGroup U u₀)} {v : S} {p : ℂ}
    (hr : IsClassicalShadow ρ r) (hp : IsPunctureInvariant ρ v p) {P : SimpleClosedCurve I U}
    {g : FundamentalGroup U u₀} (hP : P.IsPeripheralAt v) (hg : LoopRepresents P g) :
    (Polynomial.Chebyshev.C ℂ N).eval p = -traceFunction _ g r := by
  have h := hr P g hg
  rw [hp.2 P hP, ← hA.eq_orderOf, ← Algebra.algebraMap_eq_smul_one,
    Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
    ← Algebra.algebraMap_eq_smul_one] at h
  exact FaithfulSMul.algebraMap_injective ℂ (Module.End ℂ V) h

end SkeinAlgebra

end Canon
