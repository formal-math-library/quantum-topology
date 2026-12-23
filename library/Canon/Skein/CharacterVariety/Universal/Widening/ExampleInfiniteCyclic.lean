import Canon.Skein.CharacterVariety.Universal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Defs

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Skein.InfiniteCyclicCharacter

/-- Evaluation at the point `σ` of the representation scheme on a generator:
`h_σ(x^{(g,i,j)}) = σ(g)_{ij}`.

See more: przytycki-sikora, p.28-29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
theorem lift_mk_X {G : Type*} [Group G] {S : Type*} [CommRing S] [Algebra ℂ S]
    (σ : G →* SL(2, S)) (y : G × Fin 2 × Fin 2) :
    SLRepRing.lift σ (Ideal.Quotient.mk (slRepIdeal ℂ 2 G) (MvPolynomial.X y)) =
      (σ y.1 : Matrix (Fin 2) (Fin 2) S) y.2.1 y.2.2 :=
  MvPolynomial.aeval_X (R := ℂ)
    (fun z : G × Fin 2 × Fin 2 => (σ z.1 : Matrix (Fin 2) (Fin 2) S) z.2.1 z.2.2) y

/-- The universal property on entries: `h_σ(ρ_G(g)_{ij}) = σ(g)_{ij}`.

See more: przytycki-sikora, p.28-29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
theorem lift_universalRep_apply {G : Type*} [Group G] (σ : G →* SL(2, ℂ)) (g : G)
    (i j : Fin 2) :
    SLRepRing.lift σ ((universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) i j) =
      (σ g : Matrix (Fin 2) (Fin 2) ℂ) i j :=
  lift_mk_X σ (g, i, j)

/-- Evaluating the trace of the universal representation at `g` on the point `ρ` of the
representation scheme gives the trace of `ρ(g)`: `h_ρ(Tr ρ_G(g)) = Tr ρ(g)`.

See more: przytycki-sikora, p.28-29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
theorem lift_characterTrace {G : Type*} [Group G] (ρ : G →* SL(2, ℂ)) (g : G) :
    SLRepRing.lift ρ (characterTrace ℂ 2 G g : SL2RepAlgebra G) =
      (ρ g : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  change SLRepRing.lift ρ
    (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)).trace = _
  rw [AddMonoidHom.map_trace]
  congr 1
  ext i j
  exact MvPolynomial.aeval_X (R := ℂ)
    (fun y : G × Fin 2 × Fin 2 => (ρ y.1 : Matrix (Fin 2) (Fin 2) ℂ) y.2.1 y.2.2) (g, i, j)

/-- The matrix `[[c, -1], [1, 0]]` of `SL₂(ℂ)` (determinant `1`), whose trace is `c`.

See more: przytycki-sikora, p.28-29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
def companionSL (c : ℂ) : SL(2, ℂ) :=
  ⟨!![c, -1; 1, 0], by simp [det_fin_two]⟩

/-- The representation `ρ_c : ℤ → SL₂(ℂ)` of the infinite cyclic group sending the generator to
`[[c, -1], [1, 0]]`.

See more: przytycki-sikora, p.28-29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
def rep (c : ℂ) : Multiplicative ℤ →* SL(2, ℂ) :=
  zpowersHom SL(2, ℂ) (companionSL c)

/-- The trace `t = Tr ρ_G(g)` of the universal representation at the generator `g` of `G = ℤ`,
as an element of the universal character ring `A[ℤ]^{GL₂(ℂ)}`.
See more: przytycki-sikora, p.29, prose, unnumbered (and Theorem 7.1, p.29).
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
def generatorTrace : sl2CharacterRing (Multiplicative ℤ) :=
  characterTrace ℂ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1)

/-- The value of `t` at the point `ρ_c` is `c`: `h_{ρ_c}(t) = Tr [[c, -1], [1, 0]] = c`.
See more: przytycki-sikora, p.29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
theorem lift_generatorTrace (c : ℂ) :
    SLRepRing.lift (rep c) (generatorTrace : SL2RepAlgebra (Multiplicative ℤ)) = c := by
  rw [generatorTrace, lift_characterTrace, rep, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  simp [companionSL, trace_fin_two]

/-- The trace of the generator is not a scalar: `t ≠ a` in `A[ℤ]^{GL₂(ℂ)}` for every `a ∈ ℂ`
(its values at `ρ_0` and `ρ_1` are `0 ≠ 1`).
See more: przytycki-sikora, p.29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
theorem generatorTrace_not_mem_range :
    generatorTrace ∉ Set.range (algebraMap ℂ (sl2CharacterRing (Multiplicative ℤ))) := by
  rintro ⟨a, h⟩
  have h0 := congrArg (fun x : sl2CharacterRing (Multiplicative ℤ) =>
    SLRepRing.lift (rep 0) (x : SL2RepAlgebra (Multiplicative ℤ))) h
  have h1 := congrArg (fun x : sl2CharacterRing (Multiplicative ℤ) =>
    SLRepRing.lift (rep 1) (x : SL2RepAlgebra (Multiplicative ℤ))) h
  simp only [Subalgebra.coe_algebraMap, AlgHom.commutes, lift_generatorTrace] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

/-- The trace of the generator is transcendental over `ℂ`: no non-zero polynomial `p` has
`p(t) = 0`, since `p(t)` takes the value `p(c)` at `ρ_c` for every `c ∈ ℂ`. So `A[ℤ]^{GL₂(ℂ)}`
contains the polynomial ring `ℂ[t]` and is infinite-dimensional over `ℂ`.
See more: przytycki-sikora, p.29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
theorem transcendental_generatorTrace : Transcendental ℂ generatorTrace := by
  rintro ⟨p, hp, hpt⟩
  refine hp (Polynomial.funext fun c => ?_)
  have key := congrArg
    ((SLRepRing.lift (rep c)).comp (sl2CharacterRing (Multiplicative ℤ)).val) hpt
  rw [← Polynomial.aeval_algHom_apply, map_zero, AlgHom.comp_apply, Subalgebra.coe_val,
    lift_generatorTrace, Polynomial.coe_aeval_eq_eval] at key
  simpa using key

/-- Evaluation turns the conjugation action into conjugation of representations:
`h_ρ(f_A(x)) = h_{A⁻¹ ρ A}(x)` for `x ∈ A[G]` and `A ∈ GL₂(ℂ)`.

See more: przytycki-sikora, p.29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
theorem lift_conjAction {G : Type*} [Group G] (ρ : G →* SL(2, ℂ)) (A : GL (Fin 2) ℂ)
    (x : SL2RepAlgebra G) :
    SLRepRing.lift ρ (conjAction ℂ 2 G A x) = SLRepRing.lift (conjRep A ρ) x := by
  refine DFunLike.congr_fun (Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext
    (f := ((SLRepRing.lift ρ).comp (conjAction ℂ 2 G A)).comp (Ideal.Quotient.mkₐ ℂ _))
    fun ⟨g, i, j⟩ => ?_)) x
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, conjAction]
  rw [lift_mk_X, lift_mk_X]
  change SLRepRing.lift ρ (((((GeneralLinearGroup.map (algebraMap ℂ (SL2RepAlgebra G)) A)⁻¹ :
      GL (Fin 2) (SL2RepAlgebra G)) : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) *
      (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) *
      ((GeneralLinearGroup.map (algebraMap ℂ (SL2RepAlgebra G)) A :
        GL (Fin 2) (SL2RepAlgebra G)) : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G))) i j) =
    ((((GeneralLinearGroup.map (algebraMap ℂ ℂ) A)⁻¹ : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) * (ρ g : Matrix (Fin 2) (Fin 2) ℂ) *
      ((GeneralLinearGroup.map (algebraMap ℂ ℂ) A : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)) i j
  simp only [← Matrix.GeneralLinearGroup.map_inv, Matrix.mul_apply, map_sum, map_mul,
    GeneralLinearGroup.map_apply, AlgHom.commutes, lift_universalRep_apply]

/-- The diagonal matrix `diag(2, 1)` of `GL₂(ℂ)`.

See more: przytycki-sikora, p.29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
def diagTwoOne : GL (Fin 2) ℂ :=
  ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- A near miss: the off-diagonal entry `x^g_{12}` of the universal representation at the
generator is a function on the representation scheme that is not conjugation invariant
(conjugating `[[0, -1], [1, 0]]` by `diag(2, 1)` halves it), so it does not lie in
`A[ℤ]^{GL₂(ℂ)}`: the invariant ring is a proper subring of `A[ℤ]`.
See more: przytycki-sikora, p.29, prose, unnumbered.
Catalogue: qt-def-universal-sl2-c-character-ring-git-quotient-of-the-represent. -/
theorem universalRep_entry_not_mem :
    (universalRep ℂ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1) :
      Matrix (Fin 2) (Fin 2) (SL2RepAlgebra (Multiplicative ℤ))) 0 1 ∉
      sl2CharacterRing (Multiplicative ℤ) := by
  intro h
  have h1 := congrArg (SLRepRing.lift (rep 0))
    ((AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 h diagTwoOne))
  rw [AlgHom.id_apply, lift_conjAction, lift_universalRep_apply, lift_universalRep_apply] at h1
  change (((GeneralLinearGroup.map (algebraMap ℂ ℂ) diagTwoOne)⁻¹ : GL (Fin 2) ℂ) *
      (rep 0 (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) *
      (GeneralLinearGroup.map (algebraMap ℂ ℂ) diagTwoOne : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
    (rep 0 (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 at h1
  rw [rep, zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  change (!![1 / 2, 0; 0, 1] * !![0, -1; 1, 0] * !![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 at h1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h1

end Skein.InfiniteCyclicCharacter
