/-
Tate's residue of a differential on a vector space with an almost stable subspace.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.FiniteRankTrace
import Canon.Published3.FunctionField.AlmostStable
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.Abel

/-!
# Tate's residue

Let a commutative algebra `R` over a field `k` act on a vector space `V`, and let `A` be a subspace
of `V` that every element of `R` carries into itself up to finite dimension.  Then the
multiplications by two elements `f` and `g` of `R`, followed by a projection of `V` onto `A`,
commute on `A` up to an operator of finite rank, and Tate's residue of `f dg` is the trace of their
commutator.

## Main definition

* `Published3.tateResidue hA`: the residue, a linear form on the differentials of `R` over `k`.
-/

open scoped TensorProduct
open KaehlerDifferential

namespace Published3

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {V : Type*} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]

/-- A projection of `V` onto the subspace `A`. -/
noncomputable def projectionTo (A : Submodule k V) : V →ₗ[k] A :=
  (A.subtype.exists_leftInverse_of_injective A.ker_subtype).choose

theorem projectionTo_coe (A : Submodule k V) (a : A) : projectionTo A a = a :=
  LinearMap.congr_fun (A.subtype.exists_leftInverse_of_injective A.ker_subtype).choose_spec a

/-- The compression to `A` of the multiplication by `f`. -/
noncomputable def compression (A : Submodule k V) : R →ₗ[k] Module.End k A where
  toFun f := projectionTo A ∘ₗ Algebra.lsmul k k V f ∘ₗ A.subtype
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

theorem IsAlmostStable.hasFiniteRange_mul_sub {A : Submodule k V} (hA : IsAlmostStable R A)
    (f g : R) :
    (compression A f * compression A g - compression A (f * g)).HasFiniteRange := by
  let s : V ⧸ A →ₗ[k] V := A.liftQ (A.subtype ∘ₗ projectionTo A - LinearMap.id) fun a ha => by
    simp [projectionTo_coe A ⟨a, ha⟩]
  have h : compression A f * compression A g - compression A (f * g) =
      (projectionTo A ∘ₗ Algebra.lsmul k k V f ∘ₗ s) ∘ₗ
        (A.mkQ ∘ₗ Algebra.lsmul k k V g ∘ₗ A.subtype) := by
    ext a
    simp [compression, s, smul_sub]
  rw [h]
  exact (hA g).comp_left _

theorem IsAlmostStable.hasFiniteRange_commutator {A : Submodule k V} (hA : IsAlmostStable R A)
    (f g : R) :
    (compression A f * compression A g - compression A g * compression A f).HasFiniteRange := by
  have h := (hA.hasFiniteRange_mul_sub f g).sub (hA.hasFiniteRange_mul_sub g f)
  rwa [mul_comm g f, sub_sub_sub_cancel_right] at h

/-- Adding the commutator with an endomorphism of finite rank does not change the trace. -/
theorem finiteRankTrace_add_commutator {S ε : Module.End k V} (hS : S.HasFiniteRange)
    (hε : ε.HasFiniteRange) (T : Module.End k V) :
    (S + (ε * T - T * ε)).HasFiniteRange ∧
      (S + (ε * T - T * ε)).finiteRankTrace = S.finiteRankTrace := by
  have h1 : (ε * T).HasFiniteRange := hε.comp_right T
  have h2 : (T * ε).HasFiniteRange := hε.comp_left T
  refine ⟨hS.add (h1.sub h2), ?_⟩
  rw [CurveField.finiteRankTrace_add hS (h1.sub h2), CurveField.finiteRankTrace_sub h1 h2,
    add_eq_left, sub_eq_zero]
  exact CurveField.finiteRankTrace_comp_comm' hε T

/-- Tate's residue of `f dg`: the trace of the commutator of the compressions of `f` and `g`. -/
noncomputable def commutatorTrace {A : Submodule k V} (hA : IsAlmostStable R A) :
    R →ₗ[k] R →ₗ[k] k :=
  LinearMap.mk₂ k
    (fun f g =>
      (compression A f * compression A g - compression A g * compression A f).finiteRankTrace)
    (fun f f' g => by
      rw [← CurveField.finiteRankTrace_add (hA.hasFiniteRange_commutator f g)
        (hA.hasFiniteRange_commutator f' g), map_add, add_mul, mul_add, add_sub_add_comm])
    (fun c f g => by
      rw [smul_eq_mul, ← CurveField.finiteRankTrace_smul (hA.hasFiniteRange_commutator f g),
        map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun f g g' => by
      rw [← CurveField.finiteRankTrace_add (hA.hasFiniteRange_commutator f g)
        (hA.hasFiniteRange_commutator f g'), map_add, add_mul, mul_add, add_sub_add_comm])
    (fun c f g => by
      rw [smul_eq_mul, ← CurveField.finiteRankTrace_smul (hA.hasFiniteRange_commutator f g),
        map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])

theorem commutatorTrace_mul {A : Submodule k V} (hA : IsAlmostStable R A) (f g h : R) :
    commutatorTrace hA f (g * h) =
      commutatorTrace hA (f * g) h + commutatorTrace hA (f * h) g := by
  let T : R →ₗ[k] Module.End k A := compression A
  have e (a b : R) : (T a * T b - T (a * b)).HasFiniteRange := hA.hasFiniteRange_mul_sub a b
  obtain ⟨h1, h1'⟩ := finiteRankTrace_add_commutator
    ((hA.hasFiniteRange_commutator (f * g) h).add (hA.hasFiniteRange_commutator (f * h) g))
    (e f g) (T h)
  obtain ⟨h2, h2'⟩ := finiteRankTrace_add_commutator h1 (e h f) (T g)
  obtain ⟨-, h3'⟩ := finiteRankTrace_add_commutator h2 (e g h) (T f)
  refine Eq.trans (congrArg LinearMap.finiteRankTrace ?_) (h3'.trans (h2'.trans (h1'.trans
    (CurveField.finiteRankTrace_add (hA.hasFiniteRange_commutator (f * g) h)
      (hA.hasFiniteRange_commutator (f * h) g)))))
  change T f * T (g * h) - T (g * h) * T f = _
  rw [mul_comm h f]
  simp only [T, sub_mul, mul_sub, mul_assoc]
  abel

theorem kerTotal_le_ker (B : R →ₗ[k] R →ₗ[k] k)
    (hB : ∀ f g h, B f (g * h) = B (f * g) h + B (f * h) g) :
    (kerTotal k R).restrictScalars k ≤ (Finsupp.lsum k fun g => B.flip g).ker := by
  have h1 (f : R) : B f 1 = 0 := by simpa using hB f 1 1
  have h (x : R →₀ R) (hx : x ∈ kerTotal k R) :
      ∀ r : R, Finsupp.lsum k (fun g => B.flip g) (r • x) = 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy r => ?_)
      (fun a x _ hx r => ?_) hx
    · rintro _ ((⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩) | ⟨c, rfl⟩) r <;>
        simp only [smul_sub, smul_add, map_sub, map_add, Finsupp.smul_single, Finsupp.lsum_single,
          LinearMap.flip_apply, smul_eq_mul, mul_one]
      · exact sub_self _
      · rw [hB, add_comm, sub_self]
      · rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    · rw [smul_add, map_add, hx, hy, add_zero]
    · rw [smul_smul, hx]
  exact fun x hx => by simpa using h x hx 1

/-- A `k`-bilinear form `B` on `R` that is a derivation in the second variable, in the sense that
`B f (g h) = B (f g) h + B (f h) g`, gives a linear form `f dg ↦ B f g` on the differentials. -/
noncomputable def formOfDerivation (B : R →ₗ[k] R →ₗ[k] k)
    (hB : ∀ f g h, B f (g * h) = B (f * g) h + B (f * h) g) : Ω[R⁄k] →ₗ[k] k :=
  ((kerTotal k R).restrictScalars k).liftQ _ (kerTotal_le_ker B hB) ∘ₗ
    ((quotKerTotalEquiv k R).symm.restrictScalars k).toLinearMap

theorem formOfDerivation_smul_D (B : R →ₗ[k] R →ₗ[k] k)
    (hB : ∀ f g h, B f (g * h) = B (f * g) h + B (f * h) g) (f g : R) :
    formOfDerivation B hB (f • D k R g) = B f g := by
  have h : (quotKerTotalEquiv k R).symm (f • D k R g) =
      (kerTotal k R).mkQ (Finsupp.single g f) := by
    rw [LinearEquiv.symm_apply_eq]
    simp [quotKerTotalEquiv]
  change ((kerTotal k R).restrictScalars k).liftQ _ (kerTotal_le_ker B hB)
    ((quotKerTotalEquiv k R).symm (f • D k R g)) = B f g
  rw [h]
  exact Finsupp.lsum_single k (fun g => B.flip g) g f

/-- **Tate's residue** for an almost stable subspace `A` of the `R`-module `V`: the `k`-linear form
on the differentials of `R` over `k` whose value at `f dg` is the trace of the commutator of the
compressions of `f` and `g` to `A`.

See more: standard notion (J. Tate, Residues of differentials on curves, Theorem 2) -/
noncomputable def tateResidue {A : Submodule k V} (hA : IsAlmostStable R A) : Ω[R⁄k] →ₗ[k] k :=
  formOfDerivation (commutatorTrace hA) (commutatorTrace_mul hA)

end Published3
