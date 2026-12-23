/-
The graded algebra of semi-invariants and the multiplicative quiver variety.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariants
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus
import Canon.QuantumGroup.QuantumQuiver.Reduction
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The multiplicative quiver variety `Proj S`

The semi-invariants of the fibre ring form a graded algebra `S`, whose projective spectrum is the
multiplicative quiver variety with GIT parameter `θ`.

## Main definitions

* `QuantumGroup.GlModuleAlgebra.semiInvariantAlgebra σ I θ`: the graded algebra `S`, its degree
  `m` part being `semiInvariantGrading σ I θ m`.
* `QuantumGroup.multiplicativeQuiverVariety Q d g θ`: `Proj S` for the fibre over `g`.
-/

noncomputable section

universe u v

open AlgebraicGeometry
open scoped Polynomial

namespace QuantumGroup

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

section Graded

variable {Z : Type*} [CommRing Z] [Algebra ℂ Z] (σ : GlModuleAlgebra d Z) (I : Ideal Z)
  (θ : Q.I₀ → ℤ)

/-- The **graded algebra `S = ⊕_{m ≥ 0} (Z / I ⊗ ℂ_(θ^(-m)))^G`** of semi-invariants: the
polynomials over `Z / I` whose coefficient in degree `m` is the class of a semi-invariant of weight
`θ ^ m`, the variable keeping the degree.  For the functions on a fibre of the moment map these are
the polynomials whose coefficient in degree `m` every element `h` of the group `GL_d` multiplies by
the character `θ(h) ^ m`:
`QuantumGroup.GlModuleAlgebra.mem_semiInvariantAlgebra_iff_generalLinearGroup`.

See more: ganev-jordan-safronov p.45
See more: ganev-jordan-safronov p.58
Convention: the direct sum is realised inside the polynomials in `t` over `Z / I`, so that one element may occur in several degrees; invariants as for `semiInvariants`; for an `I` not stable under the action, outside the source, whose fibres are stable, the classes are those with a semi-invariant lift. -/
def GlModuleAlgebra.semiInvariantAlgebra : Subalgebra ℂ (Z ⧸ I)[X] where
  carrier := {p | ∀ m, p.coeff m ∈ σ.semiInvariantClasses I θ m}
  mul_mem' {p q} hp hq m := by
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [← Finset.mem_antidiagonal.1 hx]
    exact σ.mul_semiInvariantClasses I θ (hp x.1) (hq x.2)
  add_mem' {p q} hp hq m := by
    rw [Polynomial.coeff_add]
    exact add_mem (hp m) (hq m)
  algebraMap_mem' c m := by
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs with h
    · subst h
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (σ.one_semiInvariantClasses I θ)
    · exact zero_mem _

/-- The part of degree `m` of `S`. -/
def GlModuleAlgebra.semiInvariantGrading (m : ℕ) :
    Submodule ℂ (σ.semiInvariantAlgebra I θ) where
  carrier := {p | ∀ n, n ≠ m → p.1.coeff n = 0}
  zero_mem' n _ := Polynomial.coeff_zero n
  add_mem' {p q} hp hq n hn := by
    change (p.1 + q.1).coeff n = 0
    rw [Polynomial.coeff_add, hp n hn, hq n hn, add_zero]
  smul_mem' c p hp n hn := by
    change (c • p.1).coeff n = 0
    rw [Polynomial.coeff_smul, hp n hn, smul_zero]

/-- The element of degree `m` of `S` given by a semi-invariant of weight `θ ^ m`. -/
def GlModuleAlgebra.homogeneous (m : ℕ) (f : σ.semiInvariants I θ m) :
    σ.semiInvariantAlgebra I θ :=
  ⟨Polynomial.monomial m (Ideal.Quotient.mk I f.1), fun n => by
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · exact h ▸ ⟨f.1, f.2, rfl⟩
    · exact zero_mem _⟩

/-- It has degree `m`. -/
theorem GlModuleAlgebra.homogeneous_mem (m : ℕ) (f : σ.semiInvariants I θ m) :
    σ.homogeneous I θ m f ∈ σ.semiInvariantGrading I θ m :=
  fun _ hn => Polynomial.coeff_monomial.trans (if_neg (Ne.symm hn))

instance GlModuleAlgebra.gradedMonoid_semiInvariantGrading :
    SetLike.GradedMonoid (σ.semiInvariantGrading I θ) where
  one_mem := fun n hn => by
    change (1 : (Z ⧸ I)[X]).coeff n = 0
    rw [Polynomial.coeff_one, if_neg hn]
  mul_mem i j p q hp hq := fun n hn => by
    change (p.1 * q.1).coeff n = 0
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.mem_antidiagonal.1 hx
    by_cases h : x.1 = i
    · rw [hq x.2 (fun h' => hn (by rw [← hx', h, h'])), mul_zero]
    · rw [hp x.1 h, zero_mul]

/-- The algebra `S` is the direct sum of its parts. -/
theorem GlModuleAlgebra.isInternal_semiInvariantGrading :
    DirectSum.IsInternal (σ.semiInvariantGrading I θ) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun m => ?_, eq_top_iff.2 fun p _ => ?_⟩
  · rw [Submodule.disjoint_def]
    intro p hp hp'
    let K : Submodule ℂ (σ.semiInvariantAlgebra I θ) :=
      { carrier := {x | x.1.coeff m = 0}
        zero_mem' := Polynomial.coeff_zero m
        add_mem' := fun {x y} (hx : x.1.coeff m = 0) (hy : y.1.coeff m = 0) =>
          show (x.1 + y.1).coeff m = 0 by rw [Polynomial.coeff_add, hx, hy, add_zero]
        smul_mem' := fun c x (hx : x.1.coeff m = 0) =>
          show (c • x.1).coeff m = 0 by rw [Polynomial.coeff_smul, hx, smul_zero] }
    have hK : p ∈ K := (iSup₂_le fun j hj x hx => hx m (Ne.symm hj) :
      (⨆ j, ⨆ _ : j ≠ m, σ.semiInvariantGrading I θ j) ≤ K) hp'
    refine Subtype.ext (Polynomial.ext fun n => ?_)
    by_cases hn : n = m
    · subst hn
      exact hK.trans (Polynomial.coeff_zero n).symm
    · exact (hp n hn).trans (Polynomial.coeff_zero n).symm
  · let part : ℕ → σ.semiInvariantAlgebra I θ := fun m =>
      ⟨Polynomial.monomial m (p.1.coeff m), fun n => by
        rw [Polynomial.coeff_monomial]
        split_ifs with h
        · exact h ▸ p.2 m
        · exact zero_mem _⟩
    have e : p = ∑ m ∈ p.1.support, part m := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact p.1.as_sum_support)
    rw [e]
    exact Submodule.sum_mem _ fun m _ => Submodule.mem_iSup_of_mem m fun n hn =>
      Polynomial.coeff_monomial.trans (if_neg (Ne.symm hn))

/-- The grading of `S` by the powers of `θ`. -/
instance GlModuleAlgebra.gradedRing_semiInvariantGrading :
    GradedRing (σ.semiInvariantGrading I θ) :=
  { GlModuleAlgebra.gradedMonoid_semiInvariantGrading σ I θ,
    (σ.isInternal_semiInvariantGrading I θ).chooseDecomposition with }

end Graded

variable (Q d) in
/-- The **multiplicative quiver variety `M(Q, d, g, θ) = Proj S`**, `S` the graded algebra of
semi-invariants, for the powers of `θ`, of the functions on the fibre `μ̃⁻¹(g)` of the
multiplicative moment map of `M_fr(Q, d)°` over the scalar matrices `g`.

See more: ganev-jordan-safronov p.45
See more: ganev-jordan-safronov p.51
See more: ganev-jordan-safronov p.59
Convention: the scheme `Proj`, with its non-closed points; any scalars are allowed, an empty fibre giving the empty variety; at a loop the locus is `det (1 + D X) ≠ 0` (p.45), not the `GL_N × GL_N` of Theorem 5.21(2). -/
def multiplicativeQuiverVariety [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
    (g : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ) : Scheme :=
  Proj ((FramedLocusRing.action Q d).semiInvariantGrading (FramedLocusRing.fibreIdeal ℂ Q d g) θ)

end QuantumGroup

end
