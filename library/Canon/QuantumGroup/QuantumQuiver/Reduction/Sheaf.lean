/-
The sheaf of algebras of Frobenius quantum Hamiltonian reduction on `Proj S`.
-/
import Canon.QuantumGroup.QuantumQuiver.Reduction.Variety
import Canon.ShortProofs.AlgebraSheaf
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The sheaf of algebras on a multiplicative quiver variety

The reduced algebras of the basic open sets `D(f)` of `Proj S` are the sections of one sheaf of
algebras on it, `S` being the graded algebra of semi-invariants of the fibre.

## Main definitions

* `QuantumGroup.basicLocus f`: the basic open set `D(f)` of `Proj S`.
* `QuantumGroup.stableLocus Q d g θ`: the open locus of stable points.
* `QuantumGroup.IsReductionSheaf hμ hS A ι`: `A` is the sheaf of algebras `A^θ_ξ(Q, d)`, on which
  `S` acts through quantum Frobenius.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Opposite

namespace QuantumGroup

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

section Basic

variable {Z : Type*} [CommRing Z] [Algebra ℂ Z] {σ : GlModuleAlgebra d Z} {I : Ideal Z}
  {θ : Q.I₀ → ℤ} {m : ℕ}

/-- The **basic open set `D(f)`** of `Proj S`, where the homogeneous element `f` of `S` does not
vanish.

Original citation: Hartshorne, Algebraic Geometry.
See more: standard notion (Stacks Project, Tag 00JM)
Convention: `f` is given by a semi-invariant, a lift of it; it may have degree zero. -/
abbrev basicLocus (f : σ.semiInvariants I θ m) : (Proj (σ.semiInvariantGrading I θ)).Opens :=
  Proj.basicOpen (σ.semiInvariantGrading I θ) (σ.homogeneous I θ m f)

/-- The function `r / f ^ k` on `D(f)`, for a semi-invariant `r` of degree `m k`. -/
def fractionFunction (f : σ.semiInvariants I θ m) (k : ℕ) (r : σ.semiInvariants I θ (m * k)) :
    Γ(Proj (σ.semiInvariantGrading I θ), basicLocus f) :=
  Proj.awayToSection (σ.semiInvariantGrading I θ) _
    (HomogeneousLocalization.Away.mk (σ.semiInvariantGrading I θ) (σ.homogeneous_mem _ θ m f) k
      (σ.homogeneous _ θ (m * k) r)
      (by rw [smul_eq_mul, mul_comm]
          exact σ.homogeneous_mem _ θ (m * k) r))

end Basic

variable [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]

variable (Q d) in
/-- The **stable locus `M^s(Q, d, g, θ)`**: the union of the basic open sets `D(f)`, `f` of
positive degree, such that every point of the fibre at which `f` does not vanish is `θ`-stable.  It
is the image of the stable points: the point of a representation of the fibre lies in it exactly when
the representation is stable (`ShortProofs.QuiverReductionTests.pointOf_mem_locus_iff`).

See more: ganev-jordan-safronov p.45
See more: ganev-jordan-safronov p.59
Convention: the image of the stable points as an open set of `Proj`, with the non-closed points inside it: the point of a representation in the fibre lies in it exactly when the representation is stable. -/
def stableLocus [Fintype Q.I₀] (g : Q.I₀ → ℂ) (θ : Q.I₀ → ℤ) :
    (multiplicativeQuiverVariety Q d g θ).Opens :=
  ⨆ (m : ℕ) (f : (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d g) θ m)
    (_ : 0 < m) (_ : ∀ x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ,
      (∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d g, x z = 0) → x f.1 ≠ 0 →
        FramedLocusRing.IsStablePoint θ x),
    basicLocus f

variable {q : ℂˣ} {ℓ : ℕ}

/-- **The sheaf of algebras `A^θ_ξ(Q, d)`** on the multiplicative quiver variety `Proj S`, for the
order `O(M_fr(Q, d)°) ⊂ D_q(Mat(Q, d))°` given by quantum Frobenius `Fr`, `S` being the graded
algebra of the fibre `μ̃⁻¹(ξ^ℓ)`.  It is the sheaf on `Proj S` of the graded algebra `R` of quantum
semi-invariants modulo the moment ideal:
`Supplements.isReductionSheaf_iff_exists_iso_gradedSheaf`.

A sheaf of algebras `A` over the structure sheaf, by a central map `ι`, is this sheaf if on every
basic open set `D(f)`, `f` of positive degree `m`, its sections are the degree zero part of
`R[f⁻¹]`, as an algebra over `ℂ`, so that:

* `ι` takes the function `r / f^k` to the fraction `Fr(r) / Fr(f)^k`;
* restriction to a smaller basic open set `D(f g)` takes `r / f^k` to `r Fr(g)^k / (f g)^k`;
  powers are included: `g = f^(n-1)` compares the isomorphisms on `D(f)` and `D(f^n)`.

As these open sets form a basis this determines the sheaf up to isomorphism.

See more: ganev-jordan-safronov p.58
See more: ganev-jordan-safronov p.59
Convention: `hμ` and `hS` hold for quantum Frobenius, so they ask nothing; given by isomorphisms on the basic open sets; `S` acts through `Fr`, and the product on `R` is that of `Sections`. -/
def IsReductionSheaf {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}
    {Fr : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {hFr : ∀ z a, Fr z * a = a * Fr z} {hi : Function.Injective Fr}
    (_hμ : IntertwinesMomentMaps hℓ hℓ1 hq hFr hi) {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}
    (_hS : ∀ m, ∀ z ∈ (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m,
      Fr z ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m)
    (A : TopCat.Sheaf RingCat (multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ))
    (ι : (multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A) : Prop :=
  let σ := FramedLocusRing.action Q d
  let I := FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ
  Fr = Supplements.locusFrobenius Q d hℓ hℓ1 hq ∧
  ShortProofs.AlgebraSheaf.IsCentral A ι ∧
  ∃ e : ∀ (m : ℕ) (f : σ.semiInvariants I θ m), 0 < m →
      (A.presheaf.obj (op (basicLocus f)) ≃+*
        QuantumGlModuleAlgebra.Sections hℓ hℓ1 hq ξ θ f),
    (∀ (m : ℕ) (hm : 0 < m) (f : σ.semiInvariants I θ m) (c : ℂ),
      e m f hm (ι.hom.app (op (basicLocus f)) (fractionFunction f 0
        ⟨algebraMap ℂ _ c, σ.algebraMap_semiInvariant I θ c⟩)) = algebraMap ℂ _ c) ∧
    (∀ (m : ℕ) (hm : 0 < m) (f : σ.semiInvariants I θ m) (k : ℕ)
        (r : σ.semiInvariants I θ (m * k)),
      (e m f hm (ι.hom.app (op (basicLocus f)) (fractionFunction f k r))).IsFraction
        (Fr r.1) k) ∧
    ∀ (m n : ℕ) (hm : 0 < m) (f : σ.semiInvariants I θ m) (g : σ.semiInvariants I θ n)
      (h : σ.semiInvariants I θ (m + n)), h.1 = f * g →
      ∀ (hle : basicLocus h ≤ basicLocus f) (s : A.presheaf.obj (op (basicLocus f))) (k : ℕ),
        ∀ r ∈ QuantumGlModuleAlgebra.semiInvariants
            (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q)
            hℓ hℓ1 hq ξ θ (m * k),
          (e m f hm s).IsFraction r k →
          (e (m + n) h (hm.trans_le (Nat.le_add_right m n))
            (A.presheaf.map (homOfLE hle).op s)).IsFraction (r * Fr g.1 ^ k) k

end QuantumGroup

end
