import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Point
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

universe u v w

open scoped TensorProduct DirectSum
open MvPolynomial CategoryTheory CategoryTheory.Limits ZeroObject

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- The Lie algebra `D_{≤1}(A) = A ⋊ Der_k(A)` of first-order differential operators (for
`A = Fun N₊`, `D_1(N₊)`): `[f + ξ, g + η] = ξ g - η f + [ξ, η]`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.2.4, unnumbered, prose.
Catalogue: rt-con-modified-liftings-g-d-1-via-one-cocycles. -/
abbrev FirstOrderDiffOp :=
  A ⋊⁅actionLieDerivation (LieHom.id : Derivation k A A →ₗ⁅k⁆ Derivation k A A)⁆ Derivation k A A

/-- The action of `D_{≤1}(A)` on `A`, `(f, ξ) ↦ (a ↦ f a + ξ a)`, a Lie map into `End_k(A)`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.2.4, unnumbered, prose.
Catalogue: rt-con-modified-liftings-g-d-1-via-one-cocycles. -/
def FirstOrderDiffOp.toEnd : FirstOrderDiffOp k A →ₗ⁅k⁆ Module.End k A where
  toFun x := LinearMap.mulLeft k x.left + x.right.toLinearMap
  map_add' x y := LinearMap.ext fun a => show (x.left + y.left) * a + (x.right a + y.right a) =
    x.left * a + x.right a + (y.left * a + y.right a) by ring
  map_smul' c x := LinearMap.ext fun a => show (c • x.left) * a + c • x.right a =
    c • (x.left * a + x.right a) by rw [smul_mul_assoc, smul_add]
  map_lie' {x y} := by
    ext a
    change (x.left * y.left - y.left * x.left + x.right y.left - y.right x.left) * a +
        (x.right (y.right a) - y.right (x.right a)) =
      (x.left * (y.left * a + y.right a) + x.right (y.left * a + y.right a)) -
        (y.left * (x.left * a + x.right a) + y.right (x.left * a + x.right a))
    simp only [map_add, Derivation.leibniz, smul_eq_mul]
    ring

variable {k A} {g : Type w} [LieRing g] [LieAlgebra k g] (τ : g →ₗ⁅k⁆ Derivation k A A)

/-- The modified lifting `a ↦ ξ_a + ψ_a` of `𝔤` to `D_{≤1}(A)` (`ξ_a = τ a`) attached to a
one-cocycle `ψ ∈ Z¹(𝔤, A)`; it is a Lie map because `ψ` is a cocycle.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.2.4, unnumbered, prose.
Catalogue: rt-con-modified-liftings-g-d-1-via-one-cocycles. -/
def modifiedLifting (ω : oneCocycles τ) : g →ₗ⁅k⁆ FirstOrderDiffOp k A where
  toFun x := ⟨(ω : g →ₗ[k] A) x, τ x⟩
  map_add' x y := by
    ext <;> simp only [map_add, Derivation.coe_add, Pi.add_apply, SemiDirectSum.add_eq_mk]
  map_smul' c x := by
    ext <;> simp only [map_smul, Derivation.coe_smul, Pi.smul_apply, RingHom.id_apply,
      SemiDirectSum.smul_eq_mk]
  map_lie' {x y} := by
    refine SemiDirectSum.ext ?_ (τ.map_lie x y)
    change (ω : g →ₗ[k] A) ⁅x, y⁆ = (ω : g →ₗ[k] A) x * (ω : g →ₗ[k] A) y -
      (ω : g →ₗ[k] A) y * (ω : g →ₗ[k] A) x + τ x ((ω : g →ₗ[k] A) y) - τ y ((ω : g →ₗ[k] A) x)
    rw [ω.2 x y, mul_comm, sub_self, zero_add]

/-- A family of liftings `ψ_λ : 𝔤 → D_{≤1}(A)`, `λ ∈ 𝔥*`: for each `λ` a one-cocycle `ω_λ` whose
value at `h ∈ 𝔥` is the constant function `λ(h)`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.2.4, unnumbered, prose.
Catalogue: rt-con-family-liftings-g-d-1-h. -/
structure LiftingFamily (H : LieSubalgebra k g) where
  /-- The cocycle `ω_λ` defining `ψ_λ`. -/
  cocycle : Module.Dual k H → oneCocycles τ
  /-- `ω_λ(h) = λ(h)`, a constant function, for `h ∈ 𝔥`. -/
  cocycle_apply_cartan (lam : Module.Dual k H) (h : H) :
    (cocycle lam : g →ₗ[k] A) h = algebraMap k A (lam h)

/-- The lifting `ψ_λ = ξ + ω_λ : 𝔤 → D_{≤1}(A)` of a family.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.2.4, unnumbered, prose.
Catalogue: rt-con-family-liftings-g-d-1-h. -/
def LiftingFamily.lifting {τ : g →ₗ⁅k⁆ Derivation k A A} {H : LieSubalgebra k g}
    (F : LiftingFamily τ H) (lam : Module.Dual k H) : g →ₗ⁅k⁆ FirstOrderDiffOp k A :=
  modifiedLifting τ (F.cocycle lam)

variable (k) (g' : Type v) [AddCommGroup g'] [Module k g']

/-- `⋀^•_{𝔤,+}`: the exterior algebra on the `ψ*_{a,n}`, `n ≤ 0`, i.e. on the restricted dual
`ℕ →₀ 𝔤*` of `L₊𝔤 = 𝔤[[t]]`; the index `m` of `ℕ →₀ 𝔤*` is the source's `-n`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 156, where this
exterior algebra is introduced.
Catalogue: rt-con-identification-chevalley-complex-l-g-m-g-c-g-c. -/
abbrev jetExteriorAlgebra : Type _ := ExteriorAlgebra k (ℕ →₀ Module.Dual k g')

/-- The pairing of `ℕ →₀ 𝔤*` with `L₊𝔤 = k[[t]] ⊗ 𝔤`, `(φ, f ⊗ x) ↦ Σ_n fₙ φₙ(x)`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 155, prose.
Catalogue: rt-con-identification-chevalley-complex-l-g-m-g-c-g-c. -/
noncomputable def jetDualPairing :
    (ℕ →₀ Module.Dual k g') →ₗ[k] Module.Dual k (PowerSeries k ⊗[k] g') :=
  Finsupp.lsum k fun n => (TensorProduct.dualDistrib k (PowerSeries k) g').comp
    (TensorProduct.mk k _ _ (PowerSeries.coeff n))

/-- The identification of `M ⊗ ⋀ⁱ𝔤,C` with `i`-cochains of `L₊𝔤` in `M`:
`m ⊗ (φ₁ ∧ ⋯ ∧ φᵢ) ↦ ((x₁, …, xᵢ) ↦ det(φ_j(x_l)) m)`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 155, prose.
Catalogue: rt-con-identification-chevalley-complex-l-g-m-g-c-g-c. -/
noncomputable def chevalleyCochainMap (M : Type w) [AddCommGroup M] [Module k M] (i : ℕ) :
    M ⊗[k] ⋀[k]^i (ℕ →₀ Module.Dual k g') →ₗ[k] (PowerSeries k ⊗[k] g') [⋀^Fin i]→ₗ[k] M :=
  exteriorPower.alternatingMapLinearEquiv.symm.toLinearMap ∘ₗ TensorProduct.lift
    ((LinearMap.smulRightₗ (R := k) (M := M)).flip.compl₂
      (exteriorPower.pairingDual k _ i ∘ₗ exteriorPower.map i (jetDualPairing k g')))

end LieAlgebra

namespace MvPolynomial

variable {k : Type u} [CommRing k] {σ : Type v} {H : Type w} [AddCommGroup H] [Module k H]

/-- (5.2-13): `ψ_λ(h) = -Σ_β β(h) y_β ∂/∂y_β + λ(h)` on `k[y_β]`, `β` running over the positive
roots `σ` with `wt β ∈ 𝔥*`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.2.5, unnumbered, (5.2-11)–(5.2-14).
Catalogue: rt-con-explicit-formulas-basis-chevalley-generators. -/
noncomputable def cartanLifting (wt : σ → Module.Dual k H) (lam : Module.Dual k H) :
    H →ₗ[k] LieAlgebra.FirstOrderDiffOp k (MvPolynomial σ k) where
  toFun h := ⟨C (lam h), mkDerivation k fun β => -(wt β h) • X β⟩
  map_add' h h' := LieAlgebra.SemiDirectSum.ext
    (by simp only [map_add, LieAlgebra.SemiDirectSum.add_eq_mk])
    (derivation_ext fun β => by
      simp only [map_add, neg_add_rev, add_smul, neg_smul, mkDerivation_X,
        LieAlgebra.SemiDirectSum.add_eq_mk, Derivation.coe_add, Pi.add_apply]
      abel)
  map_smul' c h := LieAlgebra.SemiDirectSum.ext
    (by simp only [map_smul, smul_eq_mul, C_mul, RingHom.id_apply, smul_eq_C_mul,
      LieAlgebra.SemiDirectSum.smul_eq_mk])
    (derivation_ext fun β => by
      simp only [map_smul, smul_eq_mul, neg_smul, mkDerivation_X, RingHom.id_apply,
        LieAlgebra.SemiDirectSum.smul_eq_mk, Derivation.coe_smul, Pi.smul_apply, smul_neg,
        smul_smul])

end MvPolynomial

namespace CochainComplex

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V] {ι : Type w}
  {c : ComplexShape ι}

/-- The double complex `U → K →T K → U'` of §5.6.3: columns `0, …, 3` (first index), horizontal
maps `i`, `T`, `p`, vertical differentials those of `U`, `K`, `U'`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 156, prose.
Catalogue: rt-con-double-complex-computing-cohomology-local-chevalley-complex-. -/
noncomputable def translationDoubleComplex {U K U' : HomologicalComplex V c} (i : U ⟶ K)
    (T : K ⟶ K) (p : K ⟶ U') (hi : i ≫ T = 0) (hp : T ≫ p = 0) :
    HomologicalComplex₂ V (ComplexShape.up ℕ) c :=
  CochainComplex.of (fun | 0 => U | 1 => K | 2 => K | 3 => U' | _ => 0)
    (fun | 0 => i | 1 => T | 2 => p | _ => 0)
    (fun | 0 => hi | 1 => hp | 2 => comp_zero | _ + 3 => zero_comp)

end CochainComplex

namespace Bosonization

/-- The space of `Π_{μ,ν}`, polynomials in `p_{-j-1}` (variable `(false, j)`) and
`q_{-j-1}` (variable `(true, j)`), `|μ,ν⟩ = 1`.
Only the space and its modes are built here; no vertex algebra structure is constructed.
See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, prose.
Catalogue: rt-con-module-vertex-algebra-structure-0. -/
abbrev PQFock (k : Type u) [CommRing k] : Type u := MvPolynomial (Bool × ℕ) k

/-- `p_m` (`b = false`), `q_m` (`b = true`) on `Π_{μ,ν}`, `[p_n, p_m] = n δ_{n,-m}`,
`[q_n, q_m] = -n δ_{n,-m}`: multiplication for `m < 0`, `μ` resp. `ν` for `m = 0`,
`±m ∂/∂p_{-m}` resp. `∂/∂q_{-m}` for `m > 0`.
These modes give only the Heisenberg action; the vertex operators `V_{μ,ν}(z)` are not defined.
See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, prose.
Catalogue: rt-con-module-vertex-algebra-structure-0. -/
noncomputable def PQFock.mode {k : Type u} [CommRing k] (μ ν : k) (b : Bool) (m : ℤ) :
    Module.End k (PQFock k) :=
  if m < 0 then LinearMap.mulLeft k (X (b, (-m - 1).toNat))
  else if m = 0 then (if b then ν else μ) • LinearMap.id
  else ((if b then -m else m : ℤ) : k) • (pderiv (b, (m - 1).toNat)).toLinearMap

/-- The space `⨁_{n ∈ ℤ} Π_{n+λ,n+λ}` underlying every `Π^λ`; only this space with the
Heisenberg modes `LatticeFock.mode λ` is carried (the space does not depend on `λ`). The vertex
algebra structure of `Π^0` and the `Π^0`-module structure of `Π^λ` are not constructed.
See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, prose.
Catalogue: rt-con-module-vertex-algebra-structure-0. -/
abbrev LatticeFock (k : Type u) [CommRing k] : Type u := ⨁ _ : ℤ, PQFock k

/-- The modes `p_m`, `q_m` of `Π^λ`, acting on the `n`-th summand as on `Π_{n+λ,n+λ}`.
These give only the Heisenberg action, not the `Π^0`-module structure of `Π^λ`.
See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, prose.
Catalogue: rt-con-module-vertex-algebra-structure-0. -/
noncomputable def LatticeFock.mode {k : Type u} [CommRing k] (lam : k) (b : Bool) (m : ℤ) :
    Module.End k (LatticeFock k) :=
  DirectSum.toModule k ℤ _ fun n => DirectSum.lof k ℤ (fun _ => PQFock k) n ∘ₗ
    PQFock.mode ((n : k) + lam) ((n : k) + lam) b m

/-- The vacuum `|0,0⟩ ∈ Π^0` (the vector `1` of the summand `n = 0`).
No vertex algebra structure on `Π^0` is constructed; this is only a vector of the space.
See more: Frenkel, *Langlands correspondence for loop groups*, §7.2.3, p. 207, prose.
Catalogue: rt-con-module-vertex-algebra-structure-0. -/
noncomputable def LatticeFock.vacuum (k : Type u) [CommRing k] : LatticeFock k :=
  DirectSum.lof k ℤ (fun _ => PQFock k) 0 1

end Bosonization
