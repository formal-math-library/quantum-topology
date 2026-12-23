import Canon.Geometry.Manifold.VectorBundle.FlatConnection.Basic
import Mathlib.Algebra.Module.LinearMap.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Module

open Sum

noncomputable section

variable {ι A : Type*} [CommRing A] [StarRing A] [Algebra ℂ A]

variable (ι A) in
/-- Holomorphic coordinates `z : U → ℂ^ι` on a chart `U` of a complex manifold, in terms of the
star algebra `A = C^∞(U, ℂ)`: the functions `zᵢ`, and the coordinate fields `∂/∂zᵢ` (at `inl i`)
and `∂/∂z̄ᵢ` (at `inr i`) as pairwise commuting derivations of `A`, where `∂/∂z̄ᵢ f̄` is the
conjugate of `∂f/∂zᵢ`. The fields are dual to the functions `zᵢ`, `z̄ᵢ`, and a derivation that is
zero on these functions is zero, so the fields are a frame of the complex tangent bundle. The points
of `U`, which are the maps of star algebras `A → ℂ`, are told apart by the functions `zᵢ`.
See more: simpson-1992-higgs-local-systems, §1, p.13, prose.
Catalogue: rt-con-d-k-connection-associated-higgs-bundle-metric. -/
structure HolomorphicCoordinates [StarModule ℂ A] where
  /-- `∂/∂zᵢ` at `inl i`, `∂/∂z̄ᵢ` at `inr i`. -/
  toFun : ι ⊕ ι → Derivation ℂ A A
  star_apply : ∀ a f, toFun a.swap (star f) = star (toFun a f)
  commute : ∀ a b, ⁅toFun a, toFun b⁆ = 0
  /-- The coordinate function `zᵢ`. -/
  coord : ι → A
  apply_coord_self : ∀ i, toFun (inl i) (coord i) = 1
  apply_coord_of_ne : ∀ i j, i ≠ j → toFun (inl i) (coord j) = 0
  antiholo_coord : ∀ i j, toFun (inr i) (coord j) = 0
  eq_zero_of_coord : ∀ D : Derivation ℂ A A, (∀ i, D (coord i) = 0) →
    (∀ i, D (star (coord i)) = 0) → D = 0
  ext_of_coord : ∀ φ ψ : A →⋆ₐ[ℂ] ℂ, (∀ i, φ (coord i) = ψ (coord i)) → φ = ψ

variable [StarModule ℂ A]

/-- The `∂̄` part of the coordinate fields (`∂/∂z̄ᵢ` at `inr i`, `0` at `inl i`), symbol of `D''`.
See more: simpson-1992-higgs-local-systems, §2, prose (before Lemma 2.5).
Catalogue: rt-def-dual-higgs-bundle. -/
def HolomorphicCoordinates.antiholo (c : HolomorphicCoordinates ι A) (a : ι ⊕ ι) :
    Derivation ℂ A A :=
  Sum.elim (fun _ => 0) (fun i => c.toFun (inr i)) a

variable (M : Type*) [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]

/-- A first-order operator with symbol `σ` in the coordinates: components `D_a` on sections with
the Leibniz rule `D_a (f • m) = f • D_a m + σ_a(f) • m`. With `σ = c` a connection.
See more: simpson-1992-higgs-local-systems, §1, p.13, prose.
Catalogue: rt-con-d-k-connection-associated-higgs-bundle-metric. -/
structure CoordinateOperator (σ : ι ⊕ ι → Derivation ℂ A A) where
  /-- The component `D_a` along the coordinate field `a`. -/
  toFun : ι ⊕ ι → Module.End ℂ M
  leibniz : ∀ a (f : A) (m : M), toFun a (f • m) = f • toFun a m + σ a f • m

variable {M}

namespace CoordinateOperator
variable {σ : ι ⊕ ι → Derivation ℂ A A}

/-- The curvature `D²(∂_a, ∂_b) = ⁅D_a, D_b⁆`; for `D = D_K` of a Higgs bundle with metric,
`F_K = (D_K)² = D'_K D'' + D'' D'_K`.
See more: simpson-1992-higgs-local-systems, p. 15, Curvature, unnumbered.
Catalogue: rt-def-curvature-hermitian-higgs-bundle. -/
def curvature (D : CoordinateOperator M σ) (a b : ι ⊕ ι) : Module.End ℂ M :=
  ⁅D.toFun a, D.toFun b⁆

/-- The integrability condition `D² = 0`.
See more: simpson-1992-higgs-local-systems, p. 15, Curvature, unnumbered.
Catalogue: rt-def-curvature-hermitian-higgs-bundle. -/
def IsIntegrable (D : CoordinateOperator M σ) : Prop :=
  ∀ a b, D.curvature a b = 0

/-- The dual operator on `E* = Hom_A(E, A)`: `D(λ)(e) + λ(D e) = σ(λ e)`. For a flat bundle the dual
connection; for a Higgs bundle `(E, ∂̄ + θ)` the dual Higgs operator, with Higgs part `-θ*`.
See more: simpson-1992-higgs-local-systems, p. 14, prose.
Catalogue: rt-con-dual-representation-dual-higgs-bundle. -/
def dual (D : CoordinateOperator M σ) : CoordinateOperator (Module.Dual A M) σ where
  toFun a :=
    { toFun := fun l =>
        { toFun := fun e => σ a (l e) - l (D.toFun a e)
          map_add' := fun e e' => by simp only [map_add]; abel
          map_smul' := fun f e => by
            simp only [D.leibniz, map_add, map_smul, smul_eq_mul, Derivation.leibniz,
              RingHom.id_apply]; ring }
      map_add' := fun l l' => by ext e; simp only [LinearMap.add_apply, map_add,
        LinearMap.coe_mk, AddHom.coe_mk]; abel
      map_smul' := fun z l => by
        ext e
        simp only [LinearMap.smul_apply, Derivation.map_smul, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_sub] }
  leibniz a f l := by
    ext e
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, Derivation.leibniz]
    ring

end CoordinateOperator

variable (M) in
/-- A Higgs bundle `(E, D'')` as a `C^∞` bundle with `D'' = ∂̄ + θ` (`D''_{inr i} = ∂̄_{z̄ᵢ}`,
`D''_{inl i} = θᵢ`, `A`-linear) and `(D'')² = 0`: `∂̄² = 0`, `∂̄θ = 0`, `θ ∧ θ = 0`.
See more: simpson-1992-higgs-local-systems, §2, prose (before Lemma 2.5).
Catalogue: rt-def-dual-higgs-bundle. -/
structure CoordinateHiggsBundle (c : HolomorphicCoordinates ι A) extends
    CoordinateOperator M c.antiholo where
  isIntegrable : toCoordinateOperator.IsIntegrable

/-- The dual Higgs bundle `E* = (E*, -θ*)`: the dual operator of `D''`, again integrable.
See more: simpson-1992-higgs-local-systems, §2, prose (before Lemma 2.5).
Catalogue: rt-def-dual-higgs-bundle. -/
def CoordinateHiggsBundle.dual {c : HolomorphicCoordinates ι A} (E : CoordinateHiggsBundle M c) :
    CoordinateHiggsBundle (Module.Dual A M) c where
  toCoordinateOperator := E.toCoordinateOperator.dual
  isIntegrable a b := by
    have h : ⁅c.antiholo a, c.antiholo b⁆ = 0 := by
      cases a <;> cases b <;> simp only [HolomorphicCoordinates.antiholo, Sum.elim_inl,
        Sum.elim_inr, lie_self, zero_lie, lie_zero, c.commute]
    have hσ : ∀ x, c.antiholo a (c.antiholo b x) = c.antiholo b (c.antiholo a x) := fun x =>
      sub_eq_zero.mp (by rw [← Derivation.commutator_apply, h]; rfl)
    have hD : ∀ e, E.toFun a (E.toFun b e) = E.toFun b (E.toFun a e) := fun e => by
      have h := LinearMap.congr_fun (E.isIntegrable b a) e
      simp only [CoordinateOperator.curvature, Ring.lie_def, LinearMap.sub_apply,
        Module.End.mul_apply, LinearMap.zero_apply, sub_eq_zero] at h
      rw [h]
    ext l e
    simp only [CoordinateOperator.curvature, CoordinateOperator.dual, Ring.lie_def,
      LinearMap.sub_apply, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sub, hσ, hD,
      LinearMap.zero_apply]
    abel

/-- A Koszul connection (a flat bundle `(V, D)`) in the coordinates: `D_a = ∇_{∂_a}`.
See more: simpson-1992-higgs-local-systems, §1, p.13, prose.
Catalogue: rt-con-d-k-operator-associated-flat-bundle-metric. -/
def KoszulConnection.toCoordinateOperator (K : KoszulConnection ℂ A M)
    (c : HolomorphicCoordinates ι A) : CoordinateOperator M c.toFun where
  toFun a := K.toLinearMap (c.toFun a)
  leibniz a := K.leibniz (c.toFun a)

variable (A M) in
/-- A Hermitian metric `K` on the sections: `(e, f)_K` linear in `e`, conjugate linear in `f`,
`conj (e, f) = (f, e)`, `(e, e) ≥ 0`, pointwise nondegenerate: `f ↦ (-, f)` is bijective onto
`Hom_A(M, A)` (Simpson's `K : V ≅ V̄*`); semidefinite and nondegenerate at each point is definite.
See more: simpson-1992-higgs-local-systems, §1, p.13, prose.
Catalogue: rt-con-d-k-connection-associated-higgs-bundle-metric. -/
structure Module.HermitianMetric [PartialOrder A] [StarOrderedRing A] where
  /-- `(e, f)_K`. -/
  toFun : M →ₗ[A] M →ₗ⋆[A] A
  star_apply : ∀ e f, star (toFun e f) = toFun f e
  nonneg : ∀ e, 0 ≤ toFun e e
  bijective_flip : Function.Bijective toFun.flip

namespace Module.HermitianMetric

variable [PartialOrder A] [StarOrderedRing A] {c : HolomorphicCoordinates ι A}
  (K : Module.HermitianMetric A M)

/-- `D` is the connection `D_K = D'_K + D''` of the Higgs bundle `(E, D'' = ∂̄ + θ)` with metric
`K`: `D'_K = D - D'' = ∂_K + θ̄_K`, where `∂̄ + ∂_K` preserves `K`,
`∂_{z̄ᵢ}(e, f) = (∂̄ᵢ e, f) + (e, ∂_{K,i} f)`, `θ̄_K` the adjoint: `(θᵢ e, f) = (e, θ̄_{K,i} f)`.
See more: simpson-1992-higgs-local-systems, §1, p.13, prose.
Catalogue: rt-con-d-k-connection-associated-higgs-bundle-metric. -/
def IsHiggsConnection (E : CoordinateHiggsBundle M c) (D : CoordinateOperator M c.toFun) : Prop :=
  ∀ i e f, c.toFun (inr i) (K.toFun e f) =
      K.toFun (E.toFun (inr i) e) f + K.toFun e ((D.toFun (inl i) - E.toFun (inl i)) f) ∧
    K.toFun (E.toFun (inl i) e) f = K.toFun e ((D.toFun (inr i) - E.toFun (inr i)) f)

/-- `δ = δ' + δ''` is the `K`-conjugate of the connection `D = d' + d''`: `δ' + d''` and `d' + δ''`
preserve `K`, i.e. `∂_a (e, f) = (D_a e, f) + (e, δ_ā f)` with `ā` the conjugate direction.
See more: simpson-1992-higgs-local-systems, §1, p.13, prose.
Catalogue: rt-con-d-k-operator-associated-flat-bundle-metric. -/
def IsConjugateConnection (D δ : CoordinateOperator M c.toFun) : Prop :=
  ∀ a e f, c.toFun a (K.toFun e f) = K.toFun (D.toFun a e) f + K.toFun e (δ.toFun a.swap f)

/-- `K` is Hermitian–Yang–Mills on the Higgs bundle `E`: `ΛF_K = λ · id_E` for a constant `λ`, with
`ΛF = Σ g^{ij̄} F_K(∂/∂zᵢ, ∂/∂z̄ⱼ)` for the contraction coefficients `g` of the Kähler form. `g` is
the inverse of the Kähler metric's matrix, so it is required Hermitian, positive semidefinite and
invertible (`(Matrix.of g).PosSemidef`, `IsUnit (Matrix.of g).det`): no metric is HYM for `g = 0`.
See more: simpson-1992-higgs-local-systems, p. 15, Curvature, unnumbered.
Catalogue: rt-def-hermitian-yang-mills-metric. -/
def IsHermitianYangMills [Fintype ι] [DecidableEq ι] (E : CoordinateHiggsBundle M c)
    (g : ι → ι → A) : Prop :=
  (Matrix.of g).PosSemidef ∧ IsUnit (Matrix.of g).det ∧
    ∃ D : CoordinateOperator M c.toFun, K.IsHiggsConnection E D ∧
      ∃ l : ℂ, ∑ i, ∑ j, g i j • D.curvature (inl i) (inr j) = l • 1

end Module.HermitianMetric

namespace CoordinateOperator

variable {c : HolomorphicCoordinates ι A}

/-- Simpson's Higgs-type `D''_K = ∂̄_K + θ` of a flat bundle `(V, D = d' + d'')` with metric, from
the `K`-conjugate `δ = δ' + δ''`: `θ = (d' - δ')/2` along `∂/∂zᵢ`, and along `∂/∂z̄ᵢ`
`∂̄_K = (d'' + δ'')/2`, written `δ'' + (d'' - δ'')/2`.
See more: simpson-1992-higgs-local-systems, §1, p.13, prose.
Catalogue: rt-con-d-k-operator-associated-flat-bundle-metric. -/
def higgsPart (D δ : CoordinateOperator M c.toFun) : CoordinateOperator M c.antiholo where
  toFun a := Sum.elim (fun i => (2⁻¹ : ℂ) • (D.toFun (inl i) - δ.toFun (inl i)))
    (fun i => δ.toFun (inr i) + (2⁻¹ : ℂ) • (D.toFun (inr i) - δ.toFun (inr i))) a
  leibniz a f m := by
    cases a <;> simp only [Sum.elim_inl, Sum.elim_inr, HolomorphicCoordinates.antiholo,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, D.leibniz, δ.leibniz,
      Derivation.zero_apply] <;> module

/-- The pseudocurvature `G_K = (D''_K)²` of a flat bundle with metric (`δ` the `K`-conjugate).
See more: simpson-1992-higgs-local-systems, p. 15, Curvature, unnumbered.
Catalogue: rt-def-pseudocurvature. -/
def pseudocurvature (D δ : CoordinateOperator M c.toFun) (a b : ι ⊕ ι) : Module.End ℂ M :=
  (D.higgsPart δ).curvature a b

end CoordinateOperator

end
