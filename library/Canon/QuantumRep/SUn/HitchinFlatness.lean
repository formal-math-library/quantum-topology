/-
Smooth sections of the Verlinde bundle and the curvature of Hitchin's connection.
-/
import Canon.QuantumRep.SUn.HitchinConnection

/-!
# The curvature of a connection in the Verlinde bundle

Second-order differential operators `u(v)` on the sections over the moduli space, one for each
tangent vector `v` of Teichmüller space, linear and smooth in `v`, turn the derivative `∇̂ᵗ` of
families of sections into `∇̂ = ∇̂ᵗ - u`.  When this sends smooth sections of the Verlinde bundle
into the bundle, as it does for solutions of Hitchin's equation, it is a connection there.  Its
curvature, read on a two-parameter family of points of Teichmüller space, is the commutator of the
covariant derivatives in the two parameters, and the connection is projectively flat when this is a
scalar two-form.

## Main definitions

* `QuantumRep.SUn.QuantumModuli.IsSmoothVerlindeSection`: smooth sections of the Verlinde bundle.
* `QuantumRep.SUn.QuantumModuli.PreservesVerlindeBundle`: `∇̂ᵗ - u` is a connection in the bundle.
* `QuantumRep.SUn.QuantumModuli.HasScalarCurvature`: it is one whose curvature is a scalar
  two-form.
-/

open FlatConnection
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n}

/-- A smooth two-parameter family of marked Fuchsian representations: both kinds of slices are
smooth paths and the matrix entries are smooth in the two parameters together. -/
def IsSmoothMarkingFamily (Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) : Prop :=
  (∀ σ, IsSmoothMarkingCurve (Γ σ)) ∧ (∀ τ, IsSmoothMarkingCurve fun σ => Γ σ τ) ∧
    ∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 i j

/-- The commutator of the two covariant derivatives of `S` on the two-parameter family `Γ`: the
derivative in the first parameter of that in the second, less that in the other order. -/
def curvatureOnFamily {A V X : Type*} (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (Γ : ℝ → ℝ → A) (S : A → X → ℂ) (σ τ : ℝ) : X → ℂ :=
  covDerivAlong velocity u (fun σ' => Γ σ' τ)
      (fun σ' => covDerivAlong velocity u (Γ σ') (fun τ' => S (Γ σ' τ')) τ) σ -
    covDerivAlong velocity u (Γ σ)
      (fun τ' => covDerivAlong velocity u (fun σ' => Γ σ' τ') (fun σ' => S (Γ σ' τ')) σ) τ

/-- The family `S` of functions takes its values in the fibres, is the same at two points that
are the `same`, and is smooth in the parameters of every two-parameter `family` and in the point
of `P` together. -/
def IsSmoothFamilyOfSections {A : Type*} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {valid : A → Prop} (fibre : ∀ a, valid a → Submodule ℂ (P → ℂ))
    (same : A → A → Prop) (family : (ℝ → ℝ → A) → Prop) (S : A → P → ℂ) : Prop :=
  (∀ a ha, S a ∈ fibre a ha) ∧ (∀ a a', same a a' → S a' = S a) ∧
    ∀ Γ, family Γ → ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℂ) ∞
      fun q : (ℝ × ℝ) × P => S (Γ q.1.1 q.1.2) q.2

/-- The derivative minus `u` of each of the sections `sec` lies, along every path, in the fibre at
the point of the path. -/
def PreservesFibres {A V X : Type*} {valid : A → Prop} {path : (ℝ → A) → Prop}
    (hpath : ∀ c, path c → ∀ t, valid (c t)) (fibre : ∀ a, valid a → Submodule ℂ (X → ℂ))
    (velocity : (ℝ → A) → ℝ → V) (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (sec : (A → X → ℂ) → Prop) : Prop :=
  ∀ S, sec S → ∀ c, ∀ hc : path c, ∀ t : ℝ,
    derivSubOperator velocity u S c t ∈ fibre (c t) (hpath c hc t)

/-- One two-form `α`, smooth along the families, gives the commutator of the covariant derivatives
on all the sections `sec` as multiplication by its value. -/
def HasScalarCurvatureOn {A V X : Type*} [AddCommGroup V] [Module ℝ V]
    (family : (ℝ → ℝ → A) → Prop) (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (sec : (A → X → ℂ) → Prop) : Prop :=
  ∃ α : A → V →ₗ[ℝ] V →ₗ[ℝ] ℂ, (∀ a v, α a v v = 0) ∧
    (∀ Γ, family Γ → ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      α (Γ z.1 z.2) (velocity (fun σ => Γ σ z.2) z.1) (velocity (Γ z.1) z.2)) ∧
    ∀ Γ, family Γ → ∀ S, sec S → ∀ σ τ : ℝ, ∀ p,
      curvatureOnFamily velocity u Γ S σ τ p =
        α (Γ σ τ) (velocity (fun σ' => Γ σ' τ) σ) (velocity (Γ σ) τ) * S (Γ σ τ) p

namespace QuantumModuli

variable (Q : QuantumModuli g n d) (k : ℕ+)

/-- A smooth section of the Verlinde bundle `V_k`, as a sub-bundle of the trivial bundle of
smooth sections over Teichmüller space: at every point `h` a holomorphic section `S h` of
`L_h^k`, the same for two markings of one point, depending smoothly on the point and on the
point of the moduli space together. Such a section is smooth in all smooth parameters of Teichmüller
space together with the point of the moduli space: `isSmoothVerlindeSection_iff_contMDiff`.

See more: andersen-asymptotic-faithfulness p.6
Convention: smoothness over Teichmüller space is asked along all smooth two-parameter families of marked Fuchsian representations, which is smoothness by Boman's theorem; on the moduli space it is asked over the irreducible locus. -/
def IsSmoothVerlindeSection
    (S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ) : Prop :=
  IsSmoothFamilyOfSections (𝓡 (moduliDim g n + 1)) (fun h hh => Q.verlindeFibre k h hh)
    SameMarkedStructure IsSmoothMarkingFamily S

/-- `∇̂_v = ∇̂ᵗ_v - u(v)` is a connection in the Verlinde bundle `V_k`: the `u(v)` are linear
differential operators of order at most two that depend linearly and smoothly on the tangent vector
`v` and are the same for two markings of one point, so that `∇̂` is a connection in the trivial
bundle, and it preserves `V_k`: along every path the covariant derivative of a smooth section of
`V_k` lies in the fibre at the point of the path.  For the operators of Hitchin's formula only this
last condition is left to ask: `HasExplicitFormula.preservesVerlindeBundle_iff`.

See more: andersen-asymptotic-faithfulness p.6
See more: andersen-asymptotic-faithfulness p.7
Convention: no equation is asked of `u`: p.6 deduces that `V_k` is preserved from one, differentiating in the smoothly varying complex structure, and here this is the condition; a tangent vector is a path of marked Fuchsian representations with a time; a linear operator is differential when local (Peetre), and the source's `u(v)` are of second order (p.8). -/
def PreservesVerlindeBundle (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)) : Prop :=
  Q.IsOperatorForm k u ∧
    PreservesFibres (path := IsSmoothMarkingCurve) (fun _ hc => hc.1)
      (fun h hh => Q.verlindeFibre k h hh) markingVelocity u (Q.IsSmoothVerlindeSection k)

/-- `∇̂ᵗ - u` is a connection in the Verlinde bundle whose curvature is a scalar two-form times
the identity: one smooth two-form `α` on Teichmüller space gives
`∇̂_v ∇̂_w S - ∇̂_w ∇̂_v S = α(v, w) S` for every smooth section `S`, on every two-parameter
family, whose coordinate vectors `v` and `w` commute.  This is what makes the connection induced
on the projectivised bundle flat.  For the operators of Hitchin's formula nothing is asked of their
order: `HasExplicitFormula.hasScalarCurvature_iff`.

See more: andersen-asymptotic-faithfulness p.7
Convention: a two-form is a family of alternating bilinear forms on the velocities of paths of marked Fuchsian representations; its smoothness is asked along smooth two-parameter families; its values are not fixed off velocities or where all sections vanish. -/
def HasScalarCurvature (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)) : Prop :=
  Q.PreservesVerlindeBundle k u ∧
    HasScalarCurvatureOn IsSmoothMarkingFamily markingVelocity u (Q.IsSmoothVerlindeSection k)

end QuantumModuli

end QuantumRep.SUn

end
