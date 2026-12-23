import Canon.Topology.FiberBundle.Principal
import Canon.Topology.Sheaves.LocalSystem
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.LocallyConstant.Basic

open Module

universe u

noncomputable section

/-- A volume form on an `n`-dimensional vector space `V`: a nonzero alternating `n`-form on `V`,
i.e. a nonzero element of `det V* = Λⁿ V*`.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §9,
unnumbered (p. 131).
Catalogue: qt-not-determinant-of-vectors-relative-to-a-volume-form. -/
structure VolumeForm (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (n : ℕ) where
  /-- The alternating `n`-form. -/
  form : V [⋀^Fin n]→ₗ[K] K
  /-- `V` has dimension `n`. -/
  finrank_eq : finrank K V = n
  /-- A volume form is nonzero. -/
  ne_zero : form ≠ 0

namespace VolumeForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}

/-- The determinant `Δ_ω(v₁, …, vₙ) = ⟨v₁ ∧ ⋯ ∧ vₙ, ω⟩` of `n` vectors relative to the volume
form `ω`: the value of `ω` on them.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §9,
unnumbered (p. 131).
Catalogue: qt-not-determinant-of-vectors-relative-to-a-volume-form. -/
def det (ω : VolumeForm K V n) (v : Fin n → V) : K := ω.form v

/-- The cross product `a × b ∈ V*` of two vectors of a `3`-dimensional space with volume form
`ω`: the covector `c ↦ Δ(a, b, c)`.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §9,
unnumbered (proof of Proposition 9.4, p. 151).
Catalogue: qt-con-cross-product-via-a-volume-form. -/
def cross (ω : VolumeForm K V 3) (a b : V) : Dual K V :=
  ((AlternatingMap.constLinearEquivOfIsEmpty : K ≃ₗ[K] (V [⋀^Fin 0]→ₗ[K] K)).symm :
    (V [⋀^Fin 0]→ₗ[K] K) →ₗ[K] K) ∘ₗ ((ω.form.curryLeft a).curryLeft b).curryLeft

/-- The volume form on `V*` induced by `ω`: the element of `Λⁿ V = (Λⁿ V*)*` pairing to `1` with
`ω`, i.e. `ω*(f₁, …, fₙ) = det (fᵢ(bⱼ)) / ω(b₁, …, bₙ)` for a basis `b` of `V` (the chosen
`Module.finBasisOfFinrankEq`; the value does not depend on the basis).
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §9,
unnumbered (proof of Proposition 9.4, p. 151).
Catalogue: qt-con-cross-product-via-a-volume-form. -/
def dual (ω : VolumeForm K V n) : VolumeForm K (Dual K V) n :=
  let b := Module.finBasisOfFinrankEq K V ω.finrank_eq
  { form := (ω.form b)⁻¹ • b.dualBasis.det
    finrank_eq := Subspace.dual_finrank_eq.trans ω.finrank_eq
    ne_zero := smul_ne_zero (inv_ne_zero fun h => ω.ne_zero <| by
      rw [ω.form.eq_smul_basis_det b, h, zero_smul]) b.dualBasis.det_ne_zero }

end VolumeForm

namespace Projectivization

open scoped LinearAlgebra.Projectivization

section CrossRatio

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The cross-ratio `r⁺(x₁, x₂, x₃, x₄) = Δ(v₁,v₂)Δ(v₃,v₄) / (Δ(v₁,v₄)Δ(v₂,v₃))` of four points of
the projective line `ℙ(V)`, `dim V = 2`, for representatives `vᵢ` of `xᵢ`; it depends neither on
the representatives nor on the volume form. When the points are distinct the denominator is
nonzero; otherwise the value is the formula's with `x / 0 = 0`.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §9,
unnumbered, formula (9.7) (p. 135).
See more: Fock–Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.3, unnumbered
(p. 11).
Catalogue: qt-def-cross-ratio. -/
def crossRatio (ω : VolumeForm K V 2) (x₁ x₂ x₃ x₄ : ℙ K V) : K :=
  ω.det ![x₁.rep, x₂.rep] * ω.det ![x₃.rep, x₄.rep] /
    (ω.det ![x₁.rep, x₄.rep] * ω.det ![x₂.rep, x₃.rep])

/-- The signed cross-ratio `r = -r⁺`.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, p. 136,
remark.
Catalogue: qt-not-signed-cross-ratio-r-and-signed-triple-ratio-r3. -/
def signedCrossRatio (ω : VolumeForm K V 2) (x₁ x₂ x₃ x₄ : ℙ K V) : K :=
  -crossRatio ω x₁ x₂ x₃ x₄

end CrossRatio

section TripleRatio

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A point of `ℙ(V)` together with a hyperplane of `ℙ(V)` through it, the hyperplane being a
point `[f]` of `ℙ(V*)` (its kernel): for `dim V = 3`, a flag (point ⊂ line) in the projective
plane. A pair `(v, f)` of representatives is an affine flag dominating it.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §9,
unnumbered, formula (9.8), after [G2] s.3.5 (p. 135).
Catalogue: qt-def-triple-ratio. -/
structure PointHyperplaneFlag (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The point. -/
  point : ℙ K V
  /-- The hyperplane, as the point `[f]` of `ℙ(V*)`. -/
  hyperplane : ℙ K (Dual K V)
  /-- The point lies on the hyperplane: `⟨f, v⟩ = 0`. -/
  incident : hyperplane.rep point.rep = 0

/-- The triple ratio `r₃⁺(F₁, F₂, F₃) = ⟨f₁,v₂⟩⟨f₂,v₃⟩⟨f₃,v₁⟩ / (⟨f₁,v₃⟩⟨f₂,v₁⟩⟨f₃,v₂⟩)` of three
flags `Fᵢ = ([vᵢ], [fᵢ])`, independent of the representatives. For flags in generic position the
denominator is nonzero; otherwise the value is the formula's with `x / 0 = 0`.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §9,
unnumbered, formula (9.8), after [G2] s.3.5 (p. 135).
Catalogue: qt-def-triple-ratio. -/
def tripleRatio (F₁ F₂ F₃ : PointHyperplaneFlag K V) : K :=
  F₁.hyperplane.rep F₂.point.rep * F₂.hyperplane.rep F₃.point.rep *
      F₃.hyperplane.rep F₁.point.rep /
    (F₁.hyperplane.rep F₃.point.rep * F₂.hyperplane.rep F₁.point.rep *
      F₃.hyperplane.rep F₂.point.rep)

/-- The signed triple ratio `r₃ = -r₃⁺`.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, p. 136,
remark.
Catalogue: qt-not-signed-cross-ratio-r-and-signed-triple-ratio-r3. -/
def signedTripleRatio (F₁ F₂ F₃ : PointHyperplaneFlag K V) : K :=
  -tripleRatio F₁ F₂ F₃

end TripleRatio

end Projectivization

namespace PrincipalBundle

open CategoryTheory TopologicalSpace Opposite

variable {k : Type u} [Field k] {G : Type*} [Group G] [TopologicalSpace G] {X : TopCat.{u}}
  {V : Type u} [AddCommGroup V] [Module k V]

/-- Sections over `U` of the bundle `P ×_G V` associated to a `G`-local system `P` (`G`
discrete) and a representation `ρ`: the locally constant `s : P|_U → V` with
`s(p·g) = ρ(g)⁻¹ s(p)`, since `[p·g, ρ(g)⁻¹ v] = [p, v]`.
Here `P ×_G V = (P × V)/((p·g, v) ∼ (p, ρ(g) v))` is the Borel construction of Davis–Kirk,
Definition 4.6 (`(x, f) ∼ (xg, g⁻¹f)`), which is `PrincipalBundle.Associated P V`. That these
`s` are its sections is ours.
Not claimed here: a `k`-module structure on those sections.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §9.11,
unnumbered (p. 148).
Catalogue: qt-con-associated-vector-bundle-local-system-to-a-representation. -/
def equivariantSections [DiscreteTopology G] (P : PrincipalBundle.{u} G X)
    (ρ : Representation k G V) (U : Opens X) :
    Submodule k ({p : P.E // P.proj p ∈ U} → V) where
  carrier := {s | IsLocallyConstant s ∧ ∀ (g : G) (p : P.E) (hp : P.proj p ∈ U),
    s ⟨MulOpposite.op g • p, by rw [P.proj_smul]; exact hp⟩ = ρ g⁻¹ (s ⟨p, hp⟩)}
  add_mem' hs ht := And.intro (hs.1.comp₂ ht.1 (· + ·))
    fun g p hp => by simp only [Pi.add_apply, hs.2 g p hp, ht.2 g p hp, map_add]
  zero_mem' := And.intro (IsLocallyConstant.const 0) fun _ _ _ => by
    simp only [Pi.zero_apply, map_zero]
  smul_mem' c s hs := And.intro (hs.1.comp (c • ·)) fun g p hp => by
    simp only [Pi.smul_apply, hs.2 g p hp, map_smul]

/-- The presheaf of sections of `P ×_G V`, `U ↦ equivariantSections P ρ U`, with restriction.
As for `associatedSheaf`: for FG's `L_ρ = Lₘ ×_{PGLₘ} V`, `Lₘ` must be supplied as a principal
bundle for `PGLₘ` with the discrete topology. It can be given fibrewise over each point `p` of
`X_{PGLₘ,S}`, or over `S × X_{PGLₘ,S}` with `X` discrete, or as a `PGLₘ(F)`-local system on `S`
(`k = F = F_{PGLₘ,S}`). Not covered: a family locally constant along `S` only, with `X` in its
own topology. That would be a relative local system over `S × X`.
Not claimed: finite-dimensionality of `V`. Statements that need it add `[FiniteDimensional k V]`.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §9.11,
unnumbered (p. 148).
Catalogue: qt-con-associated-vector-bundle-local-system-to-a-representation. -/
def associatedPresheaf [DiscreteTopology G] (P : PrincipalBundle.{u} G X)
    (ρ : Representation k G V) : X.Presheaf (ModuleCat.{u} k) where
  obj U := ModuleCat.of k (P.equivariantSections ρ U.unop)
  map {U W} i := ModuleCat.ofHom <| (LinearMap.funLeft k V fun p : {p // P.proj p ∈ W.unop} =>
      (⟨p.1, i.unop.le p.2⟩ : {p // P.proj p ∈ U.unop})).restrict fun _s hs =>
    And.intro (hs.1.comp_continuous (continuous_subtype_val.subtype_mk _))
      fun g p hp => hs.2 g p (i.unop.le hp)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The local system `L_ρ = P ×_G V` associated to a `G`-local system `P` (a principal bundle for
the discrete group `G`) and a representation `ρ` of `G`: the sheafification of
`associatedPresheaf P ρ` (which is already a sheaf). The total space is the Borel construction
`PrincipalBundle.Associated P V`; for `V` discrete its continuous sections over `U` are these.
For `P` the universal `PGLₘ`-local system `Lₘ`, supplied as a principal bundle for `PGLₘ` with
the discrete topology (over `S × X_{PGLₘ,S}` with `X` discrete, or fibrewise over each point of
`X`), this is FG's `L_ρ = Lₘ ×_{PGLₘ} V`. Or, with `F = F_{PGLₘ,S}` the function field of `X`,
`G = PGLₘ(F)` discrete, base `S`, `k = F`: FG's `L_ρ` at the generic point of `X`.
FG's `ρ` is finite-dimensional. Here `V` is any module; statements that need finiteness, such as
that `L_ρ` is a local system, carry `[FiniteDimensional k V]`.
See more: Fock–Goncharov, Moduli spaces of local systems and higher Teichmüller theory, §9.11,
unnumbered (p. 148).
Catalogue: qt-con-associated-vector-bundle-local-system-to-a-representation. -/
def associatedSheaf [DiscreteTopology G] (P : PrincipalBundle.{u} G X)
    (ρ : Representation k G V) : X.Sheaf (ModuleCat.{u} k) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (P.associatedPresheaf ρ)

end PrincipalBundle
