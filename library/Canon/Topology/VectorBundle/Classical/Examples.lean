import Canon.Topology.CWComplex.Classical.Basic
import Canon.Topology.VectorBundle.Classical.Basic
import Canon.Topology.VectorBundle.Constructions
import Mathlib.Analysis.Complex.Circle

open Bundle Topology ComplexConjugate Projectivization
open scoped LinearAlgebra.Projectivization InnerProductSpace

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

namespace Projectivization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The tangent space of the projective space `ℙ ℝ V` at a line `L`, as `Hom(L, L⊥)`: the
endomorphisms `f` of `V` with values in `L⊥` that vanish on `L⊥` (so `f` is determined by
`f|_L : L → L⊥`).
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Miller, Lectures on Algebraic Topology (2021), Example 54.7.
Catalogue: ht-def-tangent-bundle-of-rp. -/
def tangentSpace (L : ℙ ℝ V) : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {f | ∀ w, f w ∈ L.submoduleᗮ ∧ (w ∈ L.submoduleᗮ → f w = 0)}
  add_mem' {f g} hf hg w :=
    ⟨by simpa only [LinearMap.add_apply] using add_mem (hf w).1 (hg w).1,
      fun hw => by simp only [LinearMap.add_apply, (hf w).2 hw, (hg w).2 hw, add_zero]⟩
  zero_mem' w := ⟨by simp only [LinearMap.zero_apply, zero_mem],
    fun _ => by simp only [LinearMap.zero_apply]⟩
  smul_mem' c f hf w :=
    ⟨by simpa only [LinearMap.smul_apply] using Submodule.smul_mem _ c (hf w).1,
      fun hw => by simp only [LinearMap.smul_apply, (hf w).2 hw, smul_zero]⟩

end Projectivization

namespace Bundle

/-- The fibre of the Möbius bundle over `z ∈ S¹ ⊂ ℂ`: the real line `{w ∈ ℂ | w = z w̄}` fixed by
the reflection `w ↦ z w̄`, spanned by either square root of `z`. Hatcher's quotient
`I × ℝ/(0, t) ∼ (1, −t)` is carried onto this family by `(s, t) ↦ (e^{2πis}, t e^{πis})`.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Example 2.1.2.
Catalogue: ht-def-m-bius-bundle. -/
def mobiusLine (z : Circle) : Submodule ℝ ℂ where
  carrier := {w | w = z * conj w}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    rw [mul_add, ← ha, ← hb]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]
  smul_mem' c w hw := by
    simp only [Set.mem_ofPred_eq, Complex.real_smul, map_mul, Complex.conj_ofReal] at hw ⊢
    rw [mul_left_comm, ← hw]

/-- The *Möbius bundle* over `S¹` (`Circle`): the line subbundle of `S¹ × ℂ = S¹ × ℝ²` with fibre
`mobiusLine z` over `z`, total space `{(z, w) | w = z w̄}` (an open Möbius band) as a subspace.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Example 2.1.2; Cohen,
Bundles, Manifolds, and Homotopy.
Original citation: Hatcher, Vector Bundles and K-Theory, p. 1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Example 2.1.2; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-m-bius-bundle, ht-con-m-bius-bundle. -/
abbrev Mobius : Circle → Type := VectorSubbundle.Fiber (E := Trivial Circle ℂ) ℂ mobiusLine

/-- The tangent space `x⊥ ⊂ ℝⁿ⁺¹` of `Sⁿ` at `x`, the fibre of `TSⁿ`.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Miller, Lectures on Algebraic Topology (2021), Example 54.6; Freed, Bordism: old and new.
Catalogue: ht-def-tangent-bundle. -/
noncomputable def sphereTangentSpace (n : ℕ) (x : 𝕊 n) : Submodule ℝ (𝔼 (n + 1)) :=
  (ℝ ∙ (x : 𝔼 (n + 1)))ᗮ

/-- The *tangent bundle* `TSⁿ` of the unit sphere `Sⁿ ⊂ ℝⁿ⁺¹`: total space
`{(x, v) ∈ Sⁿ × ℝⁿ⁺¹ | x ⊥ v}` with the subspace topology, `p(x, v) = x`, model fibre `ℝⁿ`. For
`n = 0` it is the zero bundle over the two points `S⁰ = {±1}`.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Miller, Lectures on Algebraic Topology (2021), Example 54.6; Freed, Bordism: old and new.
Catalogue: ht-def-tangent-bundle. -/
abbrev SphereTangent (n : ℕ) : 𝕊 n → Type :=
  VectorSubbundle.Fiber (E := Trivial (𝕊 n) (𝔼 (n + 1))) (𝔼 (n + 1)) (sphereTangentSpace n)

/-- The normal line `ℝx ⊂ ℝⁿ⁺¹` of `Sⁿ` at `x`, the fibre of `NSⁿ`.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Example 4.15(1); Freed,
Bordism: old and new, (5.10).
Catalogue: ht-def-normal-bundle. -/
noncomputable def sphereNormalSpace (n : ℕ) (x : 𝕊 n) : Submodule ℝ (𝔼 (n + 1)) :=
  ℝ ∙ (x : 𝔼 (n + 1))

/-- The *normal bundle* `NSⁿ` of `Sⁿ` in `ℝⁿ⁺¹`: total space `{(x, tx) | x ∈ Sⁿ, t ∈ ℝ}` with the
subspace topology of `Sⁿ × ℝⁿ⁺¹`, `p(x, v) = x`, model fibre `ℝ`.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Example 4.15(1); Freed,
Bordism: old and new, (5.10).
Catalogue: ht-def-normal-bundle. -/
abbrev SphereNormal (n : ℕ) : 𝕊 n → Type :=
  VectorSubbundle.Fiber (E := Trivial (𝕊 n) (𝔼 (n + 1))) (𝔼 (n + 1)) (sphereNormalSpace n)

/-- The family of `TRPⁿ` over `Pⁿ = ℙ ℝ ℝⁿ⁺¹`: the fibre over `L` is
`tangentSpace L = Hom(L, L⊥)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Miller, Lectures on Algebraic Topology (2021), Example 54.7.
Catalogue: ht-def-tangent-bundle-of-rp. -/
abbrev ProjectiveTangent (n : ℕ) (L : ℙ ℝ (𝔼 (n + 1))) : Type := tangentSpace L

/-- The fibre `Hom(L, L⊥)` of `TRPⁿ` carries its canonical topology as a finite-dimensional real
vector space (the module topology), so that `FiberBundle (𝔼 n) (ProjectiveTangent n)` and
`VectorBundle ℝ (𝔼 n) (ProjectiveTangent n)` can be stated.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Miller, Lectures on Algebraic Topology, Example 54.7.
Catalogue: ht-def-tangent-bundle-of-rp. -/
noncomputable instance ProjectiveTangent.topologicalSpace (n : ℕ) (L : ℙ ℝ (𝔼 (n + 1))) :
    TopologicalSpace (ProjectiveTangent n L) :=
  moduleTopology ℝ _

/-- The quotient map `TSⁿ → TRPⁿ`, `(x, v) ↦ ([x], w ↦ ⟪x, w⟫ v)` (with `v` replaced by its
part `v − ⟪x, v⟫ x ⊥ x`, equal to `v` on `TSⁿ`); it identifies `(x, v)` with `(−x, −v)` and
nothing else.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Miller, Lectures on Algebraic Topology (2021), Example 54.7.
Catalogue: ht-def-tangent-bundle-of-rp. -/
noncomputable def sphereTangentToProjective (n : ℕ) (p : TotalSpace (𝔼 n) (SphereTangent n)) :
    TotalSpace (𝔼 n) (ProjectiveTangent n) :=
  ⟨mk ℝ (p.proj : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere p.proj),
    ⟨(innerₛₗ ℝ (p.proj : 𝔼 (n + 1))).smulRight ((VectorSubbundle.inclusion p).2 -
      ⟪(p.proj : 𝔼 (n + 1)), (VectorSubbundle.inclusion p).2⟫_ℝ • (p.proj : 𝔼 (n + 1))), fun w => by
      simp only [submodule_mk, LinearMap.smulRight_apply, innerₛₗ_apply_apply]
      refine ⟨Submodule.smul_mem _ _ (by
        simp only [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          inner_smul_right, inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere,
          RCLike.ofReal_real_eq_id, id_eq, one_pow, mul_one, sub_self]), fun hw => by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, zero_smul]⟩⟩⟩

/-- The *tangent bundle* `TRPⁿ` of `RPⁿ`: its total space carries the quotient topology of `TSⁿ`
under `(x, v) ∼ (−x, −v)`, coinduced by `sphereTangentToProjective`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Miller, Lectures on Algebraic Topology (2021), Example 54.7.
Catalogue: ht-def-tangent-bundle-of-rp. -/
noncomputable instance ProjectiveTangent.TotalSpace.topologicalSpace (n : ℕ) :
    TopologicalSpace (TotalSpace (𝔼 n) (ProjectiveTangent n)) :=
  TopologicalSpace.coinduced (sphereTangentToProjective n) inferInstance

end Bundle

/-- *Infinite real projective space* `RP∞`: the lines through `0` in `ℝ^∞`, i.e. the union of the
`RPⁿ ⊂ RPⁿ⁺¹`, with the direct-limit topology (`RealProjectiveInfinity.instTopologicalSpace`).
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, Ch. 36, Definition before Lemma 36.5; Lemma 36.5(1).
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Example 4.11.
See more: Friedl, Algebraic Topology I–VI, §36.3, Definition and Lemma 36.5.
Catalogue: ht-def-infinite-real-projective-space. -/
def RealProjectiveInfinity : Type := ℙ ℝ RealInfinity

namespace RealProjectiveInfinity

/-- The quotient map `ℝᵏ ∖ 0 → RPᵏ⁻¹ ⊂ RP∞`, `v ↦ [v]`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, Ch. 36, Definition before Lemma 36.5; Lemma 36.5(1).
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5, Example 4.11; Gallier,
Notes on Convex Sets, Polytopes, Polyhedra, arXiv:0805.0292, Definition 5.1, special case.
See more: Friedl, Algebraic Topology I–VI, §36.3, Definition and Lemma 36.5.
Catalogue: ht-def-infinite-real-projective-space. -/
noncomputable def mkStage (k : ℕ) (v : {v : RealInfinity // v ∈ RealInfinity.stage k ∧ v ≠ 0}) :
    RealProjectiveInfinity :=
  mk ℝ v.1 v.2.2

/-- The stage `RPᵏ⁻¹ ⊂ RP∞`: the lines spanned by vectors of `ℝᵏ` (empty for `k = 0`).
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, Ch. 36, Definition before Lemma 36.5; Lemma 36.5(1).
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Example 4.11.
See more: Friedl, Algebraic Topology I–VI, §36.3, Definition and Lemma 36.5.
Catalogue: ht-def-infinite-real-projective-space. -/
def stage (k : ℕ) : Set RealProjectiveInfinity := Set.range (mkStage k)

/-- The topology of `RPᵏ⁻¹`: the quotient topology of `ℝᵏ ∖ 0` (Euclidean topology) under `mkStage`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, Ch. 36, Definition before Lemma 36.5; Lemma 36.5(1).
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5, Example 4.11; Gallier,
Notes on Convex Sets, Polytopes, Polyhedra, arXiv:0805.0292, Definition 5.1, special case.
See more: Friedl, Algebraic Topology I–VI, §36.3, Definition and Lemma 36.5.
Catalogue: ht-def-infinite-real-projective-space. -/
@[instance_reducible]
noncomputable def stageTopology (k : ℕ) : TopologicalSpace (stage k) :=
  TopologicalSpace.coinduced (Set.rangeFactorization (mkStage k))
    (TopologicalSpace.induced (fun v => ⇑(v.1 : RealInfinity)) inferInstance)

/-- The topology of `RP∞`: a set is open iff it meets every `RPᵏ` in an open set.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, Ch. 36, Definition before Lemma 36.5; Lemma 36.5(1).
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Example 4.11.
See more: Friedl, Algebraic Topology I–VI, §36.3, Definition and Lemma 36.5.
Catalogue: ht-def-infinite-real-projective-space. -/
noncomputable instance : TopologicalSpace RealProjectiveInfinity :=
  directLimitTopology stage stageTopology

/-- The *canonical line bundle* over `RP∞`: the fibre over a line `x ⊂ ℝ^∞` is `x` itself.
This abbrev is the fibre family only: the direct-limit topology of the total space is carried by
`Tautological.TotalSpace.topologicalSpace`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, Ch. 36, Definition before Lemma 36.5; Lemma 36.5(1).
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
abbrev Tautological (x : RealProjectiveInfinity) : Type :=
  Projectivization.Tautological ℝ RealInfinity x

/-- The fibre of the canonical line bundle over `x` is an additive group (that of the line
`x ⊂ ℝ^∞`), declared on the family over the synonym `RealProjectiveInfinity` so that the family
instance `∀ x, AddCommGroup (Tautological x)` needed by `VectorBundle`, `VectorBundleIso` and the
Whitney sum is found.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, Ch. 36, Definition before Lemma 36.5; Lemma 36.5(1).
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
noncomputable instance Tautological.instAddCommGroup (x : RealProjectiveInfinity) :
    AddCommGroup (Tautological x) :=
  inferInstanceAs (AddCommGroup (Projectivization.Tautological ℝ RealInfinity x))

/-- The fibre of the canonical line bundle over `x` is a real vector space (the line `x ⊂ ℝ^∞`),
declared on the family over the synonym `RealProjectiveInfinity` (see `instAddCommGroup`). It is
the fibrewise linear structure only: the real vector space structure on each fibre that the
definition of a vector bundle asks (p.6) and that is usually left implicit.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1; Bauer,
Characteristic classes in topology, geometry, and algebra; Nicolaescu, Lectures on the Geometry of
Manifolds, Example 2.1.35.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Example 2.1.35.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
noncomputable instance Tautological.instModule (x : RealProjectiveInfinity) :
    Module ℝ (Tautological x) :=
  inferInstanceAs (Module ℝ (Projectivization.Tautological ℝ RealInfinity x))

/-- The canonical line bundle of `RPᵏ⁻¹`, the part of `E(γ¹)` over the stage `RPᵏ⁻¹`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, Ch. 36, Definition before Lemma 36.5; Lemma 36.5(1).
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
def Tautological.stage (k : ℕ) : Set (TotalSpace ℝ Tautological) :=
  {p | p.proj ∈ RealProjectiveInfinity.stage k}

/-- The topology of `E(γ¹) ⊂ RPᵏ⁻¹ × ℝᵏ`, induced by `(x, v) ↦ (x, v)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, Ch. 36, Definition before Lemma 36.5; Lemma 36.5(1).
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
@[instance_reducible]
noncomputable def Tautological.stageTopology (k : ℕ) : TopologicalSpace (Tautological.stage k) :=
  TopologicalSpace.induced
    (fun p => ((⟨p.1.proj, p.2⟩ : RealProjectiveInfinity.stage k), ⇑(p.1.snd : RealInfinity)))
    (@instTopologicalSpaceProd _ _ (RealProjectiveInfinity.stageTopology k) inferInstance)

/-- The total space of the tautological line bundle over `RP∞` carries the direct-limit topology
of the canonical line bundles over the `RPᵏ⁻¹`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Friedl, Algebraic topology I - VI, Ch. 36, Definition before Lemma 36.5; Lemma 36.5(1).
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
noncomputable instance Tautological.TotalSpace.topologicalSpace :
    TopologicalSpace (TotalSpace ℝ Tautological) :=
  directLimitTopology Tautological.stage Tautological.stageTopology

end RealProjectiveInfinity
