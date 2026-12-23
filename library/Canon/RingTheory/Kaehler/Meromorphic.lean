import Canon.RingTheory.LaurentSeries.Elementary
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open scoped LaurentSeries PowerSeries TensorProduct

namespace LaurentSeries

variable (F : Type*) [Field F]

/-- The module of meromorphic Kähler differentials
`Ω¹_{F((t))/F} = F((t)) ⊗_{F[[t]]} Ω¹_{F[[t]]/F}`, free of rank one over `F((t))` on `dt`; the
Laurent series `g` stands for `g · dt`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory,
§15.4, Definition 15.4.3, p. 279.
Catalogue: nt-def-the-module-of-meromorphic-k-hler-differentials-1-k-infty-t-k. -/
abbrev MeromorphicDifferential : Type _ := F⸨X⸩

/-- The derivation `d : F((t)) → Ω¹_{F((t))/F}`, `d(∑ aₙ tⁿ) = (∑ n aₙ tⁿ⁻¹) dt`: the extension to
the localisation `F((t)) = F[[t]][1/t]` of the universal continuous derivation of `F[[t]]`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory,
§15.4, Definition 15.4.3, p. 279.
Catalogue: nt-def-the-module-of-meromorphic-k-hler-differentials-1-k-infty-t-k. -/
def meromorphicD : F⸨X⸩ →ₗ[F] MeromorphicDifferential F :=
  LaurentSeries.derivative F

/-- The logarithmic differential `dt/t ∈ Ω¹_{F((t))/F}` (the Laurent series `t⁻¹`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory,
§15.4, Definition 15.4.3, p. 279.
Catalogue: nt-def-the-module-of-logarithmic-k-hler-differentials. -/
def dtOverT : MeromorphicDifferential F :=
  HahnSeries.single (-1 : ℤ) (1 : F)

/-- The module of logarithmic Kähler differentials `Ω⁺ = t⁻¹ · Ω¹_{F[[t]]/F} = F[[t]] · (dt/t)`,
as an `F[[t]]`-submodule of `Ω¹_{F((t))/F}`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory,
§15.4, Definition 15.4.3, p. 279.
Catalogue: nt-def-the-module-of-logarithmic-k-hler-differentials. -/
def logarithmicDifferentials : Submodule F⟦X⟧ (MeromorphicDifferential F) :=
  Submodule.span F⟦X⟧ {dtOverT F}

/-- The differential `d : F[[t]] → Ω⁺`, `d f = f' dt = (t f') · (dt/t)`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory,
§15.4, Definition 15.4.3, p. 279.
Catalogue: nt-def-the-module-of-logarithmic-k-hler-differentials. -/
def logD : F⟦X⟧ →+ logarithmicDifferentials F where
  toFun f := ⟨(PowerSeries.X * PowerSeries.derivative F f) • dtOverT F,
    Submodule.smul_mem _ _ (Submodule.subset_span (by simp only [Set.mem_singleton_iff]))⟩
  map_zero' := Subtype.ext (by simp only [map_zero, mul_zero, zero_smul, ZeroMemClass.coe_zero])
  map_add' f g := Subtype.ext (by simp only [map_add, mul_add, add_smul, AddMemClass.mk_add_mk])

end LaurentSeries

/-- A meromorphic connection on a finite-dimensional `F((t))`-vector space `V` (`F` of
characteristic `0`): a map `∇ : V → V ⊗_{F((t))} Ω¹_{F((t))/F}` with the Leibniz rule
`∇(λ v) = v ⊗ dλ + λ ∇(v)`. The Leibniz rule makes `∇` `F`-linear and `t`-adically continuous;
see the module docstring.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory,
§15.4, Definition 15.4.4, p. 280.
Catalogue: nt-def-meromorphic-connection. -/
structure MeromorphicConnection (F : Type*) [Field F] [CharZero F] (V : Type*) [AddCommGroup V]
    [Module F⸨X⸩ V] [FiniteDimensional F⸨X⸩ V] where
  /-- The map `∇ : V → V ⊗_{F((t))} Ω¹_{F((t))/F}`. -/
  toAddMonoidHom : V →+ V ⊗[F⸨X⸩] LaurentSeries.MeromorphicDifferential F
  /-- The Leibniz rule `∇(λ v) = v ⊗ dλ + λ ∇(v)`. -/
  leibniz (a : F⸨X⸩) (v : V) :
    toAddMonoidHom (a • v) = v ⊗ₜ LaurentSeries.meromorphicD F a + a • toAddMonoidHom v

namespace MeromorphicConnection

variable {F : Type*} [Field F] [CharZero F] {V : Type*} [AddCommGroup V] [Module F⸨X⸩ V]
  [FiniteDimensional F⸨X⸩ V]

/-- The horizontal (flat) vectors `V^{∇=0} = ker ∇` of a meromorphic connection. They form an
`F`-subspace because `∇` is `F`-linear.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §15.4, p. 285, prose.
Catalogue: nt-def-trivial-connection. -/
def horizontal (nabla : MeromorphicConnection F V) : AddSubgroup V :=
  nabla.toAddMonoidHom.ker

/-- A meromorphic connection `(V, ∇)` is trivial (flat) when `V` has an `F((t))`-basis of
horizontal vectors. This is equivalent to the source's condition that the natural map
`F((t)) ⊗_F V^{∇=0} → V` is an isomorphism, using Lemma 15.4.7 and `ker d = F` in
characteristic `0`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §15.4, p. 285, prose.
Catalogue: nt-def-trivial-connection. -/
def IsTrivial (nabla : MeromorphicConnection F V) : Prop :=
  ∃ (ι : Type) (b : Module.Basis ι F⸨X⸩ V), ∀ i, b i ∈ nabla.horizontal

end MeromorphicConnection

/-- A logarithmic connection on a finitely generated `F[[t]]`-module `M` (`F` of characteristic
`0`): a map `∇ : M → M ⊗_{F[[t]]} Ω⁺ = M · (dt/t)` with the Leibniz rule
`∇(λ m) = m ⊗ dλ + λ ∇(m)`. The Leibniz rule makes `∇` `F`-linear and `t`-adically continuous;
see the module docstring.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory,
§15.4, Definition 15.4.4, p. 279.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 87, prose (⸢Logarithmic connections⸣).
Catalogue: nt-def-logarithmic-connection. -/
structure LogarithmicConnection (F : Type*) [Field F] [CharZero F] (M : Type*) [AddCommGroup M]
    [Module F⟦X⟧ M] [Module.Finite F⟦X⟧ M] where
  /-- The map `∇ : M → M ⊗_{F[[t]]} Ω⁺`. -/
  toAddMonoidHom : M →+ M ⊗[F⟦X⟧] LaurentSeries.logarithmicDifferentials F
  /-- The Leibniz rule `∇(λ m) = m ⊗ dλ + λ ∇(m)`. -/
  leibniz (a : F⟦X⟧) (m : M) :
    toAddMonoidHom (a • m) = m ⊗ₜ LaurentSeries.logD F a + a • toAddMonoidHom m
