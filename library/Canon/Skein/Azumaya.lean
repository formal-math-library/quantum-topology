import Canon.Skein.PITheory
import Canon.Skein.RingTheory
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maximal

open scoped TensorProduct

namespace Canon.Skein

/-- [FKL unicity §2.4, prose, eq. (2.6)-(2.7)] The canonical map
`Ψ : R ⊗_{Z(R)} Rᵒ → End_{Z(R)}(R)`, `Ψ(α ⊗ β)(γ) = αγβ` for `α, γ ∈ R`, `β ∈ Rᵒ`; `Rᵒ` is
`Mathlib`'s `Rᵐᵒᵖ` (`[FKL unicity §2.4, prose]`, see `Canon.Skein.RingTheory`'s treatment of the
opposite ring). This is exactly `Mathlib`'s `AlgHom.mulLeftRight`, specialised to the base ring
`Z(R) = Subring.center R`.
See more: fkl-unicity, §2.4, unnumbered (equations 2.6–2.7).
Catalogue: qt-con-multiplication-map-for-a-ring-and-its-opposite--skein-flat. -/
def azumayaMap (R : Type*) [Ring R] :
    R ⊗[Subring.center R] Rᵐᵒᵖ →ₐ[Subring.center R] Module.End (Subring.center R) R :=
  AlgHom.mulLeftRight (Subring.center R) R

/-- [FKL unicity §2.4, prose] `R` is an Azumaya algebra: `R` is a finitely generated projective
module over its centre `Z(R)` and the map `Ψ = azumayaMap R` is bijective. `R` is regarded as an
algebra over `Z(R)`, though `Z(R)` may itself contain a base field `k`, in which case `R` and
`Z(R)` can also be regarded as `k`-algebras; this generalises the notion of a central simple
algebra to the case where the centre need not be a field. `Mathlib`'s `IsAzumaya` already
packages exactly these conditions for the map `AlgHom.mulLeftRight`, i.e. `azumayaMap`, together
with faithfulness of the `Z(R)`-action, which is automatic here since the structure map
`Z(R) → R` is the inclusion.
See more: fkl-unicity, §2.4, unnumbered.
Catalogue: qt-def-azumaya-algebra--skein-flat. -/
def IsAzumayaAlgebra (R : Type*) [Ring R] : Prop :=
  IsAzumaya (Subring.center R) R

/-- [FKL unicity p. 8, prose, notation `mR`] For an ideal `m` of the centre `Z(R)`, the two-sided
ideal `mR` of `R` it generates: the pushout of `m` along the canonical inclusion `Z(R) ↪ R`, built
as the span (in the sense of two-sided ideals) of the image of `m`. Every ideal of the commutative
ring `Z(R)` is automatically two-sided, and so is every pushout of a two-sided ideal along a ring
homomorphism; both hold here as instances, with no further hypotheses.
See more: fkl-unicity, §2.4, unnumbered.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
abbrev centralIdealExtension {R : Type*} [Ring R] (m : Ideal (Subring.center R)) : Ideal R :=
  (TwoSidedIdeal.map (algebraMap (Subring.center R) R) m.toTwoSided).asIdeal

/-- [FKL unicity p. 8, prose, notation `R/mR`] The canonical `Z(R)/m`-algebra structure on the
quotient `R/mR`, for `m` an ideal of the centre `Z(R)`: induced from the inclusion `Z(R) ↪ R`
descending to the quotients, since `m` maps into `mR` under that inclusion.
See more: fkl-unicity, §2.4, unnumbered.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
@[instance_reducible]
noncomputable def centralQuotientAlgebra {R : Type*} [Ring R] (m : Ideal (Subring.center R)) :
    Algebra (Subring.center R ⧸ m) (R ⧸ centralIdealExtension m) :=
  Ideal.Quotient.algebraQuotientOfLEComap fun x hx => by
    simp only [Ideal.mem_comap, centralIdealExtension, TwoSidedIdeal.mem_asIdeal]
    exact TwoSidedIdeal.subset_span
      ⟨x, by simpa only [Ideal.coe_toTwoSided, SetLike.mem_coe] using hx, rfl⟩

/-- [FKL unicity p. 8, prose; following [31]] An Azumaya algebra `R` is of rank `n²` if for every
maximal ideal `m ⊂ Z(R)`, the quotient `R/mR` is a central simple algebra over the field `Z(R)/m`
of PI degree `n`. That `R/mR` is central simple is the cited fact
`fkl-unicity-prop-azumaya-quotient-central-simple`, used here only to make sense of `R/mR`'s PI
degree; the Prop below asks for that PI degree directly, via `IsPIDegree`.
See more: fkl-unicity, §2.4, unnumbered.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
def IsAzumayaOfRankN2 (R : Type*) [Ring R] (n : ℕ) : Prop :=
  IsAzumayaAlgebra R ∧ ∀ (m : Ideal (Subring.center R)) (hm : m.IsMaximal),
    letI := hm
    letI := centralQuotientAlgebra m
    letI := Ideal.Quotient.field m
    IsPIDegree (Subring.center R ⧸ m) (R ⧸ centralIdealExtension m) n

/-- [FKL unicity p. 8, prose] `R` is almost Azumaya if there is a nonzero central element
`c ∈ Z(R)` such that the localisation `R_c` (`centralLocalizationPowers c`) is an Azumaya algebra
of rank `n²`, for some integer `n > 0`. The source's `R_c` is the localisation at `S = {cᵏ}`,
which requires `0 ∉ S`; `centralLocalizationPowers` does not impose this, so it is asked here as
`0 ∉ Submonoid.powers c` (`c` not nilpotent, which implies `c ≠ 0`). Without it, a nonzero
nilpotent `c` would give the zero ring `R_c`, Azumaya of every rank.
See more: fkl-unicity, §2.4, unnumbered.
See more: fkl-unicity, §2.1, unnumbered (the localisation `S⁻¹R` at `S ∌ 0`, and `R_c`; p. 5).
See more: korinman-unicity-reduced-stated, §1, unnumbered.
Catalogue: qt-def-almost-azumaya-algebra--skein-flat. -/
def IsAlmostAzumaya (R : Type*) [Ring R] : Prop :=
  ∃ c : Subring.center R, (0 : Subring.center R) ∉ Submonoid.powers c ∧ ∃ n : ℕ, 0 < n ∧
    IsAzumayaOfRankN2 (centralLocalizationPowers c) n

/-- [Karuo–Korinman, Definition 2.17] A `k`-algebra `A` is almost Azumaya in Karuo–Korinman's
sense if (i) it is affine (finitely generated as a `k`-algebra), (ii) it is prime (`IsPrimeRing`,
nontrivial by convention, so the zero ring is excluded), and (iii) it is finitely generated as a
module over its centre `Z(A)`. The source states this for `k = ℂ`; here `k` is any field. This
is not FKL's `IsAlmostAzumaya`: FKL prove that these three conditions imply theirs, not
conversely.
See more: karuo-korinman-semi-weight, Definition 2.17.
See more: korinman-unicity-reduced-stated, §1, unnumbered (prose, p.2).
Catalogue: qt-def-azumaya-algebra-3--skein-flat. -/
def IsAffinePrimeFiniteOverCenter (k A : Type*) [Field k] [Ring A] [Algebra k A] : Prop :=
  Algebra.FiniteType k A ∧ IsPrimeRing A ∧ Module.Finite (Subring.center A) A

end Canon.Skein
