/-
The star structures of a quantum group and of Lusztig's integral form.
-/
import Canon.Lemmas.Links3.QuantumGroup.StarStructure

/-!
# The star structure of a quantum group

At a parameter `q` on the unit circle the quantum group `U` over the complex numbers has an
antilinear anti-involution that exchanges the generators `E_i` and `F_i` and inverts the `K_μ`. The
generic quantum group over `ℚ(q)` has the same anti-involution, antilinear for the involution of
`ℚ(q)` with `q ↦ q⁻¹`; it maps Lusztig's integral form to itself.

## Main definitions

* `Published3.QuantumGroup.starStructure`: the star structure of a quantum group.
* `Published3.QuantumGroup.lusztigStarStructure`: its restriction to Lusztig's integral form.
* `Published3.QuantumGroup.specialisedStarStructure`: the star structure of the specialisation of
  the integral form at a parameter on the unit circle.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The **star structure** of the quantum group `U` over a field `k` with an involution `c ↦ c̄`
such that `q̄ = q⁻¹`: the antilinear anti-involution `x ↦ x*` of `U` with `E_i* = F_i` and
`K_μ* = K_(-μ)`. So `x** = x`, `(x + y)* = x* + y*`, `(x y)* = y* x*` and `(c x)* = c̄ x*`, and
these properties determine it. For the complex numbers and the complex conjugation the condition on
`q` says that `q` lies on the unit circle.

See more: standard textbooks
Convention: any field with an involution `σ`, written `c ↦ c̄` above; the case of `ℚ(q)` with `q ↦ q⁻¹` is included. -/
@[reducible] def starStructure {k : Type*} [Field k] {q : kˣ} (σ : k →+* k)
    (hσ : ∀ c, σ (σ c) = c) (hq : Units.map (σ : k →* k) q = q⁻¹) : StarRing (Uq k q R) :=
  have h : ∃! s : StarRing (Uq k q R), (∀ c x, s.star (c • x) = σ c • s.star x) ∧
      (∀ i, s.star (Uq.E k q R i) = Uq.F k q R i) ∧
      ∀ μ, s.star (Uq.K k q R μ) = Uq.K k q R (-μ) :=
    StarStructure.existsUnique_starRing R σ hq hσ
  h.choose

/-- The star structure of **Lusztig's integral form** over `ℤ[q, q⁻¹]`: the restriction of the star
structure of the generic quantum group over `ℚ(q)`, which is antilinear for the involution of `ℚ(q)`
with `q ↦ q⁻¹`. It exchanges the divided powers `E_i^(n)` and `F_i^(n)` and sends `K_μ` to `K_(-μ)`.

See more: standard textbooks -/
@[reducible] def lusztigStarStructure : StarRing (Uq.lusztigForm ℤ ℚ R) :=
  have h : ∃! s : StarRing (Uq.lusztigForm ℤ ℚ R), ∀ x,
      ((s.star x : Uq.lusztigForm ℤ ℚ R) : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
        (starStructure R ratFuncBar ratFuncBar_ratFuncBar StarStructure.units_map_ratFuncBar).star x :=
    StarStructure.existsUnique_integral_starRing R _ (StarStructure.existsUnique_starRing R ratFuncBar
      StarStructure.units_map_ratFuncBar ratFuncBar_ratFuncBar).choose_spec.1
  h.choose

/-- The star structure of the **specialisation** of Lusztig's integral form at a parameter `ζ` on
the unit circle: the antilinear anti-involution `x ↦ x*` with `E_i^(n)* = F_i^(n)` and
`K_μ* = K_(-μ)`. It is determined by these properties.

See more: standard textbooks
Convention: any commutative ring with an involution `σ` such that `σ ζ = ζ⁻¹`; for the complex numbers and the complex conjugation this says that `ζ` lies on the unit circle. -/
@[reducible] def specialisedStarStructure {B : Type*} [CommRing B] {ζ : Bˣ} (σ : B →+* B)
    (hσ : ∀ b, σ (σ b) = b) (hζ : Units.map (σ : B →* B) ζ = ζ⁻¹) : StarRing (RestrictedUq R B ζ) :=
  have h : ∃! s : StarRing (RestrictedUq R B ζ), (∀ b x, s.star (b • x) = σ b • s.star x) ∧
      (∀ i n, s.star (RestrictedUq.E R B ζ i n) = RestrictedUq.F R B ζ i n) ∧
      ∀ μ, s.star (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ (-μ) :=
    StarStructure.existsUnique_specialisation_starRing R ζ σ hζ hσ
  h.choose

end Published3.QuantumGroup

end
