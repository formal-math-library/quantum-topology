/-
Change of the ground field of a quantum group, and its comparison with the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.UhIntegral.FieldChange

/-!
# Comparison maps between quantum groups

A homomorphism of fields that carries the parameter `q` to `q'` carries the relations of the quantum
group at `q` to those at `q'`. Over the field of formal Laurent series in `h`, at `v = e^{h/2}`, the
relations also hold in the `h`-adic quantum group `U_h(𝔤)` once `h` is inverted.

## Main definitions

* `Published3.changeGroundField`: the homomorphism of quantum groups given by a homomorphism of
  fields.
* `Published3.laurentComparison`: the homomorphism from the quantum group over the field of Laurent
  series to the `h`-adic quantum group with `h` inverted.
-/

noncomputable section

namespace Published3

open _root_.QuantumGroup PowerSeries TensorProduct

variable {I : Type*}

/-- Change of the ground field of the quantum group `U_q(𝔤)`. A homomorphism of fields `σ : k → k'`
with `σ q = q'` induces a ring homomorphism from the quantum group over `k` at `q` to the quantum
group over `k'` at `q'`. It sends `E_i`, `F_i` and `K_μ` to the generators with the same names, and
is semilinear: `c x` goes to `σ c` times the image of `x`.

See more: standard textbooks -/
def changeGroundField {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k k' : Type*} [Field k]
    [Field k'] (σ : k →+* k') {q : kˣ} {q' : k'ˣ} (hq : Units.map (σ : k →* k') q = q')
    (R : LatticeDatum C Λ) : Uq k q R →+* Uq k' q' R :=
  Uq.fieldChange σ q q' R hq

/-- The comparison of the two kinds of quantum groups over formal series in `h`. The source is the
quantum group `U_v(𝔤)` over the field of fractions of `k⟦h⟧`, the field of Laurent series, at
`v = e^{t h}`. The target is the `h`-adic quantum group `U_h(𝔤)` with `h` inverted. The homomorphism
of algebras sends `E_i`, `F_i` and `K_γ` to the elements of `U_h(𝔤)` with the same names, where `γ`
is in the root lattice and `K_γ = e^{t h H_γ}`.

See more: habiro-le-unified-simple-lie p.37
Convention: `t` is a power series with nonzero constant term, which is `1 / 2` in the source; there the image is called `U_q`, over the subfield `ℂ(v)`. -/
def laurentComparison (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)
    (ht : constantCoeff t ≠ 0) :
    Uq (FractionRing k⟦X⟧) (UhB.qFrac k t) (RootDatum.rootLattice C) →ₐ[FractionRing k⟦X⟧]
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t :=
  UhB.ofUq k C t ht

end Published3

end
