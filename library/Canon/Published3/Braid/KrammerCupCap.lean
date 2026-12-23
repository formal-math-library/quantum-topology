import Canon.LawrenceKrammer.Basic

/-!
# The cup–cap operators on the Lawrence–Krammer module

The Lawrence–Krammer representation of the braid group extends to the Birman–Murakami–Wenzl
algebra. The generator of that algebra which is drawn as a cup over a cap on the strands `i` and
`i + 1` then acts on the Lawrence–Krammer module by an operator of rank one.

## Main definitions

* `Published3.krammerCupCap q t n i`: the matrix of this operator.
-/

namespace Published3

/-- The **cup–cap operator** `E i` on the Lawrence–Krammer module of the braid group on `n`
strands, for two units `q` and `t` of a commutative ring in which `1 - q` is invertible: the
matrix `E i = (1 - q)⁻¹ (σ i - q (σ i)⁻¹) - 1`, where `σ i` stands for the matrix of the Artin
generator in the representation `LawrenceKrammer.rep q t n`.

For `q = -κ⁻²` with a unit `κ`, put `m = κ + κ⁻¹ = κ (1 - q)` and `G i = κ (σ i)`. The equation
then says `G i + (G i)⁻¹ = m (1 + E i)`, which is the relation between the generators `G i` and
`E i` of the Birman–Murakami–Wenzl algebra.

See more: zinno-krammer-representation p.4; zinno-krammer-representation p.14
Convention: indices start at 0; the module is that of `LawrenceKrammer.rep`, the source's with the strands counted from the other end and `-t` for `t`; the unit `q` need not be of the form `-κ⁻²`. -/
noncomputable def krammerCupCap {R : Type*} [CommRing R] (q t : Rˣ) [Invertible (1 - (q : R))]
    (n : ℕ) (i : Fin (n - 1)) :
    Matrix {p : Fin n × Fin n // p.1 < p.2} {p : Fin n × Fin n // p.1 < p.2} R :=
  ⅟(1 - (q : R)) • ((LawrenceKrammer.rep q t n (Braid.BraidGroup.σ i)).val -
    (q : R) • (LawrenceKrammer.rep q t n (Braid.BraidGroup.σ i)⁻¹).val) - 1

end Published3
