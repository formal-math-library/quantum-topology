/-
The generators of Lusztig's integral form inside the h-adic quantum group.
-/
import Canon.QuantumGroup.DividedPower
import Canon.QuantumGroup.Uh

/-!
# The generators of Lusztig's integral form in `U_h(𝔤)`

The quantum factorials are invertible in the ring of power series in `h`, so the divided powers of
the `E_i` and the `F_i` lie in the `h`-adic quantum group `U_h(𝔤)`, and with them the whole of
Lusztig's integral form, an algebra over the ring of Laurent polynomials in `v = e^{t h}` with
integer coefficients.

* `Published.QuantumGroup.hadicLusztigGenerators k C t`: its generators as a ring.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup PowerSeries

/-- The generators, as a ring, of Lusztig's integral form of the quantum group, inside the `h`-adic
quantum group `U_h(𝔤)` with the parameter `v = e^{t h}`:

* the divided powers `E_i^(n) = E_i ^ n / [n]_i!` and `F_i^(n) = F_i ^ n / [n]_i!`, where `[n]_i!`
  is the quantum factorial at `v_i = v ^ d_i`;
* the elements `K_i` and their inverses;
* the powers `v ^ m` of the parameter, `m` an integer, which with the integers span the ground ring
  `ℤ[v, v⁻¹]` of the integral form.

See more: habiro-le-unified-simple-lie p.54
Convention: the source names the first two families, as generators of an algebra over `ℤ[v, v⁻¹]`; the powers of `v` make them generators of a ring. It has `t = 1/2` and a simple Lie algebra; here `t` is any power series and the Cartan datum is arbitrary. -/
def hadicLusztigGenerators (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
    (t : k⟦X⟧) : Set (UhB k C t) :=
  {x | ∃ (i : I) (n : ℕ), x = dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) n} ∪
    {x | ∃ (i : I) (n : ℕ), x = dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) n} ∪
    {x | ∃ i : I, x = UhB.K k C t i ∨ x = ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)} ∪
    {x | ∃ m : ℤ, x = algebraMap k⟦X⟧ (UhB k C t) ((UhB.q k t ^ m : (k⟦X⟧)ˣ) : k⟦X⟧)}

end Published.QuantumGroup
