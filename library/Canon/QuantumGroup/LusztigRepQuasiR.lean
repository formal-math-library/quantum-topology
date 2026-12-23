/-
The quasi-R-matrix of two objects of `Rep_q(G)`, by the product formula over the positive roots.
-/
import Canon.QuantumGroup.LusztigRep
import Canon.QuantumGroup.WeightBraiding
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The quasi-R-matrix `Θ` on `V ⊗ W`

Let `G` be a connected reductive group with weight lattice `Λ`, `k` a commutative ring and `q` a
unit of `k`, and let `V`, `W` be objects of `Rep_q(G)` (`QuantumGroup.LusztigRep`).  A reduced
word `i₁ ⋯ i_N` of the longest element of the Weyl group lists the positive roots,
`β_r = s_{i₁} ⋯ s_{i_(r-1)} (α_{i_r})`, and Lusztig's braid operators make the divided powers of
their root vectors from those of the generators:
`E_r^(n) = T_{i₁} ⋯ T_{i_(r-1)} (E_{i_r}^(n))`, `F_r^(n) = T_{i₁} ⋯ T_{i_(r-1)} (F_{i_r}^(n))`.
With `q_r = q ^ d i_r` and `{n}_r = (q_r - q_r⁻¹) (q_r² - q_r⁻²) ⋯ (q_r^n - q_r^(-n))` the
quasi-R-matrix is the operator

`Θ = Θ_N ⋯ Θ_1`, `Θ_r = ∑_n (-1)^n q_r^(-n(n-1)/2) {n}_r F_r^(n) ⊗ E_r^(n)`

on `V ⊗ W`.

## Main definitions

* `QuantumGroup.curlyQFactorial v n`: the product `{n}_v = ∏_{a = 1}^{n} (v^a - v^(-a))`.
* `QuantumGroup.quasiRFormula`: the product formula in general weight-graded divided-power
  data in two algebras, an element of their tensor product.
* `QuantumGroup.LusztigRep.corootProj V μ`: the projection of `V` onto the sum of its graded
  pieces of the degrees with coroot coordinates `μ`.
* `QuantumGroup.LusztigRep.quasiR V W w`: the quasi-R-matrix on `V ⊗ W`, written along the
  reduced word `w`.
-/

universe u

open TensorProduct

noncomputable section

namespace QuantumGroup

section Formula

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {I : Type*}

/-- The product `{n}_v = (v - v⁻¹) (v² - v⁻²) ⋯ (v^n - v^(-n))` for a unit `v` of a commutative
ring; the empty product `{0}_v` is `1`.  No division by `v - v⁻¹` is made. -/
def curlyQFactorial (v : kˣ) (n : ℕ) : k :=
  ∏ a ∈ Finset.range n, (((v ^ (a + 1) : kˣ) : k) - (((v ^ (a + 1))⁻¹ : kˣ) : k))

/-- The product formula for the quasi-R-matrix, in general data: for two families of
weight-graded divided-power data, `e`, `f`, `P` in an algebra `A` and `e'`, `f'`, `P'` in an
algebra `B`, and a word `w = i₁ ⋯ i_N`, the element `Θ_N ⋯ Θ_1` of `A ⊗[k] B`, where

`Θ_r = ∑_n (-1)^n v_r^(-n(n-1)/2) {n}_{v_r} • F_r^(n) ⊗ E_r^(n)`,

`v_r = v i_r`, and `F_r^(n) = T_{i₁} ⋯ T_{i_(r-1)} (f i_r n)` in `A`,
`E_r^(n) = T_{i₁} ⋯ T_{i_(r-1)} (e' i_r n)` in `B` are the divided powers of the root vectors,
made by conjugation with the braid elements (`braidConj`).  The sums over `n` start at `n = 0`,
where the term is `1 ⊗ 1`, and the factor of the last letter of the word stands on the left.  A
sum with infinitely many non-zero terms is `0`; this does not happen for the data of modules of
finite rank. -/
def quasiRFormula (v : I → kˣ) (e f : I → ℕ → A) (P : (I → ℤ) → A) (e' f' : I → ℕ → B)
    (P' : (I → ℤ) → B) (w : List I) : A ⊗[k] B :=
  (List.ofFn fun r : Fin w.length =>
    ∑ᶠ n : ℕ, ((-1) ^ n * ((v (w.get r) ^ (-(n.choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (v (w.get r)) n) •
      (braidConj v e f P (w.take r) (f (w.get r) n) ⊗ₜ[k]
        braidConj v e' f' P' (w.take r) (e' (w.get r) n))).reverse.prod

end Formula

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- The projection of an object `V` of `Rep_q(G)` onto the sum of its graded pieces of the
degrees `x` with `⟨x, α_i^∨⟩ = μ i` for every index `i`, along the other graded pieces: the sum
of the projections onto these pieces.  When infinitely many of these pieces are not zero the
value is `0`; on a finitely generated object only finitely many graded pieces are not zero. -/
def corootProj (V : LusztigRep G k q) (μ : I → ℤ) : Module.End k V.V :=
  ∑ᶠ x ∈ {x : Λ | ∀ i, G.coroot i x = μ i}, V.proj x

open Classical in
/-- The **quasi-R-matrix `Θ` on `V ⊗ W`**, for two objects `V`, `W` of the category `Rep_q(G)`
of a connected reductive group `G` over a commutative ring `k` with a unit `q`, written along a
reduced word `w = i₁ ⋯ i_N` of the longest element of the Weyl group: the `k`-linear operator

`Θ = Θ_N ⋯ Θ_1`, `Θ_r = ∑_n (-1)^n q_r^(-n(n-1)/2) {n}_r F_r^(n) ⊗ E_r^(n)`

on `V ⊗ W`.  The word lists the positive roots, `β_r = s_{i₁} ⋯ s_{i_(r-1)} (α_{i_r})`, and
`Θ_r` is the factor of `β_r`: there `q_r = q ^ d i_r`, where `d i_r` is half the square length
of `β_r` for the form in which the short roots have square length `2`; the sum runs over
`n = 0, 1, …`; `{n}_r = (q_r - q_r⁻¹) (q_r² - q_r⁻²) ⋯ (q_r^n - q_r^(-n))`
(`curlyQFactorial`); and `F_r^(n)`, acting on `V`, and `E_r^(n)`, acting on `W`, are the
divided powers of the root vectors of `β_r`, which Lusztig's braid operators
`T_{i₁} ⋯ T_{i_(r-1)}` make from the divided powers `F_{i_r}^(n)`, `E_{i_r}^(n)` of the
generators (`braidConj`, with the braid operator `T''_{i,1}` of each index written with the
divided powers acting on the object and its projections `corootProj`).  The product formula
is `quasiRFormula`.  For a list `w` that is not a reduced word of the longest element the value
is `0`.  On finitely generated objects all the sums are finite; a sum with infinitely many
non-zero terms is read as `0`.

See more: ganev-jordan-safronov p.29
See more: ganev-jordan-safronov p.30
See more: ganev-jordan-safronov p.29
See more: ganev-jordan-safronov p.30
Convention: the operator is given for all objects of `Rep_q(G)`, where the source takes representations of finite rank that are flat over the ring: an infinite sum is read as `0`, and so is the value for a list that is not a reduced word of the longest element; the factors are multiplied as `Θ_N ⋯ Θ_1`, the factor of the first letter acting first; the root vectors are made with Lusztig's operators `T''_{i,1}`; the parameter `t` of the source is the unit `q`. -/
def quasiR (V W : LusztigRep G k q) (w : List I) : Module.End k (V.V ⊗[k] W.V) :=
  if G.cartan.IsLongestWord w then
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V.V) (N := W.V)
      (quasiRFormula (fun i => q ^ G.cartan.d i)
        (fun i n => V.ρ (RestrictedUq.E G.latticeDatum k q i n))
        (fun i n => V.ρ (RestrictedUq.F G.latticeDatum k q i n)) V.corootProj
        (fun i n => W.ρ (RestrictedUq.E G.latticeDatum k q i n))
        (fun i n => W.ρ (RestrictedUq.F G.latticeDatum k q i n)) W.corootProj w)
  else 0

end LusztigRep

end QuantumGroup

end
