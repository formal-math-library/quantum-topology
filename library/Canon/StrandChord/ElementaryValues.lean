/-
The elements `x⁺`, `x⁻`, `u`, `v` of the completed algebra of chord diagrams on `n` strands.
-/
import Canon.StrandChord.KZAssociator
import Canon.StrandChord.Omega

/-!
# The elements `x⁺_{k,n}`, `x⁻_{k,n}`, `u_{k,n}` and `v_{k,n}`

On `n` strands and for two neighbouring strands, the `k`-th and the next one, four elements of
the completed algebra of chord diagrams with complex coefficients are built from the
Knizhnik–Zamolodchikov series `φ(A, B)`, the chord `Ω_{k,k+1}` joining the two strands and the
sums of the chords from the strands on the left of them to each of the two.  They are the values
that the invariant of Le, Murakami and Ohtsuki gives to the elementary tangle diagrams: two
crossings, a cup and a cap.

## Main definitions

* `StrandChord.vElement k`: the element `v_{k,n} = φ(S_k / c, Ω_{k,k+1} / c)`, with `c = 2 π i`
  and `S_k` the sum of the chords `Ω_{i,k}` over the strands `i` on the left of the `k`-th one.
* `StrandChord.uElement k`: the element `u_{k,n}`, the inverse of `v_{k,n}`.
* `StrandChord.xPlus k`, `StrandChord.xMinus k`: the elements
  `x^±_{k,n} = u_{k,n} · exp(± Ω_{k,k+1} / 2) · φ(S'_k / c, Ω_{k,k+1} / c)`, with `S'_k` the sum of
  the chords `Ω_{i,k+1}` over the same strands `i`.

The strands are numbered from `0`; there are `m + 1` of them and `k : Fin m` stands for the pair
of the strands `k.castSucc` and `k.succ`.
-/

namespace StrandChord

open LinesAlgebra CompletedChordAlgebra

/-- The value `φ(a, b)` of a formal power series `φ(A, B)` in two noncommuting variables, with
complex coefficients, at two elements `a` and `b` of degree one of the algebra of chord diagrams
on the strands `ι`: the term of degree `d` of `φ` becomes an element of degree `d`, and the
values form an element of the completed algebra. -/
noncomputable def evalPair {ι : Type*} [DecidableEq ι] (a b : ChordAlgebra.degreePart ℂ ι 1) :
    GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)) →ₐ[ℂ] CompletedChordAlgebra ℂ ι :=
  GradedCompletion.map (FreeAlgebra.lift ℂ ![(a : ChordAlgebra ℂ ι), (b : ChordAlgebra ℂ ι)])
    (FreeAlgebra.lift_mem_of_mem_gradedPart fun x => by
      fin_cases x
      · exact a.2
      · exact b.2)

/-- The chord `Ω_{i,j}` divided by `2 π i`, as an element of degree one of the algebra of chord
diagrams on `n` strands. -/
noncomputable def scaledChord {n : ℕ} (i j : Fin n) : ChordAlgebra.degreePart ℂ (Fin n) 1 :=
  ⟨(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • omega ℂ i j,
    Submodule.smul_mem _ _ (ChordAlgebra.of_chord_mem_degreePart ℂ i j)⟩

/-- The sum of the chords `Ω_{i,j}` over the strands `i` on the left of the strand `k`, divided
by `2 π i`, as an element of degree one of the algebra of chord diagrams on `n` strands. For
`j = k` it is `S_k / (2 π i)`, and for `j` the strand after `k` it is `S'_k / (2 π i)`. -/
noncomputable def leftChords {n : ℕ} (k j : Fin n) : ChordAlgebra.degreePart ℂ (Fin n) 1 :=
  ∑ i ∈ Finset.univ.filter (· < k), scaledChord i j

variable {m : ℕ}

/-- The element **`v_{k,n}`** of the completed algebra of chord diagrams on `n` strands with
complex coefficients: `v_{k,n} = φ(S_k / c, Ω_{k,k+1} / c)`, where `φ(A, B)` is the
Knizhnik–Zamolodchikov series, `c = 2 π i`, `Ω_{k,k+1}` is the chord joining the `k`-th strand
and the next one, and `S_k` is the sum of the chords `Ω_{i,k}` joining the strands `i` on the
left of the `k`-th strand to it.

See more: le-murakami-ohtsuki p.7
See more: le-murakami-ohtsuki p.8
See more: le-murakami-ohtsuki p.8
Convention: the strands are numbered from `0` and there are `n = m + 1` of them; `k : Fin m` stands for the source's pair of strands `k, k + 1`, which are `k.castSucc` and `k.succ`, so the source's `k = 1` is `0` and `S_k` is the sum over the strands `i < k.castSucc`, empty for the first pair. -/
noncomputable def vElement (k : Fin m) : CompletedChordAlgebra ℂ (Fin (m + 1)) :=
  evalPair (leftChords k.castSucc k.castSucc) (scaledChord k.castSucc k.succ) KZ.phi

/-- The element **`u_{k,n}`** of the completed algebra of chord diagrams on `n` strands with
complex coefficients: `u_{k,n} = φ⁻¹(S_k / c, Ω_{k,k+1} / c)`, the inverse for the product of
the element `v_{k,n} = φ(S_k / c, Ω_{k,k+1} / c)`.

See more: le-murakami-ohtsuki p.7
See more: le-murakami-ohtsuki p.8
See more: le-murakami-ohtsuki p.8
Convention: the strands are numbered from `0` and `k : Fin m` stands for the pair of strands `k.castSucc`, `k.succ` among `m + 1`, as for `vElement`; the inverse is `Ring.inverse`, which is the two-sided inverse here since `v_{k,n}` has the term `1` in degree zero and is invertible. -/
noncomputable def uElement (k : Fin m) : CompletedChordAlgebra ℂ (Fin (m + 1)) :=
  Ring.inverse (vElement k)

/-- The element **`x⁺_{k,n}`** of the completed algebra of chord diagrams on `n` strands with
complex coefficients:
`x⁺_{k,n} = φ⁻¹(S_k / c, Ω_{k,k+1} / c) · exp(Ω_{k,k+1} / 2) · φ(S'_k / c, Ω_{k,k+1} / c)`,
where `φ(A, B)` is the Knizhnik–Zamolodchikov series, `c = 2 π i`, `Ω_{k,k+1}` is the chord
joining the `k`-th strand and the next one, and `S_k`, `S'_k` are the sums of the chords from
the strands on the left of the `k`-th strand to the `k`-th strand and to the next one. The
first factor is `u_{k,n}` and the second is the element `R` of the two strands.

See more: le-murakami-ohtsuki p.7
See more: le-murakami-ohtsuki p.8
See more: le-murakami-ohtsuki p.7
Convention: the strands are numbered from `0` and `k : Fin m` stands for the pair of strands `k.castSucc`, `k.succ` among `m + 1`, as for `vElement`; in a product the first factor is the upper diagram. -/
noncomputable def xPlus (k : Fin m) : CompletedChordAlgebra ℂ (Fin (m + 1)) :=
  uElement k * (rMatrix ℂ k.castSucc k.succ).val *
    evalPair (leftChords k.castSucc k.succ) (scaledChord k.castSucc k.succ) KZ.phi

/-- The element **`x⁻_{k,n}`** of the completed algebra of chord diagrams on `n` strands with
complex coefficients:
`x⁻_{k,n} = φ⁻¹(S_k / c, Ω_{k,k+1} / c) · exp(-Ω_{k,k+1} / 2) · φ(S'_k / c, Ω_{k,k+1} / c)`,
the element `x⁺_{k,n}` with the exponential replaced by its inverse.

See more: le-murakami-ohtsuki p.7
See more: le-murakami-ohtsuki p.8
See more: le-murakami-ohtsuki p.8
Convention: the strands are numbered from `0` and `k : Fin m` stands for the pair of strands `k.castSucc`, `k.succ` among `m + 1`, as for `vElement`; in a product the first factor is the upper diagram. -/
noncomputable def xMinus (k : Fin m) : CompletedChordAlgebra ℂ (Fin (m + 1)) :=
  uElement k * (rMatrix ℂ k.castSucc k.succ)⁻¹.val *
    evalPair (leftChords k.castSucc k.succ) (scaledChord k.castSucc k.succ) KZ.phi

end StrandChord
