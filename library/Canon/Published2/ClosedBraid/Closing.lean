import Canon.Published2.ChordClosure
import Canon.Published2.StrandCabling
import Canon.Published2.StrandPlacement

/-!
# Closing a series of chord diagrams on the strands of a braid

A braid on `n` strands is closed by `n` strands that return from the places at its bottom to the
places at its top, one inside the other. A series of chord diagrams on the strands of the braid
becomes a series of chord diagrams on the circles of the closed braid. A maximum or a minimum joins
two strands that form a pair of brackets, so the brackets have to be moved between the maxima and
the braid, and between the braid and the minima. An associator gives a series of chord diagrams to
every move.

## Main definitions

* `Published2.ClosedBraid.pattern s b hb`: the way in which the strands are joined.
* `Published2.ClosedBraid.underMaxima Φ n`: the series of the moves of brackets under the maxima.
* `Published2.ClosedBraid.closing Φ s b hb`: the closing map.
-/

noncomputable section

namespace Published2.ClosedBraid

open StrandChord CompletedChordAlgebra

/-- The strands of a closed braid on `n` strands: `.inl i` is the strand of the braid that begins at
the place `i` of the top of the braid, and `.inr i` is the strand that returns from the place `i` of
the bottom to the place `i` of the top. -/
abbrev Strand (n : ℕ) : Type := Fin n ⊕ Fin n

variable {n k : ℕ}

/-- The places `i, s i, s (s i), …` of the cycle of `s` through `i`, each of them once. -/
def cycle (s : Equiv.Perm (Fin n)) (i : Fin n) : List (Fin n) :=
  (List.range (Function.minimalPeriod s i)).map fun j => s^[j] i

private theorem nodup_cycle (s : Equiv.Perm (Fin n)) (i : Fin n) : (cycle s i).Nodup :=
  Function.nodup_periodicOrbit

private theorem mem_cycle {s : Equiv.Perm (Fin n)} {i j : Fin n} :
    j ∈ cycle s i ↔ s.SameCycle i j := by
  have hp : i ∈ Function.periodicPts s := s.injective.mem_periodicPts i
  refine (Function.mem_periodicOrbit_iff hp).trans ⟨fun ⟨m, hm⟩ => ⟨m, ?_⟩, fun h => ?_⟩
  · rw [zpow_natCast, Equiv.Perm.coe_pow, hm]
  · obtain ⟨m, -, hm⟩ := h.exists_pow_eq'
    exact ⟨m, (congrFun (Equiv.Perm.coe_pow s m) i).symm.trans hm⟩

private theorem sum_count_cycle {s : Equiv.Perm (Fin n)} {b : Fin k → Fin n}
    (hb : ∀ i, ∃! c, s.SameCycle (b c) i) (a : Fin n) : ∑ c, (cycle s⁻¹ (b c)).count a = 1 := by
  obtain ⟨c, hc, h⟩ := hb a
  rw [Finset.sum_eq_single c (fun d _ hd => ?_) fun h => absurd (Finset.mem_univ c) h]
  · exact List.count_eq_one_of_mem (nodup_cycle _ _) (mem_cycle.2 hc.inv)
  · exact List.count_eq_zero.2 fun hm => hd (h d (mem_cycle.1 hm).of_inv)

/-- The strands along a circle that passes the places `l` at the top of the braid: down the strand
of the braid that begins there, and up the strand that returns from its lower end. -/
def strandsAlong (s : Equiv.Perm (Fin n)) (l : List (Fin n)) : List (Strand n × Bool) :=
  l.flatMap fun i => [(.inl i, false), (.inr (s⁻¹ i), true)]

private theorem count_strandsAlong (s : Equiv.Perm (Fin n)) (l : List (Fin n)) (a : Strand n) :
    @List.count _ instBEqOfDecidableEq a ((strandsAlong s l).map Prod.fst) =
      l.count (Sum.elim id s a) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.count_cons, ← ih]
    rcases a with a | a <;> simp [strandsAlong, List.count_cons, Equiv.symm_apply_eq]

/-- The **closing pattern** of a braid on `n` strands with the permutation `s`: the strand of the
braid that begins at the place `s p` of the top ends at the place `p` of the bottom, and a strand
returns from there to the place `p` of the top. The circles of the closed braid are the cycles of
`s`; they are numbered by choosing a place `b c` at the top on every circle `c`, where the circle
begins.

See more: le-murakami-universal-vk p.23
Convention: the strands of the braid are run through downwards; places are numbered from `0`; the numbering of the circles, which the source leaves open, is given by `b`. -/
def pattern (s : Equiv.Perm (Fin n)) (b : Fin k → Fin n) (hb : ∀ i, ∃! c, s.SameCycle (b c) i) :
    ClosingPattern (Strand n) k where
  walk c := strandsAlong s (cycle s⁻¹ (b c))
  sum_count a := by simpa only [count_strandsAlong] using sum_count_cycle hb _

variable {R : Type*} [CommRing R]

/-- The strands of the closed braid that are moved to new brackets under the maximum of the strand
`i`: the first word consists of the strands of the braid before `i`, the second of the strand `i`
and the third of the strand that returns to the place `i`. -/
def words (i : Fin n) : Strand n → Option (Fin 3) :=
  Sum.elim (fun a => if a < i then some 0 else if a = i then some 1 else none)
    fun a => if a = i then some 2 else none

/-- The series of chord diagrams of the **moves of brackets under the maxima** of a closed braid on
`n` strands. The maxima are nested, that of the place `0` outermost and highest. The maximum of the
place `i` creates the strand `i` of the braid and its returning strand as a pair, on the right of
the word `A` of the strands before them, and the brackets `A (x x)` are moved to `(A x) x`. So the
strands of the braid end up in the standard brackets `((x x) x) ⋯`. Each move has the series `Φ`
with its three strands replaced by the strands of the three words.

See more: le-murakami-universal-vk p.10
See more: le-murakami-universal-vk p.23
Convention: `Φ` is any invertible series on three strands and belongs to the move from `(A B) C` below to `A (B C)` above; no strand has been turned over yet. -/
def underMaxima (Φ : (CompletedChordAlgebra R (Fin 3))ˣ) (n : ℕ) :
    (CompletedChordAlgebra R (Strand n))ˣ :=
  ((List.finRange n).tail.map fun i =>
    Units.map (StrandCabling.cabling R (words i)).toMonoidHom Φ).prod

/-- The **closing map** from series of chord diagrams on the strands of a braid with the permutation
`s` to series of chord diagrams on the circles of the closed braid. Above the series of the braid
stands the series of the moves of brackets under the maxima, below it the series of the opposite
moves over the minima, and the strands are joined into circles. It takes the value of the braid
under the combinatorial Kontsevich integral to that of the closed braid, not yet normalised by the
numbers of maxima.

See more: le-murakami-universal-vk p.23
See more: le-murakami-universal-vk p.24
See more: le-murakami-universal-vk p.10
Convention: a series on the strands of the braid has them numbered from `0` by their places at the top, and `s p` is the strand at the place `p` of the bottom; `Φ` is any invertible series on three strands; framed chord diagrams, modulo the four-term relations only; the map of p.23 only joins the strands, which is the case `Φ = 1`, and the moves of brackets are the factors that Theorem 11 adds for the maxima and minima. -/
def closing (Φ : (CompletedChordAlgebra R (Fin 3))ˣ) (s : Equiv.Perm (Fin n)) (b : Fin k → Fin n)
    (hb : ∀ i, ∃! c, s.SameCycle (b c) i) :
    CompletedChordAlgebra R (Fin n) →ₗ[R] ChordDiagram.Space.Completed R k :=
  (pattern s b hb).closureSeries R ∘ₗ
    LinearMap.mulLeftRight R
      ((underMaxima Φ n).val, permute R (s.sumCongr 1) (underMaxima Φ n)⁻¹.val) ∘ₗ
    (StrandPlacement.placeSeries R Function.Embedding.inl).toLinearMap

end Published2.ClosedBraid

end
