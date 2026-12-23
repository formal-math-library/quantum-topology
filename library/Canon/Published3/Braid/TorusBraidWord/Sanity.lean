import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Published3.Braid.TorusBraidWord
import Canon.Published3.Diagram.TorusLinkDiagram

/-!
# Tests for the standard word of a torus braid

* The word has `q (p - 1)` letters, all of them generators, and the braid that it represents is
  the torus braid `Braid.torusBraid p q`.
* For coprime `p ≥ 2` and `q ≥ 1` this braid closes to the torus knot `T(q, p)` of the
  three-sphere.
* Small cases: the word of the trefoil on two strands, the one on three strands, and a word of
  the same length that represents another braid.
-/

namespace Published3.TorusBraidWordSanity

open Braid

/-- The word has `q (p - 1)` letters. -/
theorem length_torusBraidWord (p q : ℕ) : (torusBraidWord p q).length = q * (p - 1) := by
  simp [torusBraidWord]

/-- Every letter is a generator, none the inverse of one. -/
theorem snd_of_mem_torusBraidWord {p q : ℕ} {x : Fin (p - 1) × Bool}
    (hx : x ∈ torusBraidWord p q) : x.2 = true := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
  rw [List.eq_of_mem_replicate hl] at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  rfl

/-- The word represents the torus braid on `p` strands with `q` twists. -/
theorem mk_torusBraidWord (p q : ℕ) :
    BraidGroup.mk p (FreeGroup.mk (torusBraidWord p q)) = torusBraid p q := by
  rw [torusBraidWord, ClosedBraid.mk_flatten_replicate, mk_map_true_eq_prod, torusBraid_natCast]

/-- The standard diagram of the torus link `T(p, q)` is the closed braid diagram of the word. -/
theorem torusLinkDiagram_eq (p q : ℕ) : torusLinkDiagram p q =
    ⟨closureDiagram (torusBraidWord p q), closureOrientation (torusBraidWord p q)⟩ :=
  rfl

/-- For coprime `p ≥ 2` and `q ≥ 1` the word has a closure in `ℝ³` that is the torus knot in the
three-sphere. -/
theorem exists_isClosure_torusBraidWord (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (h : Int.gcd q p = 1) :
    ∃ K₀ : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure (BraidGroup.mk p (FreeGroup.mk (torusBraidWord p q))) K₀ ∧
        K₀.toSphere = Knot.torusKnot q p h := by
  rw [mk_torusBraidWord]
  exact exists_isClosure_torusBraid p q hp hq h

/-- Writing the word once more: `(σ₁ ⋯ σ_{p-1}) ^ (q + r)` is the word for `q` followed by that
for `r`. -/
theorem torusBraidWord_add (p q r : ℕ) :
    torusBraidWord p (q + r) = torusBraidWord p q ++ torusBraidWord p r := by
  rw [torusBraidWord, List.replicate_add, List.flatten_append]
  rfl

/-- The trefoil as a closed braid on two strands, `σ₁ ^ 3`, and on three strands, `(σ₁ σ₂) ^ 2`. -/
theorem torusBraidWord_trefoil :
    torusBraidWord 2 3 = [(0, true), (0, true), (0, true)] ∧
      torusBraidWord 3 2 = [(0, true), (1, true), (0, true), (1, true)] := by
  decide

/-- The word `σ₁² σ₂²` has the same letters as `torusBraidWord 3 2`, but it represents another
braid: every strand of it ends where it starts. -/
theorem mk_ne_mk_torusBraidWord_three_two :
    BraidGroup.mk 3 (FreeGroup.mk [(0, true), (0, true), (1, true), (1, true)]) ≠
      BraidGroup.mk 3 (FreeGroup.mk (torusBraidWord 3 2)) := by
  intro h
  have h1 : BraidGroup.mk 3 (FreeGroup.mk [(0, true), (0, true), (1, true), (1, true)]) =
      BraidGroup.σ 0 ^ 2 * BraidGroup.σ 1 ^ 2 :=
    (mk_map_true_eq_prod (n := 3) [0, 0, 1, 1]).trans (by simp [pow_two, mul_assoc])
  have h2 := congrArg (BraidGroup.toPerm 3) h
  rw [h1, map_mul, BraidGroup.toPerm_σ_sq, BraidGroup.toPerm_σ_sq, mk_torusBraidWord,
    toPerm_torusBraid] at h2
  exact absurd h2 (by decide)

end Published3.TorusBraidWordSanity
