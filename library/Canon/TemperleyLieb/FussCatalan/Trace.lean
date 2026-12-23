/-
The reflection, the trace, the inclusions and the generators of the Fuss–Catalan algebras.
-/
import Canon.TemperleyLieb.FussCatalan
import Canon.TemperleyLieb.FussCatalan.Admissible
import Canon.Lemmas.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.Rainbow
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The trace, the reflection and the generators of the Fuss–Catalan algebras

* `TemperleyLiebB.FussCatalan.adjoint`: reflection in a horizontal line, conjugate linear;
* `TemperleyLiebB.FussCatalan.markovTrace`: close the strands around the right and count each loop
  by the value of its colour;
* `TemperleyLiebB.FussCatalan.gram`: the Gram matrix of the loop values on the diagrams;
* `TemperleyLiebB.FussCatalan.incl`: one more block of vertical strands on the right;
* `TemperleyLiebB.FussCatalan.blockGen`: the diagrams with `r` nested arcs on each edge at the
  boundary of two neighbouring blocks.

The trace is not normalised: the identity of `n` blocks has trace `(∏ i, a i) ^ n`.
-/

namespace TemperleyLiebB

universe u

variable {ι : Type*} {l m n p : ℕ}

/-- The reflection of a diagram that respects a colouring respects it. -/
theorem Diagram.IsColoured.flip {col : ℕ → ι} {a : Diagram m n} (h : a.IsColoured col) :
    a.flip.IsColoured col := by
  intro x
  show boundaryColour col (Sum.swap (a.1 (Sum.swap x))) = boundaryColour col x
  have hswap : ∀ {s t : ℕ} (y : Fin s ⊕ Fin t),
      boundaryColour col (Sum.swap y) = boundaryColour col y := by rintro s t (y | y) <;> rfl
  rw [hswap, h, hswap]

/-- Side by side, two diagrams respect a colouring when the left one does, the right one respects
the colouring seen from its first bottom place, and the places on the top from its first one
have the same colours as those. -/
theorem Diagram.IsColoured.tensor {col : ℕ → ι} {m' n' : ℕ} {a : Diagram m n}
    {b : Diagram m' n'} (ha : a.IsColoured col) (hb : b.IsColoured fun t => col (m + t))
    (h : ∀ t, col (n + t) = col (m + t)) : (a.tensor b).IsColoured col := by
  have hc : ∀ w : (Fin m ⊕ Fin n) ⊕ (Fin m' ⊕ Fin n'),
      boundaryColour col (tensorEquiv m n m' n' w) =
        Sum.elim (boundaryColour col) (boundaryColour fun t => col (m + t)) w := by
    rintro ((i | j) | (i | j))
    · rfl
    · rfl
    · rfl
    · exact h j
  intro x
  obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective x
  show boundaryColour col (tensorPartner a.1 b.1 (tensorEquiv m n m' n' w)) = _
  rw [tensorPartner_apply, hc, hc]
  rcases w with v | v
  · exact ha v
  · exact hb v

/-- The pairing of `r` nested arcs on each edge is crossingless. -/
theorem isDiagram_map_rev (r : ℕ) :
    IsDiagram (Sum.map Fin.rev Fin.rev : Fin (r + r) ⊕ Fin (r + r) → Fin (r + r) ⊕ Fin (r + r)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) <;> simp
  · rintro (i | i) h <;>
    · have := congrArg boundaryPos h
      simp only [Sum.map_inl, Sum.map_inr, boundaryPos, Fin.val_rev] at this
      omega
  · rintro (i | i) (j | j) <;>
    · simp only [Sum.map_inl, Sum.map_inr, boundaryPos, Fin.val_rev]
      omega

/-- The diagram on `r + r` strands with `r` nested arcs on each edge. -/
def Diagram.nestedArcs (r : ℕ) : Diagram (r + r) (r + r) :=
  ⟨Sum.map Fin.rev Fin.rev, isDiagram_map_rev r⟩

namespace ColouredDiagram

variable {col : ℕ → ι}

/-- The reflection of a coloured diagram in a horizontal line. -/
def flip (a : ColouredDiagram col m n) : ColouredDiagram col n m :=
  ⟨a.1.flip, a.2.flip⟩

/-- A coloured diagram, with its numbers of points rewritten along equalities. -/
def cast {m' n' : ℕ} (hm : m = m') (hn : n = n') (a : ColouredDiagram col m n) :
    ColouredDiagram col m' n' :=
  hm ▸ hn ▸ a

end ColouredDiagram

/-- The number of closed loops of colour `i` of the closure of a diagram with `n` bottom and `n`
top points: its `n` strands are closed around the right as for `Diagram.closureLoops`, and the
strand that returns beside the place `t` has the colour of that place. -/
def Diagram.colouredClosureLoops [DecidableEq ι] (col : ℕ → ι) (i : ι) (a : Diagram n n) : ℕ :=
  let κ : Fin (n + n) → Bool :=
    Fin.append (fun t => decide (col t = i)) fun t => decide (col (Fin.rev t : Fin n) = i)
  let s := stack (Sum.map _root_.id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n))
    (tensorPartner a.1 (idPartner n))
  markedLoops κ (Sum.map _root_.id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n))
      (tensorPartner a.1 (idPartner n)) +
    markedLoops κ s.1 (Sum.map Fin.rev _root_.id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0)

namespace FussCatalan

variable {k : ℕ} [NeZero k]

/-- An even number of blocks before a place does not change its colour. -/
theorem colour_add_mul_of_even {i : ℕ} (hi : Even i) (t : ℕ) :
    colour k (i * k + t) = colour k t := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hd : (i * k + t) / k = i + t / k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.add_comm]
  have hm : (i * k + t) % k = t % k := Nat.mul_add_mod_self_right ..
  apply Fin.ext
  by_cases ht : Even (t / k)
  · rw [colour_of_even k ht, colour_of_even k (hd ▸ Even.add hi ht), hm]
  · rw [colour_of_odd k ht, colour_of_odd k (hd ▸ fun h => ht ((Nat.even_add.1 h).1 hi)), hm]

/-- Places at the same distance from the boundary of two neighbouring blocks, on its two sides,
have one colour. -/
theorem colour_mirror {j s : ℕ} (hj : 1 ≤ j) (hs : s < k) :
    colour k (j * k - 1 - s) = colour k (j * k + s) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hl : (i + 1) * k - 1 - s = (k - 1 - s) + k * i := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  have hr : (i + 1) * k + s = s + k * (i + 1) := by rw [Nat.mul_comm, Nat.add_comm]
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hld : ((i + 1) * k - 1 - s) / k = i := by
    rw [hl, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hlm : ((i + 1) * k - 1 - s) % k = k - 1 - s := by
    rw [hl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hrd : ((i + 1) * k + s) / k = i + 1 := by
    rw [hr, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hs, Nat.zero_add]
  have hrm : ((i + 1) * k + s) % k = s := by
    rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  apply Fin.ext
  by_cases hi : Even i
  · rw [colour_of_even k (by rwa [hld]), hlm,
      colour_of_odd k (by rw [hrd, Nat.even_add_one]; exact not_not.2 hi), hrm]
  · rw [colour_of_odd k (by rwa [hld]), hlm,
      colour_of_even k (by rw [hrd, Nat.even_add_one]; exact hi), hrm]
    omega

/-- The diagram with `r ≤ k` nested arcs on each edge at the boundary of the blocks `j - 1` and
`j` and vertical strands elsewhere respects the colouring. -/
theorem isColoured_blockDiagram {j r : ℕ} (hj : 1 ≤ j) (hr : r ≤ k) (q : ℕ) :
    (((Diagram.id (j * k - r)).tensor (Diagram.nestedArcs r)).tensor (Diagram.id q)).IsColoured
      (colour k) := by
  have hjk : r ≤ j * k := hr.trans (Nat.le_mul_of_pos_left k hj)
  refine ((Diagram.isColoured_id _ _).tensor ?_ fun _ => rfl).tensor
    (Diagram.isColoured_id _ _) fun _ => rfl
  have key : ∀ t : Fin (r + r),
      colour k (j * k - r + (Fin.rev t : Fin (r + r))) = colour k (j * k - r + t) := by
    intro t
    rw [Fin.val_rev]
    rcases Nat.lt_or_ge (t : ℕ) r with h | h
    · rw [show j * k - r + (r + r - (t + 1)) = j * k + (r - 1 - t) by omega,
        ← colour_mirror hj (by omega : r - 1 - (t : ℕ) < k)]
      congr 1; omega
    · rw [show j * k - r + (r + r - (t + 1)) = j * k - 1 - (t - r) by omega,
        colour_mirror hj (by omega : (t : ℕ) - r < k)]
      congr 1; omega
  rintro (t | t) <;> exact key t

variable {K : Type u} [CommRing K] (a : Fin k → K) {n : ℕ}

/-- The trace on the Fuss–Catalan algebra: on a diagram, close all strands around the right,
joining each top point to the bottom point below it, and let each resulting loop of colour `i`
give a factor `a i`.

See more: bisch-subfactors-planar-algebras p.6
Convention: sources differ on the normalisation; here the trace is not normalised, as the closed value of a planar algebra: the identity of `n` blocks has trace `(∏ i, a i) ^ n`, and the trace with value `1` at the identity is this one divided by that number; any commutative ring and any number `k` of colours. -/
noncomputable def markovTrace (n : ℕ) : FussCatalan K a n →ₗ[K] K :=
  (basis K a n).constr K fun D => ∏ i, a i ^ D.1.colouredClosureLoops (colour k) i

/-- The adjoint on the Fuss–Catalan algebra: every diagram is reflected in the horizontal
midline and every coefficient is conjugated.

See more: standard textbooks
Convention: conjugate linear for any commutative star ring; the source's case is `ℂ` with real loop values, where it is an involution that reverses products. -/
noncomputable def adjoint [StarRing K] (n : ℕ) :
    FussCatalan K a n →ₛₗ[starRingEnd K] FussCatalan K a n where
  toFun x := Finsupp.mapDomain ColouredDiagram.flip
    (Finsupp.mapRange (starRingEnd K) (map_zero _)
      (x : ColouredDiagram (colour k) (n * k) (n * k) →₀ K))
  map_add' x y := by
    show Finsupp.mapDomain _ (Finsupp.mapRange _ _ _) = _
    exact (congrArg _ (Finsupp.mapRange_add (map_add (starRingEnd K)) _ _)).trans
      Finsupp.mapDomain_add
  map_smul' c x := by
    show Finsupp.mapDomain _ (Finsupp.mapRange _ _ _) = _
    exact (congrArg _ (Finsupp.mapRange_smul' c (starRingEnd K c) _ fun y => by
      rw [smul_eq_mul, smul_eq_mul, map_mul])).trans (Finsupp.mapDomain_smul _ _)

/-- The Gram matrix of the loop values on the diagrams of `n` blocks: the entry at two diagrams
is the product of the loop values of the closed curves formed by the arcs of the one drawn inside
the boundary of the rectangle and those of the mirror image of the other outside it. This is
the trace of the reflection of the first stacked above the second.

See more: standard textbooks
Convention: linear in both diagrams, with no conjugation; the radical of this symmetric form is the space of negligible combinations. -/
noncomputable def gram (n : ℕ) : Matrix (AdmissibleDiagram k n) (AdmissibleDiagram k n) K :=
  Matrix.of fun x y => markovTrace a n (basis K a n (ColouredDiagram.flip x) * basis K a n y)

/-- The inclusion of the Fuss–Catalan algebra of `n` blocks in that of `n + 1` blocks: one
block of vertical strands is added on the right of each diagram.

See more: bisch-subfactors-planar-algebras p.6
Convention: given as a linear map between the two algebras; the source calls it an embedding of algebras. -/
noncomputable def incl (n : ℕ) : FussCatalan K a n →ₗ[K] FussCatalan K a (n + 1) :=
  (basis K a n).constr K fun D => basis K a (n + 1)
    (ColouredDiagram.cast (Nat.succ_mul n k).symm (Nat.succ_mul n k).symm
      ⟨D.1.tensor (Diagram.id k), D.2.tensor (Diagram.isColoured_id _ _) fun _ => rfl⟩)

/-- The basis vector of the diagram with `r` nested arcs on each edge around the boundary of the
blocks `j - 1` and `j`, counted from `0`, and vertical strands elsewhere, for `r ≤ k`. With two
colours, `r = 2` gives the generator drawn as two nested caps and cups over both blocks, and
`r = 1` the generator with the inner cap and cup alone.

See more: standard textbooks
Convention: `j` is the source's index, from `1` to `n - 1`; the generators are not multiplied by any scalar, so their squares are loop values times themselves. -/
noncomputable def blockGen (n j r : ℕ) (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ k) :
    FussCatalan K a n :=
  have hle : j * k + k ≤ n * k := Nat.succ_mul j k ▸ Nat.mul_le_mul_right k hjn
  have hjk : r ≤ j * k := hr.trans (Nat.le_mul_of_pos_left k hj)
  have he : j * k - r + (r + r) + (n * k - (j * k + r)) = n * k := by omega
  basis K a n (ColouredDiagram.cast he he ⟨_, isColoured_blockDiagram hj hr _⟩)

end FussCatalan

end TemperleyLiebB
