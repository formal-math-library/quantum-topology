import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

/-- A two-line scheme of order `k`: `k` pairs of points in two rows, consecutive pairs `s, s + 1`
joined by an arc between their lower points if `s ∈ lowerArcs`, between their upper points if not.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.5.4, p. 433,
unnumbered (Definition).
Catalogue: qt-def-two-line-scheme-of-order-k. -/
@[ext]
structure TwoLineScheme (k : ℕ) where
  /-- The arcs joining lower points (the source's chosen subset of `{1, …, k - 1}`). -/
  lowerArcs : Finset (Fin (k - 1))
  deriving DecidableEq, Fintype

namespace TwoLineScheme

variable {k : ℕ}

/-- The scheme as a graph on its `2k` points `(s, b)` (`b = true` upper): its edges are the arcs.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.5.4, p. 433,
unnumbered (Definition).
Catalogue: qt-def-two-line-scheme-of-order-k. -/
def graph (σ : TwoLineScheme k) : SimpleGraph (Fin k × Bool) where
  Adj p q := p.2 = q.2 ∧ ∃ s : Fin (k - 1), (s ∈ σ.lowerArcs ↔ p.2 = false) ∧
    (p.1.val = s.val ∧ q.1.val = s.val + 1 ∨ q.1.val = s.val ∧ p.1.val = s.val + 1)
  symm.symm _ _ := fun ⟨h, s, hs, h'⟩ => ⟨h.symm, s, h ▸ hs, h'.symm⟩
  loopless.irrefl _ := by rintro ⟨-, s, -, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;> omega

/-- Adjacency in a two-line scheme is decidable (so its connected components form a finite type).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.5.4, p. 433,
unnumbered (Definition).
Catalogue: qt-def-two-line-scheme-of-order-k. -/
instance (σ : TwoLineScheme k) : DecidableRel σ.graph.Adj := fun _ _ =>
  show Decidable (_ ∧ _) from inferInstance

/-- The weighting of a scheme: `i s` at the lower and `j s` at the upper point of the pair `s`
(the source takes `j s = n s - i s` with `0 ≤ i s ≤ n s`).
On p. 433 the weights are tied together in this way. Here `i` and `j` are two independent
arguments, with no `n` and no relation between them, so the definition is more general than
the source.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.5.4, p. 433,
unnumbered (Definition).
Catalogue: qt-def-monomial-associated-to-a-weighted-two-line-scheme. -/
def weight (i j : Fin k → ℕ) (p : Fin k × Bool) : ℕ := cond p.2 (j p.1) (i p.1)

/-- `σ_t`: the sum of the weights of the points of the connected component `c` of `σ`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.5.4, p. 433,
unnumbered (Definition).
Catalogue: qt-def-monomial-associated-to-a-weighted-two-line-scheme. -/
def componentWeight (σ : TwoLineScheme k) (i j : Fin k → ℕ) (c : σ.graph.ConnectedComponent) :
    ℕ :=
  ∑ p ∈ Finset.univ.filter (· ∈ c.supp), weight i j p

/-- The monomial `x_{σ₀} x_{σ₁} ⋯ x_{σ_k}` of the weighted scheme: one variable `x_{σ_t}` for
each connected component, `σ_t` the total weight of that component.
The page names no ring for the monomial; its polynomial invariant `P`, defined on the same
page, has values in ⸤ℤ[x_0, ..., x_N]⸥. Here the variables are indexed by all of `ℕ` and the
coefficients are any commutative semiring `R`; the weights `i`, `j` are independent, as said at
`weight`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.5.4, p. 433,
unnumbered (Definition).
Catalogue: qt-def-monomial-associated-to-a-weighted-two-line-scheme. -/
def monomial (R : Type*) [CommSemiring R] (σ : TwoLineScheme k) (i j : Fin k → ℕ) :
    MvPolynomial ℕ R :=
  ∏ c : σ.graph.ConnectedComponent, MvPolynomial.X (σ.componentWeight i j c)

end TwoLineScheme

namespace JacobiDiagram

/-- The bar with walls: trivalent vertices `0, …, m - 1` in a circle (slot towards `v + 1` joined
to the slot towards `v` of `v + 1 mod m`); a vertex with `τ v = v` carries the leg `v` on slot `0`
(slots: leg, next, previous); otherwise slot `0` is joined to slot `0` of `τ v` by a wall (slots:
wall, previous, next), so that the legs point out of and the walls into the bar.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.5.4, p. 433,
unnumbered (Definition).
Catalogue: qt-def-baguette-diagram. -/
def barWithWalls (m : ℕ) (τ : ℕ → ℕ) (hτ : ∀ v < m, τ v < m ∧ τ (τ v) = v) :
    JacobiDiagram (.twist 0) Unit where
  ends := (Finset.range m ×ˢ Finset.univ).image (fun p : ℕ × Fin 3 => .inner p.1 p.2) ∪
    ((Finset.range m).filter fun v => τ v = v).image (.leg ())
  pair
    | .inner v j => if v < m then
        (if j = 0 then (if τ v = v then .leg () v else .inner (τ v) 0)
        else if j = (if τ v = v then 1 else 2) then
          .inner (if v + 1 = m then 0 else v + 1)
          (if τ (if v + 1 = m then 0 else v + 1) = (if v + 1 = m then 0 else v + 1) then 2 else 1)
        else .inner (if v = 0 then m - 1 else v - 1)
          (if τ (if v = 0 then m - 1 else v - 1) = (if v = 0 then m - 1 else v - 1) then 1 else 2))
      else .inner v j
    | .leg _ v => if v < m ∧ τ v = v then .inner v 0 else .leg () v
    | e => e
  pair_pair := by
    rintro (⟨v, j⟩ | ⟨⟨⟩, w⟩ | ⟨j, t⟩)
    · by_cases hv : v < m
      · have h1 := hτ v hv
        have hNm : (if v + 1 = m then 0 else v + 1) < m := by split_ifs <;> omega
        have hPm : (if v = 0 then m - 1 else v - 1) < m := by split_ifs <;> omega
        have hpn : (if (if v + 1 = m then 0 else v + 1) = 0 then m - 1
            else (if v + 1 = m then 0 else v + 1) - 1) = v := by
          by_cases h : v + 1 = m
          · rw [if_pos h, if_pos (rfl : (0 : ℕ) = 0)]; omega
          · rw [if_neg h, if_neg (by omega : ¬ v + 1 = 0)]; omega
        have hnp : (if (if v = 0 then m - 1 else v - 1) + 1 = m then 0
            else (if v = 0 then m - 1 else v - 1) + 1) = v := by
          by_cases h : v = 0
          · rw [if_pos h, if_pos (by omega : m - 1 + 1 = m)]; exact h.symm
          · rw [if_neg h, if_neg (by omega : ¬ v - 1 + 1 = m)]; omega
        simp only [hv, ↓reduceIte]
        generalize (if v + 1 = m then 0 else v + 1) = N at hNm hpn ⊢
        generalize (if v = 0 then m - 1 else v - 1) = P at hPm hnp ⊢
        fin_cases j <;> by_cases hw : τ v = v <;> by_cases hwN : τ N = N <;>
          by_cases hwP : τ P = P <;>
          simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, hw, hv, and_self, h1.1, h1.2,
            (eq_comm : v = τ v ↔ _), Fin.mk_one, one_ne_zero, hwN, hNm, Fin.reduceEq, hpn, hwP,
            hPm, hnp, Fin.reduceFinMk]
      · simp only [hv, ↓reduceIte]
    · by_cases hw : w < m ∧ τ w = w <;> simp only [hw, and_self, ↓reduceIte, Fin.isValue]
    · rfl
  pair_eq_self := by
    rintro (⟨v, j⟩ | ⟨⟨⟩, w⟩ | ⟨j, t⟩)
    · by_cases hv : v < m
      · simp only [hv, ↓reduceIte]
        generalize (if v + 1 = m then 0 else v + 1) = N
        generalize (if v = 0 then m - 1 else v - 1) = P
        fin_cases j <;> by_cases hw : τ v = v <;> by_cases hN : N = v <;> by_cases hP : P = v <;>
          simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, hw, reduceCtorEq, Finset.mem_union,
            Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true,
            HalfEdge.inner.injEq, Prod.exists, exists_and_left, ↓existsAndEq, exists_eq_right, hv,
            Finset.mem_filter, and_false, exists_const, or_false, not_true_eq_false, Fin.mk_one,
            one_ne_zero, hN, Fin.reduceEq, ite_eq_right_iff, imp_false, false_and, hP,
            ite_eq_left_iff, Decidable.not_not, Fin.reduceFinMk]
      · simp only [hv, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_range, Finset.mem_univ, and_true, HalfEdge.inner.injEq, Prod.exists,
          exists_and_left, ↓existsAndEq, exists_eq_right, Finset.mem_filter, reduceCtorEq,
          and_false, exists_const, or_self, not_false_eq_true]
    · by_cases hw : w < m ∧ τ w = w <;>
        simp only [hw, and_self, ↓reduceIte, Fin.isValue, reduceCtorEq, Finset.mem_union,
          Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true,
          and_false, exists_const, Finset.mem_filter, HalfEdge.leg.injEq, true_and,
          exists_eq_right, or_true, not_true_eq_false, or_self, not_false_eq_true]
    · exact j.elim Fin.elim0 Fin.elim0
  inner_mem v j j' h := by
    simpa only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, and_true, HalfEdge.inner.injEq, Prod.exists, exists_and_left,
      ↓existsAndEq, exists_eq_right, Finset.mem_filter, reduceCtorEq, and_false, exists_const,
      or_false] using h

/-- The position on the bottom of the bar of the `s`-th wall of `B_n`: `n₀ + ⋯ + n_s + s`; the
`(k - 1)`-st value is the length of the bottom, the first `k - 1` values are the walls.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.5.4, p. 433,
unnumbered (Definition).
Catalogue: qt-def-baguette-diagram. -/
def baguetteWall (k : ℕ) (n : Fin k → ℕ) (s : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (s + 1), (if h : r < k then n ⟨r, h⟩ else 0) + s

/-- The baguette diagram `B_{n₀,…,n_{k-1}}`: the bar of `m = n₀ + ⋯ + n_{k-1} + 2(k - 1)` trivalent
vertices, the bottom of wall `s` at `baguetteWall k n s` joined to its top at `m - 1 - s`, and the
`n_s` legs of part `s` on the bottom between walls `s - 1` and `s`. `B_{n}` is the wheel `wₙ`;
`k = 0` and `B_0` are the empty diagram.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.5.4, p. 433,
unnumbered (Definition).
Catalogue: qt-def-baguette-diagram. -/
def baguette (k : ℕ) (n : Fin k → ℕ) : JacobiDiagram (.twist 0) Unit :=
  barWithWalls (baguetteWall k n (k - 1) + (k - 1))
    (fun v => if baguetteWall k n (k - 1) ≤ v then
        baguetteWall k n (baguetteWall k n (k - 1) + (k - 1) - 1 - v)
      else if ∃ s < k - 1, baguetteWall k n s = v then
        baguetteWall k n (k - 1) + (k - 1) - 1 -
          ((Finset.range (k - 1)).filter (baguetteWall k n · < v)).card
      else v) (by
    have hmono : StrictMono (baguetteWall k n) := strictMono_nat_of_lt_succ fun s => by
      simp only [baguetteWall, Finset.sum_range_succ _ (s + 1)]; omega
    have hidx : ∀ s < k - 1,
        ((Finset.range (k - 1)).filter (baguetteWall k n · < baguetteWall k n s)).card = s :=
      fun s hs => by
        simp only [hmono.lt_iff_lt]
        rw [show (Finset.range (k - 1)).filter (· < s) = Finset.range s by
          ext; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
    intro v hv; try dsimp only
    by_cases hL : baguetteWall k n (k - 1) ≤ v
    · set s := baguetteWall k n (k - 1) + (k - 1) - 1 - v with hsdef
      have hs : s < k - 1 := by omega
      have hws := hmono hs
      have hb : ∃ r < k - 1, baguetteWall k n r = baguetteWall k n s := ⟨s, hs, rfl⟩
      rw [if_pos hL, if_neg (not_le.2 hws), if_pos hb, hidx s hs]
      omega
    · by_cases hb : ∃ s < k - 1, baguetteWall k n s = v
      · rw [if_neg hL, if_pos hb]
        obtain ⟨s, hs', rfl⟩ := hb
        rw [hidx s hs', if_pos (show baguetteWall k n (k - 1) ≤
            baguetteWall k n (k - 1) + (k - 1) - 1 - s by omega),
          show baguetteWall k n (k - 1) + (k - 1) - 1 -
            (baguetteWall k n (k - 1) + (k - 1) - 1 - s) = s by omega]
        exact ⟨by omega, rfl⟩
      · rw [if_neg hL, if_neg hb, if_neg hL, if_neg hb]
        exact ⟨hv, rfl⟩)

end JacobiDiagram
