import Canon.Lemmas.TemperleyLieb.CapAt

/-!
# Caps and cups among vertical strands

The simplest Temperley–Lieb diagrams between different numbers of points: vertical strands with one
cap, which joins two neighbouring points of the bottom edge, or with one cup, which joins two
neighbouring points of the top edge.  Every diagram is a cap tangle followed by a cup tangle, that
is, it is stacked from these.

* `Published2.TemperleyLieb.capAt i h`, `Published2.TemperleyLieb.cupAt i h`: the cap and the cup at
  the places `i` and `i + 1`.
* `Published2.TemperleyLieb.insertCap i h d`: the diagram `d` with a cap inserted below.
-/

namespace Published2.TemperleyLieb

open TemperleyLiebB (Diagram)

variable {m n : ℕ}

/-- The other ends of the arcs of the cap at the places `i` and `i + 1`.  These two bottom points are
joined; a bottom point on the left of them lies below the top point with the same number, and one on
the right below the top point whose number is smaller by two. -/
private def capEnd (i : ℕ) (h : i ≤ n) : Fin (n + 2) ⊕ Fin n → Fin (n + 2) ⊕ Fin n
  | .inl k =>
    if _ : (k : ℕ) = i then .inl ⟨i + 1, by omega⟩
    else if _ : (k : ℕ) = i + 1 then .inl ⟨i, by omega⟩
    else if _ : (k : ℕ) < i then .inr ⟨k, by omega⟩
    else .inr ⟨k - 2, by omega⟩
  | .inr k => .inl (if (k : ℕ) < i then ⟨k, by omega⟩ else ⟨k + 2, by omega⟩)

/-- The **cap** at the places `i` and `i + 1` among `n` strands: the Temperley–Lieb diagram with
`n + 2` bottom points and `n` top points in which an arc joins the bottom points `i` and `i + 1` and
the other bottom points are joined to the top points in their order.

See more: rozansky-infinite-torus-braid p.4
Convention: points are numbered from `0` and `n` is the number of strands beside the cap, so that `capAt i h` is the source's cap with `n + 2` for its `n` and `i + 1` for its `i`. -/
def capAt (i : ℕ) (h : i ≤ n) : Diagram (n + 2) n :=
  ⟨capEnd i h, TemperleyLiebB.isDiagram_capAtPartner h⟩

/-- The **cup** at the places `i` and `i + 1` among `n` strands: the Temperley–Lieb diagram with `n`
bottom points and `n + 2` top points in which an arc joins the top points `i` and `i + 1` and the
bottom points are joined to the other top points in their order.

See more: rozansky-infinite-torus-braid p.4
Convention: points are numbered from `0` and `n` is the number of strands beside the cup, so that `cupAt i h` is the source's cup with `n + 2` for its `n` and `i + 1` for its `i`. -/
def cupAt (i : ℕ) (h : i ≤ n) : Diagram n (n + 2) :=
  (capAt i h).flip

/-- The diagram `d` with a **cap inserted** below it at the places `i` and `i + 1`: the product of
`d` and a cap tangle, `d` being stacked on the cap.  It has two more bottom points than `d`, which
are joined by an arc, and no loop is closed.

See more: rozansky-infinite-torus-braid p.14
Convention: the source inserts caps below cap tangles; here `d` is any diagram. -/
def insertCap (i : ℕ) (h : i ≤ m) (d : Diagram m n) : Diagram (m + 2) n :=
  (capAt i h).comp d

end Published2.TemperleyLieb
