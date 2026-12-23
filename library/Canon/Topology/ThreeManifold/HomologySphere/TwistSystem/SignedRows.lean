import Canon.Topology.Knot.BottomTangle.Hopf

noncomputable section

namespace DiagramPiece
/-- The rows of a curl of sign `ε` on strand `p` of a diagram of width `w` (a cap right of the
strand, the crossing `cross (ε = 1)`, a cup), adding `ε` to the framing of the strand.
See more: habiro-le-unified-simple-lie, §2.12.2, unnumbered.
Catalogue: qt-con-integral-homology-sphere-from-a-bottom-tangle-with-sign-data. -/
def curlRows {m : ℕ} (w p : ℕ) (ε : ℤˣ) : List (List (DiagramPiece m)) :=
  whisker p (w - p - 1) [[.inl .vertical, .inl .localMax],
    [.inl (FundamentalTangle.cross (decide (ε = 1))), .inl .vertical],
    [.inl .vertical, .inl .localMin]]

/-- The curls of `L(T; ε)`: sign `εᵢ` on the endpoint `2i` of component `i`, for each `i`.
See more: habiro-le-unified-simple-lie, §2.12.2, unnumbered.
Catalogue: qt-con-integral-homology-sphere-from-a-bottom-tangle-with-sign-data. -/
def curls (n : ℕ) (ε : Fin n → ℤˣ) : List (List (DiagramPiece n)) :=
  ((List.finRange n).map fun i : Fin n => curlRows (2 * n) (2 * (i : ℕ)) (ε i)).flatten

end DiagramPiece

end
