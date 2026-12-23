import Canon.Published3.Braid.ShiftWord

/-!
# The braid word of a connected sum

If a generator or its inverse stands at one place of a braid word only, and the rest of the word
leaves the two groups of strands on its sides apart, the closed braid is a connected sum: the one
crossing joins the closures of the two groups.

## Main definitions

* `Published3.connectedSumWord w₁ w₂ b`: the braid words `w₁` and `w₂` side by side, joined by one
  crossing.
-/

namespace Published3

/-- The braid word on `m + n` strands for the **connected sum** of the closures of the words `w₁` on
`m ≥ 1` strands and `w₂` on `n ≥ 1` strands: the first `m` strands run like `w₁`, the last `n`
strands run like `w₂`, and then the last strand of the first group and the first strand of the second
group cross once, positively if `b` is true and negatively if it is false. The letter of this
crossing is `σ_m` or its inverse, and it stands nowhere else in the word.

See more: plamenevskaya-transverse-knots-khovanov p.10
See more: standard notion (Birman–Menasco, Studying links via closed braids IV)
Convention: the letters are numbered from 0, so that `σ_m` is the letter `m - 1`; the crossing comes last. -/
def connectedSumWord {m n : ℕ} [NeZero m] [NeZero n] (w₁ : Braid.Word m) (w₂ : Braid.Word n)
    (b : Bool) : Braid.Word (m + n) :=
  shiftWord 0 (by omega) w₁ ++ shiftWord m le_rfl w₂ ++
    [(⟨m - 1, by have := NeZero.ne m; have := NeZero.ne n; omega⟩, b)]

end Published3
