import Canon.Lemmas.Braid.GammaGroup.Shift

/-!
# Braids on some of the strands

A braid on `m` strands can be performed on `m` neighbouring strands of a braid on `n ≥ m` strands,
the other strands being straight and crossing nothing.

## Main definitions

* `Published3.Braid.shift k h`: the homomorphism `B_m → B_n` that performs a braid on the strands
  `k + 1, …, k + m`.
* `Published3.Braid.inclusion h`: the standard inclusion `B_m → B_n`, which performs a braid on the
  first `m` strands.
-/

namespace Published3.Braid

open _root_.Braid

variable {m n : ℕ}

/-- For `k + m ≤ n` the homomorphism from the braid group on `m` strands to the braid group on `n`
strands that performs a braid on the strands `k + 1, …, k + m` and adds `k` straight strands on the
left and `n - k - m` on the right: the homomorphism `β ↦ 1_k ⊔ β ⊔ 1_{n-k-m}`, where `⊔` puts
braids side by side. It raises the index of every Artin generator by `k`.

See more: elias-hogancamp-torus-link-homology p.15
See more: jackson-kerler-lkb-representations-braid p.16
See more: cdm-vassiliev-book p.371
Convention: generators are numbered from 0, so that `σ i` goes to `σ (k + i)`; the first two sources have the two cases with one added block, in particular `k = 1`, `n = m + 1`, and the third has `k = 2` for pure braids. -/
def shift (k : ℕ) (h : k + m ≤ n) : BraidGroup m →* BraidGroup n :=
  BraidGroup.shiftHom k h

/-- The standard inclusion `B_m → B_n` of braid groups for `m ≤ n`: it adds `n - m` straight
strands after the last strand, so that each Artin generator keeps its index.

See more: ng-knot-braid-invariants p.6
See more: rolfsen-tutorial-braid-groups p.5
Convention: generators are numbered from 0; the sources have the case `n = m + 1`, which is iterated here. -/
def inclusion (h : m ≤ n) : BraidGroup m →* BraidGroup n :=
  shift 0 ((Nat.zero_add m).trans_le h)

end Published3.Braid
