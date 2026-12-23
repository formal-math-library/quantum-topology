import Canon.Braid.Basic

/-!
# Braid words and Artin's relators

A braid is written as a word in Artin's generators and their inverses. Two words stand for the
same braid when the relators of Artin's presentation turn one into the other.

## Main definitions

* `Published3.Braid.Word n`: the braid words on `n` strands.
* `Published3.Braid.artinRelators n`: the relators of Artin's presentation of the braid group.
-/

namespace Published3.Braid

/-- The **braid words** on `n` strands: the finite sequences `(σ_{i₁}^{ε₁}, …, σ_{iᵣ}^{εᵣ})` of
Artin generators `σ₁, …, σ_{n-1}` with exponents `εⱼ = ±1`. A letter is a pair of a generator and an
exponent. Neighbouring letters that are inverse to each other are not cancelled.

See more: gorsky-hogancamp-hilbert-schemes-y p.18
See more: khovanov-triply-graded p.5
Convention: the letter `(i, true)` is the generator numbered `i` from 0, the sources' `σ_{i+1}`, and `(i, false)` is its inverse. -/
abbrev Word (n : ℕ) : Type :=
  List (Fin (n - 1) × Bool)

/-- **Artin's relators** of the braid group on `n` strands, as elements of the free group on the
generators `σ₁, …, σ_{n-1}`: the words `σᵢ σⱼ (σⱼ σᵢ)⁻¹` for generators whose indices differ by two
or more, and the words `σᵢ σⱼ σᵢ (σⱼ σᵢ σⱼ)⁻¹` for neighbouring generators.

See more: birman-brendle-braids-survey p.4
Convention: generators are numbered from 0, and each relation is written once, with `i < j`. -/
def artinRelators (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  _root_.Braid.artinRelators n

end Published3.Braid
