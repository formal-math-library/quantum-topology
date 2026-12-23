/-
Germs of monoids and Garside germs.
-/
import Mathlib.Data.Option.Defs
import Mathlib.Order.WellFounded

/-!
# Garside germs

A germ is a set with an associative product that need not be defined everywhere.  The divisors of a
Garside element of a Garside monoid form a germ, and the Garside monoid can be recovered from it.
Garside germs are the germs with the properties of these.

## Main definitions

* `Published3.Germ S`: the germs on the set `S`, with `Published3.Germ.LeftDvd`, the left
  divisibility, and `Published3.Germ.opposite`, the germ with the reversed product.
* `Published3.Germ.IsCancellative`, `Published3.Germ.IsBounded`, `Published3.Germ.IsGarside`:
  cancellative germs, germs bounded by an element `Δ`, Garside germs.
* `Published3.Germ.rightComplement`, `Published3.Germ.leftComplement`,
  `Published3.Germ.garsideMap`: the complements in `Δ` and the conjugation by `Δ`.
* `Published3.Germ.IsGarside.gcd`, `Published3.Germ.IsGarside.lcm`: greatest common left divisors
  and least common right multiples in a Garside germ.
-/

namespace Published3

/-- A **germ** on the set `S`: a partial product with a unit that is associative.  The product of
`a` and `b` is `c` when `mul a b = some c`, and it is not defined when `mul a b = none`.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, VI.1: an associative germ)
Convention: germs with one object, as for monoids; if one of `(a b) c` and `a (b c)` is defined, so is the other and they are equal. -/
structure Germ (S : Type*) where
  /-- The unit. -/
  one : S
  /-- The partial product. -/
  mul : S → S → Option S
  /-- The unit is neutral on the left. -/
  protected one_mul (a : S) : mul one a = some a
  /-- The unit is neutral on the right. -/
  protected mul_one (a : S) : mul a one = some a
  /-- The partial product is associative. -/
  protected mul_assoc (a b c : S) : ((mul a b).bind fun d => mul d c) = (mul b c).bind (mul a)

namespace Germ

variable {S : Type*} (G : Germ S)

/-- The element `a` **left-divides** `b` in the germ: the product of `a` with some element is
defined and equal to `b`.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, VI.1) -/
def LeftDvd (a b : S) : Prop :=
  ∃ c, G.mul a c = some b

/-- The **opposite germ**: the factors of every product are exchanged.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, VI.1) -/
def opposite : Germ S where
  one := G.one
  mul a b := G.mul b a
  one_mul := G.mul_one
  mul_one := G.one_mul
  mul_assoc a b c := (G.mul_assoc c b a).symm

/-- The germ is **cancellative**: common factors on the left and on the right can be cancelled.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, VI.1) -/
structure IsCancellative : Prop where
  /-- Common factors on the left can be cancelled. -/
  left {a b b' c : S} : G.mul a b = some c → G.mul a b' = some c → b = b'
  /-- Common factors on the right can be cancelled. -/
  right {a a' b c : S} : G.mul a b = some c → G.mul a' b = some c → a = a'

/-- The germ is **bounded** by the element `Δ`: every element divides `Δ` on the left and on the
right.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, Chapters V and VI) -/
structure IsBounded (Δ : S) : Prop where
  /-- Every element divides `Δ` on the left. -/
  leftDvd (a : S) : G.LeftDvd a Δ
  /-- Every element divides `Δ` on the right. -/
  rightDvd (a : S) : G.opposite.LeftDvd a Δ

variable {G} {Δ : S}

theorem IsCancellative.opposite (h : G.IsCancellative) : G.opposite.IsCancellative :=
  ⟨h.right, h.left⟩

theorem IsBounded.opposite (h : G.IsBounded Δ) : G.opposite.IsBounded Δ :=
  ⟨h.rightDvd, h.leftDvd⟩

theorem IsCancellative.existsUnique_mul_eq (h : G.IsCancellative) {a b : S} (hab : G.LeftDvd a b) :
    ∃! c, G.mul a c = some b :=
  hab.imp fun _ hc => ⟨hc, fun _ hd => h.left hd hc⟩

/-- The **right complement** of `a` in a cancellative germ that is bounded by `Δ`: the element `b`
with `a b = Δ`.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, Chapter V: the map ∂) -/
noncomputable def rightComplement (hc : G.IsCancellative) (hb : G.IsBounded Δ) (a : S) : S :=
  (hc.existsUnique_mul_eq (hb.leftDvd a)).choose

/-- The **left complement** of `a` in a cancellative germ that is bounded by `Δ`: the element `b`
with `b a = Δ`.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, Chapters V and VI) -/
noncomputable def leftComplement (hc : G.IsCancellative) (hb : G.IsBounded Δ) (a : S) : S :=
  rightComplement hc.opposite hb.opposite a

/-- The **Garside map** of a cancellative germ that is bounded by `Δ`, the conjugation by `Δ`: it
sends `a` to the element `b` with `a Δ = Δ b` in the monoid of the germ, which is the right
complement of the right complement of `a`.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, Chapter V: the map φ) -/
noncomputable def garsideMap (hc : G.IsCancellative) (hb : G.IsBounded Δ) (a : S) : S :=
  rightComplement hc hb (rightComplement hc hb a)

variable (G Δ) in
/-- The germ is a **Garside germ** bounded by `Δ`: it is cancellative, every element divides `Δ` on
the left and on the right, it has a norm, and any two elements have a greatest common left divisor.
The finite Garside germs are the germs of the divisors of a Garside element of a Garside monoid.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, Chapters V and VI: bounded Garside germs)
Convention: the norm excludes invertible elements other than the unit, as for Garside monoids. -/
structure IsGarside : Prop extends G.IsCancellative, G.IsBounded Δ where
  /-- There is a norm. -/
  exists_norm : ∃ ν : S → ℕ, (∀ a, ν a = 0 → a = G.one) ∧
    ∀ a b c, G.mul a b = some c → ν a + ν b ≤ ν c
  /-- There are greatest common left divisors. -/
  exists_gcd (a b : S) : ∃ d, G.LeftDvd d a ∧ G.LeftDvd d b ∧
    ∀ c, G.LeftDvd c a → G.LeftDvd c b → G.LeftDvd c d

namespace IsGarside

/-- The **greatest common left divisor** of two elements of a Garside germ.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, Chapters V and VI) -/
noncomputable def gcd (h : G.IsGarside Δ) (a b : S) : S :=
  (h.exists_gcd a b).choose

theorem exists_lcm (h : G.IsGarside Δ) (a b : S) : ∃ m, G.LeftDvd a m ∧ G.LeftDvd b m ∧
    ∀ c, G.LeftDvd a c → G.LeftDvd b c → G.LeftDvd m c := by
  obtain ⟨ν, h0, hν⟩ := h.exists_norm
  obtain ⟨m, hm, hmin⟩ : ∃ m ∈ {m | G.LeftDvd a m ∧ G.LeftDvd b m},
      ∀ d ∈ {m | G.LeftDvd a m ∧ G.LeftDvd b m}, ν m ≤ ν d :=
    have hs : {m | G.LeftDvd a m ∧ G.LeftDvd b m}.Nonempty := ⟨Δ, h.leftDvd a, h.leftDvd b⟩
    ⟨_, Function.argminOn_mem ν _ hs, fun _ hd => Function.argminOn_le ν _ hd⟩
  refine ⟨m, hm.1, hm.2, fun c ha hb => ?_⟩
  obtain ⟨d, ⟨x, hx⟩, hdc, hd⟩ := h.exists_gcd m c
  have h1 := hmin d ⟨hd a hm.1 ha, hd b hm.2 hb⟩
  have h2 := hν d x m hx
  rw [h0 x (by omega), G.mul_one] at hx
  exact Option.some.inj hx ▸ hdc

/-- The **least common right multiple** of two elements of a Garside germ.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, Chapters V and VI) -/
noncomputable def lcm (h : G.IsGarside Δ) (a b : S) : S :=
  (h.exists_lcm a b).choose

end IsGarside

end Germ

end Published3
