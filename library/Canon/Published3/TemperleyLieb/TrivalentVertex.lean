/-
The trivalent vertices of Temperley–Lieb recoupling theory.
-/
import Canon.DAHA.GenusTwo.Macdonald
import Canon.TemperleyLieb.JonesWenzl
import Canon.TemperleyLieb.TensorIdeal

/-!
# Trivalent vertices

A trivalent vertex whose legs have the colours `a`, `b`, `c` stands for a combination of planar
diagrams: a leg of colour `a` is a bundle of `a` parallel strands through the Jones–Wenzl
idempotent `f_a`, and in the middle `i` strands join the legs `a` and `b`, `j` strands join `a` and
`c`, and `l` strands join `b` and `c`, without crossings.  So `a = i + j`, `b = i + l` and
`c = j + l`, which determines `i`, `j` and `l`; they exist when the triple `(a, b, c)` is
admissible.

## Main definitions

* `Published3.Recoupling.triad`: the crossingless diagram in the middle of the vertex.
* `Published3.Recoupling.vertex k δ a b c`: the vertex with the leg `c` at the bottom.
* `Published3.Recoupling.covertex k δ a b c`: the vertex with the leg `c` at the top.
-/

namespace Published3

namespace Recoupling

open CategoryTheory TemperleyLiebB

universe u

/-- The pairing of the triad: the first `j` bottom points are joined to the first `j` top points,
the other bottom points to the last top points, in their order, and the `2 i` top points in
between are joined in nested pairs. -/
def triadPartner {a b c : ℕ} (i j l : ℕ) (ha : i + j = a) (hb : i + l = b) (hc : j + l = c) :
    Fin c ⊕ Fin (a + b) → Fin c ⊕ Fin (a + b)
  | Sum.inl p =>
    if p < j then Sum.inr ⟨p, by omega⟩ else Sum.inr ⟨p + 2 * i, by omega⟩
  | Sum.inr p =>
    if h : p < j then Sum.inl ⟨p, by omega⟩
    else if h' : p < j + 2 * i then Sum.inr ⟨2 * j + 2 * i - 1 - p, by omega⟩
    else Sum.inl ⟨p - 2 * i, by omega⟩

/-- The pairing of the triad is crossingless. -/
theorem isDiagram_triadPartner {a b c : ℕ} (i j l : ℕ) (ha : i + j = a) (hb : i + l = b)
    (hc : j + l = c) : IsDiagram (triadPartner i j l ha hb hc) := by
  subst ha hb hc
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · by_cases h : p < j
      · simp [triadPartner, h]
      · simp only [triadPartner, h, if_false]
        rw [dif_neg (by omega), dif_neg (by omega)]
        simp
    · by_cases h : p < j
      · simp [triadPartner, h]
      · by_cases h' : p < j + 2 * i
        · simp only [triadPartner, h, h', dif_pos, dif_neg, not_false_eq_true]
          rw [dif_neg (by omega), dif_pos (by omega)]
          simp only [Sum.inr.injEq, Fin.mk.injEq]
          omega
        · simp only [triadPartner, h, h', dif_neg, not_false_eq_true]
          rw [if_neg (by omega)]
          simp only [Sum.inr.injEq, Fin.mk.injEq]
          omega
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩) <;> simp only [triadPartner] <;> split_ifs <;> simp
    omega
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩) (⟨r, hr⟩ | ⟨r, hr⟩) <;> simp only [triadPartner] <;>
      split_ifs <;> simp only [boundaryPos] <;> omega

/-- The triad of a trivalent vertex whose legs have `a`, `b` and `c` strands: the crossingless
diagram with `c` points on the bottom and `a + b` points on the top, the `a` strands of the first
leg to the left of the `b` strands of the second, in which `i` strands join the first two legs, `j`
strands join the legs `a` and `c`, and `l` strands join the legs `b` and `c`.  No strand returns to
its own leg, so `a = i + j`, `b = i + l` and `c = j + l`.

See more: cooke-samuelson-genus-two-skein p.7
See more: crane-kauffman-yetter-state-sum p.6
Convention: the leg `c` is drawn downwards and the legs `a` and `b` upwards; the three numbers of strands are arguments, which the colours determine. -/
def triad {a b c : ℕ} (i j l : ℕ) (ha : i + j = a) (hb : i + l = b) (hc : j + l = c) :
    Diagram c (a + b) :=
  ⟨triadPartner i j l ha hb hc, isDiagram_triadPartner i j l ha hb hc⟩

/-- In an admissible triple the halves of the sums `a + b - c`, `a + c - b` and `b + c - a` are
natural numbers of which any two add up to a member of the triple. -/
theorem strands_of_isAdmissible {a b c : ℕ} (h : GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c]) :
    (a + b - c) / 2 + (a + c - b) / 2 = a ∧ (a + b - c) / 2 + (b + c - a) / 2 = b ∧
      (a + c - b) / 2 + (b + c - a) / 2 = c := by
  obtain ⟨-, h, r, hr⟩ := h
  have h0 : (a : ℤ) ≤ b + c := h 0
  have h1 : (b : ℤ) ≤ c + a := h 1
  have h2 : (c : ℤ) ≤ a + b := h 2
  have hr' : (a : ℤ) + b + c = r + r := hr
  omega

variable (k : Type u) [CommRing k] (δ : k) (a b c : ℕ)

open Classical in
/-- The trivalent vertex of Temperley–Lieb recoupling theory with legs of the colours `a`, `b` and
`c`, as a morphism of the Temperley–Lieb category from `c` to `a + b`: for an admissible triple it
is the triad with `(a + b - c) / 2` strands between the legs `a` and `b`, `(a + c - b) / 2` strands
between `a` and `c`, and `(b + c - a) / 2` strands between `b` and `c`, composed with the
Jones–Wenzl element on the strands of each leg.

See more: cooke-samuelson-genus-two-skein p.7
See more: crane-kauffman-yetter-state-sum p.6
Convention: the leg `c` is drawn downwards and the legs `a` and `b` upwards, `a` on the left; a vertex whose triple is not admissible is zero; the loop value is any element `δ` of a commutative ring, the sources take `-A ^ 2 - A ^ (-2)`. -/
noncomputable def vertex : TLCat.obj k δ c ⟶ TLCat.obj k δ (a + b) :=
  if h : GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c] then
    (jonesWenzl k δ c : TLCat.obj k δ c ⟶ TLCat.obj k δ c) ≫
      (Finsupp.single (triad ((a + b - c) / 2) ((a + c - b) / 2) ((b + c - a) / 2)
        (strands_of_isAdmissible h).1 (strands_of_isAdmissible h).2.1
        (strands_of_isAdmissible h).2.2) 1 : TLCat.obj k δ c ⟶ TLCat.obj k δ (a + b)) ≫
      tensorHom (jonesWenzl k δ a) (jonesWenzl k δ b)
  else 0

/-- The trivalent vertex of Temperley–Lieb recoupling theory with legs of the colours `a`, `b` and
`c`, drawn upside down: the reflection of `vertex` in a horizontal line, a morphism of the
Temperley–Lieb category from `a + b` to `c`.

See more: cooke-samuelson-genus-two-skein p.7
See more: crane-kauffman-yetter-state-sum p.6
Convention: the leg `c` is drawn upwards and the legs `a` and `b` downwards, `a` on the left; a vertex whose triple is not admissible is zero; the loop value is any element `δ` of a commutative ring, the sources take `-A ^ 2 - A ^ (-2)`. -/
noncomputable def covertex : TLCat.obj k δ (a + b) ⟶ TLCat.obj k δ c :=
  flipLin (vertex k δ a b c)

end Recoupling

end Published3
