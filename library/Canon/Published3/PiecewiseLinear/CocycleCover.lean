/-
The covering of a complex of glued tetrahedra that belongs to a simplicial 1-cocycle.
-/
import Canon.Published3.PiecewiseLinear.EdgeCocycle

/-!
# Coverings given by 1-cocycles

A simplicial 1-cocycle with values in an abelian group `A`, on a space glued from tetrahedra,
determines a regular covering with one sheet for each element of `A`. The covering is again glued
from tetrahedra, the copies `(t, s)` of the tetrahedra `t` with `s` in `A`, and `A` acts on it by
translations of `s`.

## Main definitions

* `IsEdgeCocycle.cover`: the covering, as a gluing of tetrahedra.
* `IsEdgeCocycle.proj`, `IsEdgeCocycle.translate`, `IsEdgeCocycle.deckAction`: the projection, the
  deck translations, and the action of the group by them.
-/

universe u v

namespace Published3

variable {τ : Type u} {A : Type v} [AddCommGroup A]

namespace IsEdgeCocycle

variable {g : TetrahedralGluing τ} {c : τ → Fin 4 → Fin 4 → A}

/-- The change of the sheet number on leaving a tetrahedron through the face `f`, computed from any
corner of the face, here from the corner `f.2 + 1`. -/
def shift (g : TetrahedralGluing τ) (c : τ → Fin 4 → Fin 4 → A) (f : τ × Fin 4) : A :=
  c f.1 0 (f.2 + 1) - c (g.partner f).1 0 (g.vertexMap f (f.2 + 1))

/-- The shift of the sheet may be computed from any corner of the face. -/
theorem shift_eq (hc : IsEdgeCocycle g c) {f : τ × Fin 4} {i : Fin 4} (hi : i ≠ f.2) :
    shift g c f = c f.1 0 i - c (g.partner f).1 0 (g.vertexMap f i) := by
  have h0 : f.2 + 1 ≠ f.2 := by generalize f.2 = a; revert a; decide
  have h1 := hc.glue_eq f _ i h0 hi
  have h2 := hc.add_eq f.1 0 (f.2 + 1) i
  have h3 := hc.add_eq (g.partner f).1 0 (g.vertexMap f (f.2 + 1)) (g.vertexMap f i)
  rw [shift, ← h2, ← h3, h1]
  abel

/-- The covering of the space of the gluing `g` that belongs to the 1-cocycle `c` with values in
`A`, as a gluing of tetrahedra. Over each tetrahedron `t` there is a copy `(t, s)` for every `s` in
`A`; faces are glued as in `g`, from the copy `s` to the copy with the number `s` plus the shift of
the face. The shift is such that the function with the value `s + c t 0 i` at the corner `i` of `(t,
s)` agrees at corners that are glued together.

See more: standard textbooks
Convention: `s` is the value of that function at the corner `0`, so the lift of an edge with value `a` leads from a vertex with value `v` to one with value `v + a`; it is a covering when no edge is glued to its own reverse, as in ordered gluings; else it may be branched over the midpoints of such edges. -/
def cover (hc : IsEdgeCocycle g c) : TetrahedralGluing (τ × A) where
  partner f := (((g.partner (f.1.1, f.2)).1, f.1.2 + shift g c (f.1.1, f.2)),
    (g.partner (f.1.1, f.2)).2)
  vertexMap f := g.vertexMap (f.1.1, f.2)
  partner_partner := by
    rintro ⟨⟨t, s⟩, a⟩
    have h : shift g c (g.partner (t, a)) = -shift g c (t, a) := by
      have h0 : a + 1 ≠ a := by revert a; decide
      have h1 : g.vertexMap (t, a) (a + 1) ≠ (g.partner (t, a)).2 := by
        rw [← g.vertexMap_self]; exact (g.vertexMap (t, a)).injective.ne h0
      rw [hc.shift_eq h1, hc.shift_eq (f := (t, a)) h0, g.partner_partner, g.vertexMap_partner]
      simp
    ext <;> simp [g.partner_partner, h]
  partner_ne := by
    rintro ⟨⟨t, s⟩, a⟩ h
    simp only [Prod.mk.injEq] at h
    exact g.partner_ne (t, a) (Prod.ext h.1.1 h.2)
  vertexMap_self f := g.vertexMap_self (f.1.1, f.2)
  vertexMap_partner f := g.vertexMap_partner (f.1.1, f.2)

/-- The projection of the covering that belongs to a 1-cocycle onto the space of the gluing: it
forgets the number of the sheet.

See more: standard textbooks -/
def proj (hc : IsEdgeCocycle g c) : hc.cover.space → g.space :=
  Quot.map (fun x => ⟨x.1.1, x.2⟩) fun _ _ ⟨a, h0, h1, h2⟩ => ⟨a, h0, congr_arg Prod.fst h1, h2⟩

/-- The deck translation by the element `b` of the group, on the covering that belongs to a
1-cocycle: it adds `b` to the number of the sheet.

See more: standard textbooks -/
def translate (hc : IsEdgeCocycle g c) (b : A) : hc.cover.space ≃ₜ hc.cover.space :=
  let add (b : A) : hc.cover.space → hc.cover.space :=
    Quot.map (fun x => ⟨(x.1.1, b + x.1.2), x.2⟩) fun _ _ ⟨a, h0, h1, h2⟩ =>
      ⟨a, h0, by simp [← h1, cover, add_assoc], h2⟩
  have h (b : A) : Continuous (add b) := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_sigma fun x =>
      continuous_sigmaMk (σ := fun _ : τ × A => stdSimplex ℝ (Fin 4)) (i := (x.1, b + x.2))
  { toFun := add b
    invFun := add (-b)
    left_inv := by rintro ⟨x⟩; simp [add, Quot.map]
    right_inv := by rintro ⟨x⟩; simp [add, Quot.map]
    continuous_toFun := h b
    continuous_invFun := h (-b) }

/-- The action of the group `A` on the covering that belongs to a 1-cocycle with values in `A`, by
deck translations.

See more: standard textbooks -/
instance deckAction (hc : IsEdgeCocycle g c) : AddAction A hc.cover.space where
  vadd b := hc.translate b
  zero_vadd := by
    rintro ⟨x⟩
    refine congr_arg (Quot.mk _) ?_
    simp
  add_vadd b b' := by
    rintro ⟨x⟩
    refine congr_arg (Quot.mk _) ?_
    simp [add_assoc]

end IsEdgeCocycle

end Published3
