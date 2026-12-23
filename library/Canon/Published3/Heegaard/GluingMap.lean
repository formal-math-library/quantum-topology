/-
The gluing map of a Heegaard splitting whose handlebodies are parametrised.
-/
import Canon.Manifold3.Handlebody

/-!
# The gluing map of a Heegaard splitting

A Heegaard splitting of genus `g` of a space `M` is often given by a homeomorphism `S` of the
boundary surface of the standard handlebody `H_g` and by an identification of `M` with
`H_g ∪_S H_g`, the two copies of `H_g` glued along their boundary surfaces by `S`. The
identification amounts to two embeddings `φ₁` and `φ₂` of `H_g` into `M`.

## Main definitions

* `Published3.Heegaard.IsGluingMap φ₁ φ₂ S`: the space is glued by `S` from the two copies of
  the handlebody that `φ₁` and `φ₂` embed.
-/

namespace Published3.Heegaard

open Manifold3

/-- The homeomorphism `S` of the boundary surface of the standard handlebody `H_g` of genus `g`
is the *gluing map* of the splitting of the space `M` into the handlebodies `φ₁` and `φ₂`: the
space is `H_g ∪_S H_g`, with `φ₁` and `φ₂` as the embeddings of the two factors. That is, `M` is
the quotient of the disjoint union of two copies of `H_g` in which every boundary point `x` of the
first copy is identified with the boundary point `S x` of the second, and no other two points
are.

See more: korinman-stated-skein-survey p.39 ; entries p.9057 ; thurston-gt3m-notes p.11
Convention: `S` leads from the boundary of the first handlebody to that of the second, so `φ₂ (S x) = φ₁ x`; the splitting comes with the parametrisations `φ₁` and `φ₂`, on which `S` depends; `S` may be any homeomorphism, so the space may be non-orientable. -/
structure IsGluingMap {M : Type*} [TopologicalSpace M] {g : ℕ} (φ₁ φ₂ : handlebody g → M)
    (S : frontier (handlebody g) ≃ₜ frontier (handlebody g)) : Prop where
  /-- The space is a quotient of the disjoint union of the two copies. -/
  isQuotientMap : Topology.IsQuotientMap (Sum.elim φ₁ φ₂)
  /-- No two points of the first copy are identified. -/
  injective_inl : Function.Injective φ₁
  /-- No two points of the second copy are identified. -/
  injective_inr : Function.Injective φ₂
  /-- A point `x` of the first copy is identified with a point `y` of the second exactly when it
  lies on the boundary and `y = S x`. -/
  inl_eq_inr_iff (x y : handlebody g) : φ₁ x = φ₂ y ↔
    ∃ h : (x : ℂ × ℝ) ∈ frontier (handlebody g), (S ⟨x, h⟩ : ℂ × ℝ) = y

end Published3.Heegaard
