import Canon.RepresentationTheory.Categorification.KLR.Diagram
import Mathlib.Tactic.LinearCombination

namespace KLR

variable {I : Type*} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  {D : C.RootDatum X Y}

/-- The cup `∅ → ((i, s), (i, -s))` with outer region `μ` encloses the region `λ = μ + s α_i`,
and its degree is `s⟨λ, α_i⟩ - d_i` with `d_i = ⟨α_i, α_i⟩ / 2`: the printed degree of a cup,
read with `λ` the enclosed region. This is the definition.
See more: Webster, *Knot invariants and higher representation theory*, p. 8, prose; (2.3a).
Catalogue: qt-def-grading-on-the-klr-2-category-quiver-hecke-algebra. -/
theorem Generator.degree_cup_inner (S : D.SymmetrizedForm) (μ : X) (i : I) (s : ℤˣ) :
    (Generator.cup i s).degree S μ = ((s : ℤ) : ℚ) * S.form (μ + (s : ℤ) • D.simpleRoot i)
      (D.simpleRoot i) - S.form (D.simpleRoot i) (D.simpleRoot i) / 2 := by
  rfl

/-- The cap `((i, s), (i, -s)) → ∅` with outer region `μ` encloses the region `λ = μ + s α_i`,
and its degree is `s⟨λ, α_i⟩ - d_i` with `d_i = ⟨α_i, α_i⟩ / 2`: the printed degree of a cap,
read with `λ` the enclosed region. This is the definition.
See more: Webster, *Knot invariants and higher representation theory*, p. 8, prose; (2.3a).
Catalogue: qt-def-grading-on-the-klr-2-category-quiver-hecke-algebra. -/
theorem Generator.degree_cap_inner (S : D.SymmetrizedForm) (μ : X) (i : I) (s : ℤˣ) :
    (Generator.cap i s).degree S μ = ((s : ℤ) : ℚ) * S.form (μ + (s : ℤ) • D.simpleRoot i)
      (D.simpleRoot i) - S.form (D.simpleRoot i) (D.simpleRoot i) / 2 := by
  rfl

end KLR
