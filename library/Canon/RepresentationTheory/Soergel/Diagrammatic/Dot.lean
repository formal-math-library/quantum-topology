import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory

/-!
# Dots of the Soergel calculus

In the diagrammatic Bott–Samelson category of a realization, every colour `s` contributes two
generating morphisms of degree one, a strand of colour `s` that stops in a dot: the end dot
`B_s(n) ⟶ B_∅(n + 1)` and the start dot `B_∅(n) ⟶ B_s(n + 1)`.

## Main definitions

* `DiagrammaticBottSamelsonCategory.IsDot f`: the morphism `f` is a dot.
-/

noncomputable section

open Module CategoryTheory

namespace CoxeterMatrix.Realization.DiagrammaticBottSamelsonCategory

variable {B : Type*} [Finite B] {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W} {hb : P.IsBalanced}
  {hd : P.IsDemazureSurjective}

/-- The end dot of colour `s`, from `B_s(n)` to `B_∅(n + 1)`: the graph with a single strand of
colour `s`, which comes from the bottom and stops. -/
def endDot (s : B) (n : ℤ) :
    (mk [s] n : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ mk [] (n + 1) :=
  homMk _ _ (Realization.word [⟨[], .endDot s, []⟩]) (Realization.word_mem (by
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]))

/-- The start dot of colour `s`, from `B_∅(n)` to `B_s(n + 1)`: the graph with a single strand of
colour `s`, which begins inside and goes out through the top. -/
def startDot (s : B) (n : ℤ) :
    (mk [] n : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ mk [s] (n + 1) :=
  homMk _ _ (Realization.word [⟨[], .startDot s, []⟩]) (Realization.word_mem (by
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]))

/-- A morphism of the diagrammatic category is a *dot* when, for some colour `s` and some shift
`n`, it is one of the two generators of degree one drawn as a single `s`-coloured strand stopping
in a dot: the end dot `B_s(n) ⟶ B_∅(n + 1)`, whose source is the sequence `s` and whose target is
the empty sequence, the unit of the tensor product, or the start dot `B_∅(n) ⟶ B_s(n + 1)`, the
other way round.

See more: elias-khovanov-diagrammatics-soergel p.16
See more: elias-khovanov-diagrammatics-soergel p.17
See more: elias-khovanov-diagrammatics-soergel p.16
Convention: the category is that of a balanced Demazure surjective realization of any Coxeter system, the source's being in type A; as objects carry a shift, the degree one of a dot is the difference of the shifts of its target and its source. -/
inductive IsDot : ∀ {X Y : DiagrammaticBottSamelsonCategory P cs hb hd}, (X ⟶ Y) → Prop
  /-- An end dot is a dot. -/
  | endDot (s : B) (n : ℤ) : IsDot (endDot s n)
  /-- A start dot is a dot. -/
  | startDot (s : B) (n : ℤ) : IsDot (startDot s n)

end CoxeterMatrix.Realization.DiagrammaticBottSamelsonCategory

end
