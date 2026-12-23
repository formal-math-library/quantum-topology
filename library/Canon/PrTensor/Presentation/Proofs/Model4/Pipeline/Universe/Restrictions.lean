import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Diagram


/-!
# Restrictions in a diagram of categories of strings

The categories of strings at a level and two indices and the restriction functors between
them.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- The category of strings of length `b` of diagrams on `[a]` over `m` points. -/
abbrev cat (m a b : ℕ) : Cat.{w, w} := P.obj (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)

/-- Restriction along a map in the first direction. -/
abbrev restrA (m : ℕ) {a a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (b : ℕ) :
    P.cat m a b ⥤ P.cat m a' b :=
  (P.map (X := (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)) (Y := (SegalGamma.mk m, op ⦋a'⦌, op ⦋b⦌))
    (𝟙 _, f.op, 𝟙 _)).toFunctor

/-- Restriction along a map in the second direction. -/
abbrev restrB (m a : ℕ) {b b' : ℕ} (f : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    P.cat m a b ⥤ P.cat m a b' :=
  (P.map (X := (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)) (Y := (SegalGamma.mk m, op ⦋a⦌, op ⦋b'⦌))
    (𝟙 _, 𝟙 _, f.op)).toFunctor

/-- Restriction along a map of finite pointed sets. -/
abbrev restrGamma {m m' : ℕ} (f : SegalGamma.mk m ⟶ SegalGamma.mk m') (a b : ℕ) :
    P.cat m a b ⥤ P.cat m' a b :=
  (P.map (X := (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)) (Y := (SegalGamma.mk m', op ⦋a⦌, op ⦋b⦌))
    (f, 𝟙 _, 𝟙 _)).toFunctor

variable {P}

/-- The first component of a pair. -/
abbrev fstMap : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 := SegalGamma.proj 2 0

/-- The second component of a pair. -/
abbrev sndMap : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 := SegalGamma.proj 2 1

/-- The product of a pair. -/
abbrev mulMap : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 := ⟨fun _ : Fin 2 ↦ some (0 : Fin 1)⟩

/-- The unit map of pointed sets. -/
abbrev unitMap : SegalGamma.mk 0 ⟶ SegalGamma.mk 1 := ⟨fun i : Fin 0 ↦ i.elim0⟩

/-- A morphism of strings of length `1` of diagrams on an edge fixes its ends: its restrictions to
the two vertices in each direction are identities. -/
def FixesEnds {x y : P.cat 1 1 1} (u : x ⟶ y) : Prop :=
  ∀ i : Fin 2,
    HEq ((P.restrA 1 (SimplexCategory.δ i) 1).map u)
        (𝟙 ((P.restrA 1 (SimplexCategory.δ i) 1).obj x)) ∧
      HEq ((P.restrB 1 1 (SimplexCategory.δ i)).map u)
        (𝟙 ((P.restrB 1 1 (SimplexCategory.δ i)).obj x))

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
