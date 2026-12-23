/-
The closed 2-cell of an open book with planar page in the data of a modular object.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Open books with planar page

Let `D` be the data of a modular object in a symmetric monoidal bicategory.  The product of `n`
factors of the object `A` is a 1-cell `A ⊗ (A ⊗ (⋯ ⊗ 1)) → A`; for the circle it is the sphere
with `n` holes on one side and one hole on the other.  It has an adjoint on both sides, made of
the comultiplication and the counit.  A 2-cell `b` on the product of `n` factors so has a trace,
a 2-cell on the identity of `A`, which closes up between the unit and the counit to a 2-cell on
the identity of the unit object.  For the circle this is the open book whose page is the sphere
with `n` holes and whose monodromy is `b`.

The framed pure braids of `n` strands act on the product of `n` factors.  They are made of the
twist of one factor and of the twist of the product of two neighbours by composition, inversion
and conjugation with the half twists that exchange two neighbours.

## Main definitions

* `PlanarBook.power D n`, `PlanarBook.product D n`: the `n`-th power of `A` and the product.
* `PlanarBook.coproduct D n`, `PlanarBook.split D n`, `PlanarBook.join D n`: the adjoint, the
  unit on the one side and the counit on the other.
* `PlanarBook.traceCell D b`, `PlanarBook.closed D b`: the trace of a 2-cell on the product and the
  closed 2-cell.
* `PlanarBook.halfTwist D n i`: the half twist of the factors `i` and `i + 1`.
* `PlanarBook.Monodromy n`: the expressions of framed pure braids, and `Monodromy.cell D`, their
  action on the product.
-/

universe w v u

open CategoryTheory Bicategory
open BordismPresentation (dataHom)
open RibbonGen₁ (A one Δ)

namespace FurtherProofs.PlanarBook

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The binary word `A ⊗ (A ⊗ (⋯ ⊗ 1))` with `n` letters. -/
def powerWord : ℕ → FreeMonoidalCategory PUnit.{1}
  | 0 => .unit
  | n + 1 => A.tensor (powerWord n)

/-- The product of `n` factors, as a sentence in the generators. -/
def productSentence : ∀ n, BinarySentence RibbonGen₁.{0} (powerWord n) A
  | 0 => RibbonGen₁.u
  | n + 1 => RibbonGen₁.m.comp ((one A).tensor (productSentence n))

/-- The coproduct with `n` factors, as a sentence in the generators. -/
def coproductSentence : ∀ n, BinarySentence RibbonGen₁.{0} A (powerWord n)
  | 0 => RibbonGen₁.e
  | n + 1 => ((one A).tensor (coproductSentence n)).comp Δ

/-- The `n`-th power `A ⊗ (A ⊗ (⋯ ⊗ 1))` of the object of the data. -/
def power (n : ℕ) : N.carrier :=
  N.evalWord (fun _ => D.obj) (powerWord n)

/-- The product of `n` factors. -/
def product (n : ℕ) : power D n ⟶ D.obj :=
  N.evalSentence (fun _ => D.obj) (dataHom D) (productSentence n)

/-- The coproduct with `n` factors, the adjoint of the product. -/
def coproduct (n : ℕ) : D.obj ⟶ power D n :=
  N.evalSentence (fun _ => D.obj) (dataHom D) (coproductSentence n)

/-- The 2-cell from the identity to the coproduct followed by the product. -/
def split : ∀ n, 𝟙 D.obj ⟶ coproduct D n ≫ product D n
  | 0 => D.muDagger
  | n + 1 => D.epsilonDagger ⊗≫
      D.comul ◁ N.monoidal.leftTensorUnit D.obj (split n) ▷ D.mul ⊗≫
        𝟙 ((D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) (coproduct D n)) ≫
          N.monoidal.tensorHom (𝟙 D.obj) (product D n) ≫ D.mul)

/-- The 2-cell from the coproduct followed by the product to the identity. -/
def join : ∀ n, coproduct D n ≫ product D n ⟶ 𝟙 D.obj
  | 0 => D.mu
  | n + 1 => 𝟙 ((D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) (coproduct D n)) ≫
        N.monoidal.tensorHom (𝟙 D.obj) (product D n) ≫ D.mul) ⊗≫
      D.comul ◁ N.monoidal.leftTensorCounit D.obj (join n) ▷ D.mul ⊗≫ D.epsilon

section Closed

variable {n : ℕ}

/-- The trace of a 2-cell on the product of `n` factors, a 2-cell on the identity of the
object. -/
def traceCell (b : product D n ⟶ product D n) : 𝟙 D.obj ⟶ 𝟙 D.obj :=
  split D n ≫ coproduct D n ◁ b ≫ join D n

/-- The 2-cell on the identity of the unit object of a 2-cell on the identity of the object,
between the unit and the counit. -/
def close (c : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    𝟙 N.monoidal.tensorUnit.unit ⟶ 𝟙 N.monoidal.tensorUnit.unit :=
  D.nu ⊗≫ D.unit ◁ c ▷ D.counit ⊗≫ D.nuDagger

/-- **The closed 2-cell of the open book** with the monodromy `b` on the product of `n`
factors. -/
def closed (b : product D n ⟶ product D n) :
    𝟙 N.monoidal.tensorUnit.unit ⟶ 𝟙 N.monoidal.tensorUnit.unit :=
  close D (traceCell D b)

/-- An invertible 2-cell on the product of `n` factors as one on the product with one more factor
in front. -/
def lift (b : product D n ≅ product D n) : product D (n + 1) ≅ product D (n + 1) :=
  whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl (𝟙 D.obj)) b) D.mul

end Closed

/-! ### The first two factors -/

section First

variable {P : N.carrier} (F : P ⟶ D.obj)

/-- The product of two factors and the value of `F`, bracketed to the right. -/
abbrev rightComb : N.monoidal.tensorObj D.obj (N.monoidal.tensorObj D.obj P) ⟶ D.obj :=
  N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom (𝟙 D.obj) F ≫ D.mul) ≫ D.mul

/-- The product of two factors and the value of `F`, bracketed to the left. -/
abbrev leftComb : N.monoidal.tensorObj (N.monoidal.tensorObj D.obj D.obj) P ⟶ D.obj :=
  N.monoidal.tensorHom D.mul F ≫ D.mul

/-- The two bracketings agree after the associativity equivalence. -/
def regroup : N.monoidal.assocApp D.obj D.obj P ≫ rightComb D F ≅ leftComb D F :=
  whiskerLeftIso _ (whiskerRightIso
      (N.monoidal.tensorCompLeft D.obj (N.monoidal.tensorHom (𝟙 D.obj) F) D.mul) D.mul) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (N.monoidal.assocNat (𝟙 D.obj) (𝟙 D.obj) F).symm
      (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ D.assoc.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso
      (tensorator N.monoidal.tensor (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj)) D.mul F
          (𝟙 D.obj) ≪≫
        N.monoidal.tensorHomIso
          (whiskerRightIso (N.monoidal.tensorIdIso D.obj D.obj) D.mul ≪≫ λ_ D.mul) (ρ_ F))
      D.mul

/-- The product bracketed to the right is the one bracketed to the left, read through the inverse
associativity equivalence. -/
def ungroup : rightComb D F ≅ N.monoidal.assocInvApp D.obj D.obj P ≫ leftComb D F :=
  (λ_ _).symm ≪≫ whiskerRightIso (N.monoidal.assocCounitIso D.obj D.obj P).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (regroup D F)

/-- The exchange of the first two factors. -/
def swapFirst (P : N.carrier) : N.monoidal.tensorObj D.obj (N.monoidal.tensorObj D.obj P) ⟶
    N.monoidal.tensorObj D.obj (N.monoidal.tensorObj D.obj P) :=
  N.monoidal.assocInvApp D.obj D.obj P ≫
    N.monoidal.tensorHom (N.symmetric.braiding.bApp D.obj D.obj) (𝟙 P) ≫
      N.monoidal.assocApp D.obj D.obj P

/-- The half twist of the first two factors, by the braiding. -/
def halfTwistFirst : rightComb D F ≅ swapFirst D P ≫ rightComb D F :=
  ungroup D F ≪≫ whiskerLeftIso _
      (whiskerRightIso (N.monoidal.tensorHomIso D.braid (λ_ F).symm ≪≫
        (tensorator N.monoidal.tensor (N.symmetric.braiding.bApp D.obj D.obj) D.mul (𝟙 P) F).symm)
          D.mul ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (regroup D F).symm ≪≫ (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm

/-- The twist of the product of the first two factors. -/
def pairTwistFirst : rightComb D F ≅ rightComb D F :=
  ungroup D F ≪≫ whiskerLeftIso _ (whiskerRightIso (N.monoidal.tensorHomIso
      ((ρ_ D.mul).symm ≪≫ whiskerLeftIso D.mul D.twist ≪≫ ρ_ D.mul) (Iso.refl F)) D.mul) ≪≫
    (ungroup D F).symm

end First

/-! ### Braids -/

/-- The exchange of the factors `i` and `i + 1`, as a sentence in the generators. -/
def swapSentence : ∀ n, Fin n →
    BinarySentence RibbonGen₁.{0} (powerWord (n + 1)) (powerWord (n + 1))
  | 0, i => i.elim0
  | n + 1, i => Fin.cases
      (((BinarySentence.word (.sym (.assoc A A (powerWord n)))).comp
        (RibbonGen₁.σ.tensor (one (powerWord n)))).comp (.word (.symInv (.assoc A A (powerWord n)))))
      (fun j => (one A).tensor (swapSentence n j)) i

/-- The exchange of the factors `i` and `i + 1`. -/
def swap (n : ℕ) (i : Fin n) : power D (n + 1) ⟶ power D (n + 1) :=
  N.evalSentence (fun _ => D.obj) (dataHom D) (swapSentence n i)

/-- The half twist of the factors `i` and `i + 1`. -/
def halfTwist : ∀ n (i : Fin n), product D (n + 1) ≅ swap D n i ≫ product D (n + 1)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (halfTwistFirst D (product D n))
      (fun j => whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl (𝟙 D.obj)) (halfTwist n j) ≪≫
        N.monoidal.tensorCompLeft D.obj (swap D n j) (product D (n + 1))) D.mul ≪≫ α_ _ _ _) i

/-- The twist of the product of the factors `i` and `i + 1`. -/
def pairTwist : ∀ n, Fin n → (product D (n + 1) ≅ product D (n + 1))
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (pairTwistFirst D (product D n)) (fun j => lift D (pairTwist n j)) i

/-- The twist of the factor `i`. -/
def factorTwist : ∀ n, Fin n → (product D n ≅ product D n)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases
      (whiskerRightIso (N.monoidal.tensorHomIso D.twist (Iso.refl (product D n))) D.mul)
      (fun j => lift D (factorTwist n j)) i

/-- Expressions of the framed pure braids of `n + 1` strands.  The conjugates by the inverse half
twists need no symbol, since the square of a half twist is pure. -/
inductive Monodromy (n : ℕ) : Type
  /-- One full turn of the framing of one strand. -/
  | twist (i : Fin (n + 1))
  /-- One full turn of the ribbon of two neighbours. -/
  | pair (i : Fin n)
  /-- The composite. -/
  | comp (b c : Monodromy n)
  /-- The inverse. -/
  | inv (b : Monodromy n)
  /-- The conjugate by a half twist of two neighbours. -/
  | conj (i : Fin n) (b : Monodromy n)

/-- The action of a framed pure braid on the product. -/
def Monodromy.cell {n : ℕ} : Monodromy n → (product D (n + 1) ≅ product D (n + 1))
  | twist i => factorTwist D (n + 1) i
  | pair i => pairTwist D n i
  | comp b c => b.cell ≪≫ c.cell
  | inv b => b.cell.symm
  | conj i b => halfTwist D n i ≪≫ whiskerLeftIso (swap D n i) b.cell ≪≫ (halfTwist D n i).symm

end FurtherProofs.PlanarBook
