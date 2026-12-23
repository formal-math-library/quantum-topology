/-
The closed 2-cell of an open book as the value of a paragraph.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Paragraphs
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Cells

/-!
# The paragraph of an open book

The closed 2-cell of an open book with planar page is made of the data by the operations of the
symmetric monoidal bicategory, so it is the value of a paragraph in the generators of the modular
presentation.  The paragraph depends on the expression of the monodromy alone, and has this value
for all data.

## Main definitions

* `PlanarBook.Monodromy.paragraphs`: the action of a framed pure braid on the product and its
  inverse, as paragraphs.
* `PlanarBook.closedPara b`: the open book with the monodromy `b`, as a paragraph.

## Main results

* `PlanarBook.Monodromy.hasValue`, `PlanarBook.dataValue_closedPara`: their values.
-/

universe w v u₁

open CategoryTheory Bicategory BordismPresentation
open BordismPresentation.MappingClass (dataValue_seq dataValue_whiskerLeft dataValue_whiskerRight)
open BordismPresentation.StandardPiece ParagraphCalculus RibbonGen₁ RibbonGen₂

noncomputable section

namespace FurtherProofs.PlanarBook

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}
  {a b c a' b' : FreeMonoidalCategory PUnit.{1}}

/-! ### Pairs of paragraphs -/

section Pairs

variable {f g : BinarySentence RibbonGen₁.{0} a b} {f' g' : BinarySentence RibbonGen₁.{0} a' b'}

/-- The tensor product of two pairs. -/
abbrev pairTensor (x : Pair f g) (y : Pair f' g') : Pair (f.tensor f') (g.tensor g') :=
  (x.1.tensor y.1, x.2.tensor y.2)

/-- The pair of identities. -/
abbrev pairId (f : BinarySentence RibbonGen₁.{0} a b) : Pair f f :=
  (.idCell f, .idCell f)

/-- The pair of a structure symbol. -/
abbrev pairSym (x : BinaryWord₂.Symbol RibbonGen₁.{0} f g) : Pair f g :=
  (.ofSym x, .ofSymInv x)

/-- The value of a tensor product of pairs. -/
theorem hasValue_tensor {x : Pair f g} {y : Pair f' g'} {i j} (hx : HasValue D x i)
    (hy : HasValue D y j) : HasValue D (pairTensor x y) (N.monoidal.tensorHomIso i j) :=
  ⟨congrArg₂ (tensorMap₂ N.monoidal.tensor) hx.1 hy.1,
    congrArg₂ (tensorMap₂ N.monoidal.tensor) hx.2 hy.2⟩

/-- The value of the pair of identities. -/
theorem hasValue_id (f : BinarySentence RibbonGen₁.{0} a b) :
    HasValue D (pairId f) (Iso.refl (value D f)) :=
  ⟨rfl, rfl⟩

/-- The value of the pair of a structure symbol. -/
theorem hasValue_sym (x : BinaryWord₂.Symbol RibbonGen₁.{0} f g) :
    HasValue D (pairSym x) (N.evalSymbol₂ (fun _ => D.obj) (dataHom D) x) :=
  ⟨rfl, rfl⟩

end Pairs

/-- The identity of `A` with a composite, as a composite. -/
abbrev pairTensorComp (x : BinarySentence RibbonGen₁.{0} a b)
    (y : BinarySentence RibbonGen₁.{0} b c) :
    Pair ((one A).tensor (y.comp x)) (((one A).tensor y).comp ((one A).tensor x)) :=
  (tensorCompLeftHom A x y, tensorCompLeftInv A x y)

/-- Its value. -/
theorem hasValue_tensorComp (x : BinarySentence RibbonGen₁.{0} a b)
    (y : BinarySentence RibbonGen₁.{0} b c) :
    HasValue D (pairTensorComp x y)
      (N.monoidal.tensorCompLeft D.obj (value D x) (value D y)) :=
  ⟨rfl, rfl⟩

/-! ### The first two factors -/

section First

variable (S : BinarySentence RibbonGen₁.{0} a A)

/-- The product of two factors and the value of `S`, bracketed to the right. -/
abbrev rightSentence : BinarySentence RibbonGen₁.{0} (A.tensor (A.tensor a)) A :=
  m.comp ((one A).tensor (m.comp ((one A).tensor S)))

/-- The product of two factors and the value of `S`, bracketed to the left. -/
abbrev leftSentence : BinarySentence RibbonGen₁.{0} ((A.tensor A).tensor a) A :=
  m.comp (m.tensor S)

/-- The structure symbol `α_{A,A,a}`. -/
abbrev assocSentence (a : FreeMonoidalCategory PUnit.{1}) :
    BinarySentence RibbonGen₁.{0} ((A.tensor A).tensor a) (A.tensor (A.tensor a)) :=
  .word (.sym (.assoc A A a))

/-- The formal inverse of the structure symbol `α_{A,A,a}`. -/
abbrev assocInvSentence (a : FreeMonoidalCategory PUnit.{1}) :
    BinarySentence RibbonGen₁.{0} (A.tensor (A.tensor a)) ((A.tensor A).tensor a) :=
  .word (.symInv (.assoc A A a))

/-- The paragraphs of `regroup`. -/
def regroupPair : Pair ((rightSentence S).comp (assocSentence a)) (leftSentence S) :=
  pairTrans (pairBefore (assocSentence a)
      (pairAfter (pairTensorComp ((one A).tensor S) m) m)) <|
  pairTrans (pairBefore (assocSentence a) (pairAssoc _ _ _)) <|
  pairTrans (pairAssoc _ _ _).swap <|
  pairTrans (pairAfter (pairSym (.assocNat (one A) (one A) S)) (m.comp ((one A).tensor m))) <|
  pairTrans (pairAssoc _ _ _) <|
  pairTrans (pairBefore (((one A).tensor (one A)).tensor S)
    (.ofGen .alphaInv, .ofGen .alpha)) <|
  pairTrans (pairAssoc _ _ _).swap <|
  pairAfter (pairTrans (pairSym (.tensorator _ _ _ _))
    (pairTensor (pairTrans (pairAfter (pairSym (.tensorUnit A A)).swap m) (pairLeftUnit m))
      (pairRightUnit S))) m

/-- Their value. -/
theorem hasValue_regroup : HasValue D (regroupPair S) (regroup D (value D S)) :=
  (((hasValue_tensorComp ((one A).tensor S) m).after m).before (assocSentence a)).trans <|
  ((hasValue_assoc D _ _ _).before (assocSentence a)).trans <|
  (hasValue_assoc D _ _ _).symm.trans <|
  ((hasValue_sym (.assocNat (one A) (one A) S)).after (m.comp ((one A).tensor m))).trans <|
  (hasValue_assoc D _ _ _).trans <|
  (HasValue.before (((one A).tensor (one A)).tensor S)
    (x := (.ofGen .alphaInv, .ofGen .alpha)) (i := D.assoc.symm) ⟨rfl, rfl⟩).trans <|
  (hasValue_assoc D _ _ _).symm.trans <|
  ((hasValue_sym (.tensorator _ _ _ _)).trans
    (hasValue_tensor (((hasValue_sym (.tensorUnit A A)).symm.after m).trans
      (hasValue_leftUnit D m)) (hasValue_rightUnit D S))).after m

/-- The paragraphs of `ungroup`. -/
def ungroupPair : Pair (rightSentence S) ((leftSentence S).comp (assocInvSentence a)) :=
  pairTrans (pairLeftUnit (rightSentence S)).swap <|
  pairTrans (pairAfter (pairSym (.counit (.assoc A A a))).swap (rightSentence S)) <|
  pairTrans (pairAssoc _ _ _) <|
  pairBefore (assocInvSentence a) (regroupPair S)

/-- Their value. -/
theorem hasValue_ungroup : HasValue D (ungroupPair S) (ungroup D (value D S)) :=
  (hasValue_leftUnit D (rightSentence S)).symm.trans <|
  ((hasValue_sym (.counit (.assoc A A a))).symm.after (rightSentence S)).trans <|
  (hasValue_assoc D _ _ _).trans <|
  (hasValue_regroup S).before (assocInvSentence a)

/-- The exchange of the first two factors. -/
abbrev swapFirstSentence (a : FreeMonoidalCategory PUnit.{1}) :
    BinarySentence RibbonGen₁.{0} (A.tensor (A.tensor a)) (A.tensor (A.tensor a)) :=
  ((assocSentence a).comp (σ.tensor (one a))).comp (assocInvSentence a)

/-- The paragraphs of `halfTwistFirst`. -/
def halfTwistFirstPair : Pair (rightSentence S) ((rightSentence S).comp (swapFirstSentence a)) :=
  pairTrans (ungroupPair S) <|
  pairTrans (pairBefore (assocInvSentence a) <|
    pairTrans (pairAfter (pairTrans (pairTensor (.ofGen .beta, .ofGen .betaInv)
      (pairLeftUnit S).swap) (pairSym (.tensorator m S σ (one a))).swap) m) <|
    pairTrans (pairAssoc _ _ _) <|
    pairTrans (pairBefore (σ.tensor (one a)) (regroupPair S).swap) (pairAssoc _ _ _).swap) <|
  (pairAssoc _ _ _).swap

/-- Their value. -/
theorem hasValue_halfTwistFirst :
    HasValue D (halfTwistFirstPair S) (halfTwistFirst D (value D S)) :=
  (hasValue_ungroup S).trans <|
  (HasValue.before (assocInvSentence a) <|
    ((((hasValue_tensor (x := (.ofGen .beta, .ofGen .betaInv)) (i := D.braid) ⟨rfl, rfl⟩
      (hasValue_leftUnit D S).symm).trans
        (hasValue_sym (.tensorator m S σ (one a))).symm).after m).trans <|
    (hasValue_assoc D _ _ _).trans <|
    ((hasValue_regroup S).symm.before (σ.tensor (one a))).trans
      (hasValue_assoc D _ _ _).symm)).trans <|
  (hasValue_assoc D _ _ _).symm

/-- The paragraphs of `pairTwistFirst`. -/
def pairTwistFirstPair : Pair (rightSentence S) (rightSentence S) :=
  pairTrans (ungroupPair S) <|
  pairTrans (pairBefore (assocInvSentence a) <| pairAfter (pairTensor
    (pairTrans (pairRightUnit m).swap <|
      pairTrans (pairBefore m (.ofGen .theta, .ofGen .thetaInv)) (pairRightUnit m))
    (pairId S)) m) <|
  (ungroupPair S).swap

/-- Their value. -/
theorem hasValue_pairTwistFirst :
    HasValue D (pairTwistFirstPair S) (pairTwistFirst D (value D S)) :=
  (hasValue_ungroup S).trans <|
  (HasValue.before (assocInvSentence a) <| HasValue.after (hasValue_tensor
    ((hasValue_rightUnit D m).symm.trans <|
      (HasValue.before m (x := (.ofGen .theta, .ofGen .thetaInv)) (i := D.twist)
        ⟨rfl, rfl⟩).trans (hasValue_rightUnit D m))
    (hasValue_id S)) m).trans <|
  (hasValue_ungroup S).symm

end First

/-! ### Braids -/

/-- The paragraphs of `lift`. -/
abbrev liftPair {n : ℕ} (x : Pair (productSentence n) (productSentence n)) :
    Pair (productSentence (n + 1)) (productSentence (n + 1)) :=
  pairAfter (pairTensor (pairId (one A)) x) m

/-- Their value. -/
theorem hasValue_lift {n : ℕ} {x : Pair (productSentence n) (productSentence n)}
    {b : product D n ≅ product D n} (hx : HasValue D x b) : HasValue D (liftPair x) (lift D b) :=
  (hasValue_tensor (hasValue_id (one A)) hx).after m

/-- The paragraphs of `halfTwist`. -/
def halfTwistPair : ∀ n (i : Fin n),
    Pair (productSentence (n + 1)) ((productSentence (n + 1)).comp (swapSentence n i))
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (halfTwistFirstPair (productSentence n))
      (fun j => pairTrans (pairAfter (pairTrans (pairTensor (pairId (one A)) (halfTwistPair n j))
        (pairTensorComp (swapSentence n j) (productSentence (n + 1)))) m) (pairAssoc _ _ _)) i

/-- Their value. -/
theorem hasValue_halfTwist : ∀ n (i : Fin n), HasValue D (halfTwistPair n i) (halfTwist D n i)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (hasValue_halfTwistFirst (productSentence n))
      (fun j => ((((hasValue_tensor (hasValue_id (one A)) (hasValue_halfTwist n j)).trans
        (hasValue_tensorComp (swapSentence n j) (productSentence (n + 1)))).after m).trans
          (hasValue_assoc D _ _ _))) i

/-- The paragraphs of `pairTwist`. -/
def pairTwistPair : ∀ n, Fin n → Pair (productSentence (n + 1)) (productSentence (n + 1))
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (pairTwistFirstPair (productSentence n))
      (fun j => liftPair (pairTwistPair n j)) i

/-- Their value. -/
theorem hasValue_pairTwist : ∀ n (i : Fin n), HasValue D (pairTwistPair n i) (pairTwist D n i)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (hasValue_pairTwistFirst (productSentence n))
      (fun j => hasValue_lift (hasValue_pairTwist n j)) i

/-- The paragraphs of `factorTwist`. -/
def factorTwistPair : ∀ n, Fin n → Pair (productSentence n) (productSentence n)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases
      (pairAfter (pairTensor (.ofGen .theta, .ofGen .thetaInv) (pairId (productSentence n))) m)
      (fun j => liftPair (factorTwistPair n j)) i

/-- Their value. -/
theorem hasValue_factorTwist : ∀ n (i : Fin n), HasValue D (factorTwistPair n i) (factorTwist D n i)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases
      ((hasValue_tensor (x := (.ofGen .theta, .ofGen .thetaInv)) (i := D.twist) ⟨rfl, rfl⟩
        (hasValue_id (productSentence n))).after m)
      (fun j => hasValue_lift (hasValue_factorTwist n j)) i

/-- The paragraphs of a framed pure braid. -/
def Monodromy.paragraphs {n : ℕ} :
    Monodromy n → Pair (productSentence (n + 1)) (productSentence (n + 1))
  | .twist i => factorTwistPair (n + 1) i
  | .pair i => pairTwistPair n i
  | .comp b c => pairTrans b.paragraphs c.paragraphs
  | .inv b => b.paragraphs.swap
  | .conj i b => pairTrans (halfTwistPair n i) <|
      pairTrans (pairBefore (swapSentence n i) b.paragraphs) (halfTwistPair n i).swap

/-- Their value. -/
theorem Monodromy.hasValue {n : ℕ} : ∀ b : Monodromy n, HasValue D b.paragraphs (b.cell D)
  | .twist i => hasValue_factorTwist (n + 1) i
  | .pair i => hasValue_pairTwist n i
  | .comp b c => b.hasValue.trans c.hasValue
  | .inv b => b.hasValue.symm
  | .conj i b => (hasValue_halfTwist n i).trans <|
      (b.hasValue.before (swapSentence n i)).trans (hasValue_halfTwist n i).symm

/-! ### The closed cell -/

/-- The value of `leftTensorUnit`. -/
theorem dataValue_leftTensorUnit {f : BinarySentence RibbonGen₁.{0} a b}
    {g : BinarySentence RibbonGen₁.{0} b a} (x : Paragraph RibbonGen₂.{0} (one a) (g.comp f)) :
    dataValue D (leftTensorUnit A x) = N.monoidal.leftTensorUnit D.obj (dataValue D x) := by
  unfold leftTensorUnit
  rw [dataValue_seq, dataValue_seq]
  rfl

/-- The value of `leftTensorCounit`. -/
theorem dataValue_leftTensorCounit {f : BinarySentence RibbonGen₁.{0} a b}
    {g : BinarySentence RibbonGen₁.{0} b a} (x : Paragraph RibbonGen₂.{0} (g.comp f) (one a)) :
    dataValue D (leftTensorCounit A x) = N.monoidal.leftTensorCounit D.obj (dataValue D x) := by
  unfold leftTensorCounit
  rw [dataValue_seq, dataValue_seq]
  rfl

/-- One factor more in `split`, with the coherence cells written out. -/
theorem split_step {P : N.carrier} (F : P ⟶ D.obj) (F' : D.obj ⟶ P) (x : 𝟙 D.obj ⟶ F' ≫ F) :
    (D.epsilonDagger ⊗≫ D.comul ◁ N.monoidal.leftTensorUnit D.obj x ▷ D.mul ⊗≫
      𝟙 ((D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) F') ≫
        N.monoidal.tensorHom (𝟙 D.obj) F ≫ D.mul)) =
    D.epsilonDagger ≫ D.comul ◁ (λ_ D.mul).inv ≫
      D.comul ◁ N.monoidal.leftTensorUnit D.obj x ▷ D.mul ≫
        D.comul ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv := by
  bicategory

/-- One factor more in `join`, with the coherence cells written out. -/
theorem join_step {P : N.carrier} (F : P ⟶ D.obj) (F' : D.obj ⟶ P) (x : F' ≫ F ⟶ 𝟙 D.obj) :
    𝟙 ((D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) F') ≫
        N.monoidal.tensorHom (𝟙 D.obj) F ≫ D.mul) ⊗≫
      D.comul ◁ N.monoidal.leftTensorCounit D.obj x ▷ D.mul ⊗≫ D.epsilon =
    (α_ _ _ _).hom ≫ D.comul ◁ (α_ _ _ _).inv ≫
      D.comul ◁ N.monoidal.leftTensorCounit D.obj x ▷ D.mul ≫
        D.comul ◁ (λ_ D.mul).hom ≫ D.epsilon := by
  bicategory

section Step

variable {S : BinarySentence RibbonGen₁.{0} a A} {S' : BinarySentence RibbonGen₁.{0} A a}

/-- One factor more in `split`. -/
def splitStep (x : Paragraph RibbonGen₂.{0} (one A) (S.comp S')) :
    Paragraph RibbonGen₂.{0} (one A)
      ((m.comp ((one A).tensor S)).comp (((one A).tensor S').comp Δ)) :=
  seq (.ofGen .epsilonDagger) <|
    seq (Paragraph.whiskerRight (pairLeftUnit m).2 Δ) <|
    seq (Paragraph.whiskerRight (Paragraph.whiskerLeft m (leftTensorUnit A x)) Δ) <|
    seq (Paragraph.whiskerRight (pairAssoc _ _ _).1 Δ) (pairAssoc _ _ _).2

/-- Its value. -/
theorem dataValue_splitStep (x : Paragraph RibbonGen₂.{0} (one A) (S.comp S')) :
    dataValue D (splitStep x) = D.epsilonDagger ≫ D.comul ◁ (λ_ D.mul).inv ≫
      D.comul ◁ N.monoidal.leftTensorUnit D.obj (dataValue D x) ▷ D.mul ≫
        D.comul ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv := by
  unfold splitStep
  rw [dataValue_seq, dataValue_seq, dataValue_seq, dataValue_seq, dataValue_whiskerRight,
    dataValue_whiskerRight, dataValue_whiskerRight, dataValue_whiskerLeft,
    dataValue_leftTensorUnit]
  rfl

/-- One factor more in `join`. -/
def joinStep (x : Paragraph RibbonGen₂.{0} (S.comp S') (one A)) :
    Paragraph RibbonGen₂.{0}
      ((m.comp ((one A).tensor S)).comp (((one A).tensor S').comp Δ)) (one A) :=
  seq (pairAssoc _ _ _).1 <|
    seq (Paragraph.whiskerRight (pairAssoc _ _ _).2 Δ) <|
    seq (Paragraph.whiskerRight (Paragraph.whiskerLeft m (leftTensorCounit A x)) Δ) <|
    seq (Paragraph.whiskerRight (pairLeftUnit m).1 Δ) (.ofGen .epsilon)

/-- Its value. -/
theorem dataValue_joinStep (x : Paragraph RibbonGen₂.{0} (S.comp S') (one A)) :
    dataValue D (joinStep x) = (α_ _ _ _).hom ≫ D.comul ◁ (α_ _ _ _).inv ≫
      D.comul ◁ N.monoidal.leftTensorCounit D.obj (dataValue D x) ▷ D.mul ≫
        D.comul ◁ (λ_ D.mul).hom ≫ D.epsilon := by
  unfold joinStep
  rw [dataValue_seq, dataValue_seq, dataValue_seq, dataValue_seq, dataValue_whiskerRight,
    dataValue_whiskerRight, dataValue_whiskerRight, dataValue_whiskerLeft,
    dataValue_leftTensorCounit]
  rfl

end Step

/-- The paragraph of `split`. -/
def splitPara : ∀ n, Paragraph RibbonGen₂.{0} (one A)
    ((productSentence n).comp (coproductSentence n))
  | 0 => .ofGen .muDagger
  | n + 1 => splitStep (splitPara n)

/-- Its value. -/
theorem dataValue_splitPara : ∀ n, dataValue D (splitPara n) = split D n
  | 0 => rfl
  | n + 1 => (dataValue_splitStep (splitPara n)).trans <| by
    rw [dataValue_splitPara n]
    exact (split_step (product D n) (coproduct D n) (split D n)).symm

/-- The paragraph of `join`. -/
def joinPara : ∀ n, Paragraph RibbonGen₂.{0}
    ((productSentence n).comp (coproductSentence n)) (one A)
  | 0 => .ofGen .mu
  | n + 1 => joinStep (joinPara n)

/-- Its value. -/
theorem dataValue_joinPara : ∀ n, dataValue D (joinPara n) = join D n
  | 0 => rfl
  | n + 1 => (dataValue_joinStep (joinPara n)).trans <| by
    rw [dataValue_joinPara n]
    exact (join_step (product D n) (coproduct D n) (join D n)).symm

/-- The paragraph of `close`. -/
def closePara (x : Paragraph RibbonGen₂.{0} (one A) (one A)) :
    Paragraph RibbonGen₂.{0} (one .unit) (one .unit) :=
  seq (.ofGen .nu) <| seq (Paragraph.whiskerRight (pairLeftUnit RibbonGen₁.e).2 RibbonGen₁.u) <|
    seq (Paragraph.whiskerRight (Paragraph.whiskerLeft RibbonGen₁.e x) RibbonGen₁.u) <|
    seq (Paragraph.whiskerRight (pairLeftUnit RibbonGen₁.e).1 RibbonGen₁.u) (.ofGen .nuDagger)

/-- Its value. -/
theorem dataValue_closePara (x : Paragraph RibbonGen₂.{0} (one A) (one A)) :
    dataValue D (closePara x) = close D (dataValue D x) := by
  have h : dataValue D (closePara x) = D.nu ≫ D.unit ◁ (λ_ D.counit).inv ≫
      D.unit ◁ dataValue D x ▷ D.counit ≫ D.unit ◁ (λ_ D.counit).hom ≫ D.nuDagger := by
    unfold closePara
    rw [dataValue_seq, dataValue_seq, dataValue_seq, dataValue_seq, dataValue_whiskerRight,
      dataValue_whiskerRight, dataValue_whiskerRight, dataValue_whiskerLeft]
    rfl
  have e (c : 𝟙 D.obj ⟶ 𝟙 D.obj) : close D c = D.nu ≫ D.unit ◁ (λ_ D.counit).inv ≫
      D.unit ◁ c ▷ D.counit ≫ D.unit ◁ (λ_ D.counit).hom ≫ D.nuDagger := by
    unfold close
    bicategory
  exact h.trans (e _).symm

/-- **The paragraph of an open book**: the closed 2-cell with the monodromy `b` on the holes after
the first. -/
def closedPara {n : ℕ} (b : Monodromy n) : Paragraph RibbonGen₂.{0} (one .unit) (one .unit) :=
  closePara <| seq (splitPara (n + 2)) <|
    seq (Paragraph.whiskerRight (liftPair b.paragraphs).1 (coproductSentence (n + 2)))
      (joinPara (n + 2))

/-- **The closed 2-cell of an open book is the value of a paragraph**, the same one for all
data. -/
theorem dataValue_closedPara {n : ℕ} (b : Monodromy n) :
    dataValue D (closedPara b) = closed D (lift D (b.cell D)).hom := by
  refine (dataValue_closePara _).trans (congrArg (close D) ?_)
  rw [dataValue_seq, dataValue_seq, dataValue_whiskerRight, dataValue_splitPara,
    dataValue_joinPara, (hasValue_lift b.hasValue).1]
  rfl

end FurtherProofs.PlanarBook
