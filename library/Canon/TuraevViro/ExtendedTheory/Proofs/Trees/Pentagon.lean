/-
The pentagon on glued vectors of a coherent system of pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.CylinderCells
import Canon.TuraevViro.ExtendedTheory.Proofs.Trees.CoherentLaws

/-!
# The pentagon on glued vectors

Two pants glued along the left and along the right leg carry the glued vectors `leftTree` and
`rightTree`.  In a coherent system the two sides of the pentagon equation, applied to three glued
pants, are found from the action of the associator on the five pairs of pants that they meet.

## Main definitions

* `PieceSystem.leftTree`, `PieceSystem.rightTree`: glued vectors of two pants.
* `pentagonLeft`, `pentagonRight`: the sides of the pentagon in the cells of mapping cylinders.

## Main results

* `PieceSystem.IsCoherent.act_pentagonLeft`, `act_pentagonRight`: **the two sides.**
-/

universe v u

open CategoryTheory Bicategory ParagraphCalculus RibbonGen₁

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The associator, as a paragraph in the cells of mapping cylinders. -/
abbrev assocCell : Paragraph CylinderCell.{u} (m.comp (m.tensor (one A)))
    ((m.comp ((one A).tensor m)).comp a) :=
  .ofGen ⟨.alpha, .alpha⟩

/-- The first side of the pentagon equation, in the cells of mapping cylinders. -/
def pentagonLeft : Paragraph CylinderCell.{u}
      ((m.comp (m.tensor (one A))).comp ((m.tensor (one A)).tensor (one A)))
      ((((m.comp ((one A).tensor m)).comp ((one A).tensor ((one A).tensor m))).comp
        (.word (.sym (.assoc A A (A.tensor A))))).comp (.word (.sym (.assoc (A.tensor A) A A)))) :=
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft m (tensorCompRightInv _ _ A)) <|
  seq (Paragraph.whiskerLeft m (assocCell.tensor (.idCell (one A)))) <|
  seq (Paragraph.whiskerLeft m (tensorCompRightHom _ _ A)) <|
  seq (Paragraph.whiskerLeft m (.whiskerRight (tensorCompRightHom _ _ A) (a.tensor (one A)))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (a.tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight assocCell _) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (a.tensor (one A))) <|
  seq (Paragraph.whiskerRight (.whiskerLeft _ (.ofSymInv (.assocNat (one A) m (one A))))
    (a.tensor (one A))) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (a.tensor (one A))) <|
  seq (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) _) (a.tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompLeftInv A _ _)) _) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m ((Paragraph.idCell (one A)).tensor assocCell)) _) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompLeftHom A _ _)) _) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (.whiskerRight (tensorCompLeftHom A _ _)
    ((one A).tensor a))) _) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) _) (a.tensor (one A))) <|
  seq (.whiskerRight (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) _) _)
    (a.tensor (one A))) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (a.tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft _ (.ofSym (.pentagonator A A A A))) <|
  .ofSymInv (.assocComp _ _ _)

/-- The second side of the pentagon equation, in the cells of mapping cylinders. -/
def pentagonRight : Paragraph CylinderCell.{u}
      ((m.comp (m.tensor (one A))).comp ((m.tensor (one A)).tensor (one A)))
      ((((m.comp ((one A).tensor m)).comp ((one A).tensor ((one A).tensor m))).comp
        (.word (.sym (.assoc A A (A.tensor A))))).comp (.word (.sym (.assoc (A.tensor A) A A)))) :=
  seq (Paragraph.whiskerRight assocCell _) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft _ (.ofSymInv (.assocNat m (one A) (one A)))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) _) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (tensorInterchange₂ m m)) _) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) _) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight assocCell _) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) _) <|
  seq (Paragraph.whiskerRight (.whiskerLeft _ (.ofSymInv (.assocNat (one A) (one A) m))) _) <|
  .whiskerRight (.ofSymInv (.assocComp _ _ _)) _

namespace Pieces

variable {I : Type u} {k : Type*} [CommRing k]

namespace PieceSystem

variable (S : PieceSystem.{v} I k CylinderCell.{u})

/-- Two pants glued along the left leg. -/
abbrev leftTree {i j l x y : I} (v : S.space m (i, j) x) (w : S.space m (x, l) y) :
    S.space (m.comp (m.tensor (one A))) ((i, j), l) y :=
  S.glue m (m.tensor (one A)) ((i, j), l) (x, l) y
    (S.union m (one A) (i, j) x l l v (S.symVec (.id A) l)) w

/-- Two pants glued along the right leg. -/
abbrev rightTree {i j l x y : I} (v : S.space m (j, l) x) (w : S.space m (i, x) y) :
    S.space ((m.comp ((one A).tensor m)).comp a) ((i, j), l) y :=
  S.glue (m.comp ((one A).tensor m)) a ((i, j), l) (i, (j, l)) y
    (S.symVec (.assoc A A A) ((i, j), l)) (S.glue m ((one A).tensor m) (i, (j, l)) (i, x) y
      (S.union (one A) m i i (j, l) x (S.symVec (.id A) i) v) w)

/-- Three pants glued along their right legs. -/
abbrev combTree {i j k' l p q t : I} (v₁ : S.space m (k', l) p) (v₂ : S.space m (j, p) q)
    (v₃ : S.space m (i, q) t) :
    S.space ((((m.comp ((one A).tensor m)).comp ((one A).tensor ((one A).tensor m))).comp
      (.word (.sym (.assoc A A (A.tensor A))))).comp (.word (.sym (.assoc (A.tensor A) A A))))
      (((i, j), k'), l) t :=
  S.glue (((m.comp ((one A).tensor m)).comp ((one A).tensor ((one A).tensor m))).comp
      (.word (.sym (.assoc A A (A.tensor A))))) (.word (.sym (.assoc (A.tensor A) A A)))
    (((i, j), k'), l) ((i, j), (k', l)) t (S.symVec (.assoc (A.tensor A) A A) (((i, j), k'), l))
    (S.glue ((m.comp ((one A).tensor m)).comp ((one A).tensor ((one A).tensor m)))
      (.word (.sym (.assoc A A (A.tensor A)))) ((i, j), (k', l)) (i, (j, (k', l))) t
      (S.symVec (.assoc A A (A.tensor A)) ((i, j), (k', l)))
      (S.glue (m.comp ((one A).tensor m)) ((one A).tensor ((one A).tensor m)) (i, (j, (k', l)))
        (i, (j, p)) t
        (S.union (one A) ((one A).tensor m) i i (j, (k', l)) (j, p) (S.symVec (.id A) i)
          (S.union (one A) m j j (k', l) p (S.symVec (.id A) j) v₁))
        (S.glue m ((one A).tensor m) (i, (j, p)) (i, q) t
          (S.union (one A) m i i (j, p) q (S.symVec (.id A) i) v₂) v₃)))

/-- Three pants glued along their left legs. -/
abbrev fanTree {i j k' l x y t : I} (u : S.space m (i, j) x) (v : S.space m (x, k') y)
    (w : S.space m (y, l) t) :
    S.space ((m.comp (m.tensor (one A))).comp ((m.tensor (one A)).tensor (one A)))
      (((i, j), k'), l) t :=
  S.glue (m.comp (m.tensor (one A))) ((m.tensor (one A)).tensor (one A)) (((i, j), k'), l)
    ((x, k'), l) t
    (S.union (m.tensor (one A)) (one A) ((i, j), k') (x, k') l l
      (S.union m (one A) (i, j) x k' k' u (S.symVec (.id A) k')) (S.symVec (.id A) l))
    (S.leftTree v w)

variable {S} (hS : S.IsCoherent)

include hS

/-- **The second side of the pentagon** on three glued pants. -/
theorem IsCoherent.act_pentagonRight {i j k' l x y t p q : I} {u : S.space m (i, j) x}
    {v : S.space m (x, k') y} {w : S.space m (y, l) t} {v₁ : S.space m (k', l) p}
    {w₁ : S.space m (x, p) t} {v₂ : S.space m (j, p) q} {w₂ : S.space m (i, q) t}
    (h₁ : S.act assocCell ((x, k'), l) t (S.leftTree v w) = S.rightTree v₁ w₁)
    (h₂ : S.act assocCell ((i, j), p) t (S.leftTree u w₁) = S.rightTree v₂ w₂) :
    S.act pentagonRight (((i, j), k'), l) t (S.fanTree u v w) = S.combTree v₁ v₂ w₂ :=
  hS.act_seq_of (hS.act_whiskerRight_of h₁) <|
  hS.act_seq_of (hS.assocComp _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerLeft_of (hS.assocNat_inv _ _ _ _ _ _ _ _ _ _ _ _)) <|
  hS.act_seq_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.assocComp _ _ _ _ _ _ _ _ _ _)) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.act_whiskerLeft_of
    (hS.act_tensorInterchange₂ _ _ _ _ _ _ _ _ _ _))) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _)) <|
  hS.act_seq_of (hS.assocComp _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerRight_of h₂) <|
  hS.act_seq_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.assocComp _ _ _ _ _ _ _ _ _ _)) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.act_whiskerLeft_of
    (hS.assocNat_inv _ _ _ _ _ _ _ _ _ _ _ _))) <|
  hS.act_whiskerRight_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _)

/-- The pentagonator carries the vectors of its two sides to one another. -/
theorem IsCoherent.act_pentagonator (i j k' l : I) :
    S.act (.ofSym (.pentagonator A A A A)) (((i, j), k'), l) (i, (j, (k', l)))
        (S.glue (((one A).tensor a).comp (.word (.sym (.assoc A (A.tensor A) A))))
          (a.tensor (one A)) (((i, j), k'), l) ((i, (j, k')), l) (i, (j, (k', l)))
          (S.union a (one A) ((i, j), k') (i, (j, k')) l l (S.symVec (.assoc A A A) ((i, j), k'))
            (S.symVec (.id A) l))
          (S.glue ((one A).tensor a) (.word (.sym (.assoc A (A.tensor A) A))) ((i, (j, k')), l)
            (i, ((j, k'), l)) (i, (j, (k', l)))
            (S.symVec (.assoc A (A.tensor A) A) ((i, (j, k')), l))
            (S.union (one A) a i i ((j, k'), l) (j, (k', l)) (S.symVec (.id A) i)
              (S.symVec (.assoc A A A) ((j, k'), l))))) =
      S.glue (.word (.sym (.assoc A A (A.tensor A)))) (.word (.sym (.assoc (A.tensor A) A A)))
        (((i, j), k'), l) ((i, j), (k', l)) (i, (j, (k', l)))
        (S.symVec (.assoc (A.tensor A) A A) (((i, j), k'), l))
        (S.symVec (.assoc A A (A.tensor A)) ((i, j), (k', l))) :=
  eq_of_heq (Sigma.mk.inj (hS.act_canon (.pentagonator A A A A) trivial
    ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨trivial, trivial⟩⟩ ⟨trivial, trivial⟩ (((i, j), k'), l))).2

/-- **The first side of the pentagon** on three glued pants. -/
theorem IsCoherent.act_pentagonLeft {i j k' l x y t p q s : I} {u : S.space m (i, j) x}
    {v : S.space m (x, k') y} {w : S.space m (y, l) t} {u₁ : S.space m (j, k') s}
    {v₁ : S.space m (i, s) y} {v₂ : S.space m (s, l) q} {w₂ : S.space m (i, q) t}
    {v₃ : S.space m (k', l) p} {w₃ : S.space m (j, p) q}
    (h₁ : S.act assocCell ((i, j), k') y (S.leftTree u v) = S.rightTree u₁ v₁)
    (h₂ : S.act assocCell ((i, s), l) t (S.leftTree v₁ w) = S.rightTree v₂ w₂)
    (h₃ : S.act assocCell ((j, k'), l) q (S.leftTree u₁ v₂) = S.rightTree v₃ w₃) :
    S.act pentagonLeft (((i, j), k'), l) t (S.fanTree u v w) = S.combTree v₃ w₃ w₂ :=
  hS.act_seq_of (hS.assocComp _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerLeft_of (hS.act_tensorCompRightInv _ _ _ _ _ _ _ _ _)) <|
  hS.act_seq_of (hS.act_whiskerLeft_of (hS.act_tensor_of h₁ (hS.act_id _ _ _ _))) <|
  hS.act_seq_of (hS.act_whiskerLeft_of (hS.act_tensorCompRightHom _ _ _ _ _ _ _ _ _)) <|
  hS.act_seq_of (hS.act_whiskerLeft_of
    (hS.act_whiskerRight_of (hS.act_tensorCompRightHom _ _ _ _ _ _ _ _ _))) <|
  hS.act_seq_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _)) <|
  hS.act_seq_of (hS.assocComp _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerRight_of h₂) <|
  hS.act_seq_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.assocComp _ _ _ _ _ _ _ _ _ _)) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.act_whiskerLeft_of
    (hS.assocNat_inv _ _ _ _ _ _ _ _ _ _ _ _))) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _)) <|
  hS.act_seq_of (hS.act_whiskerRight_of
    (hS.act_whiskerRight_of (hS.assocComp _ _ _ _ _ _ _ _ _ _))) <|
  hS.act_seq_of (hS.assocComp _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerRight_of
    (hS.act_whiskerLeft_of (hS.act_tensorCompLeftInv _ _ _ _ _ _ _ _ _))) <|
  hS.act_seq_of (hS.act_whiskerRight_of
    (hS.act_whiskerLeft_of (hS.act_tensor_of (hS.act_id _ _ _ _) h₃))) <|
  hS.act_seq_of (hS.act_whiskerRight_of
    (hS.act_whiskerLeft_of (hS.act_tensorCompLeftHom _ _ _ _ _ _ _ _ _))) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.act_whiskerLeft_of
    (hS.act_whiskerRight_of (hS.act_tensorCompLeftHom _ _ _ _ _ _ _ _ _)))) <|
  hS.act_seq_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerRight_of
    (hS.act_whiskerRight_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _))) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.act_whiskerRight_of
    (hS.act_whiskerRight_of (hS.assocComp_inv _ _ _ _ _ _ _ _ _ _)))) <|
  hS.act_seq_of (hS.act_whiskerRight_of (hS.assocComp _ _ _ _ _ _ _ _ _ _)) <|
  hS.act_seq_of (hS.assocComp _ _ _ _ _ _ _ _ _ _) <|
  hS.act_seq_of (hS.act_whiskerLeft_of (hS.act_pentagonator i j k' l)) <|
  hS.assocComp_inv _ _ _ _ _ _ _ _ _ _

end PieceSystem

end Pieces

end ShortProofs.TuraevViroExtended

end
