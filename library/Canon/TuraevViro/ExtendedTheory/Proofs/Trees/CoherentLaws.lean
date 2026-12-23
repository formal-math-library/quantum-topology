/-
The laws of a coherent system of pieces read backwards.
-/
import Canon.Lemmas.Bicategory.ParagraphCalculus
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.System

/-!
# Laws of a coherent system

The formal inverses of the structure symbols of 2-cells act on glued vectors by the laws of a
coherent system read backwards, and concatenated paragraphs act one after the other.

## Main results

* `PieceSystem.IsCoherent.act_seq`: concatenated paragraphs.
* `PieceSystem.IsCoherent.act_tensorInterchange₂`: the interchange of two sentences.
-/

universe v u

open CategoryTheory Bicategory ParagraphCalculus

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.PieceSystem.IsCoherent

variable {G₀ : Type u} {I : Type u}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u} {k : Type*} [CommRing k]
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  {S : PieceSystem.{v} I k G₂} (hS : S.IsCoherent) {a b c d a' b' c' : FreeMonoidalCategory G₀}

include hS

/-- Concatenated paragraphs act one after the other. -/
theorem act_seq {f g h : BinarySentence G₁ a b} (p : Paragraph G₂ f g) :
    ∀ (q : Paragraph G₂ g h) (X : WordColour I a) (Y : WordColour I b) (v : S.space f X Y),
      S.act (seq p q) X Y v = S.act q X Y (S.act p X Y v)
  | .single x, X, Y, v => hS.act_cons x p X Y v
  | .cons x q, X, Y, v => by
    refine (hS.act_cons x (seq p q) X Y v).trans ?_
    rw [act_seq p q X Y v, hS.act_cons x q X Y]

/-- Two concatenated steps. -/
theorem act_seq_of {f g h : BinarySentence G₁ a b} {p : Paragraph G₂ f g} {q : Paragraph G₂ g h}
    {X : WordColour I a} {Y : WordColour I b} {v : S.space f X Y} {v' : S.space g X Y}
    {v'' : S.space h X Y} (hp : S.act p X Y v = v') (hq : S.act q X Y v' = v'') :
    S.act (seq p q) X Y v = v'' :=
  (hS.act_seq p q X Y v).trans ((congrArg (S.act q X Y) hp).trans hq)

/-- A step on the sentence applied last. -/
theorem act_whiskerRight_of {f f' : BinarySentence G₁ b c} {g : BinarySentence G₁ a b}
    {p : Paragraph G₂ f f'} {X : WordColour I a} {z : WordColour I b} {Y : WordColour I c}
    {v : S.space g X z} {w : S.space f z Y} {w' : S.space f' z Y} (hp : S.act p z Y w = w') :
    S.act (Paragraph.whiskerRight p g) X Y (S.glue f g X z Y v w) = S.glue f' g X z Y v w' :=
  (hS.act_hcomp p (.idCell g) X z Y v w).trans
    (congrArg₂ (fun a b => S.glue f' g X z Y a b) (hS.act_id g X z v) hp)

/-- A step on the sentence applied first. -/
theorem act_whiskerLeft_of {f : BinarySentence G₁ b c} {g g' : BinarySentence G₁ a b}
    {p : Paragraph G₂ g g'} {X : WordColour I a} {z : WordColour I b} {Y : WordColour I c}
    {v : S.space g X z} {v' : S.space g' X z} {w : S.space f z Y} (hp : S.act p X z v = v') :
    S.act (Paragraph.whiskerLeft f p) X Y (S.glue f g X z Y v w) = S.glue f g' X z Y v' w :=
  (hS.act_hcomp (.idCell f) p X z Y v w).trans
    (congrArg₂ (fun a b => S.glue f g' X z Y a b) hp (hS.act_id f z Y w))

/-- Two steps side by side. -/
theorem act_tensor_of {f g : BinarySentence G₁ a b} {f' g' : BinarySentence G₁ a' b'}
    {p : Paragraph G₂ f g} {p' : Paragraph G₂ f' g'} {X : WordColour I a} {Y : WordColour I b}
    {X' : WordColour I a'} {Y' : WordColour I b'} {v : S.space f X Y} {w : S.space f' X' Y'}
    {v' : S.space g X Y} {w' : S.space g' X' Y'} (hp : S.act p X Y v = v')
    (hp' : S.act p' X' Y' w = w') :
    S.act (p.tensor p') (X, X') (Y, Y') (S.union f f' X Y X' Y' v w) =
      S.union g g' X Y X' Y' v' w' :=
  (hS.act_tensor p p' X Y X' Y' v w).trans
    (congrArg₂ (fun a b => S.union g g' X Y X' Y' a b) hp hp')

/-- The formal inverse of a structure symbol acts backwards. -/
theorem act_ofSymInv_of_ofSym {f g : BinarySentence G₁ a b} {x : BinaryWord₂.Symbol G₁ f g}
    {X : WordColour I a} {Y : WordColour I b} {v : S.space f X Y} {w : S.space g X Y}
    (h : S.act (.ofSym x) X Y v = w) : S.act (.ofSymInv x) X Y w = v :=
  (congrArg (S.act (.ofSymInv x) X Y) h.symm).trans (hS.act_ofSymInv_ofSym x X Y v)

/-- A composite of three sentences regrouped backwards. -/
theorem assocComp_inv (f : BinarySentence G₁ c d) (f' : BinarySentence G₁ b c)
    (f'' : BinarySentence G₁ a b) (X : WordColour I a) (y : WordColour I b) (z : WordColour I c)
    (Y : WordColour I d) (r : S.space f'' X y) (v : S.space f' y z) (w : S.space f z Y) :
    S.act (.ofSymInv (.assocComp f f' f'')) X Y
        (S.glue f (f'.comp f'') X z Y (S.glue f' f'' X y z r v) w) =
      S.glue (f.comp f') f'' X y Y r (S.glue f f' y z Y v w) :=
  hS.act_ofSymInv_of_ofSym (hS.assocComp f f' f'' X y z Y r v w)

/-- A sentence glued to an identity before it. -/
theorem rightUnitComp_inv (f : BinarySentence G₁ a b) (X : WordColour I a) (Y : WordColour I b)
    (v : S.space f X Y) : S.act (.ofSymInv (.rightUnitComp f)) X Y v =
      S.glue f (BinarySentence.id a) X X Y (S.symVec (.id a) X) v :=
  hS.act_ofSymInv_of_ofSym (hS.rightUnitComp f X Y v)

/-- A sentence glued to an identity after it. -/
theorem leftUnitComp_inv (f : BinarySentence G₁ a b) (X : WordColour I a) (Y : WordColour I b)
    (v : S.space f X Y) : S.act (.ofSymInv (.leftUnitComp f)) X Y v =
      S.glue (BinarySentence.id b) f X Y Y v (S.symVec (.id b) Y) :=
  hS.act_ofSymInv_of_ofSym (hS.leftUnitComp f X Y v)

/-- A union of composites glued as unions. -/
theorem tensorator_inv (f : BinarySentence G₁ b c) (g : BinarySentence G₁ b' c')
    (f' : BinarySentence G₁ a b) (g' : BinarySentence G₁ a' b') (X : WordColour I a)
    (z : WordColour I b) (Y : WordColour I c) (X' : WordColour I a') (z' : WordColour I b')
    (Y' : WordColour I c') (v : S.space f' X z) (v' : S.space g' X' z') (w : S.space f z Y)
    (w' : S.space g z' Y') :
    S.act (.ofSymInv (.tensorator f g f' g')) (X, X') (Y, Y')
        (S.union (f.comp f') (g.comp g') X Y X' Y' (S.glue f f' X z Y v w)
          (S.glue g g' X' z' Y' v' w')) =
      S.glue (f.tensor g) (f'.tensor g') (X, X') (z, z') (Y, Y')
        (S.union f' g' X z X' z' v v') (S.union f g z Y z' Y' w w') :=
  hS.act_ofSymInv_of_ofSym (hS.tensorator f g f' g' X z Y X' z' Y' v v' w w')

/-- Three sentences moved before the associativity equivalence. -/
theorem assocNat_inv (f : BinarySentence G₁ a a') (g : BinarySentence G₁ b b')
    (h : BinarySentence G₁ c c') (X : WordColour I a) (X' : WordColour I a') (Y : WordColour I b)
    (Y' : WordColour I b') (Z : WordColour I c) (Z' : WordColour I c') (r : S.space f X X')
    (v : S.space g Y Y') (w : S.space h Z Z') :
    S.act (.ofSymInv (.assocNat f g h)) ((X, Y), Z) (X', Y', Z')
        (S.glue (.word (.sym (.assoc a' b' c'))) ((f.tensor g).tensor h) ((X, Y), Z)
          ((X', Y'), Z') (X', Y', Z')
          (S.union (f.tensor g) h (X, Y) (X', Y') Z Z' (S.union f g X X' Y Y' r v) w)
          (S.symVec (.assoc a' b' c') ((X', Y'), Z'))) =
      S.glue (f.tensor (g.tensor h)) (.word (.sym (.assoc a b c))) ((X, Y), Z) (X, Y, Z)
        (X', Y', Z') (S.symVec (.assoc a b c) ((X, Y), Z))
        (S.union f (g.tensor h) X X' (Y, Z) (Y', Z') r (S.union g h Y Y' Z Z' v w)) :=
  hS.act_ofSymInv_of_ofSym (hS.assocNat f g h X X' Y Y' Z Z' r v w)

/-- The identity of a tensor product is the union of the identities. -/
theorem tensorUnit (a b : FreeMonoidalCategory G₀) (X : WordColour I a) (Y : WordColour I b) :
    S.act (.ofSym (.tensorUnit a b)) (X, Y) (X, Y) (S.symVec (.id (a.tensor b)) (X, Y)) =
      S.union (BinarySentence.id a) (BinarySentence.id b) X X Y Y (S.symVec (.id a) X)
        (S.symVec (.id b) Y) :=
  eq_of_heq (Sigma.mk.inj (hS.act_canon (.tensorUnit a b) trivial trivial ⟨trivial, trivial⟩
    (X, Y))).2

/-- The union of identities is the identity of the tensor product. -/
theorem tensorUnit_inv (a b : FreeMonoidalCategory G₀) (X : WordColour I a) (Y : WordColour I b) :
    S.act (.ofSymInv (.tensorUnit a b)) (X, Y) (X, Y)
        (S.union (BinarySentence.id a) (BinarySentence.id b) X X Y Y (S.symVec (.id a) X)
          (S.symVec (.id b) Y)) = S.symVec (.id (a.tensor b)) (X, Y) :=
  hS.act_ofSymInv_of_ofSym (hS.tensorUnit a b X Y)

/-- An identity beside a composite. -/
theorem act_tensorCompLeftHom (z : FreeMonoidalCategory G₀) (f : BinarySentence G₁ a b)
    (g : BinarySentence G₁ b c) (Z : WordColour I z) (X : WordColour I a) (y : WordColour I b)
    (Y : WordColour I c) (v : S.space f X y) (w : S.space g y Y) :
    S.act (tensorCompLeftHom z f g) (Z, X) (Z, Y)
        (S.union (BinarySentence.id z) (g.comp f) Z Z X Y (S.symVec (.id z) Z)
          (S.glue g f X y Y v w)) =
      S.glue ((BinarySentence.id z).tensor g) ((BinarySentence.id z).tensor f) (Z, X) (Z, y) (Z, Y)
        (S.union (BinarySentence.id z) f Z Z X y (S.symVec (.id z) Z) v)
        (S.union (BinarySentence.id z) g Z Z y Y (S.symVec (.id z) Z) w) :=
  hS.act_seq_of (hS.act_tensor_of (hS.rightUnitComp_inv _ _ _ _) (hS.act_id _ _ _ _))
    (hS.tensorator_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- A composite beside an identity, glued first. -/
theorem act_tensorCompLeftInv (z : FreeMonoidalCategory G₀) (f : BinarySentence G₁ a b)
    (g : BinarySentence G₁ b c) (Z : WordColour I z) (X : WordColour I a) (y : WordColour I b)
    (Y : WordColour I c) (v : S.space f X y) (w : S.space g y Y) :
    S.act (tensorCompLeftInv z f g) (Z, X) (Z, Y)
        (S.glue ((BinarySentence.id z).tensor g) ((BinarySentence.id z).tensor f) (Z, X) (Z, y)
          (Z, Y) (S.union (BinarySentence.id z) f Z Z X y (S.symVec (.id z) Z) v)
          (S.union (BinarySentence.id z) g Z Z y Y (S.symVec (.id z) Z) w)) =
      S.union (BinarySentence.id z) (g.comp f) Z Z X Y (S.symVec (.id z) Z)
        (S.glue g f X y Y v w) :=
  hS.act_seq_of (hS.tensorator _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (hS.act_tensor_of (hS.rightUnitComp _ _ _ _) (hS.act_id _ _ _ _))

/-- A composite beside an identity on the other side. -/
theorem act_tensorCompRightHom (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (z : FreeMonoidalCategory G₀) (X : WordColour I a) (y : WordColour I b) (Y : WordColour I c)
    (Z : WordColour I z) (v : S.space f X y) (w : S.space g y Y) :
    S.act (tensorCompRightHom f g z) (X, Z) (Y, Z)
        (S.union (g.comp f) (BinarySentence.id z) X Y Z Z (S.glue g f X y Y v w)
          (S.symVec (.id z) Z)) =
      S.glue (g.tensor (BinarySentence.id z)) (f.tensor (BinarySentence.id z)) (X, Z) (y, Z) (Y, Z)
        (S.union f (BinarySentence.id z) X y Z Z v (S.symVec (.id z) Z))
        (S.union g (BinarySentence.id z) y Y Z Z w (S.symVec (.id z) Z)) :=
  hS.act_seq_of (hS.act_tensor_of (hS.act_id _ _ _ _) (hS.rightUnitComp_inv _ _ _ _))
    (hS.tensorator_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- A composite beside an identity on the other side, glued first. -/
theorem act_tensorCompRightInv (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c)
    (z : FreeMonoidalCategory G₀) (X : WordColour I a) (y : WordColour I b) (Y : WordColour I c)
    (Z : WordColour I z) (v : S.space f X y) (w : S.space g y Y) :
    S.act (tensorCompRightInv f g z) (X, Z) (Y, Z)
        (S.glue (g.tensor (BinarySentence.id z)) (f.tensor (BinarySentence.id z)) (X, Z) (y, Z)
          (Y, Z) (S.union f (BinarySentence.id z) X y Z Z v (S.symVec (.id z) Z))
          (S.union g (BinarySentence.id z) y Y Z Z w (S.symVec (.id z) Z))) =
      S.union (g.comp f) (BinarySentence.id z) X Y Z Z (S.glue g f X y Y v w)
        (S.symVec (.id z) Z) :=
  hS.act_seq_of (hS.tensorator _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (hS.act_tensor_of (hS.act_id _ _ _ _) (hS.rightUnitComp _ _ _ _))

/-- **The interchange of two sentences.** -/
theorem act_tensorInterchange (f : BinarySentence G₁ a b) (g : BinarySentence G₁ c d)
    (X : WordColour I a) (Y : WordColour I b) (Z : WordColour I c) (W : WordColour I d)
    (v : S.space f X Y) (w : S.space g Z W) :
    S.act (tensorInterchange f g) (X, Z) (Y, W)
        (S.glue ((BinarySentence.id b).tensor g) (f.tensor (BinarySentence.id c)) (X, Z) (Y, Z)
          (Y, W) (S.union f (BinarySentence.id c) X Y Z Z v (S.symVec (.id c) Z))
          (S.union (BinarySentence.id b) g Y Y Z W (S.symVec (.id b) Y) w)) =
      S.glue (f.tensor (BinarySentence.id d)) ((BinarySentence.id a).tensor g) (X, Z) (X, W) (Y, W)
        (S.union (BinarySentence.id a) g X X Z W (S.symVec (.id a) X) w)
        (S.union f (BinarySentence.id d) X Y W W v (S.symVec (.id d) W)) :=
  hS.act_seq_of (hS.tensorator _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (hS.act_seq_of (hS.act_tensor_of
      (hS.act_seq_of (hS.leftUnitComp _ _ _ _) (hS.rightUnitComp_inv _ _ _ _))
      (hS.act_seq_of (hS.rightUnitComp _ _ _ _) (hS.leftUnitComp_inv _ _ _ _)))
      (hS.tensorator_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _))

/-- **The interchange of two sentences out of tensor products.** -/
theorem act_tensorInterchange₂ {x x' y y' : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ (x.tensor x') b) (g : BinarySentence G₁ (y.tensor y') d)
    (X : WordColour I x) (X' : WordColour I x') (Y : WordColour I b) (Z : WordColour I y)
    (Z' : WordColour I y') (W : WordColour I d) (v : S.space f (X, X') Y)
    (w : S.space g (Z, Z') W) :
    S.act (tensorInterchange₂ f g) ((X, X'), (Z, Z')) (Y, W)
        (S.glue ((BinarySentence.id b).tensor g)
          (f.tensor ((BinarySentence.id y).tensor (BinarySentence.id y'))) ((X, X'), (Z, Z'))
          (Y, (Z, Z')) (Y, W)
          (S.union f ((BinarySentence.id y).tensor (BinarySentence.id y')) (X, X') Y (Z, Z') (Z, Z')
            v (S.union (BinarySentence.id y) (BinarySentence.id y') Z Z Z' Z' (S.symVec (.id y) Z)
              (S.symVec (.id y') Z')))
          (S.union (BinarySentence.id b) g Y Y (Z, Z') W (S.symVec (.id b) Y) w)) =
      S.glue (f.tensor (BinarySentence.id d))
        (((BinarySentence.id x).tensor (BinarySentence.id x')).tensor g) ((X, X'), (Z, Z'))
        ((X, X'), W) (Y, W)
        (S.union ((BinarySentence.id x).tensor (BinarySentence.id x')) g (X, X') (X, X') (Z, Z') W
          (S.union (BinarySentence.id x) (BinarySentence.id x') X X X' X' (S.symVec (.id x) X)
            (S.symVec (.id x') X')) w)
        (S.union f (BinarySentence.id d) (X, X') Y W W v (S.symVec (.id d) W)) :=
  hS.act_seq_of (hS.act_whiskerLeft_of (hS.act_tensor_of (hS.act_id _ _ _ _)
    (hS.tensorUnit_inv _ _ _ _)))
    (hS.act_seq_of (hS.act_tensorInterchange _ _ _ _ _ _ _ _)
      (hS.act_whiskerLeft_of (hS.act_tensor_of (hS.tensorUnit _ _ _ _) (hS.act_id _ _ _ _))))

end ShortProofs.TuraevViroExtended.Pieces.PieceSystem.IsCoherent

end
