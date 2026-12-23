import Canon.GroupTheory.Coxeter.Bruhat
import Canon.RepresentationTheory.Soergel.Diagrammatic.Standard

universe u

open Module TensorProduct CategoryTheory MonoidalCategory
open CoxeterSystem (braidWord)

noncomputable section

namespace CoxeterMatrix.Realization.DiagrammaticHeckeModel

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W} (D : P.DiagrammaticHeckeModel cs)

/-- The Bott–Samelson object `B_x = B_{x₁} ⊗ (⋯ ⊗ (B_{xₙ} ⊗ 𝟙))` of an expression `x`.
See more: Elias–Williamson, *Soergel calculus*, §1.5, unnumbered.
Catalogue: rt-con-light-leaves-morphism. -/
def word (x : List B) : D.C := (x.map D.gens.obj).foldr (· ⊗ ·) (𝟙_ D.C)

/-- Concatenation `B_{xy} ≅ B_x ⊗ B_y` (associators and unitors).
See more: Elias–Williamson, *Soergel calculus*, §1.5, unnumbered.
Catalogue: rt-con-light-leaves-morphism. -/
def wordAppend : ∀ x y : List B, D.word (x ++ y) ≅ D.word x ⊗ D.word y
  | [], _ => (λ_ _).symm
  | s :: x, y => whiskerLeftIso (D.gens.obj s) (wordAppend x y) ≪≫ (α_ _ _ _).symm

/-- `g ⊗ id_z : B_{xz} → B_{yz}` for `g : B_x → B_y`.
See more: Elias–Williamson, *Soergel calculus*, §1.5, unnumbered.
Catalogue: rt-con-light-leaves-morphism. -/
def onLeft (z : List B) {x y : List B} (g : D.word x ⟶ D.word y) :
    D.word (x ++ z) ⟶ D.word (y ++ z) :=
  (D.wordAppend x z).hom ≫ g ▷ D.word z ≫ (D.wordAppend y z).inv

/-- `id_x ⊗ g : B_{xy} → B_{xz}` for `g : B_y → B_z`.
See more: Elias–Williamson, *Soergel calculus*, §1.5, unnumbered.
Catalogue: rt-con-light-leaves-morphism. -/
def onRight (x : List B) {y z : List B} (g : D.word y ⟶ D.word z) :
    D.word (x ++ y) ⟶ D.word (x ++ z) :=
  (D.wordAppend x y).hom ≫ D.word x ◁ g ≫ (D.wordAppend x z).inv

/-- Built from `id_∅` strand by strand (U0, U1, D0, D1) and braid moves.
See more: Elias–Williamson, *Soergel calculus*, §1.5, unnumbered.
Catalogue: rt-con-light-leaves-morphism. -/
inductive IsLightLeaf :
    ∀ (x : List B) (_ : List Bool) (w : List B), (D.word x ⟶ D.word w) →
      (D.word w ⟶ D.word x) → Prop
  | nil : IsLightLeaf [] [] [] (𝟙 _) (𝟙 _)
  | upZero (s : B) {x : List B} {e : List Bool} {w : List B} {φ : D.word x ⟶ D.word w}
      {ψ : D.word w ⟶ D.word x} :
      IsLightLeaf x e w φ ψ → ¬cs.IsRightDescent (cs.wordProd w) s →
      IsLightLeaf (x ++ [s]) (e ++ [false]) w
        (D.onLeft [s] φ ≫ D.onRight w (y := [s]) (z := []) ((ρ_ _).hom ≫ D.gens.endDot s) ≫
          eqToHom (congrArg D.word w.append_nil))
        (eqToHom (congrArg D.word w.append_nil).symm ≫
          D.onRight w (y := []) (z := [s]) (D.gens.startDot s ≫ (ρ_ _).inv) ≫ D.onLeft [s] ψ)
  | upOne (s : B) {x : List B} {e : List Bool} {w : List B} {φ : D.word x ⟶ D.word w}
      {ψ : D.word w ⟶ D.word x} :
      IsLightLeaf x e w φ ψ → ¬cs.IsRightDescent (cs.wordProd w) s →
      IsLightLeaf (x ++ [s]) (e ++ [true]) (w ++ [s]) (D.onLeft [s] φ) (D.onLeft [s] ψ)
  | downZero (s : B) {x : List B} {e : List Bool} {w : List B} {φ : D.word x ⟶ D.word (w ++ [s])}
      {ψ : D.word (w ++ [s]) ⟶ D.word x} :
      IsLightLeaf x e (w ++ [s]) φ ψ →
      IsLightLeaf (x ++ [s]) (e ++ [false]) (w ++ [s])
        (D.onLeft [s] φ ≫ eqToHom (congrArg D.word (w.append_assoc [s] [s])) ≫
          D.onRight w (y := [s, s]) (z := [s])
            (D.gens.obj s ◁ (ρ_ _).hom ≫ D.gens.merge s ≫ (ρ_ _).inv))
        (D.onRight w (y := [s]) (z := [s, s])
            ((ρ_ _).hom ≫ D.gens.split s ≫ D.gens.obj s ◁ (ρ_ _).inv) ≫
          eqToHom (congrArg D.word (w.append_assoc [s] [s])).symm ≫ D.onLeft [s] ψ)
  | downOne (s : B) {x : List B} {e : List Bool} {w : List B} {φ : D.word x ⟶ D.word (w ++ [s])}
      {ψ : D.word (w ++ [s]) ⟶ D.word x} :
      IsLightLeaf x e (w ++ [s]) φ ψ →
      IsLightLeaf (x ++ [s]) (e ++ [true]) w
        (D.onLeft [s] φ ≫ eqToHom (congrArg D.word (w.append_assoc [s] [s])) ≫
          D.onRight w (y := [s, s]) (z := [])
            (D.gens.obj s ◁ (ρ_ _).hom ≫ D.gens.merge s ≫ D.gens.endDot s) ≫
          eqToHom (congrArg D.word w.append_nil))
        (eqToHom (congrArg D.word w.append_nil).symm ≫
          D.onRight w (y := []) (z := [s, s])
            (D.gens.startDot s ≫ D.gens.split s ≫ D.gens.obj s ◁ (ρ_ _).inv) ≫
          eqToHom (congrArg D.word (w.append_assoc [s] [s])).symm ≫ D.onLeft [s] ψ)
  | braid (m : M.BraidMove) {x : List B} {e : List Bool} {φ : D.word x ⟶ D.word m.src}
      {ψ : D.word m.src ⟶ D.word x} : IsLightLeaf x e m.src φ ψ →
      IsLightLeaf x e m.tgt
        (φ ≫ D.onLeft m.post (D.onRight m.pre (y := braidWord M m.s m.t)
          (z := braidWord M m.t m.s) (D.gens.vertex m.s m.t m.ne m.finite)))
        (D.onLeft m.post (D.onRight m.pre (y := braidWord M m.t m.s) (z := braidWord M m.s m.t)
          (D.gens.vertex m.t m.s m.ne.symm (by rw [M.symmetric]; exact m.finite))) ≫ ψ)

/-- `φ : B_x → B_y` is the double leaves morphism `LL_{w,e,f}`: the light leaf
`LL_{x,e} : B_x → B_w` followed by the flip of a light leaf `LL_{y,f} : B_y → B_w`, for one rex `w`
(the light leaves of `(x, e)` and of `(y, f)` chosen independently).
See more: Elias–Williamson, *Soergel calculus*, §1.5, unnumbered.
Catalogue: rt-con-double-leaves-morphism. -/
def IsDoubleLeaf {x y : List B} (e f : List Bool) (φ : D.word x ⟶ D.word y) : Prop :=
  ∃ (w : List B) (l : D.word x ⟶ D.word w) (l' : D.word w ⟶ D.word x) (r : D.word y ⟶ D.word w)
    (r' : D.word w ⟶ D.word y), D.IsLightLeaf x e w l l' ∧ D.IsLightLeaf y f w r r' ∧ φ = l ≫ r'

/-- Auxiliary: all double leaves morphisms `B_x → B_y`, over all `w`, `e ∈ M(x, w)`, `f ∈ M(y, w)`,
with the light leaves of `(x, e)` and of `(y, f)` chosen independently (any rexes, any rex moves).
It contains `LightLeavesChoice.doubleLeaves c x y` for every choice `c`. This is not the source's
`LL_{x,y}` (a basis, Theorem 1.1), which is `LightLeavesChoice.doubleLeaves` of one choice, and it
enters no basis statement. Not claimed: that it equals the union of `LL_{x,y}` over all choices;
that it spans `Hom(B_x, B_y)` (which would follow from the source's Theorem 1.1, not proved here).
See more: Elias–Williamson, *Soergel calculus*, §1.5, unnumbered (auxiliary; the printed notion is
`LightLeavesChoice.doubleLeaves`).
Catalogue: rt-con-double-leaves-morphism. -/
def allDoubleLeaves (x y : List B) : Set (D.word x ⟶ D.word y) :=
  {φ | ∃ e f, D.IsDoubleLeaf e f φ}

/-- See more: Elias–Williamson, *Soergel calculus*, §1.5, unnumbered.
Catalogue: rt-con-double-leaves-morphism. -/
structure LightLeavesChoice where
  /-- The chosen rex of `w`. -/
  rex (w : W) : cs.RexGraph w
  /-- The chosen light leaf `LL_{x,e} : B_x → B_{x^e}`. -/
  leaf (x : List B) (e : Fin x.length → Bool) :
    D.word x ⟶ D.word (rex (cs.subexpressionEndpoint x e)).word
  /-- The upside-down flip of `leaf x e`. -/
  flip (x : List B) (e : Fin x.length → Bool) :
    D.word (rex (cs.subexpressionEndpoint x e)).word ⟶ D.word x
  isLightLeaf (x : List B) (e : Fin x.length → Bool) :
    D.IsLightLeaf x (List.ofFn e) (rex (cs.subexpressionEndpoint x e)).word (leaf x e) (flip x e)

namespace LightLeavesChoice

variable {D} (c : D.LightLeavesChoice)

/-- The double leaves morphism `LL_{w,e,f} : B_x → B_y` of the choice `c`, for subexpressions `e` of
`x` and `f` of `y` expressing the same `w`: the chosen `LL_{x,e}`, then the flip of `LL_{y,f}`.
See more: Elias–Williamson, *Soergel calculus*, §1.5, unnumbered.
Catalogue: rt-con-double-leaves-morphism. -/
def doubleLeaf {x y : List B} (e : Fin x.length → Bool) (f : Fin y.length → Bool)
    (h : cs.subexpressionEndpoint x e = cs.subexpressionEndpoint y f) : D.word x ⟶ D.word y :=
  c.leaf x e ≫ eqToHom (by rw [h]) ≫ c.flip y f

/-- The set `LL_{x,y}` of the choice `c`: the double leaves `LL_{w,e,f}`, over all `w ∈ W`,
`e ∈ M(x, w)`, `f ∈ M(y, w)`.
See more: Elias–Williamson, *Soergel calculus*, §1.5, unnumbered.
Catalogue: rt-con-double-leaves-morphism. -/
def doubleLeaves (x y : List B) : Set (D.word x ⟶ D.word y) :=
  {φ | ∃ e f h, φ = c.doubleLeaf e f h}

end LightLeavesChoice

/-- Nested caps `B_x ⊗ B_{ω(x) acc} → B_{acc}` (`x.reverseAux acc = ω(x) acc`), cap = merge then end
dot; for `acc = ∅` the evaluation `B_x ⊗ B_{ω(x)} → 𝟙`.
See more: Elias–Williamson, *Soergel calculus*, Remark 6.10.
Catalogue: rt-con-rotation-light-leaves-double-leaves-map-reversal-sequence. -/
def evAux : ∀ x acc : List B, D.word x ⊗ D.word (x.reverseAux acc) ⟶ D.word acc
  | [], _ => (λ_ _).hom
  | s :: x, acc => (α_ (D.gens.obj s) (D.word x) (D.word (x.reverseAux (s :: acc)))).hom ≫
      D.gens.obj s ◁ evAux x (s :: acc) ≫ (α_ (D.gens.obj s) (D.gens.obj s) (D.word acc)).inv ≫
      (D.gens.merge s ≫ D.gens.endDot s) ▷ D.word acc ≫ (λ_ _).hom

/-- Nested cups `B_{acc} → B_x ⊗ B_{ω(x) acc}`, cup = start dot then split: the flip of `evAux`.
See more: Elias–Williamson, *Soergel calculus*, Remark 6.10.
Catalogue: rt-con-rotation-light-leaves-double-leaves-map-reversal-sequence. -/
def coevAux : ∀ x acc : List B, D.word acc ⟶ D.word x ⊗ D.word (x.reverseAux acc)
  | [], _ => (λ_ _).inv
  | s :: x, acc => (λ_ _).inv ≫ (D.gens.startDot s ≫ D.gens.split s) ▷ D.word acc ≫
      (α_ (D.gens.obj s) (D.gens.obj s) (D.word acc)).hom ≫ D.gens.obj s ◁ coevAux x (s :: acc) ≫
      (α_ (D.gens.obj s) (D.word x) (D.word (x.reverseAux (s :: acc)))).inv

/-- The 180° rotation of `f : B_x → B_y`, a map `B_{ω(y)} → B_{ω(x)}` (`ω = List.reverse`): cups
below on the left, `f`, caps above on the right. This handedness is the library's choice. In the
source the two handednesses agree because cups and caps form biadjoint pairs and all maps are
cyclic for them (*Soergel calculus*, pdf p. 32; the one-colour Frobenius biadjunction, pdf p. 6).
`D` as carried has no two-colour cyclicity. Not claimed: that this rotation equals the mirror one
(cups on the right, caps on the left), or that rotating twice gives `f` back, for every `f`.
See more: Elias–Williamson, *Soergel calculus*, Remark 6.10.
Catalogue: rt-con-rotation-light-leaves-double-leaves-map-reversal-sequence. -/
def rotate {x y : List B} (f : D.word x ⟶ D.word y) : D.word y.reverse ⟶ D.word x.reverse :=
  (λ_ _).inv ≫ (D.coevAux x.reverse [] ≫
      D.word x.reverse ◁ eqToHom (congrArg D.word x.reverse_reverse)) ▷ D.word y.reverse ≫
    (α_ _ _ _).hom ≫ D.word x.reverse ◁ (f ▷ D.word y.reverse) ≫
    D.word x.reverse ◁ D.evAux y [] ≫ (ρ_ _).hom

variable {D} (DQ : P.LocalizedDiagrammaticCategory cs)
  (L : GeneratorFunctor D.gens DQ.gens id (AlgHom.id k (SymmetricAlgebra k (Dual k h))))

/-- `L(B_x) ≅ B_x` in `D_Q`, for the localization `L : D → D_Q`.
See more: Elias–Williamson, *Soergel calculus*, §6.1, p. 57, prose.
Catalogue: rt-def-lower-terms. -/
def localizedWordIso (x : List B) : L.functor.obj (D.word x) ≅ DQ.word x :=
  D.gens.mapWordIso DQ.gens L.functor L.objIso x ≪≫ eqToIso (by simp only [List.map_id]; rfl)

/-- The image `L(φ) : B_x → B_y` in `D_Q` of `φ : B_x → B_y`.
See more: Elias–Williamson, *Soergel calculus*, §6.1, p. 57, prose.
Catalogue: rt-def-lower-terms. -/
def localizeHom {x y : List B} (φ : D.word x ⟶ D.word y) : DQ.word x ⟶ DQ.word y :=
  (localizedWordIso DQ L x).inv ≫ L.functor.map φ ≫ (localizedWordIso DQ L y).hom

/-- `φ : B_x → B_w` is a lower term: in `Kar(D_Q)` its component onto the standard summand
`Q_w ⊂ B_w` (the summand of `e = (1, …, 1)`) is zero.
See more: Elias–Williamson, *Soergel calculus*, §6.1, p. 57, prose.
Catalogue: rt-def-lower-terms. -/
def IsLowerTerm {x w : List B} (φ : D.word x ⟶ D.word w) : Prop :=
  localizeHom DQ L φ ≫ DQ.idemWord w (fun _ ↦ true) = 0

/-- `φ : B_x → B_y` is Bruhat upper-triangular with respect to `w`: the entry of its localization
matrix at `(f, f')` vanishes unless `v = x^f` satisfies `v ≤ w` in the Bruhat order.
See more: Elias–Williamson, *Soergel calculus*, §6.3, unnumbered.
Catalogue: rt-def-bruhat-upper-triangularity. -/
def IsBruhatUpperTriangular (w : W) {x y : List B} (φ : D.word x ⟶ D.word y) : Prop :=
  ∀ f f', DQ.localizationMatrix (localizeHom DQ L φ) f f' ≠ 0 →
    cs.BruhatLE (cs.subexpressionEndpoint x f) w

end CoxeterMatrix.Realization.DiagrammaticHeckeModel

end
