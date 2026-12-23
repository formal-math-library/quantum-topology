import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.LiftBoxes
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.LiftInvertible
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHomUnitors
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneLemmas
import Canon.PrTensor.Presentation.Proofs.Model4.Core.TransposeMorphisms

/-!
# Equivalences relative to the sides

The sides of a plane on `P × Q` are its restrictions to `P` over points of `Q` and to `Q` over
points of `P`; a side of each kind meet in a corner. Equivalences out of the restrictions of a
plane to families of boxes, equal where they overlap, extend to an equivalence onto a plane with
exactly the given restrictions; for sides the overlaps are the corners.

## Main results

* `BraidedDualizability.BrTensModel.Plane.exists_pushforward_boxes`: prescribed restrictions.
* `BraidedDualizability.BrTensModel.Plane.exists_pushforward_sides`: prescribed sides.
* `BraidedDualizability.BrTensModel.Plane.exists_pullback_sides`: the same onto a plane.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {ι κ : Type}

/-- The first preorder of a side: the whole of `P` for a horizontal one, a point for a vertical
one. -/
abbrev SideP (P : Type) (ι κ : Type) : κ ⊕ ι → Type
  | .inl _ => P
  | .inr _ => Fin 1

/-- The second preorder of a side: a point for a horizontal one, the whole of `Q` for a vertical
one. -/
abbrev SideQ (Q : Type) (ι κ : Type) : κ ⊕ ι → Type
  | .inl _ => Fin 1
  | .inr _ => Q

instance : ∀ t, Preorder (SideP P ι κ t)
  | .inl _ => inferInstanceAs (Preorder P)
  | .inr _ => inferInstanceAs (Preorder (Fin 1))

instance : ∀ t, Preorder (SideQ Q ι κ t)
  | .inl _ => inferInstanceAs (Preorder (Fin 1))
  | .inr _ => inferInstanceAs (Preorder Q)

/-- The inclusion of a side, first coordinate: constant on vertical sides. -/
def sideMapP (a : ι → P) : ∀ t, SideP P ι κ t →o P
  | .inl _ => OrderHom.id
  | .inr j => OrderHom.const _ (a j)

/-- The inclusion of a side, second coordinate: constant on horizontal sides. -/
def sideMapQ (b : κ → Q) : ∀ t, SideQ Q ι κ t →o Q
  | .inl i => OrderHom.const _ (b i)
  | .inr _ => OrderHom.id

namespace PlaneHom

section Inverse

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {A B : Plane k P Q} (T : PlaneHom A B)

instance [∀ p q g i j h, ((T.row p q g).app i j h).IsEquivalence] (f : P' →o P) (e : Q' →o Q)
    (p q : Q') (g : p ≤ q) (i j : P') (h : i ≤ j) :
    (((T.restrict f e).row p q g).app i j h).IsEquivalence :=
  inferInstanceAs ((T.row (e p) (e q) (e.monotone g)).app (f i) (f j) (f.monotone h)).IsEquivalence

/-- Inverting equal morphisms gives equal morphisms. -/
theorem heq_inverse {A' B' : Plane k P Q} (hA : A = A') (hB : B = B') {T' : PlaneHom A' B'}
    [∀ p q g i j h, ((T.row p q g).app i j h).IsEquivalence]
    [∀ p q g i j h, ((T'.row p q g).app i j h).IsEquivalence] (hT : HEq T T') :
    HEq T.inverse T'.inverse := by
  subst hA hB
  cases hT
  rfl

/-- The isomorphisms of equal morphisms with their double inverses are equal. -/
theorem heq_inverseInverseIso {A' B' : Plane k P Q} (hA : A = A') (hB : B = B')
    {T' : PlaneHom A' B'} [∀ p q g i j h, ((T.row p q g).app i j h).IsEquivalence]
    [∀ p q g i j h, ((T'.row p q g).app i j h).IsEquivalence] (hT : HEq T T') :
    HEq T.inverseInverseIso T'.inverseInverseIso := by
  subst hA hB
  cases hT
  rfl

/-- On a box the isomorphism with the double inverse is composed from the units of the morphism
and of its inverse. -/
theorem boxIso_inverseInverseIso [∀ p q g i j h, ((T.row p q g).app i j h).IsEquivalence]
    {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) :
    boxIso T.inverseInverseIso g h =
      (Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight (boxIso T.compInverse g h).symm _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (boxIso T.inverse.compInverse g h) ≪≫
        Functor.rightUnitor _ := by
  refine Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
  let a := (boxIso T.compInverse g h).inv.app X
  let b := (boxIso T.inverse.compInverse g h).hom.app ((T.box g h).obj X)
  change 𝟙 _ ≫ (𝟙 _ ≫ (T.inverse.inverse.box g h).map a) ≫ 𝟙 _ ≫ (b ≫ (𝟭 _).map (𝟙 _)) ≫ 𝟙 _ =
    𝟙 _ ≫ (T.inverse.inverse.box g h).map a ≫ 𝟙 _ ≫ b ≫ 𝟙 _
  simp
  rfl

/-- The isomorphism with the double inverse commutes with restriction on every box. -/
theorem heq_boxIso_inverseInverseIso [∀ p q g i j h, ((T.row p q g).app i j h).IsEquivalence]
    (f : P' →o P) (e : Q' →o Q) {p q : Q'} (g : p ≤ q) {i j : P'} (h : i ≤ j) :
    HEq (boxIso (T.restrict f e).inverseInverseIso g h)
      (boxIso T.inverseInverseIso (e.monotone g) (f.monotone h)) := by
  have c : boxIso (T.restrict f e).compInverse g h =
      boxIso T.compInverse (e.monotone g) (f.monotone h) := Iso.ext rfl
  have d : boxIso (T.restrict f e).inverse.compInverse g h =
      boxIso T.inverse.compInverse (e.monotone g) (f.monotone h) := Iso.ext rfl
  rw [boxIso_inverseInverseIso, boxIso_inverseInverseIso, c, d]
  exact HEq.rfl

/-- Isomorphisms of equal morphisms of equal planes are equal on every box. -/
theorem heq_boxIso_of_heq {A' B' : Plane k P Q} (hA : A = A') (hB : B = B')
    {F G : PlaneHom A B} {F' G' : PlaneHom A' B'} (hF : HEq F F') (hG : HEq G G') {φ : F ≅ G}
    {ψ : F' ≅ G'} (hφ : HEq φ ψ) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) :
    HEq (G.box g h) (G'.box g h) ∧ HEq (boxIso φ g h) (boxIso ψ g h) := by
  subst hA hB
  cases hF
  cases hG
  cases hφ
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- An inverse of an equivalence equal to the inverse of another is isomorphic to that one, by
the isomorphism with the double inverse. -/
theorem exists_inverse_iso [∀ p q g i j h, ((T.row p q g).app i j h).IsEquivalence]
    {B' : Plane k P Q} (hB : B' = B) (S : PlaneHom B' A)
    [∀ p q g i j h, ((S.row p q g).app i j h).IsEquivalence] (hS : HEq S T.inverse)
    {S' : PlaneHom A B'} (hS' : S' = S.inverse) :
    ∃ (K : PlaneHom A B') (φ : S' ≅ K),
      HEq S' T.inverse.inverse ∧ HEq K T ∧ HEq φ T.inverseInverseIso := by
  subst hS' hB
  cases hS
  exact ⟨T, T.inverseInverseIso, HEq.rfl, HEq.rfl, HEq.rfl⟩

end Inverse

end PlaneHom

namespace Plane

variable {X : Plane k P Q}

section Family

variable {τ : Type} {P' Q' : τ → Type} [∀ t, Preorder (P' t)] [∀ t, Preorder (Q' t)]

/-- Equivalences from the restrictions of a plane to families of boxes, with equal restrictions
to common sub-grids, extend to an equivalence onto a plane with exactly these restrictions. -/
theorem exists_pushforward_boxes (f : ∀ t, P' t →o P) (e : ∀ t, Q' t →o Q)
    (W : ∀ t, Plane k (P' t) (Q' t)) (G : ∀ t, PlaneHom (X.restrict (f t) (e t)) (W t))
    [∀ t p q g i j h, (((G t).row p q g).app i j h).IsEquivalence]
    (hG : ∀ t t', ∃ (R S : Type) (_ : Preorder R) (_ : Preorder S) (r : R →o P' t)
      (r' : R →o P' t') (s : S →o Q' t) (s' : S →o Q' t'),
      (f t).comp r = (f t').comp r' ∧ (e t).comp s = (e t').comp s' ∧
      (∀ a a', f t a = f t' a' → ∃ c, r c = a ∧ r' c = a') ∧
      (∀ p p', e t p = e t' p' → ∃ c, s c = p ∧ s' c = p') ∧
      (∀ c d, r c ≤ r d → c ≤ d) ∧ (∀ c d, s c ≤ s d → c ≤ d) ∧
      (W t).restrict r s = (W t').restrict r' s' ∧
      HEq ((G t).restrict r s) ((G t').restrict r' s')) :
    ∃ (Y : Plane k P Q) (F : PlaneHom X Y),
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
      ∀ t, Y.restrict (f t) (e t) = W t ∧ HEq (F.restrict (f t) (e t)) (G t) := by
  have key : ∀ {t t'} {R S : Type} [Preorder R] [Preorder S] {r : R →o P' t} {r' : R →o P' t'}
      {s : S →o Q' t} {s' : S →o Q' t'}, (f t).comp r = (f t').comp r' →
      (e t).comp s = (e t').comp s' →
      (X.restrict (f t) (e t)).restrict r s = (X.restrict (f t') (e t')).restrict r' s' := by
    intro t t' R S _ _ r r' s s' hr hs
    rw [restrict_restrict, restrict_restrict, hr, hs]
  have hI : X.AgreeOnPlanes f e W fun t ↦ (G t).inverse := by
    refine agreeOnPlanes_of_common fun t t' ↦ ?_
    obtain ⟨R, S, _, _, r, r', s, s', hr, hs, cr, cs, mr, ms, hW, hF⟩ := hG t t'
    refine ⟨R, S, _, _, r, r', s, s', hr, hs, cr, cs, mr, ms, hW, ?_⟩
    rw [PlaneHom.inverse_restrict, PlaneHom.inverse_restrict]
    exact PlaneHom.heq_inverse _ (key hr hs) hW hF
  obtain ⟨Y, F, hF, hY⟩ := exists_pullback_boxes (G := fun t ↦ (G t).inverse) hI
  choose K φ hK using fun t ↦
    (G t).exists_inverse_iso (hY t).1 (F.restrict (f t) (e t)) (hY t).2
      (F.inverse_restrict (f t) (e t))
  have hφ : F.inverse.AgreeOnBoxes f e K φ := by
    intro t t' a b h p q g a' b' h' p' q' g' e₁ e₂ e₃ e₄
    obtain ⟨R, S, _, _, r, r', s, s', hr, hs, cr, cs, mr, ms, hW, hG'⟩ := hG t t'
    obtain ⟨a₀, rfl, rfl⟩ := cr _ _ e₁
    obtain ⟨b₀, rfl, rfl⟩ := cr _ _ e₂
    obtain ⟨p₀, rfl, rfl⟩ := cs _ _ e₃
    obtain ⟨q₀, rfl, rfl⟩ := cs _ _ e₄
    have hX := key (t := t) (t' := t') hr hs
    have eq := fun t (a b : P' t) (h : a ≤ b) (p q : Q' t) (g : p ≤ q) ↦
      PlaneHom.heq_boxIso_of_heq rfl (hY t).1 (hK t).1 (hK t).2.1 (hK t).2.2 g h
    have mid := PlaneHom.heq_boxIso_of_heq hX hW
      (PlaneHom.heq_inverse _ hW hX (PlaneHom.heq_inverse _ hX hW hG')) hG'
      (PlaneHom.heq_inverseInverseIso _ hX hW hG') (ms _ _ g) (mr _ _ h)
    have h₂ := ((G t).heq_boxIso_inverseInverseIso r s (ms _ _ g) (mr _ _ h)).symm.trans
      (mid.2.trans ((G t').heq_boxIso_inverseInverseIso r' s' (ms _ _ g) (mr _ _ h)))
    exact ⟨(eq t _ _ h _ _ g).1.trans (mid.1.trans (eq t' _ _ h' _ _ g').1.symm),
      (eq t _ _ h _ _ g).2.trans (h₂.trans (eq t' _ _ h' _ _ g').2.symm)⟩
  obtain ⟨F', v, hv⟩ := F.inverse.exists_lift_boxes f e K φ hφ
  exact ⟨Y, F', fun p q g i j h ↦ Functor.isEquivalence_of_iso (PlaneHom.boxIso v g h),
    fun t ↦ ⟨(hY t).1, (heq_of_eq (hv t).1).trans (hK t).2.1⟩⟩

end Family

/-- Planes on no point of the second preorder are equal. -/
theorem eq_of_isEmpty [IsEmpty Q] (A B : Plane k P Q) : A = B :=
  ext_of_heq isEmptyElim (fun {p} ↦ isEmptyElim p) isEmptyElim (fun {p} ↦ isEmptyElim p)
    (fun {p} ↦ isEmptyElim p) fun {p} ↦ isEmptyElim p

/-- Morphisms of planes on no point of the second preorder are equal. -/
theorem heq_of_isEmpty [IsEmpty Q] {A B A' B' : Plane k P Q} (F : PlaneHom A B)
    (F' : PlaneHom A' B') : HEq F F' :=
  PlaneHom.heq_of_heq (eq_of_isEmpty A A') (eq_of_isEmpty B B') isEmptyElim
    (fun {p} ↦ isEmptyElim p) isEmptyElim

/-- Planes on no point of the first preorder are equal. -/
theorem eq_of_isEmpty_left [IsEmpty P] (A B : Plane k P Q) : A = B :=
  (A.transpose_transpose).symm.trans
    ((congrArg transpose (eq_of_isEmpty A.transpose B.transpose)).trans B.transpose_transpose)

/-- Morphisms of planes on no point of the first preorder are equal. -/
theorem heq_of_isEmpty_left [IsEmpty P] {A B A' B' : Plane k P Q} (F : PlaneHom A B)
    (F' : PlaneHom A' B') : HEq F F' := by
  obtain rfl := eq_of_isEmpty_left A A'
  obtain rfl := eq_of_isEmpty_left B B'
  exact PlaneHom.heq_of_heq rfl rfl
    (fun _ _ _ ↦ heq_of_eq (CollageHom.ext_of_comparisons
      (funext fun i ↦ isEmptyElim i) (fun {i} ↦ isEmptyElim i) isEmptyElim))
    (fun {_ _ _} _ _ {i} ↦ isEmptyElim i) fun _ {i} ↦ isEmptyElim i

/-- Morphisms between planes on the sides that are equal at the corners have equal restrictions to
common sub-grids of any two sides. -/
theorem exists_common_sides {a : ι → P} {b : κ → Q} (ha : Function.Injective a)
    (hb : Function.Injective b) {W W' : ∀ t, Plane k (SideP P ι κ t) (SideQ Q ι κ t)}
    (K : ∀ t, PlaneHom (W t) (W' t))
    (w : ∀ i j, (W (.inl i)).restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id =
        (W (.inr j)).restrict OrderHom.id (OrderHom.const (Fin 1) (b i)) ∧
      (W' (.inl i)).restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id =
        (W' (.inr j)).restrict OrderHom.id (OrderHom.const (Fin 1) (b i)) ∧
      HEq ((K (.inl i)).restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id)
        ((K (.inr j)).restrict OrderHom.id (OrderHom.const (Fin 1) (b i)))) (t t' : κ ⊕ ι) :
    ∃ (R S : Type) (_ : Preorder R) (_ : Preorder S)
      (r : R →o SideP P ι κ t) (r' : R →o SideP P ι κ t') (s : S →o SideQ Q ι κ t)
      (s' : S →o SideQ Q ι κ t'),
      (sideMapP a t).comp r = (sideMapP a t').comp r' ∧
      (sideMapQ b t).comp s = (sideMapQ b t').comp s' ∧
      (∀ x x', sideMapP a t x = sideMapP a t' x' → ∃ c, r c = x ∧ r' c = x') ∧
      (∀ p p', sideMapQ b t p = sideMapQ b t' p' → ∃ c, s c = p ∧ s' c = p') ∧
      (∀ c d, r c ≤ r d → c ≤ d) ∧ (∀ c d, s c ≤ s d → c ≤ d) ∧
      (W t).restrict r s = (W t').restrict r' s' ∧
      (W' t).restrict r s = (W' t').restrict r' s' ∧
      HEq ((K t).restrict r s) ((K t').restrict r' s') := by
  let z : Fin 0 →o Fin 1 := ⟨Fin.elim0, fun c ↦ c.elim0⟩
  obtain i | j := t <;> obtain i' | j' := t'
  · by_cases h : i = i'
    · subst h
      exact ⟨P, Fin 1, _, _, OrderHom.id, OrderHom.id, OrderHom.id, OrderHom.id, rfl, rfl,
        fun x _ hx ↦ ⟨x, rfl, hx⟩, fun p _ _ ↦ ⟨p, rfl, Subsingleton.elim _ _⟩,
        fun _ _ l ↦ l, fun _ _ l ↦ l, rfl, rfl, HEq.rfl⟩
    · exact ⟨P, Fin 0, _, _, OrderHom.id, OrderHom.id, z, z, rfl,
        OrderHom.ext _ _ (funext fun c ↦ c.elim0), fun x _ hx ↦ ⟨x, rfl, hx⟩,
        fun p p' hp ↦ absurd (hb hp) h, fun _ _ l ↦ l, fun c ↦ c.elim0,
        eq_of_isEmpty _ _, eq_of_isEmpty _ _, heq_of_isEmpty _ _⟩
  · exact ⟨Fin 1, Fin 1, _, _, OrderHom.const _ (a j'), OrderHom.id, OrderHom.id,
      OrderHom.const _ (b i), rfl, rfl,
      fun _ x' hx ↦ ⟨0, hx.symm, Subsingleton.elim _ _⟩,
      fun p _ hp ↦ ⟨0, Subsingleton.elim _ _, hp⟩, fun c d _ ↦ (Subsingleton.elim c d).le,
      fun c d _ ↦ (Subsingleton.elim c d).le, w i j'⟩
  · exact ⟨Fin 1, Fin 1, _, _, OrderHom.id, OrderHom.const _ (a j), OrderHom.const _ (b i'),
      OrderHom.id, rfl, rfl,
      fun x _ hx ↦ ⟨0, Subsingleton.elim _ _, hx⟩,
      fun _ p' hp ↦ ⟨0, hp.symm, Subsingleton.elim _ _⟩, fun c d _ ↦ (Subsingleton.elim c d).le,
      fun c d _ ↦ (Subsingleton.elim c d).le, (w i' j).1.symm, (w i' j).2.1.symm,
      (w i' j).2.2.symm⟩
  · by_cases h : j = j'
    · subst h
      exact ⟨Fin 1, Q, _, _, OrderHom.id, OrderHom.id, OrderHom.id, OrderHom.id, rfl, rfl,
        fun x _ _ ↦ ⟨x, rfl, Subsingleton.elim _ _⟩, fun p _ hp ↦ ⟨p, rfl, hp⟩,
        fun _ _ l ↦ l, fun _ _ l ↦ l, rfl, rfl, HEq.rfl⟩
    · exact ⟨Fin 0, Q, _, _, z, z, OrderHom.id, OrderHom.id,
        OrderHom.ext _ _ (funext fun c ↦ c.elim0), rfl, fun x x' hx ↦ absurd (ha hx) h,
        fun p _ hp ↦ ⟨p, rfl, hp⟩, fun c ↦ c.elim0, fun _ _ l ↦ l,
        eq_of_isEmpty_left _ _, eq_of_isEmpty_left _ _, heq_of_isEmpty_left _ _⟩

/-- Equivalences given on sides, equal at the corners, extend to an equivalence onto a plane with
exactly the prescribed sides. -/
theorem exists_pushforward_sides {a : ι → P} {b : κ → Q} (ha : Function.Injective a)
    (hb : Function.Injective b) (U : κ → Plane k P (Fin 1)) (V : ι → Plane k (Fin 1) Q)
    (G : ∀ i, PlaneHom (X.restrict OrderHom.id (OrderHom.const (Fin 1) (b i))) (U i))
    (H : ∀ j, PlaneHom (X.restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id) (V j))
    [∀ t p q g i j h, (((G t).row p q g).app i j h).IsEquivalence]
    [∀ t p q g i j h, (((H t).row p q g).app i j h).IsEquivalence]
    (w : ∀ i j, (U i).restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id =
        (V j).restrict OrderHom.id (OrderHom.const (Fin 1) (b i)) ∧
      HEq ((G i).restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id)
        ((H j).restrict OrderHom.id (OrderHom.const (Fin 1) (b i)))) :
    ∃ (Y : Plane k P Q) (F : PlaneHom X Y),
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
      (∀ i, Y.restrict OrderHom.id (OrderHom.const (Fin 1) (b i)) = U i ∧
        HEq (F.restrict OrderHom.id (OrderHom.const (Fin 1) (b i))) (G i)) ∧
      ∀ j, Y.restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id = V j ∧
        HEq (F.restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id) (H j) := by
  let W : ∀ t, Plane k (SideP P ι κ t) (SideQ Q ι κ t)
    | .inl i => U i
    | .inr j => V j
  let K : ∀ t, PlaneHom (X.restrict (sideMapP (κ := κ) a t) (sideMapQ b t)) (W t)
    | .inl i => G i
    | .inr j => H j
  have : ∀ t p q g i j h, (((K t).row p q g).app i j h).IsEquivalence := by
    rintro (i | j) p q g x y h
    · exact inferInstanceAs (((G i).row p q g).app x y h).IsEquivalence
    · exact inferInstanceAs (((H j).row p q g).app x y h).IsEquivalence
  obtain ⟨Y, F, hF, hY⟩ := exists_pushforward_boxes (sideMapP a) (sideMapQ b) W K fun t t' ↦ by
    obtain ⟨R, S, _, _, r, r', s, s', hr, hs, cr, cs, mr, ms, -, hW, hK⟩ :=
      exists_common_sides ha hb K (fun i j ↦ ⟨rfl, w i j⟩) t t'
    exact ⟨R, S, _, _, r, r', s, s', hr, hs, cr, cs, mr, ms, hW, hK⟩
  exact ⟨Y, F, hF, fun i ↦ hY (.inl i), fun j ↦ hY (.inr j)⟩

/-- Equivalences onto the sides of a plane, equal at the corners, extend to an equivalence from a
plane with exactly the prescribed sides. -/
theorem exists_pullback_sides {B : Plane k P Q} {a : ι → P} {b : κ → Q} (ha : Function.Injective a)
    (hb : Function.Injective b) (U : κ → Plane k P (Fin 1)) (V : ι → Plane k (Fin 1) Q)
    (G : ∀ i, PlaneHom (U i) (B.restrict OrderHom.id (OrderHom.const (Fin 1) (b i))))
    (H : ∀ j, PlaneHom (V j) (B.restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id))
    (w : ∀ i j, (U i).restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id =
        (V j).restrict OrderHom.id (OrderHom.const (Fin 1) (b i)) ∧
      HEq ((G i).restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id)
        ((H j).restrict OrderHom.id (OrderHom.const (Fin 1) (b i)))) :
    ∃ (A : Plane k P Q) (F : PlaneHom A B),
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
      (∀ i, A.restrict OrderHom.id (OrderHom.const (Fin 1) (b i)) = U i ∧
        HEq (F.restrict OrderHom.id (OrderHom.const (Fin 1) (b i))) (G i)) ∧
      ∀ j, A.restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id = V j ∧
        HEq (F.restrict (OrderHom.const (Fin 1) (a j)) OrderHom.id) (H j) := by
  let W : ∀ t, Plane k (SideP P ι κ t) (SideQ Q ι κ t)
    | .inl i => U i
    | .inr j => V j
  let K : ∀ t, PlaneHom (W t) (B.restrict (sideMapP (κ := κ) a t) (sideMapQ b t))
    | .inl i => G i
    | .inr j => H j
  have : ∀ t p q g i j h, (((K t).row p q g).app i j h).IsEquivalence := by
    rintro (i | j) p q g x y h
    · obtain rfl : p = q := Subsingleton.elim p q
      exact (G i).vequiv p x y h
    · exact (H j).isEquivalence_of_subsingleton p q g x y h
  have hK : B.AgreeOnPlanes (sideMapP a) (sideMapQ b) W K :=
    agreeOnPlanes_of_common fun t t' ↦ by
      obtain ⟨R, S, _, _, r, r', s, s', hr, hs, cr, cs, mr, ms, hW, -, hF⟩ :=
        exists_common_sides ha hb K (fun i j ↦ ⟨(w i j).1, rfl, (w i j).2⟩) t t'
      exact ⟨R, S, _, _, r, r', s, s', hr, hs, cr, cs, mr, ms, hW, hF⟩
  obtain ⟨A, F, hF, hA⟩ := exists_pullback_boxes hK
  exact ⟨A, F, hF, fun i ↦ hA (.inl i), fun j ↦ hA (.inr j)⟩

/-- Equivalences out of the restrictions of a plane to some points of either preorder, equal
at the corners, are the restrictions of one equivalence; for a Morita plane its target is
Morita. -/
theorem exists_pushforward_ends (hX : X.IsMorita) {f : ι → (Fin 1 →o P)} {e : κ → (Fin 1 →o Q)}
    (hf : Function.Injective fun j ↦ f j 0) (he : Function.Injective fun i ↦ e i 0)
    (U : κ → Plane k P (Fin 1)) (V : ι → Plane k (Fin 1) Q)
    (G : ∀ i, PlaneHom (X.restrict OrderHom.id (e i)) (U i))
    (H : ∀ j, PlaneHom (X.restrict (f j) OrderHom.id) (V j))
    [∀ j p q g i₁ i₂ h, (((H j).row p q g).app i₁ i₂ h).IsEquivalence]
    (w : ∀ i j, (U i).restrict (f j) OrderHom.id = (V j).restrict OrderHom.id (e i) ∧
      HEq ((G i).restrict (f j) OrderHom.id) ((H j).restrict OrderHom.id (e i))) :
    ∃ (Y : Plane k P Q) (F : PlaneHom X Y), Y.IsMorita ∧
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
      (∀ i, Y.restrict OrderHom.id (e i) = U i ∧ HEq (F.restrict OrderHom.id (e i)) (G i)) ∧
      ∀ j, Y.restrict (f j) OrderHom.id = V j ∧ HEq (F.restrict (f j) OrderHom.id) (H j) := by
  have const_eq : ∀ {R : Type} [Preorder R] (g : Fin 1 →o R), g = OrderHom.const (Fin 1) (g 0) :=
    fun g ↦ OrderHom.ext _ _ (funext fun c ↦ congrArg g (Subsingleton.elim c 0))
  obtain ⟨a, rfl⟩ : ∃ a : ι → P, f = fun j ↦ OrderHom.const (Fin 1) (a j) :=
    ⟨fun j ↦ f j 0, funext fun j ↦ const_eq (f j)⟩
  obtain ⟨b, rfl⟩ : ∃ b : κ → Q, e = fun i ↦ OrderHom.const (Fin 1) (b i) :=
    ⟨fun i ↦ e i 0, funext fun i ↦ const_eq (e i)⟩
  obtain ⟨Y, F, hF, hU, hV⟩ := @exists_pushforward_sides _ _ _ _ _ _ _ _ X _ _ hf he U V G H
    (fun t p q g i j h ↦ by
      obtain rfl : p = q := Subsingleton.elim p q
      exact (G t).vequiv p i j h)
    (fun t p q g i j h ↦
      (inferInstance : (((H t).row p q g).app i j h).IsEquivalence)) w
  exact ⟨Y, F, hX.of_equivalence F, hF, hU, hV⟩

end Plane

end BraidedDualizability.BrTensModel

end
