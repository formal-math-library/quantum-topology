import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Coupons
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.LineComposite
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.StateEquiv

/-!
# Drawn moves of lines of summands

A summand of an induced object is a line of three named ends, so a line of summands is a line of
ends. A morphism of lines of summands is drawn on named ends by blocks when the morphism of the
lines of ends that it gives is. Such morphisms compose and go beside summands, so a list of moves
is drawn once each move is drawn on its two summands.

## Main definitions

* `Canon.FusionCode.tripleEnds`, `Canon.FusionCode.lineIso`: the ends of a line of summands;
* `Canon.FusionCode.IsDrawnOn`: morphisms drawn on named ends.

## Main results

* `Canon.FusionCode.IsDrawnOn.composite`: composites of moves among identities.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {F : κ → C}

namespace StringNet.Block.IsDrawnBy

variable [PivotalCategory C] {s t s' t' : List (TangleEnd κ)}
  {g : endsObject F s ⟶ endsObject F t} {S : List (Block F)}

/-- Transport of a drawn morphism along equalities of words. -/
theorem of_heq (h : IsDrawnBy g S) (hs : s = s') (ht : t = t')
    {g' : endsObject F s' ⟶ endsObject F t'} (hg : HEq g g') : IsDrawnBy g' S := by
  subst hs ht
  rwa [← eq_of_heq hg]

/-- A drawn morphism stays drawn with identities on its left. -/
theorem padLeft (h : IsDrawnBy g S) (l : List (TangleEnd κ)) :
    IsDrawnBy (Canon.padLeft F l g) S :=
  (h.padEnds l []).of_heq (by simp) (by simp) (padEnds_nil_right F l g)

/-- A drawn morphism stays drawn with identities on its right. -/
theorem padRight (h : IsDrawnBy g S) (r : List (TangleEnd κ)) :
    IsDrawnBy (Canon.padRight F g r) S :=
  (h.padEnds [] r).of_heq rfl rfl (heq_of_eq (padEnds_nil_left F r g))

end StringNet.Block.IsDrawnBy

namespace FusionCode

open StringNet (Block)
open StringNet.Block (IsDrawnBy isDrawnBy_eqToHom)

/-- The summand of three names. -/
abbrev tripleObj (F : κ → C) (x : κ × κ × κ) : C := (F x.1 ⊗ F x.2.1) ⊗ ((F x.2.2)ᘁ : C)

/-- The ends of a line of summands. -/
def tripleEnds : List (κ × κ × κ) → List (TangleEnd κ)
  | [] => []
  | x :: N => triple x.1 x.2.1 x.2.2 ++ tripleEnds N

variable (F) in
/-- A line of summands stands for the line of their ends. -/
def lineIso : ∀ N : List (κ × κ × κ), endsObject F (tripleEnds N) ≅ tensorList (tripleObj F) N
  | [] => Iso.refl _
  | x :: N => tensorListAppendIso (endObject F) (triple x.1 x.2.1 x.2.2) (tripleEnds N) ≪≫
      (tripleIso F x.1 x.2.1 x.2.2 ⊗ᵢ lineIso N)

/-- The ends of a line are those of its summands in a row. -/
theorem tripleEnds_eq_flatMap : ∀ N : List (κ × κ × κ),
    tripleEnds N = N.flatMap fun x => triple x.1 x.2.1 x.2.2
  | [] => rfl
  | _ :: N => congrArg (_ ++ ·) (tripleEnds_eq_flatMap N)

/-- Only the objects of the names are seen by the isomorphism of a line with its ends. -/
theorem lineIso_heq : ∀ {N N' : List (κ × κ × κ)},
    N.map (fun x => (F x.1, F x.2.1, F x.2.2)) = N'.map (fun x => (F x.1, F x.2.1, F x.2.2)) →
      endsObject F (tripleEnds N) = endsObject F (tripleEnds N') ∧
        tensorList (tripleObj F) N = tensorList (tripleObj F) N' ∧
          HEq (lineIso F N).hom (lineIso F N').hom
  | [], [], _ => ⟨rfl, rfl, HEq.rfl⟩
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e
  | x :: N, x' :: N', e => by
    obtain ⟨hE, hG, hi⟩ := lineIso_heq (List.cons.inj e).2
    have key : ∀ {a b c a' b' c' : C}, (a, b, c) = (a', b', c') → ∀ {E E' G G' : C}, E = E' →
        G = G' → ∀ (i : E ≅ G) (i' : E' ≅ G'), HEq i.hom i'.hom →
        (a ⊗ b ⊗ (cᘁ : C) ⊗ E = a' ⊗ b' ⊗ (c'ᘁ : C) ⊗ E') ∧
        ((a ⊗ b) ⊗ (cᘁ : C)) ⊗ G = ((a' ⊗ b') ⊗ (c'ᘁ : C)) ⊗ G' ∧
        HEq ((a ◁ b ◁ (cᘁ : C) ◁ i.hom) ≫ (α_ a b _).inv ≫ (α_ (a ⊗ b) (cᘁ : C) G).inv)
          ((a' ◁ b' ◁ (c'ᘁ : C) ◁ i'.hom) ≫ (α_ a' b' _).inv ≫
            (α_ (a' ⊗ b') (c'ᘁ : C) G').inv) := by
      intro a b c a' b' c' habc E E' G G' eE eG i i' hi
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 habc
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      subst eE eG
      rw [eq_of_heq hi]
      exact ⟨rfl, rfl, HEq.rfl⟩
    obtain ⟨k₁, k₂, k₃⟩ := key (List.cons.inj e).1 hE hG (lineIso F N) (lineIso F N') hi
    have hcons : ∀ (x : κ × κ × κ) (N : List (κ × κ × κ)), (lineIso F (x :: N)).hom =
        (F x.1 ◁ F x.2.1 ◁ ((F x.2.2)ᘁ : C) ◁ (lineIso F N).hom) ≫ (α_ _ _ _).inv ≫
          (α_ (F x.1 ⊗ F x.2.1) _ _).inv := fun x N => by
      simp [lineIso, tripleEnds, tripleIso, tensorHom_def]
      dsimp [endsObject, endObject, signedObject, tripleObj, triple, tensorList, whiskerLeftIso]
      monoidal
    refine ⟨k₁, k₂, ?_⟩
    rw [hcons, hcons]
    exact k₃

/-- Between lines with the same objects of names the equality of lines is that of their ends. -/
theorem lineIso_inv_eqToHom_hom {N N' : List (κ × κ × κ)}
    (e : N.map (fun x => (F x.1, F x.2.1, F x.2.2)) = N'.map fun x => (F x.1, F x.2.1, F x.2.2))
    (h : endsObject F (tripleEnds N) = endsObject F (tripleEnds N')) :
    (lineIso F N).inv ≫ eqToHom h ≫ (lineIso F N').hom = eqToHom (lineIso_heq e).2.1 := by
  obtain ⟨-, hG, hi⟩ := lineIso_heq e
  have key : ∀ {E E' G G' : C} (hE : E = E') (hG : G = G') (i : E ≅ G) (i' : E' ≅ G'),
      HEq i.hom i'.hom → i.inv ≫ eqToHom hE ≫ i'.hom = eqToHom hG := by
    intro E E' G G' hE hG i i' hi
    subst hE hG
    obtain rfl : i = i' := Iso.ext (eq_of_heq hi)
    simp
  exact key h hG _ _ hi

variable [PivotalCategory C]

/-- The morphism `g` is drawn on the named lines `N` below and `N'` above by the blocks `S`. -/
def IsDrawnOn (N N' : List (κ × κ × κ)) {X Y : C} (g : X ⟶ Y) (S : List (Block F)) : Prop :=
  ∃ (e : X = tensorList (tripleObj F) N) (e' : Y = tensorList (tripleObj F) N'),
    IsDrawnBy ((lineIso F N).hom ≫ eqToHom e.symm ≫ g ≫ eqToHom e' ≫ (lineIso F N').inv) S

variable {N N' N'' : List (κ × κ × κ)} {X Y Z : C} {S S' : List (Block F)}

/-- An equality of objects of one named line is drawn by no blocks. -/
theorem isDrawnOn_eqToHom (e : X = tensorList (tripleObj F) N) (h : X = Y) :
    IsDrawnOn N N (eqToHom h) ([] : List (Block F)) := by
  subst h e
  refine ⟨rfl, rfl, ?_⟩
  simpa using isDrawnBy_eqToHom (F := F) (rfl : tripleEnds N = tripleEnds N)

/-- Drawn morphisms of lines of summands compose. -/
theorem IsDrawnOn.comp {g : X ⟶ Y} {g' : Y ⟶ Z} (h : IsDrawnOn N N' g S)
    (h' : IsDrawnOn N' N'' g' S') : IsDrawnOn N N'' (g ≫ g') (S' ++ S) := by
  obtain ⟨e, e', h⟩ := h
  obtain ⟨e₁, e₂, h'⟩ := h'
  refine ⟨e, e₂, ?_⟩
  have := h.comp h'
  simpa using this

/-- A drawn morphism beside a summand on its left. -/
theorem IsDrawnOn.whiskerLeft {g : X ⟶ Y} (h : IsDrawnOn N N' g S) (x : κ × κ × κ) {A : C}
    (hA : A = tripleObj F x) : IsDrawnOn (x :: N) (x :: N') (A ◁ g) S := by
  obtain ⟨e, e', h⟩ := h
  subst hA e e'
  refine ⟨rfl, rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp] at h ⊢
  refine (h.padLeft (triple x.1 x.2.1 x.2.2)).of_heq rfl rfl (heq_of_eq ?_)
  have key : ∀ {T W E E' P P' G G' : C} (a : T ≅ W) (i : E ≅ G) (i' : E' ≅ G')
      (p : P ≅ T ⊗ E) (p' : P' ≅ T ⊗ E') (g : G ⟶ G'),
      p.hom ≫ T ◁ (i.hom ≫ g ≫ i'.inv) ≫ p'.inv =
        (p ≪≫ (a ⊗ᵢ i)).hom ≫ 𝟙 _ ≫ W ◁ g ≫ 𝟙 _ ≫ (p' ≪≫ (a ⊗ᵢ i')).inv := by
    intro T W E E' P P' G G' a i i' p p' g
    simp [← id_tensorHom]
  exact key (tripleIso F x.1 x.2.1 x.2.2) (lineIso F N) (lineIso F N') _ _ g

/-- A morphism of two summands beside summands on its right. -/
theorem IsDrawnOn.pair_whiskerRight {a b c d : κ × κ × κ}
    {m : tripleObj F a ⊗ tripleObj F b ⟶ tripleObj F c ⊗ tripleObj F d}
    (h : IsDrawnOn [a, b] [c, d] (tripleObj F a ◁ (ρ_ (tripleObj F b)).hom ≫ m ≫
      tripleObj F c ◁ (ρ_ (tripleObj F d)).inv) S) (R : List (κ × κ × κ)) :
    IsDrawnOn (a :: b :: R) (c :: d :: R)
      ((α_ (tripleObj F a) (tripleObj F b) (tensorList (tripleObj F) R)).inv ≫ m ▷ _ ≫
        (α_ (tripleObj F c) (tripleObj F d) (tensorList (tripleObj F) R)).hom) S := by
  obtain ⟨_, _, h⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  refine (h.padRight (tripleEnds R)).of_heq rfl rfl (heq_of_eq ?_)
  have line : ∀ a b : κ × κ × κ, (lineIso F (a :: b :: R)).hom =
      (tensorListAppendIso (endObject F) (tripleEnds [a, b]) (tripleEnds R)).hom ≫
        (((lineIso F [a, b]).hom ≫ tripleObj F a ◁ (ρ_ (tripleObj F b)).hom) ⊗ₘ
          (lineIso F R).hom) ≫
          (α_ (tripleObj F a) (tripleObj F b) (tensorList (tripleObj F) R)).hom := fun a b => by
    simp [lineIso, tripleEnds, tripleIso, tensorHom_def]
    dsimp [endsObject, endObject, signedObject, tripleObj, triple, tensorList, whiskerLeftIso]
    monoidal
  have key : ∀ {E₂ E₂' E P P' A B A' B' G : C} (p : P ≅ E₂ ⊗ E) (p' : P' ≅ E₂' ⊗ E)
      (l : E₂ ≅ A ⊗ (B ⊗ 𝟙_ C)) (l' : E₂' ≅ A' ⊗ (B' ⊗ 𝟙_ C)) (i : E ≅ G)
      (L : P ≅ A ⊗ B ⊗ G) (L' : P' ≅ A' ⊗ B' ⊗ G) (m : A ⊗ B ⟶ A' ⊗ B'),
      L.hom = p.hom ≫ ((l.hom ≫ A ◁ (ρ_ B).hom) ⊗ₘ i.hom) ≫ (α_ A B G).hom →
      L'.hom = p'.hom ≫ ((l'.hom ≫ A' ◁ (ρ_ B').hom) ⊗ₘ i.hom) ≫ (α_ A' B' G).hom →
      p.hom ≫ (l.hom ≫ 𝟙 _ ≫ (A ◁ (ρ_ B).hom ≫ m ≫ A' ◁ (ρ_ B').inv) ≫ 𝟙 _ ≫ l'.inv) ▷ E ≫
          p'.inv =
        L.hom ≫ 𝟙 _ ≫ ((α_ A B G).inv ≫ m ▷ G ≫ (α_ A' B' G).hom) ≫ 𝟙 _ ≫ L'.inv := by
    intro E₂ E₂' E P P' A B A' B' G p p' l l' i L L' m hL hL'
    obtain rfl : L = p ≪≫ ((l ≪≫ whiskerLeftIso A (ρ_ B)) ⊗ᵢ i) ≪≫ α_ A B G :=
      Iso.ext (by simpa using hL)
    obtain rfl : L' = p' ≪≫ ((l' ≪≫ whiskerLeftIso A' (ρ_ B')) ⊗ᵢ i) ≪≫ α_ A' B' G :=
      Iso.ext (by simpa using hL')
    simp [← tensorHom_id]
  exact key _ _ (lineIso F [a, b]) (lineIso F [c, d]) (lineIso F R) _ _ m
    (line a b) (line c d)

/-- A morphism of two summands drawn among summands: the step of `LineMove.beside` is drawn. -/
theorem IsDrawnOn.beside {α : Type w'} {f : α → C} {a b c d : κ × κ × κ} {x y x' y' : α}
    (ha : tripleObj F a = f x) (hb : tripleObj F b = f y) (hc : tripleObj F c = f x')
    (hd : tripleObj F d = f y') {M : f x ⊗ f y ⟶ f x' ⊗ f y'}
    {m : tripleObj F a ⊗ tripleObj F b ⟶ tripleObj F c ⊗ tripleObj F d} (hM : HEq M m)
    (hm : IsDrawnOn [a, b] [c, d] (tripleObj F a ◁ (ρ_ (tripleObj F b)).hom ≫ m ≫
      tripleObj F c ◁ (ρ_ (tripleObj F d)).inv) S) {r : List (κ × κ × κ)} {r' : List α}
    (hr : r.map (tripleObj F) = r'.map f) :
    ∀ {l : List (κ × κ × κ)} {l' : List α}, l.map (tripleObj F) = l'.map f →
      IsDrawnOn (l ++ a :: b :: r) (l ++ c :: d :: r) (LineMove.beside l' M r') S
  | [], [], _ => by
    have key : ∀ {A B A' B' R : C} (_ : A = tripleObj F a) (_ : B = tripleObj F b)
        (_ : A' = tripleObj F c) (_ : B' = tripleObj F d) (_ : R = tensorList (tripleObj F) r)
        (M' : A ⊗ B ⟶ A' ⊗ B'), HEq M' m → IsDrawnOn (a :: b :: r) (c :: d :: r)
          ((α_ A B R).inv ≫ M' ▷ R ≫ (α_ A' B' R).hom) S := by
      intro A B A' B' R eA eB eA' eB' eR M' hM'
      subst eA eB eA' eB' eR
      rw [eq_of_heq hM']
      exact hm.pair_whiskerRight r
    exact key ha.symm hb.symm hc.symm hd.symm (tensorList_congr hr.symm) _ hM
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e
  | z :: l, z' :: l', e => (IsDrawnOn.beside ha hb hc hd hM hm hr
      (List.cons.inj e).2).whiskerLeft z (List.cons.inj e).1.symm

/-- A step between lines given by functions of the places is drawn on names given alike. -/
theorem IsDrawnOn.stepAt {α : Type w'} {f : α → C} {n : ℕ} {g g' : Fin (n + 1) → α}
    {names names' : Fin (n + 1) → κ × κ × κ} {p : Fin n}
    (h : ∀ q, q ≠ p.castSucc → q ≠ p.succ → g' q = g q)
    (h' : ∀ q, q ≠ p.castSucc → q ≠ p.succ → names' q = names q)
    (hg : ∀ q, tripleObj F (names q) = f (g q)) (hg' : ∀ q, tripleObj F (names' q) = f (g' q))
    {M : f (g p.castSucc) ⊗ f (g p.succ) ⟶ f (g' p.castSucc) ⊗ f (g' p.succ)}
    {m : tripleObj F (names p.castSucc) ⊗ tripleObj F (names p.succ) ⟶
      tripleObj F (names' p.castSucc) ⊗ tripleObj F (names' p.succ)} (hM : HEq M m)
    (hm : IsDrawnOn [names p.castSucc, names p.succ] [names' p.castSucc, names' p.succ]
      (tripleObj F (names p.castSucc) ◁ (ρ_ (tripleObj F (names p.succ))).hom ≫ m ≫
        tripleObj F (names' p.castSucc) ◁ (ρ_ (tripleObj F (names' p.succ))).inv) S) :
    IsDrawnOn (List.ofFn names) (List.ofFn names') (LineMove.stepAt h M) S := by
  have hmap : (List.ofFn names).map (tripleObj F) = (List.ofFn g).map f := by
    simp only [List.map_ofFn]
    exact congrArg List.ofFn (funext hg)
  have hb := IsDrawnOn.beside (hg _) (hg _) (hg' _) (hg' _) hM hm
    (r := (List.ofFn names).drop (p + 2)) (r' := (List.ofFn g).drop (p + 2))
    (by rw [List.map_drop, List.map_drop, hmap])
    (l := (List.ofFn names).take p) (l' := (List.ofFn g).take p)
    (by rw [List.map_take, List.map_take, hmap])
  rw [← LineMove.ofFn_split, ← LineMove.ofFn_split_of_eq h'] at hb
  have e : tensorList f (List.ofFn g) = tensorList (tripleObj F) (List.ofFn names) :=
    tensorList_congr hmap.symm
  have e' : tensorList f (List.ofFn g') = tensorList (tripleObj F) (List.ofFn names') :=
    tensorList_congr (by simp only [List.map_ofFn]; exact congrArg List.ofFn (funext hg').symm)
  obtain ⟨e₁, e₂, hd⟩ := hb
  refine ⟨e, e', ?_⟩
  simpa [LineMove.stepAt] using hd

/-- A composite of drawn steps is drawn by their blocks, those of the last step first. -/
theorem IsDrawnOn.composite : ∀ {N : ℕ} {Z : Fin (N + 1) → C}
    {g : ∀ t : Fin N, Z t.castSucc ⟶ Z t.succ} {names : Fin (N + 1) → List (κ × κ × κ)}
    {blocks : Fin N → List (Block F)}, Z 0 = tensorList (tripleObj F) (names 0) →
    (∀ t, IsDrawnOn (names t.castSucc) (names t.succ) (g t) (blocks t)) →
      IsDrawnOn (names 0) (names (Fin.last N)) (LineMove.composite Z g)
        (List.ofFn blocks).reverse.flatten
  | 0, _, _, _, _, h₀, _ => by simpa [LineMove.composite] using isDrawnOn_eqToHom h₀ rfl
  | N + 1, Z, g, names, blocks, h₀, h => by
    obtain ⟨_, e, _⟩ := id (h 0)
    have := (h 0).comp (IsDrawnOn.composite (Z := (Z ·.succ)) (names := (names ·.succ))
      (blocks := fun t => blocks t.succ) e fun t => h t.succ)
    rw [List.ofFn_succ, List.reverse_cons, List.flatten_append, List.flatten_singleton]
    exact this

end FusionCode

end Canon
