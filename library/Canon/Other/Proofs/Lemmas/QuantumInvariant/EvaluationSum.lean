import Canon.Other.Proofs.Category.ModifiedTrace
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Pairing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso

/-!
# A direct sum as the colour of a component

When the colour of a label is a direct sum of two objects, the idempotents of the two summands,
put on every line of a diagram, write its morphism as a sum over choices of a summand at every
end of that label. A choice contributes nothing unless it is carried along crossings and extrema.
If the only choices carried along are the two constant ones, which is so when the label is that of
one component, a modified trace of the diagram is the sum of those for the two summands.

## Main definitions

* `Canon.ColourSplit`, `Canon.ColourSplit.IsChain`

## Main results

* `Canon.ColourSplit.trace_evalPath_add`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u w w' x

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A middle morphism between morphisms that respect the splittings of its ends, on the right. -/
lemma whiskerLeft_sandwich {P P' R R' L L' Q Q' S S' : C} (i : P ≅ L ⊗ Q) (i' : P' ≅ L' ⊗ Q')
    (o : R ≅ L ⊗ S) (o' : R' ≅ L' ⊗ S') {U : P' ⟶ P} {V : R ⟶ R'} {a : L' ⟶ L} {b : L ⟶ L'}
    {q : Q' ⟶ Q} {s : S ⟶ S'} (hU : U ≫ i.hom = i'.hom ≫ (a ⊗ₘ q))
    (hV : V ≫ o'.hom = o.hom ≫ (b ⊗ₘ s)) (m : Q ⟶ S) :
    U ≫ (i.hom ≫ L ◁ m ≫ o.inv) ≫ V = i'.hom ≫ ((a ≫ b) ⊗ₘ (q ≫ m ≫ s)) ≫ o'.inv := by
  have hV' : o.inv ≫ V = (b ⊗ₘ s) ≫ o'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hV]
  simp only [Category.assoc, hV', reassoc_of% hU, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- A middle morphism between morphisms that respect the splittings of its ends, on the left. -/
lemma whiskerRight_sandwich {P P' R R' L L' Q Q' S S' : C} (i : P ≅ Q ⊗ L) (i' : P' ≅ Q' ⊗ L')
    (o : R ≅ S ⊗ L) (o' : R' ≅ S' ⊗ L') {U : P' ⟶ P} {V : R ⟶ R'} {a : L' ⟶ L} {b : L ⟶ L'}
    {q : Q' ⟶ Q} {s : S ⟶ S'} (hU : U ≫ i.hom = i'.hom ≫ (q ⊗ₘ a))
    (hV : V ≫ o'.hom = o.hom ≫ (s ⊗ₘ b)) (m : Q ⟶ S) :
    U ≫ (i.hom ≫ m ▷ L ≫ o.inv) ≫ V = i'.hom ≫ ((q ≫ m ≫ s) ⊗ₘ (a ≫ b)) ≫ o'.inv := by
  have hV' : o.inv ≫ V = (s ⊗ₘ b) ≫ o'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hV]
  simp only [Category.assoc, hV', reassoc_of% hU, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

variable [RightRigidCategory C] {κ : Type w}

/-- Morphisms of the colours in both directions give one between the objects of an end. -/
def endHom {F F' : κ → C} (φ : ∀ c, F c ⟶ F' c) (ψ : ∀ c, F' c ⟶ F c) :
    ∀ a : TangleEnd κ, endObject F a ⟶ endObject F' a
  | (c, true) => φ c
  | (c, false) => (ψ c)ᘁ

lemma endHom_comp {F F' F'' : κ → C} (φ : ∀ c, F c ⟶ F' c) (ψ : ∀ c, F' c ⟶ F c)
    (φ' : ∀ c, F' c ⟶ F'' c) (ψ' : ∀ c, F'' c ⟶ F' c) :
    ∀ a, endHom φ ψ a ≫ endHom φ' ψ' a = endHom (fun c => φ c ≫ φ' c) (fun c => ψ' c ≫ ψ c) a
  | (_, true) => rfl
  | (_, false) => comp_rightAdjointMate.symm

lemma endHom_id (F : κ → C) : ∀ a, endHom (fun c => 𝟙 (F c)) (fun c => 𝟙 (F c)) a = 𝟙 _
  | (_, true) => rfl
  | (_, false) => rightAdjointMate_id

/-- Morphisms on the ends give one on a line of ends. -/
def endsHom {F F' : κ → C} (φ : ∀ a, endObject F a ⟶ endObject F' a) :
    ∀ s, endsObject F s ⟶ endsObject F' s
  | [] => 𝟙 _
  | a :: s => φ a ⊗ₘ endsHom φ s

lemma endsHom_append {F F' : κ → C} (φ : ∀ a, endObject F a ⟶ endObject F' a) :
    ∀ s t, endsHom φ (s ++ t) ≫ (tensorListAppendIso _ s t).hom =
      (tensorListAppendIso _ s t).hom ≫ (endsHom φ s ⊗ₘ endsHom φ t)
  | [], t => by
    simp [endsHom, id_tensorHom]
  | _ :: s, t => associator_inv_square (endsHom_append φ s t)

lemma endsHom_comp {F F' F'' : κ → C} (φ : ∀ a, endObject F a ⟶ endObject F' a)
    (φ' : ∀ a, endObject F' a ⟶ endObject F'' a) :
    ∀ s, endsHom φ s ≫ endsHom φ' s = endsHom (fun a => φ a ≫ φ' a) s
  | [] => Category.comp_id _
  | a :: s => by simp [endsHom, endsHom_comp φ φ' s]

lemma endsHom_id (F : κ → C) : ∀ s, endsHom (fun a => 𝟙 (endObject F a)) s = 𝟙 _
  | [] => rfl
  | a :: s => by rw [endsHom, endsHom_id F s]; exact id_tensorHom_id _ _

section Dinatural

variable [BraidedCategory C] [RibbonCategory C]

open RibbonCategory

lemma leftEvaluation_dinatural {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ leftEvaluation Y = X ◁ fᘁ ≫ leftEvaluation X := by
  simp only [leftEvaluation]
  rw [← comp_whiskerRight_assoc, twist_naturality, comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← rightAdjointMate_comp_evaluation,
    ← BraidedCategory.braiding_naturality_right_assoc, whisker_exchange_assoc]

lemma leftCoevaluation_dinatural {X Y : C} (f : X ⟶ Y) :
    leftCoevaluation Y ≫ fᘁ ▷ Y = leftCoevaluation X ≫ (Xᘁ : C) ◁ f := by
  simp only [leftCoevaluation, Category.assoc]
  rw [whisker_exchange, ← BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc,
    coevaluation_comp_rightAdjointMate, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp,
    twist_naturality, MonoidalCategory.whiskerLeft_comp]

omit [BraidedCategory C] [RibbonCategory C] in
lemma coevaluation_tensorHom {X Y Z : C} (φ : X ⟶ Y) (ψ : Z ⟶ X) :
    η_ X Xᘁ ≫ (φ ⊗ₘ ψᘁ) = η_ Z Zᘁ ≫ (ψ ≫ φ) ▷ (Zᘁ : C) := by
  rw [tensorHom_def', ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc,
    comp_whiskerRight]

lemma leftCoevaluation_tensorHom {X Y Z : C} (φ : X ⟶ Y) (ψ : Z ⟶ X) :
    leftCoevaluation X ≫ (ψᘁ ⊗ₘ φ) = leftCoevaluation Z ≫ (Zᘁ : C) ◁ (ψ ≫ φ) := by
  rw [tensorHom_def, ← Category.assoc, leftCoevaluation_dinatural, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]

lemma tensorHom_leftEvaluation {X Y Z : C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ⊗ₘ ψᘁ) ≫ leftEvaluation Y = (φ ≫ ψ) ▷ (Zᘁ : C) ≫ leftEvaluation Z := by
  rw [tensorHom_def, Category.assoc, ← leftEvaluation_dinatural, comp_whiskerRight,
    Category.assoc]

omit [BraidedCategory C] [RibbonCategory C] in
lemma tensorHom_evaluation {X Y Z : C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (ψᘁ ⊗ₘ φ) ≫ ε_ Y Yᘁ = (Zᘁ : C) ◁ (φ ≫ ψ) ≫ ε_ Z Zᘁ := by
  rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Dinatural

/-- The colour `F` is, at the label `δ`, the direct sum of the colours `Fb true` and `Fb false`,
and at every other label isomorphic to both. -/
structure ColourSplit [Preadditive C] (δ : κ) (F : κ → C) (Fb : Bool → κ → C) where
  /-- The inclusions. -/
  incl : ∀ b c, Fb b c ⟶ F c
  /-- The projections. -/
  proj : ∀ b c, F c ⟶ Fb b c
  incl_proj : ∀ b c, incl b c ≫ proj b c = 𝟙 _
  incl_proj_ne : incl true δ ≫ proj false δ = 0 ∧ incl false δ ≫ proj true δ = 0
  total : proj true δ ≫ incl true δ + proj false δ ≫ incl false δ = 𝟙 _
  proj_incl_away : ∀ b c, c ≠ δ → proj b c ≫ incl b c = 𝟙 _

namespace ColourSplit

open SlicedTangle
open scoped Classical

variable {δ : κ} {F : κ → C} {Fb : Bool → κ → C}

section Patterns

variable (δ) in
/-- The choices allowed at an end: both summands at the label, only the first elsewhere. -/
def bits (a : TangleEnd κ) : Finset Bool := if a.1 = δ then Finset.univ else {true}

variable (δ) in
/-- The choices allowed on a line. -/
def patterns : List (TangleEnd κ) → Finset (List Bool)
  | [] => {[]}
  | a :: s => (bits δ a ×ˢ patterns s).image fun p => p.1 :: p.2

variable (δ) in
/-- The choice of `b` at every end of the label. -/
def constPattern (b : Bool) (s : List (TangleEnd κ)) : List Bool :=
  s.map fun a => if a.1 = δ then b else true

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
lemma length_of_mem_patterns : ∀ {s : List (TangleEnd κ)} {S : List Bool},
    S ∈ patterns δ s → S.length = s.length
  | [], S, h => by simp_all [patterns]
  | a :: s, S, h => by
    obtain ⟨⟨b, T⟩, hT, rfl⟩ := Finset.mem_image.1 h
    simp [length_of_mem_patterns (Finset.mem_product.1 hT).2]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
lemma mem_patterns_append : ∀ {s t : List (TangleEnd κ)} {S : List Bool},
    S ∈ patterns δ (s ++ t) →
      ∃ A ∈ patterns δ s, ∃ B ∈ patterns δ t, S = A ++ B
  | [], t, S, h => ⟨[], by simp [patterns], S, h, rfl⟩
  | a :: s, t, S, h => by
    obtain ⟨⟨b, T⟩, hT, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hb, hT⟩ := Finset.mem_product.1 hT
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_patterns_append hT
    exact ⟨b :: A, Finset.mem_image.2 ⟨(b, A), Finset.mem_product.2 ⟨hb, hA⟩, rfl⟩, B, hB, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
lemma constPattern_mem : ∀ (b : Bool) (s : List (TangleEnd κ)),
    constPattern δ b s ∈ patterns δ s
  | _, [] => by simp [constPattern, patterns]
  | b, a :: s => Finset.mem_image.2 ⟨(if a.1 = δ then b else true, constPattern δ b s),
      Finset.mem_product.2 ⟨by unfold bits; split_ifs <;> simp, constPattern_mem b s⟩, rfl⟩

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

/-- What an elementary tangle does to choices: a crossing carries them along, the two ends of an
extremum have equal ones. -/
def IsCarried : Generator κ Coupon → List Bool → List Bool → Prop
  | .crossing _ _ _, M, N => ∃ p q, M = [p, q] ∧ N = [q, p]
  | .cup _, _, N => ∃ p, N = [p, p]
  | .cap _, M, _ => ∃ p, M = [p, p]
  | .coupon _, _, _ => True

/-- A slice carries the choices `S` below to the choices `T` above. -/
def IsStep (x : Slice κ Coupon) (S T : List Bool) : Prop :=
  ∃ A M N B, S = A ++ (M ++ B) ∧ T = A ++ (N ++ B) ∧ A.length = x.left.length ∧
    M.length = x.gen.src.length ∧ N.length = x.gen.tgt.length ∧ IsCarried x.gen M N

/-- Choices on the lines above the slices of a word, carried along from `S`. -/
def IsChain : List Bool → List (Slice κ Coupon) → List (List Bool) → Prop
  | _, [], [] => True
  | S, x :: w, U :: Us => IsStep x S U ∧ IsChain U w Us
  | _, _, _ => False

variable (δ) in
/-- All choices on the lines above the slices of a word. -/
def chains : List (Slice κ Coupon) → Finset (List (List Bool))
  | [] => {[]}
  | x :: w => (patterns δ x.tgt ×ˢ chains w).image fun p => p.1 :: p.2

variable (δ) in
/-- The constant choice of `b` on the lines above the slices of a word. -/
def constChain (b : Bool) (w : List (Slice κ Coupon)) : List (List Bool) :=
  w.map fun x => constPattern δ b x.tgt

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
lemma constChain_mem : ∀ (b : Bool) (w : List (Slice κ Coupon)),
    constChain δ b w ∈ chains δ w
  | _, [] => by simp [constChain, chains]
  | b, x :: w => Finset.mem_image.2 ⟨(constPattern δ b x.tgt, constChain δ b w),
      Finset.mem_product.2 ⟨constPattern_mem _ _, constChain_mem b w⟩, rfl⟩

/-- The choices on the topmost line. -/
def top (S : List Bool) : List (List Bool) → List Bool
  | [] => S
  | U :: Us => top U Us

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
lemma top_mem : ∀ {s t : List (TangleEnd κ)} {S : List Bool} {w : List (Slice κ Coupon)}
    {Us : List (List Bool)}, IsPath s w t → S ∈ patterns δ s → Us ∈ chains δ w →
      top S Us ∈ patterns δ t
  | s, t, S, [], Us, h, hS, hU => by
    obtain rfl : s = t := h
    obtain rfl : Us = [] := Finset.mem_singleton.1 hU
    exact hS
  | _, _, S, x :: w, Us, h, _, hU => by
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    exact top_mem (S := U) h.2 hU hUs

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
lemma top_constChain : ∀ {s t : List (TangleEnd κ)} (b : Bool) {w : List (Slice κ Coupon)},
    IsPath s w t → top (constPattern δ b s) (constChain δ b w) = constPattern δ b t
  | s, t, b, [], h => by
    obtain rfl : s = t := h
    rfl
  | _, _, b, x :: w, h => top_constChain (s := x.tgt) b h.2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
lemma IsChain.append : ∀ {S : List Bool} {p q : List (Slice κ Coupon)} {U V : List (List Bool)},
    IsChain S p U → IsChain (top S U) q V → IsChain S (p ++ q) (U ++ V)
  | _, [], _, [], _, _, hV => hV
  | _, _ :: _, _, _ :: _, _, hU, hV => ⟨hU.1, IsChain.append hU.2 hV⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
lemma IsChain.length_eq : ∀ {S : List Bool} {w : List (Slice κ Coupon)} {U : List (List Bool)},
    IsChain S w U → U.length = w.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => congrArg (· + 1) (IsChain.length_eq h.2)

end Patterns

variable [Preadditive C]

variable (D : ColourSplit δ F Fb)

/-- The idempotent of a summand at a label. -/
def idem (b : Bool) (c : κ) : F c ⟶ F c :=
  if c = δ then D.proj b c ≫ D.incl b c else bif b then 𝟙 _ else 0

omit [MonoidalCategory C] [RightRigidCategory C] in
lemma idem_comp_self (b : Bool) (c : κ) : D.idem b c ≫ D.idem b c = D.idem b c := by
  unfold idem
  split_ifs
  · rw [Category.assoc, ← Category.assoc (D.incl b c), D.incl_proj, Category.id_comp]
  · cases b <;> simp

omit [MonoidalCategory C] [RightRigidCategory C] in
lemma idem_comp_ne {b b' : Bool} (h : b ≠ b') (c : κ) : D.idem b c ≫ D.idem b' c = 0 := by
  unfold idem
  split_ifs with hc
  · subst hc
    rw [Category.assoc, ← Category.assoc (D.incl b c)]
    cases b <;> cases b' <;>
      first | exact absurd rfl h | simp [D.incl_proj_ne.1, D.incl_proj_ne.2]
  · cases b <;> cases b' <;> first | exact absurd rfl h | simp

omit [MonoidalCategory C] [RightRigidCategory C] in
lemma idem_true_add_false (c : κ) : D.idem true c + D.idem false c = 𝟙 _ := by
  unfold idem
  split_ifs with hc
  · subst hc; exact D.total
  · simp

/-- The idempotent of a choice at an end. -/
def endIdem (b : Bool) : ∀ a, endObject F a ⟶ endObject F a := endHom (D.idem b) (D.idem b)

lemma endIdem_comp_self (b : Bool) (a : TangleEnd κ) :
    D.endIdem b a ≫ D.endIdem b a = D.endIdem b a := by
  rw [endIdem, endHom_comp]
  simp only [idem_comp_self]

variable [MonoidalPreadditive C]

lemma endIdem_comp_ne {b b' : Bool} (h : b ≠ b') (a : TangleEnd κ) :
    D.endIdem b a ≫ D.endIdem b' a = 0 := by
  rw [endIdem, endIdem, endHom_comp]
  simp only [idem_comp_ne D h, idem_comp_ne D h.symm]
  obtain ⟨c, _ | _⟩ := a
  · simp [endHom, rightAdjointMate]
    rfl
  · rfl

lemma sum_endIdem (a : TangleEnd κ) : ∑ b ∈ bits δ a, D.endIdem b a = 𝟙 _ := by
  have h : D.endIdem true a + D.endIdem false a = 𝟙 _ := by
    obtain ⟨c, _ | _⟩ := a
    · show (D.idem true c)ᘁ + (D.idem false c)ᘁ = _
      rw [← rightAdjointMate_add, idem_true_add_false, rightAdjointMate_id]
      rfl
    · exact D.idem_true_add_false c
  unfold bits
  split_ifs with ha
  · rw [Fintype.sum_bool, h]
  · rw [Finset.sum_singleton]
    obtain ⟨c, _ | _⟩ := a
    · simp [endIdem, endHom, idem, if_neg (show c ≠ δ from ha)]
      rfl
    · simp [endIdem, endHom, idem, if_neg (show c ≠ δ from ha)]
      rfl

/-- The idempotent of choices on a line. -/
def lineIdem : ∀ (s : List (TangleEnd κ)), List Bool → (endsObject F s ⟶ endsObject F s)
  | [], _ => 𝟙 _
  | a :: s, S => D.endIdem S.headI a ⊗ₘ lineIdem s S.tail

omit [MonoidalPreadditive C] in
lemma lineIdem_append : ∀ (s t : List (TangleEnd κ)) {A : List Bool} (B : List Bool),
    A.length = s.length → D.lineIdem (s ++ t) (A ++ B) ≫ (tensorListAppendIso _ s t).hom =
      (tensorListAppendIso _ s t).hom ≫ (D.lineIdem s A ⊗ₘ D.lineIdem t B)
  | [], t, [], B, _ => by
    simp [lineIdem, id_tensorHom]
  | _ :: s, t, _ :: A, B, h => associator_inv_square (lineIdem_append s t B (by simpa using h))

omit [MonoidalPreadditive C] in
lemma lineIdem_comp_self : ∀ (s : List (TangleEnd κ)) (S : List Bool),
    D.lineIdem s S ≫ D.lineIdem s S = D.lineIdem s S
  | [], _ => Category.comp_id _
  | a :: s, S => by simp [lineIdem, lineIdem_comp_self s, endIdem_comp_self]

lemma lineIdem_comp_ne : ∀ {s : List (TangleEnd κ)} {S T : List Bool}, S.length = s.length →
    T.length = s.length → S ≠ T → D.lineIdem s S ≫ D.lineIdem s T = 0
  | [], S, T, hS, hT, h => absurd ((List.length_eq_zero_iff.1 hS).trans
      (List.length_eq_zero_iff.1 hT).symm) h
  | a :: s, x :: S, y :: T, hS, hT, h => by
    by_cases e : x = y
    · subst e
      simp [lineIdem, lineIdem_comp_ne (s := s) (S := S) (T := T) (by simpa using hS)
        (by simpa using hT) (by simpa using h)]
      rfl
    · simp [lineIdem, D.endIdem_comp_ne e]
      rfl

lemma sum_lineIdem : ∀ s : List (TangleEnd κ), ∑ S ∈ patterns δ s, D.lineIdem s S = 𝟙 _
  | [] => Finset.sum_singleton _ _
  | a :: s => by
    rw [patterns, Finset.sum_image (fun p _ q _ h => by simpa [Prod.ext_iff] using h),
      Finset.sum_product]
    show ∑ b ∈ bits δ a, ∑ S ∈ patterns δ s, (D.endIdem b a ⊗ₘ D.lineIdem s S) =
      𝟙 (endObject F a ⊗ endsObject F s)
    rw [← id_tensorHom_id, ← D.sum_endIdem a, ← sum_lineIdem s, sum_tensor]
    simp only [tensor_sum]

/-- The inclusion of the summand `b` on a line. -/
def lineIncl (b : Bool) : ∀ s, endsObject (Fb b) s ⟶ endsObject F s :=
  endsHom (endHom (D.incl b) (D.proj b))

/-- The projection to the summand `b` on a line. -/
def lineProj (b : Bool) : ∀ s, endsObject F s ⟶ endsObject (Fb b) s :=
  endsHom (endHom (D.proj b) (D.incl b))

omit [MonoidalPreadditive C] in
lemma endIncl_proj (b : Bool) (a : TangleEnd κ) :
    endHom (D.incl b) (D.proj b) a ≫ endHom (D.proj b) (D.incl b) a = 𝟙 _ := by
  simp only [endHom_comp, D.incl_proj, endHom_id]

omit [MonoidalPreadditive C] in
lemma lineIncl_proj (b : Bool) (s : List (TangleEnd κ)) :
    D.lineIncl b s ≫ D.lineProj b s = 𝟙 _ := by
  rw [lineIncl, lineProj, endsHom_comp]
  simp only [endIncl_proj, endsHom_id]

omit [MonoidalPreadditive C] in
lemma lineProj_incl (b : Bool) : ∀ s,
    D.lineProj b s ≫ D.lineIncl b s = D.lineIdem s (constPattern δ b s)
  | [] => Category.comp_id _
  | a :: s => by
    show (_ ⊗ₘ D.lineProj b s) ≫ (_ ⊗ₘ D.lineIncl b s) = _ ⊗ₘ _
    rw [tensorHom_comp_tensorHom, endHom_comp, lineProj_incl b s]
    refine congrArg₂ (· ⊗ₘ ·) ?_ rfl
    have h : ∀ c, D.proj b c ≫ D.incl b c = D.idem (if c = δ then b else true) c := fun c => by
      by_cases hc : c = δ
      · rw [idem, if_pos hc, if_pos hc]
      · simpa [idem, hc] using D.proj_incl_away b c hc
    obtain ⟨c, _ | _⟩ := a
    · exact congrArg (fun f : F c ⟶ F c => fᘁ) (h c)
    · exact h c

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  {Gb : ∀ b, ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t →
    (endsObject (Fb b) s ⟶ endsObject (Fb b) t)}

omit [MonoidalPreadditive C] [Preadditive C] [RibbonCategory C] in
lemma crossingMap_comm {F' : κ → C} {a a' : TangleEnd κ} (u : endObject F a ⟶ endObject F' a)
    (v : endObject F a' ⟶ endObject F' a') (o : Bool) :
    crossingMap F a a' o ≫ (v ⊗ₘ u) = (u ⊗ₘ v) ≫ crossingMap F' a a' o := by
  cases o
  · simp only [crossingMap]
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, BraidedCategory.braiding_naturality]
  · exact (BraidedCategory.braiding_naturality _ _).symm

omit [MonoidalPreadditive C] in
lemma cupMap_proj (b : Bool) : ∀ a : TangleEnd κ, cupMap F a ≫
    (endHom (D.proj b) (D.incl b) a ⊗ₘ endHom (D.proj b) (D.incl b) a.flip) = cupMap (Fb b) a
  | (c, true) => by
    refine (coevaluation_tensorHom (D.proj b c) (D.incl b c)).trans ?_
    rw [D.incl_proj, id_whiskerRight, Category.comp_id]
    rfl
  | (c, false) => by
    refine (leftCoevaluation_tensorHom (D.proj b c) (D.incl b c)).trans ?_
    rw [D.incl_proj, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rfl

omit [MonoidalPreadditive C] in
lemma incl_capMap (b : Bool) : ∀ a : TangleEnd κ,
    (endHom (D.incl b) (D.proj b) a ⊗ₘ endHom (D.incl b) (D.proj b) a.flip) ≫ capMap F a =
      capMap (Fb b) a
  | (c, true) => by
    refine (tensorHom_leftEvaluation (D.incl b c) (D.proj b c)).trans ?_
    rw [D.incl_proj, id_whiskerRight, Category.id_comp]
    rfl
  | (c, false) => by
    refine (tensorHom_evaluation (D.incl b c) (D.proj b c)).trans ?_
    rw [D.incl_proj, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl

lemma cupMap_idem_ne {p q : Bool} (h : p ≠ q) : ∀ a : TangleEnd κ,
    cupMap F a ≫ (D.endIdem p a ⊗ₘ D.endIdem q a.flip) = 0
  | (c, true) => by
    refine (coevaluation_tensorHom (D.idem p c) (D.idem q c)).trans ?_
    simp [D.idem_comp_ne h.symm c]
    rfl
  | (c, false) => by
    refine (leftCoevaluation_tensorHom (D.idem q c) (D.idem p c)).trans ?_
    simp [D.idem_comp_ne h c]
    rfl

lemma idem_capMap_ne {p q : Bool} (h : p ≠ q) : ∀ a : TangleEnd κ,
    (D.endIdem p a ⊗ₘ D.endIdem q a.flip) ≫ capMap F a = 0
  | (c, true) => by
    refine (tensorHom_leftEvaluation (D.idem p c) (D.idem q c)).trans ?_
    simp [D.idem_comp_ne h c]
    rfl
  | (c, false) => by
    refine (tensorHom_evaluation (D.idem q c) (D.idem p c)).trans ?_
    simp [D.idem_comp_ne h.symm c]
    rfl

/-- A choice that an elementary tangle does not carry gives zero. -/
lemma idem_eval_idem_eq_zero (g : Generator κ Coupon) {M N : List Bool}
    (hM : M.length = g.src.length) (hN : N.length = g.tgt.length) (h : ¬ IsCarried g M N) :
    D.lineIdem g.src M ≫ g.eval F G ≫ D.lineIdem g.tgt N = 0 := by
  cases g with
  | crossing a a' o =>
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hM
    obtain ⟨p', q', rfl⟩ := List.length_eq_two.1 hN
    have e : ¬ (p' = q ∧ q' = p) := fun e => h ⟨p, q, rfl, by rw [e.1, e.2]⟩
    show D.lineIdem [a, a'] [p, q] ≫ (Generator.crossing a a' o).eval F G ≫
      D.lineIdem [a', a] [p', q'] = 0
    have key : (Generator.crossing (Coupon := Coupon) a a' o).eval F G ≫
        D.lineIdem [a', a] [p', q'] =
        D.lineIdem [a, a'] [q', p'] ≫ (Generator.crossing a a' o).eval F G :=
      rightUnitor_square (crossingMap_comm (D.endIdem q' a) (D.endIdem p' a') o)
    refine (congrArg (D.lineIdem [a, a'] [p, q] ≫ ·) key).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (D.lineIdem_comp_ne rfl rfl ?_)).trans Limits.zero_comp
    simp only [ne_eq, List.cons.injEq, and_true]
    exact fun e' => e ⟨e'.2.symm, e'.1.symm⟩
  | cup a =>
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hN
    have hpq : p ≠ q := fun e => h ⟨p, e ▸ rfl⟩
    show D.lineIdem [] M ≫ (Generator.cup a).eval F G ≫ D.lineIdem [a, a.flip] [p, q] = 0
    have := cup_square (D.cupMap_idem_ne hpq a)
    exact (congrArg (_ ≫ ·) (this.trans (by simp))).trans Limits.comp_zero
  | cap a =>
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hM
    have hpq : p ≠ q := fun e => h ⟨p, e ▸ rfl⟩
    show D.lineIdem [a, a.flip] [p, q] ≫ (Generator.cap a).eval F G ≫ D.lineIdem [] N = 0
    have := cap_square (D.idem_capMap_ne hpq a)
    refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
    refine this.symm.trans ?_
    simp
    rfl
  | coupon box => exact absurd trivial h

/-- A choice that a slice does not carry gives zero. -/
lemma idem_slice_idem_eq_zero (x : Slice κ Coupon) {S T : List Bool}
    (hS : S ∈ patterns δ x.src) (hT : T ∈ patterns δ x.tgt) (h : ¬ IsStep x S T) :
    D.lineIdem x.src S ≫ x.eval F G ≫ D.lineIdem x.tgt T = 0 := by
  obtain ⟨A, hA, R, hR, rfl⟩ := mem_patterns_append hS
  obtain ⟨M, hM, B, hB, rfl⟩ := mem_patterns_append hR
  obtain ⟨A', hA', R', hR', rfl⟩ := mem_patterns_append hT
  obtain ⟨N, hN, B', hB', rfl⟩ := mem_patterns_append hR'
  have lA := length_of_mem_patterns hA
  have lA' := length_of_mem_patterns hA'
  have lM := length_of_mem_patterns hM
  have lN := length_of_mem_patterns hN
  refine (whiskerLeft_sandwich _ (tensorListAppendIso (endObject F) x.left (x.gen.src ++ x.right))
    _ (tensorListAppendIso (endObject F) x.left (x.gen.tgt ++ x.right))
    (D.lineIdem_append _ _ _ lA) (D.lineIdem_append _ _ _ lA') _).trans ?_
  rw [whiskerRight_sandwich _ (tensorListAppendIso (endObject F) x.gen.src x.right) _
    (tensorListAppendIso (endObject F) x.gen.tgt x.right)
    (D.lineIdem_append _ _ _ lM) (D.lineIdem_append _ _ _ lN)]
  by_cases eA : A = A'
  · subst eA
    by_cases eB : B = B'
    · subst eB
      rw [D.idem_eval_idem_eq_zero G x.gen lM lN fun hc =>
        h ⟨A, M, N, B, rfl, rfl, lA, lM, lN, hc⟩]
      simp
      rfl
    · rw [D.lineIdem_comp_ne (length_of_mem_patterns hB) (length_of_mem_patterns hB') eB]
      simp
      rfl
  · rw [D.lineIdem_comp_ne lA lA' eA]
    simp
    rfl

/-- The morphism of a word with choices on all its lines. -/
def chainEval : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon)), IsPath s w t →
    List Bool → List (List Bool) → (endsObject F s ⟶ endsObject F t)
  | s, _, [], h, S, _ => D.lineIdem s S ≫ eqToHom (congrArg (endsObject F) h)
  | s, _, x :: w, h, S, Us => D.lineIdem s S ≫ eqToHom (congrArg (endsObject F) h.1.symm) ≫
      x.eval F G ≫ chainEval w h.2 Us.headI Us.tail

omit [MonoidalPreadditive C] in
lemma lineIdem_chainEval : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
    (h : IsPath s w t) (S : List Bool) (Us : List (List Bool)),
    D.lineIdem s S ≫ D.chainEval G w h S Us = D.chainEval G w h S Us
  | _, _, [], _, _, _ => by
    rw [chainEval, ← Category.assoc, lineIdem_comp_self]
  | _, _, _ :: _, _, _, _ => by
    rw [chainEval, ← Category.assoc, lineIdem_comp_self]

omit [MonoidalPreadditive C] in
lemma chainEval_lineIdem : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
    (h : IsPath s w t) (S : List Bool) {Us : List (List Bool)}, Us ∈ chains δ w →
    D.chainEval G w h S Us ≫ D.lineIdem t (top S Us) = D.chainEval G w h S Us
  | s, t, [], h, S, Us, hU => by
    obtain rfl : s = t := h
    obtain rfl : Us = [] := Finset.mem_singleton.1 hU
    simp [chainEval, top, lineIdem_comp_self]
  | _, _, x :: w, h, S, Us, hU => by
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    simp only [chainEval, Category.assoc, top, List.headI, List.tail_cons]
    rw [chainEval_lineIdem w h.2 U (Finset.mem_product.1 hp).2]

/-- A word is the sum over all choices on its lines. -/
lemma sum_chainEval : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
    (h : IsPath s w t) (S : List Bool),
    ∑ Us ∈ chains δ w, D.chainEval G w h S Us = D.lineIdem s S ≫ evalPath F G w h
  | _, _, [], _, _ => by
    simp [chains, chainEval, evalPath]
  | _, _, x :: w, h, S => by
    rw [chains, Finset.sum_image (fun p _ q _ e => by simpa [Prod.ext_iff] using e),
      Finset.sum_product]
    simp only [chainEval, List.headI, List.tail_cons, ← Preadditive.comp_sum,
      sum_chainEval w h.2, evalPath]
    rw [← Preadditive.sum_comp, D.sum_lineIdem, Category.id_comp]

/-- Choices that are not carried along give zero. -/
lemma chainEval_eq_zero : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
    (h : IsPath s w t) {S : List Bool} {Us : List (List Bool)}, S ∈ patterns δ s →
    Us ∈ chains δ w → ¬ IsChain S w Us → D.chainEval G w h S Us = 0
  | _, _, [], _, S, Us, _, hU, hc => by
    obtain rfl : Us = [] := Finset.mem_singleton.1 hU
    exact absurd trivial hc
  | _, _, x :: w, h, S, Us, hS, hU, hc => by
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    simp only [chainEval, List.headI, List.tail_cons, eqToHom_refl, Category.id_comp]
    by_cases hx : IsStep x S U
    · rw [chainEval_eq_zero w h' hU hUs fun hc' => hc ⟨hx, hc'⟩]
      simp
    · rw [← D.lineIdem_chainEval G w h' U Us, ← Category.assoc (x.eval F G),
        ← Category.assoc (D.lineIdem x.src S), D.idem_slice_idem_eq_zero G x hS hU hx,
        Limits.zero_comp]

variable (hG : ∀ b ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
  D.lineIncl b s ≫ G box ≫ D.lineProj b t = Gb b box)

include hG in
omit [MonoidalPreadditive C] in
/-- Between the two sides of a summand an elementary tangle is that of the summand. -/
lemma incl_eval_proj (b : Bool) : ∀ g : Generator κ Coupon,
    D.lineIncl b g.src ≫ g.eval F G ≫ D.lineProj b g.tgt = g.eval (Fb b) (Gb b)
  | .crossing a a' o => by
    show D.lineIncl b [a, a'] ≫ (Generator.crossing a a' o).eval F G ≫
      D.lineProj b [a', a] = _
    have key : (Generator.crossing (Coupon := Coupon) a a' o).eval F G ≫
        D.lineProj b [a', a] =
        D.lineProj b [a, a'] ≫ (Generator.crossing a a' o).eval (Fb b) (Gb b) :=
      rightUnitor_square (crossingMap_comm _ _ o)
    refine (congrArg (D.lineIncl b [a, a'] ≫ ·) key).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (D.lineIncl_proj b [a, a'])).trans (Category.id_comp _)
  | .cup a => (Category.id_comp _).trans ((cup_square (D.cupMap_proj b a)).trans
      (Category.id_comp _))
  | .cap a => (congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((cap_square (D.incl_capMap b a)).symm.trans (Category.comp_id _))
  | .coupon box => hG b box

include hG in
omit [MonoidalPreadditive C] in
/-- Between the two sides of a summand a slice is that of the summand. -/
lemma incl_slice_proj (b : Bool) (x : Slice κ Coupon) :
    D.lineIncl b x.src ≫ x.eval F G ≫ D.lineProj b x.tgt = x.eval (Fb b) (Gb b) := by
  refine (whiskerLeft_sandwich _ (tensorListAppendIso (endObject (Fb b)) x.left
    (x.gen.src ++ x.right)) _ (tensorListAppendIso (endObject (Fb b)) x.left
    (x.gen.tgt ++ x.right)) (endsHom_append _ _ _) (endsHom_append _ _ _) _).trans ?_
  rw [whiskerRight_sandwich _ (tensorListAppendIso (endObject (Fb b)) x.gen.src x.right) _
    (tensorListAppendIso (endObject (Fb b)) x.gen.tgt x.right) (endsHom_append _ _ _)
    (endsHom_append _ _ _)]
  show _ ≫ ((D.lineIncl b _ ≫ D.lineProj b _) ⊗ₘ
    (_ ≫ ((D.lineIncl b _ ≫ _ ≫ D.lineProj b _) ⊗ₘ
      (D.lineIncl b _ ≫ D.lineProj b _)) ≫ _)) ≫ _ = _
  rw [D.incl_eval_proj G hG b x.gen, D.lineIncl_proj, D.lineIncl_proj, id_tensorHom,
    tensorHom_id]
  rfl

include hG in
omit [MonoidalPreadditive C] in
/-- The constant choices give the morphism of the summand. -/
lemma chainEval_constChain (b : Bool) : ∀ {s t : List (TangleEnd κ)}
    (w : List (Slice κ Coupon)) (h : IsPath s w t),
    D.chainEval G w h (constPattern δ b s) (constChain δ b w) =
      D.lineProj b s ≫ evalPath (Fb b) (Gb b) w h ≫ D.lineIncl b t
  | s, t, [], h => by
    obtain rfl : s = t := h
    simp [chainEval, evalPath, lineProj_incl]
  | _, _, x :: w, h => by
    obtain ⟨rfl, h'⟩ := h
    simp only [chainEval, constChain, List.map_cons, List.headI, List.tail_cons, evalPath,
      eqToHom_refl, Category.id_comp]
    rw [show w.map (fun x => constPattern δ b x.tgt) = constChain δ b w from rfl,
      chainEval_constChain b w h', ← D.lineProj_incl, Category.assoc,
      ← D.incl_slice_proj G hG b x]
    simp only [Category.assoc]

variable {k : Type x} [CommRing k] [Linear k C] {I : ObjectProperty C}
  {t : ∀ P : C, I P → ((P ⟶ P) →ₗ[k] k)}

include hG in
/-- **A modified trace of a closed diagram is additive in the colour of a component.** -/
theorem trace_evalPath_add (ht : IsModifiedTrace k I t) {s : List (TangleEnd κ)}
    {p q : List (Slice κ Coupon)} (hp : IsPath [] p s) (hq : IsPath s q [])
    (hS : I (endsObject F s)) (hSb : ∀ b, I (endsObject (Fb b) s))
    (hδ : ∃ x ∈ p ++ q, ∃ a ∈ x.tgt, a.1 = δ)
    (hconst : ∀ U ∈ chains δ p, ∀ V ∈ chains δ q, IsChain [] (p ++ q) (U ++ V) →
      ∃ b, U ++ V = constChain δ b (p ++ q)) :
    t _ hS (evalPath F G q hq ≫ evalPath F G p hp) =
      t _ (hSb true) (evalPath (Fb true) (Gb true) q hq ≫ evalPath (Fb true) (Gb true) p hp) +
      t _ (hSb false)
        (evalPath (Fb false) (Gb false) q hq ≫ evalPath (Fb false) (Gb false) p hp) := by
  -- the trace as a sum over choices
  have e₁ : evalPath F G p hp = ∑ U ∈ chains δ p, D.chainEval G p hp [] U := by
    rw [D.sum_chainEval G p hp []]
    exact (Category.id_comp _).symm
  have e₂ : ∀ U ∈ chains δ p, t _ hS (evalPath F G q hq ≫ D.chainEval G p hp [] U) =
      ∑ V ∈ chains δ q,
        t _ hS (D.chainEval G q hq (top [] U) V ≫ D.chainEval G p hp [] U) := fun U hU => by
    rw [← map_sum, ← Preadditive.sum_comp, D.sum_chainEval]
    conv_lhs => rw [← D.chainEval_lineIdem G p hp [] hU, ← Category.assoc, ht.cyclic hS hS]
    rw [Category.assoc]
  rw [e₁, Preadditive.comp_sum, map_sum, Finset.sum_congr rfl e₂, ← Finset.sum_product']
  -- only the constant choices remain
  let c : Bool → List (List Bool) × List (List Bool) := fun b =>
    (constChain δ b p, constChain δ b q)
  have hc : Function.Injective c := fun b b' e => by
    obtain ⟨x, hx, a, ha, rfl⟩ := hδ
    have : constChain a.1 b (p ++ q) = constChain a.1 b' (p ++ q) := by
      simp only [c, Prod.mk.injEq, constChain] at e
      simp [constChain, List.map_append, e.1, e.2]
    simpa using List.map_inj_left.1 (List.map_inj_left.1 this x hx) a ha
  rw [← Finset.sum_subset (s₁ := Finset.univ.image c)]
  · rw [Finset.sum_image hc.injOn, Fintype.sum_bool]
    have term : ∀ b, t _ hS (D.chainEval G q hq (top [] (constChain δ b p)) (constChain δ b q) ≫
        D.chainEval G p hp [] (constChain δ b p)) =
        t _ (hSb b) (evalPath (Fb b) (Gb b) q hq ≫ evalPath (Fb b) (Gb b) p hp) := fun b => by
      have htop : top [] (constChain δ b p) = constPattern δ b s := top_constChain b hp
      have h₁ : D.chainEval G p hp [] (constChain δ b p) =
          evalPath (Fb b) (Gb b) p hp ≫ D.lineIncl b s :=
        (D.chainEval_constChain G hG b p hp).trans (Category.id_comp _)
      have h₂ : D.chainEval G q hq (constPattern δ b s) (constChain δ b q) =
          D.lineProj b s ≫ evalPath (Fb b) (Gb b) q hq :=
        (D.chainEval_constChain G hG b q hq).trans
          (congrArg (_ ≫ ·) (Category.comp_id _))
      rw [htop, h₁, h₂]
      refine ((congrArg (fun f => t _ hS f) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))).trans
        (ht.cyclic hS (hSb b) (D.lineProj b s)
          ((evalPath (Fb b) (Gb b) q hq ≫ evalPath (Fb b) (Gb b) p hp) ≫ D.lineIncl b s))).trans ?_
      refine congrArg (fun f => t _ (hSb b) f) ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (_ ≫ ·) (D.lineIncl_proj b s)).trans (Category.comp_id _)
    exact congrArg₂ (· + ·) (term true) (term false)
  · intro U hU
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hU
    exact Finset.mem_product.2 ⟨constChain_mem b p, constChain_mem b q⟩
  · rintro ⟨U, V⟩ hUV hne
    obtain ⟨hU, hV⟩ := Finset.mem_product.1 hUV
    have hnil : ([] : List Bool) ∈ patterns δ ([] : List (TangleEnd κ)) := by simp [patterns]
    by_cases h₁ : IsChain [] p U
    · by_cases h₂ : IsChain (top [] U) q V
      · obtain ⟨b, e⟩ := hconst U hU V hV (h₁.append h₂)
        rw [constChain, List.map_append] at e
        obtain ⟨rfl, rfl⟩ := List.append_inj e (by simp [h₁.length_eq])
        exact absurd (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩) hne
      · rw [D.chainEval_eq_zero G q hq (top_mem hp hnil hU) hV h₂]
        exact (congrArg (fun f => t _ hS f) Limits.zero_comp).trans (map_zero _)
    · rw [D.chainEval_eq_zero G p hp hnil hU h₁]
      exact (congrArg (fun f => t _ hS f) Limits.comp_zero).trans (map_zero _)

end ColourSplit

end Canon

end
