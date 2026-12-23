/-
Naturality of the moves on words in the morphisms of their letters.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Core

/-!
# Naturality of the moves on words

The twist and the braiding at a place of a word and the contraction of a neighbouring pair commute
with morphisms of the letters.  The products of these morphisms are handled through lists of
arrows, so that words split by concatenation.

## Main results

* `BordismPresentation.ModularFunctor.Labels.exists_twistAt_natural`,
  `BordismPresentation.ModularFunctor.Labels.exists_braidAt_natural`,
  `BordismPresentation.ModularFunctor.Labels.exists_contractPair_natural`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor.Labels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The sources of a list of arrows. -/
abbrev sources (P : List (Arrow C)) : List C :=
  P.map fun a => a.left

/-- The targets of a list of arrows. -/
abbrev targets (P : List (Arrow C)) : List C :=
  P.map fun a => a.right

/-- The product of a list of arrows followed by a morphism of words. -/
def appendHom : ∀ (P : List (Arrow C)) {R R' : List C}, (tensorWord R ⟶ tensorWord R') →
    (tensorWord (sources P ++ R) ⟶ tensorWord (targets P ++ R'))
  | [], _, _, t => t
  | a :: P, _, _, t => a.hom ⊗ₘ appendHom P t

omit [MonoidalCategory C] in
/-- Two nested conjugations are one. -/
theorem conj_conj {X X' X'' Y Y' Y'' : C} (p : X'' = X') (q : X' = X) (f : X ⟶ Y) (r : Y = Y')
    (s : Y' = Y'') : eqToHom p ≫ (eqToHom q ≫ f ≫ eqToHom r) ≫ eqToHom s =
      eqToHom (p.trans q) ≫ f ≫ eqToHom (r.trans s) := by
  subst p q r s
  simp

omit [MonoidalCategory C] in
/-- A commuting square stays one after identifications of its corners. -/
theorem conj_square {X X' Y Y' U U' V V' : C} {f : X ⟶ X'} {a' : X' ⟶ Y'} {a : X ⟶ Y}
    {g : Y ⟶ Y'} (h : f ≫ a' = a ≫ g) (p : U = X) (q : X' = U') (r : U' = X') (s : Y' = V')
    (p' : U = X) (t : Y = V) (t' : V = Y) (s' : Y' = V') :
    (eqToHom p ≫ f ≫ eqToHom q) ≫ eqToHom r ≫ a' ≫ eqToHom s =
      (eqToHom p' ≫ a ≫ eqToHom t) ≫ eqToHom t' ≫ g ≫ eqToHom s' := by
  subst p q s t
  simp [h]

/-- A conjugated morphism under a common first arrow. -/
theorem tensorHom_conj {U V : C} (a : U ⟶ V) {X X' Y Y' : List C} (h : X = X') (h' : Y = Y')
    (t : tensorWord X' ⟶ tensorWord Y) :
    (a ⊗ₘ (eqToHom (congrArg tensorWord h) ≫ t ≫ eqToHom (congrArg tensorWord h'))) =
      eqToHom (congrArg tensorWord (congrArg (U :: ·) h)) ≫ (a ⊗ₘ t) ≫
        eqToHom (congrArg tensorWord (congrArg (V :: ·) h')) := by
  subst h h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Category.comp_id (a ⊗ₘ t)).symm

/-- Concatenated lists give iterated products. -/
theorem exists_appendHom_append : ∀ (P Q : List (Arrow C)) {R R' : List C}
    (t : tensorWord R ⟶ tensorWord R'),
    ∃ (hs : sources (P ++ Q) ++ R = sources P ++ (sources Q ++ R))
      (ht : targets P ++ (targets Q ++ R') = targets (P ++ Q) ++ R'),
      appendHom (P ++ Q) t = eqToHom (congrArg tensorWord hs) ≫ appendHom P (appendHom Q t) ≫
        eqToHom (congrArg tensorWord ht)
  | [], Q, _, _, t => ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  | a :: P, Q, _, _, t => by
    obtain ⟨hs, ht, h⟩ := exists_appendHom_append P Q t
    refine ⟨congrArg (a.left :: ·) hs, congrArg (a.right :: ·) ht, ?_⟩
    exact (congrArg (a.hom ⊗ₘ ·) h).trans (tensorHom_conj a.hom hs ht _)

/-- The product of morphisms of the letters is the product of the list of their arrows. -/
theorem exists_tensorWordMap_eq : ∀ {n : ℕ} {f g : Fin n → C} (η : ∀ k, f k ⟶ g k),
    ∃ (hs : List.ofFn f = sources (List.ofFn fun k => Arrow.mk (η k)) ++ [])
      (ht : targets (List.ofFn fun k => Arrow.mk (η k)) ++ [] = List.ofFn g),
      tensorWordMap η = eqToHom (congrArg tensorWord hs) ≫
        appendHom (List.ofFn fun k => Arrow.mk (η k)) (𝟙 (tensorWord [])) ≫
          eqToHom (congrArg tensorWord ht)
  | 0, f, g, η => by
    suffices this : ∀ (L : List (Arrow C)), L = [] → ∀ (p : List.ofFn f = sources L ++ [])
        (q : targets L ++ [] = List.ofFn g), tensorWordMap η =
          eqToHom (congrArg tensorWord p) ≫ appendHom L (𝟙 (tensorWord [])) ≫
            eqToHom (congrArg tensorWord q) by
      have hl : List.ofFn f = sources (List.ofFn fun k => Arrow.mk (η k)) ++ [] := by simp
      have hr : targets (List.ofFn fun k => Arrow.mk (η k)) ++ [] = List.ofFn g := by simp
      exact ⟨hl, hr, this _ List.ofFn_zero hl hr⟩
    rintro _ rfl p q
    simp [tensorWordMap, appendHom]
  | n + 1, f, g, η => by
    obtain ⟨hs, ht, h⟩ := exists_tensorWordMap_eq fun k => η k.succ
    suffices this : ∀ (L : List (Arrow C)),
        L = Arrow.mk (η 0) :: (List.ofFn fun k => Arrow.mk (η k.succ)) →
        ∀ (p : List.ofFn f = sources L ++ []) (q : targets L ++ [] = List.ofFn g),
        tensorWordMap η = eqToHom (congrArg tensorWord p) ≫ appendHom L (𝟙 (tensorWord [])) ≫
          eqToHom (congrArg tensorWord q) by
      have hl : List.ofFn f = sources (List.ofFn fun k => Arrow.mk (η k)) ++ [] := by
        simp [sources, Function.comp_def]
      have hr : targets (List.ofFn fun k => Arrow.mk (η k)) ++ [] = List.ofFn g := by
        simp [targets, Function.comp_def]
      exact ⟨hl, hr, this _ List.ofFn_succ hl hr⟩
    rintro _ rfl p q
    rw [tensorWordMap, h, tensorHom_conj (η 0) hs ht]
    exact conj_conj _ _ _ _ _

/-- The product of morphisms of the letters, split where the list of their arrows is split. -/
theorem exists_tensorWordMap_split {n : ℕ} {f g : Fin n → C} (η : ∀ k, f k ⟶ g k)
    {P Q : List (Arrow C)} (h : (List.ofFn fun k => Arrow.mk (η k)) = P ++ Q) :
    ∃ (hs : List.ofFn f = sources P ++ (sources Q ++ []))
      (ht : targets P ++ (targets Q ++ []) = List.ofFn g),
      tensorWordMap η = eqToHom (congrArg tensorWord hs) ≫
        appendHom P (appendHom Q (𝟙 (tensorWord []))) ≫ eqToHom (congrArg tensorWord ht) := by
  obtain ⟨hs, ht, he⟩ := exists_tensorWordMap_eq η
  revert hs ht he
  generalize (List.ofFn fun k => Arrow.mk (η k)) = L at h
  subst h
  intro hs ht he
  obtain ⟨hs', ht', he'⟩ := exists_appendHom_append P Q (𝟙 (tensorWord ([] : List C)))
  refine ⟨hs.trans hs', ht'.trans ht, ?_⟩
  rw [he, he']
  simp

omit [MonoidalCategory C] in
/-- A splitting of the sources splits the list of arrows. -/
theorem exists_split {n : ℕ} {f g : Fin n → C} (η : ∀ k, f k ⟶ g k) {A R : List C}
    (h : List.ofFn f = A ++ R) :
    ∃ P Q, (List.ofFn fun k => Arrow.mk (η k)) = P ++ Q ∧ sources P = A ∧ sources Q = R := by
  have h' : sources (List.ofFn fun k => Arrow.mk (η k)) = A ++ R := by
    simpa [sources, Function.comp_def] using h
  obtain ⟨P, Q, hL, hP, hQ⟩ := List.map_eq_append_iff.1 h'
  exact ⟨P, Q, hL, hP, hQ⟩

/-- The twist at a place commutes with the product of arrows. -/
theorem twistAt_natural (θ : 𝟭 C ≅ 𝟭 C) : ∀ (P : List (Arrow C)) {V V' : C} {R R' : List C}
    (a : V ⟶ V') (t : tensorWord R ⟶ tensorWord R'),
    twistAt θ (sources P) V R ≫ appendHom P (R := V :: R) (R' := V' :: R') (a ⊗ₘ t) =
      appendHom P (R := V :: R) (R' := V' :: R') (a ⊗ₘ t) ≫ twistAt θ (targets P) V' R'
  | [], V, V', R, R', a, t => by
    show θ.hom.app V ▷ tensorWord R ≫ (a ⊗ₘ t) = (a ⊗ₘ t) ≫ θ.hom.app V' ▷ tensorWord R'
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simpa using congrArg (· ⊗ₘ t) (θ.hom.naturality a).symm
  | b :: P, V, V', R, R', a, t => by
    show _ ◁ twistAt θ (sources P) V R ≫ (b.hom ⊗ₘ _) = (b.hom ⊗ₘ _) ≫ _ ◁ _
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      twistAt_natural θ P a t]
    simp

/-- The twist at a place of a word commutes with morphisms of its letters. -/
theorem exists_twistAt_natural (θ : 𝟭 C ≅ 𝟭 C) {n : ℕ} {f g : Fin n → C} (η : ∀ k, f k ⟶ g k)
    {A : List C} {V : C} {B : List C} (hs : List.ofFn f = A ++ V :: B) :
    ∃ (A' : List C) (V' : C) (B' : List C) (hs' : List.ofFn g = A' ++ V' :: B'),
      A'.length = A.length ∧
      (eqToHom (congrArg tensorWord hs) ≫ twistAt θ A V B ≫
          eqToHom (congrArg tensorWord hs.symm)) ≫ tensorWordMap η =
        tensorWordMap η ≫ eqToHom (congrArg tensorWord hs') ≫ twistAt θ A' V' B' ≫
          eqToHom (congrArg tensorWord hs'.symm) := by
  obtain ⟨P, Q, hL, hP, hQ⟩ := exists_split η hs
  obtain ⟨v, Q, rfl, rfl, hB⟩ := List.map_eq_cons_iff.1 hQ
  obtain rfl : B = sources Q ++ [] := by simp [sources, hB]
  subst hP
  obtain ⟨hs', ht', he⟩ := exists_tensorWordMap_split η hL
  refine ⟨targets P, v.right, targets Q ++ [], by simpa [targets] using ht'.symm,
    by simp, ?_⟩
  have h := twistAt_natural θ P v.hom (appendHom Q (𝟙 (tensorWord ([] : List C))))
  rw [he]
  exact conj_square h _ _ _ _ _ _ _ _

variable [BraidedCategory C]

/-- The braiding at a place commutes with the product of arrows. -/
theorem braidAt_natural : ∀ (P : List (Arrow C)) {V V' W W' : C} {R R' : List C}
    (a : V ⟶ V') (b : W ⟶ W') (t : tensorWord R ⟶ tensorWord R'),
    braidAt (sources P) V W R ≫ appendHom P (R := W :: V :: R) (R' := W' :: V' :: R')
        (b ⊗ₘ a ⊗ₘ t) =
      appendHom P (R := V :: W :: R) (R' := V' :: W' :: R') (a ⊗ₘ b ⊗ₘ t) ≫
        braidAt (targets P) V' W' R'
  | [], V, V', W, W', R, R', a, b, t => by
    show ((α_ V W _).inv ≫ (β_ V W).hom ▷ _ ≫ (α_ W V _).hom) ≫ (b ⊗ₘ a ⊗ₘ t) =
      (a ⊗ₘ b ⊗ₘ t) ≫ (α_ V' W' _).inv ≫ (β_ V' W').hom ▷ _ ≫ (α_ W' V' _).hom
    simp only [Category.assoc]
    rw [← associator_naturality, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      ← BraidedCategory.braiding_naturality, Category.id_comp, associator_inv_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  | c :: P, V, V', W, W', R, R', a, b, t => by
    show _ ◁ braidAt (sources P) V W R ≫ (c.hom ⊗ₘ _) = (c.hom ⊗ₘ _) ≫ _ ◁ _
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      braidAt_natural P a b t]
    simp

/-- A list whose entries at two neighbouring places are exchanged. -/
theorem ofFn_eq_append_swap {α : Type*} {n : ℕ} (u u' : Fin n → α) {P : List α} {v w : α}
    {Q : List α} (h : List.ofFn u = P ++ v :: w :: Q)
    (hu : ∀ i j : Fin n, (j : ℕ) = Equiv.swap P.length (P.length + 1) (i : ℕ) → u' i = u j) :
    List.ofFn u' = P ++ w :: v :: Q := by
  have hn : n = P.length + (Q.length + 2) := by simpa using congrArg List.length h
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  have hj : Equiv.swap P.length (P.length + 1) i < n := by
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  rw [List.getElem_ofFn, hu ⟨i, hi⟩ ⟨_, hj⟩ rfl,
    ← List.getElem_ofFn (f := u) (i := _) (by simpa using hj)]
  simp only [h, Equiv.swap_apply_def]
  split_ifs with h3 h4
  · simp [h3]
  · simp [h4]
  · rcases lt_or_gt_of_ne h3 with h5 | h5
    · simp [List.getElem_append_left, h5]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h5
      cases k with
      | zero => exact absurd rfl h4
      | succ k => simp [List.getElem_append_right, Nat.add_assoc]

/-- The braiding at a place of a word commutes with morphisms of its letters. -/
theorem exists_braidAt_natural {n : ℕ} {f g f' g' : Fin n → C} (η : ∀ k, f k ⟶ g k)
    (η' : ∀ k, f' k ⟶ g' k) {A : List C} {V W : C} {B : List C}
    (hη : ∀ i j : Fin n, (j : ℕ) = Equiv.swap A.length (A.length + 1) (i : ℕ) →
      Arrow.mk (η' i) = Arrow.mk (η j))
    (hs : List.ofFn f = A ++ V :: W :: B) (ht : A ++ W :: V :: B = List.ofFn f') :
    ∃ (A' : List C) (V' W' : C) (B' : List C) (hs' : List.ofFn g = A' ++ V' :: W' :: B')
      (ht' : A' ++ W' :: V' :: B' = List.ofFn g'),
      A'.length = A.length ∧
      (eqToHom (congrArg tensorWord hs) ≫ braidAt A V W B ≫
          eqToHom (congrArg tensorWord ht)) ≫ tensorWordMap η' =
        tensorWordMap η ≫ eqToHom (congrArg tensorWord hs') ≫ braidAt A' V' W' B' ≫
          eqToHom (congrArg tensorWord ht') := by
  obtain ⟨P, Q, hL, hP, hQ⟩ := exists_split η hs
  obtain ⟨v, Q, rfl, rfl, hQ'⟩ := List.map_eq_cons_iff.1 hQ
  obtain ⟨w, Q, rfl, rfl, hB⟩ := List.map_eq_cons_iff.1 hQ'
  obtain rfl : B = sources Q ++ [] := by simp [sources, hB]
  subst hP
  have hL' : (List.ofFn fun k => Arrow.mk (η' k)) = P ++ w :: v :: Q :=
    ofFn_eq_append_swap _ _ hL (by simpa using hη)
  obtain ⟨hs', ht', he⟩ := exists_tensorWordMap_split η hL
  obtain ⟨hs'', ht'', he'⟩ := exists_tensorWordMap_split η' hL'
  refine ⟨targets P, v.right, w.right, targets Q ++ [], by simpa [targets] using ht'.symm,
    by simpa [targets] using ht'', by simp, ?_⟩
  have h := braidAt_natural P v.hom w.hom (appendHom Q (𝟙 (tensorWord ([] : List C))))
  rw [he, he']
  exact conj_square h _ _ _ _ _ _ _ _

omit [BraidedCategory C] in
/-- A contraction square under a common first arrow. -/
theorem contract_step {U V A₁ A₂ B₁ B₂ D₁ D₂ : C} (a : U ⟶ V) {p : A₁ ⟶ A₂} {q : B₁ ⟶ B₂}
    {k' : A₂ ⊗ B₂ ⟶ D₂} {k : A₁ ⊗ B₁ ⟶ D₁} {r : D₁ ⟶ D₂} (h : (p ⊗ₘ q) ≫ k' = k ≫ r) :
    ((a ⊗ₘ p) ⊗ₘ q) ≫ (α_ V A₂ B₂).hom ≫ V ◁ k' = ((α_ U A₁ B₁).hom ≫ U ◁ k) ≫ (a ⊗ₘ r) := by
  rw [associator_naturality_assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, h]
  simp [MonoidalCategory.tensorHom_def, whisker_exchange_assoc]

omit [BraidedCategory C] in
/-- A square at the end of two morphisms from the unit. -/
theorem contract_end {A₁ A₂ B₁ B₂ D₁ D₂ T T' : C} {p : A₁ ⟶ A₂} {q : B₁ ⟶ B₂}
    {k' : A₂ ⊗ B₂ ⟶ D₂} {k : A₁ ⊗ B₁ ⟶ D₁} {r : D₁ ⟶ D₂} (h : (p ⊗ₘ q) ≫ k' = k ≫ r)
    (u : 𝟙_ C ⟶ A₁) (v : 𝟙_ C ⟶ B₁) (e : D₁ = T) (e' : T = D₁) (e'' : D₂ = T') :
    ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ k ≫ eqToHom e) ≫ eqToHom e' ≫ r ≫ eqToHom e'' =
      (λ_ (𝟙_ C)).inv ≫ (u ≫ p ⊗ₘ v ≫ q) ≫ k' ≫ eqToHom e'' := by
  subst e e''
  simp [← tensorHom_comp_tensorHom, h]

omit [BraidedCategory C] in
/-- The contraction commutes with the products of arrows. -/
theorem contractPair_natural : ∀ (P : List (Arrow C)) {X X' Y Y' : C} {R R' : List C}
    (y : Y ⟶ Y') (x : X ⟶ X') (t : tensorWord R ⟶ tensorWord R') (c : Y ⊗ X ⟶ 𝟙_ C)
    (c' : Y' ⊗ X' ⟶ 𝟙_ C), (y ⊗ₘ x) ≫ c' = c →
    ((appendHom P (R := [Y]) (R' := [Y']) (y ⊗ₘ 𝟙 (𝟙_ C))) ⊗ₘ (x ⊗ₘ t)) ≫
        contractPair (targets P) c' R' =
      contractPair (sources P) c R ≫ appendHom P t
  | [], X, X', Y, Y', R, R', y, x, t, c, c', h => by
    show ((y ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ (x ⊗ₘ t)) ≫ (ρ_ Y').hom ▷ (X' ⊗ tensorWord R') ≫
        (α_ Y' X' _).inv ≫ c' ▷ _ ≫ (λ_ _).hom =
      ((ρ_ Y).hom ▷ (X ⊗ tensorWord R) ≫ (α_ Y X _).inv ≫ c ▷ _ ≫ (λ_ _).hom) ≫ t
    have h1 : ((y ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ (x ⊗ₘ t)) ≫ (ρ_ Y').hom ▷ (X' ⊗ tensorWord R') =
        (ρ_ Y).hom ▷ (X ⊗ tensorWord R) ≫ (y ⊗ₘ x ⊗ₘ t) := by
      rw [← tensorHom_id (ρ_ Y').hom, ← tensorHom_id (ρ_ Y).hom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom]
      simp
    rw [reassoc_of% h1, associator_inv_naturality_assoc, ← tensorHom_id c',
      tensorHom_comp_tensorHom_assoc, h]
    simp [MonoidalCategory.tensorHom_def, id_whiskerLeft]
  | a :: P, X, X', Y, Y', R, R', y, x, t, c, c', h => by
    exact contract_step a.hom (contractPair_natural P y x t c c' h)

omit [BraidedCategory C] in
/-- The contraction of a neighbouring pair commutes with morphisms of the letters. -/
theorem exists_contractPair_natural {n m : ℕ} {f g : Fin (n + 1) → C} {f' g' : Fin (m + 1) → C}
    {F G : Fin (n + m) → C} (η : ∀ k, f k ⟶ g k) (ξ : ∀ k, f' k ⟶ g' k) (ζ : ∀ k, F k ⟶ G k)
    (hη : ∀ k, Arrow.mk (ζ (Fin.castAdd m k)) = Arrow.mk (η k.castSucc))
    (hξ : ∀ k, Arrow.mk (ζ (Fin.natAdd n k)) = Arrow.mk (ξ k.succ))
    {A B : List C} {X X' Y Y' : C} (y : Y ⟶ Y') (x : X ⟶ X')
    (hy : Arrow.mk (η (Fin.last n)) = Arrow.mk y) (hx : Arrow.mk (ξ 0) = Arrow.mk x)
    (c : Y ⊗ X ⟶ 𝟙_ C) (c' : Y' ⊗ X' ⟶ 𝟙_ C) (hc : (y ⊗ₘ x) ≫ c' = c)
    (hS : A ++ [Y] = List.ofFn f) (hS' : X :: B = List.ofFn f') (hT : A ++ B = List.ofFn F)
    (u : 𝟙_ C ⟶ tensorWord (A ++ [Y])) (v : 𝟙_ C ⟶ tensorWord (X :: B)) :
    ∃ (A' B' : List C) (hgS : A' ++ [Y'] = List.ofFn g) (hgS' : X' :: B' = List.ofFn g')
      (hgT : A' ++ B' = List.ofFn G) (u' : 𝟙_ C ⟶ tensorWord (A' ++ [Y']))
      (v' : 𝟙_ C ⟶ tensorWord (X' :: B')),
      (u ≫ eqToHom (congrArg tensorWord hS)) ≫ tensorWordMap η =
          u' ≫ eqToHom (congrArg tensorWord hgS) ∧
      (v ≫ eqToHom (congrArg tensorWord hS')) ≫ tensorWordMap ξ =
          v' ≫ eqToHom (congrArg tensorWord hgS') ∧
      ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractPair A c B ≫ eqToHom (congrArg tensorWord hT)) ≫
          tensorWordMap ζ =
        (λ_ (𝟙_ C)).inv ≫ (u' ⊗ₘ v') ≫ contractPair A' c' B' ≫
          eqToHom (congrArg tensorWord hgT) := by
  let P : List (Arrow C) := List.ofFn fun k : Fin n => Arrow.mk (η k.castSucc)
  let Q : List (Arrow C) := List.ofFn fun k : Fin m => Arrow.mk (ξ k.succ)
  have hLS : (List.ofFn fun k => Arrow.mk (η k)) = P ++ [Arrow.mk y] := by
    rw [List.ofFn_succ', List.concat_eq_append, hy]
  have hLS' : (List.ofFn fun k => Arrow.mk (ξ k)) = [] ++ Arrow.mk x :: Q := by
    rw [List.ofFn_succ, hx]; rfl
  have hLT : (List.ofFn fun k => Arrow.mk (ζ k)) = P ++ Q := by
    rw [List.ofFn_add]
    exact congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun k => hη k))
      (congrArg List.ofFn (funext hξ))
  obtain ⟨h1, h1', e1⟩ := exists_tensorWordMap_split η hLS
  obtain ⟨h2, h2', e2⟩ := exists_tensorWordMap_split ξ hLS'
  obtain ⟨h3, h3', e3⟩ := exists_tensorWordMap_split ζ hLT
  obtain rfl : A = sources P := (List.append_inj' (hS.trans h1) rfl).1
  obtain rfl : B = sources Q ++ [] := (List.cons.injEq .. ▸ hS'.trans h2).2
  refine ⟨targets P, targets Q ++ [], h1', by simpa [targets] using h2', h3',
    u ≫ appendHom P (y ⊗ₘ 𝟙 (𝟙_ C)),
    v ≫ (x ⊗ₘ appendHom Q (𝟙 (tensorWord []))), ?_, ?_, ?_⟩
  · rw [e1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  · rw [e2]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (Category.assoc v _ _).symm
  · rw [e3]
    exact contract_end (contractPair_natural P y x (appendHom Q (𝟙 (tensorWord []))) c c' hc) u v
      _ _ _

end BordismPresentation.ModularFunctor.Labels

end
