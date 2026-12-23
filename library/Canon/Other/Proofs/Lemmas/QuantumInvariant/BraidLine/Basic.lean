import Canon.Other.Proofs.Category.TensorList
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationBraiding

/-!
# Words of crossings on lines of objects

A list of letters acts on the product of a line of objects by braidings and their inverses at the
places of the letters. Families of morphisms, one for each place and label, pass through the
action and come out at the places to which the word carries them.

## Main definitions

* `Canon.BraidLine.lineMap`: morphisms given for each place and label, on the whole line.
* `Canon.BraidLine.top`, `Canon.BraidLine.posPerm`: where a word carries labels and places.
* `Canon.BraidLine.act`: the action of a word.

## Main results

* `Canon.BraidLine.lineMap_act`: the action is natural.
* `Canon.BraidLine.act_append`
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

open SlicedTangle (swapAt)

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w}

/-- The morphism of a line given by morphisms for each place and label. -/
def lineMap {f g : α → C} : ∀ (L : List α), (ℕ → ∀ a, f a ⟶ g a) →
    (tensorList f L ⟶ tensorList g L)
  | [], _ => 𝟙 _
  | a :: L, e => e 0 a ⊗ₘ lineMap L fun i => e (i + 1)

/-- Morphisms of lines depend only on the morphisms at the labels of the line. -/
theorem lineMap_congr {f g : α → C} : ∀ (L : List α) {e e' : ℕ → ∀ a, f a ⟶ g a},
    (∀ i a, L[i]? = some a → e i a = e' i a) → lineMap L e = lineMap L e'
  | [], _, _, _ => rfl
  | a :: L, e, e', h => by
    rw [lineMap, lineMap, h 0 a rfl, lineMap_congr L fun i b hb => h (i + 1) b hb]

theorem lineMap_id (f : α → C) : ∀ L : List α,
    lineMap L (fun _ a => 𝟙 (f a)) = 𝟙 (tensorList f L)
  | [] => rfl
  | a :: L => by rw [lineMap, lineMap_id f L]; exact id_tensorHom_id _ _

theorem lineMap_comp {f g h : α → C} : ∀ (L : List α) (e : ℕ → ∀ a, f a ⟶ g a)
    (e' : ℕ → ∀ a, g a ⟶ h a),
    lineMap L e ≫ lineMap L e' = lineMap L fun i a => e i a ≫ e' i a
  | [], _, _ => Category.id_comp _
  | a :: L, e, e' => by
    show (e 0 a ⊗ₘ lineMap L _) ≫ (e' 0 a ⊗ₘ lineMap L _) = (_ ⊗ₘ lineMap L _)
    exact (tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg ((e 0 a ≫ e' 0 a) ⊗ₘ ·) (lineMap_comp L _ _))

/-- The labels above a list of letters. -/
def top : List α → List (ℕ × Bool) → List α
  | L, [] => L
  | L, x :: v => top (swapAt L x.1) v

theorem top_append : ∀ (L : List α) (u v : List (ℕ × Bool)), top L (u ++ v) = top (top L u) v
  | _, [], _ => rfl
  | L, x :: u, v => top_append (swapAt L x.1) u v

theorem length_top : ∀ (L : List α) (v : List (ℕ × Bool)), (top L v).length = L.length
  | _, [] => rfl
  | L, x :: v => by rw [top, length_top, SlicedTangle.length_swapAt]

/-- The place above a list of letters to which each place below is carried. -/
def posPerm : List (ℕ × Bool) → Equiv.Perm ℕ
  | [] => 1
  | x :: v => posPerm v * Equiv.swap x.1 (x.1 + 1)

theorem getElem?_top : ∀ (L : List α) (v : List (ℕ × Bool)),
    (∀ x ∈ v, x.1 + 1 < L.length) → ∀ i, (top L v)[posPerm v i]? = L[i]?
  | _, [], _, _ => rfl
  | L, x :: v, h, i => by
    rw [top, posPerm, Equiv.Perm.mul_apply, getElem?_top (swapAt L x.1) v
      (by simpa using fun y hy => h y (List.mem_cons_of_mem _ hy)),
      SlicedTangle.getElem?_swapAt _ _ _ (h x List.mem_cons_self), Equiv.swap_apply_self]

variable [BraidedCategory C] {f g : α → C}

/-- The crossing at a place, the left strand over when `o` holds. -/
def cross (f : α → C) : ∀ (L : List α) (i : ℕ), Bool → (tensorList f L ⟶ tensorList f (swapAt L i))
  | a :: L, i + 1, o => f a ◁ cross f L i o
  | a :: b :: L, 0, o => (α_ (f a) (f b) (tensorList f L)).inv ≫
      overUnder (f a) (f b) o ▷ tensorList f L ≫ (α_ (f b) (f a) (tensorList f L)).hom
  | [], _, _ => 𝟙 _
  | [_], 0, _ => 𝟙 _

/-- The crossing is natural in the morphisms at the places. -/
theorem lineMap_cross : ∀ (L : List α) (i : ℕ) (o : Bool), i + 1 < L.length →
    ∀ e : ℕ → ∀ a, f a ⟶ g a, lineMap L e ≫ cross g L i o =
      cross f L i o ≫ lineMap (swapAt L i) (e ∘ Equiv.swap i (i + 1))
  | [], _, _, h, _ => absurd h (by simp)
  | [_], 0, _, h, _ => absurd h (by simp)
  | a :: b :: L, 0, o, _, e => by
    have hover : ∀ {A A' B B' : C} (p : A ⟶ A') (q : B ⟶ B'),
        (p ⊗ₘ q) ≫ overUnder A' B' o = overUnder A B o ≫ (q ⊗ₘ p) := by
      intro A A' B B' p q
      cases o
      · exact BraidedCategory.braiding_inv_naturality p q
      · exact BraidedCategory.braiding_naturality p q
    have h2 : (fun i => (e ∘ Equiv.swap 0 1) (i + 1 + 1)) = fun i => e (i + 1 + 1) :=
      funext fun i => congrArg e (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
    have key : ∀ {A A' B B' R R' : C} (p : A ⟶ A') (q : B ⟶ B') (r : R ⟶ R'),
        (p ⊗ₘ q ⊗ₘ r) ≫ (α_ A' B' R').inv ≫ overUnder A' B' o ▷ R' ≫ (α_ B' A' R').hom =
          ((α_ A B R).inv ≫ overUnder A B o ▷ R ≫ (α_ B A R).hom) ≫ (q ⊗ₘ p ⊗ₘ r) := by
      intro A A' B B' R R' p q r
      rw [associator_inv_naturality_assoc]
      simp only [Category.assoc, ← associator_naturality]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hover, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
    show (e 0 a ⊗ₘ e 1 b ⊗ₘ lineMap L fun i => e (i + 1 + 1)) ≫ _ =
      _ ≫ ((e ∘ Equiv.swap 0 1) 0 b ⊗ₘ (e ∘ Equiv.swap 0 1) 1 a ⊗ₘ
        lineMap L fun i => (e ∘ Equiv.swap 0 1) (i + 1 + 1))
    rw [h2, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact key _ _ _
  | a :: L, i + 1, o, h, e => by
    have ih := lineMap_cross L i o (by simpa using h) fun j => e (j + 1)
    have he : (fun j => (e ∘ Equiv.swap (i + 1) (i + 1 + 1)) (j + 1)) =
        (fun j => e (j + 1)) ∘ Equiv.swap i (i + 1) := by
      funext j
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    show (e 0 a ⊗ₘ lineMap L _) ≫ g a ◁ cross g L i o = (f a ◁ cross f L i o) ≫
      ((e ∘ Equiv.swap (i + 1) (i + 1 + 1)) 0 a ⊗ₘ lineMap (swapAt L i)
        fun j => (e ∘ Equiv.swap (i + 1) (i + 1 + 1)) (j + 1))
    rw [he, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    have key : ∀ {A A' B B' D D' : C} (p : A ⟶ A') (q : B ⟶ B') (r : D ⟶ D') (c : B ⟶ D)
        (c' : B' ⟶ D'), q ≫ c' = c ≫ r → (p ⊗ₘ q) ≫ A' ◁ c' = (A ◁ c) ≫ (p ⊗ₘ r) := by
      intro A A' B B' D D' p q r c c' hc
      simp [← id_tensorHom, hc]
    exact key _ _ _ _ _ ih

/-- The action of a list of letters, the first lowest. -/
def act (f : α → C) : ∀ (L : List α) (v : List (ℕ × Bool)),
    tensorList f L ⟶ tensorList f (top L v)
  | _, [] => 𝟙 _
  | L, x :: v => cross f L x.1 x.2 ≫ act f (swapAt L x.1) v

/-- Morphisms at the places pass through the action. -/
theorem lineMap_act : ∀ (L : List α) (v : List (ℕ × Bool)), (∀ x ∈ v, x.1 + 1 < L.length) →
    ∀ e : ℕ → ∀ a, f a ⟶ g a,
      lineMap L e ≫ act g L v = act f L v ≫ lineMap (top L v) (e ∘ (posPerm v).symm)
  | L, [], _, e => (Category.comp_id _).trans (Category.id_comp _).symm
  | L, x :: v, h, e => by
    show lineMap L e ≫ cross g L x.1 x.2 ≫ act g (swapAt L x.1) v =
      (cross f L x.1 x.2 ≫ act f (swapAt L x.1) v) ≫
        lineMap (top (swapAt L x.1) v) ((e ∘ Equiv.swap x.1 (x.1 + 1)) ∘ (posPerm v).symm)
    have h₁ := lineMap_cross (f := f) (g := g) L x.1 x.2 (h x List.mem_cons_self) e
    have h₂ := lineMap_act (swapAt L x.1) v
      (by simpa using fun y hy => h y (List.mem_cons_of_mem _ hy)) (e ∘ Equiv.swap x.1 (x.1 + 1))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- The action of a product of two lists. -/
theorem act_append : ∀ (L : List α) (u v : List (ℕ × Bool)),
    act f L (u ++ v) =
      act f L u ≫ act f (top L u) v ≫ eqToHom (congrArg (tensorList f) (top_append L u v).symm)
  | L, [], v => by
    show act f L v = 𝟙 _ ≫ act f L v ≫ _
    rw [Category.id_comp]
    exact (Category.comp_id _).symm
  | L, x :: u, v => by
    show cross f L x.1 x.2 ≫ act f (swapAt L x.1) (u ++ v) = _
    rw [act_append]
    exact (Category.assoc _ _ _).symm

end Canon.BraidLine
