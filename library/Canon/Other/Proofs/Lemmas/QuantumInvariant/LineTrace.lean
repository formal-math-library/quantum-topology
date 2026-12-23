import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Basic

/-!
# Taking one component of a closed word apart

In a closed word with a morphism at one place, at which two components cross, the colour of one of
the two is taken apart into a sum: an idempotent put on that component below the place is carried
round the whole component, so the trace is the sum of the traces of the words in the parts.

## Main definitions

* `Canon.BraidLine.insertPair`: a morphism at two neighbouring places of a line.

## Main results

* `Canon.BraidLine.catTrace_insertPair_eq_sum`
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w} {f g : α → C}

open SlicedTangle (swapAt)

theorem lineMap_eqToHom {L L' : List α} (h : L = L') (e : ℕ → ∀ a, f a ⟶ g a) :
    eqToHom (congrArg (tensorList f) h) ≫ lineMap L' e =
      lineMap L e ≫ eqToHom (congrArg (tensorList g) h) := by
  subst h
  simp

/-- A morphism at two neighbouring places of a line, beside identities. -/
def insertPair (f : α → C) : ∀ (l r : List α) {a b : α}, (f a ⊗ f b ⟶ f b ⊗ f a) →
    (tensorList f (l ++ a :: b :: r) ⟶ tensorList f (l ++ b :: a :: r))
  | [], r, a, b, m => (α_ (f a) (f b) (tensorList f r)).inv ≫ m ▷ tensorList f r ≫
      (α_ (f b) (f a) (tensorList f r)).hom
  | c :: l, r, _, _, m => f c ◁ insertPair f l r m

/-- Morphisms that cancel off the two places are taken into the inserted morphism. -/
theorem lineMap_comp_insertPair_comp : ∀ (l r : List α) {a b : α}
    (m : f a ⊗ f b ⟶ f b ⊗ f a) (e : ℕ → ∀ c, g c ⟶ f c) (e' : ℕ → ∀ c, f c ⟶ g c),
    (∀ i c, i ≠ l.length → i ≠ l.length + 1 → (l ++ a :: b :: r)[i]? = some c →
      e i c ≫ e' i c = 𝟙 (g c)) →
    lineMap (l ++ a :: b :: r) e ≫ insertPair f l r m ≫ lineMap (l ++ b :: a :: r) e' =
      insertPair g l r ((e l.length a ⊗ₘ e (l.length + 1) b) ≫ m ≫
        (e' l.length b ⊗ₘ e' (l.length + 1) a))
  | [], r, a, b, m, e, e', h => by
    have hr : lineMap r (fun i => e (i + 1 + 1)) ≫ lineMap r (fun i => e' (i + 1 + 1)) = 𝟙 _ := by
      rw [lineMap_comp, ← lineMap_id g r]
      exact lineMap_congr r fun i c hc => h (i + 1 + 1) c (by simp) (by simp) hc
    have key : ∀ {A A' B B' R R' : C} (p : A ⟶ A') (q : B ⟶ B') (s : R ⟶ R')
        (n : A' ⊗ B' ⟶ B' ⊗ A') (q' : B' ⟶ B) (p' : A' ⟶ A) (s' : R' ⟶ R), s ≫ s' = 𝟙 R →
        (p ⊗ₘ q ⊗ₘ s) ≫ ((α_ A' B' R').inv ≫ n ▷ R' ≫ (α_ B' A' R').hom) ≫
            (q' ⊗ₘ p' ⊗ₘ s') =
          (α_ A B R).inv ≫ ((p ⊗ₘ q) ≫ n ≫ (q' ⊗ₘ p')) ▷ R ≫ (α_ B A R).hom := by
      intro A A' B B' R R' p q s n q' p' s' hs
      simp only [Category.assoc]
      rw [associator_inv_naturality_assoc, ← associator_naturality]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
        Category.comp_id]
      simp only [Category.assoc, hs, tensorHom_id]
    exact key _ _ _ _ _ _ _ hr
  | c :: l, r, a, b, m, e, e', h => by
    have ih := lineMap_comp_insertPair_comp l r m (fun i => e (i + 1)) (fun i => e' (i + 1))
      fun i d h₁ h₂ hd => h (i + 1) d (by simpa using h₁) (by simpa using h₂) (by simpa using hd)
    have h0 : e 0 c ≫ e' 0 c = 𝟙 (g c) := h 0 c (by simp) (by simp) rfl
    have key : ∀ {A A' B B' D D' : C} (p : A ⟶ A') (p' : A' ⟶ A) (q : B ⟶ B') (x : B' ⟶ D')
        (q' : D' ⟶ D) (y : B ⟶ D), p ≫ p' = 𝟙 A → q ≫ x ≫ q' = y →
        (p ⊗ₘ q) ≫ A' ◁ x ≫ (p' ⊗ₘ q') = A ◁ y := by
      intro A A' B B' D D' p p' q x q' y hp hq
      simp [← id_tensorHom, hp, hq]
    exact key _ _ _ _ _ _ h0 ih

/-- Morphisms that agree off the two places and pass the inserted morphism pass the line. -/
theorem lineMap_comm_insertPair : ∀ (l r : List α) {a b : α}
    (m : f a ⊗ f b ⟶ f b ⊗ f a) (e e' : ℕ → ∀ c, f c ⟶ f c),
    (∀ i, i ≠ l.length → i ≠ l.length + 1 → e i = e' i) →
    (e l.length a ⊗ₘ e (l.length + 1) b) ≫ m =
      m ≫ (e' l.length b ⊗ₘ e' (l.length + 1) a) →
    lineMap (l ++ a :: b :: r) e ≫ insertPair f l r m =
      insertPair f l r m ≫ lineMap (l ++ b :: a :: r) e'
  | [], r, a, b, m, e, e', h, hm => by
    have hr : (fun i => e (i + 1 + 1)) = fun i => e' (i + 1 + 1) :=
      funext fun i => h _ (by simp) (by simp)
    have key : ∀ {A B R : C} (p : A ⟶ A) (q : B ⟶ B) (s : R ⟶ R) (n : A ⊗ B ⟶ B ⊗ A)
        (q' : B ⟶ B) (p' : A ⟶ A), (p ⊗ₘ q) ≫ n = n ≫ (q' ⊗ₘ p') →
        (p ⊗ₘ q ⊗ₘ s) ≫ (α_ A B R).inv ≫ n ▷ R ≫ (α_ B A R).hom =
          ((α_ A B R).inv ≫ n ▷ R ≫ (α_ B A R).hom) ≫ (q' ⊗ₘ p' ⊗ₘ s) := by
      intro A B R p q s n q' p' hn
      rw [associator_inv_naturality_assoc]
      simp only [Category.assoc, ← associator_naturality]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, hn, Category.comp_id, Category.id_comp]
    show (e 0 a ⊗ₘ e 1 b ⊗ₘ lineMap r fun i => e (i + 1 + 1)) ≫ _ =
      _ ≫ (e' 0 b ⊗ₘ e' 1 a ⊗ₘ lineMap r fun i => e' (i + 1 + 1))
    rw [hr]
    exact key _ _ _ _ _ _ hm
  | c :: l, r, a, b, m, e, e', h, hm => by
    have ih := lineMap_comm_insertPair l r m (fun i => e (i + 1)) (fun i => e' (i + 1))
      (fun i h₁ h₂ => h (i + 1) (by simpa using h₁) (by simpa using h₂)) hm
    have h0 : e 0 = e' 0 := h 0 (by simp) (by simp)
    show (e 0 c ⊗ₘ lineMap (l ++ a :: b :: r) _) ≫ f c ◁ insertPair f l r m =
      (f c ◁ insertPair f l r m) ≫ (e' 0 c ⊗ₘ lineMap (l ++ b :: a :: r) _)
    have key : ∀ {A B D : C} (p : A ⟶ A) (q : B ⟶ B) (x : B ⟶ D) (q' : D ⟶ D),
        q ≫ x = x ≫ q' → (p ⊗ₘ q) ≫ A ◁ x = (A ◁ x) ≫ (p ⊗ₘ q') := by
      intro A B D p q x q' hx
      simp [← id_tensorHom, hx]
    rw [h0]
    exact key _ _ _ _ ih

variable [Preadditive C] [MonoidalPreadditive C]

/-- A family of endomorphisms summing to the identity at one place sums to it on the line. -/
theorem sum_lineMap_single {ι : Type*} [Fintype ι] : ∀ (L : List α) (i : ℕ)
    (P : ι → ∀ c, f c ⟶ f c), i < L.length → (∀ c, L[i]? = some c → ∑ x, P x c = 𝟙 (f c)) →
    ∑ x, lineMap L (fun j c => if j = i then P x c else 𝟙 (f c)) = 𝟙 (tensorList f L)
  | [], i, _, hi, _ => absurd hi (Nat.not_lt_zero i)
  | c :: L, 0, P, _, h => by
    show ∑ x, (P x c ⊗ₘ lineMap L fun j d => if j + 1 = 0 then P x d else 𝟙 (f d)) = _
    simp only [Nat.succ_ne_zero, if_false, lineMap_id, tensorHom_id, ← sum_whiskerRight, h c rfl,
      id_whiskerRight]
    rfl
  | c :: L, i + 1, P, hi, h => by
    show ∑ x, ((if 0 = i + 1 then P x c else 𝟙 (f c)) ⊗ₘ
      lineMap L fun j d => if j + 1 = i + 1 then P x d else 𝟙 (f d)) = _
    simp only [(Nat.succ_ne_zero i).symm, if_false, Nat.succ_inj, id_tensorHom,
      ← whiskerLeft_sum]
    rw [sum_lineMap_single L i P (by simpa using hi) h, whiskerLeft_id]
    rfl

variable [BraidedCategory C] [RightRigidCategory C] [PivotalCategory C]

/-- **A component of a closed word taken apart.** If the colour of the label `b` is the sum of the
parts `g x b`, the other labels keep their colours, and all places of `b` lie on the orbit of the
lower one at the inserted morphism, then the trace of the closed word is the sum of those in the
parts. -/
theorem catTrace_insertPair_eq_sum {ι : Type*} [Fintype ι] (g : ι → α → C)
    (φ : ∀ x c, f c ⟶ g x c) (ψ : ∀ x c, g x c ⟶ f c) {a b : α}
    (hsplit : ∀ x c, ψ x c ≫ φ x c = 𝟙 (g x c))
    (hone : ∀ x c, c ≠ b → φ x c ≫ ψ x c = 𝟙 (f c))
    (hsum : ∑ x, φ x b ≫ ψ x b = 𝟙 (f b)) (hab : a ≠ b) (l r : List α) (v : List (ℕ × Bool))
    (hv : ∀ y ∈ v, y.1 + 1 < (l ++ b :: a :: r).length)
    (htop : top (l ++ b :: a :: r) v = l ++ a :: b :: r)
    (hcyc : ∀ i, (l ++ a :: b :: r)[i]? = some b →
      ∃ k : ℕ, ((posPerm v * Equiv.swap l.length (l.length + 1))⁻¹ ^ k) (l.length + 1) = i)
    (m : f a ⊗ f b ⟶ f b ⊗ f a) :
    catTrace (insertPair f l r m ≫ act f (l ++ b :: a :: r) v ≫
        eqToHom (congrArg (tensorList f) htop)) =
      ∑ x, catTrace (insertPair (g x) l r ((ψ x a ⊗ₘ ψ x b) ≫ m ≫ (φ x b ⊗ₘ φ x a)) ≫
        act (g x) (l ++ b :: a :: r) v ≫ eqToHom (congrArg (tensorList (g x)) htop)) := by
  classical
  set p := l.length with hp
  set L := l ++ a :: b :: r with hL
  set L' := l ++ b :: a :: r with hL'
  set σ := posPerm v
  set π := σ * Equiv.swap p (p + 1) with hπ
  set X := insertPair f l r m
  set W := act f L' v ≫ eqToHom (congrArg (tensorList f) htop)
  -- morphisms at the places pass the word
  have pull : ∀ {h' : α → C} (e : ℕ → ∀ c, f c ⟶ h' c),
      lineMap L' e ≫ act h' L' v ≫ eqToHom (congrArg (tensorList h') htop) =
        W ≫ lineMap L (e ∘ σ.symm) := by
    intro h' e
    rw [← Category.assoc, lineMap_act L' v hv e, Category.assoc, ← lineMap_eqToHom htop,
      ← Category.assoc]
  let P : ι → ∀ c, f c ⟶ f c := fun x c => φ x c ≫ ψ x c
  have hP : ∀ x c, P x c ≫ P x c = P x c := fun x c => by
    simp only [P, Category.assoc, reassoc_of% hsplit x c]
  let single : ι → ℕ → ℕ → ∀ c, f c ⟶ f c := fun x y j c => if j = y then P x c else 𝟙 (f c)
  let e : Finset ℕ → ι → ℕ → ∀ c, f c ⟶ f c := fun S x j c => if j ∈ S then P x c else 𝟙 (f c)
  have hmul : ∀ (x : ι) (y : ℕ) (S : Finset ℕ),
      lineMap L (single x y) ≫ lineMap L (e S x) = lineMap L (e (insert y S) x) := by
    intro x y S
    rw [lineMap_comp]
    refine lineMap_congr L fun j c _ => ?_
    by_cases h₁ : j = y <;> by_cases h₂ : j ∈ S <;> simp [single, e, h₁, h₂]
    all_goals subst h₁; simp [h₂, hP]
  have hW : ∀ (x : ι) (y : ℕ),
      W ≫ lineMap L (single x y) = lineMap L' (single x (σ.symm y)) ≫ W := by
    intro x y
    rw [pull (single x (σ.symm y))]
    congr 1
    exact lineMap_congr L fun j c _ => by simp [single]
  -- an idempotent below the inserted morphism is carried round to the place before
  have turn : ∀ (x : ι) (S : Finset ℕ) (y : ℕ), y ∈ S →
      catTrace (lineMap L (e S x) ≫ X ≫ W) =
        catTrace (lineMap L (e S x) ≫ X ≫ lineMap L' (single x (σ.symm y)) ≫ W) := by
    intro x S y hy
    conv_lhs => rw [← Finset.insert_eq_self.2 hy, ← hmul, Category.assoc, catTrace_comp_comm,
      Category.assoc, Category.assoc, hW]
  have pass : ∀ (x : ι) (w : ℕ), Equiv.swap p (p + 1) w ≠ p + 1 →
      X ≫ lineMap L' (single x w) = lineMap L (single x (Equiv.swap p (p + 1) w)) ≫ X := by
    intro x w hw
    have ha : P x a = 𝟙 (f a) := hone x a hab
    refine (lineMap_comm_insertPair l r m _ _ (fun j h₁ h₂ => funext fun c => ?_) ?_).symm
    · simp only [single]
      by_cases hj : j = w
      · subst hj
        rw [if_pos rfl, if_pos (Equiv.swap_apply_of_ne_of_ne h₁ h₂).symm]
      · rw [if_neg hj, if_neg]
        intro h
        exact hj ((Equiv.swap p (p + 1)).injective
          ((Equiv.swap_apply_of_ne_of_ne h₁ h₂).trans h))
    · have hwp : w ≠ p := fun h => hw (by rw [h, Equiv.swap_apply_left])
      by_cases hw' : w = p + 1
      · subst hw'
        simp [single, ← hp, ha, Equiv.swap_apply_right]
      · simp [single, ← hp, Equiv.swap_apply_of_ne_of_ne hwp hw', Ne.symm hwp, Ne.symm hw']
  let orbit : ℕ → Finset ℕ := fun n => (Finset.range (n + 1)).image fun i => (π⁻¹ ^ i) (p + 1)
  have main : ∀ n, catTrace (X ≫ W) = ∑ x, catTrace (lineMap L (e (orbit n) x) ≫ X ≫ W) := by
    intro n
    induction n with
    | zero =>
      refine Eq.trans (congrArg catTrace ?_) (map_sum (⟨⟨catTrace, catTrace_zero _⟩, catTrace_add⟩ :
        (tensorList f L ⟶ tensorList f L) →+ End (𝟙_ C)) _ _)
      have h : ∑ x, lineMap L (e (orbit 0) x) = 𝟙 (tensorList f L) := by
        refine Eq.trans (Finset.sum_congr rfl fun x _ => lineMap_congr L fun j c _ => ?_)
          (sum_lineMap_single L (p + 1) P (by simp [hL, hp]) fun c hc => ?_)
        · simp [e, orbit]; rfl
        · obtain rfl : b = c := by simpa [hL, hp] using hc
          exact hsum
      rw [← Preadditive.sum_comp, h, Category.id_comp]
    | succ n ih =>
      rw [ih]
      refine Finset.sum_congr rfl fun x _ => ?_
      set y := (π⁻¹ ^ n) (p + 1) with hy
      have hyS : y ∈ orbit n := Finset.mem_image.2 ⟨n, by simp, rfl⟩
      have horb : orbit (n + 1) = insert (π⁻¹ y) (orbit n) := by
        rw [hy, ← Equiv.Perm.mul_apply, ← pow_succ']
        simp [orbit, Finset.range_add_one (n := n + 1)]
      rw [horb]
      by_cases hz : π⁻¹ y ∈ orbit n
      · rw [Finset.insert_eq_self.2 hz]
      · have hz' : π⁻¹ y = Equiv.swap p (p + 1) (σ.symm y) := by
          simp [hπ, mul_inv_rev, Equiv.swap_inv]
        have hne : Equiv.swap p (p + 1) (σ.symm y) ≠ p + 1 := fun h => hz (by
          rw [hz', h]
          exact Finset.mem_image.2 ⟨0, by simp, rfl⟩)
        rw [turn x _ y hyS, reassoc_of% pass x _ hne, ← hz', ← hmul]
        congr 1
        have hcomm : lineMap L (e (orbit n) x) ≫ lineMap L (single x (π⁻¹ y)) =
            lineMap L (single x (π⁻¹ y)) ≫ lineMap L (e (orbit n) x) := by
          rw [lineMap_comp, lineMap_comp]
          refine lineMap_congr L fun j c _ => ?_
          simp only [single, e]
          split_ifs <;> simp
        rw [← Category.assoc, hcomm, Category.assoc]
  choose! k hk using hcyc
  let n := (Finset.range L.length).sup k
  have hall : ∀ i c, L[i]? = some c → i ∉ orbit n → c ≠ b := by
    rintro i c hc hi rfl
    have hlt : i < L.length := (List.getElem?_eq_some_iff.1 hc).1
    exact hi (Finset.mem_image.2 ⟨k i, by
      simpa [Nat.lt_succ_iff] using Finset.le_sup (f := k) (Finset.mem_range.2 hlt), hk i hc⟩)
  rw [main n]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hPhi : lineMap L (e (orbit n) x) =
      lineMap L (fun _ => φ x) ≫ lineMap L (fun _ => ψ x) := by
    rw [lineMap_comp]
    refine lineMap_congr L fun i c hc => ?_
    by_cases hi : i ∈ orbit n
    · simp [e, hi, P]
    · simp [e, hi, hone x c (hall i c hc hi)]
  have hy1 : L[σ p]? = some b := by
    have := getElem?_top L' v hv p
    rw [htop] at this
    simpa [hL', hp] using this
  have hy1S : σ p ∈ orbit n := by_contra fun h => hall _ b hy1 h rfl
  have hy1' : σ.symm (σ p) = p := σ.symm_apply_apply p
  rw [turn x _ _ hy1S, hy1', hPhi, Category.assoc, catTrace_comp_comm]
  simp only [Category.assoc]
  congr 1
  have hnat : W ≫ lineMap L (fun _ => φ x) =
      lineMap L' (fun _ => φ x) ≫ act (g x) L' v ≫
        eqToHom (congrArg (tensorList (g x)) htop) :=
    (pull (fun _ => φ x)).symm
  rw [hnat, ← Category.assoc (lineMap L' (single x p)), lineMap_comp]
  refine (congrArg (lineMap L (fun _ => ψ x) ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
  refine (lineMap_comp_insertPair_comp l r m _ _ fun i c h₁ h₂ _ => ?_).trans ?_
  · simp only [single, if_neg (show i ≠ p from h₁), Category.id_comp, hsplit]
  · simp [single, ← hp, P, hsplit, Category.assoc]

end Canon.BraidLine
