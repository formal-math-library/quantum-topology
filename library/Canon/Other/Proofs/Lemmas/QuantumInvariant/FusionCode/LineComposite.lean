import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.LineMoves
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Data.Fintype.Pi

/-!
# Lists of moves as composites of steps

A move is one morphism of two neighbours beside identities, so a list of moves is a composite of
such steps, and the composite is linear in each of them.

## Main definitions

* `Canon.LineMove.beside`: a morphism of two neighbours beside identities;
* `Canon.LineMove.stepAt`: the same between lines given by functions of the places;
* `Canon.LineMove.composite`: a composite of steps.

## Main results

* `Canon.LineMove.act_heq_composite`: a list of moves as a composite;
* `Canon.LineMove.composite_smul_sum`: composites of weighted sums.
-/

open CategoryTheory MonoidalCategory

namespace Canon.LineMove

universe v u w t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w} {f : α → C}

/-- A morphism of two neighbours in a line, beside identities. -/
def beside : ∀ (l : List α) {a b a' b' : α} (_ : f a ⊗ f b ⟶ f a' ⊗ f b') (r : List α),
    tensorList f (l ++ a :: b :: r) ⟶ tensorList f (l ++ a' :: b' :: r)
  | [], a, b, a', b', m, r => (α_ (f a) (f b) (tensorList f r)).inv ≫ m ▷ tensorList f r ≫
      (α_ (f a') (f b') (tensorList f r)).hom
  | x :: l, _, _, _, _, m, r => f x ◁ beside l m r

/-- A move at two neighbours is its morphism beside identities. -/
theorem exchangeHom_split (g h : α → α) (M : ∀ a b, f a ⊗ f b ⟶ f (h b) ⊗ f (g a)) :
    ∀ (l r : List α) (a b : α),
      HEq (exchangeHom g h M (l ++ a :: b :: r) l.length) (beside l (M a b) r)
  | [], _, _, _ => HEq.rfl
  | x :: l, r, a, b => by
    have key : ∀ {X Y Y' : C} (_ : Y = Y') (p : X ⟶ Y) (q : X ⟶ Y'), HEq p q →
        HEq (f x ◁ p) (f x ◁ q) := by
      intro X Y Y' e p q hpq
      subst e
      rw [eq_of_heq hpq]
    exact key (congrArg (tensorList f) (exchange_split g h l r a b)) _ _
      (exchangeHom_split g h M l r a b)

section Step

variable {n : ℕ}

/-- The places before a pair, the pair and the places after it. -/
theorem ofFn_split (g : Fin (n + 1) → α) (p : Fin n) :
    List.ofFn g = (List.ofFn g).take p ++
      g p.castSucc :: g p.succ :: (List.ofFn g).drop (p + 2) := by
  have h₁ : (p : ℕ) < (List.ofFn g).length := by simp; omega
  have h₂ : (p : ℕ) + 1 < (List.ofFn g).length := by simp
  conv_lhs => rw [← List.take_append_drop p (List.ofFn g), List.drop_eq_getElem_cons h₁,
    List.drop_eq_getElem_cons h₂]
  simp only [List.getElem_ofFn]
  rfl

/-- Two lines that agree outside a pair, split at it. -/
theorem ofFn_split_of_eq {g g' : Fin (n + 1) → α} {p : Fin n}
    (h : ∀ q, q ≠ p.castSucc → q ≠ p.succ → g' q = g q) :
    List.ofFn g' = (List.ofFn g).take p ++
      g' p.castSucc :: g' p.succ :: (List.ofFn g).drop (p + 2) := by
  conv_lhs => rw [ofFn_split g' p]
  refine congrArg₂ (fun l r => l ++ g' p.castSucc :: g' p.succ :: r) ?_ ?_
  · refine List.ext_getElem (by simp) fun i h₁ _ => ?_
    simp only [List.getElem_take, List.getElem_ofFn]
    simp at h₁
    exact h _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
  · refine List.ext_getElem (by simp) fun i h₁ _ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn]
    exact h _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)

/-- A morphism of the pair at `p` as a morphism between lines that agree outside it. -/
def stepAt {g g' : Fin (n + 1) → α} {p : Fin n}
    (h : ∀ q, q ≠ p.castSucc → q ≠ p.succ → g' q = g q)
    (m : f (g p.castSucc) ⊗ f (g p.succ) ⟶ f (g' p.castSucc) ⊗ f (g' p.succ)) :
    tensorList f (List.ofFn g) ⟶ tensorList f (List.ofFn g') :=
  eqToHom (congrArg (tensorList f) (ofFn_split g p)) ≫
    beside ((List.ofFn g).take p) m ((List.ofFn g).drop (p + 2)) ≫
      eqToHom (congrArg (tensorList f) (ofFn_split_of_eq h).symm)

/-- A move between such lines is a step. -/
theorem exchangeHom_heq_stepAt (gl gr : α → α) (M : ∀ a b, f a ⊗ f b ⟶ f (gr b) ⊗ f (gl a))
    {g g' : Fin (n + 1) → α} {p : Fin n} (h : ∀ q, q ≠ p.castSucc → q ≠ p.succ → g' q = g q)
    (h₁ : g' p.castSucc = gr (g p.succ)) (h₂ : g' p.succ = gl (g p.castSucc))
    {m : f (g p.castSucc) ⊗ f (g p.succ) ⟶ f (g' p.castSucc) ⊗ f (g' p.succ)}
    (hm : HEq (M (g p.castSucc) (g p.succ)) m) :
    exchange gl gr (List.ofFn g) p = List.ofFn g' ∧
      HEq (exchangeHom gl gr M (List.ofFn g) p) (stepAt h m) := by
  have key : ∀ (L : List α) (i : ℕ) (l r : List α) (a b a' b' : α)
      (m' : f a ⊗ f b ⟶ f a' ⊗ f b'), L = l ++ a :: b :: r → i = l.length → a' = gr b →
      b' = gl a → HEq (M a b) m' →
        exchange gl gr L i = l ++ a' :: b' :: r ∧
          HEq (exchangeHom gl gr M L i) (beside l m' r) := by
    intro L i l r a b a' b' m' hL hi ha hb hm'
    subst hL hi ha hb
    rw [← eq_of_heq hm']
    exact ⟨exchange_split gl gr l r a b, exchangeHom_split gl gr M l r a b⟩
  obtain ⟨k₁, k₂⟩ := key (List.ofFn g) p _ _ _ _ _ _ m (ofFn_split g p)
    (by simp; omega) h₁ h₂ hm
  refine ⟨k₁.trans (ofFn_split_of_eq h).symm, k₂.trans ?_⟩
  exact ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm

end Step

/-- The composite of steps, the first lowest. -/
def composite : ∀ {N : ℕ} (Z : Fin (N + 1) → C) (_ : ∀ t : Fin N, Z t.castSucc ⟶ Z t.succ),
    Z 0 ⟶ Z (Fin.last N)
  | 0, _, _ => 𝟙 _
  | N + 1, Z, g => g 0 ≫ composite (N := N) (fun t => Z t.succ) fun t => g t.succ

/-- A list of moves is the composite of its steps. -/
theorem act_heq_composite : ∀ (v : List (LineMove f)) (L : Fin (v.length + 1) → List α)
    (g : ∀ t : Fin v.length, tensorList f (L t.castSucc) ⟶ tensorList f (L t.succ)),
    (∀ t : Fin v.length, exchange (v.get t).fromLeft (v.get t).fromRight (L t.castSucc)
        (v.get t).pos = L t.succ ∧
      HEq (exchangeHom (v.get t).fromLeft (v.get t).fromRight (v.get t).hom (L t.castSucc)
        (v.get t).pos) (g t)) →
      top (L 0) v = L (Fin.last _) ∧
        HEq (act (L 0) v) (composite (fun t => tensorList f (L t)) g)
  | [], _, _, _ => ⟨rfl, HEq.rfl⟩
  | x :: v, L, g, h => by
    obtain ⟨e, hg⟩ := h 0
    obtain ⟨ih₁, ih₂⟩ := act_heq_composite v (fun t => L t.succ) (fun t => g t.succ)
      fun t => h t.succ
    have key : ∀ {A Y Y' W W' : C} (p : A ⟶ Y) (p' : A ⟶ Y') (q : Y ⟶ W) (q' : Y' ⟶ W'),
        Y = Y' → W = W' → HEq p p' → HEq q q' → HEq (p ≫ q) (p' ≫ q') := by
      intro A Y Y' W W' p p' q q' eY eW hp hq
      subst eY eW
      rw [eq_of_heq hp, eq_of_heq hq]
    constructor
    · exact (congrArg (fun M => top M v) e).trans ih₁
    · have hact : HEq (act (exchange x.fromLeft x.fromRight (L 0) x.pos) v)
          (act (L (Fin.succ 0)) v) :=
        congr_arg_heq (fun M => act M v) e
      exact key _ _ _ _ (congrArg (tensorList f) e)
        (congrArg (tensorList f) ((congrArg (fun M => top M v) e).trans ih₁)) hg
        (hact.trans ih₂)

variable [Preadditive C] {k : Type*} [CommRing k] [Linear k C]

omit [MonoidalCategory C] in
/-- Composites of weighted sums are weighted sums of composites. -/
theorem composite_smul_sum : ∀ {N : ℕ} (Z : Fin (N + 1) → C) {m : Fin N → Type t}
    [∀ t, Fintype (m t)] (c : Fin N → k)
    (g : ∀ t : Fin N, m t → (Z t.castSucc ⟶ Z t.succ)),
    composite Z (fun t => c t • ∑ i, g t i) =
      (∏ t, c t) • ∑ i : ∀ t, m t, composite Z fun t => g t (i t)
  | 0, Z, m, _, c, g => by
    rw [Fintype.sum_subsingleton _ (fun t => Fin.elim0 t), Finset.prod_of_isEmpty, one_smul]
    rfl
  | N + 1, Z, m, _, c, g => by
    show (c 0 • ∑ i, g 0 i) ≫ composite (fun t => Z t.succ) (fun t => c t.succ • ∑ i, g t.succ i) =
      _
    rw [composite_smul_sum (fun t => Z t.succ) (fun t => c t.succ) fun t => g t.succ,
      Linear.smul_comp, Linear.comp_smul, smul_smul, ← Fin.prod_univ_succ]
    refine congrArg (_ • ·) ?_
    rw [Preadditive.sum_comp]
    simp only [Preadditive.comp_sum]
    rw [← (Fin.consEquiv m).sum_comp, Fintype.sum_prod_type]
    rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A step is linear in its morphism. -/
theorem beside_smul_sum {ι : Type t} [Fintype ι] (c : k) : ∀ (l : List α) {a b a' b' : α}
    (m : ι → (f a ⊗ f b ⟶ f a' ⊗ f b')) (r : List α),
    beside l (c • ∑ i, m i) r = c • ∑ i, beside l (m i) r
  | [], a, b, a', b', m, r => by
    simp [beside, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]
    rfl
  | x :: l, _, _, _, _, m, r => by
    simp [beside, beside_smul_sum c l m r, whiskerLeft_sum]
    rfl

/-- A step between given lines is linear in its morphism. -/
theorem stepAt_smul_sum {n : ℕ} {g g' : Fin (n + 1) → α} {p : Fin n}
    (h : ∀ q, q ≠ p.castSucc → q ≠ p.succ → g' q = g q) {ι : Type t} [Fintype ι] (c : k)
    (m : ι → (f (g p.castSucc) ⊗ f (g p.succ) ⟶ f (g' p.castSucc) ⊗ f (g' p.succ))) :
    stepAt h (c • ∑ i, m i) = c • ∑ i, stepAt h (m i) := by
  simp [stepAt, beside_smul_sum, Preadditive.comp_sum, Preadditive.sum_comp]

end Canon.LineMove
