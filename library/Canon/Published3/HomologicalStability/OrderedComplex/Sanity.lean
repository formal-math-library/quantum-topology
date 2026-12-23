/-
Tests for complexes of ordered simplices.
-/
import Canon.Published3.HomologicalStability.OrderedComplex
import Canon.AlgebraicTopology.SemiSimplicialObject.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for complexes of ordered simplices

The simplices of dimension at least zero form a semi-simplicial set on which the group acts.  The
complexes whose simplices have distinct entries are the families of sequences with van der Kallen's
chain condition, up to the empty sequence.  The complex of the injective words in a set is an
example; a family of tuples with an edge and without vertices is not.
-/

namespace Published3

namespace OrderedComplexSanity

open CategoryTheory Simplicial

universe v

variable {G : Type*} {V : Type v} [Group G] [MulAction G V] (X : OrderedComplex G V)

/-! ### The semi-simplicial set -/

/-- The simplicial identity: of two entries, either can be left out first. -/
theorem face_face {k : ℕ} {i j : Fin (k + 1)} (h : i ≤ j) (σ : X.simplices (k + 2)) :
    X.face i (X.face j.succ σ) = X.face j (X.face i.castSucc σ) := by
  refine Subtype.ext (funext fun l => congrArg σ.1 (Fin.ext ?_))
  have h' : (i : ℕ) ≤ j := h
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp_all <;> omega

/-- An element of the group permutes the simplices with `k` entries. -/
theorem smul_mem_iff {k : ℕ} (g : G) (σ : Fin k → V) :
    g • σ ∈ X.simplices k ↔ σ ∈ X.simplices k :=
  ⟨fun h => inv_smul_smul g σ ▸ X.smul_mem h g⁻¹, fun h => X.smul_mem h g⟩

/-- The group respects the faces. -/
theorem face_smul {k : ℕ} (i : Fin (k + 1)) (g : G) (σ : X.simplices (k + 1)) :
    (X.face i ⟨g • σ.1, X.smul_mem σ.2 g⟩).1 = g • (X.face i σ).1 :=
  rfl

/-- Subwords of simplices are simplices. -/
theorem comp_mem {m n : ℕ} (f : Fin m ↪o Fin n) {σ : Fin n → V} (hσ : σ ∈ X.simplices n) :
    σ ∘ f ∈ X.simplices m := by
  by_cases hf : Function.Surjective f
  · obtain rfl : m = n := by
      simpa using Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, hf⟩)
    rwa [show (f : Fin m → Fin m) = id from f.strictMono.range_inj strictMono_id |>.1
      (by simp [hf.range_eq]), Function.comp_id]
  · obtain ⟨i, hi⟩ := not_forall.1 hf
    cases n with
    | zero => exact i.elim0
    | succ n =>
      choose f' hf' using fun l => Fin.exists_succAbove_eq fun h : f l = i => hi ⟨l, h⟩
      have h' : StrictMono f' := fun a b h =>
        (Fin.strictMono_succAbove i).lt_iff_lt.1 (by rw [hf', hf']; exact f.strictMono h)
      have := comp_mem (OrderEmbedding.ofStrictMono f' h') (X.removeNth_mem hσ i)
      rwa [show σ ∘ f = i.removeNth σ ∘ OrderEmbedding.ofStrictMono f' h' from
        funext fun l => congrArg σ (hf' l).symm]

/-- The entries of a simplex are vertices of the complex.  So a family of tuples with an edge and
without vertices is not a complex. -/
theorem const_mem {k : ℕ} {σ : Fin k → V} (hσ : σ ∈ X.simplices k) (i : Fin k) :
    (fun _ => σ i) ∈ X.simplices 1 :=
  comp_mem X (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => i) (Subsingleton.strictMono _)) hσ

/-- The semi-simplicial set of the simplices of dimension at least zero. -/
def semiSimplicialSet : SemiSimplicialObject (Type v) where
  obj n := X.simplices (n.unop.len + 1)
  map f := TypeCat.ofHom fun σ =>
    ⟨σ.1 ∘ SemiSimplexCategory.homEquiv f.unop, comp_mem X _ σ.2⟩

/-- Its face maps are the faces of simplices. -/
theorem semiSimplicialSet_map_face {k : ℕ} (i : Fin (k + 2)) (σ : X.simplices (k + 2)) :
    (semiSimplicialSet X).map
      (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i) : ⦋k⦌ₛ ⟶ ⦋k + 1⦌ₛ).op σ =
      X.face i σ := by
  refine Subtype.ext ?_
  change σ.1 ∘ SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-! ### Families of sequences -/

/-- The families of van der Kallen. A family of non-empty sequences of distinct elements of `V` that
is stable under the group satisfies his chain condition, to contain the non-empty subsequences of
its members, exactly when its members are the simplices with at least one entry of a complex whose
simplices have distinct entries. -/
theorem chainCondition_iff (F : Set (List V)) (hF : ∀ l ∈ F, l ≠ [] ∧ l.Nodup)
    (hG : ∀ g : G, ∀ l ∈ F, l.map (g • ·) ∈ F) :
    (∀ l ∈ F, ∀ l' : List V, l'.Sublist l → l' ≠ [] → l' ∈ F) ↔
      ∃ X : OrderedComplex G V, (∀ k, ∀ σ ∈ X.simplices k, Function.Injective σ) ∧
        ∀ k, ∀ σ : Fin (k + 1) → V, σ ∈ X.simplices (k + 1) ↔ List.ofFn σ ∈ F := by
  constructor
  · intro h
    refine ⟨⟨fun k => {σ | k = 0 ∨ List.ofFn σ ∈ F}, ?_, ?_⟩, ?_, fun k σ => by simp⟩
    · rintro (_ | k) σ hσ i
      · exact Or.inl rfl
      · refine Or.inr (h _ (hσ.resolve_left (by simp)) _ ?_ (by simp))
        refine List.sublist_iff_exists_fin_orderEmbedding_get_eq.2 ⟨?_, ?_⟩
        · exact (Fin.castOrderIso (by simp)).toOrderEmbedding.trans
            ((Fin.succAboveOrderEmb i).trans (Fin.castOrderIso (by simp)).toOrderEmbedding)
        · intro j
          simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.removeNth]
          rfl
    · rintro k σ hσ g
      refine hσ.imp_right fun h' => ?_
      have := hG g _ h'
      rwa [List.map_ofFn] at this
    · rintro k σ (rfl | hσ)
      · exact Function.injective_of_subsingleton σ
      · exact List.nodup_ofFn.1 (hF _ hσ).2
  · rintro ⟨X, -, hX⟩ l hl l' hl' hne
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 hl'
    have h (l : List V) (hl : l ≠ []) : l.get ∈ X.simplices l.length ↔ l ∈ F := by
      have h' (n : ℕ) (τ : Fin n → V) (hn : n ≠ 0) : τ ∈ X.simplices n ↔ List.ofFn τ ∈ F := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        exact hX k τ
      rw [h' _ _ (by simpa using hl), List.ofFn_get]
    rw [← h l' hne, show l'.get = l.get ∘ f from funext hf]
    exact comp_mem X f ((h l (hF l hl).1).2 hl)

/-! ### Examples -/

/-- The complex of injective words in `V`. -/
def injectiveWords (G V : Type*) [Group G] [MulAction G V] : OrderedComplex G V where
  simplices _ := {σ | Function.Injective σ}
  removeNth_mem hσ _ := hσ.comp Fin.succAbove_right_injective
  smul_mem hσ g := (MulAction.injective g).comp hσ

/-- The faces of the word `012`. -/
theorem face_injectiveWords (h : Function.Injective ![(0 : Fin 3), 1, 2]) :
    ((injectiveWords (Equiv.Perm (Fin 3)) (Fin 3)).face 0 ⟨_, h⟩).1 = ![1, 2] ∧
      ((injectiveWords (Equiv.Perm (Fin 3)) (Fin 3)).face 1 ⟨_, h⟩).1 = ![0, 2] ∧
      ((injectiveWords (Equiv.Perm (Fin 3)) (Fin 3)).face 2 ⟨_, h⟩).1 = ![0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +revert

/-- The number of the injective words with `k` entries in `n` letters is `n (n - 1) ⋯ (n - k +
1)`. -/
theorem card_injectiveWords (n k : ℕ) :
    Nat.card ((injectiveWords (Equiv.Perm (Fin n)) (Fin n)).simplices k) = n.descFactorial k := by
  refine (Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n))).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

end OrderedComplexSanity

end Published3
