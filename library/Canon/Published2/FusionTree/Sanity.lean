import Canon.Published2.FusionTree
import Canon.Lemmas.TemperleyLieb.EnvelopeFusion
import Canon.TemperleyLieb.FusionCategory
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic

/-!
# Tests for splitting trees
-/

namespace Published2.FusionTree.Sanity

open CategoryTheory MonoidalCategory

universe t w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {I : Type w} [Quiver.{t} I] [∀ a : I, Fintype (Quiver.Star a)] {V : C} {W : I → C}

/-- **No way to fuse.** If no arrow of the fusion graph starts at `a`, then `V ⊗ W a` is zero. -/
theorem id_eq_zero_of_isEmpty (D : Vertices V W) (a : I) [IsEmpty (Quiver.Star a)] :
    𝟙 (V ⊗ W a) = 0 := by
  rw [← D.sum_fuse_split a, Finset.univ_eq_empty, Finset.sum_empty]

/-- **Direct sums.** The object `V ⊗ W a` is the direct sum of the objects `W b` over the arrows
from `a` to `b`. -/
theorem exists_isBilimit (D : Vertices V W) (a : I) :
    ∃ B : Limits.Bicone fun e : Quiver.Star a => W e.1,
      B.pt = V ⊗ W a ∧ Nonempty B.IsBilimit := by
  classical
  refine ⟨⟨V ⊗ W a, fun e => D.fuse e.2, fun e => D.split e.2, fun e f => ?_⟩, rfl,
    ⟨Limits.isBilimitOfTotal _ (D.sum_fuse_split a)⟩⟩
  split_ifs with h
  · subst h
    exact D.split_fuse_self e.2
  · exact D.split_fuse_of_ne h

/-- **Dual bases.** If there are no morphisms between the objects of different charges, and only the
scalars for the same charge, then the splitting operators of the arrows from `a` to `b` are a basis
of the morphisms from `W b` to `V ⊗ W a`, and the fusion operators a basis of those back. -/
theorem exists_basis_split (k : Type*) [CommRing k] [Linear k C]
    (h0 : ∀ {b c : I}, b ≠ c → ∀ f : W b ⟶ W c, f = 0)
    (h1 : ∀ {b : I} (f : W b ⟶ W b), ∃ r : k, f = r • 𝟙 (W b))
    (h2 : ∀ (b : I) (r : k), r • 𝟙 (W b) = 0 → r = 0) (D : Vertices V W) (a b : I) :
    (∃ B : Module.Basis (a ⟶ b) k (W b ⟶ V ⊗ W a), ∀ e, B e = D.split e) ∧
      ∃ B : Module.Basis (a ⟶ b) k (V ⊗ W a ⟶ W b), ∀ e, B e = D.fuse e := by
  classical
  have hd (e f : a ⟶ b) : D.split e ≫ D.fuse f = if e = f then 𝟙 (W b) else 0 := by
    split_ifs with h
    · exact h ▸ D.split_fuse_self e
    · exact D.split_fuse_of_ne (e := ⟨b, e⟩) (f := ⟨b, f⟩) fun h' => h (by cases h'; rfl)
  refine ⟨⟨.mk (v := fun e => D.split e) ?_ fun f _ => ?_, fun e => Module.Basis.mk_apply _ _ e⟩,
    ⟨.mk (v := fun e => D.fuse e) ?_ fun f _ => ?_, fun e => Module.Basis.mk_apply _ _ e⟩⟩
  · refine linearIndependent_iff'.2 fun s g hg e he => h2 b _ ?_
    simpa only [Preadditive.sum_comp, Linear.smul_comp, hd, Limits.zero_comp, smul_ite, smul_zero,
      Finset.sum_ite_eq', he, if_true] using congrArg (· ≫ D.fuse e) hg
  · rw [← Category.comp_id f, ← D.sum_fuse_split a, Preadditive.comp_sum]
    refine sum_mem fun ⟨c, e⟩ _ => ?_
    rw [← Category.assoc]
    by_cases hbc : b = c
    · subst hbc
      obtain ⟨r, hr⟩ := h1 (f ≫ D.fuse e)
      rw [hr, Linear.smul_comp, Category.id_comp]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨e, rfl⟩)
    · rw [h0 hbc (f ≫ D.fuse e), Limits.zero_comp]
      exact zero_mem _
  · refine linearIndependent_iff'.2 fun s g hg e he => h2 b _ ?_
    simpa only [Preadditive.comp_sum, Linear.comp_smul, hd, Limits.comp_zero, smul_ite, smul_zero,
      Finset.sum_ite_eq, he, if_true] using congrArg (D.split e ≫ ·) hg
  · rw [← Category.id_comp f, ← D.sum_fuse_split a, Preadditive.sum_comp]
    refine sum_mem fun ⟨c, e⟩ _ => ?_
    rw [Category.assoc]
    by_cases hbc : b = c
    · subst hbc
      obtain ⟨r, hr⟩ := h1 (D.split e ≫ f)
      rw [hr, Linear.comp_smul, Category.comp_id]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨e, rfl⟩)
    · rw [h0 (Ne.symm hbc) (D.split e ≫ f), Limits.comp_zero]
      exact zero_mem _

/-- The tree of a path with one arrow is the splitting operator of the arrow, followed by the
identification of the vacuum with the unit object. -/
theorem tree_toPath (D : Vertices V W) {a b : I} (u : W a ⟶ 𝟙_ C) (e : a ⟶ b) :
    tree D u e.toPath = D.split e ≫ V ◁ u :=
  rfl

/-- The dual of a splitting tree: the particles are fused one after the other. -/
def cotree (D : Vertices V W) {a : I} (u : 𝟙_ C ⟶ W a) : ∀ {b : I} (p : Quiver.Path a b),
    BraidRep.tensorPow V p.length ⟶ W b
  | _, .nil => u
  | _, .cons p e => V ◁ cotree D u p ≫ D.fuse e

variable {a : I} (D : Vertices V W) (u : W a ≅ 𝟙_ C)

/-- **Splitting and fusing along one path** is the identity. -/
theorem tree_comp_cotree_self {b : I} (p : Quiver.Path a b) :
    tree D u.hom p ≫ cotree D u.inv p = 𝟙 (W b) := by
  induction p with
  | nil => exact u.hom_inv_id
  | cons p e ih =>
    change (D.split e ≫ V ◁ tree D u.hom p) ≫ V ◁ cotree D u.inv p ≫ D.fuse e = _
    rw [Category.assoc, ← whiskerLeft_comp_assoc, ih, whiskerLeft_id, Category.id_comp,
      D.split_fuse_self]

variable [MonoidalPreadditive C]

/-- **Splitting and fusing along different paths** with the same number of steps is zero. -/
theorem tree_comp_cotree_of_ne {b c : I} (p : Quiver.Path a b) (q : Quiver.Path a c)
    (h : p.length = q.length) (hpq : (⟨b, p⟩ : Σ b, Quiver.Path a b) ≠ ⟨c, q⟩) :
    tree D u.hom p ≫ eqToHom (congrArg (BraidRep.tensorPow V) h) ≫ cotree D u.inv q = 0 := by
  induction p generalizing c with
  | nil =>
    cases q with
    | nil => exact absurd rfl hpq
    | cons q f => exact absurd h (by simp)
  | @cons b b' p e ih =>
    cases q with
    | nil => exact absurd h (by simp)
    | @cons d _ q f =>
      have h' : p.length = q.length := Nat.succ_injective h
      have e1 : eqToHom (congrArg (BraidRep.tensorPow V) h) =
          V ◁ eqToHom (congrArg (BraidRep.tensorPow V) h') :=
        (whiskerLeft_eqToHom V (congrArg (BraidRep.tensorPow V) h')).symm
      have e2 : tree D u.hom (p.cons e) ≫ eqToHom (congrArg (BraidRep.tensorPow V) h) ≫
          cotree D u.inv (q.cons f) = D.split e ≫ V ◁ (tree D u.hom p ≫
            eqToHom (congrArg (BraidRep.tensorPow V) h') ≫ cotree D u.inv q) ≫ D.fuse f := by
        rw [e1, whiskerLeft_comp, whiskerLeft_comp]
        simp only [tree, cotree, Category.assoc]
        exact Category.assoc _ _ _
      rw [e2]
      by_cases hq : (⟨b, p⟩ : Σ b, Quiver.Path a b) = ⟨d, q⟩
      · cases hq
        rw [eqToHom_refl, Category.id_comp, tree_comp_cotree_self, whiskerLeft_id,
          Category.id_comp]
        exact D.split_fuse_of_ne (e := ⟨b', e⟩) (f := ⟨c, f⟩) fun hf => hpq (by cases hf; rfl)
      · rw [ih q h' hq, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

/-- **The trees are complete.** The identity of the tensor power `V^{⊗n}` is a sum of morphisms that
end with the splitting tree of a path with `n` steps. -/
theorem id_tensorPow_mem_closure (n : ℕ) :
    𝟙 (BraidRep.tensorPow V n) ∈ AddSubmonoid.closure
      {f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V n | ∃ (b : I) (p : Quiver.Path a b)
        (h : p.length = n) (g : BraidRep.tensorPow V n ⟶ W b),
        f = g ≫ tree D u.hom p ≫ eqToHom (congrArg (BraidRep.tensorPow V) h)} := by
  induction n with
  | zero =>
    refine AddSubmonoid.subset_closure ⟨a, .nil, rfl, u.inv, ?_⟩
    exact ((congrArg (u.inv ≫ ·) (Category.comp_id u.hom)).trans u.inv_hom_id).symm
  | succ n ih =>
    have h : ∀ f ∈ AddSubmonoid.closure
        {f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V n | ∃ (b : I) (p : Quiver.Path a b)
          (h : p.length = n) (g : BraidRep.tensorPow V n ⟶ W b),
          f = g ≫ tree D u.hom p ≫ eqToHom (congrArg (BraidRep.tensorPow V) h)},
        V ◁ f ∈ AddSubmonoid.closure
          {f : BraidRep.tensorPow V (n + 1) ⟶ BraidRep.tensorPow V (n + 1) |
            ∃ (b : I) (p : Quiver.Path a b) (h : p.length = n + 1)
            (g : BraidRep.tensorPow V (n + 1) ⟶ W b),
            f = g ≫ tree D u.hom p ≫ eqToHom (congrArg (BraidRep.tensorPow V) h)} := by
      intro f hf
      induction hf using AddSubmonoid.closure_induction with
      | zero =>
        rw [MonoidalPreadditive.whiskerLeft_zero]
        exact zero_mem _
      | add f g _ _ hf hg =>
        rw [MonoidalPreadditive.whiskerLeft_add]
        exact add_mem hf hg
      | mem f hf =>
        obtain ⟨b, p, rfl, g, rfl⟩ := hf
        have e1 : V ◁ (g ≫ tree D u.hom p ≫ eqToHom rfl) =
            ∑ e : Quiver.Star b, (V ◁ g ≫ D.fuse e.2) ≫ D.split e.2 ≫ V ◁ tree D u.hom p := by
          simp only [Category.assoc]
          rw [eqToHom_refl, Category.comp_id, whiskerLeft_comp, ← Preadditive.comp_sum]
          refine congrArg (V ◁ g ≫ ·) ?_
          simp only [← Category.assoc]
          rw [← Preadditive.sum_comp, D.sum_fuse_split, Category.id_comp]
        refine e1 ▸ sum_mem fun e _ => AddSubmonoid.subset_closure ⟨e.1, p.cons e.2, rfl, V ◁ g ≫ D.fuse e.2, ?_⟩
        exact congrArg ((V ◁ g ≫ D.fuse e.2) ≫ ·) (Category.comp_id _).symm
    have h1 := h _ ih
    rw [whiskerLeft_id] at h1
    exact h1

/-- **The basis of splitting trees.** If there are no morphisms between the objects of different
charges, and only the scalars for the same charge, then the splitting trees of the paths from the
vacuum to `b` with `n` steps are a basis of the morphisms from `W b` to `V^{⊗n}`. -/
theorem exists_basis_tree (k : Type*) [CommRing k] [Linear k C]
    (h0 : ∀ {b c : I}, b ≠ c → ∀ f : W b ⟶ W c, f = 0)
    (h1 : ∀ {b : I} (f : W b ⟶ W b), ∃ r : k, f = r • 𝟙 (W b))
    (h2 : ∀ (b : I) (r : k), r • 𝟙 (W b) = 0 → r = 0) (n : ℕ) (b : I) :
    ∃ B : Module.Basis {p : Quiver.Path a b // p.length = n} k (W b ⟶ BraidRep.tensorPow V n),
      ∀ p, B p = tree D u.hom p.1 ≫ eqToHom (congrArg (BraidRep.tensorPow V) p.2) := by
  classical
  let v : {p : Quiver.Path a b // p.length = n} → (W b ⟶ BraidRep.tensorPow V n) :=
    fun p => tree D u.hom p.1 ≫ eqToHom (congrArg (BraidRep.tensorPow V) p.2)
  let w : {p : Quiver.Path a b // p.length = n} → (BraidRep.tensorPow V n ⟶ W b) :=
    fun p => eqToHom (congrArg (BraidRep.tensorPow V) p.2.symm) ≫ cotree D u.inv p.1
  have hvw : ∀ p q, v p ≫ w q = if p = q then 𝟙 (W b) else 0 := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    have h : p.length = q.length := hp.trans hq.symm
    have e : v ⟨p, hp⟩ ≫ w ⟨q, hq⟩ = tree D u.hom p ≫
        eqToHom (congrArg (BraidRep.tensorPow V) h) ≫ cotree D u.inv q := by
      simp only [v, w, Category.assoc, eqToHom_trans_assoc]
    rw [e]
    split_ifs with hpq
    · cases hpq
      rw [eqToHom_refl, Category.id_comp, tree_comp_cotree_self]
    · refine tree_comp_cotree_of_ne D u p q h fun h' => hpq ?_
      cases h'
      rfl
  have li : LinearIndependent k v := by
    rw [linearIndependent_iff']
    intro s g hg q hq
    have h := congrArg (· ≫ w q) hg
    simp only [Preadditive.sum_comp, Linear.smul_comp, hvw, Limits.zero_comp, smul_ite, smul_zero,
      Finset.sum_ite_eq', hq, if_true] at h
    exact h2 b _ h
  have sp : ⊤ ≤ Submodule.span k (Set.range v) := by
    intro f _
    have h : ∀ g ∈ AddSubmonoid.closure
        {f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V n | ∃ (b : I) (p : Quiver.Path a b)
          (h : p.length = n) (g : BraidRep.tensorPow V n ⟶ W b),
          f = g ≫ tree D u.hom p ≫ eqToHom (congrArg (BraidRep.tensorPow V) h)},
        f ≫ g ∈ Submodule.span k (Set.range v) := by
      intro g hg
      induction hg using AddSubmonoid.closure_induction with
      | zero =>
        rw [Limits.comp_zero]
        exact zero_mem _
      | add g g' _ _ hg hg' =>
        rw [Preadditive.comp_add]
        exact add_mem hg hg'
      | mem g hg =>
        obtain ⟨c, p, hp, g, rfl⟩ := hg
        rw [← Category.assoc]
        by_cases hbc : b = c
        · subst hbc
          obtain ⟨r, hr⟩ := h1 (f ≫ g)
          rw [hr, Linear.smul_comp, Category.id_comp]
          exact Submodule.smul_mem _ r (Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩)
        · rw [h0 hbc (f ≫ g), Limits.zero_comp]
          exact zero_mem _
    have h' := h _ (id_tensorPow_mem_closure D u n)
    rwa [Category.comp_id] at h'
  exact ⟨Module.Basis.mk li sp, fun p => Module.Basis.mk_apply li sp p⟩

/-! ### The Temperley–Lieb fusion categories -/

/-- The charges `0, …, n` of the group `SU(2)` at level `n`. -/
def Spin (n : ℕ) : Type :=
  Fin (n + 1)

/-- The fusion graph of the charge `1` is the path graph. -/
instance (n : ℕ) : Quiver (Spin n) where
  Hom a b := PLift (a.val + 1 = b.val ∨ b.val + 1 = a.val)

instance (n : ℕ) (a : Spin n) : Fintype (Quiver.Star a) :=
  inferInstanceAs (Fintype (Σ b : Fin (n + 1), PLift (a.val + 1 = b.val ∨ b.val + 1 = a.val)))

open TemperleyLiebB in
/-- **The group `SU(2)` at a root of unity.** -/
theorem nonempty_vertices_temperleyLieb {k : Type u} [Field k] {δ : k} (n : ℕ) (hn : 1 ≤ n)
    (hΔ : ∀ l : ℕ, l < n + 1 → (Polynomial.Chebyshev.S k l).eval δ ≠ 0)
    (hs : (Polynomial.Chebyshev.S k (n + 1 : ℕ)).eval δ = 0) :
    Nonempty (Vertices ((envelopeFunctor (fusionCat.negligible k δ)).obj (jwKaroubi k δ 1))
      fun a : Spin n => (envelopeFunctor (fusionCat.negligible k δ)).obj (jwKaroubi k δ a.val)) := by
  have h : ∀ a : Spin n, ∃ (s : ∀ e : Quiver.Star a,
      (envelopeFunctor (fusionCat.negligible k δ)).obj (jwKaroubi k δ e.1.val) ⟶
        (envelopeFunctor (fusionCat.negligible k δ)).obj (jwKaroubi k δ 1) ⊗
          (envelopeFunctor (fusionCat.negligible k δ)).obj (jwKaroubi k δ a.val))
      (f : ∀ e : Quiver.Star a, (envelopeFunctor (fusionCat.negligible k δ)).obj (jwKaroubi k δ 1) ⊗
          (envelopeFunctor (fusionCat.negligible k δ)).obj (jwKaroubi k δ a.val) ⟶
        (envelopeFunctor (fusionCat.negligible k δ)).obj (jwKaroubi k δ e.1.val)),
      (∀ e, s e ≫ f e = 𝟙 _) ∧ (∀ e e', e ≠ e' → s e ≫ f e' = 0) ∧ ∑ e, f e ≫ s e = 𝟙 _ := by
    intro a
    obtain ⟨B, ⟨hB⟩, ⟨i⟩⟩ := envelopeQuotient_fusion (fusionCat.negligible k δ)
      (fun F => forall_sum_markovTrace_comp_eq_zero_iff F) n hn hΔ hs 1 a.val hn
      (Nat.lt_succ_iff.1 a.isLt)
    have ha := a.isLt
    let φ : Quiver.Star a ≃ {c : ℕ // |((1 : ℕ) : ℤ) - (a.val : ℤ)| ≤ (c : ℤ) ∧
        (c : ℤ) ≤ min (((1 : ℕ) : ℤ) + (a.val : ℤ)) (2 * (n : ℤ) - ((1 : ℕ) : ℤ) - (a.val : ℤ)) ∧
        (c : ℤ) ≡ ((1 : ℕ) : ℤ) + (a.val : ℤ) [ZMOD 2]} :=
      { toFun := fun e => ⟨e.1.val, by
          have h1 := e.2.down
          have h2 := e.1.isLt
          rw [Int.ModEq, abs_le, le_min_iff]
          omega⟩
        invFun := fun c => ⟨⟨c.1, by
          have h1 := c.2
          rw [Int.ModEq, abs_le, le_min_iff] at h1
          omega⟩, ⟨by
          have h1 := c.2
          rw [Int.ModEq, abs_le, le_min_iff] at h1
          change a.val + 1 = c.1 ∨ c.1 + 1 = a.val
          omega⟩⟩
        left_inv := fun e => rfl
        right_inv := fun c => rfl }
    have : Fintype {c : ℕ // |((1 : ℕ) : ℤ) - (a.val : ℤ)| ≤ (c : ℤ) ∧
        (c : ℤ) ≤ min (((1 : ℕ) : ℤ) + (a.val : ℤ)) (2 * (n : ℤ) - ((1 : ℕ) : ℤ) - (a.val : ℤ)) ∧
        (c : ℤ) ≡ ((1 : ℕ) : ℤ) + (a.val : ℤ) [ZMOD 2]} := Fintype.ofEquiv _ φ
    refine ⟨fun e => B.ι (φ e) ≫ i.inv, fun e => i.hom ≫ B.π (φ e), fun e => ?_, fun e e' he => ?_, ?_⟩
    · rw [Category.assoc, i.inv_hom_id_assoc, Limits.bicone_ι_π_self]
      rfl
    · rw [Category.assoc, i.inv_hom_id_assoc, Limits.bicone_ι_π_ne B fun h => he (φ.injective h)]
    · have hsum : ∑ e, (i.hom ≫ B.π (φ e)) ≫ B.ι (φ e) ≫ i.inv =
          i.hom ≫ (∑ c, B.π c ≫ B.ι c) ≫ i.inv := by
        rw [← φ.sum_comp, Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
      rw [hsum, Limits.IsBilimit.total hB, Category.id_comp, i.hom_inv_id]
  choose s f h1 h2 h3 using h
  exact ⟨{ split := fun {a b} e => s a ⟨b, e⟩
           fuse := fun {a b} e => f a ⟨b, e⟩
           split_fuse_self := fun {a b} e => h1 a ⟨b, e⟩
           split_fuse_of_ne := fun {a e e'} h => h2 a e e' h
           sum_fuse_split := h3 }⟩

end Published2.FusionTree.Sanity
