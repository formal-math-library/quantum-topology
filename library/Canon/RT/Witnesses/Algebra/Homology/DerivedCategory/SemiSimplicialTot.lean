import Canon.Algebra.Homology.DerivedCategory.SemiSimplicialTot
import Canon.Algebra.Homology.DerivedCategory.SemiSimplicialTot.Sanity
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.Ring

universe v u

open CategoryTheory Limits Simplicial SemiSimplexCategory SimplicialFiberedSystem
open SimplicialFiberedSystem.Sanity

namespace RT.Witnesses.Algebra.Homology.DerivedCategory.SemiSimplicialTot

/-- A morphism `⦋n⦌ₛ ⟶ ⦋m⦌ₛ` forces `n ≤ m`. -/
theorem le_of_hom {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : n ≤ m := by
  have : n + 1 ≤ m + 1 := Fin.le_of_embedding (homEquiv a).toEmbedding
  omega

/-- The only endomorphism of `⦋n⦌ₛ` is the identity. -/
theorem hom_self_eq_id {n : ℕ} (f : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) : f = 𝟙 _ := by
  have hs : ∀ {p : ℕ} (h : Fin p ↪o Fin p), Set.range h = Set.univ := fun h ↦
    Set.range_eq_univ.2 (Finite.injective_iff_surjective.1 h.injective)
  ext1
  rw [← OrderEmbedding.range_inj, hs, hs]

/-- The only factorisation of `Id_{Δ_n}` is `Id ≫ Id`. -/
theorem factorization_id_eq {n : ℕ} (x : Factorization (𝟙 ⦋n⦌ₛ)) :
    x = ⟨⟨⟨n, Nat.lt_succ_self n⟩, 𝟙 _, 𝟙 _⟩, Category.comp_id _⟩ := by
  obtain ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩ := x
  obtain rfl : k = n := le_antisymm (le_of_hom β) (le_of_hom γ)
  obtain rfl := hom_self_eq_id γ
  obtain rfl := hom_self_eq_id β
  rfl

/-- Reassociation of two-step factorisations `a = (γ₁ ≫ γ₂) ≫ β = γ₁ ≫ (γ₂ ≫ β)`. -/
def factAssoc {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    (Σ x : Factorization a, Factorization x.1.2.1) ≃
      (Σ x : Factorization a, Factorization x.1.2.2) where
  toFun := fun ⟨⟨⟨k, γ, β⟩, h⟩, ⟨⟨j, γ₁, γ₂⟩, h'⟩⟩ ↦
    ⟨⟨⟨⟨j, by have := j.2; have := k.2; omega⟩, γ₁, γ₂ ≫ β⟩, by
      rw [← Category.assoc, h', h]⟩, ⟨⟨k, γ₂, β⟩, rfl⟩⟩
  invFun := fun ⟨⟨⟨j, γ₁, δ⟩, h⟩, ⟨⟨k, γ₂, β⟩, h'⟩⟩ ↦
    ⟨⟨⟨k, γ₁ ≫ γ₂, β⟩, by rw [Category.assoc, h', h]⟩,
      ⟨⟨⟨j, Nat.lt_succ_of_le (le_of_hom γ₂)⟩, γ₁, γ₂⟩, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨k, γ, β⟩, h⟩, y⟩
    dsimp only at y
    obtain ⟨⟨j, γ₁, γ₂⟩, rfl⟩ := y
    rfl
  right_inv := by
    rintro ⟨⟨⟨j, γ₁, δ⟩, h⟩, y⟩
    dsimp only at y
    obtain ⟨⟨k, γ₂, β⟩, rfl⟩ := y
    rfl

variable {B : Type u} [Category.{v} B] [Preadditive B]

/-- An object of a fibre of the strict system, read in `B`. -/
abbrev ob {n : ℕ} (x : (strictSystem B).fiber n) : B := x

/-- The `a`-component of a morphism of `tot(A₊)` of the strict system, read in `B`. -/
abbrev sh {X Y : (strictSystem B).Tot} (f : (strictSystem B).TotHom X Y) (n m : ℕ)
    (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : ob (X.obj n) ⟶ ob (Y.obj m) :=
  f n m a

theorem sh_add {X Y : (strictSystem B).Tot} (f f' : (strictSystem B).TotHom X Y) (n m : ℕ)
    (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : sh (f + f') n m a = sh f n m a + sh f' n m a :=
  rfl

/-- The composition law of `tot(A₊)` for the strict system: `(f ≫ g)(a) = Σ f(γ) ≫ g(β)`. -/
theorem strict_comp_apply {X Y Z : (strictSystem B).Tot} (f : (strictSystem B).TotHom X Y)
    (g : (strictSystem B).TotHom Y Z) {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    letI := Fintype.ofFinite (Factorization a)
    sh (f.comp g) n m a = ∑ x : Factorization a, sh f n _ x.1.2.1 ≫ sh g _ m x.1.2.2 := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change 𝟙 (ob (X.obj n)) ≫ 𝟙 (ob (X.obj n)) ≫ sh f n _ x.1.2.1 ≫ sh g _ m x.1.2.2 = _
  rw [Category.id_comp, Category.id_comp]

/-- A morphism of `tot(A₊)` concentrated on the identities `a = Id_{Δ_n}`. -/
def IsDiag {X Y : (strictSystem B).Tot} (f : (strictSystem B).TotHom X Y) : Prop :=
  ∀ (n k : ℕ) (γ : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ), k ≠ n → sh f n k γ = 0

theorem diag_comp {X Y Z : (strictSystem B).Tot} {f : (strictSystem B).TotHom X Y}
    (hf : IsDiag f) (g : (strictSystem B).TotHom Y Z) {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    sh (f.comp g) n m a = sh f n n (𝟙 _) ≫ sh g n m a := by
  let := Fintype.ofFinite (Factorization a)
  rw [strict_comp_apply, Fintype.sum_eq_single (α := Factorization _)
    (⟨⟨⟨n, Nat.lt_succ_of_le (le_of_hom a)⟩, 𝟙 _, a⟩, Category.id_comp _⟩ : Factorization a)]
  · rintro ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩ hne
    by_cases h : k = n
    · subst h
      obtain rfl := hom_self_eq_id γ
      have hβ : β = a := (Category.id_comp β).symm.trans hx
      subst hβ
      exact absurd rfl hne
    · dsimp only
      rw [hf _ _ γ h, zero_comp]

theorem comp_diag {X Y Z : (strictSystem B).Tot} (f : (strictSystem B).TotHom X Y)
    {g : (strictSystem B).TotHom Y Z} (hg : IsDiag g) {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    sh (f.comp g) n m a = sh f n m a ≫ sh g m m (𝟙 _) := by
  let := Fintype.ofFinite (Factorization a)
  rw [strict_comp_apply, Fintype.sum_eq_single (α := Factorization _)
    (⟨⟨⟨m, Nat.lt_succ_self m⟩, a, 𝟙 _⟩, Category.comp_id _⟩ : Factorization a)]
  · rintro ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩ hne
    by_cases h : k = m
    · subst h
      obtain rfl := hom_self_eq_id β
      have hγ : γ = a := (Category.comp_id γ).symm.trans hx
      subst hγ
      exact absurd rfl hne
    · dsimp only
      rw [hg _ _ β (Ne.symm h), comp_zero]

theorem totHomId_isDiag (X : (strictSystem B).Tot) : IsDiag (TotHom.id X) :=
  fun _ _ γ h ↦ SemiSimplicialTotNew.totHomId_apply_of_ne _ X γ (Ne.symm h)

theorem strict_totHomId_self (X : (strictSystem B).Tot) (n : ℕ) :
    sh (TotHom.id X) n n (𝟙 _) = 𝟙 (ob (X.obj n)) := by
  have h := SemiSimplicialTotNew.idComponent_totHomId (strictSystem B) X n
  simp only [TotHom.idComponent, strictSystem] at h
  exact (Category.id_comp _).symm.trans h

theorem strict_id_comp {X Y : (strictSystem B).Tot} (f : (strictSystem B).TotHom X Y) :
    (TotHom.id X).comp f = f := by
  funext n m a
  change sh _ n m a = sh f n m a
  rw [diag_comp (totHomId_isDiag X), strict_totHomId_self]
  exact Category.id_comp _

theorem strict_comp_id {X Y : (strictSystem B).Tot} (f : (strictSystem B).TotHom X Y) :
    f.comp (TotHom.id Y) = f := by
  funext n m a
  change sh _ n m a = sh f n m a
  rw [comp_diag f (totHomId_isDiag Y), strict_totHomId_self]
  exact Category.comp_id _

theorem strict_assoc {W X Y Z : (strictSystem B).Tot} (f : (strictSystem B).TotHom W X)
    (g : (strictSystem B).TotHom X Y) (h : (strictSystem B).TotHom Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  funext n m a
  change sh ((f.comp g).comp h) n m a = sh (f.comp (g.comp h)) n m a
  simp only [strict_comp_apply, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_equiv (factAssoc a) (by simp) ?_
  rintro ⟨⟨⟨k, γ, β⟩, hx⟩, y⟩ _
  dsimp only at y
  obtain ⟨⟨j, γ₁, γ₂⟩, rfl⟩ := y
  rfl

theorem strict_idComponent_comp {X Y Z : (strictSystem B).Tot}
    (f : (strictSystem B).TotHom X Y) (g : (strictSystem B).TotHom Y Z) (n : ℕ) :
    (f.comp g).idComponent n = f.idComponent n ≫ g.idComponent n := by
  let := Fintype.ofFinite (Factorization (𝟙 ⦋n⦌ₛ))
  simp only [TotHom.idComponent]
  change _ ≫ sh _ n n _ = (_ ≫ sh f n n _) ≫ (_ ≫ sh g n n _)
  rw [strict_comp_apply, Fintype.sum_eq_single (α := Factorization _)
    (⟨⟨⟨n, Nat.lt_succ_self n⟩, 𝟙 _, 𝟙 _⟩, Category.comp_id _⟩ : Factorization (𝟙 ⦋n⦌ₛ))
    (fun x hx ↦ absurd (factorization_id_eq x) hx)]
  change 𝟙 (ob (X.obj n)) ≫ sh f n n _ ≫ sh g n n _ =
    (𝟙 (ob (X.obj n)) ≫ sh f n n _) ≫ 𝟙 (ob (Y.obj n)) ≫ sh g n n _
  simp

theorem strict_add_comp {X Y Z : (strictSystem B).Tot} (f f' : (strictSystem B).TotHom X Y)
    (g : (strictSystem B).TotHom Y Z) : (f + f').comp g = f.comp g + f'.comp g := by
  funext n m a
  change sh ((f + f').comp g) n m a = sh (f.comp g) n m a + sh (f'.comp g) n m a
  simp only [strict_comp_apply, sh_add, Preadditive.add_comp, Finset.sum_add_distrib]

theorem strict_comp_add {X Y Z : (strictSystem B).Tot} (f : (strictSystem B).TotHom X Y)
    (g g' : (strictSystem B).TotHom Y Z) : f.comp (g + g') = f.comp g + f.comp g' := by
  funext n m a
  change sh (f.comp (g + g')) n m a = sh (f.comp g) n m a + sh (f.comp g') n m a
  simp only [strict_comp_apply, sh_add, Preadditive.comp_add, Finset.sum_add_distrib]

/-- The indices missed by an order embedding. -/
def missed {p r : ℕ} (f : Fin p ↪o Fin r) : Finset (Fin r) :=
  Finset.univ \ Finset.univ.image f

theorem mem_missed {p r : ℕ} (f : Fin p ↪o Fin r) (j : Fin r) :
    j ∈ missed f ↔ j ∉ Set.range f := by
  simp [missed]

theorem card_missed {p r : ℕ} (f : Fin p ↪o Fin r) : (missed f).card = r - p := by
  rw [missed, ← Finset.compl_eq_univ_sdiff, Finset.card_compl,
    Finset.card_image_of_injective _ f.injective]
  simp

theorem faceSign_eq {p r : ℕ} (f : Fin (p + 1) ↪o Fin (r + 1)) :
    faceSign f = (-1) ^ (∑ j ∈ missed f, (j : ℕ)) :=
  rfl

theorem missed_succAbove {r : ℕ} (t : Fin (r + 1)) : missed (Fin.succAboveOrderEmb t) = {t} := by
  ext j
  rw [mem_missed, Fin.range_succAboveOrderEmb]
  simp

theorem faceSign_succAbove {r : ℕ} (t : Fin (r + 1 + 1)) :
    faceSign (Fin.succAboveOrderEmb t) = (-1) ^ (t : ℕ) := by
  rw [faceSign_eq, missed_succAbove, Finset.sum_singleton]

/-- The lift of `α` through the face missing `t ∉ range α`, as a function. -/
noncomputable def liftFun {p r : ℕ} (α : Fin p ↪o Fin (r + 1)) (t : Fin (r + 1))
    (ht : t ∉ Set.range α) (i : Fin p) : Fin r :=
  (Fin.exists_succAbove_eq (fun h : α i = t ↦ ht ⟨i, h⟩)).choose

theorem succAbove_liftFun {p r : ℕ} (α : Fin p ↪o Fin (r + 1)) (t : Fin (r + 1))
    (ht : t ∉ Set.range α) (i : Fin p) : t.succAbove (liftFun α t ht i) = α i :=
  (Fin.exists_succAbove_eq (fun h : α i = t ↦ ht ⟨i, h⟩)).choose_spec

/-- The lift of `α` through the face missing `t ∉ range α`. -/
noncomputable def liftThrough {p r : ℕ} (α : Fin p ↪o Fin (r + 1)) (t : Fin (r + 1))
    (ht : t ∉ Set.range α) : Fin p ↪o Fin r :=
  OrderEmbedding.ofStrictMono (liftFun α t ht) fun i j hij ↦ by
    rw [← (Fin.strictMono_succAbove t).lt_iff_lt, succAbove_liftFun, succAbove_liftFun]
    exact α.strictMono hij

theorem succAbove_liftThrough {p r : ℕ} (α : Fin p ↪o Fin (r + 1)) (t : Fin (r + 1))
    (ht : t ∉ Set.range α) (i : Fin p) : t.succAbove (liftThrough α t ht i) = α i :=
  succAbove_liftFun α t ht i

/-- The sign of the lift through the face missing `t`, when `α` misses exactly `t ≠ u`. -/
theorem faceSign_liftThrough {p r : ℕ} (α : Fin (p + 1) ↪o Fin (r + 1 + 1)) (t u : Fin (r + 1 + 1))
    (htu : t ≠ u) (hM : missed α = {t, u}) (ht : t ∉ Set.range α) :
    faceSign (liftThrough α t ht) = (-1) ^ (if u < t then (u : ℕ) else (u : ℕ) - 1) := by
  obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq (x := u) (y := t) htu.symm
  have hu : u ∉ Set.range α := by rw [← mem_missed, hM]; simp
  have hmiss : missed (liftThrough α t ht) = {s} := by
    ext j
    rw [mem_missed, Finset.mem_singleton]
    constructor
    · intro hj
      have h1 : t.succAbove j ∉ Set.range α := by
        rintro ⟨i, hi⟩
        exact hj ⟨i, Fin.succAbove_right_injective (by rw [succAbove_liftThrough, hi])⟩
      rw [← mem_missed, hM, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 (Fin.succAbove_ne t j)
      · exact Fin.succAbove_right_injective (h1.trans hs.symm)
    · rintro rfl ⟨i, hi⟩
      exact hu ⟨i, by rw [← succAbove_liftThrough α t ht, hi, hs]⟩
  rw [faceSign_eq, hmiss, Finset.sum_singleton]
  by_cases h : s.castSucc < t
  · rw [Fin.succAbove_of_castSucc_lt _ _ h] at hs
    subst hs
    rw [if_pos h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)] at hs
    subst hs
    rw [if_neg (fun h' ↦ h (lt_trans Fin.castSucc_lt_succ h'))]
    simp

/-- The factorisation of `a : Δ_n → Δ_{n+2}` through the face of `Δ_{n+2}` missing `t`. -/
noncomputable def factOf {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n + 2⦌ₛ) (t : Fin (n + 3))
    (ht : t ∉ Set.range (homEquiv a)) : Factorization a :=
  ⟨⟨⟨n + 1, by omega⟩, homEquiv.symm (liftThrough (homEquiv a) t ht),
    homEquiv.symm (Fin.succAboveOrderEmb t)⟩, by
    apply SemiSimplexCategory.hom_ext
    ext i
    simp [succAbove_liftThrough]⟩

theorem factOf_injective {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n + 2⦌ₛ) {t t' : Fin (n + 3)}
    {ht : t ∉ Set.range (homEquiv a)} {ht' : t' ∉ Set.range (homEquiv a)}
    (h : factOf a t ht = factOf a t' ht') : t = t' := by
  have := congrArg (fun x : Factorization a ↦ missed (homEquiv x.1.2.2)) h
  change missed (Fin.succAboveOrderEmb t) = missed (Fin.succAboveOrderEmb t') at this
  rwa [missed_succAbove, missed_succAbove, Finset.singleton_inj] at this

theorem factOf_surj {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n + 2⦌ₛ) (x : Factorization a)
    (hx1 : (x.1.1 : ℕ) = n + 1) : ∃ t ht, x = factOf a t ht := by
  obtain ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩ := x
  dsimp only at hx1
  subst hx1
  have hcard : (missed (homEquiv β)).card = 1 := by
    rw [card_missed]
    simp
  obtain ⟨t, htβ⟩ := Finset.card_eq_one.1 hcard
  have hmem : ∀ j, j ∉ Set.range (homEquiv β) ↔ j = t := fun j ↦ by
    rw [← mem_missed, htβ, Finset.mem_singleton]
  have hta : t ∉ Set.range (homEquiv a) := by
    rintro ⟨i, hi⟩
    refine (hmem t).2 rfl ⟨homEquiv γ i, ?_⟩
    rw [← hi, ← hx]
    rfl
  refine ⟨t, hta, ?_⟩
  have hβ : β = homEquiv.symm (Fin.succAboveOrderEmb t) := by
    apply SemiSimplexCategory.hom_ext
    rw [Equiv.apply_symm_apply, ← OrderEmbedding.range_inj, Fin.range_succAboveOrderEmb]
    ext j
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h hj ↦ (hmem j).2 hj h, fun h ↦ not_not.1 fun h' ↦ h ((hmem j).1 h')⟩
  subst hβ
  have hγ : γ = homEquiv.symm (liftThrough (homEquiv a) t hta) := by
    apply SemiSimplexCategory.hom_ext
    ext i
    apply congrArg Fin.val
    apply Fin.succAbove_right_injective (p := t)
    have := congrArg (fun f ↦ homEquiv f i) hx
    simp only [homEquiv_comp, Equiv.apply_symm_apply, RelEmbedding.coe_trans,
      Function.comp_apply, Fin.succAboveOrderEmb, OrderEmbedding.coe_ofStrictMono] at this
    rw [Equiv.apply_symm_apply, succAbove_liftThrough]
    exact this
  subst hγ
  rfl

/-- The sign `ε(γ)ε(β)` of a factorisation `a = γ ≫ β` through `Δ_{n+1}`, zero otherwise. -/
noncomputable def signC {n m : ℕ} {a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ} (x : Factorization a) : ℤ :=
  if (x.1.1 : ℕ) = n + 1 then faceSign (homEquiv x.1.2.1) * faceSign (homEquiv x.1.2.2) else 0

theorem signC_factOf {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n + 2⦌ₛ) (t : Fin (n + 3))
    (ht : t ∉ Set.range (homEquiv a)) :
    signC (factOf a t ht) =
      faceSign (liftThrough (homEquiv a) t ht) * faceSign (Fin.succAboveOrderEmb t) := by
  unfold signC
  exact if_pos rfl

/-- The simplicial identity behind `d² = 0`: the two factorisations of a codimension-two injection
through a face carry opposite signs. -/
theorem sum_signC_eq_zero {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n + 2⦌ₛ) :
    letI := Fintype.ofFinite (Factorization a)
    ∑ x : Factorization a, signC x = 0 := by
  let := Fintype.ofFinite (Factorization a)
  have hcard : (missed (homEquiv a)).card = 2 := by
    rw [card_missed]
    simp
  obtain ⟨i, j, hij, hM⟩ := Finset.card_eq_two.1 hcard
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm (by rw [hM, Finset.pair_comm])
      (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hM' : missed (homEquiv a) = {j, i} := by rw [hM, Finset.pair_comm]
  have hi : i ∉ Set.range (homEquiv a) := by rw [← mem_missed, hM]; simp
  have hj : j ∉ Set.range (homEquiv a) := by rw [← mem_missed, hM]; simp
  rw [Fintype.sum_eq_add (factOf a i hi) (factOf a j hj) (fun h ↦ hij (factOf_injective a h))]
  · rw [signC_factOf, signC_factOf, faceSign_liftThrough _ i j hij hM,
      faceSign_liftThrough _ j i hij.symm hM',
      faceSign_succAbove, faceSign_succAbove, if_neg (not_lt.2 hlt.le), if_pos hlt]
    obtain ⟨j', hj'⟩ : ∃ j', (j : ℕ) = j' + 1 :=
      ⟨(j : ℕ) - 1, by have := Fin.lt_def.1 hlt; omega⟩
    rw [hj', Nat.add_sub_cancel]
    ring
  · rintro x ⟨h1, h2⟩
    unfold signC
    split_ifs with hk
    · obtain ⟨t, ht, rfl⟩ := factOf_surj a x hk
      have : t ∈ missed (homEquiv a) := (mem_missed _ _).2 ht
      rw [hM, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
    · rfl

section eStar

variable (K : CochainComplex B ℤ) (q : ℤ)

theorem strict_eStarD_apply {n k : ℕ} (γ : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ) :
    sh ((strictSystem B).eStarD K q) n k γ =
      if k = n then ((-1 : ℤ) ^ n) • K.d (q - n) (q + 1 - k)
      else if h : k = n + 1 then faceSign (homEquiv γ) • (K.XIsoOfEq (by omega)).hom
      else 0 :=
  Category.id_comp _

theorem strict_eStarD_self {n : ℕ} (γ : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) :
    sh ((strictSystem B).eStarD K q) n n γ = ((-1 : ℤ) ^ n) • K.d (q - n) (q + 1 - n) := by
  rw [strict_eStarD_apply, if_pos rfl]

theorem strict_eStarD_succ {n m : ℕ} (γ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (hm : m = n + 1) :
    sh ((strictSystem B).eStarD K q) n m γ =
      faceSign (homEquiv γ) • (K.XIsoOfEq (by omega : q - n = q + 1 - m)).hom := by
  rw [strict_eStarD_apply, if_neg (by omega), dif_pos hm]

theorem strict_eStarD_zero {n m : ℕ} (γ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (h₀ : m ≠ n) (h₁ : m ≠ n + 1) :
    sh ((strictSystem B).eStarD K q) n m γ = 0 := by
  rw [strict_eStarD_apply, if_neg h₀, dif_neg h₁]
  rfl

/-- `d² = 0` for `e^*K` in the strict system. -/
theorem strict_eStarD_comp :
    ((strictSystem B).eStarD K q).comp ((strictSystem B).eStarD K (q + 1)) = 0 := by
  funext n m a
  change sh (((strictSystem B).eStarD K q).comp ((strictSystem B).eStarD K (q + 1))) n m a = 0
  let := Fintype.ofFinite (Factorization a)
  rw [strict_comp_apply]
  obtain rfl | rfl | rfl | hm : m = n ∨ m = n + 1 ∨ m = n + 2 ∨ n + 3 ≤ m := by
    have := le_of_hom a
    omega
  · obtain rfl := hom_self_eq_id a
    rw [Fintype.sum_eq_single (α := Factorization _) _
      (fun x hx ↦ absurd (factorization_id_eq x) hx)]
    dsimp only
    rw [strict_eStarD_self, strict_eStarD_self]
    dsimp only [ob, SimplicialFiberedSystem.eStarObj, strictSystem, Functor.id_obj]
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, HomologicalComplex.d_comp_d, smul_zero,
      smul_zero]
    rfl
  · rw [Fintype.sum_eq_add (α := Factorization a)
      ⟨⟨⟨n, by omega⟩, 𝟙 _, a⟩, Category.id_comp _⟩
      ⟨⟨⟨n + 1, by omega⟩, a, 𝟙 _⟩, Category.comp_id _⟩
      (fun h ↦ by simpa using congrArg (fun x : Factorization a ↦ (x.1.1 : ℕ)) h)]
    · dsimp only
      rw [strict_eStarD_self, strict_eStarD_succ _ _ _ rfl, strict_eStarD_succ _ _ _ rfl,
        strict_eStarD_self]
      dsimp only [ob, SimplicialFiberedSystem.eStarObj, strictSystem, Functor.id_obj]
      simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
        HomologicalComplex.d_comp_XIsoOfEq_hom, HomologicalComplex.XIsoOfEq_hom_comp_d]
      have key : ∀ (c₁ c₂ : ℤ) (f : K.X (q - n) ⟶ K.X (q + 1 + 1 - ((n + 1 : ℕ) : ℤ))),
          c₁ + c₂ = 0 → c₁ • f + c₂ • f = 0 := fun c₁ c₂ f h ↦ by rw [← add_smul, h, zero_smul]
      exact key _ _ _ (by ring)
    · rintro ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩ ⟨h1, h2⟩
      dsimp only
      by_cases hkn : k = n
      · subst hkn
        obtain rfl := hom_self_eq_id γ
        have hβ : β = a := (Category.id_comp β).symm.trans hx
        subst hβ
        exact absurd rfl h1
      by_cases hkn' : k = n + 1
      · subst hkn'
        obtain rfl := hom_self_eq_id β
        have hγ : γ = a := (Category.comp_id γ).symm.trans hx
        subst hγ
        exact absurd rfl h2
      rw [strict_eStarD_zero _ _ _ hkn hkn', zero_comp]
  · have hT : ∀ x : Factorization a,
        sh ((strictSystem B).eStarD K q) n _ x.1.2.1 ≫
          sh ((strictSystem B).eStarD K (q + 1)) _ (n + 2) x.1.2.2 =
        signC x •
          (K.XIsoOfEq (by push_cast; ring : q - n = q + 1 + 1 - ((n + 2 : ℕ) : ℤ))).hom := by
      rintro ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩
      unfold signC
      dsimp only
      by_cases hk1 : k = n + 1
      · subst hk1
        rw [if_pos rfl, strict_eStarD_succ _ _ _ rfl, strict_eStarD_succ _ _ _ rfl]
        dsimp only [ob, SimplicialFiberedSystem.eStarObj, strictSystem, Functor.id_obj]
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
          HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]
      · rw [if_neg hk1, zero_smul]
        by_cases hkn : k = n
        · subst hkn
          rw [strict_eStarD_zero _ _ β (by simp) (by simp), comp_zero]
          try rfl
        · rw [strict_eStarD_zero _ _ γ hkn hk1, zero_comp]
          try rfl
    rw [Finset.sum_congr rfl fun x _ ↦ hT x]
    have key : ∀ f : K.X (q - n) ⟶ K.X (q + 1 + 1 - ((n + 2 : ℕ) : ℤ)),
        ∑ x : Factorization a, signC x • f = 0 := fun f ↦ by
      rw [← Finset.sum_smul, sum_signC_eq_zero, zero_smul]
    exact key _
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    obtain ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩ := x
    have hnk : n ≤ k := le_of_hom γ
    have hkv : ((⟨k, hk⟩ : Fin (m + 1)) : ℕ) = k := rfl
    dsimp only
    by_cases h1 : k = n
    · rw [strict_eStarD_zero _ _ β (by omega) (by omega), comp_zero]
      try rfl
    by_cases h2 : k = n + 1
    · rw [strict_eStarD_zero _ _ β (by omega) (by omega), comp_zero]
      try rfl
    · rw [strict_eStarD_zero _ _ γ h1 h2, zero_comp]
      try rfl

theorem strict_eStarMap_apply {L : CochainComplex B ℤ} (φ : K ⟶ L) {n k : ℕ}
    (γ : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ) :
    sh ((strictSystem B).eStarMap φ q) n k γ =
      if h : k = n then φ.f (q - n) ≫ (L.XIsoOfEq (by omega)).hom else 0 :=
  Category.id_comp _

theorem strict_eStarMap_isDiag {L : CochainComplex B ℤ} (φ : K ⟶ L) :
    IsDiag ((strictSystem B).eStarMap φ q) := fun _ _ γ h ↦ by
  rw [strict_eStarMap_apply, dif_neg h]
  try rfl

theorem strict_eStarMap_self {L : CochainComplex B ℤ} (φ : K ⟶ L) (n : ℕ) :
    sh ((strictSystem B).eStarMap φ q) n n (𝟙 _) = φ.f (q - n) := by
  rw [strict_eStarMap_apply, dif_pos rfl]
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  try rfl

theorem f_comp_XIsoOfEq {L : CochainComplex B ℤ} (φ : K ⟶ L) {p p' : ℤ} (h : p = p') :
    φ.f p ≫ (L.XIsoOfEq h).hom = (K.XIsoOfEq h).hom ≫ φ.f p' := by
  subst h
  simp

/-- `e^*φ` commutes with the differentials in the strict system. -/
theorem strict_eStarMap_comm {L : CochainComplex B ℤ} (φ : K ⟶ L) :
    ((strictSystem B).eStarMap φ q).comp ((strictSystem B).eStarD L q) =
      ((strictSystem B).eStarD K q).comp ((strictSystem B).eStarMap φ (q + 1)) := by
  funext n m a
  change sh (((strictSystem B).eStarMap φ q).comp ((strictSystem B).eStarD L q)) n m a =
    sh (((strictSystem B).eStarD K q).comp ((strictSystem B).eStarMap φ (q + 1))) n m a
  rw [diag_comp (strict_eStarMap_isDiag K q φ), comp_diag _ (strict_eStarMap_isDiag K (q + 1) φ),
    strict_eStarMap_self, strict_eStarMap_self]
  obtain rfl | rfl | hm : m = n ∨ m = n + 1 ∨ n + 2 ≤ m := by
    have := le_of_hom a
    omega
  · rw [strict_eStarD_self, strict_eStarD_self]
    dsimp only [ob, SimplicialFiberedSystem.eStarObj, strictSystem, Functor.id_obj]
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, φ.comm]
  · rw [strict_eStarD_succ _ _ _ rfl, strict_eStarD_succ _ _ _ rfl]
    dsimp only [ob, SimplicialFiberedSystem.eStarObj, strictSystem, Functor.id_obj]
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, f_comp_XIsoOfEq]
  · rw [strict_eStarD_zero _ _ _ (by omega) (by omega),
      strict_eStarD_zero _ _ _ (by omega) (by omega)]
    exact comp_zero.trans zero_comp.symm

end eStar

/-- The strict system satisfies every identity of BBD 3.2.7–3.2.10 recorded in `IsCoherent`. -/
theorem strict_isCoherent : (strictSystem B).IsCoherent where
  id_comp := strict_id_comp
  comp_id := strict_comp_id
  assoc := strict_assoc
  idComponent_id := SemiSimplicialTotNew.idComponent_totHomId _
  idComponent_comp := strict_idComponent_comp
  add_comp := strict_add_comp
  comp_add := strict_comp_add
  eStarD_comp := strict_eStarD_comp
  eStarMap_comm := fun φ q ↦ strict_eStarMap_comm _ q φ

/-- The system of BBD 3.2.6 attached to the constant augmented semi-simplicial object over a point
(`X_n = X_{-1} = pt`, every face map the identity: the Čech nerve of the identity covering), with
sheaves of abelian groups: every fibre `A(n)` is `ModuleCat ℤ`, every `p(a)^*`, `p(e_n)^*`,
`p(e_n)_#` is the identity functor and every comparison isomorphism the identity. -/
def strictAbSystem : SimplicialFiberedSystem (ModuleCat.{0} ℤ) :=
  strictSystem _

/-- The strict system over abelian groups satisfies the identities of BBD 3.2.7–3.2.10: its
`tot(A₊)` is a preadditive category and `e^*` sends complexes to complexes. -/
theorem strictAbSystem_isCoherent : strictAbSystem.IsCoherent :=
  strict_isCoherent

/-- The object `e^*ℤ = (p(e_n)^*ℤ)_{n ≥ 0}` of `tot(A₊)` for the strict system over abelian
groups: the constant sheaf `ℤ` in every row. -/
def strictAbTot : strictAbSystem.Tot :=
  ⟨fun n ↦ (strictAbSystem.pullBase n).obj (ModuleCat.of ℤ ℤ)⟩

end RT.Witnesses.Algebra.Homology.DerivedCategory.SemiSimplicialTot

namespace RT.Witnesses.Algebra.Homology.DerivedCategory.SemiSimplicialTot.GeneralCoherence

variable {B : Type u} [Category.{v} B] [Preadditive B] (S : SimplicialFiberedSystem B)

/-- Associativity summand: the two ways of moving `f(γ₁)` past `p(γ₂)^*` and `p(β)^*` agree,
by the associativity coherence and the naturality of `p(γ₂ ≫ β)^* ≅ p(γ₂)^* ⋙ p(β)^*`. -/
theorem assoc_summand {n j k m : ℕ} (γ₁ : ⦋n⦌ₛ ⟶ ⦋j⦌ₛ) (γ₂ : ⦋j⦌ₛ ⟶ ⦋k⦌ₛ) (β : ⦋k⦌ₛ ⟶ ⦋m⦌ₛ)
    {a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ} (h₁ : (γ₁ ≫ γ₂) ≫ β = a) (h₂ : γ₁ ≫ γ₂ ≫ β = a) (X : S.fiber n)
    {Y : S.fiber j} {Z : S.fiber m} (u : (S.pull γ₁).obj X ⟶ Y)
    (r : (S.pull β).obj ((S.pull γ₂).obj Y) ⟶ Z)
    (e : (S.pull (γ₁ ≫ γ₂)).obj X = (S.pull (γ₁ ≫ γ₂)).obj X)
    (e' : (S.pull (γ₂ ≫ β)).obj Y = (S.pull (γ₂ ≫ β)).obj Y) :
    eqToHom (congrArg (fun t ↦ (S.pull t).obj X) h₁).symm ≫ (S.pullComp (γ₁ ≫ γ₂) β).hom.app X ≫
        (S.pull β).map (eqToHom e) ≫ (S.pull β).map ((S.pullComp γ₁ γ₂).hom.app X) ≫
          (S.pull β).map ((S.pull γ₂).map u) ≫ r =
      eqToHom (congrArg (fun t ↦ (S.pull t).obj X) h₂).symm ≫ (S.pullComp γ₁ (γ₂ ≫ β)).hom.app X ≫
        (S.pull (γ₂ ≫ β)).map u ≫ eqToHom e' ≫ (S.pullComp γ₂ β).hom.app Y ≫ r := by
  simp only [eqToHom_refl, Category.id_comp]
  erw [(S.pull β).map_id, Category.id_comp]
  have hn : (S.pull (γ₂ ≫ β)).map u ≫ (S.pullComp γ₂ β).hom.app Y =
      (S.pullComp γ₂ β).hom.app _ ≫ (S.pull β).map ((S.pull γ₂).map u) :=
    (S.pullComp γ₂ β).hom.naturality u
  subst h₂
  rw [reassoc_of% (S.pullComp_assoc γ₁ γ₂ β X), reassoc_of% hn]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Summand for arrows lifted from `B` through `p(a)^*p(e_n)^* ≅ p(e_m)^*`: the factorisation
`γ ≫ β = a` contributes `p(e_m)^*` of the composite, by `pullBaseComp_comp` and naturality. -/
theorem lift_summand {n k m : ℕ} (γ : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ) (β : ⦋k⦌ₛ ⟶ ⦋m⦌ₛ) {a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ}
    (h : γ ≫ β = a) {P Q R : B} (u : P ⟶ Q) (w : Q ⟶ R) :
    eqToHom (congrArg (fun t ↦ (S.pull t).obj ((S.pullBase n).obj P)) h).symm ≫
        (S.pullComp γ β).hom.app ((S.pullBase n).obj P) ≫
        (S.pull β).map ((S.pullBaseComp γ).hom.app P ≫ (S.pullBase k).map u) ≫
          (S.pullBaseComp β).hom.app Q ≫ (S.pullBase m).map w =
      (S.pullBaseComp a).hom.app P ≫ (S.pullBase m).map (u ≫ w) := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Functor.map_comp, Category.assoc]
  erw [(S.pullBaseComp β).hom.naturality_assoc u]
  rw [S.pullBaseComp_comp γ β P, Functor.map_comp]
  simp only [Category.assoc]

theorem totHomId_self (X : S.Tot) (n : ℕ) : TotHom.id X n n (𝟙 _) = (S.pullId n).hom.app _ := by
  simp [TotHom.id]

theorem id_comp' {X Y : S.Tot} (f : S.TotHom X Y) : (TotHom.id X).comp f = f := by
  funext n m a
  let := Fintype.ofFinite (Factorization a)
  simp only [TotHom.comp]
  rw [Fintype.sum_eq_single (α := Factorization _)
    (⟨⟨⟨n, Nat.lt_succ_of_le (le_of_hom a)⟩, 𝟙 _, a⟩, Category.id_comp _⟩ : Factorization a)]
  · dsimp only
    rw [totHomId_self, reassoc_of% (S.pullComp_id_left a (X.obj n)), eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  · rintro ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩ hne
    dsimp only
    by_cases h : k = n
    · subst h
      obtain rfl := hom_self_eq_id γ
      have hβ : β = a := (Category.id_comp β).symm.trans hx
      subst hβ
      exact absurd rfl hne
    · rw [SemiSimplicialTotNew.totHomId_apply_of_ne _ _ _ (Ne.symm h), Functor.map_zero,
        zero_comp, comp_zero, comp_zero]

theorem comp_id' {X Y : S.Tot} (f : S.TotHom X Y) : f.comp (TotHom.id Y) = f := by
  funext n m a
  let := Fintype.ofFinite (Factorization a)
  simp only [TotHom.comp]
  rw [Fintype.sum_eq_single (α := Factorization _)
    (⟨⟨⟨m, Nat.lt_succ_self m⟩, a, 𝟙 _⟩, Category.comp_id _⟩ : Factorization a)]
  · dsimp only
    rw [totHomId_self]
    erw [(S.pullId m).hom.naturality (f n m a)]
    rw [reassoc_of% (S.pullComp_id_right a (X.obj n)), eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rfl
  · rintro ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩ hne
    dsimp only
    by_cases h : k = m
    · subst h
      obtain rfl := hom_self_eq_id β
      have hγ : γ = a := (Category.comp_id γ).symm.trans hx
      subst hγ
      exact absurd rfl hne
    · rw [SemiSimplicialTotNew.totHomId_apply_of_ne _ _ _ h, comp_zero, comp_zero, comp_zero]

theorem assoc' {W X Y Z : S.Tot} (f : S.TotHom W X) (g : S.TotHom X Y) (h : S.TotHom Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  funext n m a
  simp only [TotHom.comp, Functor.map_sum, Functor.map_comp, Preadditive.sum_comp,
    Preadditive.comp_sum, Category.assoc]
  simp only [Finset.sum_sigma']
  refine Finset.sum_equiv (factAssoc a) (by simp) ?_
  rintro ⟨⟨⟨k, γ, β⟩, hx⟩, y⟩ _
  dsimp only at y
  obtain ⟨⟨j, γ₁, γ₂⟩, rfl⟩ := y
  dsimp only [factAssoc, Equiv.coe_fn_mk] at hx ⊢
  exact assoc_summand S γ₁ γ₂ β hx ((Category.assoc _ _ _).symm.trans hx) _ _ _ _ _

theorem idComponent_comp' {X Y Z : S.Tot} (f : S.TotHom X Y) (g : S.TotHom Y Z) (n : ℕ) :
    (f.comp g).idComponent n = f.idComponent n ≫ g.idComponent n := by
  let := Fintype.ofFinite (Factorization (𝟙 ⦋n⦌ₛ))
  simp only [TotHom.idComponent, TotHom.comp]
  rw [Fintype.sum_eq_single (α := Factorization _)
    (⟨⟨⟨n, Nat.lt_succ_self n⟩, 𝟙 _, 𝟙 _⟩, Category.comp_id _⟩ : Factorization (𝟙 ⦋n⦌ₛ))
    (fun x hx ↦ absurd (factorization_id_eq x) hx)]
  dsimp only
  have hnat : (S.pull (𝟙 _)).map (f n n (𝟙 _)) =
      (S.pullId n).hom.app _ ≫ f n n (𝟙 _) ≫ (S.pullId n).inv.app _ := by
    rw [← Category.assoc]
    erw [← (S.pullId n).hom.naturality (f n n (𝟙 _))]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [hnat]
  simp only [Category.assoc]
  erw [reassoc_of% (S.pullComp_id_right (𝟙 ⦋n⦌ₛ) (X.obj n))]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem add_comp' {X Y Z : S.Tot} (f f' : S.TotHom X Y) (g : S.TotHom Y Z) :
    (f + f').comp g = f.comp g + f'.comp g := by
  funext n m a
  simp only [TotHom.comp, Pi.add_apply, Functor.map_add, Preadditive.add_comp,
    Preadditive.comp_add, Finset.sum_add_distrib]

theorem comp_add' {X Y Z : S.Tot} (f : S.TotHom X Y) (g g' : S.TotHom Y Z) :
    f.comp (g + g') = f.comp g + f.comp g' := by
  funext n m a
  simp only [TotHom.comp, Pi.add_apply, Preadditive.comp_add, Finset.sum_add_distrib]

variable (K : CochainComplex B ℤ) (q : ℤ)

theorem eStarD_eq {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    S.eStarD K q n m a = (S.pullBaseComp a).hom.app _ ≫
      (S.pullBase m).map (sh ((strictSystem B).eStarD K q) n m a :
        K.X (q - n) ⟶ K.X (q + 1 - m)) := by
  rw [strict_eStarD_apply]
  unfold SimplicialFiberedSystem.eStarD
  by_cases h1 : m = n
  · subst h1
    exact congrArg (_ ≫ ·) ((if_pos rfl).trans
      ((Functor.map_zsmul _).symm.trans (congrArg (S.pullBase _).map (by rw [if_pos rfl]))))
  by_cases h2 : m = n + 1
  · subst h2
    exact congrArg (_ ≫ ·) ((if_neg h1).trans ((dif_pos rfl).trans
      ((Functor.map_zsmul _).symm.trans
        (congrArg (S.pullBase _).map (by rw [if_neg h1, dif_pos rfl])))))
  · exact congrArg (_ ≫ ·) ((if_neg h1).trans ((dif_neg h2).trans
      ((Functor.map_zero _ _ _).symm.trans
        (congrArg (S.pullBase _).map (by rw [if_neg h1, dif_neg h2])))))

theorem eStarMap_eq {L : CochainComplex B ℤ} (φ : K ⟶ L) {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    S.eStarMap φ q n m a = (S.pullBaseComp a).hom.app _ ≫
      (S.pullBase m).map (sh ((strictSystem B).eStarMap φ q) n m a :
        K.X (q - n) ⟶ L.X (q - m)) := by
  rw [strict_eStarMap_apply]
  unfold SimplicialFiberedSystem.eStarMap
  by_cases h : m = n
  · subst h
    exact congrArg (_ ≫ ·) ((dif_pos rfl).trans
      (congrArg (S.pullBase _).map (by rw [dif_pos rfl])))
  · exact congrArg (_ ≫ ·) ((dif_neg h).trans
      ((Functor.map_zero _ _ _).symm.trans (congrArg (S.pullBase _).map (by rw [dif_neg h]))))

theorem eStarD_comp' : (S.eStarD K q).comp (S.eStarD K (q + 1)) = 0 := by
  funext n m a
  let := Fintype.ofFinite (Factorization a)
  have h0 := congrFun (congrFun (congrFun (strict_eStarD_comp (B := B) K q) n) m) a
  change sh _ n m a = 0 at h0
  rw [strict_comp_apply] at h0
  calc _ = (S.pullBaseComp a).hom.app _ ≫ (S.pullBase m).map
        (∑ x : Factorization a, sh ((strictSystem B).eStarD K q) n _ x.1.2.1 ≫
          sh ((strictSystem B).eStarD K (q + 1)) _ m x.1.2.2 :
          K.X (q - n) ⟶ K.X (q + 1 + 1 - m)) := by
        simp only [TotHom.comp, Functor.map_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [eStarD_eq, eStarD_eq]
        exact lift_summand S _ _ x.2 _ _
    _ = 0 := (congrArg (fun t ↦ _ ≫ (S.pullBase m).map t) h0).trans
        ((congrArg (_ ≫ ·) (Functor.map_zero _ _ _)).trans comp_zero)

theorem eStarMap_comm' {L : CochainComplex B ℤ} (φ : K ⟶ L) :
    (S.eStarMap φ q).comp (S.eStarD L q) = (S.eStarD K q).comp (S.eStarMap φ (q + 1)) := by
  funext n m a
  let := Fintype.ofFinite (Factorization a)
  have h0 := congrFun (congrFun (congrFun (strict_eStarMap_comm (B := B) K q φ) n) m) a
  change sh _ n m a = sh _ n m a at h0
  rw [strict_comp_apply, strict_comp_apply] at h0
  calc _ = (S.pullBaseComp a).hom.app _ ≫ (S.pullBase m).map
        (∑ x : Factorization a, sh ((strictSystem B).eStarMap φ q) n _ x.1.2.1 ≫
          sh ((strictSystem B).eStarD L q) _ m x.1.2.2 :
          K.X (q - n) ⟶ L.X (q + 1 - m)) := by
        simp only [TotHom.comp, Functor.map_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [eStarMap_eq, eStarD_eq]
        exact lift_summand S _ _ x.2 _ _
    _ = (S.pullBaseComp a).hom.app _ ≫ (S.pullBase m).map
        (∑ x : Factorization a, sh ((strictSystem B).eStarD K q) n _ x.1.2.1 ≫
          sh ((strictSystem B).eStarMap φ (q + 1)) _ m x.1.2.2 :
          K.X (q - n) ⟶ L.X (q + 1 - m)) :=
        congrArg (fun t ↦ _ ≫ (S.pullBase m).map t) h0
    _ = _ := by
        simp only [TotHom.comp, Functor.map_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [eStarD_eq, eStarMap_eq]
        exact (lift_summand S _ _ x.2 _ _).symm

/-- Every system satisfies the identities of BBD 3.2.7–3.2.10 recorded in `IsCoherent`: they
follow from the coherence fields of `SimplicialFiberedSystem`.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
theorem isCoherent : S.IsCoherent where
  id_comp := id_comp' S
  comp_id := comp_id' S
  assoc := assoc' S
  idComponent_id := SemiSimplicialTotNew.idComponent_totHomId S
  idComponent_comp := idComponent_comp' S
  add_comp := add_comp' S
  comp_add := comp_add' S
  eStarD_comp := eStarD_comp' S
  eStarMap_comm := fun φ q ↦ eStarMap_comm' S _ q φ

end RT.Witnesses.Algebra.Homology.DerivedCategory.SemiSimplicialTot.GeneralCoherence

namespace RT.Witnesses.Algebra.Homology.DerivedCategory.SemiSimplicialTot.CechModel

section Cech

variable {B : Type u} [Category.{v} B] [Preadditive B]

/-- A category of `I`-indexed families in a preadditive category is preadditive, componentwise. -/
instance piPreadditive (I : Type) : Preadditive (I → B) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ _ _ _ := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := by funext i; exact Preadditive.comp_add _ _ _ _ _ _

/-- The inverse image along `a : Δ_n → Δ_m` for the Čech nerve `X_n = U^{n+1}`, `U = Fin 2`:
sheaves on `U^{n+1}` (families over `Fin (n + 1) → Fin 2`) reindexed along `x ↦ x ∘ a`. -/
def cechPull {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    ((Fin (n + 1) → Fin 2) → B) ⥤ ((Fin (m + 1) → Fin 2) → B) where
  obj F x := F (x ∘ homEquiv a)
  map φ x := φ (x ∘ homEquiv a)

/-- The inverse image `p(e_n)^*` along `U^{n+1} → pt`: the constant family. -/
def cechConst (n : ℕ) : B ⥤ ((Fin (n + 1) → Fin 2) → B) where
  obj b _ := b
  map f _ := f

variable [HasFiniteProducts B]

/-- The direct image `p(e_n)_#` along `U^{n+1} → pt`: the product of the family. -/
noncomputable def cechProd (n : ℕ) : ((Fin (n + 1) → Fin 2) → B) ⥤ B where
  obj F := ∏ᶜ F
  map φ := Limits.Pi.map φ

/-- `p(e_n)^* ⊣ p(e_n)_#`: the constant family is left adjoint to the product. -/
noncomputable def cechAdj (n : ℕ) : cechConst (B := B) n ⊣ cechProd n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun b F ↦
        { toFun := fun φ ↦ Pi.lift φ
          invFun := fun ψ x ↦ ψ ≫ Pi.π F x
          left_inv := fun φ ↦ by funext x; exact Pi.lift_π _ _
          right_inv := fun ψ ↦ Pi.hom_ext _ _ fun x ↦ Pi.lift_π _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ by funext x; exact Category.assoc _ _ _
      homEquiv_naturality_right := fun _ _ ↦ Pi.hom_ext _ _ fun x ↦ by
        erw [Pi.lift_π, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc]
        rfl }

/-- The system of BBD 3.2.6 of the Čech nerve of the covering `U = Fin 2 → pt` (two copies of a
point): `A(n)` is the category of `B`-valued sheaves on `U^{n+1}`, i.e. families over
`Fin (n + 1) → Fin 2`; `p(a)^*` reindexes along `x ↦ x ∘ a`; `p(e_n)^*` is the constant family and
`p(e_n)_#` the product. The inverse images are not identities (`U^{n+1} ≠ U^{m+1}` for `n ≠ m`). -/
noncomputable def cechSystem : SimplicialFiberedSystem B where
  fiber n := (Fin (n + 1) → Fin 2) → B
  pull a := cechPull a
  pull_additive _ := ⟨rfl⟩
  pullComp _ _ := by with_unfolding_all exact Iso.refl _
  pullId _ := Iso.refl _
  pullComp_assoc _ _ _ _ := by
    funext x
    simp [cechPull]
    rfl
  pullComp_id_left _ _ := by
    funext x
    simp [cechPull]
    rfl
  pullComp_id_right _ _ := by
    funext x
    simp [cechPull]
    rfl
  pullBase n := cechConst n
  pullBase_additive _ := ⟨rfl⟩
  pushBase n := cechProd n
  adj n := cechAdj n
  pullBaseComp _ := Iso.refl _
  pullBaseComp_comp _ _ _ := by
    funext x
    simp [cechPull, cechConst]
  pullBaseComp_id _ _ := by
    funext x
    simp [cechPull, cechConst]

end Cech

/-- The Čech system over abelian groups. -/
noncomputable def cechAbSystem : SimplicialFiberedSystem (ModuleCat.{0} ℤ) :=
  cechSystem

/-- The Čech system over abelian groups satisfies the identities of `IsCoherent`. -/
theorem cechAbSystem_isCoherent : cechAbSystem.IsCoherent :=
  GeneralCoherence.isCoherent _

/-- The object `e^*ℤ` of `tot(A₊)` for the Čech system: the constant family `ℤ` on each
`U^{n+1}`. -/
noncomputable def cechAbTot : cechAbSystem.Tot :=
  ⟨fun n ↦ (cechAbSystem.pullBase n).obj (ModuleCat.of ℤ ℤ)⟩

/-- The row-`1` component of `cechAbTot` is a family over `U^2 = Fin 2 → Fin 2`: the fibres of
the Čech system are not those of the identity system. -/
theorem cechAbTot_obj_one : cechAbTot.obj 1 = fun _ : Fin 2 → Fin 2 ↦ ModuleCat.of ℤ ℤ :=
  rfl

end RT.Witnesses.Algebra.Homology.DerivedCategory.SemiSimplicialTot.CechModel
