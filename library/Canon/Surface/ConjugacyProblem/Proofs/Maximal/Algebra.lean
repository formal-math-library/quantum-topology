/-
From the relations of pairs of pants to the standard relation of a closed surface.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Setting
import Canon.Surface.ConjugacyProblem.Proofs.ResidualFinite
import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.Fintype.Pi

/-!
# The group of a surface glued from pairs of pants

The regions off a pants decomposition give the fundamental group an element `x k` for each of
their sides `k`, three with product one in each region, and an element `τ k` for the passage
across, which carries the element of the opposite side to the inverse of the one of `k`.  Along a
tree of regions the passages become trivial and one relation is left; moving its letters in pairs
to commutators gives a homomorphism from the surface group onto the group under which the sides
have short preimages.  Surface groups being residually finite, such a homomorphism of a surface
group to itself is an automorphism.

## Main definitions

* `NormalSurfaces.Conjugacy.IsShortProd s n x`: `x` is a product of at most `n` elements of `s`
  or their inverses.
* `NormalSurfaces.Conjugacy.PantsRelations`: the relations of the regions.

## Main results

* `NormalSurfaces.Conjugacy.PantsRelations.exists_surjective`: the homomorphism.
* `NormalSurfaces.Conjugacy.surfaceGroup_bijective_of_surjective`: surface groups are Hopfian.

This file contains lemmas and auxiliary definitions only.
-/

open scoped commutatorElement
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {H : Type*} [Group H]

/-- The element is a product of at most `n` factors from the set and the inverses of its
members. -/
def IsShortProd (s : Set H) (n : ℕ) (x : H) : Prop :=
  ∃ l : List H, l.length ≤ n ∧ (∀ y ∈ l, y ∈ s ∨ y⁻¹ ∈ s) ∧ l.prod = x

namespace IsShortProd

variable {s t : Set H} {M N : ℕ} {x y : H}

theorem of_mem (h : x ∈ s) : IsShortProd s 1 x :=
  ⟨[x], le_rfl, by simp [h], by simp⟩

theorem one (s : Set H) (n : ℕ) : IsShortProd s n 1 :=
  ⟨[], Nat.zero_le n, by simp, rfl⟩

theorem mono (h : IsShortProd s M x) (hMN : M ≤ N) : IsShortProd s N x :=
  h.imp fun _ hl => ⟨hl.1.trans hMN, hl.2⟩

theorem subset (h : IsShortProd s M x) (hst : s ⊆ t) : IsShortProd t M x :=
  h.imp fun _ hl => ⟨hl.1, fun y hy => (hl.2.1 y hy).imp (@hst _) (@hst _), hl.2.2⟩

theorem mul (hx : IsShortProd s M x) (hy : IsShortProd s N y) :
    IsShortProd s (M + N) (x * y) := by
  obtain ⟨u, hu, hus, rfl⟩ := hx
  obtain ⟨v, hv, hvs, rfl⟩ := hy
  exact ⟨u ++ v, by rw [List.length_append]; omega,
    fun z hz => (List.mem_append.1 hz).elim (hus z) (hvs z), List.prod_append⟩

theorem inv (hx : IsShortProd s M x) : IsShortProd s M x⁻¹ := by
  obtain ⟨u, hu, hus, rfl⟩ := hx
  refine ⟨(u.map (·⁻¹)).reverse, by simpa, fun z hz => ?_, (u.prod_inv_reverse).symm⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
  simpa [or_comm] using hus w hw

theorem trans (hx : IsShortProd s M x) (h : ∀ y ∈ s, IsShortProd t N y) :
    IsShortProd t (M * N) x := by
  obtain ⟨u, hu, hus, rfl⟩ := hx
  refine mono ?_ (Nat.mul_le_mul_right N hu)
  clear hu
  induction u with
  | nil => exact one t _
  | cons a u ih =>
    have ha : IsShortProd t N a := (hus a (List.mem_cons_self ..)).elim (h a) fun hi => by
      simpa using (h _ hi).inv
    rw [List.prod_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact ha.mul (ih fun y hy => hus y (List.mem_cons_of_mem _ hy))

end IsShortProd

/-- The members of a list of pairs. -/
def pairEntries (L : List (H × H)) : Set H :=
  {y | ∃ p ∈ L, y = p.1 ∨ y = p.2}

/-- A product in which the letters are paired, each carried by an element to the inverse of its
mate, is a product of as many commutators of short products as there are pairs. -/
theorem exists_commutators {K : Type*} (σ : K → K) (hσ : Function.Involutive σ)
    (hne : ∀ k, σ k ≠ k) (l : List K) (hl : l.Nodup) (hcl : ∀ k ∈ l, σ k ∈ l) (x τ : K → H)
    (hx : ∀ k ∈ l, τ k * x (σ k) * (τ k)⁻¹ = (x k)⁻¹) (hτ : ∀ k ∈ l, τ (σ k) = (τ k)⁻¹) :
    ∃ L : List (H × H), 2 * L.length = l.length ∧
      (L.map fun p => ⁅p.1, p.2⁆).prod = (l.map x).prod ∧
      ∀ k ∈ l, IsShortProd (pairEntries L) (6 * L.length) (x k) ∧
        IsShortProd (pairEntries L) (6 * L.length) (τ k) := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l x τ with
  | _ n ih =>
    subst hlen
    rcases l with _ | ⟨C, rest⟩
    · exact ⟨[], rfl, rfl, by simp⟩
    have hCr : σ C ∈ rest := by
      simpa [hne C] using hcl C (List.mem_cons_self ..)
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem hCr
    have hnd := List.nodup_cons.1 hl
    have hmid := List.nodup_middle.1 hnd.2
    rw [List.nodup_cons] at hmid
    have hPQ : ∀ {k}, k ∈ P ++ Q → k ≠ C ∧ k ≠ σ C ∧ k ∈ C :: (P ++ σ C :: Q) := by
      intro k hk
      refine ⟨?_, fun h => hmid.1 (h ▸ hk), by simp at hk ⊢; tauto⟩
      rintro rfl
      exact hnd.1 (by simp at hk ⊢; tauto)
    have hcl' : ∀ k ∈ P ++ Q, σ k ∈ P ++ Q := fun k hk => by
      obtain ⟨hkC, hkC', hkl⟩ := hPQ hk
      have h := hcl k hkl
      simp only [List.mem_cons, List.mem_append] at h ⊢
      rcases h with h | h | h | h
      · exact absurd (hσ.injective (h.trans (hσ C).symm)) hkC'
      · exact .inl h
      · exact absurd (hσ.injective h) hkC
      · exact .inr h
    set a := x C
    set t := (τ C)⁻¹
    have hC := hx C (List.mem_cons_self ..)
    have hxC' : x (σ C) = t * a⁻¹ * t⁻¹ := by
      simp only [a, t, ← hC]
      group
    classical
    let g : K → H := fun k => if k ∈ P then (x (σ C))⁻¹ else 1
    obtain ⟨L, hL, hprod, hsh⟩ := ih (P ++ Q).length (by simp) (P ++ Q) hmid.2 hcl'
      (fun k => g k * x k * (g k)⁻¹) (fun k => g k * τ k * (g (σ k))⁻¹)
      (fun k hk => by
        have h := hx k (hPQ hk).2.2
        calc g k * τ k * (g (σ k))⁻¹ * (g (σ k) * x (σ k) * (g (σ k))⁻¹) *
            (g k * τ k * (g (σ k))⁻¹)⁻¹ = g k * (τ k * x (σ k) * (τ k)⁻¹) * (g k)⁻¹ := by group
          _ = (g k * x k * (g k)⁻¹)⁻¹ := by rw [h]; group)
      (fun k hk => by
        rw [hσ k, hτ k (hPQ hk).2.2]
        group) rfl
    refine ⟨(a, t) :: L, by simp only [List.length_cons, List.length_append] at hL ⊢; omega,
      ?_, ?_⟩
    · have hP : P.map (fun k => g k * x k * (g k)⁻¹) =
          (P.map x).map (MulAut.conj (x (σ C))⁻¹) := by
        rw [List.map_map]
        exact List.map_congr_left fun k hk => by simp [g, hk]
      have hQ : Q.map (fun k => g k * x k * (g k)⁻¹) = Q.map x :=
        List.map_congr_left fun k hk => by
          have : k ∉ P := fun hkP =>
            (List.nodup_append.1 hmid.2).2.2 k hkP k hk rfl
          simp [g, this]
      simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
        hprod, hP, hQ]
      rw [← map_list_prod, MulAut.conj_apply, hxC', commutatorElement_def]
      simp only [a]
      group
    · set E := pairEntries ((a, t) :: L)
      have hsub : pairEntries L ⊆ E := fun y ⟨p, hp, hy⟩ => ⟨p, List.mem_cons_of_mem _ hp, hy⟩
      have hae : IsShortProd E 1 a := .of_mem ⟨_, List.mem_cons_self .., .inl rfl⟩
      have hte : IsShortProd E 1 t := .of_mem ⟨_, List.mem_cons_self .., .inr rfl⟩
      have hCe : IsShortProd E 3 (x (σ C)) := hxC' ▸ (hte.mul hae.inv).mul hte.inv
      have hg : ∀ k, IsShortProd E 3 (g k) := fun k => by
        by_cases h : k ∈ P
        · simpa [g, h] using hCe.inv
        · simpa [g, h] using IsShortProd.one E 3
      intro k hk
      rw [List.length_cons]
      by_cases hkC : k = C
      · subst hkC
        exact ⟨hae.mono (by omega), (by simpa [t] using hte.inv.mono (by omega))⟩
      by_cases hkC' : k = σ C
      · subst hkC'
        exact ⟨hCe.mono (by omega), by rw [hτ C (List.mem_cons_self ..)]; exact hte.mono (by omega)⟩
      have hk' : k ∈ P ++ Q := by
        simp only [List.mem_cons, List.mem_append] at hk ⊢
        tauto
      obtain ⟨h1, h2⟩ := hsh k hk'
      constructor
      · have := ((hg k).inv.mul (h1.subset hsub)).mul (hg k)
        rw [show (g k)⁻¹ * (g k * x k * (g k)⁻¹) * g k = x k by group] at this
        exact this.mono (by omega)
      · have := ((hg k).inv.mul (h2.subset hsub)).mul (hg (σ k))
        rw [show (g k)⁻¹ * (g k * τ k * (g (σ k))⁻¹) * g (σ k) = τ k by group] at this
        exact this.mono (by omega)

/-- The members of a list in which one member gives way to two. -/
theorem mem_replace_iff {α : Type*} {A B : List α} {a p q : α} (hl : (A ++ a :: B).Nodup) (k : α) :
    k ∈ A ++ p :: q :: B ↔ (k ∈ A ++ a :: B ∧ k ≠ a) ∨ k = p ∨ k = q := by
  have hnd : a ∉ A ++ B := (List.nodup_cons.1 (List.nodup_middle.1 hl)).1
  simp only [List.mem_append, List.mem_cons] at hnd ⊢
  constructor
  · rintro (h | h | h | h)
    exacts [.inl ⟨.inl h, fun e => hnd (.inl (e ▸ h))⟩, .inr (.inl h), .inr (.inr h),
      .inl ⟨.inr (.inr h), fun e => hnd (.inr (e ▸ h))⟩]
  · rintro (⟨h | h | h, hne⟩ | h | h)
    exacts [.inl h, absurd h hne, .inr (.inr (.inr h)), .inr (.inl h), .inr (.inr (.inl h))]

/-- A list in which one member gives way to two new ones has no repetition. -/
theorem nodup_replace {α : Type*} {A B : List α} {a p q : α} (hl : (A ++ a :: B).Nodup)
    (hpq : p ≠ q) (hp : p ∉ A ++ a :: B) (hq : q ∉ A ++ a :: B) :
    (A ++ p :: q :: B).Nodup := by
  obtain ⟨h1, h2⟩ := List.nodup_cons.1 (List.nodup_middle.1 hl)
  refine List.nodup_middle.2 (List.nodup_cons.2 ⟨fun h => ?_,
    List.nodup_middle.2 (List.nodup_cons.2 ⟨fun h => hq ?_, h2⟩)⟩)
  · simp only [List.mem_append, List.mem_cons] at h hp
    tauto
  · simp only [List.mem_append, List.mem_cons] at h ⊢
    tauto

/-- Elements of the sides of the regions with their relations: three sides have product one, and
the passage across carries the opposite side to the inverse. -/
structure PantsRelations (H : Type*) [Group H] (m : ℕ) where
  /-- The opposite side. -/
  opp : Fin m × Fin 3 → Fin m × Fin 3
  /-- The element of a side. -/
  x : Fin m × Fin 3 → H
  /-- The passage across at a side. -/
  τ : Fin m × Fin 3 → H
  opp_opp : ∀ k, opp (opp k) = k
  opp_ne : ∀ k, opp k ≠ k
  prod_eq_one : ∀ j, x (j, 0) * x (j, 1) * x (j, 2) = 1
  conj_eq : ∀ k, τ k * x (opp k) * (τ k)⁻¹ = (x k)⁻¹
  τ_opp : ∀ k, τ (opp k) = (τ k)⁻¹

namespace PantsRelations

variable {m : ℕ} (R : PantsRelations H m)

/-- The element of a side, conjugated by the element of its region. -/
def gaugeX (g : Fin m → H) (k : Fin m × Fin 3) : H :=
  g k.1 * R.x k * (g k.1)⁻¹

/-- The passage, corrected by the elements of both regions. -/
def gaugeτ (g : Fin m → H) (k : Fin m × Fin 3) : H :=
  g k.1 * R.τ k * (g (R.opp k).1)⁻¹

theorem gauge_conj_eq (g : Fin m → H) (k : Fin m × Fin 3) :
    R.gaugeτ g k * R.gaugeX g (R.opp k) * (R.gaugeτ g k)⁻¹ = (R.gaugeX g k)⁻¹ := by
  rw [gaugeX, gaugeX, gaugeτ, show g k.1 * R.τ k * (g (R.opp k).1)⁻¹ *
    (g (R.opp k).1 * R.x (R.opp k) * (g (R.opp k).1)⁻¹) *
      (g k.1 * R.τ k * (g (R.opp k).1)⁻¹)⁻¹ =
    g k.1 * (R.τ k * R.x (R.opp k) * (R.τ k)⁻¹) * (g k.1)⁻¹ by group, R.conj_eq]
  group

theorem gaugeτ_opp (g : Fin m → H) (k : Fin m × Fin 3) :
    R.gaugeτ g (R.opp k) = (R.gaugeτ g k)⁻¹ := by
  rw [gaugeτ, gaugeτ, R.opp_opp, R.τ_opp]
  group

/-- The relation of a region, read from any of its sides. -/
theorem gaugeX_succ_mul (g : Fin m → H) (k : Fin m × Fin 3) :
    R.gaugeX g (k.1, k.2 + 1) * R.gaugeX g (k.1, k.2 + 2) = (R.gaugeX g k)⁻¹ := by
  obtain ⟨j, i⟩ := k
  have h0 := R.prod_eq_one j
  have h1 : R.x (j, 1) * R.x (j, 2) * R.x (j, 0) = 1 := by
    calc R.x (j, 1) * R.x (j, 2) * R.x (j, 0)
        = (R.x (j, 0))⁻¹ * (R.x (j, 0) * R.x (j, 1) * R.x (j, 2)) * R.x (j, 0) := by group
      _ = 1 := by rw [h0]; group
  have h2 : R.x (j, 2) * R.x (j, 0) * R.x (j, 1) = 1 := by
    calc R.x (j, 2) * R.x (j, 0) * R.x (j, 1)
        = (R.x (j, 1))⁻¹ * (R.x (j, 1) * R.x (j, 2) * R.x (j, 0)) * R.x (j, 1) := by group
      _ = 1 := by rw [h1]; group
  simp only [gaugeX]
  rw [show g j * R.x (j, i + 1) * (g j)⁻¹ * (g j * R.x (j, i + 2) * (g j)⁻¹) =
    g j * (R.x (j, i + 1) * R.x (j, i + 2)) * (g j)⁻¹ by group]
  have : R.x (j, i + 1) * R.x (j, i + 2) = (R.x (j, i))⁻¹ := by
    fin_cases i
    · exact eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using h1)
    · exact eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using h2)
    · exact eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using h0)
  rw [this]
  group

variable (j₀ : Fin m)

/-- A stage of the tree of regions: along the list `l` of sides the regions of `S` are one disc,
its passages trivial after the elements `g`, and the sides of its regions short in those of `l`. -/
structure IsPartialTree (S : Finset (Fin m)) (g : Fin m → H) (l : List (Fin m × Fin 3)) : Prop where
  base : j₀ ∈ S
  gauge : g j₀ = 1
  nodup : l.Nodup
  mem : ∀ k ∈ l, k.1 ∈ S
  length_eq : l.length = S.card + 2
  prod_eq : (l.map (R.gaugeX g)).prod = 1
  outside : ∀ k, k.1 ∈ S → k ∉ l → (R.opp k).1 ∈ S ∧ R.opp k ∉ l ∧ R.gaugeτ g k = 1
  short : ∀ k, k.1 ∈ S →
    IsShortProd {y | ∃ i ∈ l, y = R.gaugeX g i} (2 ^ S.card) (R.gaugeX g k)

variable {j₀}

/-- The first region is a stage. -/
theorem isPartialTree_singleton :
    R.IsPartialTree j₀ {j₀} (fun _ => 1) [(j₀, 0), (j₀, 1), (j₀, 2)] := by
  refine ⟨by simp, rfl, by simp, by simp, rfl,
    by simpa [gaugeX, mul_assoc] using R.prod_eq_one j₀, fun k hk hk' => absurd ?_ hk',
    fun k hk => IsShortProd.mono (IsShortProd.of_mem ⟨k, ?_, rfl⟩) (by simp)⟩
  all_goals
    obtain ⟨j, i⟩ := k
    obtain rfl : j = j₀ := by simpa using hk
    fin_cases i <;> simp

variable (hconn : ∀ S : Finset (Fin m), j₀ ∈ S → (∀ k, k.1 ∈ S → (R.opp k).1 ∈ S) → ∀ j, j ∈ S)

include hconn in
/-- A stage which lacks a region grows by one. -/
theorem IsPartialTree.exists_succ {S : Finset (Fin m)} {g : Fin m → H}
    {l : List (Fin m × Fin 3)} (h : R.IsPartialTree j₀ S g l) (hlt : S.card < m) :
    ∃ S' g' l', R.IsPartialTree j₀ S' g' l' ∧ S'.card = S.card + 1 := by
  classical
  obtain ⟨hj₀, hg, hl, hlS, hlen, hprod, hout, hsh⟩ := h
  obtain ⟨k₀, hk₀S, hj'⟩ : ∃ k₀, k₀.1 ∈ S ∧ (R.opp k₀).1 ∉ S := by
    by_contra! h
    have : S = Finset.univ := Finset.eq_univ_iff_forall.2 (hconn S hj₀ h)
    rw [this, Finset.card_univ, Fintype.card_fin] at hlt
    omega
  have hk₀ : k₀ ∈ l := by_contra fun h => hj' (hout k₀ hk₀S h).1
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hk₀
  set k₁ := R.opp k₀
  set g' := Function.update g k₁.1 (g k₀.1 * R.τ k₀) with hg'
  have hsame : ∀ j ∈ S, g' j = g j := fun j hj =>
    Function.update_of_ne (fun h => hj' (by rw [← h]; exact hj)) _ _
  have hX : ∀ k, k.1 ∈ S → R.gaugeX g' k = R.gaugeX g k := fun k hk => by
    rw [gaugeX, gaugeX, hsame _ hk]
  have hT : R.gaugeτ g' k₀ = 1 := by
    rw [gaugeτ, hsame _ hk₀S, show g' (R.opp k₀).1 = g k₀.1 * R.τ k₀ from
      Function.update_self ..]
    group
  have hX₁ : R.gaugeX g' k₁ = (R.gaugeX g' k₀)⁻¹ := by
    have := R.gauge_conj_eq g' k₀
    simpa [hT] using this
  set p : Fin m × Fin 3 := (k₁.1, k₁.2 + 1)
  set q : Fin m × Fin 3 := (k₁.1, k₁.2 + 2)
  have hpq : R.gaugeX g' p * R.gaugeX g' q = R.gaugeX g' k₀ := by
    rw [R.gaugeX_succ_mul, hX₁, inv_inv]
  have hthree : ∀ k : Fin m × Fin 3, k.1 = k₁.1 → k = k₁ ∨ k = p ∨ k = q := by
    rintro ⟨j, i⟩ rfl
    rcases (by revert i; generalize k₁.2 = a; revert a; decide :
      i = k₁.2 ∨ i = k₁.2 + 1 ∨ i = k₁.2 + 2) with rfl | rfl | rfl <;> simp [p, q]
  have hp : p ≠ q ∧ k₁ ≠ p ∧ k₁ ≠ q := by
    have : ∀ a : Fin 3, a + 1 ≠ a + 2 ∧ a ≠ a + 1 ∧ a ≠ a + 2 := by decide
    exact ⟨fun h => (this _).1 (congrArg Prod.snd h), fun h => (this _).2.1 (congrArg Prod.snd h),
      fun h => (this _).2.2 (congrArg Prod.snd h)⟩
  have hmem : ∀ k, k ∈ A ++ p :: q :: B ↔ (k ∈ A ++ k₀ :: B ∧ k ≠ k₀) ∨ k = p ∨ k = q :=
    mem_replace_iff hl
  have hnew : ∀ k, k.1 = k₁.1 → k ∉ A ++ k₀ :: B := fun k hk h => hj' (hk ▸ hlS k h)
  have hk₁ : k₁ ∉ A ++ p :: q :: B := fun h => by
    rcases (hmem k₁).1 h with ⟨h, -⟩ | h | h
    exacts [hnew k₁ rfl h, hp.2.1 h, hp.2.2 h]
  refine ⟨insert k₁.1 S, g', A ++ p :: q :: B, ⟨Finset.mem_insert_of_mem hj₀,
    by rw [hsame _ hj₀, hg], ?_, fun k hk => ?_, ?_, ?_, fun k hk hk' => ?_, fun k hk => ?_⟩,
    Finset.card_insert_of_notMem hj'⟩
  · exact nodup_replace hl hp.1 (hnew p rfl) (hnew q rfl)
  · rcases (hmem k).1 hk with ⟨h, -⟩ | rfl | rfl
    exacts [Finset.mem_insert_of_mem (hlS k h), Finset.mem_insert_self ..,
      Finset.mem_insert_self ..]
  · rw [Finset.card_insert_of_notMem hj']
    simp only [List.length_append, List.length_cons] at hlen ⊢
    omega
  · have hA : ∀ D : List (Fin m × Fin 3), (∀ k ∈ D, k.1 ∈ S) →
        D.map (R.gaugeX g') = D.map (R.gaugeX g) := fun D hD =>
      List.map_congr_left fun k hk => hX k (hD k hk)
    rw [List.map_append, List.map_cons, List.map_cons, hA A fun k hk => hlS k (by simp [hk]),
      hA B fun k hk => hlS k (by simp [hk]), List.prod_append, List.prod_cons, List.prod_cons,
      ← mul_assoc (R.gaugeX g' p), hpq, hX k₀ hk₀S]
    simpa [List.prod_append] using hprod
  · rcases Finset.mem_insert.1 hk with hkj | hkS
    · rcases hthree k hkj with rfl | rfl | rfl
      · refine ⟨by rw [R.opp_opp]; exact Finset.mem_insert_of_mem hk₀S, ?_, ?_⟩
        · rw [R.opp_opp]
          intro h
          rcases (hmem k₀).1 h with ⟨-, h⟩ | h | h
          exacts [h rfl,
            hj' (by rw [show k₁.1 = k₀.1 from (congrArg Prod.fst h).symm]; exact hk₀S),
            hj' (by rw [show k₁.1 = k₀.1 from (congrArg Prod.fst h).symm]; exact hk₀S)]
        · rw [R.gaugeτ_opp, hT, inv_one]
      · exact absurd ((hmem p).2 (.inr (.inl rfl))) hk'
      · exact absurd ((hmem q).2 (.inr (.inr rfl))) hk'
    · by_cases hkk : k = k₀
      · subst hkk
        exact ⟨Finset.mem_insert_self .., hk₁, hT⟩
      · obtain ⟨h1, h2, h3⟩ := hout k hkS fun h => hk' ((hmem k).2 (.inl ⟨h, hkk⟩))
        refine ⟨Finset.mem_insert_of_mem h1, fun h => ?_, ?_⟩
        · rcases (hmem _).1 h with ⟨h, -⟩ | h | h
          exacts [h2 h,
            hj' (by rw [show k₁.1 = (R.opp k).1 from (congrArg Prod.fst h).symm]; exact h1),
            hj' (by rw [show k₁.1 = (R.opp k).1 from (congrArg Prod.fst h).symm]; exact h1)]
        · rw [gaugeτ, hsame _ hkS, hsame _ h1]
          exact h3
  · set T := {y | ∃ i ∈ A ++ p :: q :: B, y = R.gaugeX g' i}
    have hpT : IsShortProd T 1 (R.gaugeX g' p) := .of_mem ⟨p, (hmem p).2 (.inr (.inl rfl)), rfl⟩
    have hqT : IsShortProd T 1 (R.gaugeX g' q) := .of_mem ⟨q, (hmem q).2 (.inr (.inr rfl)), rfl⟩
    have h₀T : IsShortProd T 2 (R.gaugeX g' k₀) := hpq ▸ hpT.mul hqT
    rw [Finset.card_insert_of_notMem hj', pow_succ]
    have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
    rcases Finset.mem_insert.1 hk with hkj | hkS
    · rcases hthree k hkj with rfl | rfl | rfl
      exacts [(hX₁ ▸ h₀T.inv).mono (by omega), hpT.mono (by omega), hqT.mono (by omega)]
    · rw [hX k hkS]
      refine (hsh k hkS).trans ?_
      rintro _ ⟨i, hi, rfl⟩
      rw [← hX i (hlS i hi)]
      by_cases hi₀ : i = k₀
      · exact hi₀ ▸ h₀T
      · exact IsShortProd.mono (IsShortProd.of_mem ⟨i, (hmem i).2 (.inl ⟨hi, hi₀⟩), rfl⟩)
          one_le_two

include hconn in
/-- **A tree of regions.** With elements for the regions the passages outside one list of sides
become trivial, the list has product one, and every side is a short product of the listed. -/
theorem exists_tree : ∃ (g : Fin m → H) (l : List (Fin m × Fin 3)), g j₀ = 1 ∧ l.Nodup ∧
    l.length = m + 2 ∧ (∀ k ∈ l, R.opp k ∈ l) ∧ (l.map (R.gaugeX g)).prod = 1 ∧
    (∀ k ∉ l, R.gaugeτ g k = 1) ∧
    ∀ k, IsShortProd {y | ∃ i ∈ l, y = R.gaugeX g i} (2 ^ m) (R.gaugeX g k) := by
  have key : ∀ c, c < m → ∃ S g l, R.IsPartialTree j₀ S g l ∧ S.card = c + 1 := by
    intro c hc
    induction c with
    | zero => exact ⟨_, _, _, R.isPartialTree_singleton, Finset.card_singleton j₀⟩
    | succ c ih =>
      obtain ⟨S, g, l, h, hS⟩ := ih (by omega)
      obtain ⟨S', g', l', h', hS'⟩ := h.exists_succ R hconn (by omega)
      exact ⟨S', g', l', h', by omega⟩
  have hm : 0 < m := j₀.pos
  obtain ⟨S, g, l, h, hS⟩ := key (m - 1) (by omega)
  have hu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
  subst hu
  have hlen := h.length_eq
  have hsh := h.short
  rw [Finset.card_univ, Fintype.card_fin] at hlen hsh
  refine ⟨g, l, h.gauge, h.nodup, hlen, fun k hk => by_contra fun hk' => ?_, h.prod_eq,
    fun k hk => (h.outside k (Finset.mem_univ _) hk).2.2, fun k => hsh k (Finset.mem_univ _)⟩
  have := (h.outside _ (Finset.mem_univ _) hk').2.1
  rw [R.opp_opp] at this
  exact this hk

include hconn in
/-- **The sides have short preimages under a homomorphism from the surface group onto the
group**, when the sides and passages generate whatever the elements of the regions. -/
theorem exists_surjective {G : ℕ} (hG : m + 2 ≤ 2 * G)
    (hgen : ∀ (T : Subgroup H) (g : Fin m → H), g j₀ = 1 → (∀ k, R.gaugeX g k ∈ T) →
      (∀ k, R.gaugeτ g k ∈ T) → T = ⊤) :
    ∃ f : SurfaceGroup G →* H, Function.Surjective f ∧
      ∀ k, ∃ u, HasLengthLE u (4 ^ G * (6 * G)) ∧ IsConj (f u) (R.x k) := by
  obtain ⟨g, l, hg, hl, hlen, hcl, hprod, hout, hsh⟩ := R.exists_tree hconn
  obtain ⟨L, hL, hLprod, hLsh⟩ := exists_commutators R.opp R.opp_opp R.opp_ne l hl hcl
    (R.gaugeX g) (R.gaugeτ g) (fun k _ => R.gauge_conj_eq g k) fun k _ => R.gaugeτ_opp g k
  set L' := L ++ List.replicate (G - L.length) (1, 1) with hL'
  have hL'len : L'.length = G := by simp [hL']; omega
  set v : Fin G × Fin 2 → H := fun s =>
    if s.2 = 0 then (L'.getD s.1 (1, 1)).1 else (L'.getD s.1 (1, 1)).2
  have hrel : ∀ r ∈ ({Canon.SurfaceWord.orientableWord G} : Set (FreeGroup (Fin G × Fin 2))),
      FreeGroup.lift v r = 1 := by
    rintro _ rfl
    have hof : (List.ofFn fun i : Fin G => ⁅(L'.getD i (1, 1)).1, (L'.getD i (1, 1)).2⁆) =
        L'.map fun p => ⁅p.1, p.2⁆ :=
      List.ext_getElem (by simp [hL'len]) fun i h1 h2 => by
        simp only [List.getElem_ofFn, List.getElem_map]
        rw [List.getD_eq_getElem _ _ (by simpa [hL'len] using h1)]
    rw [Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
    calc _ = (List.ofFn fun i : Fin G => ⁅(L'.getD i (1, 1)).1, (L'.getD i (1, 1)).2⁆).prod := by
          refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
          simp [v, map_commutatorElement]
      _ = 1 := by
          rw [hof, hL', List.map_append, List.prod_append, hLprod, hprod]
          simp
  set f := PresentedGroup.toGroup hrel
  have hpre : ∀ {n y}, IsShortProd (pairEntries L) n y → ∃ u, HasLengthLE u n ∧ f u = y := by
    intro n y hy
    suffices ∀ e ∈ pairEntries L, ∃ s, f (PresentedGroup.of s) = e by
      obtain ⟨w, hw, hws, rfl⟩ := hy
      suffices hw' : ∃ u, HasLengthLE u w.length ∧ f u = w.prod from
        hw'.imp fun u hu => ⟨hu.1.mono hw, hu.2⟩
      clear hw
      induction w with
      | nil => exact ⟨1, hasLengthLE_one 0, by simp⟩
      | cons a w ih =>
        obtain ⟨u, hu, hfu⟩ := ih fun y hy => hws y (List.mem_cons_of_mem _ hy)
        obtain ⟨z, hz, hfz⟩ : ∃ z, HasLengthLE z 1 ∧ f z = a := by
          rcases hws a (List.mem_cons_self ..) with h | h <;> obtain ⟨s, hs⟩ := this _ h
          exacts [⟨_, hasLengthLE_of s, hs⟩,
            ⟨_, (hasLengthLE_of s).inv, by rw [map_inv, hs, inv_inv]⟩]
        exact ⟨z * u, (hz.mul hu).mono (by simp [Nat.add_comm]),
          by rw [map_mul, hfz, hfu, List.prod_cons]⟩
    rintro e ⟨p, hp, he⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hget : L'.getD i (1, 1) = L[i] := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [hL', List.getElem_append_left hi]
    rcases he with rfl | rfl
    · exact ⟨(⟨i, by omega⟩, 0), by simp only [f, PresentedGroup.toGroup.of, v, hget]; simp⟩
    · exact ⟨(⟨i, by omega⟩, 1), by simp only [f, PresentedGroup.toGroup.of, v, hget]; simp⟩
  have hle : 2 ^ m * (6 * L.length) ≤ 4 ^ G * (6 * G) := by
    refine Nat.mul_le_mul ?_ (by omega)
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hX : ∀ k, ∃ u, HasLengthLE u (4 ^ G * (6 * G)) ∧ f u = R.gaugeX g k := fun k =>
    hpre (((hsh k).trans (by rintro _ ⟨i, hi, rfl⟩; exact (hLsh i hi).1)).mono hle)
  refine ⟨f, MonoidHom.range_eq_top.1 (hgen _ g hg (fun k => ?_) fun k => ?_), fun k => ?_⟩
  · obtain ⟨u, -, hu⟩ := hX k
    exact ⟨u, hu⟩
  · by_cases hk : k ∈ l
    · obtain ⟨u, -, hu⟩ := hpre (hLsh k hk).2
      exact ⟨u, hu⟩
    · exact hout k hk ▸ one_mem _
  · obtain ⟨u, hu, hfu⟩ := hX k
    exact ⟨u, hu, isConj_iff.2 ⟨(g k.1)⁻¹, by rw [hfu, gaugeX]; group⟩⟩

end PantsRelations

/-- **Surface groups are Hopfian**: residual finiteness. -/
theorem surfaceGroup_bijective_of_surjective {G : ℕ} {f : SurfaceGroup G →* SurfaceGroup G}
    (hf : Function.Surjective f) : Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_one f).2 fun w hw => by_contra fun hne => ?_, hf⟩
  have := residuallyFinite_orientableWord G
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hne
  let Q := SurfaceGroup G ⧸ N.toSubgroup
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (SurfaceGroup G →* Q) :=
    Finite.of_injective (fun h : SurfaceGroup G →* Q => fun s => h (PresentedGroup.of s))
      fun h h' e => PresentedGroup.ext (congrFun e)
  obtain ⟨h, hh⟩ := Finite.injective_iff_surjective.1
    (show Function.Injective fun h : SurfaceGroup G →* Q => h.comp f from
      fun a b e => (MonoidHom.cancel_right hf).1 e) (QuotientGroup.mk' N.toSubgroup)
  have := DFunLike.congr_fun hh w
  simp only [MonoidHom.comp_apply, hw, map_one] at this
  exact hN ((QuotientGroup.eq_one_iff w).1 this.symm)

end NormalSurfaces.Conjugacy
