/-
Tests for the hypotheses of Quillen's argument for homological stability.
-/
import Canon.Published3.HomologicalStability.Tower
import Mathlib.Algebra.Module.PUnit
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Perm.Support

/-!
# Tests for towers of groups for homological stability

The symmetric groups with the complexes of injective words satisfy the hypotheses.  The stabilisers
of the standard simplices are nested, and the stabiliser of every simplex is conjugate to a group of
the tower.  Examples in which only one hypothesis fails are given for the transitivity, the elements
that commute with the stabilisers, the size of the stabilisers, and the compatibility and the
injectivity of the homomorphisms.
-/

namespace Published3

namespace StabilityTowerSanity

open MulAction Equiv

/-- A permutation that fixes the complement of the set `S` takes a given injective word in `S` to
another one. -/
theorem exists_perm {α : Type*} (S : Set α) {k : ℕ} {x y : Fin k → α} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxS : ∀ i, x i ∈ S) (hyS : ∀ i, y i ∈ S) :
    ∃ π : Perm α, (∀ a ∉ S, π a = a) ∧ ∀ i, π (x i) = y i := by
  classical
  obtain ⟨π, hπ⟩ := Perm.exists_extending_pair (fun i => (⟨x i, hxS i⟩ : S)) (fun i => ⟨y i, hyS i⟩)
    (fun i j h => hx (congrArg Subtype.val h)) fun i j h => hy (congrArg Subtype.val h)
  refine ⟨Perm.ofSubtype π, fun a ha => Perm.ofSubtype_apply_of_not_mem π ha, fun i => ?_⟩
  rw [Perm.ofSubtype_apply_of_mem π (hxS i)]
  exact congrArg Subtype.val (hπ i)

/-- The symmetric group of the letters `0, 1, …, n - 1`. -/
abbrev symmetric (n : ℕ) : Subgroup (Perm ℕ) := fixingSubgroup (Perm ℕ) (Set.Ici n)

theorem symmetric_mono {m n : ℕ} (h : m ≤ n) : symmetric m ≤ symmetric n :=
  fixingSubgroup_antitone (Perm ℕ) ℕ (Set.Ici_subset_Ici.2 h)

theorem apply_lt {n : ℕ} (π : symmetric n) {a : ℕ} (h : a < n) : π.1 a < n := by
  by_contra hπ
  have h1 : π.1 (π.1 a) = π.1 a := (mem_fixingSubgroup_iff (Perm ℕ)).1 π.2 _ (not_lt.1 hπ)
  exact hπ ((π.1.injective h1).symm ▸ h)

/-- It acts on these letters. -/
local instance letterAction (n : ℕ) : MulAction (symmetric n) (Fin n) where
  smul π a := ⟨π.1 a, apply_lt π a.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The complex of injective words in `V`. -/
def injectiveWords (G V : Type*) [Group G] [MulAction G V] : OrderedComplex G V where
  simplices _ := {σ | Function.Injective σ}
  removeNth_mem hσ _ := hσ.comp Fin.succAbove_right_injective
  smul_mem hσ g := (MulAction.injective g).comp hσ

/-- The word `(n - k) (n - k + 1) ⋯ (n - 1)`. -/
def standardWord {n k : ℕ} (hk : k ≤ n) (i : Fin k) : Fin n := ⟨n - k + i, by omega⟩

theorem standardWord_injective {n k : ℕ} (hk : k ≤ n) : Function.Injective (standardWord hk) :=
  fun i j h => Fin.ext (by simpa [standardWord] using h)

theorem le_standardWord {n k : ℕ} (hk : k ≤ n) (i : Fin k) : n - k ≤ standardWord hk i :=
  Nat.le_add_right _ _

/-- Its stabiliser is the symmetric group of the first `n - k` letters. -/
theorem mem_stabilizer_standardWord {n k : ℕ} (hk : k ≤ n) (g : symmetric n) :
    g ∈ stabilizer (symmetric n) (standardWord hk) ↔ g.1 ∈ symmetric (n - k) := by
  rw [mem_fixingSubgroup_iff]
  refine ⟨fun h a ha => ?_, fun h => funext fun i => Fin.ext (h _ (le_standardWord hk i))⟩
  rw [Set.mem_Ici] at ha
  rcases lt_or_ge a n with han | han
  · have h1 : g.1 (n - k + (a - (n - k))) = n - k + (a - (n - k)) :=
      congrArg Fin.val (congrFun h ⟨a - (n - k), by omega⟩)
    rwa [Nat.add_sub_cancel' ha] at h1
  · exact (mem_fixingSubgroup_iff (Perm ℕ)).1 g.2 a han

/-- These words are standard simplices. -/
theorem isStandardFamily_standardWord (n : ℕ) :
    IsStandardFamily (injectiveWords (symmetric n) (Fin n)) n fun _ hk => standardWord hk where
  mem hk := standardWord_injective hk
  exists_smul_eq {k} hk τ hτ := by
    obtain ⟨π, hπ, h⟩ := exists_perm (Set.Iio n)
      (Fin.val_injective.comp (standardWord_injective hk)) (Fin.val_injective.comp hτ)
      (fun i => (standardWord hk i).2) fun i => (τ i).2
    exact ⟨⟨π, (mem_fixingSubgroup_iff (Perm ℕ)).2 fun a ha => hπ a (Set.notMem_Iio.2 ha)⟩,
      funext fun i => Fin.ext (h i)⟩
  exists_smul_eq_face {k} hk i := by
    obtain ⟨π, hπ, h⟩ := exists_perm (Set.Ico (n - (k + 1)) n)
      (Fin.val_injective.comp (standardWord_injective hk.le))
      (Fin.val_injective.comp ((standardWord_injective hk).comp Fin.succAbove_right_injective))
      (fun j => ⟨le_trans (by omega) (le_standardWord hk.le j), (standardWord hk.le j).2⟩)
      fun j => ⟨le_standardWord hk (i.succAbove j), (standardWord hk (i.succAbove j)).2⟩
    refine ⟨⟨π, (mem_fixingSubgroup_iff (Perm ℕ)).2 fun a ha => hπ a fun h => not_lt.2 ha h.2⟩,
      funext fun j => Fin.ext (h j), fun g hg => Subtype.ext (Perm.Disjoint.commute fun a => ?_)⟩
    by_cases ha : n - (k + 1) ≤ a
    · have h1 := (mem_stabilizer_standardWord hk g).1 hg
      exact .inr ((mem_fixingSubgroup_iff (Perm ℕ)).1 h1 a ha)
    · exact .inl (hπ a fun h => ha h.1)

/-- **The symmetric groups** satisfy the hypotheses, with the words without repetition in `n`
letters; for `n = 0` there are no letters. -/
theorem isStabilityTower_symmetric :
    IsStabilityTower (fun _ _ h => Subgroup.inclusion (symmetric_mono h))
      fun n => injectiveWords (symmetric n) (Fin n) where
  directedSystem := ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  injective h := Subgroup.inclusion_injective _
  exists_isStandardFamily n := by
    refine ⟨_, isStandardFamily_standardWord n, fun k hk => Subgroup.ext fun g => ?_⟩
    rw [mem_stabilizer_standardWord hk]
    exact ⟨fun h => ⟨⟨g.1, h⟩, rfl⟩, fun ⟨h, hh⟩ => hh ▸ h.2⟩

/-- For `N = 0` the empty word is the only standard simplex, also in a complex without vertices. -/
theorem isStandardFamily_empty {G V : Type*} [Group G] [MulAction G V] [IsEmpty V]
    {X : OrderedComplex G V} (hX : (fun i => i.elim0) ∈ X.simplices 0) :
    IsStandardFamily X 0 fun _ h i => absurd i.2 (by omega) where
  mem hk := by
    obtain rfl := Nat.le_zero.1 hk
    convert hX
  exists_smul_eq hk τ _ := by
    obtain rfl := Nat.le_zero.1 hk
    exact ⟨1, Subsingleton.elim _ _⟩
  exists_smul_eq_face hk := absurd hk (Nat.not_lt_zero _)

/-! ### Consequences -/

/-- The stabilisers of the standard simplices are nested. -/
theorem stabilizer_le {G V : Type*} [Group G] [MulAction G V] {X : OrderedComplex G V} {N k : ℕ}
    {σ : ∀ k ≤ N, Fin k → V} (h : IsStandardFamily X N σ) (hk : k < N) :
    stabilizer G (σ (k + 1) hk) ≤ stabilizer G (σ k hk.le) := by
  intro g hg
  obtain ⟨c, hc, hcomm⟩ := h.exists_smul_eq_face hk 0
  have h1 : g • c • σ k hk.le = c • σ k hk.le := by
    rw [hc]
    exact funext fun i => congrFun hg _
  rwa [← mul_smul, ← (hcomm g hg).eq, mul_smul, smul_left_cancel_iff] at h1

section Tower

variable {G V : ℕ → Type*} [∀ n, Group (G n)] [∀ n, MulAction (G n) (V n)]
  {f : ∀ ⦃m n : ℕ⦄, m ≤ n → G m →* G n} {X : ∀ n, OrderedComplex (G n) (V n)}

/-- The stabiliser of every simplex with `k` entries is conjugate to the image of `G (n - k)`. -/
theorem exists_smul_eq_iff (T : IsStabilityTower f X) {n k : ℕ} (hk : k ≤ n) {τ : Fin k → V n}
    (hτ : τ ∈ (X n).simplices k) :
    ∃ c : G n, ∀ g : G n, g • τ = τ ↔ c⁻¹ * g * c ∈ (f (n.sub_le k)).range := by
  obtain ⟨σ, hσ, hstab⟩ := T.exists_isStandardFamily n
  obtain ⟨c, rfl⟩ := hσ.exists_smul_eq hk hτ
  refine ⟨c, fun g => ?_⟩
  rw [← hstab k hk, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]

end Tower

/-! ### Actions without standard simplices -/

/-- The words in the letter `0` and one more vertex `1`, with the action of the trivial group. -/
def isolated : OrderedComplex (⊥ : Subgroup (Perm (Fin 2))) (Fin 2) where
  simplices k := {σ | k ≤ 1 ∨ ∀ i, σ i = 0}
  removeNth_mem hσ _ := hσ.imp (by omega) fun h _ => h _
  smul_mem hσ g := by rwa [Subsingleton.elim g 1, one_smul]

/-- The trivial group does not act transitively on the two vertices of this complex. -/
theorem not_isStandardFamily_isolated (σ : ∀ k ≤ 2, Fin k → Fin 2) :
    ¬ IsStandardFamily isolated 2 σ := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_smul_eq one_le_two (τ := fun _ => 0) (.inl le_rfl)
  obtain ⟨g', hg'⟩ := h.exists_smul_eq one_le_two (τ := fun _ => 1) (.inl le_rfl)
  rw [Subsingleton.elim g g', hg'] at hg
  exact absurd (congrFun hg 0) (by decide)

/-- The permutations of three letters act on the two signs. -/
local instance signAction : MulAction (Perm (Fin 3)) ℤˣ := MulAction.compHom ℤˣ Perm.sign

/-- They act transitively on the words in the two signs without repetition, but no odd permutation
commutes with the even ones, which fix these words. -/
theorem not_isStandardFamily_sign (σ : ∀ k ≤ 2, Fin k → ℤˣ) :
    ¬ IsStandardFamily (injectiveWords (Perm (Fin 3)) ℤˣ) 2 σ := by
  intro h
  obtain ⟨c, hc, hcomm⟩ := h.exists_smul_eq_face one_lt_two 0
  obtain ⟨c', hc', hcomm'⟩ := h.exists_smul_eq_face one_lt_two 1
  have hr : finRotate 3 ∈ stabilizer (Perm (Fin 3)) (σ 2 le_rfl) := funext fun i =>
    (congrArg (· * σ 2 le_rfl i) (by decide : Perm.sign (finRotate 3) = 1)).trans (one_mul _)
  have h1 : ∀ c c' : Perm (Fin 3), c * finRotate 3 = finRotate 3 * c →
      c' * finRotate 3 = finRotate 3 * c' → Perm.sign c = Perm.sign c' := by decide
  have h2 := h1 c c' (hcomm _ hr) (hcomm' _ hr)
  have h3 : Perm.sign c * σ 1 one_le_two 0 = σ 2 le_rfl 1 := congrFun hc 0
  have h4 : Perm.sign c' * σ 1 one_le_two 0 = σ 2 le_rfl 0 := congrFun hc' 0
  rw [← h2, h3] at h4
  exact absurd (h.mem le_rfl h4) (by decide)

/-- The complex of all words in one letter, on which the group acts trivially. -/
def pointWords (G : Type*) [Group G] : OrderedComplex G PUnit.{1} where
  simplices _ := Set.univ
  removeNth_mem _ _ := trivial
  smul_mem _ _ := trivial

/-- The symmetric groups do not satisfy the hypotheses with trivial actions on points: the
stabilisers are too large. -/
theorem not_isStabilityTower_point :
    ¬ IsStabilityTower (fun _ _ h => Subgroup.inclusion (symmetric_mono h))
      fun n => pointWords (symmetric n) := by
  intro T
  obtain ⟨σ, -, h⟩ := T.exists_isStandardFamily 2
  have hs : swap 0 1 ∈ symmetric 2 := (mem_fixingSubgroup_iff (Perm ℕ)).2 fun a ha => by
    rw [Set.mem_Ici] at ha
    exact swap_apply_of_ne_of_ne (by omega) (by omega)
  have h1 : ⟨swap 0 1, hs⟩ ∈ stabilizer (symmetric 2) (σ 2 le_rfl) := rfl
  rw [h 2 le_rfl] at h1
  obtain ⟨g, hg⟩ := h1
  have h2 : g.1 0 = swap 0 1 0 := congrArg (fun g : symmetric 2 => g.1 0) hg
  rw [swap_apply_left, show g.1 0 = 0 from
    (mem_fixingSubgroup_iff (Perm ℕ)).1 g.2 0 (Nat.zero_le _)] at h2
  exact zero_ne_one h2

/-- Homomorphisms that are not compatible do not satisfy the hypotheses: here all of them, the one
from `G 0` to itself included, are the inversion of the group of order three. -/
theorem not_isStabilityTower_inv :
    ¬ IsStabilityTower (G := fun _ => Multiplicative (ZMod 3)) (fun _ _ _ => invMonoidHom)
      fun _ => pointWords (Multiplicative (ZMod 3)) :=
  fun T => absurd (T.directedSystem.map_self (i := 0) (Multiplicative.ofAdd 1)) (by decide)

/-- The shifts of sequences of signs are surjective and not injective. -/
def shift (m n : ℕ) (_ : m ≤ n) : (ℕ → ℤˣ) →* (ℕ → ℤˣ) where
  toFun x i := x (i + (n - m))
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Homomorphisms that are not injective do not satisfy the hypotheses. -/
theorem not_isStabilityTower_shift :
    ¬ IsStabilityTower (G := fun _ => ℕ → ℤˣ) shift fun _ => pointWords (ℕ → ℤˣ) := by
  intro T
  have h := T.injective (Nat.zero_le 1) (a₁ := Function.update 1 0 (-1)) (a₂ := 1) rfl
  exact absurd (congrFun h 0) (by decide)

end StabilityTowerSanity

end Published3
