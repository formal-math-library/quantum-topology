/-
Tests of `TangleB.FT.IsGammaEquivalent`, the γ_n-equivalence of string links, and of the relation
`TangleB.FT.IsGammaEquivalent.Framed` between framed closures beneath it.

The relation between string links: framed closures that are related are γ_n-equivalent; the
relation does not change when full turns are added to the framings; the closure of a stable pure
braid is related to itself; the relation is symmetric and becomes finer as `n` grows;
γ_1-equivalence relates all closures, and `n = 0` is read as `n = 1`; the closures of `x y` and
of `y x` are γ_2-equivalent; with one component, the strand with two kinks and the strand with
one full turn are γ_n-equivalent to the straight strand for every `n`, and the closure of
`σ₀² σ₁²` is γ_2-equivalent to the straight strand; two strands linked once are γ_n-equivalent
to two straight strands exactly for `n ≤ 1`: for `n ≥ 2` the linking scalar, which γ_n-equivalent
string links with two components share, tells them apart whatever the framings, and no chain of
γ_n-equivalent string links joins them; stacking is compatible with γ_n-equivalence on the
string links of pure braids closed without bends; with no component only the empty tangle is
related to itself.

The relation between framed closures: only closures are related; it is symmetric and becomes
finer as `n` grows; for `n = 1` it relates all closures; commutators and double commutators; for
`n ≥ 2` related framed string links have the same value under every function that turns
composites into products, so that the strand with two kinks is related to the straight strand
for `n = 1` and not for `n = 2`, and likewise two strands linked once and two straight strands.
-/
import Canon.Tangle.GammaEquivalence
import Canon.Tangle.StableShortCircuit.Sanity
import Canon.Lemmas.Tangle.ShortCircuitScalar
import Canon.Lemmas.Tangle.GammaLinking

namespace TangleB.GammaEquivalenceSanity

open CategoryTheory MonoidalCategory Braid Braid.BraidGroup

open scoped commutatorElement

/-! ### Framed closures: symmetry, the dependence on `n` -/

/-- Only closures of stable pure braids, with their blackboard framing, are related. -/
theorem mem_range_of_framed {m n : ℕ}
    {L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)}
    (h : FT.IsGammaEquivalent.Framed m n L₁ L₂) :
    L₁ ∈ Set.range (FT.framedStableShortCircuitClosure m) ∧
      L₂ ∈ Set.range (FT.framedStableShortCircuitClosure m) := by
  obtain ⟨x₁, x₂, h₁, h₂, -⟩ := h
  exact ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩

/-- The closure of a stable pure braid is related to itself, for every `n`. -/
theorem framed_closure_self (m n : ℕ) (x : StablePureBraidGroup m) :
    FT.IsGammaEquivalent.Framed m n (FT.framedStableShortCircuitClosure m x)
      (FT.framedStableShortCircuitClosure m x) :=
  ⟨x, x, rfl, rfl, by rw [mul_inv_cancel]; exact Subgroup.one_mem _⟩

/-- The relation between framed closures is symmetric. -/
theorem framed_comm (m n : ℕ)
    (L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)) :
    FT.IsGammaEquivalent.Framed m n L₁ L₂ ↔ FT.IsGammaEquivalent.Framed m n L₂ L₁ := by
  have key : ∀ L L' : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true),
      FT.IsGammaEquivalent.Framed m n L L' → FT.IsGammaEquivalent.Framed m n L' L := by
    rintro L L' ⟨x₁, x₂, h₁, h₂, h⟩
    refine ⟨x₂, x₁, h₂, h₁, ?_⟩
    have h' := Subgroup.inv_mem _ h
    rwa [mul_inv_rev, inv_inv] at h'
  exact ⟨key L₁ L₂, key L₂ L₁⟩

/-- The relations become finer as `n` grows. -/
theorem framed_of_succ {m n : ℕ}
    {L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)}
    (h : FT.IsGammaEquivalent.Framed m (n + 1) L₁ L₂) : FT.IsGammaEquivalent.Framed m n L₁ L₂ := by
  obtain ⟨x₁, x₂, h₁, h₂, h⟩ := h
  exact ⟨x₁, x₂, h₁, h₂, Subgroup.lowerCentralSeries_antitone _ (by omega) h⟩

/-- For `n = 1` all closures of stable pure braids are related: the first term of the lower
central series is the whole group. -/
theorem framed_one_iff (m : ℕ)
    (L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)) :
    FT.IsGammaEquivalent.Framed m 1 L₁ L₂ ↔
      L₁ ∈ Set.range (FT.framedStableShortCircuitClosure m) ∧
        L₂ ∈ Set.range (FT.framedStableShortCircuitClosure m) := by
  refine ⟨mem_range_of_framed, ?_⟩
  rintro ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩
  exact ⟨x₁, x₂, h₁, h₂, Subgroup.mem_top _⟩

/-! ### Framed closures: commutators -/

/-- The closures of `x y` and of `y x` are related for `n = 2`: the quotient is the commutator
of `x` and `y`, an element of the second term of the lower central series. -/
theorem framed_two_mul_comm (m : ℕ) (x y : StablePureBraidGroup m) :
    FT.IsGammaEquivalent.Framed m 2 (FT.framedStableShortCircuitClosure m (x * y))
      (FT.framedStableShortCircuitClosure m (y * x)) := by
  refine ⟨x * y, y * x, rfl, rfl, ?_⟩
  have h : x * y * (y * x)⁻¹ = ⁅x, y⁆ := by
    rw [commutatorElement_def, mul_inv_rev, mul_assoc, mul_assoc, mul_assoc]
  rw [h]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

/-- The closure of the product of a double commutator `[[x, y], z]` with `w` is related to the
closure of `w` for `n = 3`: double commutators lie in the third term of the lower central
series. -/
theorem framed_three_commutator_mul (m : ℕ) (x y z w : StablePureBraidGroup m) :
    FT.IsGammaEquivalent.Framed m 3 (FT.framedStableShortCircuitClosure m (⁅⁅x, y⁆, z⁆ * w))
      (FT.framedStableShortCircuitClosure m w) := by
  refine ⟨⁅⁅x, y⁆, z⁆ * w, w, rfl, rfl, ?_⟩
  rw [mul_inv_cancel_right]
  exact Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
    (Subgroup.mem_top z)

/-! ### Framed closures: an invariant, kinks and the linking number -/

/-- Framed closures that are related for some `n ≥ 2` have the same value under every
rational-valued function on the morphisms of the category of framed tangles that turns
identities into `1` and composites into products. -/
theorem scalar_eq_of_framed {m n : ℕ} (hn : 2 ≤ n)
    {L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)}
    (h : FT.IsGammaEquivalent.Framed m n L₁ L₂) (ψ : ∀ {v w : FT}, (v ⟶ w) → ℚ)
    (hid : ∀ v : FT, ψ (𝟙 v) = 1)
    (hcomp : ∀ {u v w : FT} (f : u ⟶ v) (g : v ⟶ w), ψ (f ≫ g) = ψ f * ψ g) :
    ψ L₁ = ψ L₂ := by
  obtain ⟨x₁, x₂, rfl, rfl, h⟩ := h
  exact FT.scalar_framedStableShortCircuitClosure_eq ψ hid hcomp m (by omega) h

/-- One component. The strand with two kinks, the straight ribbon with two full left-handed
turns, and the straight strand are related for `n = 1`: both are closures. -/
theorem framed_one_kinks :
    FT.IsGammaEquivalent.Framed 1 1
      (FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) (𝟙 (FT.of [true])) := by
  rw [framed_one_iff]
  exact ⟨⟨_, StableShortCircuitSanity.framedStableShortCircuitClosure_of_σ_zero_sq
    ⟨_, PureBraidGroup.σ_sq_mem _⟩ rfl⟩,
    ⟨1, StableShortCircuitSanity.framedStableShortCircuitClosure_one 1⟩⟩

/-- The strand with two kinks is related to itself for every `n`. -/
theorem framed_kinks_self (n : ℕ) :
    FT.IsGammaEquivalent.Framed 1 n
      (FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true]))
      (FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) := by
  rw [← StableShortCircuitSanity.framedStableShortCircuitClosure_of_σ_zero_sq
    ⟨_, PureBraidGroup.σ_sq_mem _⟩ rfl]
  exact framed_closure_self 1 n _

/-- As framed closures, the strand with two kinks and the straight strand are not related for
`n = 2`: between framed closures the framing is an invariant. -/
theorem not_framed_two_kinks :
    ¬ FT.IsGammaEquivalent.Framed 1 2
      (FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) (𝟙 (FT.of [true])) := by
  intro h
  obtain ⟨ψ, hid, hcomp, hθ, -⟩ := FT.exists_scalar
  have h' := scalar_eq_of_framed le_rfl h ψ hid hcomp
  have h'' : ψ (𝟙 (FT.of [true])) = 1 := hid _
  rw [FT.scalar_twist_inv_app_sq ψ hid hcomp hθ, h''] at h'
  norm_num at h'

/-- One component. The closure of `σ₀² σ₁²`, the full twist of the last two of three strands
next to the lower arc with the full twist of the first two on top of it, so that neither twist
lies next to the arc that joins its strands, is related for `n = 2` to the closure of `σ₁² σ₀²`,
the straight ribbon with four full left-handed turns: the two braids differ by a commutator. -/
theorem framed_two_closure_σ_zero_sq_mul_σ_one_sq
    (β : ↥(PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2 * σ ⟨1, by norm_num⟩ ^ 2) :
    FT.IsGammaEquivalent.Framed 1 2
      (FT.framedStableShortCircuitClosure 1 (StablePureBraidGroup.of 1 1 β))
      ((FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) ≫
        FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) := by
  have ha : σ (n := (2 * 1 + 1) * 1) ⟨0, by norm_num⟩ ^ 2 ∈ PureBraidGroup ((2 * 1 + 1) * 1) :=
    PureBraidGroup.σ_sq_mem _
  have hb : σ (n := (2 * 1 + 1) * 1) ⟨1, by norm_num⟩ ^ 2 ∈ PureBraidGroup ((2 * 1 + 1) * 1) :=
    PureBraidGroup.σ_sq_mem _
  have h1 : β = (⟨_, ha⟩ : ↥(PureBraidGroup ((2 * 1 + 1) * 1))) * ⟨_, hb⟩ := Subtype.ext hβ
  have h2 := framed_two_mul_comm 1
    (StablePureBraidGroup.of 1 1 ⟨_, ha⟩) (StablePureBraidGroup.of 1 1 ⟨_, hb⟩)
  rw [← map_mul, ← map_mul, ← h1] at h2
  have h3 : FT.framedStableShortCircuitClosure 1 (StablePureBraidGroup.of 1 1
      ((⟨_, hb⟩ : ↥(PureBraidGroup ((2 * 1 + 1) * 1))) * ⟨_, ha⟩)) =
      (FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) ≫
        FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true]) :=
    ShortCircuitSanity.framedShortCircuitClosure_σ_one_sq_mul_σ_zero_sq _ rfl
  rw [h3] at h2
  exact h2

/-- Two components. Two strands linked once, the braiding of two strands directed downwards
taken twice, and two straight strands are related for `n = 1`. -/
theorem framed_one_linked :
    FT.IsGammaEquivalent.Framed 2 1
      ((β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom)
      (𝟙 (FT.of [true, true])) := by
  rw [framed_one_iff]
  exact ⟨⟨_, StableShortCircuitSanity.framedStableShortCircuitClosure_of_two_one_σ_zero_sq.1⟩,
    ⟨1, StableShortCircuitSanity.framedStableShortCircuitClosure_one 2⟩⟩

/-- As framed closures, two strands linked once and two straight strands are not related for
`n = 2`. -/
theorem not_framed_two_linked :
    ¬ FT.IsGammaEquivalent.Framed 2 2
      ((β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom)
      (𝟙 (FT.of [true, true])) := by
  intro h
  obtain ⟨ψ, hid, hcomp, -, hβ⟩ := FT.exists_scalar
  have h' := scalar_eq_of_framed le_rfl h ψ hid hcomp
  rw [hcomp, hβ] at h'
  have h'' : ψ (𝟙 (FT.of [true, true])) = 1 := hid _
  rw [h''] at h'
  norm_num at h'

/-! ### String links: the framing plays no role -/

/-- Framed closures that are related are γ_n-equivalent string links. -/
theorem isGammaEquivalent_of_framed {m n : ℕ}
    {L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)}
    (h : FT.IsGammaEquivalent.Framed m n L₁ L₂) : FT.IsGammaEquivalent m n L₁ L₂ := by
  refine ⟨0, 0, ?_⟩
  rw [FT.strandTwists_zero]
  exact (Category.comp_id L₁).symm ▸ (Category.comp_id L₂).symm ▸ h

/-- γ_n-equivalence does not see the framing of the first string link: full turns of the
framings of its strands may be added or removed. -/
theorem isGammaEquivalent_comp_strandTwists_left (m n : ℕ) (a : Fin m → ℤ)
    (L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)) :
    FT.IsGammaEquivalent m n (L₁ ≫ FT.strandTwists m a) L₂ ↔ FT.IsGammaEquivalent m n L₁ L₂ := by
  constructor
  · rintro ⟨a₁, a₂, h⟩
    refine ⟨a + a₁, a₂, ?_⟩
    rw [← FT.strandTwists_comp, ← Category.assoc]
    exact h
  · rintro ⟨a₁, a₂, h⟩
    refine ⟨-a + a₁, a₂, ?_⟩
    rw [Category.assoc, FT.strandTwists_comp, add_neg_cancel_left]
    exact h

/-- γ_n-equivalence is symmetric. -/
theorem isGammaEquivalent_comm (m n : ℕ)
    (L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)) :
    FT.IsGammaEquivalent m n L₁ L₂ ↔ FT.IsGammaEquivalent m n L₂ L₁ :=
  ⟨fun ⟨a₁, a₂, h⟩ => ⟨a₂, a₁, (framed_comm m n _ _).1 h⟩,
    fun ⟨a₁, a₂, h⟩ => ⟨a₂, a₁, (framed_comm m n _ _).1 h⟩⟩

/-- γ_n-equivalence does not see the framing of the second string link either. -/
theorem isGammaEquivalent_comp_strandTwists_right (m n : ℕ) (a : Fin m → ℤ)
    (L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)) :
    FT.IsGammaEquivalent m n L₁ (L₂ ≫ FT.strandTwists m a) ↔ FT.IsGammaEquivalent m n L₁ L₂ := by
  rw [isGammaEquivalent_comm, isGammaEquivalent_comp_strandTwists_left, isGammaEquivalent_comm]

/-- The closure of a stable pure braid is γ_n-equivalent to itself, for every `n`. -/
theorem isGammaEquivalent_closure_self (m n : ℕ) (x : StablePureBraidGroup m) :
    FT.IsGammaEquivalent m n (FT.framedStableShortCircuitClosure m x)
      (FT.framedStableShortCircuitClosure m x) :=
  isGammaEquivalent_of_framed (framed_closure_self m n x)

/-- The relations become finer as `n` grows: γ_{n+1}-equivalent string links are
γ_n-equivalent. -/
theorem isGammaEquivalent_of_succ {m n : ℕ}
    {L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)}
    (h : FT.IsGammaEquivalent m (n + 1) L₁ L₂) : FT.IsGammaEquivalent m n L₁ L₂ := by
  obtain ⟨a₁, a₂, h⟩ := h
  exact ⟨a₁, a₂, framed_of_succ h⟩

/-- γ_1-equivalence relates all string links that are closures of stable pure braids, whatever
their framings: the first term of the lower central series is the whole group. -/
theorem isGammaEquivalent_one_iff (m : ℕ)
    (L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)) :
    FT.IsGammaEquivalent m 1 L₁ L₂ ↔
      (∃ a : Fin m → ℤ,
        L₁ ≫ FT.strandTwists m a ∈ Set.range (FT.framedStableShortCircuitClosure m)) ∧
      ∃ a : Fin m → ℤ,
        L₂ ≫ FT.strandTwists m a ∈ Set.range (FT.framedStableShortCircuitClosure m) := by
  constructor
  · rintro ⟨a₁, a₂, h⟩
    exact ⟨⟨a₁, (mem_range_of_framed h).1⟩, ⟨a₂, (mem_range_of_framed h).2⟩⟩
  · rintro ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩⟩
    exact ⟨a₁, a₂, (framed_one_iff m _ _).2 ⟨h₁, h₂⟩⟩

/-- For `n = 0` the relation is γ_1-equivalence. -/
theorem isGammaEquivalent_zero_iff (m : ℕ)
    (L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)) :
    FT.IsGammaEquivalent m 0 L₁ L₂ ↔ FT.IsGammaEquivalent m 1 L₁ L₂ :=
  Iff.rfl

/-- The closures of `x y` and of `y x` are γ_2-equivalent. -/
theorem isGammaEquivalent_two_mul_comm (m : ℕ) (x y : StablePureBraidGroup m) :
    FT.IsGammaEquivalent m 2 (FT.framedStableShortCircuitClosure m (x * y))
      (FT.framedStableShortCircuitClosure m (y * x)) :=
  isGammaEquivalent_of_framed (framed_two_mul_comm m x y)

/-- γ_n-equivalent string links are γ_k-equivalent for every `k ≤ n`. -/
theorem isGammaEquivalent_of_le {m k n : ℕ} (hk : k ≤ n)
    {L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)}
    (h : FT.IsGammaEquivalent m n L₁ L₂) : FT.IsGammaEquivalent m k L₁ L₂ := by
  induction n, hk using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact ih (isGammaEquivalent_of_succ h)

/-- Changing the closed braid by a double commutator does not change the γ_3-class, however
the framings of the two string links are then chosen. -/
theorem isGammaEquivalent_three_commutator_mul (m : ℕ) (x y z w : StablePureBraidGroup m)
    (a b : Fin m → ℤ) :
    FT.IsGammaEquivalent m 3
      (FT.framedStableShortCircuitClosure m (⁅⁅x, y⁆, z⁆ * w) ≫ FT.strandTwists m a)
      (FT.framedStableShortCircuitClosure m w ≫ FT.strandTwists m b) := by
  rw [isGammaEquivalent_comp_strandTwists_left, isGammaEquivalent_comp_strandTwists_right]
  exact isGammaEquivalent_of_framed (framed_three_commutator_mul m x y z w)

/-! ### String links with one component: long knots -/

/-- One component. The strand with two kinks is γ_n-equivalent to the straight strand for every
`n`: both are the trivial long knot, and the framing plays no role. -/
theorem isGammaEquivalent_kinks_id (n : ℕ) :
    FT.IsGammaEquivalent 1 n
      (FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) (𝟙 (FT.of [true])) := by
  refine ⟨fun _ => 2, 0, ?_⟩
  have h1 : (FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) ≫
      FT.strandTwists 1 (fun _ => 2) = FT.framedStableShortCircuitClosure 1 1 := by
    rw [FT.strandTwists_one, FT.strandTwistAut_zpow_two_hom, Category.assoc,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    exact (StableShortCircuitSanity.framedStableShortCircuitClosure_one 1).symm
  have h2 : 𝟙 (FT.of [true]) ≫ FT.strandTwists 1 0 = FT.framedStableShortCircuitClosure 1 1 := by
    rw [FT.strandTwists_zero]
    exact (Category.comp_id _).trans
      (StableShortCircuitSanity.framedStableShortCircuitClosure_one 1).symm
  rw [h1, h2]
  exact framed_closure_self 1 n 1

/-- The straight ribbon with one full right-handed turn is γ_n-equivalent to the straight strand
for every `n`. -/
theorem isGammaEquivalent_fullTwist_id (n : ℕ) :
    FT.IsGammaEquivalent 1 n (FT.twist.hom.app (FT.of [true])) (𝟙 (FT.of [true])) := by
  have h := (isGammaEquivalent_comp_strandTwists_left 1 n (fun _ => 1) (𝟙 (FT.of [true]))
    (𝟙 (FT.of [true]))).2 (isGammaEquivalent_of_framed (by
      have h1 := framed_closure_self 1 n 1
      rwa [StableShortCircuitSanity.framedStableShortCircuitClosure_one] at h1))
  have h3 : 𝟙 (FT.of [true]) ≫ FT.strandTwists 1 (fun _ => 1) =
      FT.twist.hom.app (FT.of [true]) := by
    rw [FT.strandTwists_one, zpow_one]
    exact Category.id_comp _
  rwa [h3] at h

/-- The closure of `σ₀² σ₁²`, in which neither full twist lies next to the arc that joins its
strands, is γ_2-equivalent to the straight strand. -/
theorem isGammaEquivalent_two_closure_σ_zero_sq_mul_σ_one_sq_id
    (β : ↥(PureBraidGroup ((2 * 1 + 1) * 1)))
    (hβ : β.1 = σ ⟨0, by norm_num⟩ ^ 2 * σ ⟨1, by norm_num⟩ ^ 2) :
    FT.IsGammaEquivalent 1 2
      (FT.framedStableShortCircuitClosure 1 (StablePureBraidGroup.of 1 1 β))
      (𝟙 (FT.of [true])) := by
  have h := isGammaEquivalent_of_framed (framed_two_closure_σ_zero_sq_mul_σ_one_sq β hβ)
  have h4 : (FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true])) ≫
      FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true]) =
      (𝟙 (FT.of [true]) ≫ FT.strandTwists 1 (fun _ => -2)) ≫ FT.strandTwists 1 (fun _ => -2) := by
    rw [FT.strandTwists_one, FT.strandTwistAut_zpow_neg_two_hom, Category.id_comp]
  rw [h4, isGammaEquivalent_comp_strandTwists_right,
    isGammaEquivalent_comp_strandTwists_right] at h
  exact h

/-! ### Two components, and none -/

/-- Two components. Two strands linked once are γ_1-equivalent to two straight strands. -/
theorem isGammaEquivalent_one_linked :
    FT.IsGammaEquivalent 2 1
      ((β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom)
      (𝟙 (FT.of [true, true])) :=
  isGammaEquivalent_of_framed framed_one_linked

/-- Two components. For `n ≥ 2`, γ_n-equivalent string links have the same linking scalar: the
entry, at two different colours of the two strands, of the matrix of the string link under a
ribbon functor to families of objects of a pointed category. -/
theorem linkingScalar_eq_of_isGammaEquivalent {n : ℕ} (hn : 2 ≤ n)
    {L₁ L₂ : FT.of [true, true] ⟶ FT.of [true, true]} (h : FT.IsGammaEquivalent 2 n L₁ L₂) :
    FT.linkingScalar L₁ = FT.linkingScalar L₂ :=
  h.linkingScalar_eq hn

/-- Two strands linked once are not γ_n-equivalent to two straight strands for `n ≥ 2`: their
linking scalars are `2` and `1`. -/
theorem not_isGammaEquivalent_linked_id {n : ℕ} (hn : 2 ≤ n) :
    ¬ FT.IsGammaEquivalent 2 n
      ((β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom)
      (𝟙 (FT.of [true, true])) :=
  FT.not_isGammaEquivalent_braiding_sq_id hn

/-- Two strands linked once are γ_n-equivalent to two straight strands exactly for `n ≤ 1`. -/
theorem isGammaEquivalent_linked_id_iff (n : ℕ) :
    FT.IsGammaEquivalent 2 n
      ((β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom)
      (𝟙 (FT.of [true, true])) ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    exact not_isGammaEquivalent_linked_id (by omega) h
  · intro hn
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact (isGammaEquivalent_zero_iff 2 _ _).2 isGammaEquivalent_one_linked
    · exact isGammaEquivalent_one_linked

/-- The framings play no role in this: for `n ≥ 2`, two strands linked once, with any full
turns added to the framings of the strands, are not γ_n-equivalent to two straight strands. -/
theorem not_isGammaEquivalent_linked_comp_strandTwists_id {n : ℕ} (hn : 2 ≤ n) (a : Fin 2 → ℤ) :
    ¬ FT.IsGammaEquivalent 2 n
      (((β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom) ≫
        FT.strandTwists 2 a)
      (𝟙 (FT.of [true, true])) := by
  rw [isGammaEquivalent_comp_strandTwists_left]
  exact not_isGammaEquivalent_linked_id hn

/-- For `n ≥ 2`, no chain of γ_n-equivalent string links joins two strands linked once to two
straight strands: the equivalence relation generated by γ_n-equivalence tells them apart. -/
theorem not_eqvGen_isGammaEquivalent_linked_id {n : ℕ} (hn : 2 ≤ n) :
    ¬ Relation.EqvGen (FT.IsGammaEquivalent 2 n)
      ((β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom)
      (𝟙 (FT.of [true, true])) :=
  FT.not_eqvGen_isGammaEquivalent_braiding_sq_id hn

/-! ### Stacking -/

/-- Pure braids on `m` strands, closed without bends, are string links, and stacking them is
compatible with γ_n-equivalence: when the quotients `β β'⁻¹` and `γ γ'⁻¹` lie in the `n`-th term
of the lower central series of the pure braid group, the string link of `γ` with that of `β` on
top is γ_n-equivalent to the string link of `γ'` with that of `β'` on top. -/
theorem isGammaEquivalent_comp_framedShortCircuitClosure_zero (m n : ℕ)
    (β β' γ γ' : ↥(PureBraidGroup ((2 * 0 + 1) * m)))
    (hβ : β * β'⁻¹ ∈
      (⊤ : Subgroup ↥(PureBraidGroup ((2 * 0 + 1) * m))).lowerCentralSeries (n - 1))
    (hγ : γ * γ'⁻¹ ∈
      (⊤ : Subgroup ↥(PureBraidGroup ((2 * 0 + 1) * m))).lowerCentralSeries (n - 1)) :
    FT.IsGammaEquivalent m n
      (FT.framedShortCircuitClosure m 0 γ ≫ FT.framedShortCircuitClosure m 0 β)
      (FT.framedShortCircuitClosure m 0 γ' ≫ FT.framedShortCircuitClosure m 0 β') := by
  rw [← ShortCircuitSanity.framedShortCircuitClosure_zero_mul,
    ← ShortCircuitSanity.framedShortCircuitClosure_zero_mul]
  refine isGammaEquivalent_of_framed
    ⟨StablePureBraidGroup.of m 0 (β * γ), StablePureBraidGroup.of m 0 (β' * γ'), rfl, rfl, ?_⟩
  have hN : ((⊤ : Subgroup ↥(PureBraidGroup ((2 * 0 + 1) * m))).lowerCentralSeries
      (n - 1)).Normal := inferInstance
  have h1 : β * γ * (β' * γ')⁻¹ = β * (γ * γ'⁻¹) * β⁻¹ * (β * β'⁻¹) := by group
  have h2 : β * γ * (β' * γ')⁻¹ ∈
      (⊤ : Subgroup ↥(PureBraidGroup ((2 * 0 + 1) * m))).lowerCentralSeries (n - 1) := by
    rw [h1]
    exact Subgroup.mul_mem _ (hN.conj_mem _ hγ β) hβ
  have h3 := Subgroup.mem_map_of_mem (StablePureBraidGroup.of m 0) h2
  rw [Subgroup.map_lowerCentralSeries, map_mul, map_inv] at h3
  exact Subgroup.lowerCentralSeries_mono (n - 1) le_top h3

/-- No component: only the empty tangle is γ_n-equivalent to anything, and to itself only. -/
theorem isGammaEquivalent_zero_components_iff (n : ℕ) (L₁ L₂ : FT.of [] ⟶ FT.of []) :
    FT.IsGammaEquivalent 0 n L₁ L₂ ↔ L₁ = 𝟙 (FT.of []) ∧ L₂ = 𝟙 (FT.of []) := by
  constructor
  · rintro ⟨a₁, a₂, x₁, x₂, h₁, h₂, -⟩
    rw [StableShortCircuitSanity.framedStableShortCircuitClosure_zero] at h₁ h₂
    exact ⟨((Category.comp_id L₁).symm.trans h₁.symm), ((Category.comp_id L₂).symm.trans h₂.symm)⟩
  · rintro ⟨rfl, rfl⟩
    have h := isGammaEquivalent_closure_self 0 n 1
    rwa [StableShortCircuitSanity.framedStableShortCircuitClosure_zero] at h

/-- γ_n-equivalence is the relation of two string links, framings forgotten, to be the values
`S x₁` and `S x₂` of the closure map on two stable pure braids whose quotient lies in the term
`γ_n P_∞`. -/
theorem isGammaEquivalent_iff_stableShortCircuitClosure (m n : ℕ)
    (L₁ L₂ : FT.of (List.replicate m true) ⟶ FT.of (List.replicate m true)) :
    FT.IsGammaEquivalent m n L₁ L₂ ↔
      ∃ x₁ x₂ : StablePureBraidGroup m,
        (FT.stableShortCircuitClosure m x₁).1 = FT.unframe L₁ ∧
          (FT.stableShortCircuitClosure m x₂).1 = FT.unframe L₂ ∧
            x₁ * x₂⁻¹ ∈ (⊤ : Subgroup (StablePureBraidGroup m)).lowerCentralSeries (n - 1) := by
  constructor
  · rintro ⟨a₁, a₂, x₁, x₂, h₁, h₂, hx⟩
    exact ⟨x₁, x₂, (FT.unframe_eq_unframe_iff.2 ⟨a₁, h₁.symm⟩).symm,
      (FT.unframe_eq_unframe_iff.2 ⟨a₂, h₂.symm⟩).symm, hx⟩
  · rintro ⟨x₁, x₂, h₁, h₂, hx⟩
    obtain ⟨a₁, e₁⟩ := FT.unframe_eq_unframe_iff.1 h₁.symm
    obtain ⟨a₂, e₂⟩ := FT.unframe_eq_unframe_iff.1 h₂.symm
    exact ⟨a₁, a₂, x₁, x₂, e₁.symm, e₂.symm, hx⟩

end TangleB.GammaEquivalenceSanity
