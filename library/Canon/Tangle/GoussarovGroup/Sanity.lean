/-
Tests of `TangleB.FT.GoussarovGroup`, the Goussarov groups of string links: the classes are those
of γ_{n+1}-equivalence and multiply by stacking, and they form a group; the framing plays no role;
`L_m(0)` is trivial, and so it is with no component; in `L_m(1)` the classes of the closures of
`x y` and of `y x` agree and in `L_m(2)` a double commutator does not change the class; the pure
braids on `m` strands multiply as the braids do; two strands linked once have a class that is not
the unit in `L_2(n)` for `n ≥ 1`; the groups form a tower.
-/
import Canon.Tangle.GoussarovGroup
import Canon.Tangle.StableShortCircuit.Sanity
import Canon.Lemmas.Tangle.GoussarovGroup
import Canon.Lemmas.Tangle.GoussarovInverse
import Canon.Lemmas.Tangle.GammaLinking

namespace TangleB.GoussarovGroupSanity

open CategoryTheory MonoidalCategory Braid Braid.BraidGroup

open scoped commutatorElement

variable {m n : ℕ}

/-! ### The set of classes with the induced product -/

/-- Every element of `L_m(n)` is the class of a string link. -/
theorem goussarovGroup_mk_surjective (m n : ℕ) :
    Function.Surjective (FT.GoussarovGroup.mk (m := m) (n := n)) :=
  fun a => Quotient.inductionOn a fun L => ⟨L, rfl⟩

/-- γ_{n+1}-equivalent string links have one class. -/
theorem goussarovGroup_mk_eq_of_isGammaEquivalent
    {L₁ L₂ : Set.range (FT.framedStableShortCircuitClosure m)}
    (h12 : FT.IsGammaEquivalent m (n + 1) L₁.1 L₂.1) :
    (FT.GoussarovGroup.mk L₁ : FT.GoussarovGroup m n) = FT.GoussarovGroup.mk L₂ :=
  Quotient.sound (Relation.EqvGen.rel _ _ h12)

/-- A string link that is `L₁` stacked on `L₂` has the product of their classes as its class. -/
theorem goussarovGroup_mk_of_eq_comp (L₁ L₂ L : Set.range (FT.framedStableShortCircuitClosure m))
    (hL : L.1 = L₂.1 ≫ L₁.1) :
    (FT.GoussarovGroup.mk L : FT.GoussarovGroup m n) =
      FT.GoussarovGroup.mk L₁ * FT.GoussarovGroup.mk L₂ :=
  congrArg FT.GoussarovGroup.mk (Subtype.ext hL)

/-- The closures of two stable pure braids whose quotient lies in the term `γ_{n+1} P_∞` of the
lower central series have the same class in `L_m(n)`. -/
theorem goussarovGroup_mk_closure_eq_of_mem {x y : StablePureBraidGroup m}
    (hxy : x * y⁻¹ ∈ (⊤ : Subgroup (StablePureBraidGroup m)).lowerCentralSeries n) :
    (FT.GoussarovGroup.mk ⟨_, Set.mem_range_self x⟩ : FT.GoussarovGroup m n) =
      FT.GoussarovGroup.mk ⟨_, Set.mem_range_self y⟩ :=
  goussarovGroup_mk_eq_of_isGammaEquivalent
    (FT.IsGammaEquivalent.of_framed ⟨x, y, rfl, rfl, hxy⟩)

/-- In `L_m(1)` the closures of `x y` and of `y x` have the same class: the quotient of the two
stable pure braids is a commutator. -/
theorem goussarovGroup_closure_mul_comm (x y : StablePureBraidGroup m) :
    (FT.GoussarovGroup.mk ⟨_, Set.mem_range_self (x * y)⟩ : FT.GoussarovGroup m 1) =
      FT.GoussarovGroup.mk ⟨_, Set.mem_range_self (y * x)⟩ := by
  refine goussarovGroup_mk_closure_eq_of_mem ?_
  have hc : x * y * (y * x)⁻¹ = ⁅x, y⁆ := by
    rw [commutatorElement_def, mul_inv_rev, mul_assoc, mul_assoc, mul_assoc]
  rw [hc]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

/-- In `L_m(2)` the closure of the product of a double commutator with `w` has the class of the
closure of `w`. -/
theorem goussarovGroup_closure_commutator_mul (x y z w : StablePureBraidGroup m) :
    (FT.GoussarovGroup.mk ⟨_, Set.mem_range_self (⁅⁅x, y⁆, z⁆ * w)⟩ : FT.GoussarovGroup m 2) =
      FT.GoussarovGroup.mk ⟨_, Set.mem_range_self w⟩ := by
  refine goussarovGroup_mk_closure_eq_of_mem ?_
  rw [mul_inv_cancel_right]
  exact Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
    (Subgroup.mem_top z)

/-! ### The classes form a group -/

/-- The theorem of Goussarov and Habiro: every class has an inverse. -/
theorem goussarovGroup_isUnit (a : FT.GoussarovGroup m n) : IsUnit a := by
  have inv : ∀ a : FT.GoussarovGroup m n, ∃ b, a * b = 1 := fun a => by
    obtain ⟨L, rfl⟩ := goussarovGroup_mk_surjective m n a
    obtain ⟨L', hL', h⟩ := FT.exists_comp_eqvGen_id n L.2
    exact ⟨FT.GoussarovGroup.mk ⟨L', hL'⟩, Quotient.sound h⟩
  obtain ⟨b, hb⟩ := inv a
  obtain ⟨c, hc⟩ := inv b
  exact ⟨⟨a, b, hb, (left_inv_eq_right_inv hb hc ▸ hc : b * a = 1)⟩, rfl⟩

/-- `L_m(n)` is a group with the product that stacking induces. -/
theorem goussarovGroup_exists_group (m n : ℕ) : ∃ G : Group (FT.GoussarovGroup m n),
    ∀ L₁ L₂ L : Set.range (FT.framedStableShortCircuitClosure m), L.1 = L₂.1 ≫ L₁.1 →
      FT.GoussarovGroup.mk L = G.mul (FT.GoussarovGroup.mk L₁) (FT.GoussarovGroup.mk L₂) :=
  ⟨groupOfIsUnit goussarovGroup_isUnit, goussarovGroup_mk_of_eq_comp⟩

/-! ### Pure braids on `m` strands -/

/-- Sending a pure braid on `m` strands to the class of its closure is a homomorphism. -/
theorem goussarovGroup_exists_monoidHom_pureBraid (m n : ℕ) :
    ∃ f : ↥(PureBraidGroup ((2 * 0 + 1) * m)) →* FT.GoussarovGroup m n, ∀ β,
      f β = FT.GoussarovGroup.mk ⟨_, Set.mem_range_self (StablePureBraidGroup.of m 0 β)⟩ := by
  refine ⟨⟨⟨fun β =>
    FT.GoussarovGroup.mk ⟨_, Set.mem_range_self (StablePureBraidGroup.of m 0 β)⟩, ?_⟩,
    fun β γ => goussarovGroup_mk_of_eq_comp _ _ _ ?_⟩, fun β => rfl⟩
  · refine congrArg FT.GoussarovGroup.mk (Subtype.ext ?_)
    show FT.framedStableShortCircuitClosure m (StablePureBraidGroup.of m 0 1) = _
    rw [map_one]
    exact FT.framedStableShortCircuitClosure_one m
  · show FT.framedStableShortCircuitClosure m (StablePureBraidGroup.of m 0 (β * γ)) = _
    rw [map_mul]
    exact StableShortCircuitSanity.framedStableShortCircuitClosure_of_zero_mul m β γ

/-! ### Values: `n = 0` and no component -/

/-- `L_m(0)` is trivial: all string links are γ_1-equivalent. -/
theorem goussarovGroup_subsingleton_zero (m : ℕ) : Subsingleton (FT.GoussarovGroup m 0) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨L₁, rfl⟩ := goussarovGroup_mk_surjective m 0 a
  obtain ⟨L₂, rfl⟩ := goussarovGroup_mk_surjective m 0 b
  exact goussarovGroup_mk_eq_of_isGammaEquivalent
    (FT.isGammaEquivalent_one_of_mem_range L₁.2 L₂.2)

/-- With no component the only string link is the empty one and the group is trivial. -/
theorem goussarovGroup_subsingleton_components_zero (n : ℕ) :
    Subsingleton (FT.GoussarovGroup 0 n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨_, x₁, rfl⟩, rfl⟩ := goussarovGroup_mk_surjective 0 n a
  obtain ⟨⟨_, x₂, rfl⟩, rfl⟩ := goussarovGroup_mk_surjective 0 n b
  refine congrArg FT.GoussarovGroup.mk (Subtype.ext ?_)
  exact (StableShortCircuitSanity.framedStableShortCircuitClosure_zero x₁).trans
    (StableShortCircuitSanity.framedStableShortCircuitClosure_zero x₂).symm

/-! ### Values: one component, the framing plays no role -/

/-- One component. The class of the strand with two kinks is the unit, for every `n`: it is the
trivial long knot, and the framing plays no role. -/
theorem goussarovGroup_mk_kinks : (FT.GoussarovGroup.mk
    ⟨FT.twist.inv.app (FT.of [true]) ≫ FT.twist.inv.app (FT.of [true]),
      FT.twist_inv_app_sq_mem_range_framedStableShortCircuitClosure⟩ : FT.GoussarovGroup 1 n) = 1 :=
  goussarovGroup_mk_eq_of_isGammaEquivalent (FT.isGammaEquivalent_twist_inv_app_sq_id (n + 1))

/-! ### Values: two components, strands linked once -/

/-- Two components. In `L_2(n)` with `n ≥ 1` the class of two strands linked once is not the
unit. -/
theorem goussarovGroup_linked_ne_one : (FT.GoussarovGroup.mk
    ⟨(β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom,
      FT.braiding_sq_mem_range_framedStableShortCircuitClosure⟩ :
      FT.GoussarovGroup 2 (n + 1)) ≠ 1 :=
  fun h => FT.not_eqvGen_isGammaEquivalent_braiding_sq_id (Nat.le_add_left 2 n) (Quotient.exact h)

/-- Two components. `L_2(n)` has more than one element for `n ≥ 1`. -/
theorem goussarovGroup_nontrivial_two (n : ℕ) : Nontrivial (FT.GoussarovGroup 2 (n + 1)) :=
  ⟨⟨_, 1, goussarovGroup_linked_ne_one⟩⟩

/-! ### The tower -/

/-- For `n' ≤ n` the group `L_m(n)` maps onto `L_m(n')` by a homomorphism that respects the
classes. -/
theorem goussarovGroup_exists_tower {n' : ℕ} (hn : n' ≤ n) :
    ∃ f : FT.GoussarovGroup m n →* FT.GoussarovGroup m n', Function.Surjective f ∧
      ∀ L, f (FT.GoussarovGroup.mk L) = FT.GoussarovGroup.mk L := by
  refine ⟨⟨⟨Quotient.map id fun L₁ L₂ h => ?_, rfl⟩, fun a b => ?_⟩, fun b => ?_, fun L => rfl⟩
  · exact Relation.EqvGen.mono
      (fun _ _ hab => FT.isGammaEquivalent_of_le (by omega) hab) _ _ h
  · induction a, b using Quotient.inductionOn₂ with
    | h L₁ L₂ => rfl
  · obtain ⟨L, rfl⟩ := goussarovGroup_mk_surjective m n' b
    exact ⟨FT.GoussarovGroup.mk L, rfl⟩

end TangleB.GoussarovGroupSanity
