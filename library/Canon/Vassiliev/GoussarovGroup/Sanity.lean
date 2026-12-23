/-
Tests for `Canon.Vassiliev.GoussarovGroup`: the Goussarov groups of knots.
-/
import Canon.Vassiliev.GoussarovGroup
import Canon.Vassiliev.NEquivalence.Sanity
import Canon.Lemmas.Braid.GammaGroup.Goussarov
import Canon.Lemmas.Knot.KnotTypeSum

/-!
# Tests for the Goussarov groups

* The set of classes: a group with a class map is the `n`-th Goussarov group exactly when the
  class map induces a bijection from the set of `n`-equivalence classes of knot types onto the
  group under which the class of a connected sum is the product of the classes.
* Values: the Goussarov groups `G_0` and `G_1` are trivial, the one-element group with the
  constant map being one; for `n ≥ 2` no constant map is a Goussarov group, the class of the
  trefoil is not the unit and the group is not trivial.
* Properties: the class of the trivial knot is the unit; the kernel is the set of `n`-trivial
  knot types; the group is commutative; every knot type has an inverse modulo `n`-trivial ones;
  the class map is a homomorphism from the monoid of knots.
* Uniqueness and the tower: two `n`-th Goussarov groups are isomorphic by exactly one isomorphism
  that respects the class maps, the property is carried along isomorphisms, and `G_n` maps onto
  `G_m` for `m ≤ n`.
* Existence: for every `n` some commutative group with a class map is the `n`-th Goussarov
  group, the theorem of Goussarov and Habiro that knots modulo `n`-equivalence form a group.
-/

namespace Vassiliev

namespace GoussarovGroupSanity

open scoped Manifold

open Knot

universe u v

variable {n m : ℕ} {G : Type u} [Group G] {G' : Type v} [Group G'] {c : KnotType → G}
  {c' : KnotType → G'}

/-! ### Properties -/

/-- The class of the trivial knot is the unit of the Goussarov group. -/
theorem map_unknot (h : IsGoussarovGroup n c) : c KnotType.unknot = 1 := by
  have h1 := h.map_sum _ _ _ (KnotType.isConnectedSum_unknot_right KnotType.unknot)
  exact left_eq_mul.1 h1

/-- The knot types whose class is the unit are the `n`-trivial ones: the kernel of the class map
is the term `Γ_{n+1} 𝒦` of the Goussarov filtration. -/
theorem apply_eq_one_iff (h : IsGoussarovGroup n c) {K : KnotType} :
    c K = 1 ↔ IsNTrivial n K := by
  rw [← map_unknot h]
  exact h.apply_eq_iff K KnotType.unknot

/-- A Goussarov group is commutative, the connected sum being commutative. -/
theorem mul_comm_of_isGoussarovGroup (h : IsGoussarovGroup n c) (x y : G) : x * y = y * x := by
  obtain ⟨K₁, rfl⟩ := h.surjective x
  obtain ⟨K₂, rfl⟩ := h.surjective y
  obtain ⟨K, hK⟩ := KnotType.exists_isConnectedSum K₁ K₂
  rw [← h.map_sum _ _ _ hK, ← h.map_sum _ _ _ hK.comm]

/-- Inverses in a Goussarov group are classes of knots: every knot type `K` has a knot type `K'`
such that the connected sum of `K` and `K'` is `n`-trivial. -/
theorem exists_isConnectedSum_isNTrivial (h : IsGoussarovGroup n c) (K : KnotType) :
    ∃ K' L, KnotType.IsConnectedSum K K' L ∧ IsNTrivial n L := by
  obtain ⟨K', hK'⟩ := h.surjective (c K)⁻¹
  obtain ⟨L, hL⟩ := KnotType.exists_isConnectedSum K K'
  refine ⟨K', L, hL, (apply_eq_one_iff h).1 ?_⟩
  rw [h.map_sum _ _ _ hL, hK', mul_inv_cancel]

/-- The class map of a Goussarov group is a homomorphism from the monoid of knots, onto the
group: the product of the group is induced by the connected sum. -/
theorem exists_monoidHom_knotMonoid (h : IsGoussarovGroup n c) :
    ∃ f : KnotMonoid →* G, Function.Surjective f ∧
      ∀ K : KnotType, f ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) = c K := by
  have hle : conGen KnotType.connectedSumRel ≤ Con.ker (FreeMonoid.lift c) := by
    refine Con.conGen_le.2 fun x y hxy => ?_
    rw [Con.ker_rel]
    rcases hxy with ⟨K₁, K₂, K, hK, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of,
        h.map_sum _ _ _ hK]
    · rw [FreeMonoid.lift_eval_of, map_one, map_unknot h]
  refine ⟨Con.lift _ (FreeMonoid.lift c) hle, fun x => ?_, fun K => ?_⟩
  · obtain ⟨K, rfl⟩ := h.surjective x
    exact ⟨((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid), by
      rw [Con.lift_coe, FreeMonoid.lift_eval_of]⟩
  · rw [Con.lift_coe, FreeMonoid.lift_eval_of]

/-! ### The set of classes -/

/-- The Goussarov group is the set of `n`-equivalence classes of knots with the induced product:
a group with a class map is the `n`-th Goussarov group exactly when the class map induces a
bijection from the quotient of the knot types by `n`-equivalence onto the group, under which the
class of a connected sum is the product of the classes of the summands. -/
theorem isGoussarovGroup_iff_exists_equiv :
    IsGoussarovGroup n c ↔ ∃ e : Quot (NEquivalent n) ≃ G, (∀ K, e (Quot.mk _ K) = c K) ∧
      ∀ K₁ K₂ K, KnotType.IsConnectedSum K₁ K₂ K →
        e (Quot.mk _ K) = e (Quot.mk _ K₁) * e (Quot.mk _ K₂) := by
  constructor
  · intro h
    have hbij : Function.Bijective
        (Quot.lift c fun a b hab => (h.apply_eq_iff a b).2 hab : Quot (NEquivalent n) → G) := by
      refine ⟨fun x y hxy => ?_, fun x => ?_⟩
      · induction x using Quot.ind with | _ a => ?_
        induction y using Quot.ind with | _ b => ?_
        exact Quot.sound ((h.apply_eq_iff a b).1 hxy)
      · obtain ⟨K, rfl⟩ := h.surjective x
        exact ⟨Quot.mk _ K, rfl⟩
    exact ⟨Equiv.ofBijective _ hbij, fun K => rfl, fun K₁ K₂ K hK => h.map_sum K₁ K₂ K hK⟩
  · rintro ⟨e, he, hmul⟩
    refine ⟨fun x => ?_, fun K₁ K₂ => ?_, fun K₁ K₂ K hK => ?_⟩
    · obtain ⟨q, rfl⟩ := e.surjective x
      induction q using Quot.ind with | _ K => ?_
      exact ⟨K, (he K).symm⟩
    · rw [← he K₁, ← he K₂, e.apply_eq_iff_eq, Quot.eq,
        (NEquivalenceSanity.equivalence_nEquivalent n).eqvGen_iff]
    · rw [← he K, ← he K₁, ← he K₂]
      exact hmul K₁ K₂ K hK

/-! ### Values -/

/-- The Goussarov groups `G_0` and `G_1` are trivial: all knots are `1`-equivalent. -/
theorem subsingleton_of_le_one (hn : n ≤ 1) (h : IsGoussarovGroup n c) : Subsingleton G := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨K₁, rfl⟩ := h.surjective x
  obtain ⟨K₂, rfl⟩ := h.surjective y
  exact (h.apply_eq_iff K₁ K₂).2
    (NEquivalenceSanity.nEquivalent_of_le hn (NEquivalenceSanity.nEquivalent_one K₁ K₂))

/-- The one-element group, with the constant map, is the Goussarov group `G_n` for `n ≤ 1`. -/
theorem isGoussarovGroup_unit_of_le_one (hn : n ≤ 1) :
    IsGoussarovGroup n fun _ : KnotType => () :=
  ⟨fun _ => ⟨KnotType.unknot, rfl⟩, fun K₁ K₂ => ⟨fun _ =>
    NEquivalenceSanity.nEquivalent_of_le hn (NEquivalenceSanity.nEquivalent_one K₁ K₂),
    fun _ => rfl⟩, fun _ _ _ _ => rfl⟩

/-- For `n ≥ 2` the class of the left trefoil in a Goussarov group `G_n` is not the unit: an
invariant of order two tells the trefoil from the trivial knot. -/
theorem apply_leftTrefoil_ne_one (hn : 2 ≤ n) (h : IsGoussarovGroup n c) :
    c leftTrefoil.knotType ≠ 1 := fun h1 =>
  NEquivalenceSanity.not_nEquivalent_leftTrefoil_unknot hn ((apply_eq_one_iff h).1 h1)

/-- For `n ≥ 2` no constant map is a Goussarov group `G_n`; in particular the one-element group
is not one. -/
theorem not_isGoussarovGroup_const (hn : 2 ≤ n) (g : G) :
    ¬ IsGoussarovGroup n fun _ : KnotType => g := fun h =>
  apply_leftTrefoil_ne_one hn h (map_unknot h)

/-- For `n ≥ 2` a Goussarov group `G_n` has more than one element. -/
theorem nontrivial_of_two_le (hn : 2 ≤ n) (h : IsGoussarovGroup n c) : Nontrivial G :=
  ⟨⟨c leftTrefoil.knotType, 1, apply_leftTrefoil_ne_one hn h⟩⟩

/-! ### Uniqueness and the tower -/

/-- The Goussarov groups form a tower: for `m ≤ n` the group `G_n` maps onto the group `G_m` by a
homomorphism that respects the class maps. -/
theorem exists_monoidHom_of_le (hmn : m ≤ n) (h : IsGoussarovGroup n c)
    (h' : IsGoussarovGroup m c') :
    ∃ f : G →* G', Function.Surjective f ∧ ∀ K, f (c K) = c' K := by
  have hf : ∀ K, c' (h.surjective (c K)).choose = c' K := fun K =>
    (h'.apply_eq_iff _ _).2 (NEquivalenceSanity.nEquivalent_of_le hmn
      ((h.apply_eq_iff _ _).1 (h.surjective (c K)).choose_spec))
  refine ⟨⟨⟨fun x => c' (h.surjective x).choose, ?_⟩, fun x y => ?_⟩, fun y => ?_, hf⟩
  · rw [← map_unknot h, hf, map_unknot h']
  · obtain ⟨K₁, rfl⟩ := h.surjective x
    obtain ⟨K₂, rfl⟩ := h.surjective y
    obtain ⟨K, hK⟩ := KnotType.exists_isConnectedSum K₁ K₂
    show c' (h.surjective (c K₁ * c K₂)).choose =
      c' (h.surjective (c K₁)).choose * c' (h.surjective (c K₂)).choose
    rw [← h.map_sum _ _ _ hK, hf, hf, hf, h'.map_sum _ _ _ hK]
  · obtain ⟨K, rfl⟩ := h'.surjective y
    exact ⟨c K, hf K⟩

/-- The Goussarov group is unique: two `n`-th Goussarov groups are isomorphic by exactly one
isomorphism that respects the class maps. -/
theorem existsUnique_mulEquiv (h : IsGoussarovGroup n c) (h' : IsGoussarovGroup n c') :
    ∃! e : G ≃* G', ∀ K, e (c K) = c' K := by
  obtain ⟨f, -, hf⟩ := exists_monoidHom_of_le le_rfl h h'
  obtain ⟨g, -, hg⟩ := exists_monoidHom_of_le le_rfl h' h
  have hgf : g.comp f = MonoidHom.id G := MonoidHom.ext fun x => by
    obtain ⟨K, rfl⟩ := h.surjective x
    rw [MonoidHom.comp_apply, hf, hg, MonoidHom.id_apply]
  have hfg : f.comp g = MonoidHom.id G' := MonoidHom.ext fun y => by
    obtain ⟨K, rfl⟩ := h'.surjective y
    rw [MonoidHom.comp_apply, hg, hf, MonoidHom.id_apply]
  refine ⟨f.toMulEquiv g hgf hfg, hf, fun e he => MulEquiv.ext fun x => ?_⟩
  obtain ⟨K, rfl⟩ := h.surjective x
  rw [he]
  exact (hf K).symm

/-- The property is carried along isomorphisms of groups. -/
theorem isGoussarovGroup_comp_mulEquiv (h : IsGoussarovGroup n c) (e : G ≃* G') :
    IsGoussarovGroup n fun K => e (c K) :=
  ⟨e.surjective.comp h.surjective, fun K₁ K₂ => by
    rw [e.apply_eq_iff_eq]
    exact h.apply_eq_iff K₁ K₂, fun K₁ K₂ K hK => by rw [h.map_sum _ _ _ hK, map_mul]⟩

/-! ### Existence -/

/-- The `n`-th Goussarov group exists for every `n`: some commutative group, with a class map
from the knot types, is the `n`-th Goussarov group.  With `existsUnique_mulEquiv` this makes
`G_n` a group determined up to a unique isomorphism that respects the class maps. -/
theorem exists_isGoussarovGroup (n : ℕ) :
    ∃ (G : Type) (_ : CommGroup G) (c : KnotType → G), IsGoussarovGroup n c :=
  _root_.Vassiliev.exists_isGoussarovGroup n

end GoussarovGroupSanity

end Vassiliev
