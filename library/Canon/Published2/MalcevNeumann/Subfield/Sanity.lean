import Mathlib.Algebra.Group.Subgroup.Lattice
import Canon.Published2.MalcevNeumann.Basic.Sanity
import Canon.Published2.MalcevNeumann.Subfield

/-!
# Tests for the division ring of Malcev–Neumann series and its subfields

The subfield of a subgroup is the division ring of the series of that subgroup. The subfield of the
trivial subgroup are the constants.
-/

namespace Published2.MalcevNeumannTests

open Published2.MalcevNeumann

universe u v

variable {G : Type u} [Group G] {r : G → G → Prop} (h : Group.IsBiOrdering r) (k : Type v)
  [DivisionRing k]

/-- The elements of the group in the subfield of a subgroup are those of the subgroup. -/
theorem ofGroup_mem_subfield_iff (H : Subgroup G) (g : G) :
    (ofGroup h k g : Series h k) ∈ subfield h k H ↔ g ∈ H := by
  have hg : (ofGroup h k g : Series h k).coeff g = 1 :=
    Set.indicator_of_mem (Set.mem_singleton g) fun _ => 1
  refine ⟨fun hx => hx (Function.mem_support.2 (hg ▸ one_ne_zero)), fun hgH => ?_⟩
  exact Set.support_indicator_subset.trans (Set.singleton_subset_iff.2 hgH)

/-- For the integers, `t` does not belong to the subfield of the trivial subgroup. -/
theorem ofGroup_notMem_subfield_bot :
    (ofGroup (isBiOrdering_lt (Multiplicative ℤ)) ℚ (.ofAdd 1) : Series _ ℚ) ∉
      subfield (isBiOrdering_lt (Multiplicative ℤ)) ℚ ⊥ := by
  rw [ofGroup_mem_subfield_iff, Subgroup.mem_bot]
  exact fun e => one_ne_zero (α := ℤ) e

/-- The subfield of the trivial subgroup consists of the constants. -/
theorem mem_subfield_bot_iff (x : Series h k) :
    x ∈ subfield h k ⊥ ↔ x ∈ Set.range (constant h k) := by
  constructor
  · intro hx
    refine ⟨x.coeff 1, Series.ext (funext fun g => ?_)⟩
    by_cases hg : g = 1
    · subst hg
      exact Set.indicator_of_mem (Set.mem_singleton (1 : G)) fun _ => x.coeff 1
    · exact (Set.indicator_of_notMem hg fun _ => x.coeff 1).trans
        (Function.notMem_support.1 fun e => hg (hx e)).symm
  · rintro ⟨a, rfl⟩
    exact Set.support_indicator_subset

/-- The subfield of a subgroup is the ring of the series of the subgroup, for the restricted
ordering. -/
theorem exists_ringEquiv_subfield (H : Subgroup G)
    (hH : Group.IsBiOrdering fun a b : H => r a b) :
    ∃ e : Series hH k ≃+* subfield h k H, ∀ x (a : H), (e x : Series h k).coeff a = x.coeff a := by
  let ρ : subfield h k H →+* Series hH k :=
    { toFun := fun x => ⟨fun a => (x : Series h k).coeff a, Set.wellFoundedOn_image.1
        ((x : Series h k).wellFoundedOn_support.subset (Set.image_subset_iff.2 fun _ ha => ha))⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_one' := by
        ext a
        change Set.indicator {1} 1 (a : G) = Set.indicator {1} 1 a
        by_cases ha : a = 1
        · subst ha
          simp
        · simp [ha]
      map_mul' := fun x y => by
        classical
        ext a
        refine Eq.trans ?_ (finsum_subtype_eq_finsum_cond (f := fun b =>
          (x : Series h k).coeff b * (y : Series h k).coeff (b⁻¹ * a)) (· ∈ H)).symm
        refine finsum_congr fun b => ?_
        rw [finsum_eq_if]
        split_ifs with hb
        · rfl
        · exact (congrArg (· * _) (Function.notMem_support.1 fun e => hb (x.2 e))).trans
            (zero_mul _) }
  have hρ : Function.Bijective ρ := by
    refine ⟨fun x y hxy => Subtype.ext (Series.ext (funext fun a => ?_)), fun y => ?_⟩
    · by_cases ha : a ∈ H
      · exact congrFun (congrArg Series.coeff hxy) ⟨a, ha⟩
      · rw [Function.notMem_support.1 fun e => ha (x.2 e),
          Function.notMem_support.1 fun e => ha (y.2 e)]
    · refine ⟨⟨⟨Function.extend Subtype.val y.coeff 0, (Set.wellFoundedOn_image.2
        y.wellFoundedOn_support).subset Function.support_extend_zero_subset⟩, fun g hg => ?_⟩,
        Series.ext (funext fun a => Subtype.val_injective.extend_apply _ _ _)⟩
      obtain ⟨a, -, rfl⟩ := Function.support_extend_zero_subset hg
      exact a.2
  refine ⟨(RingEquiv.ofBijective ρ hρ).symm, fun x a => ?_⟩
  exact congrFun (congrArg Series.coeff ((RingEquiv.ofBijective ρ hρ).apply_symm_apply x)) a

/-- The group algebra of a bi-orderable group over a division ring embeds in a division ring. -/
theorem exists_divisionRing (hG : Group.IsBiOrderable G) :
    ∃ (D : Type (max u v)) (_ : DivisionRing D) (f : MonoidAlgebra k G →+* D),
      Function.Injective f := by
  obtain ⟨r, h⟩ := hG
  obtain ⟨f, hf, -⟩ := exists_ringHom_monoidAlgebra h k
  refine ⟨Series h k, inferInstance, f, fun x y hxy => MonoidAlgebra.ext (Finsupp.ext fun g => ?_)⟩
  rw [← hf, ← hf, hxy]

end Published2.MalcevNeumannTests
