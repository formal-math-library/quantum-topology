/-
Tests for Brunnian braids.
-/
import Canon.Published2.PureBraid.Brunnian
import Canon.Braid.ErasingStrand.Sanity
import Canon.Lemmas.Links2.PureBraid.Convex
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Tests for `Published2.PureBraid.brunnian`

* A braid is Brunnian when it becomes trivial on pulling out any strand (`mem_brunnian_iff`), and
  the remaining strands may be labelled in any way (`map_pullOut_eq_one_iff`).  For the last strand
  of a braid of the official pure braid group this is the official erasing of that strand
  (`pullOut_last_eq_one_iff`).
* All pure braids of the plane on two strands are Brunnian (`brunnian_two`).  On three strands some
  are not trivial (`brunnian_three_ne_bot`), but a braid on two strands with a third, straight
  strand is Brunnian only if it is trivial (`adjoinStrand_not_brunnian`, `brunnian_three_ne_top`).
* The Brunnian braids form a normal subgroup (`normal_brunnian`), and commutators of braids which
  are killed by complementary strands are Brunnian (`commutator_mem_brunnian`).
-/

namespace Published2.PureBraid.BrunnianTests

open Function MulOpposite Braid Braid.ConfigPureBraidGroup

section General

variable {ι X : Type*} [TopologicalSpace X] {x : TopCat.configurationSpace ι X}

/-- Property: a braid is Brunnian when it becomes trivial on pulling out any strand. -/
theorem mem_brunnian_iff {β : FundamentalGroup (TopCat.configurationSpace ι X) x} :
    β ∈ brunnian x ↔ ∀ i, FundamentalGroup.map (pullOut i) x β = 1 := by
  rw [brunnian, Subgroup.mem_iInf]
  rfl

/-- Property: the Brunnian braids form a normal subgroup. -/
theorem normal_brunnian : (brunnian x).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

/-- Property: a commutator is Brunnian if pulling out any strand kills one of its two entries. -/
theorem commutator_mem_brunnian {β γ : FundamentalGroup (TopCat.configurationSpace ι X) x}
    (h : ∀ i, FundamentalGroup.map (pullOut i) x β = 1 ∨ FundamentalGroup.map (pullOut i) x γ = 1) :
    β * γ * β⁻¹ * γ⁻¹ ∈ brunnian x := by
  refine mem_brunnian_iff.2 fun i => ?_
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  rcases h i with h | h <;> rw [h] <;> group

/-- A loop which is null-homotopic after a map is so after a further map. -/
theorem map_comp_eq_one {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : C(X, Y)}
    (g : C(Y, Z)) {y : X} {β : FundamentalGroup X y} (h : FundamentalGroup.map f y β = 1) :
    FundamentalGroup.map (g.comp f) y β = 1 := by
  have h1 := congrArg (FundamentalGroup.map g (f y)) h
  rw [map_one] at h1
  refine Eq.trans ?_ h1
  induction β using Path.Homotopic.Quotient.ind with
  | mk γ => rfl

/-- Changing the labels of the points: the points `w (f k)` of a configuration `w`. -/
def relabel {κ : Type*} (f : κ ↪ ι) :
    C(TopCat.configurationSpace ι X, TopCat.configurationSpace κ X) where
  toFun w := ⟨fun k => w.1 (f k), w.2.comp f.injective⟩
  continuous_toFun := continuous_induced_rng.2
    (continuous_pi fun k => (continuous_apply (f k)).comp continuous_induced_dom)

/-- Property: the remaining points may have any labels.  If `f` is a bijection of `κ` with the
labels other than `i`, then pulling out the strand `i` is the same as passing to the points `w (f
k)`. -/
theorem map_pullOut_eq_one_iff {κ : Type*} {i : ι} (f : κ ↪ ι) (hf : ∀ j, j ≠ i → j ∈ Set.range f)
    (hi : i ∉ Set.range f) {β : FundamentalGroup (TopCat.configurationSpace ι X) x} :
    FundamentalGroup.map (pullOut i) x β = 1 ↔ FundamentalGroup.map (relabel f) x β = 1 := by
  constructor
  · exact map_comp_eq_one (f := pullOut i) (relabel ⟨fun k => ⟨f k, fun h => hi ⟨k, h⟩⟩,
      fun k l h => f.injective (congrArg Subtype.val h)⟩)
  · intro h
    have hg (j : {j // j ≠ i}) : f (hf j j.2).choose = j := (hf j j.2).choose_spec
    let g : {j // j ≠ i} ↪ κ := ⟨fun j => (hf j j.2).choose, fun j l h => Subtype.ext (by
      rw [← hg j, ← hg l]; exact congrArg f h)⟩
    have h1 := map_comp_eq_one (relabel (X := X) g) h
    have h2 : (relabel (X := X) g).comp (relabel f) = pullOut i :=
      ContinuousMap.ext fun w => Subtype.ext (funext fun j => congrArg w.1 (hg j))
    rwa [h2] at h1

end General

/-- Property.  Pulling out the last strand is the erasing of the last strand of the official pure
braid group. -/
theorem pullOut_last_eq_one_iff (m : ℕ)
    (β : FundamentalGroup (TopCat.configurationSpace (Fin (m + 1)) ℂ) (orderedBase (m + 1))) :
    FundamentalGroup.map (pullOut (Fin.last m)) (orderedBase (m + 1)) β = 1 ↔
      eraseStrand m (op β) = 1 := by
  have h1 : eraseStrand m (op β) =
      op (FundamentalGroup.map (relabel Fin.castSuccEmb) (orderedBase (m + 1)) β) := by
    induction β using Path.Homotopic.Quotient.ind with
    | mk γ =>
      simp only [eraseStrand, MonoidHom.op, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk,
        comp_apply, unop_op, FundamentalGroup.mapOfEq_apply]
      rfl
  rw [map_pullOut_eq_one_iff Fin.castSuccEmb (fun j hj => ⟨j.castPred hj, j.castSucc_castPred hj⟩)
    (by rintro ⟨k, hk⟩; exact k.castSucc_ne_last hk), h1]
  exact (op_eq_one_iff _).symm

/-- The loops of two points of the plane commute. -/
theorem mul_comm_of_two (y : TopCat.configurationSpace (Fin 2) ℂ)
    (β γ : FundamentalGroup (TopCat.configurationSpace (Fin 2) ℂ) y) : β * γ = γ * β := by
  have : PathConnectedSpace (TopCat.configurationSpace (Fin 2) ℂ) :=
    ConfigurationSpace.pathConnectedSpace 2
  have h := ConfigPureBraidGroup.subsingleton_one
  obtain ⟨g⟩ := ConfigPureBraidGroup.nonempty_freeGroup_mulEquiv_ker 1
  have e : FundamentalGroup (TopCat.configurationSpace (Fin 2) ℂ) y ≃*
      FundamentalGroup (TopCat.configurationSpace (Fin 2) ℂ) (orderedBase 2) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _
  have hc (a b : ConfigPureBraidGroup 2) : a * b = b * a := by
    have h1 (a : ConfigPureBraidGroup 2) : a ∈ (eraseStrand 1).ker := Subsingleton.elim _ _
    obtain ⟨a', ha⟩ := g.surjective ⟨a, h1 a⟩
    obtain ⟨b', hb⟩ := g.surjective ⟨b, h1 b⟩
    have h2 : a' * b' = b' * a' :=
      FreeGroup.mulEquivIntOfUnique.injective (by rw [map_mul, map_mul, mul_comm])
    have h3 := congrArg (fun c => (g c : ConfigPureBraidGroup 2)) h2
    simpa [ha, hb] using h3
  refine e.injective (op_injective ?_)
  rw [map_mul, map_mul]
  exact hc (op (e γ)) (op (e β))

/-- Example: two strands.  Every pure braid on two strands is Brunnian, and some are not trivial. -/
theorem brunnian_two : brunnian (orderedBase 2) = ⊤ ∧ brunnian (orderedBase 2) ≠ ⊥ := by
  have h : brunnian (orderedBase 2) = ⊤ := by
    refine eq_top_iff.2 fun β _ => mem_brunnian_iff.2 fun i => ?_
    have : Subsingleton {j : Fin 2 // j ≠ i} := ⟨by revert i; decide⟩
    induction β using Path.Homotopic.Quotient.ind with
    | mk p =>
      exact eq_one_of_convex convex_univ (fun w _ => injective_of_subsingleton w)
        (p.map (pullOut i).continuous) fun _ => Set.mem_univ _
  refine ⟨h, fun h' => ?_⟩
  obtain ⟨x, hx⟩ := ErasingStrandSanity.fibreHom_one_ne_one
  refine hx (unop_injective ?_)
  have h1 : (fibreHom 1 x).unop ∈ brunnian (orderedBase 2) := h ▸ Subgroup.mem_top _
  rwa [h', Subgroup.mem_bot] at h1

/-- Non-example: a pure braid on two strands with a third, straight strand is not Brunnian, unless
it is trivial. -/
theorem adjoinStrand_not_brunnian {x : ConfigPureBraidGroup 2} (hx : x ≠ 1) :
    (adjoinStrand 2 x).unop ∉ brunnian (orderedBase 3) := by
  intro h
  refine hx ?_
  rw [← ErasingStrandSanity.eraseStrand_adjoinStrand 2 x]
  exact (pullOut_last_eq_one_iff 2 _).1 (mem_brunnian_iff.1 h (Fin.last 2))

/-- Non-example: not every pure braid on three strands is Brunnian. -/
theorem brunnian_three_ne_top : brunnian (orderedBase 3) ≠ ⊤ := by
  intro h
  obtain ⟨x, hx⟩ := ErasingStrandSanity.fibreHom_one_ne_one
  exact adjoinStrand_not_brunnian hx (h ▸ Subgroup.mem_top _)

/-- Example: there are Brunnian braids on three strands which are not trivial. -/
theorem brunnian_three_ne_bot : brunnian (orderedBase 3) ≠ ⊥ := by
  -- two braids in which the last strand moves around the others, and which do not commute
  obtain ⟨g⟩ := ConfigPureBraidGroup.nonempty_freeGroup_mulEquiv_ker 2
  let β := (g (FreeGroup.of 0)).1.unop
  let γ := (g (FreeGroup.of 1)).1.unop
  have hne : β * γ * β⁻¹ * γ⁻¹ ≠ 1 := by
    intro h
    have h1 : op (β * γ) = op (γ * β) :=
      congrArg op (by rw [← mul_inv_eq_one, mul_inv_rev, ← mul_assoc, h])
    have h2 : FreeGroup.of (1 : Fin 2) * FreeGroup.of 0 = FreeGroup.of 0 * FreeGroup.of 1 :=
      g.injective (by rw [map_mul, map_mul]; exact Subtype.ext h1)
    revert h2
    decide
  intro h
  refine hne ((Subgroup.mem_bot).1 (h ▸ mem_brunnian_iff.2 fun i => ?_))
  -- two strands remain, and their braids commute
  rw [map_pullOut_eq_one_iff (Fin.succAboveEmb i) (fun j hj => Fin.exists_succAbove_eq hj)
    (by rintro ⟨k, hk⟩; exact i.succAbove_ne k hk), map_mul, map_mul, map_mul, map_inv, map_inv,
    mul_comm_of_two _ (FundamentalGroup.map _ _ β)]
  group

end Published2.PureBraid.BrunnianTests
