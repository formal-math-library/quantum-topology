/-
Tests for principal bundles with a right action.
-/
import Canon.Topology.FiberBundle.RightPrincipal
import Canon.Topology.FiberBundle.Principal
import Canon.Topology.PrincipalBundle
import Canon.Lemmas.Topology.PrincipalBundle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Tests for principal bundles with a right action

Agreement with `IsPrincipalBundle`, the same notion for the left action `g • p = p · g⁻¹`, and
with the bundled `PrincipalBundle`.  Examples: a group over a point, acting on itself by right
multiplication; the product `B × G`; the covering `ℝ → ℝ / ℤ` of the circle.  Properties: the
projection is invariant and surjective, the action is free and transitive on the fibres, and two
local trivialisations of the bundle differ over a point of the base by a left translation of
the group, which is the structure group of the source.  Non-examples: the identity map of a
nontrivial group, and a map with a fibre of one point.
-/

namespace IsRightPrincipalBundleSanity

open MulOpposite

variable {G : Type*} [Group G] [TopologicalSpace G] {P B : Type*} [TopologicalSpace P]
  [TopologicalSpace B]

/-- A principal bundle for a right action is a principal bundle, in the sense of
`IsPrincipalBundle`, for the left action `g • p = p · g⁻¹`, and conversely. -/
theorem isRightPrincipalBundle_iff_isPrincipalBundle [MulAction Gᵐᵒᵖ P] (π : P → B) :
    IsRightPrincipalBundle G π ↔
      @IsPrincipalBundle G _ _ P B _ _
        (MulAction.compHom P (MulEquiv.inv' G).toMonoidHom) π := by
  constructor
  · intro h b
    obtain ⟨e, hb, he⟩ := h b
    exact ⟨e, hb, fun p hp g => he p hp g⁻¹⟩
  · intro h b
    obtain ⟨e, hb, he⟩ := h b
    refine ⟨e, hb, fun p hp g => ?_⟩
    have h1 := he p hp g⁻¹
    rw [inv_inv] at h1
    have h2 : (MulAction.compHom P (MulEquiv.inv' G).toMonoidHom).toSMul.smul g⁻¹ p =
        op g • p := by
      change op g⁻¹⁻¹ • p = op g • p
      rw [inv_inv]
    rw [← h2]
    exact h1

/-- A principal bundle for a left action, in the sense of `IsPrincipalBundle`, is a principal
bundle for the right action `p · g = g⁻¹ • p`. -/
theorem isRightPrincipalBundle_of_isPrincipalBundle [MulAction G P] {π : P → B}
    (h : IsPrincipalBundle G π) :
    @IsRightPrincipalBundle G _ _ P B _ _
      (MulAction.compHom P (MulEquiv.inv' G).symm.toMonoidHom) π := by
  intro b
  obtain ⟨e, hb, he⟩ := h b
  refine ⟨e, hb, fun p hp g => ?_⟩
  have h1 := he p hp g⁻¹
  rw [inv_inv] at h1
  exact h1

/-- The projection of a bundled `PrincipalBundle` is a principal bundle for the right action
of the group on its total space. -/
theorem isRightPrincipalBundle_proj (Q : PrincipalBundle G B) :
    IsRightPrincipalBundle G Q.proj := by
  intro b
  obtain ⟨e, hb, he⟩ := Q.exists_trivialization b
  refine ⟨e, hb, fun p hp g => ?_⟩
  have hmem : op g • p ∈ e.source := by
    rw [e.mem_source, Q.proj_smul]
    exact e.mem_source.mp hp
  refine ⟨hmem, Prod.ext ?_ (he p hp g)⟩
  rw [e.coe_fst hmem, Q.proj_smul, e.coe_fst hp]

/-- The projection of a principal bundle is invariant under the group. -/
theorem map_smul [MulAction Gᵐᵒᵖ P] {π : P → B} (h : IsRightPrincipalBundle G π) (g : G)
    (p : P) : π (op g • p) = π p := by
  obtain ⟨e, hb, he⟩ := h (π p)
  have hp : p ∈ e.source := e.mem_source.mpr hb
  obtain ⟨hgp, heq⟩ := he p hp g
  rw [← e.coe_fst hgp, heq, e.coe_fst hp]

/-- The group acts freely on the total space of a principal bundle. -/
theorem eq_one_of_smul_eq [MulAction Gᵐᵒᵖ P] {π : P → B} (h : IsRightPrincipalBundle G π)
    {g : G} {p : P} (hg : op g • p = p) : g = 1 := by
  obtain ⟨e, hb, he⟩ := h (π p)
  have hp : p ∈ e.source := e.mem_source.mpr hb
  have heq := (he p hp g).2
  rw [hg] at heq
  have h2 : (e p).2 = (e p).2 * g := congrArg Prod.snd heq
  exact mul_eq_left.mp h2.symm

/-- The group acts transitively on each fibre of a principal bundle. -/
theorem exists_smul_eq [MulAction Gᵐᵒᵖ P] {π : P → B} (h : IsRightPrincipalBundle G π)
    {p q : P} (hpq : π p = π q) : ∃ g : G, op g • p = q := by
  obtain ⟨e, hb, he⟩ := h (π p)
  have hp : p ∈ e.source := e.mem_source.mpr hb
  have hq : q ∈ e.source := e.mem_source.mpr (hpq ▸ hb)
  obtain ⟨hgp, heq⟩ := he p hp (((e p).2)⁻¹ * (e q).2)
  refine ⟨((e p).2)⁻¹ * (e q).2, e.injOn hgp hq ?_⟩
  change e _ = e q
  rw [heq, mul_inv_cancel_left, e.coe_fst hp, hpq, e.mk_proj_snd hq]

/-- The projection of a principal bundle is surjective. -/
theorem surjective [MulAction Gᵐᵒᵖ P] {π : P → B} (h : IsRightPrincipalBundle G π) :
    Function.Surjective π := by
  intro b
  obtain ⟨e, hb, -⟩ := h b
  exact ⟨e.toOpenPartialHomeomorph.symm (b, 1), e.proj_symm_apply' hb⟩

/-- For a topological group the right action on the total space of a principal bundle is
jointly continuous. -/
theorem continuousSMul [IsTopologicalGroup G] [MulAction Gᵐᵒᵖ P] {π : P → B}
    (h : IsRightPrincipalBundle G π) : ContinuousSMul Gᵐᵒᵖ P := by
  have h' := (isRightPrincipalBundle_iff_isPrincipalBundle π).mp h
  have hc := @IsPrincipalBundle.continuousSMul G _ _ P B _ _
    (MulAction.compHom P (MulEquiv.inv' G).toMonoidHom) π _ _ h'
  refine ⟨?_⟩
  have h1 : Continuous fun q : Gᵐᵒᵖ × P => ((unop q.1)⁻¹, q.2) :=
    ((continuous_unop.comp continuous_fst).inv).prodMk continuous_snd
  have h2 := hc.continuous_smul.comp h1
  refine h2.congr fun q => ?_
  change op ((unop q.1)⁻¹)⁻¹ • q.2 = q.1 • q.2
  rw [inv_inv, op_unop]

/-- Two local trivialisations that carry the action to right multiplication differ over each
point of the base by a left translation of the group: the structure group of a principal
bundle is the group acting on itself by left translations. -/
theorem exists_forall_snd_eq_mul [MulAction Gᵐᵒᵖ P] {π : P → B}
    (e e' : Bundle.Trivialization G π)
    (he : ∀ p ∈ e.source, ∀ g : G,
      op g • p ∈ e.source ∧ e (op g • p) = ((e p).1, (e p).2 * g))
    (he' : ∀ p ∈ e'.source, ∀ g : G,
      op g • p ∈ e'.source ∧ e' (op g • p) = ((e' p).1, (e' p).2 * g))
    {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) :
    ∃ a : G, ∀ p : P, π p = b → (e' p).2 = a * (e p).2 := by
  have hπ₀ : π (e.toOpenPartialHomeomorph.symm (b, 1)) = b := e.proj_symm_apply' hb
  have h₀ : e.toOpenPartialHomeomorph.symm (b, 1) ∈ e.source :=
    e.mem_source.mpr (by rw [hπ₀]; exact hb)
  have h₀' : e.toOpenPartialHomeomorph.symm (b, 1) ∈ e'.source :=
    e'.mem_source.mpr (by rw [hπ₀]; exact hb')
  refine ⟨(e' (e.toOpenPartialHomeomorph.symm (b, 1))).2 *
    ((e (e.toOpenPartialHomeomorph.symm (b, 1))).2)⁻¹, fun p hp => ?_⟩
  have hps : p ∈ e.source := e.mem_source.mpr (by rw [hp]; exact hb)
  have hg : op (((e (e.toOpenPartialHomeomorph.symm (b, 1))).2)⁻¹ * (e p).2) •
      e.toOpenPartialHomeomorph.symm (b, 1) = p := by
    obtain ⟨hgp, heq⟩ := he _ h₀ (((e (e.toOpenPartialHomeomorph.symm (b, 1))).2)⁻¹ * (e p).2)
    refine e.injOn hgp hps ?_
    change e _ = e p
    rw [heq, mul_inv_cancel_left, e.coe_fst h₀, hπ₀, ← hp, e.mk_proj_snd hps]
  rw [← hg, (he' _ h₀' _).2, (he _ h₀ _).2]
  simp [mul_assoc]

/-- The structure group of a principal bundle is the group acting on itself by left
translations: around every point of the base there is a local trivialisation `e` that carries
the action to right multiplication, and every other such trivialisation differs from `e` over
the point by a left translation of the group. -/
theorem exists_trivialization_forall_snd_eq_mul [MulAction Gᵐᵒᵖ P] {π : P → B}
    (h : IsRightPrincipalBundle G π) (b : B) :
    ∃ e : Bundle.Trivialization G π, b ∈ e.baseSet ∧
      ∀ e' : Bundle.Trivialization G π, b ∈ e'.baseSet →
        (∀ p ∈ e'.source, ∀ g : G,
          op g • p ∈ e'.source ∧ e' (op g • p) = ((e' p).1, (e' p).2 * g)) →
        ∃ a : G, ∀ p : P, π p = b → (e' p).2 = a * (e p).2 := by
  obtain ⟨e, hb, he⟩ := h b
  exact ⟨e, hb, fun e' hb' he' => exists_forall_snd_eq_mul e e' he he' hb hb'⟩

/-- A space with a homeomorphism onto `B × G` that carries the action to right multiplication
on the second factor is a principal bundle over `B`: the trivial bundle. -/
theorem isRightPrincipalBundle_of_homeomorph [MulAction Gᵐᵒᵖ P] (f : P ≃ₜ B × G)
    (hf : ∀ (g : G) (p : P), f (op g • p) = ((f p).1, (f p).2 * g)) :
    IsRightPrincipalBundle G (fun p => (f p).1) := fun b =>
  ⟨{ toOpenPartialHomeomorph := f.toOpenPartialHomeomorph
     baseSet := Set.univ
     open_baseSet := isOpen_univ
     source_eq := rfl
     target_eq := by simp
     proj_toFun := fun _ _ => rfl }, Set.mem_univ b, fun p _ g => ⟨Set.mem_univ _, hf g p⟩⟩

/-- A group acting on itself by right multiplication is a principal bundle over a point. -/
theorem isRightPrincipalBundle_self (G : Type*) [Group G] [TopologicalSpace G] :
    IsRightPrincipalBundle G (fun _ : G => PUnit.unit) :=
  isRightPrincipalBundle_of_homeomorph (Homeomorph.punitProd G).symm fun _ _ => rfl

/-- The group `ℤˣ` with two elements, acting on itself by right multiplication, is a principal
bundle over a point. -/
theorem isRightPrincipalBundle_self_units :
    IsRightPrincipalBundle ℤˣ (fun _ : ℤˣ => PUnit.unit) :=
  isRightPrincipalBundle_self ℤˣ

/-- The covering `ℝ → ℝ / ℤ` of the circle is a principal bundle for the group of the
translations by integers, with the discrete topology, acting by `t · n = t - n`. -/
theorem isRightPrincipalBundle_addCircle_coe :
    @IsRightPrincipalBundle (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) _ _ ℝ
      UnitAddCircle _ _
      (MulAction.compHom ℝ
        (MulEquiv.inv' (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))).symm.toMonoidHom)
      ((↑) : ℝ → UnitAddCircle) :=
  isRightPrincipalBundle_of_isPrincipalBundle
    ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _).isPrincipalBundle

/-- The identity map of a nontrivial group acting on itself by right multiplication is not a
principal bundle: it is not invariant. -/
theorem not_isRightPrincipalBundle_id (G : Type*) [Group G] [TopologicalSpace G]
    [Nontrivial G] : ¬ IsRightPrincipalBundle G (id : G → G) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 : op g • (1 : G) = 1 := map_smul h g 1
  rw [op_smul_eq_mul, one_mul] at h1
  exact hg h1

/-- The identity map of the group `ℤˣ` with two elements, acting on itself by right
multiplication, is not a principal bundle. -/
theorem not_isRightPrincipalBundle_id_units : ¬ IsRightPrincipalBundle ℤˣ (id : ℤˣ → ℤˣ) := by
  have hnt : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  exact not_isRightPrincipalBundle_id ℤˣ

/-- A map with a fibre of one point is not a principal bundle for a nontrivial group: each
fibre of a principal bundle is a copy of the group. -/
theorem not_isRightPrincipalBundle_of_fibre [Nontrivial G] [MulAction Gᵐᵒᵖ P] {π : P → B}
    (p : P) (hp : ∀ q : P, π q = π p → q = p) : ¬ IsRightPrincipalBundle G π := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (eq_one_of_smul_eq h (hp _ (map_smul h g p)))

/-- The first projection of `ℤˣ × ℤˣ`, on which `ℤˣ` acts by right multiplication on both
factors, is not a principal bundle: the action does not preserve its fibres. -/
theorem not_isRightPrincipalBundle_fst_units :
    ¬ IsRightPrincipalBundle ℤˣ (Prod.fst : ℤˣ × ℤˣ → ℤˣ) := by
  intro h
  have h1 : (op (-1 : ℤˣ) • ((1, 1) : ℤˣ × ℤˣ)).1 = 1 := map_smul h (-1) (1, 1)
  exact absurd h1 (by decide)

/-- The two units of `ℤ` with the indiscrete topology. -/
def IndiscreteUnits : Type := ℤˣ

instance : TopologicalSpace IndiscreteUnits := ⊤

instance : MulAction ℤˣᵐᵒᵖ IndiscreteUnits := inferInstanceAs (MulAction ℤˣᵐᵒᵖ ℤˣ)

/-- The topology of the total space matters: the two units of `ℤ` acting on themselves by
right multiplication form a principal bundle over a point for the discrete topology
(`isRightPrincipalBundle_self_units`), and not for the indiscrete topology on the total space,
since a local trivialisation is a homeomorphism onto a discrete space. -/
theorem not_isRightPrincipalBundle_indiscrete :
    ¬ IsRightPrincipalBundle ℤˣ (fun _ : IndiscreteUnits => PUnit.unit) := by
  intro h
  obtain ⟨e, hb, -⟩ := h PUnit.unit
  have hopen : IsOpen (e.source ∩ e ⁻¹' {x | x.2 = 1}) :=
    e.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_discrete _)
  have ht (u : ℤˣ) : (PUnit.unit, u) ∈ e.target := by
    rw [e.mem_target]
    exact hb
  rcases (TopologicalSpace.isOpen_top_iff _).mp hopen with h0 | h1
  · have hmem : e.toOpenPartialHomeomorph.symm (PUnit.unit, 1) ∈
        e.source ∩ e ⁻¹' {x | x.2 = 1} :=
      ⟨e.toOpenPartialHomeomorph.map_target (ht 1), by
        change (e (e.toOpenPartialHomeomorph.symm (PUnit.unit, 1))).2 = 1
        rw [e.apply_symm_apply (ht 1)]⟩
    rw [h0] at hmem
    exact hmem
  · have hmem : e.toOpenPartialHomeomorph.symm (PUnit.unit, -1) ∈
        e.source ∩ e ⁻¹' {x | x.2 = 1} := by
      rw [h1]
      exact Set.mem_univ _
    have h2 : (e (e.toOpenPartialHomeomorph.symm (PUnit.unit, -1))).2 = 1 := hmem.2
    rw [e.apply_symm_apply (ht (-1))] at h2
    exact absurd h2 (by decide)

end IsRightPrincipalBundleSanity
