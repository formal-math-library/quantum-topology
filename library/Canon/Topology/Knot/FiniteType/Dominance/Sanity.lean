import Canon.Topology.Knot.FiniteType.Dominance
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.Data.Nat.Choose.Sum

open KnotType

/-- The empty class distinguishes knots exactly when there is only one knot type. -/
theorem distinguishes_empty_iff {S : Type*} :
    Set.SeparatesPoints (∅ : Set (KnotType → S)) ↔ Subsingleton KnotType := by
  constructor
  · intro h
    refine ⟨fun a b => by_contra fun hne => ?_⟩
    obtain ⟨f, hf, -⟩ := h hne
    exact hf
  · intro h a b hne
    exact absurd (Subsingleton.elim a b) hne

/-- `U` distinguishes knots iff evaluation `K ↦ (f K)_{f ∈ U}` is injective on knot types. -/
theorem distinguishes_iff_injective {S : Type*} (U : Set (KnotType → S)) :
    Set.SeparatesPoints U ↔
      Function.Injective fun (K : KnotType) (f : U) => (f : KnotType → S) K := by
  constructor
  · intro h K₁ K₂ heq
    by_contra hne
    obtain ⟨f, hf, hne'⟩ := h hne
    exact hne' (congrFun heq ⟨f, hf⟩)
  · intro h K₁ K₂ hne
    by_contra hc
    exact hne (h (funext fun f => by_contra fun hf => hc ⟨f, f.2, hf⟩))

/-- The indicator functions of single knots form a complete class. -/
theorem isCompleteInvariantClass_indicators {F : Type*} [Semiring F] :
    IsCompleteInvariantClass F
      (Set.range fun (K₀ K : KnotType) => by classical exact if K = K₀ then (1 : F) else 0) := by
  classical
  intro X
  rw [eq_top_iff]
  rintro g -
  rw [pi_eq_sum_univ g]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨_, ⟨x.1, rfl⟩, ?_⟩
  funext j
  simp only [Subtype.ext_iff, eq_comm]

/-- The empty class is not complete (its span on `{unknot}` is zero). -/
theorem not_isCompleteInvariantClass_empty {F : Type*} [Semiring F] [Nontrivial F] :
    ¬ IsCompleteInvariantClass F ∅ := by
  intro h
  have h1 := h {unknot}
  rw [Set.image_empty, Submodule.span_empty] at h1
  have hmem : (fun _ => (1 : F)) ∈ (⊥ : Submodule F (({unknot} : Finset KnotType) → F)) :=
    h1 ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem ⟨unknot, Finset.mem_singleton_self _⟩)

/-- A complete class distinguishes knots. -/
theorem IsCompleteInvariantClass.distinguishes {F : Type*} [Semiring F] [Nontrivial F]
    {U : Set (KnotType → F)} (hU : IsCompleteInvariantClass F U) : Set.SeparatesPoints U := by
  classical
  intro K₁ K₂ hne
  by_contra h
  let X : Finset KnotType := {K₁, K₂}
  let a : X := ⟨K₁, Finset.mem_insert_self K₁ {K₂}⟩
  let b : X := ⟨K₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self K₂)⟩
  have hle : Submodule.span F ((fun f (x : X) => f x) '' U) ≤
      LinearMap.eqLocus (LinearMap.proj a : (X → F) →ₗ[F] F) (LinearMap.proj b) := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact by_contra fun hf' => h ⟨f, hf, hf'⟩
  rw [hU X] at hle
  have hab : a ≠ b := fun e => hne (congrArg Subtype.val e)
  have h1 := hle (Submodule.mem_top (x := Pi.single a (1 : F)))
  rw [LinearMap.mem_eqLocus] at h1
  simp only [LinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne' hab, one_ne_zero] at h1

/-- A class distinguishing knots detects the unknot. -/
theorem Set.SeparatesPoints.detectsUnknot {S : Type*} {U : Set (KnotType → S)}
    (hU : Set.SeparatesPoints U) : DetectsUnknot U :=
  fun _ hK => hU hK

/-- The class consisting of the single invariant that takes the value `0` on the unknot and `1`
on every other knot type detects the unknot. -/
theorem detectsUnknot_isNotUnknot {F : Type*} [Semiring F] [Nontrivial F] :
    DetectsUnknot {fun K : KnotType => by classical exact if K = unknot then (0 : F) else 1} := by
  classical
  intro K hK
  refine ⟨_, rfl, ?_⟩
  simp only [hK, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]

/-- The empty class detects the unknot exactly when every knot is the unknot. -/
theorem detectsUnknot_empty_iff {S : Type*} :
    DetectsUnknot (∅ : Set (KnotType → S)) ↔ ∀ K : KnotType, K = unknot := by
  constructor
  · intro h K
    by_contra hK
    obtain ⟨f, hf, -⟩ := h K hK
    exact hf
  · intro h K hK
    exact absurd (h K) hK

