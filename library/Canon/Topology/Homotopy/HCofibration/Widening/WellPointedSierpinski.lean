import Canon.Topology.Homotopy.HCofibration
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

universe u

open CategoryTheory Limits unitInterval Topology

namespace NondegenerateBasepointWidening

/-- A basepoint whose singleton is clopen (an isolated point) is nondegenerate: the extension is
`H` on the basepoint's slice and `φ` off it. No separation axiom is used.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.4.
Catalogue: ht-def-nondegenerate-basepoint-2. -/
theorem isWellPointed_of_isClopen {X : Type u} [TopologicalSpace X] {x₀ : X}
    (hx : IsClopen ({x₀} : Set X)) : IsWellPointed x₀ := by
  classical
  intro Y _ φ H hH
  have hc : IsClopen {p : X × I | p.1 = x₀} := hx.preimage continuous_fst
  refine ⟨⟨fun p => if p.1 = x₀ then H (PUnit.unit, p.2) else φ p.1, ?_⟩,
    fun x => ?_, fun a t => ?_⟩
  · refine Continuous.if (fun p hp => ?_)
      (H.continuous.comp (continuous_const.prodMk continuous_snd))
      (φ.continuous.comp continuous_fst)
    rw [hc.frontier_eq] at hp
    exact absurd hp (Set.notMem_empty p)
  · dsimp only [ContinuousMap.coe_mk]
    split_ifs with h
    · subst h
      exact hH PUnit.unit
    · rfl
  · dsimp only [ContinuousMap.coe_mk, ContinuousMap.const_apply]
    rw [if_pos rfl]

/-- The basepoint `inl ()` of `PUnit ⊕ Prop` (Sierpiński space beside an isolated point) is
nondegenerate.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.4.
Catalogue: ht-def-nondegenerate-basepoint-2. -/
theorem isWellPointed_inl : IsWellPointed (Sum.inl PUnit.unit : PUnit.{1} ⊕ Prop) :=
  isWellPointed_of_isClopen
    (Set.range_unique (f := (Sum.inl : PUnit.{1} → PUnit.{1} ⊕ Prop)) ▸ isClopen_range_inl)

/-- In `PUnit ⊕ Prop`, the open point `inr True` specializes to the closed point `inr False`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, prose (p. 7).
Catalogue: ht-def-nondegenerate-basepoint-2. -/
theorem inr_true_specializes : (Sum.inr True : PUnit.{1} ⊕ Prop) ⤳ Sum.inr False :=
  Specializes.map (show (True : Prop) ⤳ False by
    show 𝓝 True ≤ 𝓝 False
    rw [nhds_false]
    exact le_top) continuous_inr

/-- `PUnit ⊕ Prop` is not T1: its point `inr True` is not closed.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, prose (p. 7).
Catalogue: ht-def-nondegenerate-basepoint-2. -/
theorem not_t1Space : ¬ T1Space (PUnit.{1} ⊕ Prop) := fun _ => by
  have h := Sum.inr_injective inr_true_specializes.eq
  exact h ▸ trivial

/-- The source's standing assumption on spaces fails at `PUnit ⊕ Prop`: it is not weak
Hausdorff, written out by the definition: the map from the one-point space (compact Hausdorff)
onto `inr True` has an image that is not closed.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, prose (p. 7).
Catalogue: ht-def-nondegenerate-basepoint-2. -/
theorem not_weakHausdorff :
    ¬ ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (g : C(K, PUnit.{1} ⊕ Prop)), IsClosed (Set.range g) := by
  intro h
  obtain ⟨_, hk⟩ := inr_true_specializes.mem_closed
    (h PUnit (ContinuousMap.const PUnit (Sum.inr True))) ⟨PUnit.unit, rfl⟩
  have h' := Sum.inr_injective hk
  exact h' ▸ trivial

/-- The one-object category on `(ℕ, ·)` with zero morphism `0` and discrete morphism space is
nondegenerately based (composition is continuous here; what the source assumes and this category
lacks is the base object, see `not_hasZeroObject_singleObj_nat`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.4.
Catalogue: ht-def-nondegenerate-basepoint-2. -/
theorem isNondegeneratelyBased_singleObj_nat :
    @IsNondegeneratelyBased (SingleObj ℕ) _
      { zero := fun _ _ => ⟨(0 : ℕ)⟩
        comp_zero := fun f _ => @zero_mul ℕ _ f
        zero_comp := fun _ _ _ f => @mul_zero ℕ _ f }
      fun _ _ => ⊥ :=
  fun _ _ => @isWellPointed_of_isClopen ℕ ⊥ _ (@isClopen_discrete ℕ ⊥ ⟨rfl⟩ _)

/-- The source's standing assumption on `D` fails at the one-object category on `(ℕ, ·)`: it has
no base object `∗` that is initial and terminal (no zero object), since its one object has more
than one endomorphism.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, prose (p. 7).
Catalogue: ht-def-nondegenerate-basepoint-2. -/
theorem not_hasZeroObject_singleObj_nat : ¬ HasZeroObject (SingleObj ℕ) := by
  rintro ⟨Z, hZ⟩
  exact Nat.zero_ne_one (hZ.eq_of_src (show Z ⟶ Z from (0 : ℕ)) (show Z ⟶ Z from (1 : ℕ)))

/-- The constant `D`-space over `Discrete PUnit` at `(PUnit ⊕ Prop, inl ())`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.4.
Catalogue: ht-def-nondegenerate-basepoint-2. -/
abbrev constSpace : Discrete PUnit.{1} ⥤ PointedTopCat.{0} :=
  (Functor.const _).obj (PointedTopCat.of (PUnit.{1} ⊕ Prop) (Sum.inl PUnit.unit))

/-- The constant `D`-space at `(PUnit ⊕ Prop, inl ())` is nondegenerately based.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.4.
Catalogue: ht-def-nondegenerate-basepoint-2. -/
theorem isNondegeneratelyBased_constSpace : constSpace.IsNondegeneratelyBased :=
  fun _ => isWellPointed_inl

/-- The source's standing assumption on `D`-spaces fails at `constSpace`: its value is not weak
Hausdorff (hence not a compactly generated space in the source's sense), written out by the
definition as in `not_weakHausdorff`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, prose (p. 7).
Catalogue: ht-def-nondegenerate-basepoint-2. -/
theorem not_weakHausdorff_constSpace :
    ¬ ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (g : C(K, (constSpace.obj ⟨PUnit.unit⟩).right)), IsClosed (Set.range g) :=
  not_weakHausdorff

end NondegenerateBasepointWidening
