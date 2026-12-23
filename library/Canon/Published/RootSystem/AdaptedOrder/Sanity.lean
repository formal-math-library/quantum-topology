/-
Tests for adapted orders of the positive roots.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Published.RootSystem.AdaptedOrder
import Canon.Published.RootSystem.EulerForm.Sanity
import Mathlib

/-!
# Tests for adapted orders of the positive roots

* The adapted orders in types `A₂` and `B₂`: there is one in each type.
* The opposite order is not adapted.
* Adapted orders are convex, and of two joined simple roots the end of the arrow comes first.
-/

namespace Published.RootSystem

namespace AdaptedOrderSanity

open QuantumGroup CartanDatum

variable {T : Type*} [LinearOrder T]

section Values

/-- The conditions for a function that is given on the whole root lattice, when the positive roots
are the elements of a finite set. -/
theorem isAdaptedOrder_iff_of_eq {I : Type*} [Fintype I] [LinearOrder I] {C : CartanDatum I}
    {S : Finset (I → ℤ)} (hS : C.positiveRoots = ↑S) (f : (I → ℤ) → T) :
    IsAdaptedOrder C (fun β => f β) ↔ ∀ α ∈ S, ∀ β ∈ S, (f α = f β → α = β) ∧
      (f α < f β → 0 ≤ eulerForm C α β ∧ eulerForm C β α ≤ 0) := by
  have h (α : I → ℤ) : α ∈ S ↔ α ∈ C.positiveRoots := by rw [hS, Finset.mem_coe]
  simp only [h]
  constructor
  · rintro ⟨h1, h2⟩ α hα β hβ
    exact ⟨fun he => congrArg Subtype.val (@h1 ⟨α, hα⟩ ⟨β, hβ⟩ he), h2 ⟨α, hα⟩ ⟨β, hβ⟩⟩
  · intro h
    exact ⟨fun α β he => Subtype.ext ((h α α.2 β β.2).1 he), fun α β => (h α α.2 β β.2).2⟩

/-- Value. In type `A₂`, with the extension `α₁ + α₂` of `α₂` by `α₁`, there is exactly one adapted
order: `α₁`, `α₁ + α₂`, `α₂`. -/
theorem isAdaptedOrder_typeA2_iff (f : (Fin 2 → ℤ) → T) :
    IsAdaptedOrder (typeA 2) (fun β => f β) ↔ f ![1, 0] < f ![1, 1] ∧ f ![1, 1] < f ![0, 1] := by
  have h : eulerMatrix (typeA 2) = !![1, 0; -1, 1] := by decide
  rw [isAdaptedOrder_iff_of_eq positiveRoots_typeA2]
  simp [eulerForm, h, Matrix.toBilin'_apply, Fin.sum_univ_two]
  grind

/-- Value. In type `B₂`, with the short root `α₁` and the long root `α₂`, there is exactly one
adapted order: `α₁`, `2 α₁ + α₂`, `α₁ + α₂`, `α₂`. -/
theorem isAdaptedOrder_typeB2_iff (f : (Fin 2 → ℤ) → T) :
    IsAdaptedOrder typeB2 (fun β => f β) ↔
      f ![1, 0] < f ![2, 1] ∧ f ![2, 1] < f ![1, 1] ∧ f ![1, 1] < f ![0, 1] := by
  have h : eulerMatrix typeB2 = !![1, 0; -2, 2] := by decide
  rw [isAdaptedOrder_iff_of_eq positiveRoots_typeB2]
  simp [eulerForm, h, Matrix.toBilin'_apply, Fin.sum_univ_two]
  grind (splits := 25)

/-- Example. In type `A₂` the positive roots `(a, b)` are in an adapted order when they are ordered by
`b - a`, with the values `-1`, `0` and `1`. -/
theorem isAdaptedOrder_typeA2 :
    IsAdaptedOrder (typeA 2) (fun β => (β : Fin 2 → ℤ) 1 - (β : Fin 2 → ℤ) 0) :=
  (isAdaptedOrder_typeA2_iff fun β => β 1 - β 0).2 (by decide)

/-- Non-example. The opposite order of the positive roots of type `A₂` is not adapted. -/
theorem not_isAdaptedOrder_typeA2 :
    ¬ IsAdaptedOrder (typeA 2) (fun β => (β : Fin 2 → ℤ) 0 - (β : Fin 2 → ℤ) 1) := fun h =>
  absurd ((isAdaptedOrder_typeA2_iff fun β => β 0 - β 1).1 h) (by decide)

end Values

section Properties

variable {I : Type*} [Fintype I] [LinearOrder I] {C : CartanDatum I} {f : C.positiveRoots → T}

/-- Property. Only the order of the values matters. -/
theorem isAdaptedOrder_comp_iff {S : Type*} [LinearOrder S] {g : T → S} (hg : StrictMono g) :
    IsAdaptedOrder C (g ∘ f) ↔ IsAdaptedOrder C f := by
  simp [IsAdaptedOrder, hg.injective.of_comp_iff, hg.lt_iff_lt]

/-- Property. Of two simple roots that are joined in the Dynkin diagram, the one at the end of the
arrow, of the smaller index, comes first. -/
theorem lt_of_eq_single {α β : C.positiveRoots} {i j : I} (hα : (α : I → ℤ) = Pi.single i 1)
    (hβ : (β : I → ℤ) = Pi.single j 1) (hij : i < j) (h : C.cartan j i ≠ 0)
    (hf : IsAdaptedOrder C f) : f α < f β := by
  have hneg : eulerForm C β α < 0 := by
    rw [hα, hβ, eulerForm, Matrix.toBilin'_single]
    simpa [eulerMatrix, hij.ne', hij, CartanDatum.pairing] using
      mul_neg_of_pos_of_neg (Int.natCast_pos.2 (C.d_pos j))
        (lt_of_le_of_ne (C.cartan_nonpos _ _ hij.ne') h)
  refine lt_of_le_of_ne (le_of_not_gt fun hlt => (hf.2 β α hlt).1.not_gt hneg) fun he => ?_
  have h0 := congrFun (hα.symm.trans ((congrArg Subtype.val (hf.1 he)).trans hβ)) i
  simp [hij.ne] at h0

/-- Property. An adapted order is convex: a root that is the sum of two positive roots lies
between them. -/
theorem lt_and_lt_of_add {α β γ : C.positiveRoots} (h : (γ : I → ℤ) = α + β)
    (hf : IsAdaptedOrder C f) (hlt : f α < f β) : f α < f γ ∧ f γ < f β := by
  have hpos (δ : C.positiveRoots) : 0 < eulerForm C δ δ := by
    obtain ⟨i, hi⟩ := EulerFormSanity.exists_eulerForm_self_of_mem_roots C δ.2.1
    exact hi ▸ Int.natCast_pos.2 (C.d_pos i)
  have hne (δ : C.positiveRoots) : (δ : I → ℤ) ≠ 0 := fun h0 => by
    simpa [h0] using hpos δ
  obtain ⟨h1, -⟩ := hf.2 α β hlt
  have hα : 0 < eulerForm C α γ := by rw [h, map_add]; linarith [hpos α]
  have hβ : 0 < eulerForm C γ β := by rw [h, map_add, LinearMap.add_apply]; linarith [hpos β]
  refine ⟨lt_of_le_of_ne (le_of_not_gt fun hl => (hf.2 γ α hl).2.not_gt hα) fun he => ?_,
    lt_of_le_of_ne (le_of_not_gt fun hl => (hf.2 β γ hl).2.not_gt hβ) fun he => ?_⟩
  · exact hne β (by simpa [hf.1 he] using h)
  · exact hne α (by simpa [hf.1 he] using h)

end Properties

end AdaptedOrderSanity

end Published.RootSystem
