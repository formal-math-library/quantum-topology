import Canon.RepresentationTheory.Hecke.Quasisplit.Cells
import Mathlib.LinearAlgebra.StdBasis

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

section General

variable {B W H : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

/-- Two-sided cells are the classes of `∼LR`, so `w ∈ cell(w')` gives
`cell(w) = cell(w')`. -/
theorem klTwoSidedCell_eq_of_mem {w w' : W} (h : w ∈ cs.klTwoSidedCell c w') :
    cs.klTwoSidedCell c w = cs.klTwoSidedCell c w' := by
  obtain ⟨h₁, h₂⟩ := h
  ext x
  constructor
  · rintro ⟨hx₁, hx₂⟩
    exact ⟨Relation.ReflTransGen.trans hx₁ h₁, Relation.ReflTransGen.trans h₂ hx₂⟩
  · rintro ⟨hx₁, hx₂⟩
    exact ⟨Relation.ReflTransGen.trans hx₁ h₂, Relation.ReflTransGen.trans h₁ hx₂⟩

/-- `w` lies in its own two-sided cell. -/
theorem mem_klTwoSidedCell_self (w : W) : w ∈ cs.klTwoSidedCell c w :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- For `ι = 1` every two-sided cell is `ι`-stable: `c! = c`. -/
theorem klTwoSidedCellsStable_one : cs.klTwoSidedCellsStable c 1 = cs.klTwoSidedCells c := by
  ext Γ
  simp only [klTwoSidedCellsStable, MulAut.coe_one, Set.image_id, Set.mem_ofPred_eq, and_true]

/-- If `ι` preserves the two-sided preorder `≤LR` (as it does for the Kazhdan–Lusztig basis when
`ι` is a diagram automorphism), every two-sided cell meeting `W^ι` is `ι`-stable: `c* ⊆ c!`. -/
theorem klTwoSidedCellsMeetingFixed_subset_stable (ι : MulAut W)
    (hι : ∀ x y, cs.KLTwoSidedLE c (ι x) (ι y) ↔ cs.KLTwoSidedLE c x y) :
    cs.klTwoSidedCellsMeetingFixed c ι ⊆ cs.klTwoSidedCellsStable c ι := by
  rintro Γ ⟨⟨w', rfl⟩, w, hw, hfix⟩
  refine ⟨⟨w', rfl⟩, ?_⟩
  have hfix' : ι w = w := hfix
  rw [← cs.klTwoSidedCell_eq_of_mem c hw]
  ext x
  constructor
  · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    have e₁ := (hι y w).2 hy₁
    have e₂ := (hι w y).2 hy₂
    rw [hfix'] at e₁ e₂
    exact ⟨e₁, e₂⟩
  · rintro ⟨hx₁, hx₂⟩
    refine ⟨ι.symm x, ⟨?_, ?_⟩, ι.apply_symm_apply x⟩
    · rw [← hι, ι.apply_symm_apply, hfix']; exact hx₁
    · rw [← hι, ι.apply_symm_apply, hfix']; exact hx₂

/-- `c*` consists exactly of the two-sided cells of the `ι`-fixed elements. -/
theorem mem_klTwoSidedCellsMeetingFixed_iff (ι : MulAut W) (Γ : Set W) :
    Γ ∈ cs.klTwoSidedCellsMeetingFixed c ι ↔
      ∃ w ∈ fixedSubgroup ι, Γ = cs.klTwoSidedCell c w := by
  constructor
  · rintro ⟨⟨w', rfl⟩, w, hw, hfix⟩
    exact ⟨w, hfix, (cs.klTwoSidedCell_eq_of_mem c hw).symm⟩
  · rintro ⟨w, hfix, rfl⟩
    exact ⟨⟨w, rfl⟩, w, cs.mem_klTwoSidedCell_self c w, hfix⟩

/-- For `ι = 1` every two-sided cell meets `W^ι = W`: `c* = c`. -/
theorem klTwoSidedCellsMeetingFixed_one :
    cs.klTwoSidedCellsMeetingFixed c 1 = cs.klTwoSidedCells c := by
  ext Γ
  rw [mem_klTwoSidedCellsMeetingFixed_iff]
  constructor
  · rintro ⟨w, -, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl, rfl⟩

end General

section Discrete

variable {B W : Type*} [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The discrete basis has singleton two-sided cells. -/
theorem klTwoSidedCell_basisFun (w : W) :
    cs.klTwoSidedCell (Pi.basisFun ℤ[T;T⁻¹] W) w = {w} := by
  classical
  have step : ∀ x y, (cs.KLLeftStep (Pi.basisFun ℤ[T;T⁻¹] W) x y ∨
      cs.KLRightStep (Pi.basisFun ℤ[T;T⁻¹] W) x y) → x = y := by
    intro x y h
    by_contra hxy
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      simp only [Pi.basisFun_apply, Pi.basisFun_repr, Pi.mul_apply, Pi.single_apply, hxy,
        mul_ite, mul_one, mul_zero, ite_self, ↓reduceIte, ne_eq, not_true_eq_false] at hi
  have le : ∀ x y, cs.KLTwoSidedLE (Pi.basisFun ℤ[T;T⁻¹] W) x y → x = y := by
    intro x y h
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (step _ _ hs)
  ext x
  exact ⟨fun h ↦ le _ _ h.1, fun h ↦ h ▸ cs.mem_klTwoSidedCell_self _ x⟩

/-- Non-instance: for the discrete basis, the cell `{a}` of an element moved by `ι` is a two-sided
cell that is not `ι`-stable. -/
theorem singleton_not_mem_klTwoSidedCellsStable (ι : MulAut W) {a : W} (ha : ι a ≠ a) :
    {a} ∈ cs.klTwoSidedCells (Pi.basisFun ℤ[T;T⁻¹] W) ∧
      {a} ∉ cs.klTwoSidedCellsStable (Pi.basisFun ℤ[T;T⁻¹] W) ι := by
  refine ⟨⟨a, cs.klTwoSidedCell_basisFun a⟩, fun h ↦ ha ?_⟩
  have := h.2
  rw [Set.image_singleton, Set.singleton_eq_singleton_iff] at this
  exact this

end Discrete

end CoxeterSystem

namespace CoxeterSystem.QuasisplitData

variable {B W H H' : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : W → ℕ} (Q : cs.QuasisplitData L)

/-- `f` takes values in `c*`: `f(Γ)` is a two-sided cell of `W̃` meeting `W̃^ι`. -/
theorem twoSidedCellMap_mem_meetingFixed [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (c : Module.Basis W ℤ[T;T⁻¹] H) [Ring H'] [Algebra ℤ[T;T⁻¹] H']
    (c' : Module.Basis Q.Wtilde ℤ[T;T⁻¹] H') (Γ : cs.klTwoSidedCells c) :
    (Q.twoSidedCellMap c c' Γ : Set Q.Wtilde) ∈ Q.cstilde.klTwoSidedCellsMeetingFixed c' Q.ι :=
  (Q.cstilde.mem_klTwoSidedCellsMeetingFixed_iff c' Q.ι _).2 ⟨_, (Q.equiv _).2, rfl⟩

/-- `f(Γ)` meets `e(Γ)`: some `w ∈ Γ` has `e(w) ∈ f(Γ)`. -/
theorem exists_mem_twoSidedCellMap [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (c : Module.Basis W ℤ[T;T⁻¹] H) [Ring H'] [Algebra ℤ[T;T⁻¹] H']
    (c' : Module.Basis Q.Wtilde ℤ[T;T⁻¹] H') (Γ : cs.klTwoSidedCells c) :
    ∃ w ∈ (Γ : Set W), (Q.equiv w : Q.Wtilde) ∈ (Q.twoSidedCellMap c c' Γ : Set Q.Wtilde) := by
  obtain ⟨Γ, hΓ⟩ := Γ
  refine ⟨hΓ.choose, ?_, Q.cstilde.mem_klTwoSidedCell_self c' _⟩
  have key := cs.mem_klTwoSidedCell_self c hΓ.choose
  rwa [hΓ.choose_spec] at key

/-- For the discrete bases of finite `W` and `W̃`, `f({w}) = {e(w)}`. -/
theorem twoSidedCellMap_basisFun [Finite W] [Finite Q.Wtilde] (w : W) :
    (Q.twoSidedCellMap (Pi.basisFun ℤ[T;T⁻¹] W) (Pi.basisFun ℤ[T;T⁻¹] Q.Wtilde)
        ⟨cs.klTwoSidedCell (Pi.basisFun ℤ[T;T⁻¹] W) w, w, rfl⟩ : Set Q.Wtilde) =
      {(Q.equiv w : Q.Wtilde)} := by
  have key : ∀ x : W, cs.klTwoSidedCell (Pi.basisFun ℤ[T;T⁻¹] W) x =
      cs.klTwoSidedCell (Pi.basisFun ℤ[T;T⁻¹] W) w →
      Q.cstilde.klTwoSidedCell (Pi.basisFun ℤ[T;T⁻¹] Q.Wtilde) (Q.equiv x) =
        {(Q.equiv w : Q.Wtilde)} := by
    intro x hx
    rw [cs.klTwoSidedCell_basisFun, cs.klTwoSidedCell_basisFun,
      Set.singleton_eq_singleton_iff] at hx
    rw [hx, Q.cstilde.klTwoSidedCell_basisFun]
  exact key _ (Exists.choose_spec (p := fun a ↦ cs.klTwoSidedCell (Pi.basisFun ℤ[T;T⁻¹] W) a =
    cs.klTwoSidedCell (Pi.basisFun ℤ[T;T⁻¹] W) w) _)

end CoxeterSystem.QuasisplitData
