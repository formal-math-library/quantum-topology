import Canon.Lemmas.Links2.AffineVariety.Line
import Canon.Lemmas.Links2.AffineVariety.Noetherian
import Canon.Published2.ConstructibleFunction
import Mathlib.Data.Complex.Basic

/-!
# Tests of constructible functions

* Constructible functions are those which are constant on the parts of a finite partition into
  constructible sets, and the characteristic functions among them are those of constructible sets.
* They are stable under all operations on their values, such as sums and products.
* On an affine space, the set of coordinates that vanish at a point is a constructible function, a
  coordinate is not one, and neither is the characteristic function of the integers.
-/

namespace Published2.ConstructibleFunctionSanity

open Topology AffineVariety

variable {X A B C : Type*} [TopologicalSpace X]

/-- A function is constructible exactly when it is constant on each of finitely many disjoint
constructible sets that cover the space. -/
theorem isConstructibleFunction_iff_exists_partition (f : X → A) :
    IsConstructibleFunction f ↔ ∃ (n : ℕ) (s : Fin n → Set X), (∀ i, IsConstructible (s i)) ∧
      Pairwise (Function.onFun Disjoint s) ∧ ⋃ i, s i = Set.univ ∧ ∀ i, ∃ a, ∀ x ∈ s i, f x = a := by
  constructor
  · rintro ⟨hf, h⟩
    have := hf.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range f)
    refine ⟨n, fun i => f ⁻¹' {(e.symm i : A)}, fun i => h _, fun i j hij => ?_, ?_,
      fun i => ⟨_, fun x hx => hx⟩⟩
    · exact Set.disjoint_left.2 fun x hx hx' =>
        hij (e.symm.injective (Subtype.ext (hx.symm.trans hx')))
    · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨e ⟨f x, x, rfl⟩, ?_⟩
      simp
  · rintro ⟨n, s, hs, -, hU, hc⟩
    choose a ha using hc
    refine ⟨(Set.finite_range a).subset ?_, fun b => ?_⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.ge (Set.mem_univ x))
      exact ⟨i, (ha i x hi).symm⟩
    · have e : f ⁻¹' {b} = ⋃ i : {i // a i = b}, s i := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Subtype.exists]
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.ge (Set.mem_univ x))
          exact ⟨i, (ha i x hi).symm.trans hx, hi⟩
        · rintro ⟨i, hi, hx⟩
          exact (ha i x hx).trans hi
      rw [e]
      exact .iUnion fun i => hs i

/-- The characteristic function of a set is constructible exactly when the set is. -/
theorem isConstructibleFunction_mem_iff (s : Set X) :
    IsConstructibleFunction (fun x => x ∈ s) ↔ IsConstructible s := by
  have e1 : (fun x => x ∈ s) ⁻¹' {True} = s := by ext; simp
  constructor
  · intro h
    rw [← e1]
    exact h.2 True
  · intro h
    refine ⟨Set.toFinite _, fun a => ?_⟩
    by_cases ha : a
    · rwa [eq_true ha, e1]
    · have e2 : (fun x => x ∈ s) ⁻¹' {False} = sᶜ := by ext; simp
      rwa [eq_false ha, e2, isConstructible_compl]

/-- Any operation on the values of two constructible functions gives a constructible function. -/
theorem isConstructibleFunction_map₂ (op : A → B → C) {f : X → A} {g : X → B}
    (hf : IsConstructibleFunction f) (hg : IsConstructibleFunction g) :
    IsConstructibleFunction fun x => op (f x) (g x) := by
  refine ⟨(hf.1.image2 op hg.1).subset ?_, fun c => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨f x, ⟨x, rfl⟩, g x, ⟨x, rfl⟩, rfl⟩
  · have e : (fun x => op (f x) (g x)) ⁻¹' {c} =
        ⋃ p ∈ {p ∈ Set.range f ×ˢ Set.range g | op p.1 p.2 = c}, f ⁻¹' {p.1} ∩ g ⁻¹' {p.2} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨(f x, g x), ⟨⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, h⟩, rfl, rfl⟩,
        fun ⟨p, hp, h1, h2⟩ => h1 ▸ h2 ▸ hp.2⟩
    rw [e]
    exact .biUnion ((hf.1.prod hg.1).subset (Set.sep_subset _ _)) fun p _ => (hf.2 _).inter (hg.2 _)

/-- On an affine space of finite dimension, the set of the coordinates that vanish at a point is a
constructible function of the point. -/
theorem isConstructibleFunction_zeros (n : ℕ) :
    @IsConstructibleFunction _ _ (zariskiTopology ℂ (Fin n)) fun x => {i | x i = 0} := by
  let := zariskiTopology ℂ (Fin n)
  refine ⟨Set.toFinite _, fun T => ?_⟩
  have hz : ∀ i, IsConstructible {x : Fin n → ℂ | x i = 0} := fun i => by
    simpa using isConstructible_setOf_eval_eq_zero (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)
  have e : (fun x : Fin n → ℂ => {i | x i = 0}) ⁻¹' {T} = ⋂ i, {x | x i = 0 ↔ i ∈ T} := by
    ext x
    simp [Set.ext_iff]
  rw [e]
  refine .iInter fun i => ?_
  by_cases hi : i ∈ T
  · simpa [hi] using hz i
  · have e' : {x : Fin n → ℂ | x i = 0 ↔ i ∈ T} = {x | x i = 0}ᶜ := by
      ext x
      simp [hi]
    rw [e']
    exact isConstructible_compl.2 (hz i)

/-- A coordinate is not a constructible function: it takes infinitely many values. -/
theorem not_isConstructibleFunction_coordinate :
    ¬ @IsConstructibleFunction _ _ (zariskiTopology ℂ (Fin 1)) fun x => x 0 := by
  intro h
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective ?_ h.1
  exact fun n => ⟨fun _ => n, rfl⟩

/-- The characteristic function of the integers is not constructible on the complex line. -/
theorem not_isConstructibleFunction_integer :
    ¬ @IsConstructibleFunction _ _ (zariskiTopology ℂ (Fin 1)) fun x => ∃ n : ℤ, x 0 = n := by
  intro h
  let := zariskiTopology ℂ (Fin 1)
  rcases finite_or_finite_compl_of_isConstructible
    ((isConstructibleFunction_mem_iff {x : Fin 1 → ℂ | ∃ n : ℤ, x 0 = n}).1 h) with h1 | h1
  · refine Set.infinite_of_injective_forall_mem (f := fun (n : ℤ) (_ : Fin 1) => (n : ℂ)) ?_ ?_ h1
    · exact fun m n hmn => Int.cast_injective (congrFun hmn 0)
    · exact fun n => ⟨n, rfl⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun (n : ℤ) (_ : Fin 1) => (n + 1 / 2 : ℂ)) ?_ ?_ h1
    · exact fun m n hmn => Int.cast_injective (add_right_cancel (congrFun hmn 0))
    · rintro n ⟨m, hm⟩
      have h2 : (2 * n + 1 : ℂ) = 2 * m := by
        have h3 : (n + 1 / 2 : ℂ) = m := hm
        rw [← h3]
        ring
      have h4 : (2 * n + 1 : ℤ) = 2 * m := by exact_mod_cast h2
      lia

end Published2.ConstructibleFunctionSanity
