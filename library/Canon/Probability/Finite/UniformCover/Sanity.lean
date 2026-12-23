import Canon.Probability.Finite.UniformCover
import Mathlib.Probability.Distributions.Uniform

open scoped ENNReal

namespace ProbabilityFiniteUniformCoverSanity

/-- The parity map `Fin 4 → Bool`, `i ↦ (i is even)`. Both of its fibres have two elements. -/
def parity : Fin 4 → Bool := fun i => decide ((i : ℕ) % 2 = 0)

/-- The map `Fin 3 → Fin 2` sending `0` to `0` and `1, 2` to `1`. Its fibres have sizes `1` and
`2`. -/
def lopsided : Fin 3 → Fin 2 := fun i => if i = 0 then 0 else 1

/-- A bijection between finite sets is
regular, since every fibre has exactly one element.
Catalogue: nt-def-regular-function-between-finite-sets. -/
theorem isFiberRegular_of_bijective {S T : Type*} [Fintype S] [DecidableEq T] {f : S → T}
    (hf : Function.Bijective f) : Function.IsFiberRegular f := by
  have h : ∀ s : S, (Finset.univ.filter fun s' => f s' = f s).card = 1 := fun s => by
    rw [Finset.card_eq_one]
    exact ⟨s, by ext x; simp [hf.injective.eq_iff]⟩
  intro s₁ s₂
  rw [h, h]

/-- The inclusion `Fin 2 → Fin 3` is regular: its non-empty fibres are singletons, and the empty
fibre over `2` is not compared.
Catalogue: nt-def-regular-function-between-finite-sets. -/
theorem isFiberRegular_castSucc : Function.IsFiberRegular (Fin.castSucc : Fin 2 → Fin 3) := by
  unfold Function.IsFiberRegular
  decide

/-- The parity map `Fin 4 → Bool` is regular: both fibres have two elements.
Catalogue: nt-def-regular-function-between-finite-sets. -/
theorem isFiberRegular_parity : Function.IsFiberRegular parity := by
  unfold Function.IsFiberRegular parity
  decide

/-- The map `Fin 3 → Fin 2` with fibres of sizes `1` and `2` is not regular.
Catalogue: nt-def-regular-function-between-finite-sets. -/
theorem not_isFiberRegular_lopsided : ¬ Function.IsFiberRegular lopsided := by
  unfold Function.IsFiberRegular lopsided
  decide

/-- Degenerate case: a function out of an empty finite set is regular, since there are no two
points whose fibres could be compared.
Catalogue: nt-def-regular-function-between-finite-sets. -/
theorem isFiberRegular_of_isEmpty {S T : Type*} [Fintype S] [IsEmpty S] [DecidableEq T]
    (f : S → T) : Function.IsFiberRegular f := by
  intro s₁
  exact isEmptyElim s₁

/-- Degenerate case: every constant function out of a finite set is regular, since its only
non-empty fibre is the whole domain.
Catalogue: nt-def-regular-function-between-finite-sets. -/
theorem isFiberRegular_const {S T : Type*} [Fintype S] [DecidableEq T] (t : T) :
    Function.IsFiberRegular (fun _ : S => t) := by
  intro _ _
  rfl

/-- The parity map `Fin 4 → Bool` is a uniform cover of the 2-element set by the 4-element set:
it is surjective and each fibre has `4/2 = 2` elements.
Catalogue: nt-def-uniform-cover-of-a-finite-set. -/
theorem isUniformCover_parity : Function.IsUniformCover parity := by
  refine ⟨fun b => ?_, fun b => ?_⟩
  · cases b
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  · rw [Fintype.card_bool, Fintype.card_fin]
    unfold parity
    revert b
    decide

/-- The empty map from the empty set to a one-point set is not a uniform cover: it satisfies
the fibre identity `0 · 1 = 0`, but it is not surjective.
Catalogue: nt-def-uniform-cover-of-a-finite-set. -/
theorem not_isUniformCover_empty :
    ¬ Function.IsUniformCover (fun e : Empty => (e.elim : Unit)) := by
  intro h
  obtain ⟨e, -⟩ := h.surjective ()
  exact e.elim

/-- A map between finite sets is a uniform cover exactly when it is surjective and regular.
Catalogue: nt-def-uniform-cover-of-a-finite-set. -/
theorem isUniformCover_iff_surjective_and_isFiberRegular {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (Φ : A → B) :
    Function.IsUniformCover Φ ↔ Function.Surjective Φ ∧ Function.IsFiberRegular Φ := by
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨hs, fun a₁ a₂ => ?_⟩
    have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨Φ a₁⟩
    exact Nat.eq_of_mul_eq_mul_right hB ((hc (Φ a₁)).trans (hc (Φ a₂)).symm)
  · rintro ⟨hs, hr⟩
    refine ⟨hs, fun b => ?_⟩
    obtain ⟨a₀, rfl⟩ := hs b
    have hsum : Fintype.card A = ∑ b' : B, (Finset.univ.filter fun a => Φ a = b').card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun _ _ => by simp
    have hconst : ∀ b' : B, (Finset.univ.filter fun a => Φ a = b').card =
        (Finset.univ.filter fun a => Φ a = Φ a₀).card := by
      intro b'
      obtain ⟨a', rfl⟩ := hs b'
      exact hr a' a₀
    rw [hsum, Finset.sum_congr rfl fun b' _ => hconst b', Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    exact Nat.mul_comm _ _

/-- A uniform cover `Φ : A → B` of non-empty finite sets carries the uniform distribution on `A`
to the uniform distribution on `B`: each `b` receives `|Φ⁻¹(b)|/|A| = 1/|B|`.
Catalogue: nt-def-uniform-cover-of-a-finite-set. -/
theorem map_uniformOfFintype {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty A]
    [Nonempty B] {Φ : A → B} (h : Function.IsUniformCover Φ) :
    (PMF.uniformOfFintype A).map Φ = PMF.uniformOfFintype B := by
  ext b
  have hfib : (Finset.univ.filter fun a => b = Φ a) = Finset.univ.filter fun a => Φ a = b :=
    Finset.filter_congr fun _ _ => eq_comm
  have hk0 : (Finset.univ.filter fun a => Φ a = b).card ≠ 0 := by
    obtain ⟨a, rfl⟩ := h.surjective b
    exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩)
  have hk0' : ((Finset.univ.filter fun a => Φ a = b).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hk0
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hfib,
    ← h.card_fiber_mul_card b, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hk0') (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel hk0' (ENNReal.natCast_ne_top _), one_mul]

end ProbabilityFiniteUniformCoverSanity
