import Canon.Published3.Hopf.SmashProduct
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for smash products

The group algebra of a semidirect product of groups is a smash product, that of the cyclic group of
order four is none of two groups of order two. As a ring the smash product is Mathlib's skew monoid
algebra.
-/

namespace Published3.SmashProduct

open Coalgebra Bialgebra MonoidAlgebra

section General

variable {k K A Γ : Type*} [CommRing k] [Ring K] [Bialgebra k K] [Ring A] [Bialgebra k A]
  [Group Γ]

/-- The multiplication of a smash product: `(x g) (y h) = x (g · y) g h`. -/
theorem mul_formula (S : SmashProduct k K A Γ) (g h : Γ) (x y : K) :
    (S.incl x * (S.elt g : A)) * (S.incl y * (S.elt h : A)) =
      S.incl (x * S.action g y) * (S.elt (g * h) : A) := by
  rw [mul_assoc, ← mul_assoc (S.elt g : A), S.elt_mul_incl]
  simp [mul_assoc]

/-- As a ring the smash product is Mathlib's skew monoid algebra of `Γ` with coefficients in `K`. -/
theorem exists_ringEquiv_skewMonoidAlgebra (S : SmashProduct k K A Γ) [MulSemiringAction Γ K]
    (h : ∀ (g : Γ) (x : K), g • x = S.action g x) :
    ∃ e : SkewMonoidAlgebra K Γ ≃+* A, ∀ g x, e (.single g x) = S.incl x * (S.elt g : A) := by
  let F : SkewMonoidAlgebra K Γ →+* A := SkewMonoidAlgebra.liftNCRingHom
    (S.incl : K →+* A) ((GroupLike.valMonoidHom k A).comp S.elt) (fun {x y} => by
      simpa [h] using (S.elt_mul_incl y x).symm)
  exact ⟨RingEquiv.ofBijective F (S.bijective_sum.comp SkewMonoidAlgebra.coeffAddEquiv.bijective),
    fun g x => SkewMonoidAlgebra.liftNC_single _ _ _ _⟩

end General

section Semidirect

variable (k : Type*) [CommRing k] {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)

/-- The finite combinations of elements of `G` with coefficients in `k[N]` are the elements of the
group algebra of `N ⋊ G`. -/
noncomputable def semidirectEquiv :
    (G →₀ MonoidAlgebra k N) ≃ₗ[k] MonoidAlgebra k (N ⋊[φ] G) :=
  (Finsupp.mapRange.linearEquiv (coeffLinearEquiv k)).trans <|
    (Finsupp.curryLinearEquiv k).symm.trans <|
      (Finsupp.domLCongr ((Equiv.prodComm G N).trans SemidirectProduct.equivProd.symm)).trans
        (coeffLinearEquiv k).symm

theorem semidirectEquiv_single (g : G) (n : N) (r : k) :
    semidirectEquiv k φ (Finsupp.single g (single n r)) = single ⟨n, g⟩ r := by
  simp [semidirectEquiv, -SemidirectProduct.mk_eq_inl_mul_inr]
  rfl

/-- Example: the group algebra of a semidirect product `N ⋊ G` is the smash product of `k[N]` with
`G`, for the action of `G` on `N`. -/
theorem exists_semidirectProduct :
    ∃ S : SmashProduct k (MonoidAlgebra k N) (MonoidAlgebra k (N ⋊[φ] G)) G,
      (∀ g n, S.action g (single n 1) = single (φ g n) 1) ∧
      (∀ n, S.incl (single n 1) = single (SemidirectProduct.inl n) 1) ∧
      ∀ g, (S.elt g : MonoidAlgebra k (N ⋊[φ] G)) = single (SemidirectProduct.inr g) 1 := by
  refine ⟨⟨
      { toFun g := mapDomainBialgHom k (φ g).toMonoidHom
        map_one' := by ext; simp
        map_mul' g h := by ext; simp },
      mapDomainBialgHom k SemidirectProduct.inl,
      { toFun g := ⟨single (SemidirectProduct.inr g) 1, isGroupLikeElem_single_one _⟩
        map_one' := by ext; simp [one_def]
        map_mul' g h := by ext; simp },
      fun g x => ?_, ?_⟩, fun g n => ?_, fun n => ?_, fun g => rfl⟩
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
    | single n r => simp [single_mul_single, SemidirectProduct.inl_aut]
  · convert (semidirectEquiv k φ).bijective using 1
    ext f : 1
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add, ← h₁, ← h₂, Finsupp.sum_add_index'] <;> simp [add_mul]
    | single g x =>
      rw [Finsupp.sum_single_index (by simp)]
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_mul, hx, hy, Finsupp.single_add]
      | single n r =>
        rw [semidirectEquiv_single]
        simp [single_mul_single]
  · simp
  · simp

end Semidirect

/-- No example: the group algebra of the cyclic group of order four is not the smash product of the
group algebra of a group of order two with a group of order two. -/
theorem isEmpty_cyclicFour :
    IsEmpty (SmashProduct ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
      (MonoidAlgebra ℚ (Multiplicative (ZMod 4))) (Multiplicative (ZMod 2))) := by
  refine ⟨fun S => ?_⟩
  have hS (g h : Multiplicative (ZMod 2)) (x y : MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
      (e : S.incl x * (S.elt g : MonoidAlgebra ℚ (Multiplicative (ZMod 4))) =
        S.incl y * (S.elt h : MonoidAlgebra ℚ (Multiplicative (ZMod 4)))) :
      Finsupp.single g x = Finsupp.single h y :=
    S.bijective_sum.1 (by simpa [Finsupp.sum_single_index] using e)
  set s : Multiplicative (ZMod 2) := .ofAdd 1
  have hs : s * s = 1 := by decide
  have hs1 : s ≠ 1 := by decide
  have hne : single s (1 : ℚ) ≠ 1 := fun h => hs1 (of_injective (by simpa [one_def] using h))
  -- a group-like element of order two is the square of the generator
  have key (u : MonoidAlgebra ℚ (Multiplicative (ZMod 4))) (hu : IsGroupLikeElem ℚ u)
      (h2 : u * u = 1) (h1 : u ≠ 1) : u = single (.ofAdd 2) 1 := by
    obtain ⟨a, rfl⟩ := isGroupLikeElem_iff_mem_range_of.1 hu
    have ha : a * a = 1 := of_injective (by rw [map_mul, h2, map_one])
    have ha1 : a ≠ 1 := fun h => h1 (by rw [h, map_one])
    have h4 : ∀ b : ZMod 4, b + b = 0 → b ≠ 0 → b = 2 := by decide
    rw [of_apply, show a = .ofAdd 2 from h4 a.toAdd ha ha1]
  -- both factors have the same element of order two
  have h₁ : S.incl (single s 1) = single (.ofAdd 2) 1 := by
    refine key _ ((isGroupLikeElem_single_one s).map S.incl) ?_ fun h => hne ?_
    · rw [← map_mul, single_mul_single, hs, one_mul, ← one_def, map_one]
    · exact Finsupp.single_injective _ (hS 1 1 (single s 1) 1 (by simp [h]))
  have h₂ : (S.elt s : MonoidAlgebra ℚ (Multiplicative (ZMod 4))) = single (.ofAdd 2) 1 := by
    refine key _ (S.elt s).isGroupLikeElem_val ?_ fun h => hs1 ?_
    · rw [← GroupLike.val_mul, ← map_mul, hs, map_one, GroupLike.val_one]
    · exact Finsupp.single_left_injective one_ne_zero (hS s 1 1 1 (by simp [h]))
  have := hS s 1 1 (single s 1) (by simp [h₁, h₂])
  rw [Finsupp.single_eq_single_iff] at this
  simp [hs1] at this

end Published3.SmashProduct
