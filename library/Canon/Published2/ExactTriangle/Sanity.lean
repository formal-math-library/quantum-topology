/-
Tests for exact triangles of modules.
-/
import Canon.Published2.ExactTriangle
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for exact triangles of modules

An exact triangle can be turned, and with a zero map it is a short exact sequence. The kernel and
the cokernel of one of its maps are joined by the third module in a short exact sequence. Three
vector spaces of finite dimension form an exact triangle exactly when the sum of their dimensions is
even and none of the dimensions is larger than the sum of the others; in particular three lines do
not.
-/

namespace Published2.ExactTriangleSanity

open Function LinearMap Module

section Modules

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A]
  [Module R B] [Module R C] {α : A →ₗ[R] B} {β : B →ₗ[R] C} {γ : C →ₗ[R] A}

/-- The three conditions, as equalities of submodules. -/
theorem isExactTriangle_iff_ker_eq_range :
    IsExactTriangle α β γ ↔ ker β = range α ∧ ker γ = range β ∧ ker α = range γ :=
  ⟨fun h => ⟨exact_iff.1 h.1, exact_iff.1 h.2, exact_iff.1 h.3⟩,
    fun h => ⟨exact_iff.2 h.1, exact_iff.2 h.2.1, exact_iff.2 h.2.2⟩⟩

/-- An exact triangle can be turned. -/
theorem isExactTriangle_rotate (h : IsExactTriangle α β γ) : IsExactTriangle β γ α :=
  ⟨h.exact_middle, h.exact_right, h.exact_left⟩

/-- The maps `α` and `β` are a short exact sequence exactly when they form an exact triangle with
the zero map. -/
theorem isExactTriangle_zero_iff :
    IsExactTriangle α β (0 : C →ₗ[R] A) ↔ Injective α ∧ Exact α β ∧ Surjective β := by
  rw [isExactTriangle_iff_ker_eq_range, ← exact_iff, ker_zero, range_zero, ker_eq_bot,
    eq_comm, range_eq_top]
  tauto

/-- In an exact triangle the module `C` is an extension of the kernel `E` of `α` by the cokernel `F`
of `α`: there is a short exact sequence `0 → F → C → E → 0`. -/
theorem exists_shortExact (h : IsExactTriangle α β γ) {E F : Type*} [AddCommGroup E]
    [AddCommGroup F] [Module R E] [Module R F] {j : E →ₗ[R] A} {k : B →ₗ[R] F} (hj : Injective j)
    (hjα : Exact j α) (hαk : Exact α k) (hk : Surjective k) :
    ∃ (u : F →ₗ[R] C) (v : C →ₗ[R] E), u ∘ₗ k = β ∧ j ∘ₗ v = γ ∧ Injective u ∧ Exact u v ∧
      Surjective v := by
  obtain ⟨u, hu⟩ : ∃ u : F →ₗ[R] C, u ∘ₗ k = β :=
    ⟨(ker k).liftQ β (by rw [exact_iff.1 hαk, ← exact_iff.1 h.exact_left]) ∘ₗ
      (k.quotKerEquivOfSurjective hk).symm.toLinearMap, by
        ext x
        simp [show (k.quotKerEquivOfSurjective hk).symm (k x) = (ker k).mkQ x from
          (LinearEquiv.symm_apply_eq _).2 rfl]⟩
  obtain ⟨v, hv⟩ : ∃ v : C →ₗ[R] E, j ∘ₗ v = γ :=
    ⟨(LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ γ.codRestrict (range j) (fun x => by
        rw [← exact_iff.1 hjα, exact_iff.1 h.exact_right]
        exact mem_range_self γ x), by
      ext x
      exact congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply _)⟩
  have hux (x : B) : u (k x) = β x := LinearMap.congr_fun hu x
  have hvx (x : C) : j (v x) = γ x := LinearMap.congr_fun hv x
  refine ⟨u, v, hu, hv, (injective_iff_map_eq_zero u).2 fun y hy => ?_, fun y => ?_, fun e => ?_⟩
  · obtain ⟨x, rfl⟩ := hk y
    exact (hαk x).2 ((h.exact_left x).1 (by rw [← hux, hy]))
  · rw [← map_eq_zero_iff j hj, hvx, h.exact_middle y]
    exact ⟨fun ⟨x, hx⟩ => ⟨k x, (hux x).trans hx⟩, fun ⟨y', hy'⟩ => by
      obtain ⟨x, rfl⟩ := hk y'
      exact ⟨x, (hux x).symm.trans hy'⟩⟩
  · obtain ⟨x, hx⟩ := (h.exact_right (j e)).1 ((hjα (j e)).2 ⟨e, rfl⟩)
    exact ⟨x, hj ((hvx x).trans hx)⟩

/-- The products of two of three modules form an exact triangle, each map being the projection onto
the common factor of two products. -/
theorem isExactTriangle_prod :
    IsExactTriangle (inl R B C ∘ₗ snd R A B) (inl R C A ∘ₗ snd R B C) (inl R A B ∘ₗ snd R C A) := by
  constructor <;> rintro ⟨x, y⟩ <;> simp [Prod.ext_iff] <;> exact eq_comm

private theorem exact_conj {A' B' C' : Type*} [AddCommGroup A'] [AddCommGroup B']
    [AddCommGroup C'] [Module R A'] [Module R B'] [Module R C'] (h : Exact α β) (e₁ : A ≃ₗ[R] A')
    (e₂ : B ≃ₗ[R] B') (e₃ : C ≃ₗ[R] C') :
    Exact (e₂.toLinearMap ∘ₗ α ∘ₗ e₁.symm.toLinearMap)
      (e₃.toLinearMap ∘ₗ β ∘ₗ e₂.symm.toLinearMap) := fun x => by
  simp only [coe_comp, comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  rw [h (e₂.symm x)]
  exact ⟨fun ⟨y, hy⟩ => ⟨e₁ y, by simp [hy]⟩, fun ⟨y, hy⟩ => ⟨e₁.symm y, by simp [← hy]⟩⟩

/-- Exact triangles are carried along isomorphisms of the modules. -/
theorem isExactTriangle_conj {A' B' C' : Type*} [AddCommGroup A'] [AddCommGroup B']
    [AddCommGroup C'] [Module R A'] [Module R B'] [Module R C'] (h : IsExactTriangle α β γ)
    (e₁ : A ≃ₗ[R] A') (e₂ : B ≃ₗ[R] B') (e₃ : C ≃ₗ[R] C') :
    IsExactTriangle (e₂.toLinearMap ∘ₗ α ∘ₗ e₁.symm.toLinearMap)
      (e₃.toLinearMap ∘ₗ β ∘ₗ e₂.symm.toLinearMap)
      (e₁.toLinearMap ∘ₗ γ ∘ₗ e₃.symm.toLinearMap) :=
  ⟨exact_conj h.exact_left e₁ e₂ e₃, exact_conj h.exact_middle e₂ e₃ e₁,
    exact_conj h.exact_right e₃ e₁ e₂⟩

end Modules

section VectorSpaces

variable {K V₁ V₂ V₃ : Type*} [Field K] [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module K V₁] [Module K V₂] [Module K V₃] [FiniteDimensional K V₁] [FiniteDimensional K V₂]
  [FiniteDimensional K V₃]

/-- Three vector spaces of finite dimension form an exact triangle, for some maps, exactly when the
sum of the dimensions is even and no dimension is larger than the sum of the others. -/
theorem exists_isExactTriangle_iff :
    (∃ (α : V₁ →ₗ[K] V₂) (β : V₂ →ₗ[K] V₃) (γ : V₃ →ₗ[K] V₁), IsExactTriangle α β γ) ↔
      Even (finrank K V₁ + finrank K V₂ + finrank K V₃) ∧
        finrank K V₁ ≤ finrank K V₂ + finrank K V₃ ∧
        finrank K V₂ ≤ finrank K V₃ + finrank K V₁ ∧
        finrank K V₃ ≤ finrank K V₁ + finrank K V₂ := by
  constructor
  · rintro ⟨α, β, γ, h⟩
    have h₁ := α.finrank_range_add_finrank_ker
    have h₂ := β.finrank_range_add_finrank_ker
    have h₃ := γ.finrank_range_add_finrank_ker
    rw [exact_iff.1 h.exact_right] at h₁
    rw [exact_iff.1 h.exact_left] at h₂
    rw [exact_iff.1 h.exact_middle] at h₃
    refine ⟨⟨finrank K (range α) + finrank K (range β) + finrank K (range γ), ?_⟩, ?_, ?_, ?_⟩ <;>
      omega
  · rintro ⟨⟨m, hm⟩, h₁, h₂, h₃⟩
    obtain ⟨a, b, c, ha, hb, hc⟩ : ∃ a b c : ℕ, finrank K V₁ = a + b ∧ finrank K V₂ = b + c ∧
        finrank K V₃ = c + a := ⟨m - finrank K V₂, m - finrank K V₃, m - finrank K V₁, by omega,
      by omega, by omega⟩
    exact ⟨_, _, _, isExactTriangle_conj
      (isExactTriangle_prod (R := K) (A := Fin a → K) (B := Fin b → K) (C := Fin c → K))
      (LinearEquiv.ofFinrankEq _ _ (by simp [ha])) (LinearEquiv.ofFinrankEq _ _ (by simp [hb]))
      (LinearEquiv.ofFinrankEq _ _ (by simp [hc]))⟩

end VectorSpaces

/-- No three linear maps between lines form an exact triangle. -/
theorem not_isExactTriangle_line (α β γ : ℚ →ₗ[ℚ] ℚ) : ¬ IsExactTriangle α β γ := fun h => by
  have := (exists_isExactTriangle_iff.1 ⟨α, β, γ, h⟩).1
  simp [finrank_self] at this
  exact absurd this (by decide)

end Published2.ExactTriangleSanity
