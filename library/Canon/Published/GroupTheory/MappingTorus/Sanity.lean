import Canon.Published.GroupTheory.MappingTorus
import Mathlib.Tactic.Group

/-!
# Tests for the mapping torus of an automorphism of a group

The element `t` of the mapping torus is `(1, 1)`.

* The group `Γ` and the element `t` satisfy the relations `t g t⁻¹ = φ g`, and the mapping torus is
  the universal group with these relations.
* Two mapping tori are isomorphic over `ℤ` exactly when the automorphisms are conjugate up to an
  inner automorphism.
* Example and non-example: the mapping torus is commutative exactly when `Γ` is commutative and `φ`
  is the identity.
-/

namespace Published.GroupTheory

namespace MappingTorusSanity

open MappingTorus

variable {Γ : Type*} [Group Γ] (φ ψ : MulAut Γ)

/-- Value. The product of two elements. -/
theorem mk_mul_mk (g h : Γ) (n m : ℤ) :
    (mk g n * mk h m : MappingTorus φ) = mk (g * (φ ^ n) h) (n + m) := rfl

/-- Elements with different parts are different. -/
theorem mk_inj {g h : Γ} {n m : ℤ} : (mk g n : MappingTorus φ) = mk h m ↔ g = h ∧ n = m :=
  ⟨fun h => ⟨congrArg fibre h, congrArg deg h⟩, fun ⟨hg, hn⟩ => by rw [hg, hn]⟩

/-- Value. Conjugation by `t` is the automorphism `φ`. -/
theorem conj_fibre (g : Γ) : (mk 1 1 * mk g 0 * (mk 1 1)⁻¹ : MappingTorus φ) = mk (φ g) 0 := by
  rw [mul_inv_eq_iff_eq_mul, mk_mul_mk, mk_mul_mk]
  simp

/-- The inclusion of the group `Γ`. -/
def incl : Γ →* MappingTorus φ := MonoidHom.mk' (fun g => mk g 0) fun g h => by simp [mk_mul_mk]

/-- The projection to the integers. -/
def proj : MappingTorus φ →* Multiplicative ℤ :=
  MonoidHom.mk' (fun x => .ofAdd x.deg) fun _ _ => rfl

/-- The powers of `t` are the integers. -/
theorem t_zpow (n : ℤ) : (mk 1 1 : MappingTorus φ) ^ n = mk 1 n := by
  let f : Multiplicative ℤ →* MappingTorus φ :=
    MonoidHom.mk' (fun k => mk 1 k.toAdd) fun k l => by simp [mk_mul_mk]
  have h := map_zpow f (.ofAdd 1) n
  simpa [f, ← ofAdd_zsmul] using h.symm

/-- Property. Every element is an element of `Γ` times a power of `t`. -/
theorem eq_mk_mul_zpow (x : MappingTorus φ) : x = mk x.fibre 0 * mk 1 1 ^ x.deg := by
  rw [t_zpow, mk_mul_mk]
  simp
  rfl

/-- Property. A homomorphism `f` from `Γ` to a group and an element `s` of that group with
`s f(g) s⁻¹ = f(φ g)` come from exactly one homomorphism of the mapping torus.  So the mapping torus
is presented by `Γ` and one more generator with the relations `t g t⁻¹ = φ g`. -/
theorem existsUnique_hom {G : Type*} [Group G] (f : Γ →* G) (s : G)
    (h : ∀ g, s * f g * s⁻¹ = f (φ g)) :
    ∃! F : MappingTorus φ →* G, (∀ g, F (mk g 0) = f g) ∧ F (mk 1 1) = s := by
  have hs : ∀ (n : ℤ) (g : Γ), s ^ n * f g * (s ^ n)⁻¹ = f ((φ ^ n) g) := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro g
      rw [zpow_add_one, zpow_add_one, MulAut.mul_apply, ← ih, ← h]
      group
    | pred k ih =>
      intro g
      have h1 := h (φ⁻¹ g)
      rw [MulAut.apply_inv_self] at h1
      rw [zpow_sub_one, zpow_sub_one, MulAut.mul_apply, ← ih, ← h1]
      group
  refine ⟨MonoidHom.mk' (fun x => f x.fibre * s ^ x.deg) fun x y => ?_, ⟨fun g => ?_, ?_⟩, ?_⟩
  · rw [fibre_mul, deg_mul, map_mul, ← hs, zpow_add]
    group
  · simp
  · simp
  · rintro F ⟨h1, h2⟩
    refine MonoidHom.ext fun x => ?_
    conv_lhs => rw [eq_mk_mul_zpow φ x, map_mul, map_zpow, h1, h2]
    rfl

/-- Property. There is an isomorphism of the mapping tori of `φ` and `ψ` that commutes with the
projections to `ℤ` exactly when `φ`, followed by an inner automorphism, is conjugate to `ψ`. -/
theorem exists_mulEquiv_iff : (∃ F : MappingTorus φ ≃* MappingTorus ψ, ∀ x, (F x).deg = x.deg) ↔
    ∃ (h : Γ) (α : MulAut Γ), ∀ g, h * φ g * h⁻¹ = (α * ψ * α⁻¹) g := by
  constructor
  · rintro ⟨F, hF⟩
    have h1 : ∀ g, F (mk g 0) = mk (F (mk g 0)).fibre 0 := fun g => ext rfl (hF _)
    have h2 : ∀ g, F.symm (mk g 0) = mk (F.symm (mk g 0)).fibre 0 := fun g =>
      ext rfl (by rw [← hF, F.apply_symm_apply]; rfl)
    let β : MulAut Γ :=
      { toFun := fun g => (F (mk g 0)).fibre
        invFun := fun g => (F.symm (mk g 0)).fibre
        left_inv := fun g => congrArg fibre (by rw [← h1, F.symm_apply_apply] : _ = mk g 0)
        right_inv := fun g => congrArg fibre (by rw [← h2, F.apply_symm_apply] : _ = mk g 0)
        map_mul' := fun g h => by
          have h3 := congrArg fibre (map_mul F (mk g 0) (mk h 0))
          rwa [fibre_mul, hF] at h3 }
    have hβ : ∀ g, F (mk g 0) = mk (β g) 0 := h1
    obtain ⟨k, hk⟩ : ∃ k, F (mk 1 1) = mk k 1 := ⟨(F (mk 1 1)).fibre, ext rfl (hF _)⟩
    have key : ∀ g, β (φ g) = k * ψ (β g) * k⁻¹ := fun g => by
      have h3 : F (mk 1 1 * mk g 0) = F (mk (φ g) 0 * mk 1 1) := congrArg F (by simp [mk_mul_mk])
      rw [map_mul, map_mul, hk, hβ, hβ, mk_mul_mk, mk_mul_mk, mk_inj] at h3
      exact eq_mul_inv_of_mul_eq h3.1.symm
    refine ⟨β⁻¹ k⁻¹, β⁻¹, fun g => β.injective ?_⟩
    simp [key, mul_assoc]
  · rintro ⟨h, α, H⟩
    have H' : ∀ g, α⁻¹ (φ g) = α⁻¹ h⁻¹ * ψ (α⁻¹ g) * α⁻¹ h := fun g => α.injective (by
      have h1 : φ g = h⁻¹ * α (ψ (α⁻¹ g)) * h := by
        change _ = h⁻¹ * (α * ψ * α⁻¹) g * h
        rw [← H]
        group
      simpa using h1)
    obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := existsUnique_hom φ ((incl ψ).comp (α⁻¹ : MulAut Γ).toMonoidHom)
      (mk (α⁻¹ h⁻¹) 1) fun g => by
        change _ * mk (α⁻¹ g) 0 * _ = mk (α⁻¹ (φ g)) 0
        rw [mul_inv_eq_iff_eq_mul, H', mk_mul_mk, mk_mul_mk]
        simp
    have hF3 : ∀ g, F (mk g 0) = mk (α⁻¹ g) 0 := hF1
    have hr : ∀ x, (F x).deg = x.deg := fun x => by
      change (proj ψ (F x)).toAdd = _
      conv_lhs => rw [eq_mk_mul_zpow φ x, map_mul, map_zpow, hF3, hF2, map_mul, map_zpow]
      change 0 + x.deg * 1 = _
      rw [zero_add, mul_one]
    refine ⟨MulEquiv.ofBijective F ⟨(injective_iff_map_eq_one F).2 fun x hx => ?_, fun y => ?_⟩, hr⟩
    · have hx' : x = mk x.fibre 0 := ext rfl (by rw [← hr, hx]; rfl)
      rw [hx', hF3] at hx
      rw [hx', α⁻¹.injective ((congrArg fibre hx).trans (map_one α⁻¹).symm)]
      rfl
    · refine ⟨mk (α (y.fibre * (F (mk 1 y.deg)).fibre⁻¹)) 0 * mk 1 y.deg, ?_⟩
      rw [map_mul, hF3, MulAut.inv_apply_self]
      ext <;> simp [hr]

/-- Example and non-example. The mapping torus is commutative exactly when `Γ` is commutative and
`φ` is the identity. -/
theorem commutative_iff : (∀ x y : MappingTorus φ, x * y = y * x) ↔
    (∀ g h : Γ, g * h = h * g) ∧ φ = 1 := by
  refine ⟨fun H => ⟨fun g h => ?_, MulEquiv.ext fun g => ?_⟩, ?_⟩
  · exact congrArg fibre (H (mk g 0) (mk h 0))
  · have h := conj_fibre φ g
    rw [H, inv_mul_cancel_left, mk_inj] at h
    exact h.1.symm
  · rintro ⟨h, rfl⟩ x y
    ext <;> simp [h, add_comm]

/-- Example. For the inversion of the integers the mapping torus is the fundamental group of the
Klein bottle: the generators `a` and `t` satisfy `t a t⁻¹ = a⁻¹`, and `a` is not its own inverse. -/
theorem klein_bottle :
    let a : MappingTorus (MulEquiv.inv (Multiplicative ℤ)) := mk (.ofAdd 1) 0
    mk 1 1 * a * (mk 1 1)⁻¹ = a⁻¹ ∧ a ≠ a⁻¹ := by
  refine ⟨conj_fibre (MulEquiv.inv (Multiplicative ℤ)) (.ofAdd 1), fun h => ?_⟩
  exact absurd (congrArg fibre h) (by decide)

end MappingTorusSanity

end Published.GroupTheory
