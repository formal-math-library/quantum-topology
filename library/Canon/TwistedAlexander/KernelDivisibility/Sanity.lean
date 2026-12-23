import Canon.TwistedAlexander.KernelDivisibility
import Canon.TwistedAlexander.Divisibility.Sanity

/-!
# Tests for `MonoidHom.kerDivisibility`

Values: the identity of `ℤ` restricted to the kernel `nℤ` of `ℤ → ℤ/n` has divisibility `n`; so
has the first projection of `ℤ²` restricted to the kernel of `(a, b) ↦ a mod n`; the class of the
trefoil group restricted to the kernel of its map onto `ℤ/2` has divisibility `2`.
Properties: `div φ_α` is the greatest common divisor of the values of `φ` on `Ker α`, and the
largest `n` with `φ_α = n ψ`; it is positive for non-trivial `φ` and finite `G`; it is a multiple
of `div φ` and divides `|G| · div φ`; it is `div φ` for trivial `α` and `0` for trivial `φ`.
-/

namespace MonoidHom

open TwistedAlexanderB

section Properties

variable {π G : Type*} [Group π] [Group G]

/-- `div φ_α` is the greatest common divisor of the values of `φ` on the kernel of `α`: the
natural number that divides all these values and is a multiple of each of their common
divisors. -/
theorem kerDivisibility_eq_iff (φ : π →* Multiplicative ℤ) (α : π →* G) (n : ℕ) :
    kerDivisibility φ α = n ↔
      (∀ x ∈ α.ker, (n : ℤ) ∣ intVal φ x) ∧
        ∀ m : ℕ, (∀ x ∈ α.ker, (m : ℤ) ∣ intVal φ x) → m ∣ n := by
  rw [kerDivisibility, divisibility_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => h1 ⟨x, hx⟩, fun m hm => h2 m fun x => hm x.1 x.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x => h1 x.1 x.2, fun m hm => h2 m fun x hx => hm ⟨x, hx⟩⟩

/-- The restriction `φ_α` is `div φ_α` times a homomorphism `Ker α → ℤ`. -/
theorem exists_restrict_eq_pow_kerDivisibility (φ : π →* Multiplicative ℤ) (α : π →* G) :
    ∃ ψ : α.ker →* Multiplicative ℤ, φ.comp α.ker.subtype = ψ ^ kerDivisibility φ α :=
  exists_eq_pow_divisibility _

/-- Maximality: if the non-trivial restriction `φ_α` is `n` times a homomorphism, then
`n ≤ div φ_α`. -/
theorem le_kerDivisibility {φ : π →* Multiplicative ℤ} {α : π →* G}
    (hφ : φ.comp α.ker.subtype ≠ 1) {ψ : α.ker →* Multiplicative ℤ} {n : ℕ}
    (h : φ.comp α.ker.subtype = ψ ^ n) : n ≤ kerDivisibility φ α :=
  le_divisibility hφ h

/-- For a non-trivial `φ` and a finite group `G` the restriction `φ_α` is non-trivial, so that
`div φ_α` is positive. -/
theorem kerDivisibility_pos [Finite G] {φ : π →* Multiplicative ℤ} (hφ : φ ≠ 1) (α : π →* G) :
    0 < kerDivisibility φ α :=
  divisibility_comp_ker_subtype_pos hφ α

/-- For the trivial `φ` the number `div φ_α` is `0`. -/
theorem kerDivisibility_one_left (α : π →* G) :
    kerDivisibility (1 : π →* Multiplicative ℤ) α = 0 := by
  rw [kerDivisibility, MonoidHom.one_comp, divisibility_one]

/-- `div φ` divides `div φ_α`. -/
theorem divisibility_dvd_kerDivisibility (φ : π →* Multiplicative ℤ) (α : π →* G) :
    divisibility φ ∣ kerDivisibility φ α :=
  divisibility_dvd_divisibility_comp_subtype φ α.ker

/-- For a finite group `G`, `div φ_α` divides `|G| · div φ`. -/
theorem kerDivisibility_dvd_card_mul [Finite G] (φ : π →* Multiplicative ℤ) (α : π →* G) :
    kerDivisibility φ α ∣ Nat.card G * divisibility φ :=
  divisibility_comp_ker_subtype_dvd_card_mul φ α

/-- For the trivial homomorphism `α`, whose kernel is the whole group, `div φ_α = div φ`. -/
theorem kerDivisibility_one_right (φ : π →* Multiplicative ℤ) :
    kerDivisibility φ (1 : π →* G) = divisibility φ := by
  rw [kerDivisibility_eq_iff]
  refine ⟨fun x _ => divisibility_dvd_intVal φ x, fun m hm => ?_⟩
  exact ((divisibility_eq_iff φ _).mp rfl).2 m fun x => hm x (MonoidHom.mem_ker.2 rfl)

end Properties

section Values

/-- The identity of `ℤ` restricted to the kernel `nℤ` of `ℤ → ℤ/n` has divisibility `n`. -/
theorem kerDivisibility_id_zmod (n : ℕ) :
    kerDivisibility (MonoidHom.id (Multiplicative ℤ))
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))) = n :=
  divisibility_restrict_ker_zmod n

/-- The identity of `ℤ` restricted to the even integers, the kernel of `ℤ → ℤ/2`, has
divisibility `2`, although the identity itself has divisibility `1`. -/
theorem kerDivisibility_id_zmod_two :
    kerDivisibility (MonoidHom.id (Multiplicative ℤ))
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))) = 2 :=
  kerDivisibility_id_zmod 2

/-- The first projection of `ℤ²` restricted to the kernel `nℤ × ℤ` of `(a, b) ↦ a mod n` has
divisibility `n`. -/
theorem kerDivisibility_fst_zmod (n : ℕ) :
    kerDivisibility (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))) = n :=
  divisibility_fst_restrict_ker_zmod n

/-- For the trefoil group `⟨x, y | xyx = yxy⟩`, the class `φ` sending both generators to `1` and
the homomorphism `α` onto `ℤ/2` sending both generators to `1` give `div φ_α = 2`. -/
theorem kerDivisibility_trefoil_zmodTwo
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Multiplicative (ZMod 2))
    (hα : ∀ i, α (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    kerDivisibility φ α = 2 :=
  divisibility_trefoil_zmodTwo φ hφ α hα

end Values

end MonoidHom
