import Canon.RingTheory.Perfectoid.ZariskiClosed
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.ZMod.Basic

namespace StronglyZariskiClosedWidening

/-- The ideal `m = (2)` of `ℤ`.
See more: scholze-torsion-locally-symmetric, Definition II.2.6.

Catalogue: nt-def-strongly-zariski-closed. -/
abbrev twoIdeal : Ideal ℤ := Ideal.span {2}

/-- The dropped assumption fails at this instance: `(2)·(2) ≠ (2)` in `ℤ`, whereas the source's
`m = 𝔪_K` (`K` perfectoid) satisfies `𝔪_K² = 𝔪_K`.
See more: scholze-torsion-locally-symmetric, Definition II.2.6.
Catalogue: nt-def-strongly-zariski-closed. -/
theorem twoIdeal_mul_self_ne : twoIdeal * twoIdeal ≠ twoIdeal := by
  intro h
  have h2 : (2 : ℤ) ∈ twoIdeal * twoIdeal := by
    rw [h]
    exact Ideal.mem_span_singleton_self 2
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at h2
  omega

/-- The reduction mod `2` of one coordinate, `ℤ × ℤ → ℤ/2`: the first for `true`, the second for
`false`.
See more: scholze-torsion-locally-symmetric, Definition II.2.6.

Catalogue: nt-def-strongly-zariski-closed. -/
def modTwo (i : Bool) : ℤ × ℤ →ₐ[ℤ] ZMod 2 :=
  (Int.castRingHom (ZMod 2)).toIntAlgHom.comp
    (if i then AlgHom.fst ℤ ℤ ℤ else AlgHom.snd ℤ ℤ ℤ)

/-- `R⁺ = {(a, b) ∈ ℤ × ℤ | a ≡ b mod 2}`.
See more: scholze-torsion-locally-symmetric, Definition II.2.6.

Catalogue: nt-def-strongly-zariski-closed. -/
def plusSub : Subalgebra ℤ (ℤ × ℤ) := AlgHom.equalizer (modTwo true) (modTwo false)

/-- Membership in `R⁺`: the coordinates agree mod `2`.
See more: scholze-torsion-locally-symmetric, Definition II.2.6.

Catalogue: nt-def-strongly-zariski-closed. -/
theorem mem_plusSub (x : ℤ × ℤ) : x ∈ plusSub ↔ ((x.1 : ZMod 2) = (x.2 : ZMod 2)) := Iff.rfl

/-- `a • s ∈ R⁺` for every `a ∈ (2)` and every `s ∈ ℤ × ℤ`.
See more: scholze-torsion-locally-symmetric, Definition II.2.6.

Catalogue: nt-def-strongly-zariski-closed. -/
theorem smul_mem_plusSub (a : ℤ) (ha : a ∈ twoIdeal) (s : ℤ × ℤ) : a • s ∈ plusSub := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 ha
  rw [mem_plusSub]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [h2, zero_mul]

/-- The identity `(ℤ × ℤ, R⁺) → (ℤ × ℤ, ℤ × ℤ)` is strongly Zariski closed for `m = (2)`:
`2 · S⁺ ⊆ R⁺`.
See more: scholze-torsion-locally-symmetric, Definition II.2.6.
Catalogue: nt-def-strongly-zariski-closed. -/
theorem isStronglyZariskiClosed_twoIdeal :
    AlgHom.IsStronglyZariskiClosed twoIdeal plusSub ⊤ (AlgHom.id ℤ (ℤ × ℤ)) :=
  ⟨fun _ _ => Algebra.mem_top, fun a ha s _ => ⟨a • s, smul_mem_plusSub a ha s, rfl⟩⟩

/-- The inclusion `R⁺ → S⁺ = ℤ × ℤ` is almost surjective for `m = (2)`.
See more: scholze-torsion-locally-symmetric, Definition II.2.6.
Catalogue: nt-def-strongly-zariski-closed. -/
theorem isAlmostSurjective_twoIdeal :
    (Subalgebra.toSubmodule plusSub).subtype.IsAlmostSurjective twoIdeal :=
  fun a ha y => ⟨⟨a • y, smul_mem_plusSub a ha y⟩, rfl⟩

/-- The inclusion `R⁺ → ℤ × ℤ` is not surjective: `(1, 0) ∉ R⁺`; so the almost surjectivity
above is not surjectivity.
See more: scholze-torsion-locally-symmetric, Definition II.2.6.
Catalogue: nt-def-strongly-zariski-closed. -/
theorem not_surjective_plusSub :
    ¬ Function.Surjective (Subalgebra.toSubmodule plusSub).subtype := by
  intro h
  obtain ⟨x, hx⟩ := h (1, 0)
  have hm := (mem_plusSub _).1 x.2
  rw [show ((x : ℤ × ℤ)) = (1, 0) from hx] at hm
  exact absurd hm (by decide)

/-- At `m = ℤ` (no almost structure) the same map is not strongly Zariski closed.
See more: scholze-torsion-locally-symmetric, Definition II.2.6.
Catalogue: nt-def-strongly-zariski-closed. -/
theorem not_isStronglyZariskiClosed_top :
    ¬ AlgHom.IsStronglyZariskiClosed (⊤ : Ideal ℤ) plusSub ⊤ (AlgHom.id ℤ (ℤ × ℤ)) := by
  rintro ⟨-, h⟩
  obtain ⟨r, hr, hrs⟩ := h 1 Submodule.mem_top (1, 0) Algebra.mem_top
  rw [AlgHom.id_apply, one_smul] at hrs
  have hm := (mem_plusSub r).1 hr
  rw [hrs] at hm
  exact absurd hm (by decide)

end StronglyZariskiClosedWidening
