import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.Data.ZMod.Basic

noncomputable section

namespace BrauerQuotientWidening

/-- The cyclic group of order `2`, written multiplicatively.

Catalogue: rt-def-brauer-quotient. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- `1` has index `2` in `C₂`.

Catalogue: rt-def-brauer-quotient. -/
theorem index_bot_subgroupOf_top : ((⊥ : Subgroup C2).subgroupOf ⊤).index = 2 := by
  rw [Subgroup.bot_subgroupOf, Subgroup.index_bot, Subgroup.card_top, Nat.card_eq_fintype_card]
  rfl

/-- For a representation of `C₂` on `ℤ` on which `C₂` acts trivially, `tr^{C₂}_1(u) = 2u`.

Catalogue: rt-def-brauer-quotient. -/
theorem relativeTrace_bot_top (ρ : Representation ℤ C2 ℤ) (hρ : ∀ g v, ρ g v = v)
    (u : Representation.invariants (ρ.comp (⊥ : Subgroup C2).subtype)) :
    (ρ.relativeTrace ⊥ ⊤ u : ℤ) = 2 * u := by
  let := ((⊥ : Subgroup C2).subgroupOf ⊤).fintypeQuotientOfFiniteIndex
  simp only [Representation.relativeTrace, LinearMap.codRestrict_apply, LinearMap.sum_apply]
  rw [Fintype.sum_congr _ (fun _ => (u : ℤ)) fun q => by
    induction q using Quotient.inductionOn' with | h a => exact hρ _ _]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index,
    index_bot_subgroupOf_top, nsmul_eq_mul, Nat.cast_ofNat]

/-- For a representation of `C₂` on `ℤ` on which `C₂` acts trivially, a fixed point lies in
`Σ_{K < C₂} tr^{C₂}_K(U^K)` exactly when it is even.

Catalogue: rt-def-brauer-quotient. -/
theorem mem_brauerKernel_iff (ρ : Representation ℤ C2 ℤ) (hρ : ∀ g v, ρ g v = v)
    (u : Representation.invariants (ρ.comp (⊤ : Subgroup C2).subtype)) :
    u ∈ ρ.brauerKernel ⊤ ↔ Even (u : ℤ) := by
  have : Fact (Nat.card C2).Prime := ⟨by rw [Nat.card_eq_fintype_card]; exact Nat.prime_two⟩
  constructor
  · intro hu
    have hle : ρ.brauerKernel ⊤ ≤ LinearMap.range (ρ.relativeTrace ⊥ ⊤) := by
      refine iSup₂_le fun K hK => ?_
      obtain rfl := (Subgroup.eq_bot_or_eq_top_of_prime_card K).resolve_right hK.ne
      exact le_rfl
    obtain ⟨w, hw⟩ := hle hu
    rw [← hw, relativeTrace_bot_top ρ hρ]
    exact even_two_mul _
  · rintro ⟨w, hw⟩
    have hmem : w ∈ Representation.invariants (ρ.comp (⊥ : Subgroup C2).subtype) :=
      (Representation.mem_invariants _ _).2 fun _ => hρ _ _
    have htr : ρ.relativeTrace ⊥ ⊤ ⟨w, hmem⟩ = u :=
      Subtype.ext (by rw [relativeTrace_bot_top ρ hρ, hw, two_mul])
    rw [← htr]
    exact le_iSup₂ (f := fun K (_ : K < ⊤) => LinearMap.range (ρ.relativeTrace K ⊤)) ⊥
      bot_lt_top (LinearMap.mem_range_self _ _)

/-- Every integer is a fixed point of the trivial action.

Catalogue: rt-def-brauer-quotient. -/
theorem mem_invariants_trivial (n : ℤ) :
    n ∈ Representation.invariants
      ((Representation.trivial ℤ C2 ℤ).comp (⊤ : Subgroup C2).subtype) :=
  (Representation.mem_invariants _ _).2 fun _ => rfl

/-- The instance: over `ℤ`, for the trivial module of `C₂` and `H = C₂`, the Brauer quotient
`U(H) = ℤ/2ℤ` is not zero (`1` survives) and `2` dies in it.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
theorem brauerQuotient_int_c2 :
    (Submodule.Quotient.mk ⟨1, mem_invariants_trivial 1⟩ :
        (Representation.trivial ℤ C2 ℤ).brauerQuotient ⊤) ≠ 0 ∧
      (Submodule.Quotient.mk ⟨2, mem_invariants_trivial 2⟩ :
        (Representation.trivial ℤ C2 ℤ).brauerQuotient ⊤) = 0 := by
  rw [ne_eq, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
    mem_brauerKernel_iff (Representation.trivial ℤ C2 ℤ) (fun _ _ => rfl),
    mem_brauerKernel_iff (Representation.trivial ℤ C2 ℤ) (fun _ _ => rfl)]
  decide

/-- The instance: the normaliser `C₂` acts trivially on the Brauer quotient of the trivial
module of `C₂` over `ℤ`. This is no test of the body of `brauerQuotientRep`: the quotient has two
elements, and every action of a group on it by linear maps is trivial.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
theorem brauerQuotientRep_int_c2 (g : Subgroup.normalizer ((⊤ : Subgroup C2) : Set C2))
    (x : (Representation.trivial ℤ C2 ℤ).brauerQuotient ⊤) :
    (Representation.trivial ℤ C2 ℤ).brauerQuotientRep ⊤ g x = x :=
  Submodule.Quotient.induction_on _ x fun _ => rfl

/-- The trivial G-algebra structure of `C₂` on the `ℤ`-algebra `ℤ`.

Catalogue: rt-def-brauer-quotient. -/
abbrev trivialAlg : C2 →* (ℤ ≃ₐ[ℤ] ℤ) := 1

/-- The instance: over `ℤ`, for the trivial G-algebra `ℤ` of `C₂` and `H = C₂`, the Brauer
ideal is `2ℤ`: `1` is not in it and `2` is, so `A(H)` is neither zero nor `A^H`.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
theorem brauerIdeal_int_c2 :
    (1 : trivialAlg.fixedSubalgebra ⊤) ∉ trivialAlg.brauerIdeal ⊤ ∧
      (⟨2, fun _ => rfl⟩ : trivialAlg.fixedSubalgebra ⊤) ∈ trivialAlg.brauerIdeal ⊤ := by
  have h (x : trivialAlg.fixedSubalgebra ⊤) : x ∈ trivialAlg.brauerIdeal ⊤ ↔ Even (x : ℤ) :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).trans
      (mem_brauerKernel_iff ((AlgEquiv.toLinearMapHom ℤ ℤ).comp trivialAlg) (fun _ _ => rfl) _)
  rw [h, h, OneMemClass.coe_one]
  decide

/-- The assumption dropped: `ℤ` is not a field.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
theorem not_isField_int : ¬ IsField ℤ :=
  Int.not_isField

end BrauerQuotientWidening
