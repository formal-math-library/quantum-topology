import Canon.RingTheory.Perfectoid.ZariskiClosed
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Valuation.Basic

namespace ZariskiClosedSubsetWidening

/-- The ideal `(2)` of `ℤ`.
See more: scholze-torsion-locally-symmetric, Definition II.2.1.

Catalogue: nt-def-zariski-closed-subset. -/
abbrev twoIdeal : Ideal ℤ := Ideal.span {2}

/-- The dropped assumption fails at this instance: there is no ring map from a field to `ℤ`, so
`ℤ` is an algebra over no field `K`, let alone an affinoid perfectoid `K`-algebra.
See more: scholze-torsion-locally-symmetric, Definition II.2.1.
Catalogue: nt-def-zariski-closed-subset. -/
theorem isEmpty_ringHom_field_int (K : Type*) [Field K] : IsEmpty (K →+* ℤ) := by
  refine ⟨fun f => ?_⟩
  by_cases h : (2 : K) = 0
  · have h1 := congrArg f h
    rw [map_ofNat, map_zero] at h1
    omega
  · have h1 : f 2⁻¹ * f 2 = 1 := by rw [← map_mul, inv_mul_cancel₀ h, map_one]
    rw [map_ofNat] at h1
    omega

/-- `Z = V(2) = {x ∈ Spv ℤ | |f(x)| = 0 for all f ∈ (2)}`.
See more: scholze-torsion-locally-symmetric, Definition II.2.1.

Catalogue: nt-def-zariski-closed-subset. -/
def zeroLocusTwo : Set (ValuativeRel ℤ) :=
  {v ∈ Set.univ | ∀ f ∈ twoIdeal, @ValuativeRel.vle ℤ _ v f 0}

/-- `V(2)` is Zariski closed in the whole of `Spv ℤ`.
See more: scholze-torsion-locally-symmetric, Definition II.2.1.
Catalogue: nt-def-zariski-closed-subset. -/
theorem isZariskiClosedIn_zeroLocusTwo :
    ValuativeRel.IsZariskiClosedIn Set.univ zeroLocusTwo :=
  ⟨twoIdeal, rfl⟩

/-- The trivial valuation on `ℤ`, a point of `Spv ℤ`.
See more: scholze-torsion-locally-symmetric, Definition II.2.1.

Catalogue: nt-def-zariski-closed-subset. -/
@[instance_reducible]
noncomputable def trivialPt : ValuativeRel ℤ :=
  ValuativeRel.ofValuation (1 : Valuation ℤ (WithZero (Multiplicative ℤ)))

/-- The valuation `ℤ → ℤ/2 → {0, 1}`, trivial on `ℤ/2`, a point of `Spv ℤ`.
See more: scholze-torsion-locally-symmetric, Definition II.2.1.

Catalogue: nt-def-zariski-closed-subset. -/
@[instance_reducible]
noncomputable def modTwoPt : ValuativeRel ℤ :=
  ValuativeRel.ofValuation
    ((1 : Valuation (ZMod 2) (WithZero (Multiplicative ℤ))).comap (Int.castRingHom (ZMod 2)))

/-- The point through `ℤ/2` lies in `Z = V(2)`: `Z ≠ ∅`.
See more: scholze-torsion-locally-symmetric, Definition II.2.1.
Catalogue: nt-def-zariski-closed-subset. -/
theorem modTwoPt_mem_zeroLocusTwo : modTwoPt ∈ zeroLocusTwo := by
  refine ⟨Set.mem_univ _, fun f hf => ?_⟩
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 hf
  have h0 : Int.castRingHom (ZMod 2) (2 * k) = 0 := by
    rw [map_mul, map_ofNat]
    exact zero_mul _
  show ((1 : Valuation (ZMod 2) (WithZero (Multiplicative ℤ))).comap
      (Int.castRingHom (ZMod 2))) (2 * k) ≤
    ((1 : Valuation (ZMod 2) (WithZero (Multiplicative ℤ))).comap
      (Int.castRingHom (ZMod 2))) 0
  rw [Valuation.comap_apply, h0, map_zero, map_zero]

/-- The trivial valuation does not lie in `Z = V(2)`: `Z ≠ X`.
See more: scholze-torsion-locally-symmetric, Definition II.2.1.
Catalogue: nt-def-zariski-closed-subset. -/
theorem trivialPt_not_mem_zeroLocusTwo : trivialPt ∉ zeroLocusTwo := by
  rintro ⟨-, h⟩
  have h1 : (1 : Valuation ℤ (WithZero (Multiplicative ℤ))) 2 ≤
      (1 : Valuation ℤ (WithZero (Multiplicative ℤ))) 0 :=
    h 2 (Ideal.mem_span_singleton_self 2)
  rw [map_zero, Valuation.one_apply_def, if_neg two_ne_zero] at h1
  exact absurd h1 (not_le.2 zero_lt_one)

end ZariskiClosedSubsetWidening
