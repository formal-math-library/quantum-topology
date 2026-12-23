import Canon.Lemmas.FurtherTheory.KnotFloer.SmallKnots
import Canon.Published3.KnotFloer.ExchangeBasepoints

/-!
# Tests of the exchange of the basepoints

Renaming `[x, a]` as `[x, a + A x]` is an isomorphism of the full complexes that exchanges the two
levels and keeps the Maslov grading. Exchanging the basepoints twice gives the complex back, and for
the right-handed trefoil, which is isotopic to its reverse, a single exchange gives the same complex
with the outer generators exchanged.
-/

namespace Published3.ExchangeBasepointsSanity

open Finsupp KnotFloer
open FurtherTheory.SurgeryCone (trefoilComplex)

variable {G : Type*} (C : KnotComplex G)

/-- The renaming `[x, a] ↦ [x, a + A x]` exchanges the levels `(a, a + A x)` and keeps the
grading. -/
theorem levels (x : G) (a : ℤ) :
    (a + C.alexander x, a + C.alexander x + (exchangeBasepoints C).alexander x) =
        (a + C.alexander x, a) ∧
      infinityGrading (exchangeBasepoints C).maslov (x, a + C.alexander x) =
        infinityGrading C.maslov (x, a) :=
  ⟨by simp [exchangeBasepoints], C.infinityGrading_swap x a⟩

/-- The renaming carries the differential of the full complex to that of the new one. -/
theorem differential (x : G) (a : ℤ) :
    lmapDomain (ZMod 2) (ZMod 2) (fun p : G × ℤ => (p.1, p.2 + C.alexander p.1))
        (infinityDifferential C.differential (single (x, a) 1)) =
      infinityDifferential (exchangeBasepoints C).differential
        (single (x, a + C.alexander x) 1) := by
  have h := LinearMap.congr_fun C.levelShift_comp_infinityDifferential (single (x, a) 1)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, levelShift_single] at h

/-- Two exchanges give the complex back. -/
theorem exchange_exchange : exchangeBasepoints (exchangeBasepoints C) = C := by
  have hext (C C' : KnotComplex G) (h1 : C.differential = C'.differential)
    (h2 : C.maslov = C'.maslov)
      (h3 : C.alexander = C'.alexander) : C = C' := by
    cases C; cases C'; cases h1; cases h2; cases h3; rfl
  refine hext _ _ (infinityDifferential_injective (LinearMap.ext fun v => ?_)) ?_ ?_
  · have h1 := LinearMap.congr_fun C.levelShift_comp_infinityDifferential v
    have h2 := LinearMap.congr_fun C.swap.levelShift_comp_infinityDifferential
      (levelShift C.alexander v)
    have h3 (w) : levelShift C.swap.alexander (levelShift C.alexander w) = w :=
      LinearMap.congr_fun (levelShift_comp_neg _ _ fun x => (neg_neg _).symm) w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h3] at h2
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    rw [← h1, h3] at h2
    exact h2.symm
  · funext x
    simp [exchangeBasepoints]
  · funext x
    simp [exchangeBasepoints]

/-- The trefoil: the outer generators change places. -/
theorem trefoil : (exchangeBasepoints trefoilComplex).maslov = trefoilComplex.maslov ∘ Fin.rev ∧
    (exchangeBasepoints trefoilComplex).alexander = trefoilComplex.alexander ∘ Fin.rev ∧
    (exchangeBasepoints trefoilComplex).differential (single 1 1) =
      single 0 1 + single 2 (MvPolynomial.X 0) := by
  refine ⟨?_, ?_, ?_⟩
  · funext x
    fin_cases x <;> simp [exchangeBasepoints, trefoilComplex]
  · funext x
    fin_cases x <;> simp [exchangeBasepoints, trefoilComplex]
  · refine toInfinity_injective 0 ?_
    have h := differential trefoilComplex 1 0
    have hX := FurtherTheory.SurgeryCone.toInfinity_single_X_pow 0 1 (2 : Fin 3)
    rw [FurtherTheory.SurgeryCone.infinityDifferential_trefoil, infinityDifferential_single] at h
    rw [pow_one] at hX
    rw [map_add, hX, FurtherTheory.SurgeryCone.toInfinity_single_one]
    simpa [trefoilComplex, mapDomain_add] using h.symm

end Published3.ExchangeBasepointsSanity
