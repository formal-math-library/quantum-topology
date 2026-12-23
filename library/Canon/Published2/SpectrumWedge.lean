/-
The wedge of a family of spectra.
-/
import Canon.AlgebraicTopology.StableHomotopy.Colimit
import Canon.Published2.WedgeSum

/-!
# The wedge of spectra

## Main definitions

* `Published2.SpectrumWedge.wedge E`: the wedge `⋁ⱼ Eⱼ` of a family of spectra.
* `Published2.SpectrumWedge.inclusion E j`: the inclusion `Eⱼ → ⋁ⱼ Eⱼ`.
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace Published2.SpectrumWedge

/-- A map out of the product of a space with a disjoint union of two spaces is continuous if it is
continuous on both parts. -/
private theorem continuous_prod_sum {T Y Z W : Type*} [TopologicalSpace T] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {g : T × (Y ⊕ Z) → W}
    (h : Continuous fun p : T × Y => g (p.1, .inl p.2))
    (h' : Continuous fun p : T × Z => g (p.1, .inr p.2)) : Continuous g :=
  Homeomorph.prodSumDistrib.symm.comp_continuous_iff'.1 (continuous_sum_dom.2 ⟨h, h'⟩)

variable {J : Type u} (E : J → SequentialSpectrum.{u})

/-- The **wedge** `⋁ⱼ Eⱼ` of a family of spectra: its `n`-th space is the wedge sum of the `n`-th
spaces of the `Eⱼ`, and its structure maps restrict to those of the `Eⱼ`.

Original citation: Adams, Stable Homotopy and Generalised Homology.
See more: standard notion (Malkiewich, Spectra and stable homotopy theory (draft, August 2023), Definitions
2.3.1 and 2.3.13) -/
def wedge : SequentialSpectrum.{u} where
  space n := WedgeSum.Wedge fun j => (E j).base n
  base n := WedgeSum.basePoint fun j => (E j).base n
  structMap n := ⟨fun p => Quot.lift
      (Sum.elim (fun _ => WedgeSum.basePoint fun j => (E j).base (n + 1)) fun x =>
        WedgeSum.inclusion (fun j => (E j).base (n + 1)) x.1 ((E x.1).structMap n (p.1, x.2)))
      (by
        rintro _ _ ⟨j, rfl, rfl⟩
        exact Quot.sound ⟨j, rfl, congrArg (fun y => Sum.inr (Sigma.mk j y))
          ((E j).structMap_base n p.1)⟩)
      p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_prod_sum continuous_const
      (continuous_prod_sigma fun j =>
        (WedgeSum.inclusion (fun j => (E j).base (n + 1)) j).continuous.comp
          ((E j).structMap n).continuous))⟩
  structMap_zero n := by
    rintro ⟨_ | x⟩
    · rfl
    · exact (Quot.sound ⟨x.1, rfl, congrArg (fun y => Sum.inr (Sigma.mk x.1 y))
        ((E x.1).structMap_zero n x.2)⟩).symm
  structMap_one n := by
    rintro ⟨_ | x⟩
    · rfl
    · exact (Quot.sound ⟨x.1, rfl, congrArg (fun y => Sum.inr (Sigma.mk x.1 y))
        ((E x.1).structMap_one n x.2)⟩).symm
  structMap_base n t := rfl

/-- The **inclusion** of the member `Eⱼ` in the wedge of a family of spectra.

Original citation: Adams, Stable Homotopy and Generalised Homology.
See more: standard notion (Malkiewich, Spectra and stable homotopy theory (draft, August 2023), Definitions
2.3.1 and 2.3.13) -/
def inclusion (j : J) : E j ⟶ wedge E where
  app n := WedgeSum.inclusion (fun j => (E j).base n) j
  app_base _ := (Quot.sound ⟨j, rfl, rfl⟩).symm
  app_structMap _ _ _ := rfl

end Published2.SpectrumWedge
