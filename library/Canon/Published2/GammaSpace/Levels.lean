/-
The levels of the spectrum of a Γ-space.
-/
import Canon.Published2.GammaSpace.Value

/-!
# The levels of the spectrum of a Γ-space

The values of a Γ-space at the simplicial spheres are the levels of its spectrum.

## Main definitions

* `Published2.GammaSpace.levelIso`: the level `n` of the spectrum of `A` is `A(S^n)`.
-/

universe u

open CategoryTheory HigherCat Opposite

namespace Published2.GammaSpace

/-- The **levels of the spectrum of a Γ-space** `A` are its values at the spheres: the isomorphism
between `A(S^n)` and the level `n` of the spectrum of `A`.

See more: schwede-symmetric-spectra p.152
Convention: the spectrum is defined for all functors from `Γ`, by collapsing the image of `A⟨0⟩`; the source's Γ-spaces, for which `A⟨0⟩` is a point, are taken here. -/
def levelIso (A : SegalGamma ⥤ SSet.{u}) (h : Limits.IsTerminal (A.obj (0 : ℕ))) (n : ℕ) :
    (value.obj A).obj (sphere n) ≅ (CobordismProgram.deloopingSpectrumSSet A).X n :=
  NatIso.ofComponents fun k => Equiv.toIso
    { toFun := fun x => Quot.mk _ (some x)
      invFun := Quot.lift (fun x => x.getD ((A.map (CobordismProgram.fromZero _)).app k
          ((h.from ((Functor.const _).obj PUnit)).app k PUnit.unit))) (by
        rintro _ _ ⟨rfl, x, rfl⟩
        exact congrArg ((A.map (CobordismProgram.fromZero _)).app k)
          (SSet.yonedaEquiv.symm.injective (h.hom_ext _ _)))
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨_ | x⟩
        exacts [Quot.sound ⟨rfl, _, rfl⟩, rfl] }

end Published2.GammaSpace
