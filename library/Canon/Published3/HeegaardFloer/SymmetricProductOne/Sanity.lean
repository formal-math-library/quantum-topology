/-
Tests for the first symmetric product of a Riemann surface.
-/
import Canon.Published3.HeegaardFloer.SymmetricProductOne
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct

/-!
# The first symmetric product of a Riemann surface, tested

A point goes to the unordered tuple with this entry, and the product torus of one curve is the
curve.  In the coordinate of the first symmetric product given by a chart of the surface, the
coefficient of the monic polynomial with one zero, the map is minus the chart.  For two entries the
corresponding map into the second symmetric product is not surjective.
-/

namespace Published3.SymmetricProductOneSanity

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- A point of the surface goes to the unordered tuple with this one entry. -/
theorem symmetricProductOne_apply (x : S) :
    symmetricProductOne S x = SymmetricProductSpace.mk fun _ => x :=
  rfl

/-- The inverse sends an unordered tuple with one entry to its entry. -/
theorem symmetricProductOne_symm_mk (p : Fin 1 → S) :
    (symmetricProductOne S).symm (SymmetricProductSpace.mk p) = p 0 :=
  (Equiv.symm_apply_eq _).2
    (congrArg SymmetricProductSpace.mk (funext fun i => congrArg p (Subsingleton.elim i 0)))

/-- The product torus of one curve is the curve. -/
theorem preimage_torus (γ : Fin 1 → Set S) :
    symmetricProductOne S ⁻¹' HeegaardFloer.torus γ = γ 0 := by
  ext x
  constructor
  · rintro ⟨p, hp, h⟩
    have h1 := congrArg (symmetricProductOne S).symm h
    rw [symmetricProductOne_symm_mk, Diffeomorph.symm_apply_apply] at h1
    exact h1 ▸ hp 0
  · exact fun hx => ⟨fun _ => x, fun k => Subsingleton.elim 0 k ▸ hx, rfl⟩

/-- In the coordinate of the first symmetric product given by a function `φ` on the surface, the map
is minus `φ`: the polynomial with the zero `φ x` is `X - φ x`. -/
theorem coefficients_symmetricProductOne (φ : S → ℂ) (x : S) (i : Fin 1) :
    SymmetricProductSpace.coefficients φ (symmetricProductOne S x) i = -φ x :=
  (SymmetricProductSpace.coefficients_mk φ _ i).trans (by simp)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- For a surface with more than one point, the pairs with equal entries are not all the points of
the second symmetric product. -/
theorem not_surjective_mk_const [Nontrivial S] :
    ¬ Function.Surjective fun x : S => (SymmetricProductSpace.mk fun _ : Fin 2 => x) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  obtain ⟨x, hx⟩ := h (SymmetricProductSpace.mk ![a, b])
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hx
  have h0 := congrFun hσ 0
  have h1 := congrFun hσ 1
  exact hab (h0.trans h1.symm)

end Published3.SymmetricProductOneSanity
