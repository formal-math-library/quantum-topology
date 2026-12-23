/-
The Kauffman bracket of the skeins of the 3-sphere.
-/
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Skein.PeripheralAction

/-!
# The Kauffman bracket of the skeins of the 3-sphere

Every framed link of the 3-sphere is, in the Kauffman bracket skein module, a multiple of the empty
link.  The factor is the Kauffman bracket of the link, and it identifies the skein module of the
3-sphere with the ring of coefficients.

## Main definitions

* `Published3.sphereBracket R A`: the isomorphism from the skein module of the 3-sphere onto the
  ring of coefficients. -/

noncomputable section

namespace Published3

/-- The *Kauffman bracket* `⟨ ⟩ : K_A(S³) → R`: the canonical isomorphism from the skein module of
the 3-sphere onto the ring of coefficients.  It is linear and takes the value `1` at the empty link,
which determines it, because every skein of the 3-sphere is a multiple of the empty link, by a
unique coefficient.  Its value at a framed link of the 3-sphere is the Kauffman bracket of the link.
For an embedding of a 3-manifold `M` in the 3-sphere, the composite with the induced map of skein
modules gives the bracket of the skeins of `M`, read in the sphere.

See more: detcherry-kalfagianni-yang-tv-volume p.5 ; berest-samuelson-double-affine-hecke p.6
Convention: the empty link has the value `1`, so that the trivial framed knot has the value `-A² - A⁻²`; any commutative ring `R` and unit `A` stand for the Laurent polynomials and their variable. -/
def sphereBracket (R : Type*) [CommRing R] (A : Rˣ) : Skein.SphereSkeinModule R A ≃ₗ[R] R :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton R _ (Skein.SphereSkeinModule.empty R A)) <| by
      obtain ⟨e, -, -, he, -⟩ := Skein.SkeinModule.exists_linearEquiv_sphere
        (Manifold.sphereOrientation 3) A
      have h (r : R) : e (r • Skein.SphereSkeinModule.empty R A) = r := by
        rw [map_smul, Skein.SphereSkeinModule.empty, he, smul_eq_mul, mul_one]
      exact ⟨fun r s hrs => (h r).symm.trans ((congrArg e hrs).trans (h s)),
        fun x => ⟨e x, e.injective (h (e x))⟩⟩).symm

end Published3
