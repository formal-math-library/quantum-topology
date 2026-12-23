import Canon.Soergel.Basic

/-!
# Homotopy equivalence of complexes of graded bimodules
-/

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Two complexes of bimodules are homotopy equivalent: there are chain maps in both directions,
homomorphisms of bimodules preserving both degrees, whose composites differ from the identities
by `d ∘ h + h ∘ d` for homomorphisms of bimodules `h` lowering the homological degree by one.

See more: elias-hogancamp-torus-link-homology p.17
See more: hogancamp-mellit-torus-link-homology p.9 -/
def HomotopyEquivalent (M N : BimoduleComplex k n) : Prop :=
  ∃ (f : M.carrier →ₗ[k] N.carrier) (g : N.carrier →ₗ[k] M.carrier)
    (h : M.carrier →ₗ[k] M.carrier) (h' : N.carrier →ₗ[k] N.carrier),
    M.IsHom N 0 f ∧ f ∘ₗ M.d = N.d ∘ₗ f ∧ N.IsHom M 0 g ∧ g ∘ₗ N.d = M.d ∘ₗ g ∧
    M.IsHom M (-1) h ∧ N.IsHom N (-1) h' ∧
    g ∘ₗ f - LinearMap.id = M.d ∘ₗ h + h ∘ₗ M.d ∧
    f ∘ₗ g - LinearMap.id = N.d ∘ₗ h' + h' ∘ₗ N.d

end BimoduleComplex

end Soergel
