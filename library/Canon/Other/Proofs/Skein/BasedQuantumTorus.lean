import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis

/-!
# Multiplicatively linear maps of based quantum tori

A homomorphism of lattices that matches the twistings of two based quantum tori gives a map
between them. The tori themselves are defined in `Canon.Skein.BasedQuantumTorus.Basic`.
-/

namespace Canon.BasedQuantumTorus

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {R : Type*} [CommRing R] (u : Rˣ) (L : Matrix ι ι ℤ)

section Map

variable {u L} {v : Rˣ} {L' : Matrix κ κ ℤ}

/-- The algebra map `M^a ↦ M^(H a)` along a homomorphism of lattices that matches the two
twistings. It is called multiplicatively linear. -/
noncomputable def map (H : (ι → ℤ) →+ (κ → ℤ))
    (h : ∀ a b, v ^ (H a ⬝ᵥ L'.mulVec (H b)) = u ^ (a ⬝ᵥ L.mulVec b)) :
    BasedQuantumTorus u L →ₐ[R] BasedQuantumTorus v L' :=
  lift (fun a => monomial v L' (H a)) (by simp)
    (fun a b => by rw [monomial_mul_monomial, h, map_add])

@[simp]
theorem map_monomial (H : (ι → ℤ) →+ (κ → ℤ))
    (h : ∀ a b, v ^ (H a ⬝ᵥ L'.mulVec (H b)) = u ^ (a ⬝ᵥ L.mulVec b)) (a : ι → ℤ) :
    map H h (monomial u L a) = monomial v L' (H a) := by
  simp [map]

theorem map_injective (H : (ι → ℤ) →+ (κ → ℤ))
    (h : ∀ a b, v ^ (H a ⬝ᵥ L'.mulVec (H b)) = u ^ (a ⬝ᵥ L.mulVec b))
    (hH : Function.Injective H) : Function.Injective (map H h) := by
  have hrepr : ∀ x, (basis v L').repr (map H h x) =
      Finsupp.mapDomain H ((basis u L).repr x) := by
    intro x
    have : (basis v L').repr.toLinearMap ∘ₗ (map H h).toLinearMap =
        Finsupp.lmapDomain R R H ∘ₗ (basis u L).repr.toLinearMap :=
      (basis u L).ext fun a => by simp
    exact LinearMap.congr_fun this x
  intro x y hxy
  refine (basis u L).repr.injective (Finsupp.mapDomain_injective hH ?_)
  rw [← hrepr, ← hrepr, hxy]

end Map

end Canon.BasedQuantumTorus
