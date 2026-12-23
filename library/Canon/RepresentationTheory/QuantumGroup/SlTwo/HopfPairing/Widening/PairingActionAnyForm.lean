import Canon.RepresentationTheory.QuantumGroup.SlTwo.HopfPairing

namespace PairingActionAnyForm

/-- Over `ℚ`, with `C = ℚ` the trivial coalgebra and `β(a, y) = 2ay`: on the regular right and
left comodule `ℚ`, `a · v = 2av` (both actions are evaluated), while `β(1, 1) = 2 ≠ 1 = ε(1)`,
so `β` is not a Hopf pairing, and `1` does not act as the identity.
Catalogue: qt-con-comodule-to-module-construction-via-a-hopf-pairing. -/
theorem pairingAction_twice_mul :
    (∀ a v : ℚ, RightComodule.pairingAction ((2 : ℚ) • LinearMap.mul ℚ ℚ)
      (RightComodule.self ℚ ℚ) a v = 2 * a * v) ∧
    (∀ a v : ℚ, LeftComodule.pairingAction ((2 : ℚ) • LinearMap.mul ℚ ℚ)
      (LeftComodule.self ℚ ℚ) a v = 2 * a * v) ∧
    ((2 : ℚ) • LinearMap.mul ℚ ℚ) 1 1 ≠ Coalgebra.counit (R := ℚ) (A := ℚ) 1 ∧
    RightComodule.pairingAction ((2 : ℚ) • LinearMap.mul ℚ ℚ) (RightComodule.self ℚ ℚ) 1 ≠ 1 := by
  have hR : ∀ a v : ℚ, RightComodule.pairingAction ((2 : ℚ) • LinearMap.mul ℚ ℚ)
      (RightComodule.self ℚ ℚ) a v = 2 * a * v := by
    intro a v
    simp [RightComodule.pairingAction, RightComodule.self]
    ring
  refine ⟨hR, ?_, ?_, ?_⟩
  · intro a v
    simp [LeftComodule.pairingAction, LeftComodule.self]
    ring
  · norm_num
  · intro h
    have h1 := LinearMap.congr_fun h 1
    rw [hR] at h1
    norm_num at h1

/-- The printed case back: where `⟨1, ·⟩ = ε` (as for a Hopf pairing), `1` acts as the identity
on every right comodule, by the counit law of the coaction.
Catalogue: qt-con-comodule-to-module-construction-via-a-hopf-pairing. -/
theorem pairingAction_one_of_pair_one {k : Type*} [CommRing k] {U C V : Type*} [Ring U]
    [Algebra k U] [AddCommGroup C] [Module k C] [Coalgebra k C] [AddCommGroup V] [Module k V]
    (β : U →ₗ[k] C →ₗ[k] k) (h : β 1 = Coalgebra.counit) (ρ : RightComodule k C V) :
    RightComodule.pairingAction β ρ 1 = 1 := by
  ext v
  have := LinearMap.congr_fun ρ.coact_counit v
  simpa [RightComodule.pairingAction, h] using this

end PairingActionAnyForm
