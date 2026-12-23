import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Canon.Other.Proofs.Skein.ChekhovFock.Algebra

/-!
# Change of coefficients in based quantum tori

A homomorphism of coefficient rings that carries one parameter to the other induces a semilinear
homomorphism of based quantum tori that keeps the monomials and so the balanced subalgebras.
-/

noncomputable section

namespace Canon.BasedQuantumTorus

variable {ι : Type*} [Fintype ι] {R R' : Type*} [CommRing R] [CommRing R'] {u : Rˣ} {u' : R'ˣ}
  {L : Matrix ι ι ℤ} (φ : R →+* R') (h : Units.map (φ : R →* R') u = u')

include h in
/-- There is a ring homomorphism that keeps the monomials and applies `φ` to the scalars. -/
theorem exists_coeffMap : ∃ f : BasedQuantumTorus u L →+* BasedQuantumTorus u' L,
    (∀ a, f (monomial u L a) = monomial u' L a) ∧ ∀ r x, f (r • x) = φ r • f x := by
  let _ : Algebra R (BasedQuantumTorus u' L) := Algebra.compHom _ φ
  have hs : ∀ (r : R) (x : BasedQuantumTorus u' L), r • x = φ r • x := fun _ _ => rfl
  let f : BasedQuantumTorus u L →ₐ[R] BasedQuantumTorus u' L :=
    lift (fun a => monomial u' L a) (monomial_zero u' L) fun a b => by
      rw [hs, monomial_mul_monomial, ← h, ← map_zpow]
      rfl
  exact ⟨f.toRingHom, fun a => lift_monomial _ _ _ a, fun r x => (map_smul f r x).trans (hs _ _)⟩

/-- The semilinear homomorphism of quantum tori induced by a homomorphism of coefficients. -/
def coeffMap : BasedQuantumTorus u L →+* BasedQuantumTorus u' L := (exists_coeffMap φ h).choose

/-- The change of coefficients keeps monomials. -/
@[simp] theorem coeffMap_monomial (a : ι → ℤ) :
    coeffMap φ h (monomial u L a) = monomial u' L a :=
  (exists_coeffMap φ h).choose_spec.1 a

/-- The change of coefficients is semilinear. -/
@[simp] theorem coeffMap_smul (r : R) (x : BasedQuantumTorus u L) :
    coeffMap φ h (r • x) = φ r • coeffMap φ h x :=
  (exists_coeffMap φ h).choose_spec.2 r x

end Canon.BasedQuantumTorus

namespace Canon.TriangleGluing

open BasedQuantumTorus

variable {E F : Type*} [Fintype E] {R R' : Type*} [CommRing R] [CommRing R'] {ω : Rˣ} {ω' : R'ˣ}

/-- The change of coefficients keeps balanced elements. -/
theorem coeffMap_mem_balancedAlgebra (G : TriangleGluing E F) (φ : R →+* R')
    (h : Units.map (φ : R →* R') ω = ω') {x : G.ChekhovFockAlgebra ω}
    (hx : x ∈ G.balancedAlgebra ω) : coeffMap φ h x ∈ G.balancedAlgebra ω' := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [coeffMap_monomial]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [coeffMap_smul]; exact Subalgebra.smul_mem _ hx _

/-- The change of coefficients between balanced algebras. -/
def balancedCoeffMap (G : TriangleGluing E F) (φ : R →+* R')
    (h : Units.map (φ : R →* R') ω = ω') : G.balancedAlgebra ω →+* G.balancedAlgebra ω' :=
  ((coeffMap φ h).comp (G.balancedAlgebra ω).toSubring.subtype).codRestrict _ fun x =>
    G.coeffMap_mem_balancedAlgebra φ h x.2

/-- On the ambient tori this is the change of coefficients. -/
@[simp] theorem coe_balancedCoeffMap (G : TriangleGluing E F) (φ : R →+* R')
    (h : Units.map (φ : R →* R') ω = ω') (x : G.balancedAlgebra ω) :
    (G.balancedCoeffMap φ h x : G.ChekhovFockAlgebra ω') =
      coeffMap φ h (x : G.ChekhovFockAlgebra ω) :=
  rfl

end Canon.TriangleGluing

end
