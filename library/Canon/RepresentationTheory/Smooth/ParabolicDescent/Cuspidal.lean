import Canon.RepresentationTheory.Smooth.ParabolicDescent
import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Basic
import Canon.NumberTheory.Automorphic.JacquetLanglands.CartanSubgroup

noncomputable section

open MeasureTheory

namespace Matrix.GeneralLinearGroup

variable (F : Type*) [Field F]

/-- `Ĝ_F`, the set of regular elements of `GL₂(F)`: those with distinct eigenvalues, in the sense
of `AutomorphicForm.IsRegularElement` (on `2 × 2` matrices: characteristic polynomial separable).
See more: jacquet-langlands-gl2, p. 123, prose.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
def regularSet : Set (GL (Fin 2) F) :=
  {g | AutomorphicForm.IsRegularElement F (g : Matrix (Fin 2) (Fin 2) F)}

/-- `B̂_F = B_F ∩ Ĝ_F`, the regular elements of the subgroup `B_F` (a Cartan subgroup in the
source).
See more: jacquet-langlands-gl2, p. 123, prose.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
def regularPart (B : Subgroup (GL (Fin 2) F)) : Set (GL (Fin 2) F) :=
  (B : Set (GL (Fin 2) F)) ∩ regularSet F

/-- `B̂_F^G = {g⁻¹bg | b ∈ B̂_F, g ∈ G_F}`, the `G_F`-conjugates of the regular elements of `B_F`.
See more: jacquet-langlands-gl2, p. 123, prose.
Catalogue: nt-not-notation-f-b-f-b-f-g-for-regular-elements-and-conjugates-of. -/
def regularConjugates (B : Subgroup (GL (Fin 2) F)) : Set (GL (Fin 2) F) :=
  {x | ∃ b ∈ regularPart F B, ∃ g : GL (Fin 2) F, x = g⁻¹ * b * g}

end Matrix.GeneralLinearGroup

namespace LieAlgebra

/-- The special cusp forms `φ ∈ C_c^∞(𝔤_e)`: locally constant, compactly supported, with support
inside the elliptic regular semisimple set `𝔤_e` (centraliser elliptic modulo `A = A_G`). For these
the integral defining `I_φ` converges as a double integral.
See more: clay-harmonic-analysis-trace-formula, Introduction, unnumbered, prose, p. 397.
Catalogue: nt-def-cusp-form. -/
def IsSpecialCuspForm (K : Type*) [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [Module.Free K L] [TopologicalSpace L] (G : Type*) [Group G]
    [TopologicalSpace G] [MulAction G L] (A : Subgroup G) (φ : L → ℂ) : Prop :=
  φ ∈ smoothCompactSupport L ∧ tsupport φ ⊆ ellipticLocus K G A

section Descent

variable {𝔤 : Type*} [AddCommGroup 𝔤] [TopologicalSpace 𝔤]

/-- Harish-Chandra's cusp forms on `𝔤`: `f ∈ C_c^∞(𝔤)` whose parabolic descent
`f^P(Y) = ∫_𝔲 f(Y + Z) dZ` vanishes identically for every proper parabolic `P = MU`, here each
member `(𝔪 i, 𝔲 i, dZ i)` of the caller's family of proper parabolics.
See more: clay-harmonic-analysis-trace-formula, §13.2.
Catalogue: nt-def-cuspidal-function-on-a-reductive-lie-algebra. -/
def IsCuspForm [MeasurableSpace 𝔤] {ι : Type*} (m u : ι → AddSubgroup 𝔤)
    (dZ : ∀ i, Measure (u i)) (f : 𝔤 → ℂ) : Prop :=
  f ∈ smoothCompactSupport 𝔤 ∧ ∀ i, parabolicDescent (m i) (u i) (dZ i) f = 0

variable {G : Type*} [Group G] [MeasurableSpace G] [MulAction G 𝔤] [MeasurableSpace 𝔤]

/-- The invariant distribution `I_φ(f) = ∫_G ∫_𝔤 φ(X) f(g⁻¹Xg) dX dg` on `C_c^∞(𝔤)` attached to a
cusp form `φ`, for measures `dg` on `G` and `dX` on `𝔤`; `g⁻¹Xg` is `g⁻¹ • X`. The inner and outer
integrals converge (`hin`, `hout`; a theorem of the source for `φ` a cusp form).
See more: clay-harmonic-analysis-trace-formula, Introduction, (0.0.8).
Catalogue: nt-def-the-invariant-distribution-i-phi-attached-to-a-cusp-form-phi. -/
def cuspFormDistribution (dg : Measure G) (dX : Measure 𝔤) (φ : 𝔤 → ℂ)
    (hin : ∀ f ∈ smoothCompactSupport 𝔤, ∀ g : G, Integrable (fun X => φ X * f (g⁻¹ • X)) dX)
    (hout : ∀ f ∈ smoothCompactSupport 𝔤,
      Integrable (fun g : G => ∫ X, φ X * f (g⁻¹ • X) ∂dX) dg) :
    Module.Dual ℂ (smoothCompactSupport 𝔤) where
  toFun f := ∫ g, ∫ X, φ X * (f : 𝔤 → ℂ) (g⁻¹ • X) ∂dX ∂dg
  map_add' f f' := by
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    rw [← integral_add (hout f f.2) (hout f' f'.2)]
    exact integral_congr_ae (ae_of_all _ fun g => integral_add (hin f f.2 g) (hin f' f'.2 g))
  map_smul' c f := by
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm _ c, integral_const_mul]

end Descent

end LieAlgebra
