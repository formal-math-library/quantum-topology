import Canon.Other.Proofs.Lemmas.Manifold.PointPushGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandImage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SliceWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SurfaceGroupTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SkeinAction
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry

/-!
# Bands of conjugated letters

A diffeomorphism of a pointed surface carries a band through the point to one along the image
class, and an operator that follows it carries the product of polynomials in the two curves beside
the band to that of the image band. So bands of letters, with their pushes and operators, give
bands of all letters conjugated by powers of the twists.

## Main definitions

* `Canon.QuantumRep.markedLoopAction`: the action of a diffeomorphism of a pointed surface on the
  loops;
* `Canon.QuantumRep.HasPairValue`: the value of the two curves beside a band;
* `Canon.QuantumRep.IsLetterBand`: a band with a push along its class and the value of its pair;
* `Canon.QuantumRep.conjugateClass`, `Canon.QuantumRep.conjugateBand`: the class and the band of a
  conjugated letter.

## Main results

* `Canon.QuantumRep.IsLetterBand.map`, `Canon.QuantumRep.IsLetterBand.reverse`;
* `Canon.QuantumRep.isLetterBand_conjugateLetter`.
-/

noncomputable section

open Set Function
open Polynomial (aeval)
open scoped Manifold ContDiff Polynomial

namespace Canon.QuantumRep

open Skein.Torus (planeManifoldOrientation)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {o : ManifoldOrientation (𝓡 2) M} {x₀ : M}

omit [T2Space M] in
/-- A diffeomorphism of a pointed surface fixes the point. -/
theorem apply_marked (f : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)) :
    (f : M ≃ₜ M) x₀ = x₀ := by
  simpa using (apply_mem_iff f x₀).2 (by simp)

/-- The action of a diffeomorphism of a pointed surface on the loops at the point. -/
def markedLoopAction (f : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)) :
    FundamentalGroup M x₀ →* FundamentalGroup M x₀ :=
  FundamentalGroup.mapOfEq ⟨(f : M ≃ₜ M), (f : M ≃ₜ M).continuous⟩ (apply_marked f)

/-- A member of the group as a diffeomorphism. -/
def markedToDiffeomorph (f : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)) :
    M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M where
  toEquiv := (f : M ≃ₜ M).toEquiv
  contMDiff_toFun := f.2.1.1
  contMDiff_invFun := f.2.1.2

/-- The class of a conjugated letter. -/
def conjugateClass {g : ℕ} (c : Fin g → Bool → FundamentalGroup M x₀)
    (fD : Fin g → markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M))
    (p : (Fin g × Bool) × List (Fin g × ℤ)) : FundamentalGroup M x₀ :=
  p.2.foldr (fun kn γ => markedLoopAction (fD kn.1 ^ kn.2) γ) (c p.1.1 p.1.2)

/-- The band of a conjugated letter. -/
def conjugateBand {g : ℕ} (e : Fin g → Bool → ℝ × ℝ → M)
    (fD : Fin g → markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M))
    (p : (Fin g × Bool) × List (Fin g × ℤ)) : ℝ × ℝ → M :=
  p.2.foldr (fun kn b => ⇑((fD kn.1 ^ kn.2 : markedDiffeomorphismGroup o _) : M ≃ₜ M) ∘ b)
    (e p.1.1 p.1.2)

variable {R : Type*} [CommRing R] {A : Rˣ} {B : Type*} [Ring B] [Algebra R B]
  (Φ : SkeinAlgebra (o.restrict (puncturedOpens ({x₀} : Finset M))) R A →ₐ[R] B) (P Q : R[X])

/-- The value of `P` at the curve over the band at level `1` times that of `Q` at level `-1` is
`u`. -/
def HasPairValue (e : ℝ × ℝ → M) (u : B) : Prop :=
  ∀ p q : SimpleClosedCurve (𝓡 2) (puncturedOpens ({x₀} : Finset M)),
    Subtype.val '' p.range = range (fun θ => e (θ, 1)) →
    Subtype.val '' q.range = range (fun θ => e (θ, -1)) →
    aeval (Φ (SkeinAlgebra.mk _ R A p.flatLift)) P *
      aeval (Φ (SkeinAlgebra.mk _ R A q.flatLift)) Q = u

/-- A positive band through the point with the class `γ`, along which the diffeomorphism `f` is a
push, and whose pair has the value `u`. -/
def IsLetterBand (e : ℝ × ℝ → M) (γ : FundamentalGroup M x₀)
    (f : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)) (u : B) : Prop :=
  ∃ (he : IsAnnularBand (𝓡 2) e) (h0 : e (0, 0) = x₀),
    IsOrientationPreserving planeManifoldOrientation o e ∧ BandDipole.loopClass he h0 = γ ∧
      (∃ φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M, IsPointPush x₀ γ φ ∧ ∀ x, (f : M ≃ₜ M) x = φ x) ∧
      HasPairValue Φ P Q e u

variable {Φ P Q} {e : ℝ × ℝ → M} {γ : FundamentalGroup M x₀}
  {f : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)} {u : B}

/-- A diffeomorphism carries a band of a letter to one of the conjugate letter, and an operator
that follows it conjugates the value. -/
theorem IsLetterBand.map (h : IsLetterBand Φ P Q e γ f u)
    (F : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)) {T T' : B}
    (hT : ∀ y, T * Φ y = Φ (skeinMap _ R A (restrictDiffeo F) y) * T) (hTT' : T * T' = 1) :
    IsLetterBand Φ P Q (⇑(F : M ≃ₜ M) ∘ e) (markedLoopAction F γ) (F * f * F⁻¹)
      (T * u * T') := by
  obtain ⟨he, h0, hpos, hγ, ⟨φ, hφ, hfφ⟩, hu⟩ := h
  set Θ := markedToDiffeomorph F
  have hx : Θ x₀ = x₀ := apply_marked F
  refine ⟨he.comp_diffeomorphism F.2.1, (congrArg Θ h0).trans hx,
    F.2.2.1.comp hpos (Θ.contMDiff.mdifferentiable (by simp))
      (he.contMDiff.mdifferentiable (by simp)),
    (BandDipole.loopClass_comp_diffeomorphism he h0 F.2.1 hx).trans (congrArg _ hγ),
    ⟨_, hφ.conj Θ hx, fun x => ?_⟩, fun p q hp hq => ?_⟩
  · show (F : M ≃ₜ M) ((f : M ≃ₜ M) ((F : M ≃ₜ M).symm x)) = Θ (φ (Θ.symm x))
    rw [hfφ]
    rfl
  · have pull : ∀ (p' : SimpleClosedCurve (𝓡 2) (puncturedOpens ({x₀} : Finset M))) (t : ℝ),
        Subtype.val '' p'.range = range (fun θ => (F : M ≃ₜ M) (e (θ, t))) →
        Subtype.val '' (mapCurve F⁻¹ p').range = range (fun θ => e (θ, t)) ∧
          puncturedMap F '' (mapCurve F⁻¹ p').range = p'.range := fun p' t hp' => by
      have hr : (mapCurve F⁻¹ p').range = puncturedMap F⁻¹ '' p'.range := by
        rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
        rfl
      refine ⟨?_, by rw [hr, ← image_comp, ← puncturedMap_mul, mul_inv_cancel, puncturedMap_one,
        image_id]⟩
      rw [hr, image_image,
        show (fun x => (puncturedMap F⁻¹ x).1) = (F : M ≃ₜ M).symm ∘ Subtype.val from rfl,
        image_comp, hp', ← range_comp]
      exact congrArg range (funext fun θ => (F : M ≃ₜ M).symm_apply_apply _)
    obtain ⟨hp₀, ep⟩ := pull p 1 hp
    obtain ⟨hq₀, eq₀⟩ := pull q (-1) hq
    have key : ∀ (p' p'' : SimpleClosedCurve (𝓡 2) (puncturedOpens ({x₀} : Finset M)))
        (S : R[X]), puncturedMap F '' p''.range = p'.range →
        T * aeval (Φ (SkeinAlgebra.mk _ R A p''.flatLift)) S =
          aeval (Φ (SkeinAlgebra.mk _ R A p'.flatLift)) S * T := fun p' p'' S hr => by
      rw [Polynomial.aeval_algHom_apply, hT, ← Polynomial.aeval_algHom_apply,
        ← Polynomial.aeval_algHom_apply]
      congr 4
      exact SkeinAlgebra.map_mk_flatLift_of_range_eq A (contMDiff_puncturedMap F)
        (injective_puncturedMap F) (isOrientationPreserving_puncturedMap F) p'' p' hr
    rw [← hu _ _ hp₀ hq₀, ← mul_assoc T, key p _ P ep, mul_assoc _ T, key q _ Q eq₀]
    simp [mul_assoc, hTT']

/-- The band of a letter turned by half a turn is one of the inverse letter, with the two curves
exchanged. -/
theorem IsLetterBand.reverse (h : IsLetterBand Φ P Q e γ f u) {v : B}
    (hv : ∀ p q : SimpleClosedCurve (𝓡 2) (puncturedOpens ({x₀} : Finset M)),
      Subtype.val '' p.range = range (fun θ => e (θ, 1)) →
      Subtype.val '' q.range = range (fun θ => e (θ, -1)) →
        aeval (Φ (SkeinAlgebra.mk _ R A q.flatLift)) P *
          aeval (Φ (SkeinAlgebra.mk _ R A p.flatLift)) Q = v) :
    IsLetterBand Φ P Q (fun z => e (-z)) γ⁻¹ f⁻¹ v := by
  obtain ⟨he, h0, hpos, hγ, ⟨φ, hφ, hfφ⟩, -⟩ := h
  refine ⟨he.comp_neg, by simp [h0],
    hpos.comp isOrientationPreserving_neg (he.contMDiff.mdifferentiable (by simp))
      (differentiable_id.neg (𝕜 := ℝ)).mdifferentiable,
    (BandDipole.loopClass_comp_neg he h0).trans (congrArg _ hγ),
    ⟨φ.symm, hφ.symm, fun x => ?_⟩, fun p q hp hq => ?_⟩
  · show (f : M ≃ₜ M).symm x = φ.symm x
    rw [Homeomorph.symm_apply_eq, hfφ, Diffeomorph.apply_symm_apply]
  · have e' : ∀ s, range (fun θ => e (-(θ, s))) = range (fun θ => e (θ, -s)) := fun s =>
      (Equiv.neg ℝ).surjective.range_comp (fun θ => e (θ, -s))
    rw [e'] at hp hq
    rw [neg_neg] at hq
    exact hv q p hq hp

/-- Bands of letters and operators that follow the twists give bands of all conjugated letters. -/
theorem isLetterBand_conjugateLetter {A : ℂˣ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {Φ : SkeinAlgebra (o.restrict (puncturedOpens ({x₀} : Finset M))) ℂ A →ₐ[ℂ] Module.End ℂ V}
    {P Q : ℂ[X]} {g : ℕ}
    {fU : Fin g → Bool → markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)}
    {fD : Fin g → markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)}
    {c : Fin g → Bool → FundamentalGroup M x₀} {U : Fin g → Bool → Module.End ℂ V}
    {D : Fin g → (Module.End ℂ V)ˣ}
    {e : Fin g → Bool → ℝ × ℝ → M}
    (hU : ∀ i pos, IsLetterBand Φ P Q (e i pos) (c i pos) (fU i pos) (U i pos))
    (hD : ∀ k y, (D k : Module.End ℂ V) * Φ y =
      Φ (skeinMap _ ℂ A (restrictDiffeo (fD k)) y) * D k)
    (p : (Fin g × Bool) × List (Fin g × ℤ)) :
    IsLetterBand Φ P Q (conjugateBand e fD p) (conjugateClass c fD p) (conjugateLetter fU fD p)
      (StrandShift.letterOperator U D p) := by
  set σ := (skeinMap (o.restrict (puncturedOpens ({x₀} : Finset M))) ℂ A).comp restrictDiffeo
  have hpow : ∀ (k : Fin g) (n : ℤ) y, ((D k ^ n : (Module.End ℂ V)ˣ) : Module.End ℂ V) * Φ y =
      Φ (σ (fD k ^ n) y) * ((D k ^ n : (Module.End ℂ V)ˣ) : Module.End ℂ V) := by
    intro k n
    induction n using Int.induction_on with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [zpow_add_one, Units.val_mul, mul_assoc, hD, ← mul_assoc,
        show skeinMap _ ℂ A (restrictDiffeo (fD k)) y = σ (fD k) y from rfl, ih, mul_assoc,
        zpow_add_one (fD k), map_mul]
      rfl
    | pred n ih =>
      intro y
      have hinv : ((D k)⁻¹ : (Module.End ℂ V)ˣ).val * Φ y =
          Φ (σ (fD k)⁻¹ y) * ((D k)⁻¹ : (Module.End ℂ V)ˣ).val := by
        rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hD, mul_assoc, Units.mul_inv, mul_one]
        show _ = Φ ((σ (fD k) * σ (fD k)⁻¹) y)
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [zpow_sub_one, Units.val_mul, mul_assoc, hinv, ← mul_assoc, ih, mul_assoc,
        zpow_sub_one (fD k), map_mul]
      rfl
  obtain ⟨x, tw⟩ := p
  induction tw with
  | nil => exact hU x.1 x.2
  | cons kn tw ih =>
    have h := ih.map (fD kn.1 ^ kn.2) (T' := ((D kn.1 ^ (-kn.2) : (Module.End ℂ V)ˣ) :
      Module.End ℂ V)) (hpow kn.1 kn.2) (by rw [← Units.val_mul, ← zpow_add]; simp)
    simpa [conjugateBand, conjugateClass, conjugateLetter, StrandShift.letterOperator, zpow_neg]
      using h

end Canon.QuantumRep

end
