import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Mathlib.FieldTheory.Perfect

/-!
# The Kottwitz set over a field that is not algebraically closed

Over `k = 𝔽_p` the Frobenius of `L = W(k)[1/p]` is the identity, so `b σ` is the linear map
`ρ(b)`, and a constant group functor, which is not corepresentable, has two classes in `B(G)`.
-/

noncomputable section

namespace KottwitzSetWidening

open CategoryTheory TensorProduct WittVector
open scoped Isocrystal

variable (p : ℕ) [Fact p.Prime]

/-- Over `k = 𝔽_p`, which is not algebraically closed, `σ` on `K(p, 𝔽_p)` is the identity, as an
automorphism over `L₀`. -/
theorem frobeniusAlgEquiv_zmod :
    FractionRing.frobeniusAlgEquiv p (ZMod p) = AlgEquiv.refl ∧ ¬ IsAlgClosed (ZMod p) := by
  refine ⟨AlgEquiv.ext fun x => ?_, fun h => ?_⟩
  · change FractionRing.frobenius p (ZMod p) x = x
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p (ZMod p)) x
    have hw : ∀ w : WittVector p (ZMod p), FractionRing.frobenius p (ZMod p)
        (algebraMap (WittVector p (ZMod p)) K(p, ZMod p) w) =
          algebraMap (WittVector p (ZMod p)) K(p, ZMod p) w := fun w => by
      rw [FractionRing.frobenius, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      exact congrArg _ (frobenius_zmodp p w)
    rw [map_div₀, hw, hw]
  · have := h
    exact not_finite (ZMod p)

/-- Over `k = 𝔽_p`, which is not algebraically closed, for every group functor `G` over `L₀`,
every `b ∈ G(L)` and every representation `ρ`, the Frobenius `b σ` of `N_b(V)` is, as a map,
the `L`-linear map `ρ(b)`. -/
theorem frobeniusOfElement_zmod
    (G : CommAlgCat.{0} (FractionRing.frobeniusFixedField p (ZMod p)) ⥤ GrpCat.{0})
    (b : G.obj (CommAlgCat.of (FractionRing.frobeniusFixedField p (ZMod p)) K(p, ZMod p)))
    {V : Type} [AddCommGroup V] [Module (FractionRing.frobeniusFixedField p (ZMod p)) V]
    (ρ : AlgebraicGroup.Representation G V)
    (x : K(p, ZMod p) ⊗[FractionRing.frobeniusFixedField p (ZMod p)] V) :
    (GIsocrystal.frobeniusOfElement b ρ).toEquiv x =
      (ρ.act (CommAlgCat.of (FractionRing.frobeniusFixedField p (ZMod p)) K(p, ZMod p))
        b).1 x ∧
    ¬ IsAlgClosed (ZMod p) := by
  refine ⟨?_, (frobeniusAlgEquiv_zmod p).2⟩
  have hbc : (FractionRing.frobeniusBaseChange p (ZMod p) V).toEquiv x = x := by
    have h1 : (FractionRing.frobeniusBaseChange p (ZMod p) V).toEquiv x =
        TensorProduct.congr (FractionRing.frobeniusAlgEquiv p (ZMod p)).toLinearEquiv
          (LinearEquiv.refl (FractionRing.frobeniusFixedField p (ZMod p)) V) x :=
      rfl
    rw [h1, (frobeniusAlgEquiv_zmod p).1, AlgEquiv.toLinearEquiv_refl,
      TensorProduct.congr_refl_refl, LinearEquiv.refl_apply]
  have step : (GIsocrystal.frobeniusOfElement b ρ).toEquiv x =
      (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.act
        (CommAlgCat.of (FractionRing.frobeniusFixedField p (ZMod p)) K(p, ZMod p)) b)).toEquiv
        ((FractionRing.frobeniusBaseChange p (ZMod p) V).toEquiv x) :=
    rfl
  rw [step, hbc]
  rfl

/-- Over `k = 𝔽_p`, which is not algebraically closed, with `G` the constant group functor at
`ℤ/2` (not corepresentable, so no affine group), `B(G)` has two distinct classes `[1] ≠ [a]`. -/
theorem kottwitzSet_const_zmod :
    (Quot.mk _ (1 : Multiplicative (ZMod 2)) : KottwitzSet p (ZMod p)
        ((Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2))))) ≠
      Quot.mk _ (Multiplicative.ofAdd (1 : ZMod 2)) ∧
    ¬ ((Functor.const (CommAlgCat.{0} (FractionRing.frobeniusFixedField p (ZMod p)))).obj
        (GrpCat.of (Multiplicative (ZMod 2))) ⋙ forget GrpCat).IsCorepresentable ∧
    ¬ IsAlgClosed (ZMod p) := by
  refine ⟨fun h => ?_, fun ⟨⟨A, ⟨e⟩⟩⟩ => ?_, (frobeniusAlgEquiv_zmod p).2⟩
  · have key : ∀ g b : Multiplicative (ZMod 2), g * b * g⁻¹ = b := fun g b => by
      rw [mul_comm g b, mul_inv_cancel_right]
    let f : KottwitzSet p (ZMod p)
        ((Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))) →
        Multiplicative (ZMod 2) :=
      Quot.lift (fun b => b) (fun b _ ⟨g, hg⟩ => (hg.trans (key g b)).symm)
    have h' : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) := congrArg f h
    exact one_ne_zero (ofAdd_eq_one.1 h'.symm)
  · let Z : CommAlgCat.{0} (FractionRing.frobeniusFixedField p (ZMod p)) :=
      CommAlgCat.of (FractionRing.frobeniusFixedField p (ZMod p)) PUnit
    have hZ : ∀ u v : A ⟶ Z, u = v := fun u v =>
      CommAlgCat.hom_ext (AlgHom.ext fun _ => Subsingleton.elim _ _)
    have h1 := hZ (e.homEquiv.symm (1 : Multiplicative (ZMod 2)))
      (e.homEquiv.symm (Multiplicative.ofAdd (1 : ZMod 2)))
    have h2 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) :=
      e.homEquiv.symm.injective h1
    exact one_ne_zero (ofAdd_eq_one.1 h2.symm)

end KottwitzSetWidening
