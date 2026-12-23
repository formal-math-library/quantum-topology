import Canon.Lemmas.FundamentalGroup.WindingSign
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Skein.BarrettCurve
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShadowGroupSkein
import Canon.Lemmas.Skein.PlanarBarrett
import Canon.Published2.SkeinSignAction
import Canon.Skein.BarrettHom
import Canon.Skein.ClassicalShadow
import Canon.Skein.ModTwoGrading
import Canon.Skein.TraceHom
import Canon.Skein.TwistedCharacter

/-!
# Tests for the sign action on the skein algebra

* Values: the class of a knot, and that of a simple closed curve `γ`, is multiplied by `ε(γ)`; the
  part of the skein algebra in degree `v` is multiplied by `ε(v)`; the base point does not matter.
* On the open annulus the class that is not trivial multiplies the circles around the puncture by
  `-1`, so it acts by an automorphism other than the identity.
* The action of `ε` on the skein algebra matches its action on representations, on the classical
  shadows of representations of the skein algebra, and on the spin structures of the Barrett
  homomorphisms.
-/

namespace Published2.SkeinAlgebra.SignActionSanity

open scoped Manifold ContDiff
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [ConnectedSpace S] {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {A : Rˣ} {x : S}

/-- The class of a framed knot is multiplied by the value on an element of the fundamental group
represented by its projection to the surface. -/
theorem signAction_mk_knot (ε : FundamentalGroup S x →* ℤˣ)
    {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {c : C(Circle, S × ℝ)}
    (hc : K.HasCores fun _ : Fin 1 => c) {g : FundamentalGroup S x}
    (hg : g.RepresentsLoop (ContinuousMap.fst.comp c)) :
    signAction o R A x ε (SkeinModule.mk (thickenedOrientation o) R A K) =
      ε g • SkeinModule.mk (thickenedOrientation o) R A K := by
  rw [signAction_mk o R A ε hc (γ := fun _ => g) fun _ => hg, Fin.prod_univ_one]

/-- The class of a simple closed curve `γ` is multiplied by `ε(γ)`. -/
theorem signAction_curveClass (ε : FundamentalGroup S x →* ℤˣ) {γ : C(Circle, S)}
    (hinj : Function.Injective γ) (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) {g : FundamentalGroup S x} (hg : g.RepresentsLoop γ) :
    signAction o R A x ε (curveClass o R A (Set.range γ)) =
      ε g • curveClass o R A (Set.range γ) := by
  obtain ⟨K, hK, hc⟩ := KCF.exists_hasCores_curveClass o R A γ hinj hsm hreg hint
  rw [hK]
  exact signAction_mk_knot ε hc hg

/-- The base point does not matter: classes at two base points that correspond along a path act in
the same way. -/
theorem signAction_path {y : S} (p : Path x y) (ε : FundamentalGroup S y →* ℤˣ) :
    signAction o R A x
        (ε.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) =
      signAction o R A y ε := by
  have : PathConnectedSpace S := ChartedSpace.pathConnectedSpace_of_modelWithCorners I S
  refine AlgEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective
    (SkeinModule.hom_ext _ R A fun K => ?_))
  obtain ⟨n, c, hc⟩ := K.exists_hasCores
  choose g hg using fun i =>
    FundamentalGroup.exists_representsLoop x (ContinuousMap.fst.comp (c i))
  exact (signAction_mk o R A _ hc hg).trans (signAction_mk o R A ε hc fun i =>
    (FundamentalGroup.representsLoop_mulEquivOfPath_iff p).2 (hg i)).symm

/-- On the part of the skein algebra in degree `v ∈ H₁(S × ℝ; ℤ/2)` the class `ε` acts by the scalar
`ε(v)`. -/
theorem signAction_of_mem_gradedPart (ε : FundamentalGroup S x →* ℤˣ)
    {v : ModTwoClass (S × ℝ) (x, 0)} {a : Skein.SkeinAlgebra o R A}
    (ha : a ∈ SkeinModule.gradedPart (thickenedOrientation o) R A (x, 0) v) :
    signAction o R A x ε a =
      v.1 (ε.comp (FundamentalGroup.mapOfEq ContinuousMap.fst rfl)) • a := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨K, ⟨n, c, γ, hc, hγ, rfl⟩, rfl⟩
    rw [signAction_mk o R A ε hc fun i => (hγ i).map_of_eq ContinuousMap.fst rfl,
      Subgroup.val_finsetProd, Finset.prod_apply]
    rfl
  · simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, smul_add]
  · intro r a _ ha
    rw [map_smul, ha, smul_comm]

/-- The action on the skein algebra matches the action on representations: the trace homomorphism
of the representation `ε r` is that of `r` after the automorphism of `ε`. -/
theorem traceHom_comp_signAction (hE : Module.finrank ℝ E = 2) (ε : FundamentalGroup S x →* ℤˣ)
    {r r' : FundamentalGroup S x →* Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hr : ∀ g, (r' g : Matrix (Fin 2) (Fin 2) ℂ) = ε g • (r g : Matrix (Fin 2) (Fin 2) ℂ)) :
    (SkeinAlgebra.traceHom hE o x r).comp (signAction o ℂ (-1) x ε).toAlgHom =
      SkeinAlgebra.traceHom hE o x r' := by
  refine (SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x r').unique
    (fun K c g hc hg => ?_)
    (Classical.choose_spec (SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x r').exists)
  have h := Classical.choose_spec
    (SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x r).exists K c g hc hg
  change SkeinAlgebra.traceHom hE o x r (signAction o ℂ (-1) x ε (SkeinModule.mk _ ℂ (-1) K)) = _
  rw [signAction_mk_knot ε hc hg, hr, Matrix.trace_smul, Units.smul_def, Units.smul_def, map_zsmul,
    ← smul_neg]
  exact congrArg _ h

/-- The action on the skein algebra matches the action on classical shadows: when the order `N` of
`A ^ 2` is odd and the character `r` is a classical shadow of the representation `ρ`, the character
`ε r` is one of `ρ` after the automorphism of `ε`. -/
theorem isClassicalShadow_comp_signAction {A : ℂˣ} (hA : Odd (orderOf ((A : ℂ) ^ 2)))
    (ε : FundamentalGroup S x →* ℤˣ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V}
    {r r' : CharacterVariety.characterSet (FundamentalGroup S x)} (hr : ∀ g, r'.1 g = ε g • r.1 g)
    (h : IsClassicalShadow o A ρ r) :
    IsClassicalShadow o A (ρ.comp (signAction o ℂ A x ε).toAlgHom) r' := by
  refine ⟨h.1, h.2.1, fun γ hinj hsm hreg hint g hg => ?_⟩
  have hγ := h.2.2 γ hinj hsm hreg hint g hg
  change Polynomial.aeval (ρ (signAction o ℂ A x ε (curveClass o ℂ A (Set.range γ)))) _ = _
  rw [signAction_curveClass ε hinj hsm hreg hint hg, hr]
  rcases Int.units_eq_one_or (ε g) with h1 | h1
  · rw [h1, one_smul, one_smul, hγ]
  · have hC := congrArg (Polynomial.aeval (ρ (curveClass o ℂ A (Set.range γ))))
      (Polynomial.Chebyshev.C_comp_neg_X ℂ (orderOf ((A : ℂ) ^ 2)))
    rw [Polynomial.aeval_comp, hA.neg_one_pow, neg_one_mul, map_neg, map_neg, Polynomial.aeval_X,
      hγ] at hC
    rw [h1, Units.smul_def, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul,
      neg_one_smul, map_neg, hC, neg_smul, neg_neg, neg_neg]

section Barrett

open Manifold Manifold.PuncturedTangentBundle

/-- The action on the skein algebra matches the action on spin structures: if `B` is the Barrett
homomorphism of the spin structure `ξ`, then `B` followed by the automorphism of `ε` is that of the
spin structure `ε ξ`. -/
theorem isBarrettHom_signAction_comp [Fact (Module.finrank ℝ E = 2)]
    {v₀ : PuncturedTangentBundle I S} {ξ : Surface.SpinStructureB I S v₀}
    {B : Skein.SkeinAlgebra o R 1 →ₐ[R] Skein.SkeinAlgebra o R (-1)} (hB : IsBarrettHom o ξ B)
    (ε : FundamentalGroup S (proj v₀) →* ℤˣ) :
    IsBarrettHom o (ξ.twist ε) ((signAction o R (-1) (proj v₀) ε).toAlgHom.comp B) := by
  refine isBarrettHom_of_forall_curve fun γ hinj hsm hreg hint g hg => ?_
  have hγ : (FundamentalGroup.map proj v₀ g).RepresentsLoop γ := hg.map proj
  change signAction o R (-1) (proj v₀) ε (B _) = _
  rw [hB.apply_curveClass hinj hsm hreg hint hg, map_smul,
    signAction_curveClass ε hinj hsm hreg hint hγ]
  change _ = -(((ξ.toMonoidHom g * ε (FundamentalGroup.map proj v₀ g) : ℤˣ) : ℤ) : R) • _
  rw [Units.val_mul, Int.cast_mul, ← neg_mul, mul_smul, Int.cast_smul_eq_zsmul, Units.smul_def]

end Barrett

section Annulus

open Manifold.PuncturedTangentBundle

attribute [local instance] connectedSpace_units_complex

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ)

/-- On the open annulus `ℂˣ`, the class in `H¹(ℂˣ; ℤ/2)` of the winding number around the puncture
multiplies the class of each circle around the puncture by `-1`. -/
theorem signAction_windingSign_unitsCircle (R : Type*) [CommRing R] (A : Rˣ) (x u : ℂˣ) :
    signAction o R A x (FundamentalGroup.windingSign unitsDirection x)
        (curveClass o R A (Set.range (unitsCircleThrough u))) =
      -curveClass o R A (Set.range (unitsCircleThrough u)) := by
  have : PathConnectedSpace ℂˣ := ChartedSpace.pathConnectedSpace_of_modelWithCorners 𝓘(ℝ, ℂ) ℂˣ
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x (unitsCircleThrough u)
  rw [signAction_curveClass _ (unitsCircleThrough_injective u) (contMDiff_unitsCircleThrough u)
    (mfderiv_unitsCircleThrough_ne_zero u) (fun _ => BoundarylessManifold.isInteriorPoint) hg,
    FundamentalGroup.windingSign_of_representsLoop _ hg, Circle.degree_eq_one_of_eq_mul_const
      (unitsDirection u) (unitsDirection_unitsCircleThrough u), zpow_one, Units.smul_def,
    Units.val_neg, Units.val_one, neg_one_smul]

/-- This class does not act as the identity, at `A = -1` over the complex numbers. -/
theorem signAction_windingSign_ne_one (x : ℂˣ) :
    signAction o ℂ (-1) x (FundamentalGroup.windingSign unitsDirection x) ≠ 1 := fun h =>
  curveClass_ne_neg o (by norm_num) (unitsCircleThrough 1) (unitsCircleThrough_injective 1)
    (contMDiff_unitsCircleThrough 1) (mfderiv_unitsCircleThrough_ne_zero 1)
    (fun _ => BoundarylessManifold.isInteriorPoint)
    ((DFunLike.congr_fun h _).symm.trans (signAction_windingSign_unitsCircle o ℂ (-1) x 1))

end Annulus

end Published2.SkeinAlgebra.SignActionSanity
