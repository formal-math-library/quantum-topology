/-
Tests for the trace homomorphisms from skein algebras to the coordinate ring of the character
variety.
-/
import Canon.Published2.CharacterTrace
import Canon.Lemmas.CharacterVariety.TraceCoordinatePoints
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.BarrettCurve
import Canon.Lemmas.Manifold.PuncturedTangentConnected
import Canon.Lemmas.Skein.Centre.CharacterIso
import Canon.Lemmas.Skein.CharacterRing.Unknot
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShadowGroupSkein
import Canon.Skein.TwistedTraceHom

/-!
# Tests for trace homomorphisms

* At `A = -1`: every connected surface has exactly one trace homomorphism; its composite with the
  evaluation at the character of a representation `r` is the trace homomorphism `Tr_r` of `r`; a
  trivial knot goes to `-2`; for a closed surface it is an isomorphism.
* At `A = 1`: on a surface without boundary there is at most one trace homomorphism of a spin
  structure; the circle around a disc goes to `-2`; the composite of the Barrett homomorphism of the
  spin structure with the trace homomorphism is one, and its evaluations are twisted trace
  homomorphisms; for a closed surface there is one, an isomorphism.
-/

namespace Published2.CharacterTrace.Sanity

open scoped Manifold ContDiff
open CharacterVariety Manifold Manifold.PuncturedTangentBundle Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [ConnectedSpace F] {o : Manifold.Orientation I F} {x : F}

/-! ### The parameter `-1` -/

/-- A homomorphism is the trace homomorphism exactly when its composite with the evaluation at the
character of every representation `r` is the trace homomorphism `Tr_r`. -/
theorem isTraceHom_iff (hE : Module.finrank ℝ E = 2)
    {e : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)} :
    IsTraceHom o x e ↔ ∀ (r : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) (y),
      (e y : characterSet (FundamentalGroup F x) → ℂ) (characterMapB r) =
        SkeinAlgebra.traceHom hE o x r y := by
  have hval (r : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
    (SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x r).exists.choose_spec
  constructor
  · intro h r y
    let ev : characterCoordinateRing (FundamentalGroup F x) →ₐ[ℂ] ℂ :=
      (Pi.evalAlgHom ℂ (fun _ => ℂ) (characterMapB r)).comp (Subalgebra.val _)
    exact AlgHom.congr_fun ((SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x r).unique
      (y₁ := ev.comp e) (fun K c γ hK hγ => congrFun (h K c γ hK hγ) _) (hval r)) y
  · intro h K c γ hK hγ
    funext χ
    obtain ⟨_, r, rfl⟩ := χ
    exact (h r _).trans (hval r K c γ hK hγ)

/-- Every connected oriented surface has exactly one trace homomorphism at `A = -1`. -/
theorem existsUnique_isTraceHom (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F)
    (x : F) : ∃! e, IsTraceHom o x e := by
  let f (g : FundamentalGroup F x) : characterCoordinateRing (FundamentalGroup F x) :=
    ⟨traceFunction g, Algebra.subset_adjoin ⟨g, rfl⟩⟩
  obtain ⟨T, hT⟩ := SkeinAlgebra.exists_algHom_traceLike_fst o ℂ x f
    (Subtype.ext traceFunction_one_eq_two)
    (fun g h => Subtype.ext (funext fun χ => by
      obtain ⟨_, r, rfl⟩ := χ
      change Matrix.trace (r (g * h * g⁻¹)).1 = Matrix.trace (r h).1
      rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        one_mul]))
    (fun g h => Subtype.ext (traceFunction_mul_eq g h))
  have hT' : IsTraceHom o x T := fun K c γ hK hγ => by
    rw [hT 1 K _ hK (fun _ => γ) fun _ => hγ, Fin.prod_univ_one]
    rfl
  refine ⟨T, hT', fun e he => AlgHom.ext fun y => Subtype.ext (funext fun χ => ?_)⟩
  obtain ⟨_, r, rfl⟩ := χ
  exact ((isTraceHom_iff hE).1 he r y).trans ((isTraceHom_iff hE).1 hT' r y).symm

omit [ConnectedSpace F] in
/-- A trivial framed knot goes to the constant `-2`. -/
theorem apply_trivialKnot
    (e : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x))
    {T : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hT : IsTrivialUnion (thickenedOrientation o) ∅ T) :
    e (SkeinModule.mk _ ℂ (-1) T) = -2 := by
  rw [SkeinModule.mk_trivialUnion _ ℂ (-1) hT, ← SkeinAlgebra.one_def, map_neg, map_smul, map_one]
  norm_num [Algebra.smul_def, map_ofNat]

/-- The class of a simple closed curve, framed vertically, goes to minus its trace function. -/
theorem IsTraceHom.apply_curveClass
    {e : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)}
    (he : IsTraceHom o x e) {K : C(Circle, F)} (hinj : Function.Injective K)
    (hK : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => K (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => K (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (K z)) {γ : FundamentalGroup F x}
    (hγ : FundamentalGroup.RepresentsLoop γ K) :
    (e (curveClass o ℂ (-1) (Set.range K)) : characterSet (FundamentalGroup F x) → ℂ) =
      -traceFunction γ := by
  obtain ⟨L, hL, hc⟩ := KCF.exists_hasCores_curveClass o ℂ (-1) K hinj hK hreg hint
  rw [hL]
  exact he L _ γ hc hγ

/-- For a closed surface the trace homomorphism is an isomorphism. -/
theorem IsTraceHom.bijective [Fact (Module.finrank ℝ E = 2)] {g : ℕ}
    (hF : Surface.IsOfType F g 0 0)
    {e : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)}
    (he : IsTraceHom o x e) : Function.Bijective e := by
  have : BoundarylessManifold I F := ⟨fun {x} => hF.isInteriorPoint I x⟩
  have : PathConnectedSpace F := ChartedSpace.pathConnectedSpace_of_modelWithCorners I F
  obtain ⟨ψ, hψ⟩ := SkeinAlgebra.exists_algEquiv_characterCoordinateRing_neg_one o hF x
  have h : e = ψ := by
    refine AlgHom.ext_of_adjoin_eq_top (KCF.adjoin_curveClass_eq_top Fact.out o ℂ (-1)) ?_
    rintro y ⟨γ, hinj, hsm, hreg, rfl⟩
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x γ
    exact Subtype.ext ((IsTraceHom.apply_curveClass he hinj hsm hreg
      (fun _ => BoundarylessManifold.isInteriorPoint) hg).trans (hψ γ hinj hsm hreg g hg).symm)
  rw [h]
  exact ψ.bijective

/-! ### The parameter `1` -/

variable [Fact (Module.finrank ℝ E = 2)] {v₀ : PuncturedTangentBundle I F}
  {σ : Surface.SpinStructureB I F v₀}

/-- On a surface without boundary there is at most one trace homomorphism of a spin structure. -/
theorem IsSpinTraceHom.unique [BoundarylessManifold I F]
    {e e' : SkeinAlgebra o ℂ 1 →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)}
    (he : IsSpinTraceHom o x σ e) (he' : IsSpinTraceHom o x σ e') : e = e' := by
  have : PathConnectedSpace (PuncturedTangentBundle I F) :=
    pathConnectedSpace_of_one_lt_finrank
      (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; exact one_lt_two)
  have : PathConnectedSpace F := ChartedSpace.pathConnectedSpace_of_modelWithCorners I F
  refine AlgHom.ext_of_adjoin_eq_top (KCF.adjoin_curveClass_eq_top Fact.out o ℂ 1) ?_
  rintro y ⟨γ, hinj, hsm, hreg, rfl⟩
  obtain ⟨h, hh⟩ := FundamentalGroup.exists_representsLoop v₀ (tangentLift γ hsm hreg)
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x γ
  exact Subtype.ext ((he γ hinj hsm hreg (fun _ => BoundarylessManifold.isInteriorPoint) g h hg
    hh).trans (he' γ hinj hsm hreg (fun _ => BoundarylessManifold.isInteriorPoint) g h hg hh).symm)

/-- The composite of a Barrett homomorphism of the spin structure `σ`, from `A = 1` to `A = -1`,
with the trace homomorphism at `A = -1` is a trace homomorphism of `σ`. -/
theorem isSpinTraceHom_comp {B : SkeinAlgebra o ℂ 1 →ₐ[ℂ] SkeinAlgebra o ℂ (-1)}
    (hB : IsBarrettHom o σ B)
    {e : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)}
    (he : IsTraceHom o x e) : IsSpinTraceHom o x σ (e.comp B) := by
  intro K hinj hK hreg hint γ h hγ hh
  change (e (B _) : characterSet (FundamentalGroup F x) → ℂ) = _
  rw [hB.apply_curveClass hinj hK hreg hint hh, map_smul]
  change _ • (e _ : characterSet (FundamentalGroup F x) → ℂ) = _
  rw [IsTraceHom.apply_curveClass he hinj hK hreg hint hγ, neg_smul_neg]

/-- The composite of this homomorphism with the evaluation at the character of a representation `r`
is the twisted trace homomorphism of the class of the pair of `r` and `σ`. -/
theorem isTwistedTraceHom {B : SkeinAlgebra o ℂ 1 →ₐ[ℂ] SkeinAlgebra o ℂ (-1)}
    (hB : IsBarrettHom o σ B)
    {e : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F (proj v₀))}
    (he : IsTraceHom o (proj v₀) e)
    (r : FundamentalGroup F (proj v₀) →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    IsTwistedTraceHom o (TwistedCharacter.mk (characterMapB r) σ)
      ((Pi.evalAlgHom ℂ (fun _ => ℂ) (characterMapB r)).comp
        ((Subalgebra.val _).comp (e.comp B))) :=
  ⟨r, σ, B, rfl, hB, AlgHom.ext fun y => (isTraceHom_iff Fact.out).1 he r (B y)⟩

/-- A homomorphism that is the trace homomorphism of two spin structures has these agree on the
simple closed curves. -/
theorem IsSpinTraceHom.spin_eq {σ' : Surface.SpinStructureB I F v₀}
    {e : SkeinAlgebra o ℂ 1 →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)}
    (he : IsSpinTraceHom o x σ e) (he' : IsSpinTraceHom o x σ' e) {K : C(Circle, F)}
    (hinj : Function.Injective K) (hK : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => K (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => K (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (K z))
    {h : FundamentalGroup (PuncturedTangentBundle I F) v₀}
    (hh : FundamentalGroup.RepresentsLoop h (tangentLift K hK hreg)) :
    σ.toMonoidHom h = σ'.toMonoidHom h := by
  have : PathConnectedSpace F := ChartedSpace.pathConnectedSpace_of_modelWithCorners I F
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x K
  have key := congrFun ((he K hinj hK hreg hint g h hg hh).symm.trans
    (he' K hinj hK hreg hint g h hg hh)) (characterMapB 1)
  have h1 : traceFunction g (characterMapB 1) = 2 := by
    change Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2
    simp
  simp only [Pi.smul_apply, h1, smul_eq_mul] at key
  exact Units.val_injective (Int.cast_injective (mul_right_cancel₀ two_ne_zero key))

/-- The circle around a coordinate disc goes to `-2`: every spin structure has the value `-1` on its
velocity vectors, and its trace function is `2`. -/
theorem IsSpinTraceHom.apply_chartCircle [BoundarylessManifold I F]
    {e : SkeinAlgebra o ℂ 1 →ₐ[ℂ] characterCoordinateRing (FundamentalGroup F x)}
    (he : IsSpinTraceHom o x σ e) {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) :
    (e (curveClass o ℂ 1 (Set.range (chartCircle ψ hψ.continuous))) :
      characterSet (FundamentalGroup F x) → ℂ) = -2 := by
  have : PathConnectedSpace (PuncturedTangentBundle I F) :=
    pathConnectedSpace_of_one_lt_finrank
      (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; exact one_lt_two)
  have : PathConnectedSpace F := ChartedSpace.pathConnectedSpace_of_modelWithCorners I F
  obtain ⟨h, hh⟩ := FundamentalGroup.exists_representsLoop v₀ (tangentLift
    (chartCircle ψ hψ.continuous) (contMDiff_chartCircle_exp hψ)
    (mfderiv_chartCircle_exp_ne_zero hψ hbij))
  rw [he _ (chartCircle_injective hψ.continuous hinj) _ _
    (fun _ => BoundarylessManifold.isInteriorPoint) 1 h (FundamentalGroup.representsLoop_one_iff.2
      ⟨PathConnectedSpace.joined _ _, nullhomotopic_chartCircle ψ hψ.continuous⟩) hh,
    σ.apply_of_representsLoop_tangentLift_chartCircle hψ hbij hh, traceFunction_one_eq_two]
  simp

/-- For a closed surface and every spin structure there is a trace homomorphism, and it is an
isomorphism. -/
theorem exists_bijective_isSpinTraceHom {g : ℕ} (hF : Surface.IsOfType F g 0 0)
    (o : Manifold.Orientation I F) (x : F) (σ : Surface.SpinStructureB I F v₀) :
    ∃ e, IsSpinTraceHom o x σ e ∧ Function.Bijective e := by
  obtain ⟨ψ, hψ⟩ := SkeinAlgebra.exists_algEquiv_characterCoordinateRing_one o hF x σ
  refine ⟨ψ, fun K hinj hK hreg _ γ h hγ hh => (hψ K hinj hK hreg γ h hγ hh).trans ?_, ψ.bijective⟩
  exact (Int.cast_smul_eq_zsmul ℂ _ _).symm

end Published2.CharacterTrace.Sanity
