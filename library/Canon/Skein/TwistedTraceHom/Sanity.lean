/-
Tests for the twisted trace homomorphism.
-/
import Canon.Skein.TwistedTraceHom
import Canon.Skein.BarrettHom.Sanity
import Canon.Skein.TraceHom.Sanity
import Canon.Lemmas.Skein.TraceHomCurve
import Canon.Lemmas.Skein.Centre.CharacterIso

/-!
# The twisted trace homomorphism: tests

Tests for `Skein.IsTwistedTraceHom`.  The composite of a Barrett homomorphism of a spin
structure with the trace homomorphism of a representation is the twisted trace homomorphism of
the class of the pair.  Its value on the class of a simple closed curve `K` is minus the trace
of the twisted character on `K`, that is the source's `(-1) ^ σ(K) Tr r̂(K)`; these classes
generate the skein algebra, so a twisted character has at most one twisted trace homomorphism,
whatever pair represents it.  As a representation on a line, it has the twisted character as
its classical shadow.

The examples are planar.  On a planar surface with the spin structure of the chart every
representation has a twisted trace homomorphism, whose value on every framed knot is found from
the self-linking number of the knot in `ℝ³`.  On the plane it is the Kauffman bracket at
`A = 1`.  On the open annulus `ℂˣ`, for the representation sending a loop around the puncture
to the matrix `M`, the circles around the puncture go to `tr M` for the product spin structure
and to `-tr M` for the bounding one: `3` and `-3` for the matrix with rows `(2, 1)` and
`(1, 1)`.
-/

noncomputable section

namespace Skein

namespace TwistedTraceHomSanity

open scoped Manifold ContDiff

open Manifold Manifold.PuncturedTangentBundle Surface Surface.SpinStructureSanity ComplexPlane
  CharacterVariety TwistedCharacterSanity BarrettHomSanity

attribute [local instance] Complex.finrank_real_complex_fact connectedSpace_units_complex

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [ConnectedSpace S] {o : Manifold.Orientation I S} {v₀ : PuncturedTangentBundle I S}

/-- **The composite.**  For a representation `ρ` and a Barrett homomorphism `B` of a spin
structure `ξ`, the composite of `B` with the trace homomorphism of `ρ` is the twisted trace
homomorphism of the class of the pair `(ρ, ξ)`. -/
theorem isTwistedTraceHom_comp
    (ρ : FundamentalGroup S (proj v₀) →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {ξ : SpinStructureB I S v₀}
    {B : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ (-1)} (hB : IsBarrettHom o ξ B) :
    IsTwistedTraceHom o (TwistedCharacter.mk (characterMapB ρ) ξ)
      ((SkeinAlgebra.traceHom Fact.out o (proj v₀) ρ).comp B) :=
  ⟨ρ, ξ, B, rfl, hB, rfl⟩

/-- Value. **Simple closed curves.**  The twisted trace homomorphism of a twisted character `r`
sends the class of a simple closed curve `γ` to minus the trace of `r` on the tangent lift of
`γ`. -/
theorem IsTwistedTraceHom.apply_curveClass {r : TwistedCharacter I S v₀}
    {T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ} (hT : IsTwistedTraceHom o r T)
    {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hsm hreg)) :
    T (curveClass o ℂ 1 (Set.range γ)) = -r.trace g := by
  obtain ⟨ρ, ξ, B, rfl, hB, rfl⟩ := hT
  rw [AlgHom.comp_apply, IsBarrettHom.apply_curveClass hB hinj hsm hreg hint hg, map_smul,
    SkeinAlgebra.traceHom_curveClass Fact.out o (proj v₀) ρ γ hinj hsm hreg hint (hg.map proj),
    trace_mk]
  show _ = - -((((ξ.1 g : ℤˣ) : ℤ) : ℂ) * Matrix.trace (ρ (FundamentalGroup.map proj v₀ g)).1)
  rw [smul_eq_mul]
  ring

/-- Value. **The source's formula.**  For the class of a pair `(ρ, ξ)`, the twisted trace
homomorphism sends the class of a simple closed curve `γ` to `ξ(γ) tr ρ(γ)`, the product of the
value `ξ(γ) = (-1) ^ σ(K)` of the spin structure on the tangent lift of `γ` with the trace of
the representation on `γ`. -/
theorem IsTwistedTraceHom.apply_curveClass_mk
    {ρ : FundamentalGroup S (proj v₀) →* Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {ξ : SpinStructureB I S v₀} {T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ}
    (hT : IsTwistedTraceHom o (TwistedCharacter.mk (characterMapB ρ) ξ) T)
    {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hsm hreg)) :
    T (curveClass o ℂ 1 (Set.range γ)) =
      (((ξ.toMonoidHom g : ℤˣ) : ℤ) : ℂ) *
        Matrix.trace (ρ (FundamentalGroup.map proj v₀ g) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [IsTwistedTraceHom.apply_curveClass hT hinj hsm hreg hint hg, trace_mk, neg_neg]
  rfl

/-- Value. **Curves bounding a disc.**  On the circle of radius `3/2` of a coordinate square,
every homomorphism of algebras from the skein algebra at `A = 1` to `ℂ` has the value of a
twisted trace homomorphism, for every twisted character: the class of the circle is `-2` times
the unit, and every twisted character has trace `2` on its tangent lift. -/
theorem apply_curveClass_coordinateCircle (r : TwistedCharacter I S v₀)
    (T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ)
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3})
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g
      (tangentLift (chartCircle ψ hψ.continuous) (contMDiff_chartCircle_exp hψ)
        (mfderiv_chartCircle_exp_ne_zero hψ hbij))) :
    T (curveClass o ℂ 1 (Set.range (chartCircle ψ hψ.continuous))) = -r.trace g := by
  rw [trace_tangentLift_coordinateCircle r hψ hbij (chartCircle ψ hψ.continuous) (fun _ => rfl)
    (contMDiff_chartCircle_exp hψ) (mfderiv_chartCircle_exp_ne_zero hψ hbij) hg,
    curveClass_range_chartCircle o ℂ 1 hψ hbij hinj, map_neg, map_smul, map_one]
  simp
  norm_num

/-- **A twisted character has at most one twisted trace homomorphism.**  On a Hausdorff
connected surface without boundary, two twisted trace homomorphisms of the same twisted
character are equal, whatever pairs of a representation and a spin structure they come from:
the classes of the simple closed curves generate the skein algebra. -/
theorem IsTwistedTraceHom.unique [BoundarylessManifold I S] {r : TwistedCharacter I S v₀}
    {T T' : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ} (hT : IsTwistedTraceHom o r T)
    (hT' : IsTwistedTraceHom o r T') : T = T' := by
  have : PathConnectedSpace (PuncturedTangentBundle I S) :=
    pathConnectedSpace_of_one_lt_finrank
      (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; exact one_lt_two)
  refine AlgHom.ext_of_adjoin_eq_top (KCF.adjoin_curveClass_eq_top Fact.out o ℂ 1) ?_
  rintro x ⟨γ, hinj, hsm, hreg, rfl⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀ (tangentLift γ hsm hreg)
  rw [IsTwistedTraceHom.apply_curveClass hT hinj hsm hreg
      (fun _ => BoundarylessManifold.isInteriorPoint) hg,
    IsTwistedTraceHom.apply_curveClass hT' hinj hsm hreg
      (fun _ => BoundarylessManifold.isInteriorPoint) hg]

/-- **The composite depends on the twisted character alone.**  On a Hausdorff connected surface
without boundary, let `(ρ, ξ)` and `(ρ', ξ')` be two pairs with the same class, for instance
two representations with the same character and one spin structure, or `ρ' = α ρ` and
`ξ' = α ξ` for a homomorphism `α` from the fundamental group to `{1, -1}`.  Then the composite
of a Barrett homomorphism of `ξ` with the trace homomorphism of `ρ` is the composite of a
Barrett homomorphism of `ξ'` with the trace homomorphism of `ρ'`. -/
theorem traceHom_comp_eq_of_mk_eq [BoundarylessManifold I S]
    {ρ ρ' : FundamentalGroup S (proj v₀) →* Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {ξ ξ' : SpinStructureB I S v₀}
    {B B' : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ (-1)}
    (hB : IsBarrettHom o ξ B) (hB' : IsBarrettHom o ξ' B')
    (h : TwistedCharacter.mk (characterMapB ρ) ξ = TwistedCharacter.mk (characterMapB ρ') ξ') :
    (SkeinAlgebra.traceHom Fact.out o (proj v₀) ρ).comp B =
      (SkeinAlgebra.traceHom Fact.out o (proj v₀) ρ').comp B' :=
  IsTwistedTraceHom.unique (isTwistedTraceHom_comp ρ hB) (h ▸ isTwistedTraceHom_comp ρ' hB')

/-- **The action of `H¹(S; ℤ/2)`.**  For a homomorphism `α` from the fundamental group to
`{1, -1}`, the pair of the representation `γ ↦ α(γ) ρ(γ)` and the spin structure `α ξ` has the
same twisted trace homomorphisms as the pair `(ρ, ξ)`. -/
theorem isTwistedTraceHom_signTwistRep_twist_iff (α : FundamentalGroup S (proj v₀) →* ℤˣ)
    (ρ : FundamentalGroup S (proj v₀) →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ξ : SpinStructureB I S v₀) (T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ) :
    IsTwistedTraceHom o (TwistedCharacter.mk (characterMapB (signTwistRep α ρ)) (ξ.twist α)) T ↔
      IsTwistedTraceHom o (TwistedCharacter.mk (characterMapB ρ) ξ) T := by
  have h : characterMapB (signTwistRep α ρ) = signTwist α (characterMapB ρ) :=
    Subtype.ext (funext fun g => character_signTwistRep α ρ g)
  rw [h, mk_signTwist_twist]

/-- **The classical shadow.**  A twisted trace homomorphism of the twisted character `r`, seen
as a representation of the skein algebra at `A = 1` on the line `ℂ`, has `r` as its classical
shadow: at `A = 1` the Chebyshev polynomial of the relation is `T_1 = x`. -/
theorem IsTwistedTraceHom.isClassicalShadow {r : TwistedCharacter I S v₀}
    {T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ} (hT : IsTwistedTraceHom o r T) :
    TwistedCharacter.IsClassicalShadow o 1 ((Algebra.ofId ℂ (Module.End ℂ ℂ)).comp T) r := by
  intro γ hinj hsm hreg hint g hg
  have h1 : orderOf (((1 : ℂˣ) : ℂ) ^ 2) = 1 := by
    rw [Units.val_one, one_pow, orderOf_one]
  rw [h1, Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.aeval_X, AlgHom.comp_apply,
    IsTwistedTraceHom.apply_curveClass hT hinj hsm hreg hint hg, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one]

/-- **The map `r ↦ Tr_r`.**  On a connected oriented surface of finite type without boundary,
closed or punctured, every twisted character has exactly one twisted trace homomorphism: every
pair can be moved to the spin structure of an immersion of the surface in space, whose Barrett
isomorphism is given by the sign of framed links. -/
theorem existsUnique_isTwistedTraceHom [BoundarylessManifold I S] {n p : ℕ}
    (hS : Surface.IsOfType S n 0 p) (r : TwistedCharacter I S v₀) :
    ∃! T, IsTwistedTraceHom o r T := by
  obtain ⟨ξ₀, β, hβ⟩ := SkeinAlgebra.exists_spinStructureB_algEquiv_one_neg_one o hS v₀ ℂ
  obtain ⟨χ, rfl⟩ := TwistedCharacter.exists_eq_mk ξ₀ r
  obtain ⟨χ, ρ, rfl⟩ := χ
  have hT := isTwistedTraceHom_comp ρ (isBarrettHom_of_forall_curve (B := β.toAlgHom) hβ)
  exact ⟨_, hT, fun T hT' => IsTwistedTraceHom.unique hT' hT⟩

end General

/-! ### Planar surfaces and the spin structure of the chart -/

section Planar

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ ℂ H} {S : Type*}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [HasGlobalChart H S] [T2Space S]
  [ConnectedSpace S] {o : Manifold.Orientation I S} {o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}
  {j : S → ℂ} {v₀ : PuncturedTangentBundle I S}

/-- Example. **Planar surfaces.**  Let the oriented surface `S` have a global chart in the plane
and a smooth injective orientation-preserving map `j` into the plane.  For every representation
`ρ`, the class of `ρ` and the spin structure of the chart has a twisted trace homomorphism: the
trace homomorphism of `ρ` after the multiplication of the class of every framed link by
`(-1) ^ σ`, where `σ` is the total self-linking number of its image in `ℝ³`. -/
theorem isTwistedTraceHom_chartSpin_planarBarrett (hj : ContMDiff I 𝓘(ℝ, ℂ) ∞ j)
    (hinj : Function.Injective j) (hoj : o.Preserves o' j)
    (ho' : (thickenedOrientation o').Preserves (Manifold.Orientation.euclidean 3) toSpace)
    (ρ : FundamentalGroup S (proj v₀) →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    IsTwistedTraceHom o (TwistedCharacter.mk (characterMapB ρ) (chartSpin I S v₀))
      ((SkeinAlgebra.traceHom Fact.out o (proj v₀) ρ).comp
        (SkeinAlgebra.planarBarrett hj hinj hoj ho' ℂ 1 (-1) rfl)) :=
  isTwistedTraceHom_comp ρ (isBarrettHom_chartSpin_planarBarrett hj hinj hoj ho' ℂ v₀)

/-- Value. **Every framed knot.**  On a planar surface without boundary, with the spin structure
of the chart, the twisted trace homomorphism of a representation `ρ` sends the class of every
framed knot `K` to `-(-1) ^ σ tr ρ(g)`, where `σ` is the self-linking number modulo `4` of the
image of `K` in `ℝ³` and `g` is represented by the projection of the core curve of `K`.  The
vertical band over a simple closed curve has `σ = 0` and the value `-tr ρ(g)`; each full twist
of the band changes the sign. -/
theorem IsTwistedTraceHom.apply_mk_knot_of_planar [BoundarylessManifold I S]
    (hj : ContMDiff I 𝓘(ℝ, ℂ) ∞ j) (hinj : Function.Injective j) (hoj : o.Preserves o' j)
    (ho' : (thickenedOrientation o').Preserves (Manifold.Orientation.euclidean 3) toSpace)
    {ρ : FundamentalGroup S (proj v₀) →* Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ}
    (hT : IsTwistedTraceHom o (TwistedCharacter.mk (characterMapB ρ) (chartSpin I S v₀)) T)
    {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {c : C(Circle, S × ℝ)}
    {g : FundamentalGroup S (proj v₀)} (hK : K.HasCores fun _ : Fin 1 => c)
    (hg : FundamentalGroup.RepresentsLoop g (ContinuousMap.fst.comp c)) :
    T (SkeinModule.mk (thickenedOrientation o) ℂ 1 K) =
      -((-1 : ℂ) ^ (K.map (toSpace ∘ Prod.map j id) : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).selfLinking.val *
          Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [IsTwistedTraceHom.unique hT (isTwistedTraceHom_chartSpin_planarBarrett hj hinj hoj ho' ρ),
    AlgHom.comp_apply, SkeinAlgebra.planarBarrett_mk, map_smul,
    TraceHomSanity.traceHom_mk_knot _ _ _ _ hK hg, FramedLink.linkingSign]
  simp

end Planar

/-! ### The plane -/

section Plane

variable {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}

/-- Example. **The plane.**  The plane has one twisted character, and its twisted trace
homomorphism is the Kauffman bracket at `A = 1`. -/
theorem isTwistedTraceHom_plane
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace)
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) (r : TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀) :
    IsTwistedTraceHom o r (bracketHom (1 : ℂˣ) ho) := by
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  obtain ⟨ρ, hρ⟩ := χ.2
  have hχ : χ = characterMapB ρ := Subtype.ext hρ.symm
  refine ⟨ρ, ξ, _, by rw [hχ]; rfl, isBarrettHom_plane ho v₀ ξ, ?_⟩
  ext x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes]
  rfl

end Plane

/-! ### The open annulus and its two spin structures -/

section Annulus

variable {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ} {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ}

/-- Value. **The open annulus with its bounding spin structure.**  On the open annulus `ℂˣ` let
`ρ` send a loop winding once around the puncture to the matrix `M`.  With the spin structure of
the chart, which extends over the disc, the twisted trace homomorphism sends the class of every
circle around the puncture to `-tr M`. -/
theorem IsTwistedTraceHom.apply_curveClass_unitsCircle_chartSpin
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ}
    (hT : IsTwistedTraceHom o (TwistedCharacter.mk
      (characterMapB (puncturedPlaneRep M (proj v₀))) (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)) T) (u : ℂˣ) :
    T (curveClass o ℂ 1 (Set.range (unitsCircleThrough u))) =
      -Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℂ) := by
  have : PathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) := pathConnectedSpace
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀
    (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough u) (contMDiff_unitsCircleThrough u)
      (mfderiv_unitsCircleThrough_ne_zero u))
  rw [IsTwistedTraceHom.apply_curveClass_mk hT (unitsCircleThrough_injective u)
      (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u)
      (fun _ => BoundarylessManifold.isInteriorPoint) hg,
    chartSpin_tangentLift_of_injective (unitsCircleThrough u) (unitsCircleThrough_injective u)
      (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u) hg,
    puncturedPlaneRep_apply_of_representsLoop M u (hg.map proj)]
  simp

/-- Value. **The open annulus with its product spin structure.**  The spin structure of the
chart twisted by the mod 2 winding number around the puncture is the one of the product
framing of the annulus: it is `1` on the tangent lift of the circles around the puncture.  With
it, the twisted trace homomorphism of the representation sending a loop around the puncture to
`M` sends the class of every circle around the puncture to `tr M`. -/
theorem IsTwistedTraceHom.apply_curveClass_unitsCircle_twist
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ}
    (hT : IsTwistedTraceHom o (TwistedCharacter.mk
      (characterMapB (puncturedPlaneRep M (proj v₀)))
      ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist
        (FundamentalGroup.windingSign unitsDirection (proj v₀)))) T) (u : ℂˣ) :
    T (curveClass o ℂ 1 (Set.range (unitsCircleThrough u))) =
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℂ) := by
  have : PathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) := pathConnectedSpace
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀
    (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough u) (contMDiff_unitsCircleThrough u)
      (mfderiv_unitsCircleThrough_ne_zero u))
  rw [IsTwistedTraceHom.apply_curveClass_mk hT (unitsCircleThrough_injective u)
      (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u)
      (fun _ => BoundarylessManifold.isInteriorPoint) hg,
    twist_apply,
    chartSpin_tangentLift_of_injective (unitsCircleThrough u) (unitsCircleThrough_injective u)
      (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u) hg,
    windingSign_map_proj_of_representsLoop_tangentLift v₀ u hg,
    puncturedPlaneRep_apply_of_representsLoop M u (hg.map proj)]
  simp

/-- Example. **The source's instance.**  On the open annulus `ℂˣ`, with some orientation, take
the representation sending a loop around the puncture to the matrix with rows `(2, 1)` and
`(1, 1)`, and the product spin structure.  Their class has a twisted trace homomorphism, and it
sends the class of every circle around the puncture to `3`. -/
theorem exists_isTwistedTraceHom_units_twist (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ) (T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ),
      IsTwistedTraceHom o (TwistedCharacter.mk
        (characterMapB (puncturedPlaneRep TraceHomSanity.coreMatrix (proj v₀)))
        ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist
          (FundamentalGroup.windingSign unitsDirection (proj v₀)))) T ∧
      ∀ u : ℂˣ, T (curveClass o ℂ 1 (Set.range (unitsCircleThrough u))) = 3 := by
  obtain ⟨o, o', hoj, ho'⟩ := exists_orientation_units
  have hT := isTwistedTraceHom_comp (puncturedPlaneRep TraceHomSanity.coreMatrix (proj v₀))
    (isBarrettHom_units_twist (R := ℂ) hoj ho' v₀)
  refine ⟨o, _, hT, fun u => ?_⟩
  rw [IsTwistedTraceHom.apply_curveClass_unitsCircle_twist TraceHomSanity.coreMatrix hT u,
    TraceHomSanity.coreMatrix, Matrix.trace_fin_two_of]
  norm_num

/-- Example. With the bounding spin structure instead, the same representation of the
fundamental group of the open annulus has a twisted trace homomorphism which sends the class of
every circle around the puncture to `-3`. -/
theorem exists_isTwistedTraceHom_units_chartSpin (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ) (T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ),
      IsTwistedTraceHom o (TwistedCharacter.mk
        (characterMapB (puncturedPlaneRep TraceHomSanity.coreMatrix (proj v₀)))
        (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)) T ∧
      ∀ u : ℂˣ, T (curveClass o ℂ 1 (Set.range (unitsCircleThrough u))) = -3 := by
  obtain ⟨o, o', hoj, ho'⟩ := exists_orientation_units
  have hT := isTwistedTraceHom_comp (puncturedPlaneRep TraceHomSanity.coreMatrix (proj v₀))
    (isBarrettHom_units_chartSpin (R := ℂ) hoj ho' v₀)
  refine ⟨o, _, hT, fun u => ?_⟩
  rw [IsTwistedTraceHom.apply_curveClass_unitsCircle_chartSpin TraceHomSanity.coreMatrix hT u,
    TraceHomSanity.coreMatrix, Matrix.trace_fin_two_of]
  norm_num

/-- Non-example. **The spin structure matters.**  On the open annulus, for a matrix `M` of
nonzero trace, no homomorphism of algebras is the twisted trace homomorphism of the
representation of `M` both with the bounding and with the product spin structure: the two
values on a circle around the puncture are `-tr M` and `tr M`. -/
theorem not_isTwistedTraceHom_units_chartSpin_and_twist
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hM : Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0)
    (T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ) :
    ¬ (IsTwistedTraceHom o (TwistedCharacter.mk
        (characterMapB (puncturedPlaneRep M (proj v₀))) (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)) T ∧
      IsTwistedTraceHom o (TwistedCharacter.mk
        (characterMapB (puncturedPlaneRep M (proj v₀)))
        ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist
          (FundamentalGroup.windingSign unitsDirection (proj v₀)))) T) := by
  rintro ⟨h1, h2⟩
  have e := (IsTwistedTraceHom.apply_curveClass_unitsCircle_chartSpin M h1 1).symm.trans
    (IsTwistedTraceHom.apply_curveClass_unitsCircle_twist M h2 1)
  exact hM (by linear_combination (-1 / 2 : ℂ) * e)

end Annulus

end TwistedTraceHomSanity

end Skein

end
