import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.SurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.SurfaceTypeGroup
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.SignTwist
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.Change
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Knots
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.AlgebraPoints
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDiscTrace
import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Parameter
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# Maps fixing the formal skein algebra fix the characters

The formal parameter is `-1` at `ħ = 0`, where a knot over an element of the fundamental group has
the negated trace of that element as its value at a representation. So a map that fixes every
skein at the formal parameter keeps all these traces.

## Main results

* `Canon.QuantumRep.fixesCharacters_of_forall_map_eq`
* `Canon.QuantumRep.exists_conj_of_isSurfaceOfType`: on a closed surface of genus at least two
  such a map is inner on the fundamental group, up to one exceptional class in genus two.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Module

namespace Canon

open CharacterVariety.CharacterRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] [PathConnectedSpace F]
  {o : ManifoldOrientation I F}

namespace QuantumRep

/-- At `ħ = 0` the formal parameter is `-1`. -/
theorem map_constantCoeff_formalParameter :
    Units.map ((PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ) : PowerSeries ℂ →* ℂ)
      formalParameter = (-1 : ℂˣ) := by
  ext
  show PowerSeries.constantCoeff (-PowerSeries.rescale (Complex.I / 4) (PowerSeries.exp ℂ)) = -1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp

/-- A map of a surface that fixes every skein at the formal parameter fixes, on the fundamental
group, every character in `SL(2, ℂ)`. -/
theorem fixesCharacters_of_forall_map_eq (hE : finrank ℝ E = 2) {φ : F → F}
    (hφ : ContMDiff I I ∞ φ) (hinj : Function.Injective φ)
    (ho : IsOrientationPreserving o o φ) {x : F} (p : Path (φ x) x)
    (h : ∀ u : SkeinAlgebra o (PowerSeries ℂ) formalParameter,
      SkeinAlgebra.inducedMap (PowerSeries ℂ) formalParameter hφ hinj ho u = u) :
    FixesCharacters ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map ⟨φ, hφ.continuous⟩ x)) := by
  intro σ w
  have hE₃ : finrank ℝ (E × ℝ) = 3 := by rw [finrank_prod, hE, finrank_self]
  obtain ⟨g, rfl⟩ := (Skein.bijective_mapOfEq_thickeningProjection x).2 w
  obtain ⟨K, hK, -, hKg⟩ := Skein.exists_knot_disjoint hE₃
    (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) g
  set L := K.map (Skein.contMDiff_thicken hφ) (hinj.prodMap Function.injective_id)
    (Skein.isOrientationPreserving_thicken hφ ho).injective_mfderiv
  set w := FundamentalGroup.mapOfEq (Skein.thickeningProjection F)
    Skein.thickeningProjection_base g
  have hw : ∀ i, LoopRepresents (fun t => (K.curve i t).1) w := fun i =>
    Skein.TwicePuncturedDisc.loopRepresents_map (Skein.thickeningProjection F)
      Skein.thickeningProjection_base (hKg i)
  have hw' : ∀ i, LoopRepresents (fun t => (L.curve i t).1)
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
        (FundamentalGroup.map ⟨φ, hφ.continuous⟩ x) w) := fun i => by
    have h' := (Skein.TwicePuncturedDisc.loopRepresents_map ⟨φ, hφ.continuous⟩ rfl
      (hw i)).mulEquivOfPath p
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h'
    exact h'
  have hfix : SkeinAlgebra.mk o ℂ (-1) L = SkeinAlgebra.mk o ℂ (-1) K := by
    have := congrArg (SkeinAlgebra.coeffMap PowerSeries.constantCoeff
      map_constantCoeff_formalParameter) (h (SkeinAlgebra.mk o _ formalParameter K))
    rwa [SkeinAlgebra.inducedMap_mk, SkeinAlgebra.coeffMap_mk, SkeinAlgebra.coeffMap_mk] at this
  have htr := congrArg (Skein.traceHom σ o) hfix
  rw [Skein.traceHom_mk σ o L _ hw', Skein.traceHom_mk σ o K _ hw, Finset.prod_const,
    Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    show L.numComponents = K.numComponents from rfl, hK, pow_one, pow_one, neg_inj] at htr
  exact htr

end QuantumRep

namespace CharacterVariety.CharacterRigidity

/-- An endomorphism fixing the characters stays one under an isomorphism of groups. -/
theorem FixesCharacters.congr {G G' : Type*} [Group G] [Group G'] (e : G' ≃* G) {θ : G →* G}
    (h : FixesCharacters θ) :
    FixesCharacters ((e.symm.toMonoidHom.comp θ).comp e.toMonoidHom) := fun σ w => by
  simpa using h (σ.comp e.symm.toMonoidHom) (e w)

/-- In a group isomorphic to a closed surface group of genus at least two an endomorphism fixing
the characters is inner, and in genus two any other one is inner or a conjugate of it. -/
theorem exists_conj_of_mulEquiv {G : Type*} [Group G] {g : ℕ} (hg : 2 ≤ g)
    (e : G ≃* SurfaceGroup g) {θ θ' : G →* G} (h : FixesCharacters θ)
    (h' : FixesCharacters θ') :
    (∃ v, ∀ x, θ x = v * x * v⁻¹) ∨
      (g = 2 ∧ ((∃ v, ∀ x, θ' x = v * x * v⁻¹) ∨ ∃ v, ∀ x, θ' x = v * θ x * v⁻¹)) := by
  have hinner : ∀ {β : G →* G} (v : SurfaceGroup g),
      (∀ y, e (β (e.symm y)) = v * y * v⁻¹) → ∀ x, β x = e.symm v * x * (e.symm v)⁻¹ :=
    fun {β} v hv x => e.injective (by simpa using hv (e x))
  rcases exists_conj_of_fixesCharacters hg (h.congr e.symm) with ⟨v, hv⟩ | ⟨rfl, v, hv⟩
  · exact .inl ⟨_, hinner v fun y => by simpa using hv y⟩
  refine .inr ⟨rfl, ?_⟩
  rcases exists_conj_of_fixesCharacters hg (h'.congr e.symm) with ⟨w, hw⟩ | ⟨-, w, hw⟩
  · exact .inl ⟨_, hinner w fun y => by simpa using hw y⟩
  refine .inr ⟨e.symm (w * v⁻¹), fun x => e.injective ?_⟩
  have key : (e.toMonoidHom.comp θ').comp e.symm.toMonoidHom =
      (MulAut.conj (w * v⁻¹)).toMonoidHom.comp ((e.toMonoidHom.comp θ).comp e.symm.toMonoidHom) :=
    PresentedGroup.ext fun p => by
      have h1 := hv p
      have h2 := hw p
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_symm] at h1 h2
      simp [h1, h2, mul_assoc]
  simpa [mul_assoc] using DFunLike.congr_fun key (e x)

end CharacterVariety.CharacterRigidity

namespace QuantumRep

/-- On a closed surface of genus at least two, a map that fixes every character is inner on the
fundamental group; in genus two any other such map is inner or a conjugate of it. -/
theorem exists_conj_of_isSurfaceOfType {S : ClosedOrientedManifold 2} {g : ℕ} (h2 : 2 ≤ g)
    (hg : IsSurfaceOfType g 0 S.carrier) {x : S.carrier}
    {θ θ' : FundamentalGroup S.carrier x →* FundamentalGroup S.carrier x}
    (h : FixesCharacters θ) (h' : FixesCharacters θ') :
    (∃ v, ∀ a, θ a = v * a * v⁻¹) ∨
      (g = 2 ∧ ((∃ v, ∀ a, θ' a = v * a * v⁻¹) ∨ ∃ v, ∀ a, θ' a = v * θ a * v⁻¹)) :=
  (nonempty_mulEquiv_surfaceGroup hg x).elim fun e => exists_conj_of_mulEquiv h2 e h h'

end QuantumRep

end Canon
