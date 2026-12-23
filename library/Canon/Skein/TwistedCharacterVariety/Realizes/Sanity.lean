/-
Tests for the twisted characters that realize an ideal triangulation.
-/
import Canon.Skein.TwistedCharacterVariety.Realizes
import Canon.Skein.TwistedCharacterVariety.Sanity
import Canon.Hyperbolic.RealizingHomomorphism.Sanity
import Canon.Lemmas.Hyperbolic.MonogonSurface
import Canon.Lemmas.Hyperbolic.PuncturedTorusPleating
import Canon.Lemmas.Hyperbolic.SphereThreePlane

/-!
# Tests for the twisted characters that realize an ideal triangulation

* Representatives.  The class of a pair `(χ, ξ)` realizes the triangulation if and only if the
  character `χ` does (`realizes_mk_iff`): the condition holds for one pair of a class if and
  only if it holds for all of them.  In particular a sign twist of the character by a class of
  `H¹(S; ℤ/2)` changes nothing (`realizes_mk_signTwist_iff`), and neither does the spin
  structure (`realizes_mk_iff_of_spinStructure`).
* The form of the source.  A twisted character realizes the triangulation if and only if it is
  the class of the character of a homomorphism `ρ` to `SL₂(ℂ)`, with some spin structure, such
  that the composite of `ρ` with the projection to `PSL₂(ℂ)` realizes the triangulation in the
  sense of `Hyperbolic.HomRealizesIdealTriangulation` (`realizes_iff_exists_homRealizes`,
  `realizes_mk_characterMapB_iff`).
* Criteria.  The class of the character of a homomorphism that carries a pleated surface
  realizes the triangulation (`realizes_mk_of_isPleatedSurface`); a class whose character is the
  character of no homomorphism with a realizing composite does not
  (`not_realizes_mk_of_forall_not_homRealizes`).  A surface with a realizing twisted character is
  path connected (`pathConnectedSpace_of_realizes`).
* The punctured monogon, a surface with boundary with one chart.  For every complex number `u` of
  modulus `1` the class of the holonomy of the pleated surface bent by the angle of `u²` realizes
  the triangulation (`realizes_monogon`), and for `u = 1` and `u = i` these are two points of the
  variety (`exists_realizes_monogon_ne`); their characters need not be `±2` on the puncture
  (`exists_realizes_monogon_apply_eq_zero`).  The class of the trivial character realizes it
  although the trivial homomorphism does not (`realizes_monogon_trivial`).
* The sphere with three punctures, the plane without two points, a punctured surface without
  boundary.  The class of the holonomy of the upper half-plane over the level two group realizes
  the triangulation by two ideal triangles (`realizes_twicePuncturedPlane`); its character is
  irreducible, with the value `18` on a commutator (`exists_realizes_irreducible`).
* The once-punctured torus, cut by a meridian, a longitude and a diagonal.  The class of the
  character `γ ↦ 2ⁿ + 2⁻ⁿ`, with `n` the winding number along the first coordinate, does not
  realize the triangulation, whatever the spin structure (`not_realizes_puncturedTorus`).
-/

noncomputable section

universe u

namespace Skein.TwistedCharacterVariety.RealizesSanity

open scoped Manifold ContDiff

open Manifold Manifold.PuncturedTangentBundle Surface Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S} {F' E' : Type*}

/-! ### Representatives -/

/-- Choice. The representative is immaterial: the class of a pair `(χ, ξ)` realizes the
triangulation if and only if the character `χ` realizes it. -/
theorem realizes_mk_iff (T : Surface.IdealTriangulation S F' E')
    (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (ξ : SpinStructureB I S v₀) :
    (TwistedCharacterVariety.mk χ ξ).Realizes T ↔
      Hyperbolic.RealizesIdealTriangulation T χ.1 := by
  constructor
  · rintro ⟨χ', ξ', hmk, ρ, hρ, X, _, p, x₀', f, hf⟩
    obtain ⟨α, -, hα⟩ := (TwistedCharacterVarietySanity.mk_eq_mk_iff χ' χ ξ' ξ).mp hmk
    refine ⟨CharacterVariety.signTwistRep α ρ, funext fun γ => ?_, X, _, p, x₀', f, ?_⟩
    · rw [CharacterVariety.character_signTwistRep, hα γ, ← hρ]
    · refine Hyperbolic.Pleated.isPleatedSurface_of_coe_eq T p x₀' ρ _ f (fun γ => ?_) hf
      rw [Hyperbolic.Pleated.coe_eq_coe_iff]
      show (if α γ = 1 then ρ γ else -ρ γ) = ρ γ ∨ (if α γ = 1 then ρ γ else -ρ γ) = -ρ γ
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  · exact fun h => ⟨χ, ξ, rfl, h⟩

/-- Property. Realizing is a property of the orbit of the character under the sign twists: the
character `γ ↦ α(γ) χ(γ)`, for a class `α` of `H¹(S; ℤ/2)`, gives a realizing twisted character
if and only if `χ` does, whatever the spin structures. -/
theorem realizes_mk_signTwist_iff (T : Surface.IdealTriangulation S F' E')
    (α : FundamentalGroup S (proj v₀) →* ℤˣ)
    (χ χ' : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (hα : ∀ γ, χ'.1 γ = (((α γ : ℤˣ) : ℤ) : ℂ) * χ.1 γ) (ξ ξ' : SpinStructureB I S v₀) :
    (TwistedCharacterVariety.mk χ' ξ').Realizes T ↔
      (TwistedCharacterVariety.mk χ ξ).Realizes T := by
  have h : TwistedCharacterVariety.mk χ' (ξ.twist α) = TwistedCharacterVariety.mk χ ξ :=
    ((TwistedCharacterVarietySanity.mk_eq_mk_iff χ χ' ξ (ξ.twist α)).mpr ⟨α, rfl, hα⟩).symm
  rw [realizes_mk_iff T χ' ξ', ← realizes_mk_iff T χ' (ξ.twist α), h]

/-- Property. The spin structure does not enter: two twisted characters with the same character
realize the same triangulations. -/
theorem realizes_mk_iff_of_spinStructure (T : Surface.IdealTriangulation S F' E')
    (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (ξ ξ' : SpinStructureB I S v₀) :
    (TwistedCharacterVariety.mk χ ξ).Realizes T ↔
      (TwistedCharacterVariety.mk χ ξ').Realizes T := by
  rw [realizes_mk_iff, realizes_mk_iff]

/-! ### The form of the source -/

/-- The source's notion. A twisted character realizes the triangulation if and only if its image
in the `PSL₂(ℂ)`-character variety is represented by a homomorphism to `PSL₂(ℂ)` that realizes
the triangulation: it is the class of the character of a homomorphism `ρ` to `SL₂(ℂ)` and a spin
structure, and the composite of `ρ` with the projection to `PSL₂(ℂ)` realizes the
triangulation. -/
theorem realizes_iff_exists_homRealizes (T : Surface.IdealTriangulation S F' E')
    (r : TwistedCharacterVariety I S v₀) :
    r.Realizes T ↔
      ∃ (ρ : FundamentalGroup S (proj v₀) →* SpecialLinearGroup (Fin 2) ℂ)
        (ξ : SpinStructureB I S v₀),
        TwistedCharacterVariety.mk (CharacterVariety.characterMapB ρ) ξ = r ∧
          Hyperbolic.HomRealizesIdealTriangulation T
            ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ) := by
  constructor
  · rintro ⟨χ, ξ, rfl, h⟩
    obtain ⟨ρ, hρ, hr⟩ :=
      (Hyperbolic.RealizingHom.Sanity.realizes_iff_exists_homRealizes T χ.1).mp h
    refine ⟨ρ, ξ, ?_, hr⟩
    rw [show CharacterVariety.characterMapB ρ = χ from Subtype.ext hρ]
  · rintro ⟨ρ, ξ, rfl, hr⟩
    exact ⟨CharacterVariety.characterMapB ρ, ξ, rfl,
      (Hyperbolic.RealizingHom.Sanity.realizes_iff_exists_homRealizes T _).mpr ⟨ρ, rfl, hr⟩⟩

/-- Value. The class of the character of a homomorphism `ρ` to `SL₂(ℂ)` realizes the
triangulation if and only if some homomorphism with the same character as `ρ` has a realizing
composite to `PSL₂(ℂ)`; it need not be `ρ` itself. -/
theorem realizes_mk_characterMapB_iff (T : Surface.IdealTriangulation S F' E')
    (ρ : FundamentalGroup S (proj v₀) →* SpecialLinearGroup (Fin 2) ℂ)
    (ξ : SpinStructureB I S v₀) :
    (TwistedCharacterVariety.mk (CharacterVariety.characterMapB ρ) ξ).Realizes T ↔
      ∃ ρ' : FundamentalGroup S (proj v₀) →* SpecialLinearGroup (Fin 2) ℂ,
        CharacterVariety.character ρ' = CharacterVariety.character ρ ∧
          Hyperbolic.HomRealizesIdealTriangulation T
            ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ') := by
  rw [realizes_mk_iff]
  exact Hyperbolic.RealizingHom.Sanity.realizes_iff_exists_homRealizes T _

/-! ### Criteria -/

/-- Property. The class of the character of a homomorphism that carries a pleated surface with
pleating locus the triangulation realizes it, with any spin structure. -/
theorem realizes_mk_of_isPleatedSurface (T : Surface.IdealTriangulation S F' E')
    (ρ : FundamentalGroup S (proj v₀) →* SpecialLinearGroup (Fin 2) ℂ) {X : Type u}
    [TopologicalSpace X] (p : C(X, S)) (x₀' : X) (f : X → Hyperbolic.UpperHalfSpace)
    (hf : Hyperbolic.IsPleatedSurface T p x₀' ρ f) (ξ : SpinStructureB I S v₀) :
    (TwistedCharacterVariety.mk (CharacterVariety.characterMapB ρ) ξ).Realizes T :=
  (realizes_mk_iff T _ ξ).mpr ⟨ρ, rfl, X, _, p, x₀', f, hf⟩

/-- Non-example, as a criterion. A twisted character whose character is the character of no
homomorphism with a realizing composite to `PSL₂(ℂ)` does not realize the triangulation,
whichever pair represents it. -/
theorem not_realizes_mk_of_forall_not_homRealizes (T : Surface.IdealTriangulation S F' E')
    (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (ξ : SpinStructureB I S v₀)
    (h : ∀ ρ : FundamentalGroup S (proj v₀) →* SpecialLinearGroup (Fin 2) ℂ,
      CharacterVariety.character ρ = χ.1 → ¬ Hyperbolic.HomRealizesIdealTriangulation T
        ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ)) :
    ¬ (TwistedCharacterVariety.mk χ ξ).Realizes T := by
  rw [realizes_mk_iff, Hyperbolic.RealizingHom.Sanity.realizes_iff_exists_homRealizes]
  rintro ⟨ρ, hρ, hr⟩
  exact h ρ hρ hr

/-- Property. Only a path connected surface has a twisted character that realizes an ideal
triangulation. -/
theorem pathConnectedSpace_of_realizes (T : Surface.IdealTriangulation S F' E')
    (r : TwistedCharacterVariety I S v₀) (h : r.Realizes T) : PathConnectedSpace S := by
  obtain ⟨ρ, ξ, -, hr⟩ := (realizes_iff_exists_homRealizes T r).mp h
  exact Hyperbolic.RealizingHom.Sanity.pathConnectedSpace_of_homRealizes T _ hr

/-! ### The punctured monogon -/

open Hyperbolic.Pleated

/-- Example. On the punctured monogon, for every complex number `u` of modulus `1`, the class of
the holonomy of the pleated surface bent by the angle of `u²`, with the spin structure of the
chart, realizes the triangulation by one ideal triangle. -/
theorem realizes_monogon (u : ℂ) (hu : Complex.normSq u = 1) :
    (TwistedCharacterVariety.mk
      (CharacterVariety.characterMapB (monogonHolonomy (bendMatrix u hu)))
      monogonSpin).Realizes monogonTriangulation :=
  realizes_mk_of_isPleatedSurface monogonTriangulation _ fanProj fanBase _
    (Hyperbolic.Pleated.Sanity.isPleatedSurface_monogon u hu) monogonSpin

/-- Value. A realizing twisted character need not be parabolic at the puncture: for `u = i` its
character vanishes on a generator of the fundamental group of the monogon. -/
theorem exists_realizes_monogon_apply_eq_zero :
    ∃ (χ : CharacterVariety.characterSet
        (FundamentalGroup (Surface.IdealRealization monogonSide) (proj monogonBaseVector)))
      (ξ : SpinStructureB discModel (Surface.IdealRealization monogonSide) monogonBaseVector),
      (TwistedCharacterVariety.mk χ ξ).Realizes monogonTriangulation ∧ ∃ γ, χ.1 γ = 0 := by
  have hu : Complex.normSq Complex.I = 1 := Complex.normSq_I
  refine ⟨CharacterVariety.characterMapB (monogonHolonomy (bendMatrix Complex.I hu)), monogonSpin,
    realizes_monogon _ hu, ?_⟩
  obtain ⟨γ, hγ⟩ := exists_monogonHolonomy_eq (bendMatrix Complex.I hu)
  refine ⟨γ, ?_⟩
  show Matrix.trace (monogonHolonomy (bendMatrix Complex.I hu) γ).1 = 0
  rw [hγ, trace_bendMatrix]
  simp

/-- Value. Two different points of the twisted character variety of the punctured monogon realize
the triangulation: the flat surface, whose character is `2` on every loop, and the surface bent
by a right angle, whose character vanishes on a generator. -/
theorem exists_realizes_monogon_ne :
    ∃ r r' : TwistedCharacterVariety discModel (Surface.IdealRealization monogonSide)
        monogonBaseVector,
      r ≠ r' ∧ r.Realizes monogonTriangulation ∧ r'.Realizes monogonTriangulation := by
  obtain ⟨χ, ξ, h, γ, hγ⟩ := exists_realizes_monogon_apply_eq_zero
  have h1 : Complex.normSq 1 = 1 := by simp
  refine ⟨_, _, fun hne => ?_, realizes_monogon 1 h1, h⟩
  obtain ⟨α, -, hα⟩ := (TwistedCharacterVarietySanity.mk_eq_mk_iff _ χ _ ξ).mp hne
  have h2 : (0 : ℂ) = (((α γ : ℤˣ) : ℤ) : ℂ) * 2 :=
    hγ.symm.trans ((hα γ).trans
      (congrArg (_ * ·) (trace_monogonHolonomy_bendMatrix_one h1 γ)))
  rcases Int.units_eq_one_or (α γ) with e | e <;> rw [e] at h2 <;> norm_num at h2

/-- Value. The class of the character of the trivial homomorphism realizes the triangulation of
the punctured monogon, although the composite of the trivial homomorphism does not: some
representation of the class must realize it, not every one. -/
theorem realizes_monogon_trivial :
    (TwistedCharacterVariety.mk (CharacterVariety.characterMapB
        (1 : FundamentalGroup (Surface.IdealRealization monogonSide) (proj monogonBaseVector) →*
          SpecialLinearGroup (Fin 2) ℂ))
      monogonSpin).Realizes monogonTriangulation ∧
    ¬ Hyperbolic.HomRealizesIdealTriangulation monogonTriangulation
      (1 : FundamentalGroup (Surface.IdealRealization monogonSide) (proj monogonBaseVector) →*
        ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  refine ⟨(realizes_mk_iff _ _ _).mpr ?_, Hyperbolic.RealizingHom.Sanity.not_homRealizes_one_monogon⟩
  have e : (CharacterVariety.characterMapB
      (1 : FundamentalGroup (Surface.IdealRealization monogonSide) (proj monogonBaseVector) →*
        SpecialLinearGroup (Fin 2) ℂ)).1 = fun _ => (2 : ℂ) := funext fun γ => by
    show Matrix.trace (1 : SpecialLinearGroup (Fin 2) ℂ).1 = 2
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
    simp
  rw [e]
  exact Hyperbolic.Pleated.Sanity.realizes_monogon_two

/-! ### The sphere with three punctures -/

open Surface.PointPush (twicePuncturedPlane)

/-- Example. On the sphere with three punctures, the plane without `0` and `1`, the class of the
holonomy of the pleated surface without bending, with any spin structure, realizes the
triangulation by two ideal triangles. -/
theorem realizes_twicePuncturedPlane
    (ξ : SpinStructureB 𝓘(ℝ, ℂ) twicePuncturedPlane planeBaseVector) :
    (TwistedCharacterVariety.mk (CharacterVariety.characterMapB planeHolonomy) ξ).Realizes
      planeTriangulation :=
  realizes_mk_of_isPleatedSurface planeTriangulation _ planeProj UpperHalfPlane.I _
    isPleatedSurface_plane ξ

/-- Value. A realizing twisted character of a punctured surface without boundary can be
irreducible: on the sphere with three punctures one has a character with the value `18` on a
commutator, and a reducible character has the value `2` there. -/
theorem exists_realizes_irreducible :
    ∃ (χ : CharacterVariety.characterSet
        (FundamentalGroup twicePuncturedPlane (proj planeBaseVector)))
      (ξ : SpinStructureB 𝓘(ℝ, ℂ) twicePuncturedPlane planeBaseVector),
      (TwistedCharacterVariety.mk χ ξ).Realizes planeTriangulation ∧
        ∃ γ δ, χ.1 (γ * δ * γ⁻¹ * δ⁻¹) = 18 :=
  ⟨_, planeSpin, realizes_twicePuncturedPlane planeSpin, exists_planeHolonomy_comm⟩

/-! ### The once-punctured torus -/

attribute [local instance] Manifold.FlatTorus.finrank_euclideanSpace_two_fact

/-- Non-example. On the once-punctured torus, triangulated by the meridian, the longitude and a
diagonal, the class of the character of `γ ↦ diag(2, 1/2) ^ n(γ)`, for the winding number `n`
along the first coordinate, does not realize the triangulation, with any spin structure. -/
theorem not_realizes_puncturedTorus
    (ξ : SpinStructureB (𝓡 2) puncturedFlatTorus torusBaseVector) :
    ¬ (TwistedCharacterVariety.mk (CharacterVariety.characterMapB windingRep) ξ).Realizes
      torusTriangulation :=
  fun h => not_realizes_torusTriangulation ((realizes_mk_iff _ _ ξ).mp h)

/-- Non-example. The once-punctured torus has a twisted character that does not realize its
triangulation with two faces: not every twisted character realizes every triangulation. -/
theorem exists_not_realizes_puncturedTorus :
    ∃ r : TwistedCharacterVariety (𝓡 2) puncturedFlatTorus torusBaseVector,
      ¬ r.Realizes torusTriangulation :=
  ⟨_, not_realizes_puncturedTorus torusSpin⟩

end Skein.TwistedCharacterVariety.RealizesSanity

end
