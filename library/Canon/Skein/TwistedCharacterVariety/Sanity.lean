/-
Tests for the twisted character variety of a surface.
-/
import Canon.Skein.TwistedCharacterVariety
import Canon.Skein.TwistedCharacter.Sanity

/-!
# Tests for the twisted character variety

* The quotient: every point is the class of a character and a spin structure, and two pairs give
  the same point exactly when a class of `H¹(S; ℤ/2)` carries the one to the other, twisting
  the signs of the character and moving the spin structure. The sign twist of a character is a
  character. The variety is `Skein.TwistedCharacter`.
* A spin structure identifies the twisted character variety with the character variety, on a
  surface with a global chart in the complex plane.
* On any surface a spin structure does the same; along a path the change of base vector is a
  bijection of the varieties matching the classes of transported pairs; the trivial character
  gives four points on the flat torus, and the Möbius strip has no point.
* The plane has exactly one twisted character. On the punctured plane a character twisted by
  the winding number mod 2 around the puncture, with the spin structure twisted as well, gives
  the same point, while the two spin structures give two different points with the trivial
  character.
-/

noncomputable section

namespace Skein.TwistedCharacterVarietySanity

open scoped Manifold ContDiff

open Manifold Manifold.PuncturedTangentBundle Surface Surface.SpinStructureSanity
  TwistedCharacterSanity

attribute [local instance] Complex.finrank_real_complex_fact connectedSpace_units_complex

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}

/-- Property. The variety is `Skein.TwistedCharacter I S v₀`, with the same classes of pairs. -/
theorem exists_equiv_twistedCharacter :
    ∃ e : TwistedCharacterVariety I S v₀ ≃ TwistedCharacter I S v₀,
      ∀ χ ξ, e (TwistedCharacterVariety.mk χ ξ) = TwistedCharacter.mk χ ξ :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

/-- Property. The quotient map: every point of the twisted character variety is the class of a
character and a spin structure. -/
theorem exists_eq_mk (r : TwistedCharacterVariety I S v₀) :
    ∃ χ ξ, r = TwistedCharacterVariety.mk χ ξ :=
  TwistedCharacterSanity.exists_eq_mk r

/-- Property. The form of the source: two pairs give the same point exactly when a class `α` of
`H¹(S; ℤ/2)` carries the first to the second, `ξ' = α · ξ` and `χ'(γ) = α(γ) χ(γ)`. -/
theorem mk_eq_mk_iff (χ χ' : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (ξ ξ' : SpinStructureB I S v₀) :
    TwistedCharacterVariety.mk χ ξ = TwistedCharacterVariety.mk χ' ξ' ↔
      ∃ α : FundamentalGroup S (proj v₀) →* ℤˣ,
        ξ' = ξ.twist α ∧ ∀ γ, χ'.1 γ = (((α γ : ℤˣ) : ℤ) : ℂ) * χ.1 γ := by
  rw [show (TwistedCharacterVariety.mk χ ξ = TwistedCharacterVariety.mk χ' ξ') ↔
    (TwistedCharacter.mk χ ξ = TwistedCharacter.mk χ' ξ') from Iff.rfl,
    TwistedCharacterSanity.mk_eq_mk_iff]
  constructor
  · rintro ⟨α, h1, rfl⟩
    exact ⟨α, h1, fun γ => rfl⟩
  · rintro ⟨α, h1, h2⟩
    exact ⟨α, h1, Subtype.ext (funext h2)⟩

/-- Property. The sign twisting of characters is well defined: the product of a character with
a homomorphism `α` to `{1, -1}` is again a character, that of the representation
`γ ↦ α(γ) ρ(γ)`. -/
theorem signTwist_mem_characterSet {G : Type*} [Group G] (α : G →* ℤˣ)
    (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (fun γ => (((α γ : ℤˣ) : ℤ) : ℂ) * CharacterVariety.character ρ γ) =
        CharacterVariety.character (CharacterVariety.signTwistRep α ρ) ∧
      ∀ γ, ((CharacterVariety.signTwistRep α ρ γ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = (((α γ : ℤˣ) : ℤ) : ℂ) • (ρ γ).1 := by
  refine ⟨funext fun γ => (CharacterVariety.character_signTwistRep α ρ γ).symm, fun γ => ?_⟩
  show (if α γ = 1 then ρ γ else -ρ γ).1 = _
  rcases Int.units_eq_one_or (α γ) with h | h <;> simp [h]

/-- Property. On every connected surface the choice of a spin structure identifies the twisted
character variety with the character variety. -/
theorem mk_left_bijective_of_surface (ξ : SpinStructureB I S v₀) :
    Function.Bijective fun χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)) =>
      TwistedCharacterVariety.mk χ ξ :=
  TwistedCharacterSanity.mk_left_bijective_of_surface ξ

/-- Property. The base vector is immaterial: a path `q` of nonzero tangent vectors from `v₀` to
`v₁` identifies the varieties at its two ends. The class of `(χ, ξ)` goes to the class of the
character and the spin structure at `v₁` with the same values on the loops transported along
`q`, and along the path of foot points. -/
theorem exists_equiv_of_path {v₁ : PuncturedTangentBundle I S} (q : Path v₀ v₁) :
    ∃ e : TwistedCharacterVariety I S v₀ ≃ TwistedCharacterVariety I S v₁,
      ∀ χ ξ, ∃ χ' ξ', e (TwistedCharacterVariety.mk χ ξ) = TwistedCharacterVariety.mk χ' ξ' ∧
        (∀ γ, χ'.1 (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (q.map proj.continuous) γ) = χ.1 γ) ∧
        ∀ g, ξ'.1 (FundamentalGroup.fundamentalGroupMulEquivOfPath q g) = ξ.1 g := by
  set φ := FundamentalGroup.fundamentalGroupMulEquivOfPath q with hφ
  set ψ := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (q.map (proj (I := I) (M := S)).continuous) with hψ
  have hcomm : ∀ g, FundamentalGroup.map proj v₁ (φ g) = ψ (FundamentalGroup.map proj v₀ g) :=
    fun g => FundamentalGroup.map_fundamentalGroupMulEquivOfPath proj q g
  let ec : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)) ≃
      CharacterVariety.characterSet (FundamentalGroup S (proj v₁)) :=
    { toFun := fun χ => ⟨fun γ => χ.1 (ψ.symm γ), by
        obtain ⟨ρ, hρ⟩ := χ.2
        exact ⟨ρ.comp ψ.symm.toMonoidHom, by rw [← hρ]; rfl⟩⟩
      invFun := fun χ => ⟨fun γ => χ.1 (ψ γ), by
        obtain ⟨ρ, hρ⟩ := χ.2
        exact ⟨ρ.comp ψ.toMonoidHom, by rw [← hρ]; rfl⟩⟩
      left_inv := fun χ => Subtype.ext (funext fun γ => by simp)
      right_inv := fun χ => Subtype.ext (funext fun γ => by simp) }
  let es : SpinStructureB I S v₀ ≃ SpinStructureB I S v₁ :=
    { toFun := fun ξ => ⟨ξ.1.comp φ.symm.toMonoidHom, fun v e h g hg => by
          refine ξ.2 v e h _ ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).1 ?_)
          show FundamentalGroup.RepresentsLoop (φ (φ.symm g)) _
          rw [MulEquiv.apply_symm_apply]
          exact hg, ξ.isOrientable⟩
      invFun := fun ξ => ⟨ξ.1.comp φ.toMonoidHom, fun v e h g hg =>
          ξ.2 v e h _ ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 hg),
        ξ.isOrientable⟩
      left_inv := fun ξ => SpinStructureB.ext (MonoidHom.ext fun g => by simp)
      right_inv := fun ξ => SpinStructureB.ext (MonoidHom.ext fun g => by simp) }
  refine ⟨Quotient.congr (ec.prodCongr es) fun a b => ⟨?_, ?_⟩,
    fun χ ξ => ⟨ec χ, es ξ, rfl, fun γ => by simp [ec, hψ], fun g => by simp [es, hφ]⟩⟩
  · rintro ⟨α, h1, h2⟩
    refine ⟨α.comp ψ.symm.toMonoidHom, SpinStructureB.ext (MonoidHom.ext fun g => ?_),
      fun γ => h2 (ψ.symm γ)⟩
    obtain ⟨g, rfl⟩ := φ.surjective g
    have h3 := DFunLike.congr_fun (congrArg SpinStructureB.toMonoidHom h1) g
    simp only [Surface.SpinStructureB.twist, MonoidHom.mul_apply, MonoidHom.comp_apply] at h3 ⊢
    simpa [es, hcomm] using h3
  · rintro ⟨α, h1, h2⟩
    refine ⟨α.comp ψ.toMonoidHom, SpinStructureB.ext (MonoidHom.ext fun g => ?_),
      fun γ => ?_⟩
    · have h3 := DFunLike.congr_fun (congrArg SpinStructureB.toMonoidHom h1) (φ g)
      simp only [Surface.SpinStructureB.twist, MonoidHom.mul_apply, MonoidHom.comp_apply] at h3 ⊢
      simpa [es, hcomm] using h3
    · simpa [ec] using h2 (ψ γ)

end General

section GlobalChartPlane

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ ℂ H} {S : Type*}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] [HasGlobalChart H S]
  {v₀ : PuncturedTangentBundle I S}

/-- Property. The choice of a spin structure identifies the twisted character variety with the
character variety: on a surface with a global chart in the complex plane, for a fixed spin
structure `ξ`, every point is the class of `(χ, ξ)` for exactly one character `χ`. -/
theorem mk_left_bijective (ξ : SpinStructureB I S v₀) :
    Function.Bijective fun χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)) =>
      TwistedCharacterVariety.mk χ ξ :=
  TwistedCharacterSanity.mk_left_bijective ξ

end GlobalChartPlane

/-- Example. The plane has exactly one twisted character: it has one character and one spin
structure. -/
theorem nonempty_and_subsingleton_plane (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) :
    Nonempty (TwistedCharacterVariety 𝓘(ℝ, ℂ) ℂ v₀) ∧
      Subsingleton (TwistedCharacterVariety 𝓘(ℝ, ℂ) ℂ v₀) :=
  ⟨nonempty_twistedCharacter_plane v₀, ⟨twistedCharacter_plane_eq v₀⟩⟩

/-- Example. On the punctured plane, twisting the signs of a character by the winding number
mod 2 around the puncture and moving the spin structure by the same class does not change the
point of the twisted character variety. -/
theorem mk_twist_units_eq
    (χ χ' : CharacterVariety.characterSet (FundamentalGroup ℂˣ (proj unitsBase)))
    (ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ unitsBase)
    (h : ∀ γ, χ'.1 γ =
      (((FundamentalGroup.windingSign unitsDirection (proj unitsBase) γ : ℤˣ) : ℤ) : ℂ) *
        χ.1 γ) :
    TwistedCharacterVariety.mk χ'
        (ξ.twist (FundamentalGroup.windingSign unitsDirection (proj unitsBase))) =
      TwistedCharacterVariety.mk χ ξ :=
  ((mk_eq_mk_iff χ χ' ξ _).2 ⟨_, rfl, h⟩).symm

/-- Non-example. On the punctured plane, moving the spin structure alone changes the point: the
trivial character gives two different points with a spin structure and with its twist by the
winding number mod 2 around the puncture. -/
theorem mk_twist_units_ne (ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ unitsBase) :
    TwistedCharacterVariety.mk (CharacterVariety.characterMapB 1)
        (ξ.twist (FundamentalGroup.windingSign unitsDirection (proj unitsBase))) ≠
      TwistedCharacterVariety.mk (CharacterVariety.characterMapB 1) ξ := by
  intro h
  obtain ⟨α, h1, h2⟩ := (mk_eq_mk_iff _ _ _ _).1 h
  obtain ⟨g, hg⟩ := exists_windingSign_unitsDirection_map_proj
  have h3 : (CharacterVariety.characterMapB (1 : FundamentalGroup ℂˣ (proj unitsBase) →*
      Matrix.SpecialLinearGroup (Fin 2) ℂ)).1 (FundamentalGroup.map proj unitsBase g) = 2 := by
    show Matrix.trace (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 2
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
    simp
  have h4 := h2 (FundamentalGroup.map proj unitsBase g)
  rw [h3] at h4
  have h5 : α (FundamentalGroup.map proj unitsBase g) = 1 := by
    rcases Int.units_eq_one_or (α (FundamentalGroup.map proj unitsBase g)) with h6 | h6
    · exact h6
    · rw [h6] at h4
      norm_num at h4
  have h7 := congrArg (fun ξ' : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ unitsBase => ξ'.1 g) h1
  simp only [twist_apply, hg, h5] at h7
  rcases Int.units_eq_one_or (ξ.1 g) with h8 | h8 <;> rw [h8] at h7 <;>
    exact absurd h7 (by decide)

section FlatTorus

attribute [local instance] Manifold.FlatTorus.finrank_euclideanSpace_two_fact
  connectedSpace_flatTorus

/-- Value. On the flat torus the trivial character gives four points, one for each of the four
spin structures. -/
theorem card_range_mk_trivial_flatTorus
    (v₀ : PuncturedTangentBundle (𝓡 2) (Manifold.FlatTorus 2)) :
    Nat.card (Set.range fun ξ : SpinStructureB (𝓡 2) (Manifold.FlatTorus 2) v₀ =>
      TwistedCharacterVariety.mk (CharacterVariety.characterMapB
        (1 : FundamentalGroup (Manifold.FlatTorus 2) (proj v₀) →*
          Matrix.SpecialLinearGroup (Fin 2) ℂ)) ξ) = 4 :=
  TwistedCharacterSanity.card_range_mk_trivial_flatTorus v₀

end FlatTorus

section Moebius

attribute [local instance] finrank_real_prod_fact

/-- Non-example. The open Möbius strip has no point, having no spin structure. -/
theorem isEmpty_moebiusStrip (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip) :
    IsEmpty (TwistedCharacterVariety 𝓘(ℝ, ℝ × ℝ) MoebiusStrip v₀) :=
  TwistedCharacterSanity.isEmpty_twistedCharacter_moebiusStrip v₀

end Moebius

end Skein.TwistedCharacterVarietySanity

end
