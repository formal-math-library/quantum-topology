/-
The deformation of the skein action for two-bridge knots at `A = ±1`.
-/
import Canon.Skein.DAHADeformation.Statements
import Canon.Bridge.Proofs.TwoBridgeSkein.Integrality
import Canon.Bridge.Proofs.TwoBridgeSkein.Module
import Canon.Bridge.Proofs.TwoBridgeSkein.Regularity
import Canon.Lemmas.DAHA.RankOne.Retraction
import Canon.Lemmas.DAHA.RankOne.SphericalAction
import Canon.Lemmas.Skein.PeripheralAction.Existence
import Canon.Lemmas.StatementNotions.NormalPoint

/-!
# The deformation of the skein action for two-bridge knots at `A = ±1`

The proof of `Skein.twoBridge_spherical_daha_deformation`. The two facts about the skein module
that it needs are that the polynomials in the meridian act without torsion and that the difference
of the slopes `(1, 1)` and `(1, -1)` is divisible by `(X + X⁻¹) ^ 2 - 4`; the rest holds for every
module over the symmetric part of the quantum torus with these two properties.

The quotient of traces is regular on the characters of the knot group. On their image among the
characters of the boundary torus it is regular too, except at poles that are no normal points.

## Main results

* `Skein.exists_mul_trace_sub_eq_of_bridgeNumber_eq_two`: regularity on the image at the boundary.
* `Skein.twoBridge_spherical_daha_deformation_proved`: the theorem.
-/

open scoped Manifold
open Metric

noncomputable section

namespace CharacterVariety.GroupSkeinAlgebra

variable {G : Type*} [Group G]

/-- An element of the skein algebra of a group gives a regular function on the characters. -/
theorem exists_mem_characterCoordinateRing (z : GroupSkeinAlgebra ℂ G) :
    ∃ F ∈ characterCoordinateRing G,
      ∀ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ, F (characterMapB ρ) = traceHom ρ z := by
  let f : G → characterCoordinateRing G :=
    fun g => ⟨traceFunction g, Algebra.subset_adjoin (Set.mem_range_self g)⟩
  have hev : ∀ F₁ F₂ : characterCoordinateRing G,
      (∀ ρ, F₁.1 (characterMapB ρ) = F₂.1 (characterMapB ρ)) → F₁ = F₂ := by
    intro F₁ F₂ h
    refine Subtype.ext (funext ?_)
    rintro ⟨_, ρ, rfl⟩
    exact h ρ
  have hf : ∀ g ρ, (f g).1 (characterMapB ρ) = traceHom (R := ℂ) ρ (of ℂ g) :=
    fun g ρ => (traceHom_of ρ g).symm
  have h1 : f 1 = 2 := hev _ _ fun ρ => by rw [hf, of_one, map_ofNat]; rfl
  have hmul : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹) := fun g h => hev _ _ fun ρ => by
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Pi.mul_apply, Pi.add_apply, hf, ← map_mul,
      ← map_add, of_mul_of]
  let L := lift (R := ℂ) f h1 (fun g h => mul_comm _ _) hmul
  refine ⟨_, (L z).2, fun ρ => ?_⟩
  exact DFunLike.congr_fun (algHom_ext (φ := ((Pi.evalAlgHom ℂ _ (characterMapB ρ)).comp
    (characterCoordinateRing G).val).comp L) (ψ := traceHom ρ)
    fun g => by simp [L, hf]) z

/-- Every regular function on the characters comes from an element of the skein algebra. -/
theorem exists_traceHom_eq {F : characterSet G → ℂ} (hF : F ∈ characterCoordinateRing G) :
    ∃ z : GroupSkeinAlgebra ℂ G,
      ∀ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ, traceHom ρ z = F (characterMapB ρ) := by
  induction hF using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    exact ⟨of ℂ g, fun ρ => traceHom_of ρ g⟩
  | algebraMap r => exact ⟨algebraMap ℂ _ r, fun ρ => (traceHom ρ).commutes r⟩
  | add f g _ _ hf hg =>
    obtain ⟨y, hy⟩ := hf
    obtain ⟨z, hz⟩ := hg
    exact ⟨y + z, fun ρ => by rw [map_add, hy, hz, Pi.add_apply]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨y, hy⟩ := hf
    obtain ⟨z, hz⟩ := hg
    exact ⟨y * z, fun ρ => by rw [map_mul, hy, hz, Pi.mul_apply]⟩

end CharacterVariety.GroupSkeinAlgebra

namespace CharacterVariety

variable {Γ : Type*} [Group Γ] {μ ℓ : Γ}

/-- If `G`, the quotient of `tr ρ(μ ℓ) - tr ρ(μ ℓ⁻¹)` by `tr ρ(μ) ^ 2 - 4`, is integral over an
algebra `B` that contains these traces, then it is regular at every prime of `B` that is no pole of
the formula or a normal point. -/
theorem exists_mul_trace_sub_eq {B : Subalgebra ℂ (characterSet Γ → ℂ)}
    (hB : ∀ a b : ℤ, traceFunction (μ ^ a * ℓ ^ b) ∈ B) {G : characterSet Γ → ℂ}
    (key : ∀ χ, (traceFunction μ χ ^ 2 - 4) * G χ =
      traceFunction (μ * ℓ) χ - traceFunction (μ * ℓ⁻¹) χ)
    (hG : IsIntegral B G) (P : Ideal B) [P.IsPrime]
    (hP : ∀ b ∈ P, b.1 = traceFunction μ ^ 2 - 4 →
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P)) :
    ∃ f g : B, g ∉ P ∧ ∀ χ, g.1 χ * (traceFunction (μ * ℓ) χ - traceFunction (μ * ℓ⁻¹) χ) =
      f.1 χ * (traceFunction μ χ ^ 2 - 4) := by
  have h₁ := hB 1 0
  have h₂ := hB 1 1
  have h₃ := hB 1 (-1)
  simp only [zpow_one, zpow_zero, mul_one, zpow_neg_one] at h₁ h₂ h₃
  let D : B := ⟨_, h₁⟩ ^ 2 - 4
  let N : B := ⟨_, h₂⟩ - ⟨_, h₃⟩
  by_cases hD : D ∈ P
  · obtain ⟨_, _⟩ := hP D hD rfl
    obtain ⟨f, g, hg, hfg⟩ := StatementNotions.exists_mul_eq_mul_of_isIntegral
      Subtype.val_injective (N := N) (D := D) hG (funext key) P
    exact ⟨f, g, hg, congrFun (congrArg Subtype.val hfg)⟩
  · exact ⟨N, D, hD, fun χ => mul_comm _ _⟩

end CharacterVariety

namespace Skein

open DAHA.RankOne

/-- For a two-bridge knot the quotient of `tr ρ(μ ℓ) - tr ρ(μ ℓ⁻¹)` by `tr ρ(μ) ^ 2 - 4` is a
regular function of the characters, integral over every algebra `B` that contains the traces on the
boundary torus. -/
theorem exists_quotient_of_bridgeNumber_eq_two
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hiso : K.IsotopicB K₀.toSphere)
    (hb : Knot.bridgeNumber K₀ = 2) {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (hp : Knot.IsPeripheralPair K μ ℓ)
    {B : Subalgebra ℂ (CharacterVariety.characterSet (FundamentalGroup K.complement x) → ℂ)}
    (hB : ∀ a b : ℤ, CharacterVariety.traceFunction (μ ^ a * ℓ ^ b) ∈ B) :
    ∃ G ∈ CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x),
      (∀ χ, (CharacterVariety.traceFunction μ χ ^ 2 - 4) * G χ =
        CharacterVariety.traceFunction (μ * ℓ) χ -
          CharacterVariety.traceFunction (μ * ℓ⁻¹) χ) ∧
      IsIntegral B G := by
  obtain ⟨z, hz⟩ := Knot.exists_forall_trace_sub_eq_of_bridgeNumber_eq_two hiso hb hp
  obtain ⟨G, hG, hGρ⟩ := CharacterVariety.GroupSkeinAlgebra.exists_mem_characterCoordinateRing z
  have key : ∀ χ, (CharacterVariety.traceFunction μ χ ^ 2 - 4) * G χ =
      CharacterVariety.traceFunction (μ * ℓ) χ - CharacterVariety.traceFunction (μ * ℓ⁻¹) χ := by
    rintro ⟨_, φ, rfl⟩
    have := hz φ
    rw [← hGρ φ] at this
    exact this
  exact ⟨G, hG, key, Knot.isIntegral_of_bridgeNumber_eq_two hiso hb hp z hGρ B
    (by simpa only [zpow_one, zpow_zero, mul_one] using hB 1 0)⟩

/-- For a two-bridge knot the quotient of `tr ρ(μ ℓ) - tr ρ(μ ℓ⁻¹)` by `tr ρ(μ) ^ 2 - 4` is a
regular function of the characters, and only one: the denominator is no zero divisor. -/
theorem existsUnique_quotient_of_bridgeNumber_eq_two
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hiso : K.IsotopicB K₀.toSphere)
    (hb : Knot.bridgeNumber K₀ = 2) {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (hp : Knot.IsPeripheralPair K μ ℓ) :
    ∃! G, G ∈ CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x) ∧
      (CharacterVariety.traceFunction μ ^ 2 - 4) * G =
        CharacterVariety.traceFunction (μ * ℓ) - CharacterVariety.traceFunction (μ * ℓ⁻¹) := by
  open CharacterVariety CharacterVariety.GroupSkeinAlgebra in
  obtain ⟨G, hG, key, -⟩ := exists_quotient_of_bridgeNumber_eq_two hiso hb hp (B := ⊤)
    fun _ _ => Algebra.mem_top
  refine ⟨G, ⟨hG, funext key⟩, fun G' ⟨hG', key'⟩ => ?_⟩
  obtain ⟨l, a, b, hab, hd, hconj⟩ :=
    Knot.exists_isTwoBridgePair_of_bridgeNumber_eq_two hiso hb hp
  obtain ⟨_, -, ha, -⟩ := exists_commute_of_isConj (Knot.commute_of_isPeripheralPair hp) hconj
  obtain ⟨z, hz⟩ := exists_traceHom_eq (sub_mem hG' hG)
  have hz0 : z = 0 := by
    refine eq_zero_of_aeval_mul hab hd (q := Polynomial.X ^ 2 - 4) ?_
      (eq_zero_of_forall_traceHom hab hd fun ρ => ?_)
    · exact map_ofNat (Polynomial.C (R := ℂ)) 4 ▸ Polynomial.X_pow_sub_C_ne_zero two_pos 4
    · have h := congrFun (key'.trans (funext key).symm) (characterMapB ρ)
      rw [map_mul, hz, ha, map_sub, map_pow, Polynomial.aeval_X, map_sub, map_pow, traceHom_of,
        map_ofNat, map_ofNat, Pi.sub_apply, mul_sub, sub_eq_zero]
      exact h
  funext χ
  obtain ⟨_, ρ, rfl⟩ := χ
  exact sub_eq_zero.1 ((hz ρ).symm.trans (by rw [hz0, map_zero]))

/-- For a two-bridge knot the quotient of `tr ρ(μ ℓ) - tr ρ(μ ℓ⁻¹)` by `tr ρ(μ) ^ 2 - 4` is regular
on the image of the characters of the knot group among those of the boundary torus, except at poles
that are no normal points. The coordinate ring of the image is the algebra `B` that the traces on
the boundary torus generate. -/
theorem exists_mul_trace_sub_eq_of_bridgeNumber_eq_two
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hiso : K.IsotopicB K₀.toSphere)
    (hb : Knot.bridgeNumber K₀ = 2) {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (hp : Knot.IsPeripheralPair K μ ℓ) :
    let B := Algebra.adjoin ℂ (Set.range fun v : ℤ × ℤ =>
      CharacterVariety.traceFunction (μ ^ v.1 * ℓ ^ v.2))
    ∀ (P : Ideal B) [P.IsPrime],
      (∀ b ∈ P, b.1 = CharacterVariety.traceFunction μ ^ 2 - 4 →
        IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P)) →
      ∃ f g : B, g ∉ P ∧ ∀ χ, g.1 χ * (CharacterVariety.traceFunction (μ * ℓ) χ -
        CharacterVariety.traceFunction (μ * ℓ⁻¹) χ) =
          f.1 χ * (CharacterVariety.traceFunction μ χ ^ 2 - 4) := by
  intro B P _ hP
  have hB (a b : ℤ) : CharacterVariety.traceFunction (μ ^ a * ℓ ^ b) ∈ B :=
    Algebra.subset_adjoin ⟨(a, b), rfl⟩
  obtain ⟨G, -, key, hG⟩ := exists_quotient_of_bridgeNumber_eq_two hiso hb hp hB
  exact CharacterVariety.exists_mul_trace_sub_eq hB key hG P hP

/-- The theorem of Berest and Samuelson for two-bridge knots at `A = ±1`.

Route: the isomorphism of Frohman and Gelca is `Skein.existsUnique_torusIdentification`, and through
it the boundary torus acts in exactly one way by `Skein.existsUnique_isKnotPeripheralAction`; the
presentation of the group by two meridians with one relation is
`Knot.exists_isTwoBridgePair_of_bridgeNumber_eq_two`; that the skein module at `A = ±1` is the
algebra of traces of the group (Bullock, Przytycki–Sikora) is `Skein.IsCollarOfEnd.exists_traceHom`,
for `A = 1` with the signs `Skein.exists_sign_framedLink` (Barrett); that this algebra consists of
functions on the representation scheme (Brumfiel and Hilden, Proposition 9.1) is
`CharacterVariety.GroupSkeinAlgebra.exists_toCharacterRing_injective`. Departure: the explicit words
of the relation and of the longitude, the structure theorem of Brumfiel and Hilden and the inversion
of two-bridge knots are not used. The relation is read off the rational tangle, and of the longitude
it is enough that it commutes with the meridian: then the divisibility
`CharacterVariety.GroupSkeinAlgebra.exists_sq_sub_four_mul_eq` in the algebra of traces gives
`Skein.exists_collarAction_slope_sub_twoBridge` and the regular function on the characters
(`Skein.existsUnique_quotient_of_bridgeNumber_eq_two`). By the absence of torsion
`Skein.eq_zero_of_collarAction_aeval_twoBridge` the localisation maps are injective, and the action
of the deformed algebra is proved for any module with these two properties
(`DAHA.RankOne.exists_smul_eq_of_mem_sphericalAlgebra`,
`DAHA.RankOne.exists_sphericalAlgebra_action`) without passing to the nonsymmetric Brumfiel–Hilden
algebra. -/
theorem twoBridge_spherical_daha_deformation_proved (A : ℂˣ) (hA : A = 1 ∨ A = -1) {p : ℕ} {m : ℤ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsTwoBridge p m K) :
    (∃! ρ, IsKnotPeripheralAction K A ρ) ∧
    (∀ ρ, IsKnotPeripheralAction K A ρ →
      Function.Injective (LocalizedModule.mkLinearMap (nonZeroDivisors (Polynomial ℂ))
          (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0))))) ∧
        Function.Injective (fun x => localizationMap A (InducedModule ρ) (toInducedModule ρ x)) ∧
        ∀ t₁ t₂ : ℂˣ,
          (∀ a ∈ sphericalAlgebra A t₁ t₂, ∀ x, ∃ y,
            a • localizationMap A (InducedModule ρ) (toInducedModule ρ x) =
              localizationMap A (InducedModule ρ) (toInducedModule ρ y)) ∧
          ∃ act : sphericalAlgebra A t₁ t₂ →ₙₐ[ℂ] Module.End ℂ (KnotSkeinModule K ℂ A),
            (∀ a x, localizationMap A (InducedModule ρ) (toInducedModule ρ (act a x)) =
              (a : DifferenceAlgebra ℂ A) •
                localizationMap A (InducedModule ρ) (toInducedModule ρ x)) ∧
            (∃ he, act ⟨toDifferenceAlgebra A (symmetrizer A), he⟩ = 1) ∧
            (t₁ = 1 → t₂ = 1 → ∀ w : QuantumTorus.symmetricSubalgebra A detForm,
              ∃ hw, act ⟨toDifferenceAlgebra A (symmetrizer A * ofTorus A w * symmetrizer A),
                hw⟩ = ρ w)) ∧
    (A = -1 → ∀ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ →
        ∃! G, G ∈ CharacterVariety.characterCoordinateRing (FundamentalGroup K.complement x) ∧
          (CharacterVariety.traceFunction μ ^ 2 - 4) * G =
            CharacterVariety.traceFunction (μ * ℓ) -
              CharacterVariety.traceFunction (μ * ℓ⁻¹)) := by
  obtain ⟨_, K₀, hiso, hb, -⟩ := hK
  have hq : A ^ 2 = 1 := by rcases hA with rfl | rfl <;> simp
  refine ⟨existsUnique_isKnotPeripheralAction K ℂ A, ?_,
    fun _ x μ ℓ hp => existsUnique_quotient_of_bridgeNumber_eq_two hiso hb hp⟩
  rintro ρ ⟨T, hT, h, rfl⟩
  set ρ := peripheralAction h ℂ A
  have hcurve : ∀ p q : ℤ, ρ (QuantumTorus.threaded A detForm (p, q)) =
      collarAction h ℂ A (torusThreaded ℂ A (p, q)) := fun p q =>
    congrArg (collarAction h ℂ A) (by
      rw [← torusIdentification_torusThreaded ℂ A p q]
      exact (torusIdentification ℂ A).symm_apply_apply _)
  have htor : ∀ g : Polynomial ℂ, g ≠ 0 → ∀ m,
      Polynomial.aeval (ρ (QuantumTorus.threaded A detForm (1, 0))) g m = 0 → m = 0 :=
    fun g hg m hm => eq_zero_of_collarAction_aeval_twoBridge hiso hb hT h hA hg
      (by rwa [hcurve, Polynomial.aeval_algHom_apply] at hm)
  have hdiv : ∀ m, ∃ m', ρ (QuantumTorus.threaded A detForm (1, 0) ^ 2 - 4) m' =
      ρ (QuantumTorus.threaded A detForm (1, 1) - QuantumTorus.threaded A detForm (1, -1)) m := by
    intro m
    obtain ⟨m', hm'⟩ := exists_collarAction_slope_sub_twoBridge hiso hb hT h hA m
    refine ⟨m', ?_⟩
    simpa only [map_sub, map_pow, map_ofNat, hcurve] using hm'
  let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have hinj := localizationMap_toInducedModule_injective ρ htor
  refine ⟨?_, hinj, fun t₁ t₂ => ?_⟩
  · refine (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors (Polynomial ℂ)) _).2 ?_
    intro g u v huv
    obtain ⟨m, hm⟩ := (Module.AEval'.of (ρ (QuantumTorus.threaded A detForm (1, 0)))).surjective
      (u - v)
    have h0 : Polynomial.aeval (ρ (QuantumTorus.threaded A detForm (1, 0))) (g : Polynomial ℂ) m
        = 0 := (Module.AEval'.of _).injective <| by
      rw [map_zero]
      exact ((Module.AEval.of_aeval_smul _ (g : Polynomial ℂ) m).trans (congrArg _ hm)).trans
        ((smul_sub _ u v).trans (sub_eq_zero.2 huv))
    exact sub_eq_zero.1 (by rw [← hm, htor _ (nonZeroDivisors.coe_ne_zero g) m h0, map_zero])
  · have hpres : ∀ a ∈ sphericalAlgebra A t₁ t₂, ∀ m, ∃ y,
        a • localizationMap A (InducedModule ρ) (toInducedModule ρ m) =
          localizationMap A (InducedModule ρ) (toInducedModule ρ y) :=
      fun a ha m => exists_smul_eq_of_mem_sphericalAlgebra ρ hq hdiv t₁ t₂ ha m
    exact ⟨hpres, exists_sphericalAlgebra_action ρ hinj t₁ t₂ hpres⟩

end Skein

end
