/-
Tests for the abelian representation and the abelian character of a link with given eigenvalues.
-/
import Canon.Published2.LinkCharacter
import Canon.CharacterVariety.Abelian
import Canon.Lemmas.Links2.MeridianExponents

/-!
# Tests for abelian characters of links

The abelian representation is the only one that sends the meridians to the given diagonal matrices.
Its character has the value `t i + (t i)⁻¹` on the meridians of the `i`-th component and is given by
the Gauss linking integrals on smooth loops.
-/

namespace Published2.LinkCharacter.Sanity

open scoped Manifold unitInterval
open FundamentalGroup Matrix.SpecialLinearGroup Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

private theorem coe_apply (t : Fin n → ℂˣ) (x : L.complement)
    (g : FundamentalGroup L.complement x) :
    (abelianRepresentation L t x g).1 =
      !![((∏ i, t i ^ (L.componentLinkingHom i x g).toAdd : ℂˣ) : ℂ), 0;
        0, ((∏ i, t i ^ (L.componentLinkingHom i x g).toAdd : ℂˣ) : ℂ)⁻¹] :=
  diag2_coe' (Units.ne_zero _)

private theorem diagonal_mul_comm (a b : ℂ) :
    !![a, 0; 0, a⁻¹] * !![b, 0; 0, b⁻¹] = !![b, 0; 0, b⁻¹] * !![a, 0; 0, a⁻¹] := by
  simp [mul_comm]

private theorem character_apply (t : Fin n → ℂˣ) (x : L.complement)
    (g : FundamentalGroup L.complement x) :
    (abelianCharacter L t x).1 g =
      ((∏ i, t i ^ (L.componentLinkingHom i x g).toAdd : ℂˣ) : ℂ) +
        ((∏ i, t i ^ (L.componentLinkingHom i x g).toAdd : ℂˣ) : ℂ)⁻¹ := by
  show Matrix.trace (abelianRepresentation L t x g).1 = _
  rw [coe_apply, Matrix.trace_fin_two_of]

/-- A meridian that turns around the `i`-th component by the right-hand rule goes to the diagonal
matrix with the entries `t i` and `(t i)⁻¹`. -/
theorem abelianRepresentation_meridian (t : Fin n → ℂˣ) {T : Tube L} {i : Fin n}
    (hT : 0 < T.coreFrameDet i) {x : L.complement} (γ : Path (T.basePoint i) x) :
    (abelianRepresentation L t x (fundamentalGroupMulEquivOfPath γ (T.meridianClass i))).1 =
      !![(t i : ℂ), 0; 0, (t i : ℂ)⁻¹] := by
  rw [coe_apply, Link.prod_pow_componentLinkingHom_meridianClass T i γ t,
    Link.toAdd_componentLinkingHom_meridianClass_self hT γ, zpow_one]

/-- The abelian representation with the eigenvalues `t` is the only representation of the group of
the link that sends the meridians of the `i`-th component to the diagonal matrix with the entries
`t i` and `(t i)⁻¹`. -/
theorem eq_abelianRepresentation (t : Fin n → ℂˣ) {T : Tube L} (hT : ∀ i, 0 < T.coreFrameDet i)
    {x : L.complement} (ρ : FundamentalGroup L.complement x →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hρ : ∀ (i : Fin n) (γ : Path (T.basePoint i) x),
      (ρ (fundamentalGroupMulEquivOfPath γ (T.meridianClass i))).1 =
        !![(t i : ℂ), 0; 0, (t i : ℂ)⁻¹]) :
    ρ = abelianRepresentation L t x := by
  have := L.pathConnectedSpace_complement_euclidean
  refine MonoidHom.eq_of_eqOn_dense
    (Link.normalClosure_meridianClass T fun i => PathConnectedSpace.somePath (T.basePoint i) x) ?_
  intro g hg
  obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hg
  obtain ⟨h, rfl⟩ := isConj_iff.1 hc
  obtain ⟨γ, hγ⟩ : ∃ γ : Path (T.basePoint i) x, fundamentalGroupMulEquivOfPath γ
      (T.meridianClass i) = h * fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath (T.basePoint i) x) (T.meridianClass i) * h⁻¹ := by
    induction h using Quotient.inductionOn with
    | _ l => exact ⟨(PathConnectedSpace.somePath (T.basePoint i) x).trans l,
        (fundamentalGroupMulEquivOfPath_trans _ _ _).trans (fundamentalGroupMulEquivOfPath_loop _ _)⟩
  rw [← hγ]
  exact Subtype.ext ((hρ i γ).trans (abelianRepresentation_meridian t (hT i) γ).symm)

/-- On a meridian of the `i`-th component the character has the value `t i + (t i)⁻¹`, for both
directions of the meridian. -/
theorem abelianCharacter_meridian (t : Fin n → ℂˣ) (T : Tube L) (i : Fin n) {x : L.complement}
    (γ : Path (T.basePoint i) x) :
    (abelianCharacter L t x).1 (fundamentalGroupMulEquivOfPath γ (T.meridianClass i)) =
      t i + (t i : ℂ)⁻¹ := by
  rw [character_apply, Link.prod_pow_componentLinkingHom_meridianClass T i γ t]
  rcases Link.componentLinkingHom_meridianClass_self T i γ with h | h
  · rw [h, toAdd_ofAdd, zpow_one]
  · rw [h, toAdd_ofAdd, zpow_neg, zpow_one, Units.val_inv_eq_inv_val, inv_inv, add_comm]

/-- On a smooth loop whose Gauss linking integral with the `i`-th component is `4π aᵢ` the character
has the value `s + s⁻¹`, where `s` is the product of the powers `t i ^ aᵢ`. -/
theorem abelianCharacter_loop (t : Fin n → ℂˣ) {x : L.complement} (p : Path x x)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ 1 c)
    (hp : ∀ s : I, (p s).1 = c (2 * Real.pi * s)) (hd : ∀ i u v, L i u ≠ c v) (a : Fin n → ℤ)
    (ha : ∀ i, linkingIntegral (L i) c = 4 * Real.pi * a i) :
    (abelianCharacter L t x).1 (fromPath (Path.Homotopic.Quotient.mk p)) =
      (∏ i, (t i : ℂ) ^ a i) + (∏ i, (t i : ℂ) ^ a i)⁻¹ := by
  have h : ∀ i, (L.componentLinkingHom i x (fromPath (Path.Homotopic.Quotient.mk p))).toAdd =
      a i := by
    intro i
    have h1 := toAdd_linkingHom_mul ((L.contDiff i).of_le ENat.LEInfty.out) (L.periodic i) hc
      (hd i) (p.map (L.complementInclusion i).continuous) hp
    rw [ha i, mul_comm] at h1
    exact_mod_cast mul_left_cancel₀ (by positivity : 4 * Real.pi ≠ 0) h1
  rw [character_apply]
  simp only [h, Units.coe_prod, Units.val_zpow_eq_zpow_val]

/-- The abelian character with given eigenvalues is an abelian character of the group. -/
theorem abelianCharacter_mem (t : Fin n → ℂˣ) (x : L.complement) :
    abelianCharacter L t x ∈
      CharacterVariety.abelianCharacters (FundamentalGroup L.complement x) := by
  refine ⟨abelianRepresentation L t x, fun g h => Subtype.ext ?_, rfl⟩
  rw [coe_mul, coe_mul, coe_apply, coe_apply]
  exact diagonal_mul_comm _ _

/-- Two choices of the eigenvalue give the same character of a knot exactly when they are equal or
inverse to each other. -/
theorem abelianCharacter_eq_iff {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (s t : ℂˣ)
    (x : K.complement) :
    abelianCharacter K (fun _ => s) x = abelianCharacter K (fun _ => t) x ↔ s = t ∨ s = t⁻¹ := by
  constructor
  · intro h
    obtain ⟨T⟩ := Tube.nonempty K
    have := K.pathConnectedSpace_complement_euclidean
    have γ : Path (T.basePoint 0) x := PathConnectedSpace.somePath _ _
    have h1 := congrArg (fun χ => χ.1 (fundamentalGroupMulEquivOfPath γ (T.meridianClass 0))) h
    simp only [abelianCharacter_meridian] at h1
    have h2 : ((s : ℂ) - t) * (s * t - 1) = 0 := by
      field_simp at h1
      linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (Units.ext (sub_eq_zero.1 h3))
    · exact Or.inr (eq_inv_of_mul_eq_one_left (Units.ext (sub_eq_zero.1 h3)))
  · rintro (rfl | rfl)
    · rfl
    · refine Subtype.ext (funext fun g => ?_)
      rw [character_apply, character_apply]
      simp [add_comm]

end Published2.LinkCharacter.Sanity
