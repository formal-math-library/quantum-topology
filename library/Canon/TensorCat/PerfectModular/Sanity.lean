import Canon.TensorCat.PerfectModular
import Canon.TensorCat.TwoModular.Sanity

/-!
# Tests for perfect modular categories

* Properties: (PM) holds exactly when the projection to the quotient is an isomorphism
  (`isPerfectModular_iff_isIso`), and exactly when the pairing kills no nonzero subobject in
  its first variable (`isPerfectModular_iff_forall_mono`); a category is perfect modular exactly
  when its coend comes from the category and the annihilator of the pairing is zero, (M2)
  being then automatic (`isPerfectModular_iff_essImage`).
* Choices: (PM), which asks for an inclusion of the annihilator with a zero source, holds
  exactly when every inclusion of the annihilator has a zero source
  (`isPerfectModular_iff_forall`) and may be checked on any one of them
  (`isPerfectModular_iff_of_isPairingAnnihilator`); being perfect modular does not depend
  on the projection to the quotient (`IsPerfectModular.of_isPairingCokernel`).
* Example in the setting of the source: the toric code (`isPerfectModular_toric`).
* Non-examples: super vector spaces with the identity twist, 2-modular and not perfect
  (`not_isPerfectModular_sVec_refl`); the toric code in itself, where the annihilator is zero
  and the category is not cocomplete (`not_isPerfectModular_id_toric`).
-/

namespace TensorCat

namespace PerfectModularSanity

open CategoryTheory MonoidalCategory Limits TwoModularSanity

universe w v₁ v₂ u₁ u₂

/-! ### General properties -/

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}
  {ω : F ⊗ F ⟶ 𝟙_ D} {f : D} {π : F ⟶ f}

/-- Choice. (PM) asks for one inclusion of the annihilator with a zero source; the annihilator
being determined up to isomorphism, this holds exactly when every inclusion of the annihilator
of `ω` has a zero source. -/
theorem isPerfectModular_iff_forall :
    IsPerfectModular k ι θ F i ω π ↔ IsTwoModular k ι θ F i ω π ∧
      ∀ ⦃K : D⦄ (incl : K ⟶ F), IsPairingAnnihilator ω incl → IsZero K := by
  constructor
  · rintro ⟨h, K₀, incl₀, h₀, hK₀⟩
    refine ⟨h, fun K incl hann => ?_⟩
    obtain ⟨e, -⟩ := hann.exists_iso h₀
    exact hK₀.of_iso e
  · rintro ⟨h, hK⟩
    obtain ⟨-, -, K, incl, hann, -⟩ := h.2.2
    exact ⟨h, K, incl, hann, hK incl hann⟩

/-- Property. The second form of (PM) in the source: a 2-modular category is perfect exactly
when the projection `π : F ⟶ f` is an isomorphism. -/
theorem isPerfectModular_iff_isIso :
    IsPerfectModular k ι θ F i ω π ↔ IsTwoModular k ι θ F i ω π ∧ IsIso π := by
  rw [isPerfectModular_iff_forall]
  constructor
  · rintro ⟨h, hK⟩
    obtain ⟨-, -, K, incl, hann, ⟨w, ⟨hc⟩⟩, -⟩ := h.2.2
    exact ⟨h, CokernelCofork.IsColimit.isIso_π _ hc ((hK incl hann).eq_of_src _ _)⟩
  · rintro ⟨h, hiso⟩
    refine ⟨h, fun K' incl' hann' => ?_⟩
    obtain ⟨-, -, K, incl, hann, ⟨w, -⟩, -⟩ := h.2.2
    obtain ⟨e, he⟩ := hann'.exists_iso hann
    have h0 : incl' = 0 := by
      have h1 : incl' ≫ π = 0 := by rw [← he, Category.assoc, w, comp_zero]
      exact (cancel_mono π).1 (by rw [h1, zero_comp])
    have hmono := hann'.1
    rw [h0] at hmono
    exact IsZero.of_mono_zero K' F

/-- Choice. The annihilator is determined up to isomorphism, so that (PM) may be checked on
one inclusion of the annihilator. -/
theorem isPerfectModular_iff_of_isPairingAnnihilator {K₀ : D} {incl₀ : K₀ ⟶ F}
    (h₀ : IsPairingAnnihilator ω incl₀) :
    IsPerfectModular k ι θ F i ω π ↔ IsTwoModular k ι θ F i ω π ∧ IsZero K₀ := by
  constructor
  · intro hP
    exact ⟨hP.1, (isPerfectModular_iff_forall.1 hP).2 incl₀ h₀⟩
  · rintro ⟨h, hK₀⟩
    exact ⟨h, K₀, incl₀, h₀, hK₀⟩

/-- Property. (PM) says that the pairing is non-degenerate in its first variable: it kills no
nonzero subobject of the coend. -/
theorem isPerfectModular_iff_forall_mono :
    IsPerfectModular k ι θ F i ω π ↔ IsTwoModular k ι θ F i ω π ∧
      ∀ ⦃K : D⦄ (j : K ⟶ F), Mono j → j ▷ F ≫ ω = 0 → IsZero K := by
  rw [isPerfectModular_iff_forall]
  constructor
  · rintro ⟨h, hK⟩
    refine ⟨h, fun K j hj hω => ?_⟩
    obtain ⟨-, -, K₀, incl₀, hann, -⟩ := h.2.2
    obtain ⟨l, rfl⟩ := hann.2.2 j hj hω
    rw [(hK incl₀ hann).eq_of_src incl₀ 0, comp_zero] at hj
    exact IsZero.of_mono_zero K F
  · rintro ⟨h, hK⟩
    exact ⟨h, fun K incl hann => hK incl hann.1 hann.2.1⟩

/-- Property. A category is perfect modular exactly when, in the setting of the source, the
coend `F` is isomorphic to the image of an object of `C` and the annihilator of its pairing is
zero: the quotient `f` is then the coend, and (M2) holds of itself. -/
theorem isPerfectModular_iff_essImage :
    IsPerfectModular k ι θ F i ω π ↔ IsNoetherianAbelianRibbon k θ ∧ IsCocompletion ι ∧
      IsPairingCokernel ι F i ω π ∧ ι.essImage F ∧
        ∀ ⦃K : D⦄ (incl : K ⟶ F), IsPairingAnnihilator ω incl → IsZero K := by
  constructor
  · intro h
    obtain ⟨h2, hiso⟩ := isPerfectModular_iff_isIso.1 h
    obtain ⟨hC, hι, hπ, hf, -⟩ := isTwoModular_iff_forall.1 h2
    exact ⟨hC, hι, hπ, Functor.essImage.ofIso (asIso π).symm hf,
      (isPerfectModular_iff_forall.1 h).2⟩
  · rintro ⟨hC, hι, hπ, hF, hK⟩
    obtain ⟨K, incl, hann, w, ⟨hc⟩⟩ := hπ.2
    have hiso : IsIso π := CokernelCofork.IsColimit.isIso_π _ hc ((hK incl hann).eq_of_src _ _)
    exact isPerfectModular_iff_forall.2 ⟨isTwoModular_iff_forall.2 ⟨hC, hι, hπ,
      Functor.essImage.ofIso (asIso π) hF, fun N _ => ⟨⟨inv π ≫ N ≫ π, by simp⟩,
        fun K' incl' hann' => ⟨0, (hK incl' hann').eq_of_src _ _⟩⟩⟩, hK⟩

/-- Choice. Being perfect modular does not depend on which projection to the quotient is
taken. -/
theorem IsPerfectModular.of_isPairingCokernel (h : IsPerfectModular k ι θ F i ω π) {f' : D}
    {π' : F ⟶ f'} (h' : IsPairingCokernel ι F i ω π') : IsPerfectModular k ι θ F i ω π' :=
  ⟨IsTwoModular.of_isPairingCokernel h.1 h', h.2⟩

end General

/-! ### Graded vector spaces: the toric code and super vector spaces -/

section GradedVectorSpaces

open VecG groupCohomology

/-- Example (the toric code). The complex vector spaces graded by `ℤ/2 × ℤ/2` with the braiding
`(-1)^(a b')` and the twist `(-1)^(a b)` are a perfect modular category: the pairing
`e_g ⊗ e_h ↦ (-1)^(g₁ h₂ + h₁ g₂)` of the coend has annihilator zero, and the projection to
the quotient is the identity of the coend. -/
theorem isPerfectModular_toric :
    IsPerfectModular ℂ toricRep (twist (toricCocycle ℂ))
      (toricRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))
      (fun L => toricRep.map (coendι L)) (imagePairing toricRep)
      (toricRep.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))) :=
  isPerfectModular_iff_isIso.2 ⟨isTwoModular_toric.1, inferInstance⟩

/-- Non-example (a 2-modular category that is not perfect). The complex super vector spaces
with the identity twist, 2-modular with the sum of the coordinates as projection, are not a
perfect modular category, whatever the projection: the pairing of the coend, with all values
`1`, kills `e_0 - e_1`. -/
theorem not_isPerfectModular_sVec_refl {f : Rep.{0} ℂ (Multiplicative (ZMod 2))}
    (π : sVecRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) ⟶ f) :
    ¬ IsPerfectModular ℂ sVecRep
      (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))))
      (sVecRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))
      (fun L => sVecRep.map (coendι L)) (imagePairing sVecRep) π :=
  fun h => isTwoModular_sVec_refl.2.2 (isPerfectModular_iff_isIso.1
    (IsPerfectModular.of_isPairingCokernel h isPairingCokernel_sVecRep)).2

/-- Non-example ((PM) outside the setting). The pairing of the coend of the toric code has
annihilator zero, and the toric code with its coend taken in itself, which is not cocomplete,
is not a perfect modular category. -/
theorem not_isPerfectModular_id_toric
    [Abelian (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))] :
    ¬ IsPerfectModular ℂ (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))
      (twist (toricCocycle ℂ)) (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
      coendι (coendPairing (toricCocycle ℂ))
      (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))) :=
  fun h => not_isTwoModular_id_toric h.1

end GradedVectorSpaces

end PerfectModularSanity

end TensorCat
