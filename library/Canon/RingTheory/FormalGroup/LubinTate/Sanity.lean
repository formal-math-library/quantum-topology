import Canon.RingTheory.FormalGroup.LubinTate
import Mathlib.RingTheory.WittVector.Complete

noncomputable section

open CategoryTheory IsLocalRing

namespace FormalGroup.LubinTateSanity

open FormalGroup

section Helpers

variable {k : Type} [Field k] {Γ : FGL k} {B : Type} [CommRing B] [IsLocalRing B]
  [IsAdicComplete (maximalIdeal B) B]

/-- A deformation is determined by `G` and `i`. -/
theorem def_ext {X Y : Def Γ B} (hG : X.G = Y.G) (hi : X.i = Y.i) : X = Y := by
  obtain ⟨G, i, h⟩ := X
  obtain ⟨G', i', h'⟩ := Y
  cases hG
  cases hi
  rfl

/-- Base change along the identity is the identity. -/
theorem baseChange_id (X : Def Γ B) : X.baseChange (RingHom.id B) = X :=
  def_ext rfl (by
    change (ResidueField.map (RingHom.id B)).comp X.i = X.i
    rw [ResidueField.map_id, RingHom.id_comp])

/-- The classifying map classifies. -/
theorem lift_spec (U : UniversalDeformation.{0, 0} Γ) (Y : Def Γ B) :
    Nonempty (U.toDef.baseChange (U.lift Y) ⟶ Y) :=
  (U.isUniversal B Y).exists.choose_spec.snd

/-- A field is complete for its maximal ideal `0`. -/
instance isAdicComplete_field : IsAdicComplete (maximalIdeal k) k := by
  rw [maximalIdeal_eq_bot]
  infer_instance

/-- A formal group law in `fgl(R)` is determined by its underlying formal group law. -/
theorem fgl_ext {R : Type} [CommRing R] {F G : FGL R} (h : F.toFormalGroup = G.toFormalGroup) :
    F = G := by
  obtain ⟨F, _⟩ := F
  obtain ⟨G, _⟩ := G
  cases h
  rfl

/-- The multiplicative formal group law `x + y + xy` in `fgl(R)`. -/
def gm (R : Type) [CommRing R] : FGL R := ⟨𝔾ₘ⟩

/-- `𝔾ₘ` has integer coefficients, so every base change fixes it. -/
theorem baseChange_gm {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (FGL.baseChange φ).obj (gm R) = gm S := by
  have h : (𝔾ₘ : FormalGroup R).map φ = 𝔾ₘ := FormalGroup.ext (by
    rw [FormalGroup.map_toPowerSeries, FormalGroup.𝔾ₘ_toPowerSeries,
      FormalGroup.𝔾ₘ_toPowerSeries]
    simp only [map_add, map_mul, MvPowerSeries.map_X])
  exact fgl_ext h

end Helpers

section Universal

variable {k : Type} [Field k] {Γ : FGL k}
  {E : Type} [CommRing E] [IsLocalRing E] [IsAdicComplete (maximalIdeal E) E]

/-- Characterisation (Rezk §4.3–4.4, uniqueness of the classifying map): if `X` is universal
and `φ^*X ≅ ψ^*X` in `Def_Γ(B)`, then `φ = ψ`. -/
theorem isUniversal_ringHom_ext {X : Def Γ E} (hX : X.IsUniversal) {B : Type} [CommRing B]
    [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] (φ ψ : E →+* B) [IsLocalHom φ]
    [IsLocalHom ψ] (f : X.baseChange φ ⟶ X.baseChange ψ) : φ = ψ :=
  (hX B (X.baseChange ψ)).unique ⟨inferInstance, ⟨f⟩⟩ ⟨inferInstance, ⟨𝟙 _⟩⟩

/-- Characterisation (Rezk §4.3–4.4): the universal deformation is classified by the identity
of `E(k, Γ)`. -/
theorem lift_toDef (U : UniversalDeformation.{0, 0} Γ) : U.lift U.toDef = RingHom.id U.E :=
  (U.isUniversal U.E U.toDef).unique (U.isUniversal U.E U.toDef).exists.choose_spec
    ⟨inferInstance, ⟨eqToHom (baseChange_id U.toDef)⟩⟩

/-- Non-instance (Rezk §4.4, `E(k, Γ)` has characteristic `0`): a deformation to a ring in which
`p = 0` is not universal as soon as `Γ` has a deformation to a ring in which `p ≠ 0`. -/
theorem not_isUniversal_of_charP (p : ℕ) [CharP E p] {B : Type} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (hB : (p : B) ≠ 0) (Y : Def Γ B) (X : Def Γ E) :
    ¬ X.IsUniversal := by
  intro hX
  obtain ⟨φ, -, -⟩ := hX B Y
  exact hB (by rw [← map_natCast φ, CharP.cast_eq_zero, map_zero])

end Universal

section Witt

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

/-- The maximal ideal of `W(k)` is `(p)`. -/
theorem maximalIdeal_wittVector :
    maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} := by
  rw [← WittVector.ker_constantCoeff]
  exact (IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective (WittVector.constantCoeff : WittVector p k →+* k)
      (WittVector.constantCoeff_surjective p (R := k)))).symm

/-- `W(k)` is complete for its maximal ideal. -/
instance isAdicComplete_wittVector :
    IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) := by
  rw [maximalIdeal_wittVector]
  infer_instance

/-- `p ≠ 0` in `W(k)`. -/
theorem natCast_p_ne_zero_wittVector : (p : WittVector p k) ≠ 0 := fun h ↦
  one_ne_zero (WittVector.eq_zero_of_p_mul_eq_zero (1 : WittVector p k) (by rw [one_mul, h]))

/-- The deformation `(𝔾ₘ, k ≅ W(k)/p)` of `(k, 𝔾ₘ)` to `W(k)`. -/
def gmWitt : Def (gm k) (WittVector p k) where
  G := gm (WittVector p k)
  i := ((WittVector.quotientPEquiv (p := p) (k := k)).symm.trans
    (Ideal.quotEquivOfEq (maximalIdeal_wittVector p k).symm)).toRingHom
  reduction := (baseChange_gm _).trans (baseChange_gm _).symm

include p in
/-- Non-instance (Rezk §4.4 with `Γ = 𝔾ₘ`): no deformation of `(k, 𝔾ₘ)` to `k` itself is
universal, because `𝔾ₘ` also deforms to `W(k)`, where `p ≠ 0`. -/
theorem not_isUniversal_gm (X : Def (gm k) k) : ¬ X.IsUniversal :=
  not_isUniversal_of_charP p (natCast_p_ne_zero_wittVector p k) (gmWitt p k) X

omit [CharP k p] [PerfectRing k p] in
/-- Test (Rezk §5.10 at height `1`; `E(𝔽_p, 𝔾ₘ) = ℤ_p`): `LubinTateRing p k 1 = W(k)`, the
constant coefficient being a bijection. -/
theorem lubinTateRing_one_bijective :
    Function.Bijective (MvPowerSeries.constantCoeff : LubinTateRing p k 1 →+* WittVector p k) := by
  refine ⟨fun φ ψ h ↦ MvPowerSeries.ext fun d ↦ ?_, fun a ↦ ⟨MvPowerSeries.C a,
    MvPowerSeries.constantCoeff_C a⟩⟩
  obtain rfl : d = 0 := Finsupp.ext fun i ↦ (IsEmpty.false (α := Fin 0) i).elim
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h

/-- Characterisation (Rezk §5.10, `E(k, Γ)` lies over `W(k)`): `p ≠ 0` in `W(k)[[u₁, …, u_{n-1}]]`
at every height. -/
theorem lubinTateRing_natCast_p_ne_zero (n : ℕ) : (p : LubinTateRing p k n) ≠ 0 := fun h ↦
  natCast_p_ne_zero_wittVector p k (by
    rw [← map_natCast (MvPowerSeries.constantCoeff : LubinTateRing p k n →+* WittVector p k), h,
      map_zero])

end Witt

section LubinTate

variable {p n : ℕ} [Fact p.Prime]

/-- Characterisation (Rezk §5.10, universality): a Lubin–Tate deformation is rigid, so a local
endomorphism `φ` of `W(k)[[u₁, …, u_{n-1}]]` with `φ^*D ≅ D` is the identity. -/
theorem lubinTateDeformation_rigid (X : FG.{0} p n)
    [IsAdicComplete (maximalIdeal (LubinTateRing p X.k n)) (LubinTateRing p X.k n)]
    (D : LubinTateDeformation X) (φ : LubinTateRing p X.k n →+* LubinTateRing p X.k n)
    [IsLocalHom φ] (f : D.1.baseChange φ ⟶ D.1) : φ = RingHom.id _ :=
  isUniversal_ringHom_ext D.2 φ (RingHom.id _) (f ≫ eqToHom (baseChange_id D.1).symm)

variable {B : Type} [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]

/-- Characterisation (Rezk §4.6, `α = id`): a pushforward along the identity of `(k, Γ)` is a
deformation `⋆`-isomorphic to the original one. -/
theorem isPushforward_id_iff {X : FG.{0} p n} (D D' : Def X.Γ B) :
    Def.IsPushforward (𝟙 X) D D' ↔ Nonempty (D ⟶ D') := by
  constructor
  · rintro ⟨hi, g, hg⟩
    exact ⟨⟨g, (hi.trans (RingHom.comp_id D.i)).symm, hg.trans (PowerSeries.map_X D.i)⟩⟩
  · rintro ⟨⟨g, hi, hg⟩⟩
    exact ⟨hi.symm.trans (RingHom.comp_id D.i).symm, g, hg.trans (PowerSeries.map_X D.i).symm⟩

/-- Two pushforwards of one deformation along one `α` are `⋆`-isomorphic. -/
theorem nonempty_hom_of_isPushforward {X Y : FG.{0} p n} (α : X ⟶ Y) {D : Def X.Γ B}
    {D₁ D₂ : Def Y.Γ B} (h₁ : Def.IsPushforward α D D₁) (h₂ : Def.IsPushforward α D D₂) :
    Nonempty (D₁ ⟶ D₂) := by
  obtain ⟨hi₁, g₁, hg₁⟩ := h₁
  obtain ⟨hi₂, g₂, hg₂⟩ := h₂
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' (FormalGroup.Iso.constantCoeff_inv g₁)
  refine ⟨⟨Groupoid.inv g₁ ≫ g₂, hi₁.trans hi₂.symm, ?_⟩⟩
  change PowerSeries.map (residue B) ((FormalGroup.Iso.hom g₂).subst (FormalGroup.Iso.inv g₁)) =
    PowerSeries.X
  calc PowerSeries.map (residue B) ((FormalGroup.Iso.hom g₂).subst (FormalGroup.Iso.inv g₁))
      = (PowerSeries.map (residue B) (FormalGroup.Iso.hom g₂)).subst
          (PowerSeries.map (residue B) (FormalGroup.Iso.inv g₁)) := PowerSeries.map_subst hs _
    _ = (PowerSeries.map (residue B) (FormalGroup.Iso.hom g₁)).subst
          (PowerSeries.map (residue B) (FormalGroup.Iso.inv g₁)) := by rw [hg₁, hg₂]
    _ = PowerSeries.map (residue B) ((FormalGroup.Iso.hom g₁).subst (FormalGroup.Iso.inv g₁)) :=
          (PowerSeries.map_subst hs _).symm
    _ = PowerSeries.X := by rw [FormalGroup.Iso.hom_subst_inv, PowerSeries.map_X]

/-- Characterisation (Rezk §4.6, Theorem 4.4 corepresentability): the functor
`(k, Γ) ↦ E(k, Γ)` is determined by the choice of universal deformations. -/
instance lubinTateFunctor_subsingleton (U : ∀ X : FG.{0} p n, UniversalDeformation.{0, 0} X.Γ) :
    Subsingleton (LubinTateFunctor U) := ⟨fun L L' ↦ by
  have h : ∀ {X Y : FG.{0} p n} (α : X ⟶ Y), L.map α = L'.map α := fun {X Y} α ↦ by
    have := L.isLocalHom_map α
    have := L'.isLocalHom_map α
    obtain ⟨f⟩ := nonempty_hom_of_isPushforward α (L.isPushforward_map α) (L'.isPushforward_map α)
    exact isUniversal_ringHom_ext (U Y).isUniversal _ _ f
  obtain ⟨m, hl, hp, hid, hc⟩ := L
  obtain ⟨m', hl', hp', hid', hc'⟩ := L'
  have hm : @m = @m' := by
    funext X Y α
    exact h α
  subst hm
  rfl⟩

variable (U : ∀ X : FG.{0} p n, UniversalDeformation.{0, 0} X.Γ) (L : LubinTateFunctor U)
  (X : FG.{0} p n)

/-- Degenerate case (Rezk §4.4): the identity automorphism of `Γ` acts trivially on
`E(k, Γ)`. -/
theorem autAction_one : L.autAction X 1 = RingHom.id (U X).E :=
  L.map_id X

/-- Characterisation (Rezk §4.4, `Aut(Γ)` acts fibrewise, on each `Def_Γ(B)_i`): the action of
`γ` on `E(k, Γ)` induces the identity on the residue field. -/
theorem autAction_residue (γ : Aut X.Γ) :
    haveI := L.isLocalHom_map (X.autHom γ)
    (ResidueField.map (L.autAction X γ)).comp (U X).toDef.i = (U X).toDef.i :=
  (L.isPushforward_map (X.autHom γ)).1.trans (RingHom.comp_id _)

/-- Characterisation (Rezk §4.4, monodromy): the action of `γ` classifies a deformation carrying
an isomorphism from the universal one that lifts `i_* γ`. -/
theorem autAction_lifts (γ : Aut X.Γ) :
    haveI := L.isLocalHom_map (X.autHom γ)
    ∃ g : (U X).toDef.G ⟶ ((U X).toDef.baseChange (L.autAction X γ)).G,
      PowerSeries.map (residue (U X).E) (FormalGroup.Iso.hom g) =
        PowerSeries.map (U X).toDef.i (FormalGroup.Iso.hom γ.hom) :=
  (L.isPushforward_map (X.autHom γ)).2

end LubinTate

section Galois

variable {k : Type} [Field k] {Γ : FGL k} {B : Type} [CommRing B] [IsLocalRing B]
  [IsAdicComplete (maximalIdeal B) B]

/-- Characterisation (Rezk §4.4, `i = i₀ σ^d`): the Galois twist is a right action,
`(X^τ)^σ = X^{τ ∘ σ}`. -/
theorem galoisTwist_galoisTwist (σ τ : k ≃+* k)
    (hσ : (FGL.baseChange (σ : k →+* k)).obj Γ = Γ)
    (hτ : (FGL.baseChange (τ : k →+* k)).obj Γ = Γ)
    (hστ : (FGL.baseChange ((σ.trans τ : k ≃+* k) : k →+* k)).obj Γ = Γ) (X : Def Γ B) :
    (X.galoisTwist τ hτ).galoisTwist σ hσ = X.galoisTwist (σ.trans τ) hστ :=
  def_ext rfl (RingHom.ext fun _ ↦ rfl)

/-- Characterisation (Rezk §4.4): the action of `σ` on `E(k, Γ)` lifts `σ`, i.e. it induces `σ`
on the residue field through `i : k → E/m`. -/
theorem galoisAction_residue (U : UniversalDeformation.{0, 0} Γ) (σ : k ≃+* k)
    (hσ : (FGL.baseChange (σ : k →+* k)).obj Γ = Γ) :
    (ResidueField.map (U.galoisAction σ hσ)).comp U.toDef.i = U.toDef.i.comp σ := by
  obtain ⟨f⟩ := lift_spec U (U.toDef.galoisTwist σ hσ)
  exact Def.StarIso.i_eq f

/-- Degenerate case (Rezk §4.4): the identity of `Gal(k/𝔽_p)` acts trivially on `E(k, Γ)`. -/
theorem galoisAction_refl (U : UniversalDeformation.{0, 0} Γ)
    (h : (FGL.baseChange ((RingEquiv.refl k : k ≃+* k) : k →+* k)).obj Γ = Γ) :
    U.galoisAction (RingEquiv.refl k) h = RingHom.id U.E := by
  have hX : U.toDef.galoisTwist (RingEquiv.refl k) h = U.toDef :=
    def_ext rfl (RingHom.ext fun _ ↦ rfl)
  change U.lift (U.toDef.galoisTwist (RingEquiv.refl k) h) = _
  rw [hX]
  exact lift_toDef U

end Galois

end FormalGroup.LubinTateSanity
