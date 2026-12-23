import Canon.RingTheory.FormalGroup.Deformation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section

open CategoryTheory IsLocalRing

namespace FormalGroup.DeformationSanity

open FormalGroup

section Series

variable {R : Type*} [CommRing R]

/-- The `n`-series has no constant term. -/
theorem constantCoeff_nSeries (F : FormalGroup R) (m : ℕ) :
    PowerSeries.constantCoeff (F.nSeries m) = 0 := by
  induction m with
  | zero => exact map_zero _
  | succ m ih =>
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
        fin_cases s
        · exact ih
        · exact PowerSeries.constantCoeff_X)
      (fun s ↦ by
        fin_cases s
        · exact ih
        · exact PowerSeries.constantCoeff_X) F.zero_constantCoeff

/-- `![[m](x), x]` can be substituted. -/
theorem hasSubst_nSeries (F : FormalGroup R) (m : ℕ) :
    MvPowerSeries.HasSubst ![F.nSeries m, PowerSeries.X] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
    fin_cases s
    · exact constantCoeff_nSeries F m
    · exact PowerSeries.constantCoeff_X

/-- The `m`-series of `𝔾ₐ` is `m x`. -/
theorem nSeries_ga (m : ℕ) :
    (𝔾ₐ : FormalGroup R).nSeries m = (m : PowerSeries R) * PowerSeries.X := by
  induction m with
  | zero => simp [FormalGroup.nSeries]
  | succ m ih =>
    have ha := hasSubst_nSeries (𝔾ₐ : FormalGroup R) m
    show MvPowerSeries.subst _ (MvPowerSeries.X 0 + MvPowerSeries.X 1) = _
    rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ih]
    push_cast
    ring

/-- The `m`-series of `𝔾ₘ` is `(1 + x) ^ m - 1`. -/
theorem nSeries_gm (m : ℕ) :
    (𝔾ₘ : FormalGroup R).nSeries m = (1 + PowerSeries.X) ^ m - 1 := by
  induction m with
  | zero => simp [FormalGroup.nSeries]
  | succ m ih =>
    have ha := hasSubst_nSeries (𝔾ₘ : FormalGroup R) m
    show MvPowerSeries.subst _ (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
      MvPowerSeries.X 0 * MvPowerSeries.X 1) = _
    rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha,
      MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ih]
    ring

end Series

section FG

variable (p : ℕ) [Fact p.Prime]

/-- Test (Rezk §2): `(𝔽_p, 𝔾ₘ)` is an object of `FG` at height `1`
(`[p](x) = (1 + x) ^ p - 1 = x ^ p` over `𝔽_p`). -/
theorem nonempty_fg_one : Nonempty (FG.{0} p 1) := by
  have : ExpChar (PowerSeries (ZMod p)) p :=
    expChar_of_injective_ringHom (f := PowerSeries.C (R := ZMod p)) PowerSeries.C_injective p
  have hp : (𝔾ₘ : FormalGroup (ZMod p)).nSeries p = PowerSeries.X ^ p := by
    rw [nSeries_gm, add_pow_expChar, one_pow, add_sub_cancel_left]
  refine ⟨{ k := ZMod p, Γ := { toFormalGroup := 𝔾ₘ }, hasHeight := ⟨fun m hm ↦ ?_, ?_⟩ }⟩
  · rw [hp, PowerSeries.coeff_X_pow, if_neg (by simp at hm; omega)]
  · rw [hp, PowerSeries.coeff_X_pow, pow_one, if_pos rfl]
    exact isUnit_one

/-- Non-instance (Rezk §2, objects have finite height): the additive formal group law
(`[p](x) = p x = 0`) is the formal group law of no object of `FG`. -/
theorem fg_ne_ga {n : ℕ} (X : FG.{0} p n) : X.Γ.toFormalGroup ≠ 𝔾ₐ := by
  intro h
  have hX := X.hasHeight.2
  rw [h, nSeries_ga] at hX
  have hp : ((p : ℕ) : PowerSeries X.k) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := X.k)) p, CharP.cast_eq_zero, map_zero]
  rw [hp, zero_mul, map_zero] at hX
  exact not_isUnit_zero hX

/-- Characterisation (Rezk §2, `k` perfect): the Frobenius `x ↦ x ^ p` of the field of every
object of `FG` is bijective. -/
theorem fg_frobenius_bijective {n : ℕ} (X : FG.{0} p n) :
    Function.Bijective (frobenius X.k p) :=
  (PerfectRing.bijective_frobenius : Function.Bijective (frobenius X.k p))

end FG

section Fields

variable {κ : Type} [Field κ]

/-- A field is complete for its maximal ideal `0`. -/
instance isAdicComplete_field : IsAdicComplete (maximalIdeal κ) κ := by
  rw [maximalIdeal_eq_bot]
  infer_instance

/-- `id : κ → κ` is surjective. -/
instance fact_surjective_id : Fact (Function.Surjective (RingHom.id κ)) :=
  ⟨Function.surjective_id⟩

/-- A ring map out of a field is injective; in particular `π : κ → κ/m`. -/
theorem residue_injective : Function.Injective (residue κ) :=
  (residue κ).injective

/-- Base change along an injective ring map is injective on formal group laws. -/
theorem baseChange_obj_injective {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) {A A' : FGL R}
    (h : (FGL.baseChange φ).obj A = (FGL.baseChange φ).obj A') : A = A' := by
  obtain ⟨A, _⟩ := A
  obtain ⟨A', _⟩ := A'
  have h' := congrArg (fun G : FGL S ↦ G.toFormalGroup.toPowerSeries) h
  obtain rfl : A = A' := FormalGroup.ext <| MvPowerSeries.ext fun d ↦ hφ <| by
    exact congrArg (MvPowerSeries.coeff d) h'
  rfl

/-- `eqToHom` in `fgl(R)` is the power series `x`, with inverse `x`. -/
theorem eqToHom_hom_inv {R : Type*} [CommRing R] {A A' : FGL R} (h : A = A') :
    FormalGroup.Iso.hom (eqToHom h) = PowerSeries.X ∧
      FormalGroup.Iso.inv (eqToHom h) = PowerSeries.X := by
  subst h
  exact ⟨rfl, rfl⟩

end Fields

section Lurie

variable {κ : Type} [Field κ] (Γ₀ : FGL κ)

/-- Degenerate case (Lurie §3, `A = κ`, `ρ = id`): deformations of `Γ₀` to `κ` itself are
rigid; between two of them there is at most one morphism. -/
theorem deformationAlong_id_subsingleton (X Y : DeformationAlong Γ₀ (RingHom.id κ)) :
    Subsingleton (X ⟶ Y) := by
  refine ⟨fun f g ↦ StructuredArrow.hom_ext f g ?_⟩
  have h : (FGL.baseChange (RingHom.id κ)).map f.right =
      (FGL.baseChange (RingHom.id κ)).map g.right :=
    (cancel_epi X.hom).1 ((StructuredArrow.w f).trans (StructuredArrow.w g).symm)
  exact FormalGroup.Iso.ext (congrArg FormalGroup.Iso.hom h) (congrArg FormalGroup.Iso.inv h)

/-- Degenerate case (Lurie §3, `A = κ`, `ρ = id`): any two deformations of `Γ₀` to `κ` itself
are isomorphic, by `α'⁻¹`-twisted `α`; with `deformationAlong_id_subsingleton`,
`Def_{Γ₀}(κ, id)` is equivalent to the point. -/
theorem deformationAlong_id_nonempty (X Y : DeformationAlong Γ₀ (RingHom.id κ)) :
    Nonempty (X ⟶ Y) :=
  ⟨StructuredArrow.homMk (Groupoid.inv X.hom ≫ Y.hom : X.right ⟶ Y.right) (by
    change X.hom ≫ (Groupoid.inv X.hom ≫ Y.hom) = Y.hom
    rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp])⟩

end Lurie

section Rezk

variable {k : Type} [Field k] {Γ : FGL k} {B : Type} [CommRing B] [IsLocalRing B]
  [IsAdicComplete (maximalIdeal B) B]

/-- Characterisation (Rezk §4.1: a morphism `(G₁, i₁) → (G₂, i₂)` is defined only when
`i₁ = i₂`): there are no morphisms between deformations with different `i`. -/
theorem isEmpty_hom_of_i_ne (X Y : Def Γ B) (h : X.i ≠ Y.i) : IsEmpty (X ⟶ Y) :=
  ⟨fun (f : Def.StarIso X Y) ↦ h f.i_eq⟩

/-- Agreement (Rezk §4.1, primary form of the `⋆` condition): a morphism `f` of deformations
satisfies `π_* f = id` as a morphism `π^*G₁ = i^*Γ = π^*G₂` of `fgl(B/m)`. -/
theorem baseChange_residue_map (X Y : Def Γ B) (f : X ⟶ Y) :
    (FGL.baseChange (residue B)).map f.iso =
      eqToHom (X.reduction.symm.trans (f.i_eq ▸ Y.reduction)) := by
  obtain ⟨h1, h2⟩ := eqToHom_hom_inv (X.reduction.symm.trans (f.i_eq ▸ Y.reduction))
  exact FormalGroup.Iso.ext (f.map_residue.trans h1.symm)
    ((Groupoid.inv f).map_residue.trans h2.symm)

/-- Degenerate case (Rezk §4.3, `B = k`, `j = π`): in the fibre `Def_Γ(k)_π` there is at most
one morphism between two objects (a `⋆`-isomorphism over a field is `f(x) = x`). -/
theorem fiber_residue_subsingleton (X Y : Def.Fiber Γ k (residue k)) :
    Subsingleton (X ⟶ Y) := by
  refine ⟨fun f g ↦ InducedCategory.Hom.ext (Def.StarIso.ext (FormalGroup.Iso.ext ?_ ?_))⟩
  · exact PowerSeries.map_injective _ residue_injective
      (f.hom.map_residue.trans g.hom.map_residue.symm)
  · exact PowerSeries.map_injective _ residue_injective
      ((Groupoid.inv f.hom).map_residue.trans (Groupoid.inv g.hom).map_residue.symm)

/-- Degenerate case (Rezk §4.3, `B = k`, `j = π`): any two objects of `Def_Γ(k)_π` are
isomorphic; with `fiber_residue_subsingleton` the fibre is equivalent to the point (the only
deformation of `Γ` to `k` along `π` is `(Γ, π)`). -/
theorem fiber_residue_nonempty (X Y : Def.Fiber Γ k (residue k)) : Nonempty (X ⟶ Y) := by
  have hi : X.obj.i = Y.obj.i := X.property.trans Y.property.symm
  have hG : X.obj.G = Y.obj.G := baseChange_obj_injective _ residue_injective
    (X.obj.reduction.symm.trans (hi ▸ Y.obj.reduction))
  exact ⟨InducedCategory.homMk ⟨eqToHom hG, hi, (eqToHom_hom_inv hG).1 ▸ PowerSeries.map_X _⟩⟩

/-- Instance (Rezk §4.3, `B = k`, `j = π`): the fibre `Def_Γ(k)_π`, and so `Def Γ k`, has an
object, `(Γ, π)`; with `fiber_residue_subsingleton` and `fiber_residue_nonempty` the fibre is
equivalent to the point. -/
theorem nonempty_fiber_residue : Nonempty (Def.Fiber Γ k (residue k)) :=
  ⟨⟨⟨Γ, residue k, rfl⟩, rfl⟩⟩

end Rezk

namespace Prep

/-- The multiplicative formal group law `x + y + xy` over a commutative ring `R`. -/
def gm (R : Type*) [CommRing R] : FGL R := { toFormalGroup := 𝔾ₘ }

/-- Base change carries the multiplicative formal group law to the multiplicative one. -/
theorem baseChange_gm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (FGL.baseChange φ).obj (gm R) = gm S := by
  have h : ((FGL.baseChange φ).obj (gm R)).toFormalGroup = 𝔾ₘ := by
    change (𝔾ₘ : FormalGroup R).map φ = 𝔾ₘ
    ext1
    simp [MvPowerSeries.map_X]
  generalize (FGL.baseChange φ).obj (gm R) = A at h
  obtain ⟨A, _⟩ := A
  subst h
  rfl

/-- An isomorphism of formal group laws whose series is `x` is an equality. -/
theorem eq_of_hom_eq_X {R : Type*} [CommRing R] {A A' : FGL R} (e : A ⟶ A')
    (h : FormalGroup.Iso.hom e = PowerSeries.X) : A = A' := by
  have hm := FormalGroup.Iso.map_hom e
  rw [h, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
    A.toFormalGroup.zero_constantCoeff)] at hm
  have hX : (fun i : Fin 2 ↦
      (PowerSeries.X : PowerSeries R).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) =
      MvPowerSeries.X := by
    funext i
    have hi : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
      PowerSeries.HasSubst.X i
    exact PowerSeries.subst_X hi
  rw [hX, MvPowerSeries.subst_self] at hm
  obtain ⟨A, _⟩ := A
  obtain ⟨A', _⟩ := A'
  obtain rfl : A = A' := FormalGroup.ext hm
  rfl

/-- `𝔾ₘ` over a field of characteristic `p` has height `1`: `[p](x) = x ^ p`. -/
theorem gm_hasHeight (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    (gm k).toFormalGroup.HasHeight p 1 := by
  have : ExpChar (PowerSeries k) p :=
    expChar_of_injective_ringHom (f := PowerSeries.C (R := k)) PowerSeries.C_injective p
  have hp : (𝔾ₘ : FormalGroup k).nSeries p = PowerSeries.X ^ p := by
    rw [nSeries_gm, add_pow_expChar, one_pow, add_sub_cancel_left]
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · change PowerSeries.coeff m ((𝔾ₘ : FormalGroup k).nSeries p) = 0
    rw [hp, PowerSeries.coeff_X_pow, if_neg (by simp at hm; omega)]
  · change IsUnit (PowerSeries.coeff _ ((𝔾ₘ : FormalGroup k).nSeries p))
    rw [hp, PowerSeries.coeff_X_pow, pow_one, if_pos rfl]
    exact isUnit_one

/-- The ring map `i : 𝔽_p ≅ ℤ_p / p`. -/
def residueIso (p : ℕ) [Fact p.Prime] : ZMod p →+* ResidueField ℤ_[p] :=
  PadicInt.residueField.symm.toRingHom

/-- `p = 0` in the residue field of `ℤ_p`. -/
theorem residue_p (p : ℕ) [Fact p.Prime] : residue ℤ_[p] (p : ℤ_[p]) = 0 :=
  (residue_eq_zero_iff _).2 (by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl)

/-- `1 + p` is a unit of `ℤ_p`. -/
theorem isUnit_one_add_p (p : ℕ) [Fact p.Prime] : IsUnit (1 + (p : ℤ_[p])) :=
  isUnit_of_map_unit (residue ℤ_[p]) _ (by
    rw [map_add, map_one, residue_p, _root_.add_zero]; exact isUnit_one)

/-- The coordinate change `f(x) = (1 + p) x` has no constant term. -/
theorem scale_constantCoeff (p : ℕ) [Fact p.Prime] :
    (PowerSeries.C (1 + (p : ℤ_[p])) * PowerSeries.X).constantCoeff = 0 := by
  simp

/-- `f'(0) = 1 + p` is a unit. -/
theorem scale_isUnit (p : ℕ) [Fact p.Prime] :
    IsUnit (PowerSeries.coeff 1 (PowerSeries.C (1 + (p : ℤ_[p])) * PowerSeries.X)) := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
  exact isUnit_one_add_p p

/-- `f(x) = (1 + p) x ≡ x mod p`. -/
theorem scale_map_residue (p : ℕ) [Fact p.Prime] :
    PowerSeries.map (residue ℤ_[p]) (PowerSeries.C (1 + (p : ℤ_[p])) * PowerSeries.X) =
      PowerSeries.X := by
  rw [map_mul, PowerSeries.map_C, PowerSeries.map_X, map_add, map_one, residue_p, _root_.add_zero,
    map_one, one_mul]

/-- The transport of `𝔾ₘ` over `ℤ_p` along `f(x) = (1 + p) x`: `x + y + xy/(1 + p)`. -/
def gmScaled (p : ℕ) [Fact p.Prime] : FGL ℤ_[p] :=
  (gm ℤ_[p]).transport _ (scale_constantCoeff p) (scale_isUnit p)

/-- The object `(k, 𝔾ₘ)` of `FG p 1`, for a perfect field `k` of characteristic `p`. -/
def fgGmOf (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectField k] :
    FG.{0} p 1 where
  k := k
  Γ := gm k
  hasHeight := gm_hasHeight p k

/-- Witness (Rezk §2): the object `(𝔽₂, 𝔾ₘ)` of `FG` at `p = 2`, height `1`; a perfect field of
characteristic `2` with a formal group law of finite height `1`.
Catalogue: ht-def-the-category-fg-of-formal-groups-over-perfect-fields. -/
def fgGm_prepWitness : FG.{0} 2 1 := fgGmOf 2 (ZMod 2)

/-- The object `(𝔽₄, 𝔾ₘ)` of `FG` at `p = 2`, height `1`. -/
def fgGmFour : FG.{0} 2 1 := fgGmOf 2 (GaloisField 2 2)

/-- Witness (Rezk §2): the Frobenius `x ↦ x²` of `𝔽₄` with the identity `𝔾ₘ = Frob^*𝔾ₘ`, a
morphism `(𝔽₄, 𝔾ₘ) ⟶ (𝔽₄, 𝔾ₘ)` of `FG` whose ring map is not the identity.
Catalogue: ht-def-the-category-fg-of-formal-groups-over-perfect-fields. -/
def fgFrobenius_prepWitness : FG.Hom fgGmFour fgGmFour where
  ringHom := frobenius (GaloisField 2 2) 2
  iso := eqToHom (baseChange_gm (frobenius (GaloisField 2 2) 2)).symm

/-- Non-degeneracy of `fgFrobenius_prepWitness`: its ring map is not the identity of `𝔽₄`
(which has `4 > 2` elements, so some `x` has `x² ≠ x`).
Catalogue: ht-def-the-category-fg-of-formal-groups-over-perfect-fields. -/
theorem fgFrobenius_prepWitness_ringHom_ne_id :
    fgFrobenius_prepWitness.ringHom ≠ RingHom.id (GaloisField 2 2) := by
  intro h
  have hx : ∀ x : GaloisField 2 2, x ^ 2 = x := fun x ↦ by
    have := congrArg (· x) h
    change frobenius (GaloisField 2 2) 2 x = x at this
    rwa [frobenius_def] at this
  have hcard : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 two_ne_zero]; norm_num
  have hsurj : Function.Surjective fun b : Bool ↦ if b then (1 : GaloisField 2 2) else 0 := by
    intro x
    have hx0 : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, hx x, sub_self]
    rcases mul_eq_zero.1 hx0 with h0 | h1
    · exact ⟨false, by simp [h0]⟩
    · exact ⟨true, by simp [sub_eq_zero.1 h1]⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_bool] at hle
  omega

/-- The deformation `(𝔾ₘ, i)` of `(𝔽_p, 𝔾ₘ)` to `ℤ_p`. -/
def defGmOf (p : ℕ) [Fact p.Prime] : Def (gm (ZMod p)) ℤ_[p] where
  G := gm ℤ_[p]
  i := residueIso p
  reduction := (baseChange_gm _).trans (baseChange_gm _).symm

/-- The deformation `(x + y + xy/(1 + p), i)` of `(𝔽_p, 𝔾ₘ)` to `ℤ_p`. -/
def defGmScaledOf (p : ℕ) [Fact p.Prime] : Def (gm (ZMod p)) ℤ_[p] where
  G := gmScaled p
  i := residueIso p
  reduction := (defGmOf p).reduction.trans <| eq_of_hom_eq_X
    ((FGL.baseChange (residue ℤ_[p])).map
      ((gm ℤ_[p]).transportIso _ (scale_constantCoeff p) (scale_isUnit p)))
    (scale_map_residue p)

/-- The `⋆`-isomorphism `f(x) = (1 + p) x` from `(𝔾ₘ, i)` to `(x + y + xy/(1 + p), i)`. -/
def starIsoScOf (p : ℕ) [Fact p.Prime] : Def.StarIso (defGmOf p) (defGmScaledOf p) where
  iso := (gm ℤ_[p]).transportIso _ (scale_constantCoeff p) (scale_isUnit p)
  i_eq := rfl
  map_residue := scale_map_residue p

/-- Witness (Rezk §4.1–4.2): the deformation `(𝔾ₘ, i : 𝔽₂ ≅ ℤ₂/2)` of `(𝔽₂, 𝔾ₘ)` to the
complete local ring `ℤ₂`, which is not a field.
Catalogue: ht-def-deformation-category-of-a-formal-group. -/
def defGm_prepWitness : Def (gm (ZMod 2)) ℤ_[2] := defGmOf 2

/-- Witness (Rezk §4.1): the `⋆`-isomorphism `f(x) = 3x` over `ℤ₂` from the deformation
`(𝔾ₘ, i)` to the deformation `(x + y + xy/3, i)` of `(𝔽₂, 𝔾ₘ)`; `3 ≡ 1 mod 2`.
Catalogue: ht-def-morphism-of-deformations-star-isomorphism. -/
def starIsoSc_prepWitness : Def.StarIso (defGmOf 2) (defGmScaledOf 2) := starIsoScOf 2

/-- Non-degeneracy of `starIsoSc_prepWitness`: its series is `3x`, not `x`.
Catalogue: ht-def-morphism-of-deformations-star-isomorphism. -/
theorem starIsoSc_prepWitness_hom_ne_X :
    FormalGroup.Iso.hom starIsoSc_prepWitness.iso ≠ PowerSeries.X := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  change PowerSeries.coeff 1 (PowerSeries.C (1 + ((2 : ℕ) : ℤ_[2])) * PowerSeries.X) = _ at h1
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one] at h1
  norm_num at h1

end Prep

end FormalGroup.DeformationSanity

