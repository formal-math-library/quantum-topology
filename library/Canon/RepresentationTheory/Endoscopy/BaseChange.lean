import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Canon.RepresentationTheory.Endoscopy.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Basic

universe u v

open scoped TensorProduct

noncomputable section

section Groups

variable (F : Type*) [Field F] [NumberField F] (c : F ≃ₐ[ℚ] F) {s : ℕ} (n : Fin s → ℕ)

/-- `G_n⃗(φ) : G_n⃗(S) →* G_n⃗(S')`, `(λ, g) ↦ (φ λ, (φ ⊗ id_F) g)`, for `φ : S →ₐ[ℚ] S'`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-twisted-group-for-base-change-arthur-clozel. -/
def quasiSplitUnitarySimilitudeMap {S S' : Type*} [CommRing S] [Algebra ℚ S] [CommRing S']
    [Algebra ℚ S'] (φ : S →ₐ[ℚ] S') :
    quasiSplitUnitarySimilitude F c n S →* quasiSplitUnitarySimilitude F c n S' :=
  have hc : ∀ t, Algebra.TensorProduct.map φ (AlgHom.id ℚ F)
      (Algebra.TensorProduct.map (AlgHom.id ℚ S) c.toAlgHom t) = Algebra.TensorProduct.map
        (AlgHom.id ℚ S') c.toAlgHom (Algebra.TensorProduct.map φ (AlgHom.id ℚ F) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  have mem : ∀ x : quasiSplitUnitarySimilitude F c n S,
      (Units.map (MonoidHomClass.toMonoidHom φ) x.1.1, fun i => Units.map
        (MonoidHomClass.toMonoidHom
          ((Algebra.TensorProduct.map φ (AlgHom.id ℚ F)).mapMatrix (m := Fin (n i)))) (x.1.2 i)) ∈
          quasiSplitUnitarySimilitude F c n S' := by
    intro x i
    have hΦ' : ∀ a b, Algebra.TensorProduct.map φ (AlgHom.id ℚ F)
        (Matrix.alternatingAntidiagonal (n i) (S ⊗[ℚ] F) a b) =
          Matrix.alternatingAntidiagonal (n i) (S' ⊗[ℚ] F) a b := fun a b => by
      simp only [Matrix.alternatingAntidiagonal]
      split_ifs <;> simp only [map_pow, map_neg, map_one, map_zero]
    have hΦ : (Algebra.TensorProduct.map φ (AlgHom.id ℚ F)).mapMatrix
        (Matrix.alternatingAntidiagonal (n i) _) = Matrix.alternatingAntidiagonal (n i) _ := by
      ext a b
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply]
      exact hΦ' a b
    have htc : ∀ M, (Algebra.TensorProduct.map φ (AlgHom.id ℚ F)).mapMatrix
        (Matrix.tensorConj c S (n i) M.transpose) = Matrix.tensorConj c S' (n i)
          ((Algebra.TensorProduct.map φ (AlgHom.id ℚ F)).mapMatrix M).transpose := fun M => by
      ext a b
      simp only [Matrix.tensorConj, AlgHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.transpose_apply]
      exact hc _
    have hsm : ∀ r, (Algebra.TensorProduct.map φ (AlgHom.id ℚ F)).mapMatrix
        (algebraMap S (S ⊗[ℚ] F) r • Matrix.alternatingAntidiagonal (n i) _) =
          algebraMap S' (S' ⊗[ℚ] F) (φ r) • Matrix.alternatingAntidiagonal (n i) _ := fun r => by
      ext a b
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
      have hal : Algebra.TensorProduct.map φ (AlgHom.id ℚ F) (algebraMap S (S ⊗[ℚ] F) r) =
          algebraMap S' (S' ⊗[ℚ] F) (φ r) := by
        simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
      rw [hal, hΦ' a b]
    have h := congrArg (Algebra.TensorProduct.map φ (AlgHom.id ℚ F)).mapMatrix (x.2 i)
    rw [map_mul, map_mul, hΦ, htc, hsm] at h
    dsimp only at h ⊢
    simp only [Units.coe_map, MonoidHom.coe_coe]
    exact h
  MonoidHom.mk' (fun x => ⟨_, mem x⟩) fun x y => Subtype.ext <| Prod.ext (Units.ext (by
      show φ ((x.1.1 : S) * y.1.1) = φ x.1.1 * φ y.1.1
      exact map_mul φ _ _)) <| funext fun i => Units.ext (by
    show (Algebra.TensorProduct.map φ (AlgHom.id ℚ F)).mapMatrix ((x.1.2 i).1 * (y.1.2 i).1) =
      (Algebra.TensorProduct.map φ (AlgHom.id ℚ F)).mapMatrix (x.1.2 i).1 *
        (Algebra.TensorProduct.map φ (AlgHom.id ℚ F)).mapMatrix (y.1.2 i).1
    exact map_mul _ _ _)

/-- `Aut_ℚ(S)` acting on `G_n⃗(S)` by functoriality (`quasiSplitUnitarySimilitudeMap`).
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-twisted-group-for-base-change-arthur-clozel. -/
def quasiSplitUnitarySimilitudeAut (S : Type*) [CommRing S] [Algebra ℚ S] :
    (S ≃ₐ[ℚ] S) →* MulAut (quasiSplitUnitarySimilitude F c n S) :=
  have h1 : ∀ t : S ⊗[ℚ] F,
      Algebra.TensorProduct.map (1 : S ≃ₐ[ℚ] S).toAlgHom (AlgHom.id ℚ F) t = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
        AlgEquiv.one_apply, AlgHom.coe_id, id_eq]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  have h2 : ∀ (e e' : S ≃ₐ[ℚ] S) (t : S ⊗[ℚ] F),
      Algebra.TensorProduct.map (e * e').toAlgHom (AlgHom.id ℚ F) t =
        Algebra.TensorProduct.map e.toAlgHom (AlgHom.id ℚ F)
          (Algebra.TensorProduct.map e'.toAlgHom (AlgHom.id ℚ F) t) := fun e e' t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
        AlgEquiv.mul_apply, AlgHom.coe_id, id_eq]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  have m1 : ∀ x, quasiSplitUnitarySimilitudeMap F c n (1 : S ≃ₐ[ℚ] S).toAlgHom x = x := fun x =>
    Subtype.ext <| Prod.ext (Units.ext (by show (1 : S ≃ₐ[ℚ] S) (x.1.1 : S) = x.1.1; rfl)) <|
      funext fun i => Units.ext <| Matrix.ext fun a b => by
        show Algebra.TensorProduct.map (1 : S ≃ₐ[ℚ] S).toAlgHom (AlgHom.id ℚ F)
          ((x.1.2 i).1 a b) = (x.1.2 i).1 a b
        exact h1 _
  have m2 : ∀ (e e' : S ≃ₐ[ℚ] S) (x : quasiSplitUnitarySimilitude F c n S),
      quasiSplitUnitarySimilitudeMap F c n (e * e').toAlgHom x =
      quasiSplitUnitarySimilitudeMap F c n e.toAlgHom
        (quasiSplitUnitarySimilitudeMap F c n e'.toAlgHom x) := fun e e' x =>
    Subtype.ext <| Prod.ext (Units.ext (by show (e * e') (x.1.1 : S) = e (e' x.1.1); rfl)) <|
      funext fun i => Units.ext <| Matrix.ext fun a b => by
        show Algebra.TensorProduct.map (e * e').toAlgHom (AlgHom.id ℚ F) ((x.1.2 i).1 a b) =
          Algebra.TensorProduct.map e.toAlgHom (AlgHom.id ℚ F)
            (Algebra.TensorProduct.map e'.toAlgHom (AlgHom.id ℚ F) ((x.1.2 i).1 a b))
        exact h2 e e' _
  { toFun := fun e =>
      { toFun := quasiSplitUnitarySimilitudeMap F c n e.toAlgHom
        invFun := quasiSplitUnitarySimilitudeMap F c n e⁻¹.toAlgHom
        left_inv := fun x => by rw [← m2, inv_mul_cancel, m1]
        right_inv := fun x => by rw [← m2, mul_inv_cancel, m1]
        map_mul' := map_mul _ }
    map_one' := MulEquiv.ext m1
    map_mul' := fun e e' => MulEquiv.ext (m2 e e') }

variable (K R : Type*) [CommRing K] [Algebra ℚ K] [CommRing R] [Algebra ℚ R]

/-- `𝔾_n⃗ = Res_{K/ℚ}(G_n⃗ ×_ℚ K)`: `𝔾_n⃗(R) = G_n⃗(R ⊗_ℚ K)`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-base-change-restriction-of-scalars-of-a-general-linear-group. -/
def baseChangeUnitarySimilitude :
    Subgroup ((R ⊗[ℚ] K)ˣ × ∀ i, (Matrix (Fin (n i)) (Fin (n i)) ((R ⊗[ℚ] K) ⊗[ℚ] F))ˣ) :=
  quasiSplitUnitarySimilitude F c n (R ⊗[ℚ] K)

/-- `Gal(K/ℚ) = Aut_ℚ(K)` acting on `𝔾_n⃗(R) = G_n⃗(R ⊗_ℚ K)` through the factor `K`; for `K`
quadratic, `c` acts as `θ(λ, g) = (λ^c, λ^c g^♯)` on `Res GL_1 × Res GL_n⃗`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-twisted-group-for-base-change-arthur-clozel. -/
def baseChangeGaloisAction :
    (K ≃ₐ[ℚ] K) →* MulAut (baseChangeUnitarySimilitude F c n K R) :=
  (quasiSplitUnitarySimilitudeAut F c n (R ⊗[ℚ] K)).comp
    { toFun := fun σ => Algebra.TensorProduct.congr AlgEquiv.refl σ
      map_one' := AlgEquiv.ext fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul a b => simp only [Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom,
            Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
            AlgEquiv.one_apply]
        | add t t' ht ht' => simp only [map_add, ht, ht']
      map_mul' := fun σ τ => AlgEquiv.ext fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul a b => simp only [Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom,
            Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
            AlgEquiv.mul_apply]
        | add t t' ht ht' => simp only [map_add, ht, ht'] }

/-- `𝔾_n⃗^+(R) ≅ 𝔾_n⃗(R) ⋊ Gal(K/ℚ)`, `c ↦ θ`; `𝔾_n⃗θ` is `SemidirectProduct.twistedCoset c`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-twisted-group-for-base-change-arthur-clozel. -/
abbrev BaseChangeTwistedGroup : Type _ :=
  baseChangeUnitarySimilitude F c n K R ⋊[baseChangeGaloisAction F c n K R] (K ≃ₐ[ℚ] K)

end Groups

namespace SemidirectProduct

variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}

/-- The coset `Nθ = {x | x.right = θ}` of `N ⋊ G` (`𝔾_n⃗θ` for `N = 𝔾_n⃗`, `θ = c`).
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-twisted-group-for-base-change-arthur-clozel. -/
def twistedCoset (θ : G) : Set (N ⋊[φ] G) := {x | x.right = θ}

/-- `fθ` on `Nθ`, the right translate of `f` by `θ`: `fθ(y) = f(yθ⁻¹)`, so `fθ(gθ) = f(g)`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-def-the-function-f-on-the-twisted-coset. -/
def thetaTranslate {Ω : Type*} (f : N → Ω) (θ : G) (y : twistedCoset (φ := φ) θ) : Ω :=
  f (y.1 * inr θ⁻¹).left

end SemidirectProduct

section Dual

variable {W : Type u} [Group W] {A : Type v} [Group A] (q : W →* A) {Ghat Hhat : Type v}
  [Group Ghat] [Group Hhat]

/-- The L-action on `Ĝ^A`, dual of `Res_{K/ℚ}(G ×_ℚ K)` (`A = Gal(K/ℚ)`, `q : W → A`):
`(σ f)(τ) = ρ(σ)(f(q(σ)⁻¹ τ))`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-base-change-restriction-of-scalars-of-a-general-linear-group. -/
def restrictScalarsDualAction (ρ : W →* MulAut Ghat) : W →* MulAut (A → Ghat) where
  toFun σ :=
    { toFun := fun f τ => ρ σ (f ((q σ)⁻¹ * τ))
      invFun := fun f τ => (ρ σ)⁻¹ (f (q σ * τ))
      left_inv := fun f => funext fun τ => by
        simp only [inv_mul_cancel_left, MulAut.inv_apply, MulEquiv.symm_apply_apply]
      right_inv := fun f => funext fun τ => by
        simp only [mul_inv_cancel_left, MulAut.inv_apply, MulEquiv.apply_symm_apply]
      map_mul' := fun f g => funext fun τ => by simp only [Pi.mul_apply, map_mul] }
  map_one' := MulEquiv.ext fun f => funext fun τ => by
    simp only [map_one, inv_one, one_mul, MulAut.one_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  map_mul' σ σ' := MulEquiv.ext fun f => funext fun τ => by
    simp only [map_mul, mul_inv_rev, mul_assoc, MulAut.mul_apply, MulAut.inv_apply,
      MulEquiv.coe_mk, Equiv.coe_fn_mk]

variable [TopologicalSpace W] [TopologicalSpace Ghat] [TopologicalSpace Hhat]

/-- `BC : ᴸG → ᴸ𝔾`, `(g, w) ↦ ((g)_{τ ∈ A}, w)`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-base-change-restriction-of-scalars-of-a-general-linear-group. -/
def LMorphism.baseChange (ρ : W →* MulAut Ghat) :
    LMorphism ρ (restrictScalarsDualAction q ρ) (Pi.constMonoidHom A Ghat) where
  toHom := SemidirectProduct.map (Pi.constMonoidHom A Ghat) (MonoidHom.id W) fun _ =>
    MonoidHom.ext fun _ => rfl
  right_toHom _ := rfl
  toHom_inl _ := rfl
  continuous_toHom := (continuous_pi fun _ => continuous_fst).prodMk continuous_snd

/-- `ζ̃ : ᴸ𝔾_H → ᴸ𝔾_G` from `η̃`: `η` coordinatewise on `Ĥ^A`, `w ↦ BC(η̃(w))`; the unique
L-morphism over `η^A` making (5.3.1) commute.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-base-change-restriction-of-scalars-of-a-general-linear-group. -/
def LMorphism.restrictScalars {ρH : W →* MulAut Hhat} {ρG : W →* MulAut Ghat}
    {η : Hhat →* Ghat} (η' : LMorphism ρH ρG η) :
    LMorphism (restrictScalarsDualAction q ρH) (restrictScalarsDualAction q ρG) (η.compLeft A) where
  toHom := SemidirectProduct.lift (SemidirectProduct.inl.comp (η.compLeft A))
    ((LMorphism.baseChange q ρG).toHom.comp (η'.toHom.comp SemidirectProduct.inr)) fun w => by
      obtain ⟨a, hw⟩ : ∃ a, η'.toHom (SemidirectProduct.inr w) = ⟨a, w⟩ :=
        ⟨_, SemidirectProduct.ext rfl (η'.right_toHom _)⟩
      have key : ∀ h, η (ρH w h) = a * ρG w (η h) * a⁻¹ := fun h => by
        simpa only [η'.toHom_inl, SemidirectProduct.left_inl, map_inv, map_mul, hw,
          SemidirectProduct.mk_eq_inl_mul_inr, mul_inv_rev, SemidirectProduct.mul_left,
          SemidirectProduct.right_inl, map_one, SemidirectProduct.left_inr, MulAut.one_apply,
          mul_one, SemidirectProduct.mul_right, SemidirectProduct.right_inr, one_mul,
          SemidirectProduct.inv_left, inv_one, MulAut.inv_apply, SemidirectProduct.inv_right,
          MulEquiv.apply_symm_apply] using congrArg SemidirectProduct.left
          (congrArg η'.toHom (SemidirectProduct.inl_aut (φ := ρH) w h))
      refine MonoidHom.ext fun f => ?_
      show SemidirectProduct.inl (η.compLeft A (restrictScalarsDualAction q ρH w f)) =
        (LMorphism.baseChange q ρG).toHom (η'.toHom (SemidirectProduct.inr w)) *
          SemidirectProduct.inl (η.compLeft A f) *
            ((LMorphism.baseChange q ρG).toHom (η'.toHom (SemidirectProduct.inr w)))⁻¹
      rw [hw]
      refine SemidirectProduct.ext (funext fun τ => ?_) ?_
      · show η (ρH w (f ((q w)⁻¹ * τ))) =
          a * ρG w (η (f ((q w)⁻¹ * τ))) * ρG (w * 1) (ρG w⁻¹ a⁻¹)
        have hinv : ρG w (ρG w⁻¹ a⁻¹) = a⁻¹ := by
          rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        rw [key, mul_one, hinv]
      · show (1 : W) = w * 1 * w⁻¹
        rw [mul_one, mul_inv_cancel]
  right_toHom x := by
    simp only [SemidirectProduct.lift, MonoidHom.coe_comp, Function.comp_apply,
      LMorphism.baseChange, MonoidHom.coe_mk, OneHom.coe_mk, SemidirectProduct.mul_right,
      SemidirectProduct.right_inl, SemidirectProduct.map_right, η'.right_toHom,
      SemidirectProduct.right_inr, MonoidHom.id_apply, one_mul]
  toHom_inl _ := by simp only [SemidirectProduct.lift_inl, MonoidHom.coe_comp, Function.comp_apply]
  continuous_toHom := by
    have key : ∀ h w, η h * (η'.toHom (SemidirectProduct.inr w)).left =
        (η'.toHom ⟨h, w⟩).left := fun h w => by
      rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul, η'.toHom_inl, SemidirectProduct.mul_left,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply]
    refine Continuous.prodMk (continuous_pi fun τ => ?_) ?_
    · refine ((continuous_fst.comp η'.continuous_toHom).comp
        (((continuous_apply τ).comp continuous_fst).prodMk continuous_snd)).congr fun x => ?_
      refine (key (x.1 τ) x.2).symm.trans ?_
      simp only [SemidirectProduct.lift, MonoidHom.coe_comp, Function.comp_apply,
        LMorphism.baseChange, MonoidHom.coe_mk, OneHom.coe_mk, SemidirectProduct.mul_left,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply,
        SemidirectProduct.map_left, Pi.mul_apply]
      rfl
    · refine continuous_snd.congr fun x => ?_
      simp only [SemidirectProduct.lift, MonoidHom.coe_comp, Function.comp_apply,
        LMorphism.baseChange, MonoidHom.coe_mk, OneHom.coe_mk, SemidirectProduct.mul_right,
        SemidirectProduct.right_inl, SemidirectProduct.map_right, η'.right_toHom,
        SemidirectProduct.right_inr, MonoidHom.id_apply, one_mul]

end Dual

/-- `BC*` at a place split in `K`: `𝔾(ℚ_v) = G × G`, `θ` the swap, `BC*(f)(x) = ∫_G f(y, y⁻¹x) dy`
(`vol K = 1`), a sum over `G/K`; on `f₁ ⊗ f₂` it is `f₁ * f₂`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-base-change-transfer-of-hecke-functions. -/
def Subgroup.splitBaseChangeTransfer {G : Type*} [Group G] (K : Subgroup G) {Ω : Type*}
    [AddCommMonoid Ω] (f : G × G → Ω) (x : G) : Ω :=
  ∑ᶠ y : G ⧸ K, f (y.out, y.out⁻¹ * x)

section Archimedean

variable {G R : Type*}

/-- `φ` is a pseudo-coefficient of `π ∈ temp` (the tempered irreducibles; `π` discrete series in
the source): compactly supported, `tr π'(φ) = δ_{π π'}` for `π'` in `temp`, `tr` the trace pairing.
See more: caraiani-scholze-generic-part, p. 74, prose.
Catalogue: nt-con-euler-poincar-function. -/
def IsPseudoCoefficient [TopologicalSpace G] [DecidableEq R] (tr : R → (G → ℂ) →ₗ[ℂ] ℂ)
    (temp : Set R) (π : R) (φ : G → ℂ) : Prop :=
  π ∈ temp ∧ HasCompactSupport φ ∧ ∀ π' ∈ temp, tr π' φ = if π' = π then 1 else 0

/-- `φ_ϕ = |Π(ϕ)|⁻¹ Σ_{π ∈ Π(ϕ)} φ_π` (for `Π(ϕ) = Π_disc(ξ^∨)`: the Euler–Poincaré `φ_{G,ξ}`).
See more: caraiani-scholze-generic-part, p. 74, prose.
Catalogue: nt-con-euler-poincar-function. -/
def eulerPoincareFunction (packet : Finset R) (φ : R → G → ℂ) : G → ℂ :=
  (packet.card : ℂ)⁻¹ • ∑ π ∈ packet, φ π

/-- [Shi11, (6.7)] is the
source's reference (p. 75) for `f_∞^{n⃗}` on `𝔾_n⃗`, not for `φ_∞^{n⃗}`.
See more: caraiani-scholze-generic-part, p. 74, prose.
Catalogue: nt-con-the-archimedean-test-function-n. -/
def archimedeanTestFunction {P P' : Type*} [DecidableEq P'] (Φ : Finset P) (η : P → P') (ϕ₁ : P')
    (coeff : P → ℂ) (packet : P → Finset R) (φ : R → G → ℂ) : G → ℂ :=
  ∑ ϕ ∈ Φ.filter (fun ϕ => η ϕ = ϕ₁), coeff ϕ • eulerPoincareFunction (packet ϕ) φ

/-- `Ξ = ξ ⊠ ξ`, a representation of `𝔾_ℂ = G_ℂ × G_ℂ`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-labesse-s-twisted-lefschetz-function. -/
def Representation.externalTensorSquare {V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ξ : Representation ℂ G V) : Representation ℂ (G × G) (V ⊗[ℂ] V) :=
  Representation.tprod (ξ.comp (MonoidHom.fst G G)) (ξ.comp (MonoidHom.snd G G))

/-- `Σ_{i ≤ d} (-1)^i tr(A_i | H^i)`, e.g. `H^i = H^i(𝔤, K; π ⊗ Ξ)` with `A_i` induced by `θ`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-labesse-s-twisted-lefschetz-function. -/
def twistedLefschetzNumber (d : ℕ) (H : ℕ → Type*) [∀ i, AddCommGroup (H i)]
    [∀ i, Module ℂ (H i)] (A : ∀ i, Module.End ℂ (H i)) : ℂ :=
  ∑ i ∈ Finset.range (d + 1), (-1) ^ i * LinearMap.trace ℂ (H i) (A i)

/-- `f` is a Lefschetz function `f_{𝔾,Ξ}` [Lab91]: compactly supported, with twisted trace
`tr(π(f) A_π)` the twisted Lefschetz number of `H^•(π ⊗ Ξ)` for each `θ`-stable `π ∈ stable`.
See more: caraiani-scholze-generic-part, p. 75, prose.
Catalogue: nt-con-labesse-s-twisted-lefschetz-function. -/
def IsTwistedLefschetzFunction [TopologicalSpace G] (twTr : R → (G → ℂ) →ₗ[ℂ] ℂ)
    (stable : Set R) (d : ℕ) (H : R → ℕ → Type*) [∀ π i, AddCommGroup (H π i)]
    [∀ π i, Module ℂ (H π i)] (A : ∀ π i, Module.End ℂ (H π i)) (f : G → ℂ) : Prop :=
  HasCompactSupport f ∧ ∀ π ∈ stable, twTr π f = twistedLefschetzNumber d (H π) (A π)

end Archimedean

end
