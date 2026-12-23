import Canon.RepresentationTheory.GeometricLanglands.Hitchin.AbelianizedHecke
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fin.Embedding

open AlgebraicGeometry

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Hitchin.AbelianizedHecke

section Gm

variable (T : Type) [Fintype T] (P : Type) [CommGroup P]

/-- `Res_S : Π^T → Π^{T ⊔ ∞}`, `h ↦ (h, (∏ h)⁻¹)` (residue at `∞` the inverse product). -/
def gmRes : (T → P) →* (Option T → P) where
  toFun h s := Option.elim s (∏ t, h t)⁻¹ h
  map_one' := funext fun s => by cases s <;> simp
  map_mul' a b := funext fun s => by
    cases s <;> simp [Finset.prod_mul_distrib, mul_comm]

/-- `δ : (Π∨)^{T ⊔ ∞} → (Π∨)^T`, `χ ↦ (χ_t / χ_∞)_t`. -/
def gmCoboundary : (Option T → (P →* P)) →* (T → (P →* P)) where
  toFun χ t := χ (some t) * (χ none)⁻¹
  map_one' := funext fun _ => by simp
  map_mul' a b := funext fun t => by
    simp only [Pi.mul_apply, mul_inv]; exact mul_mul_mul_comm _ _ _ _

/-- The Poincaré pairing `(h, c)_P = (∏_t c_t(h_t))⁻¹`. -/
def gmPoincare : (T → P) →* (T → (P →* P)) →* P where
  toFun h :=
    { toFun c := (∏ t, c t (h t))⁻¹
      map_one' := by
        simp only [Pi.one_apply, MonoidHom.one_apply, Finset.prod_const_one, inv_one]
      map_mul' a b := by
        simp only [Pi.mul_apply, MonoidHom.mul_apply, Finset.prod_mul_distrib, mul_inv] }
  map_one' := MonoidHom.ext fun c => by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Pi.one_apply, map_one, Finset.prod_const_one,
      inv_one, MonoidHom.one_apply]
  map_mul' a b := MonoidHom.ext fun c => by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, map_mul, Finset.prod_mul_distrib,
      mul_inv, MonoidHom.mul_apply]

/-- The datum of BD §4.1 for `X = ℙ¹`, `S = T ⊔ {∞}`, coefficients `Π` (values in `Π`):
`H = Π^T`, `Res_S h = (h, (∏ h)⁻¹)`, `H_c = (Π∨)^T`, `δ χ = (χ_t / χ_∞)_t`,
`(h, c)_P = (∏_t c_t(h_t))⁻¹`; `H → Π^S → Π` is exact.
See more: beilinson-drinfeld-hitchin, (150)-(151), §4.1.4.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
def gmDatum : PoincareResidueDatum (Option T) P P (T → P) (T → (P →* P)) where
  res := gmRes T P
  coboundary := gmCoboundary T P
  poincare := gmPoincare T P
  poincare_coboundary h χ := by
    simp [gmPoincare, gmCoboundary, gmRes, Fintype.prod_option, Finset.prod_mul_distrib,
      map_prod, mul_comm]
  prod_res h := by simp [gmRes, Fintype.prod_option]
  exists_res π hπ := by
    rw [Fintype.prod_option] at hπ
    refine ⟨fun t => π (some t), funext fun s => ?_⟩
    cases s with
    | none => exact (eq_inv_of_mul_eq_one_left hπ).symm
    | some t => rfl
  coboundary_const ψ := funext fun _ => mul_inv_cancel ψ

variable {T P} {T' : Type} [Fintype T']

/-- `∏_{t'} c_{t'}((h ⊔ 1)_{t'}) = ∏_t c_{e t}(h_t)`. -/
theorem prod_extend (e : T ↪ T') (c : T' → (P →* P)) (h : T → P) :
    ∏ t', c t' (Function.extend e h 1 t') = ∏ t, c (e t) (h t) :=
  (Fintype.prod_of_injective e e.injective (fun t => c (e t) (h t))
    (fun t' => c t' (Function.extend e h 1 t'))
    (fun t' ht' => by rw [Function.extend_apply' _ _ _ ht', Pi.one_apply, map_one])
    fun t => by rw [e.injective.extend_apply]).symm

/-- The comparison of BD's data on `ℙ¹` for `S = T ⊔ ∞ ⊂ S' = T' ⊔ ∞` along `e : T ↪ T'`:
restriction of local systems (trivial monodromy at the new points), extension by zero of
compactly supported classes (forget the new points).
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
noncomputable def gmComparison (e : T ↪ T') : (gmDatum T P).Comparison (gmDatum T' P) where
  emb := e.optionMap
  extc := MonoidHom.mk' (fun c => c ∘ e) fun _ _ => rfl
  restr := Function.ExtendByOne.hom P e
  extc_coboundary _ := rfl
  res_restr h := by
    funext s
    cases s with
    | none =>
      show (∏ t', Function.extend e h 1 t')⁻¹ = Function.extend e.optionMap (gmRes T P h) 1 none
      rw [show (none : Option T') = e.optionMap none from rfl, e.optionMap.injective.extend_apply]
      show (∏ t', Function.extend e h 1 t')⁻¹ = (∏ t, h t)⁻¹
      rw [← Fintype.prod_of_injective e e.injective h (Function.extend e h 1)
        (fun t' ht' => by rw [Function.extend_apply' _ _ _ ht', Pi.one_apply])
        fun t => by rw [e.injective.extend_apply]]
    | some t' =>
      show Function.extend e h 1 t' = Function.extend e.optionMap (gmRes T P h) 1 (some t')
      by_cases ht : ∃ t, e t = t'
      · obtain ⟨t, rfl⟩ := ht
        rw [e.injective.extend_apply,
          show some (e t) = e.optionMap (some t) from rfl, e.optionMap.injective.extend_apply]
        rfl
      · have hs : ¬∃ s, e.optionMap s = some t' := by
          rintro ⟨s, hs⟩
          cases s with
          | none => exact Option.some_ne_none t' (show none = some t' from hs).symm
          | some t =>
            exact ht ⟨t, Option.some.inj (show some (e t) = some t' from hs)⟩
        rw [Function.extend_apply' _ _ _ ht, Function.extend_apply' _ _ _ hs]
        rfl
  poincare_restr h c := by
    show (∏ t', c t' (Function.extend e h 1 t'))⁻¹ = (∏ t, c (e t) (h t))⁻¹
    rw [prod_extend]

end Gm

/-- `μ₃`. -/
abbrev μ₃ := Multiplicative (ZMod 3)

/-- The comparison of BD's data on `ℙ¹` with `Π = μ₃` for `S = {0, ∞} ⊂ S' = {0, 1, ∞}`:
`H¹(𝔾_m, μ₃) = μ₃ → H¹(ℙ¹ ∖ {0, 1, ∞}, μ₃) = μ₃²`, `h ↦ (h, 1)`, and
`H¹_c(ℙ¹ ∖ {0, 1, ∞}, μ₃∨) = (μ₃∨)² → H¹_c(𝔾_m, μ₃∨) = μ₃∨`, `(c₀, c₁) ↦ c₀`.
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
noncomputable def twoToThreePoints : (gmDatum (Fin 1) μ₃).Comparison (gmDatum (Fin 2) μ₃) :=
  gmComparison Fin.castSuccEmb

/-- Non-triviality: the restriction `H¹(𝔾_m, μ₃) → H¹(ℙ¹ ∖ {0, 1, ∞}, μ₃)` of
`twoToThreePoints` is not the trivial map. -/
theorem twoToThreePoints_restr_ne_one : twoToThreePoints.restr ≠ 1 := by
  intro h
  have h' := congrFun (DFunLike.congr_fun h fun _ => Multiplicative.ofAdd 1) 0
  rw [MonoidHom.one_apply, Pi.one_apply] at h'
  change Function.extend Fin.castSuccEmb (fun _ => Multiplicative.ofAdd (1 : ZMod 3)) 1
    (Fin.castSuccEmb (0 : Fin 1)) = 1 at h'
  rw [Fin.castSuccEmb.injective.extend_apply] at h'
  exact absurd h' (by decide)

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Hitchin.AbelianizedHecke
