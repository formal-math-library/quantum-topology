import Canon.AlgebraicGeometry.AffineGrassmannian.DeterminantLine
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

noncomputable section

open CategoryTheory MonoidalCategory

namespace RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.DeterminantLine

open AlgebraicGeometry.BeilinsonDrinfeldGrassmannian

/-- The coordinate ring `ℚ[t]` of the curve `X = 𝔸¹_ℚ`. -/
abbrev RX : Type := Polynomial ℚ

/-- The coordinate ring `ℚ[t] ⊗ ℚ[t]` of `X²`. -/
abbrev RXX : Type := TensorProduct ℚ RX RX

/-- The equation `t ⊗ 1 - 1 ⊗ t` of the diagonal `Δ ⊆ X²`. -/
def diagEq : RXX := Polynomial.X ⊗ₜ 1 - 1 ⊗ₜ Polynomial.X

/-- The coordinate ring of the open complement `X² - Δ`. -/
abbrev ROff : Type := Localization.Away diagEq

/-- The point `(1, 0)` of `X²`, off the diagonal: `t ⊗ 1 ↦ 1`, `1 ⊗ t ↦ 0`. -/
def evalOneZero : RXX →ₐ[ℚ] ℚ :=
  Algebra.TensorProduct.lift (Polynomial.aeval (1 : ℚ)) (Polynomial.aeval (0 : ℚ))
    fun _ _ => Commute.all _ _

/-- `X² - Δ` is non-empty: its coordinate ring maps to `ℚ` (at the point `(1, 0)`). -/
instance : Nontrivial ROff := by
  have hu : IsUnit (evalOneZero diagEq) := by
    simp [evalOneZero, diagEq, Algebra.TensorProduct.lift_tmul]
  let g : ROff →+* ℚ := IsLocalization.Away.lift diagEq (g := evalOneZero.toRingHom) hu
  exact g.domain_nontrivial

/-- `Δ^*`: restriction of modules on `X²` to the diagonal, base change along
`t ⊗ 1, 1 ⊗ t ↦ t`. -/
abbrev diagPull : ModuleCat.{0} RXX ⥤ ModuleCat.{0} RX :=
  ModuleCat.extendScalars (Algebra.TensorProduct.lmul' ℚ (S := RX)).toRingHom

/-- `j^*`: restriction of modules on `X²` to the open `X² - Δ`. -/
abbrev offPull : ModuleCat.{0} RXX ⥤ ModuleCat.{0} ROff :=
  ModuleCat.extendScalars (algebraMap RXX ROff)

/-- The first projection `p₁^*` from `X` to `X²`. -/
abbrev pr₁Pull : ModuleCat.{0} RX ⥤ ModuleCat.{0} RXX :=
  ModuleCat.extendScalars (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
    (A := RX) (B := RX)).toRingHom

/-- The second projection `p₂^*` from `X` to `X²`. -/
abbrev pr₂Pull : ModuleCat.{0} RX ⥤ ModuleCat.{0} RXX :=
  ModuleCat.extendScalars (Algebra.TensorProduct.includeRight (R := ℚ) (A := RX)
    (B := RX)).toRingHom

/-- `L ↦ c^*(L ⊠ L)|_{X²-Δ}`, with `L ⊠ L = p₁^* L ⊗ p₂^* L` (for `G = 1`, `c = id`). -/
abbrev boxSqPull : ModuleCat.{0} RX ⥤ ModuleCat.{0} ROff :=
  (pr₁Pull ⊗ pr₂Pull) ⋙ offPull

/-- The unit `t ⊗ 1 - 1 ⊗ t` of the coordinate ring of `X² - Δ`. -/
def diagEqUnit : ROffˣ := (IsLocalization.Away.algebraMap_isUnit (S := ROff) diagEq).unit

/-- Multiplication by a unit `u` of `ℚ[t] ⊗ ℚ[t][(t ⊗ 1 - 1 ⊗ t)⁻¹]`, an automorphism of a line
bundle on `X² - Δ`. -/
def unitSmulIso (M : ModuleCat.{0} ROff) (u : ROffˣ) : M ≅ M :=
  (LinearEquiv.smulOfUnit (M := M) u).toModuleIso

/-- The factorization line bundle on `X = 𝔸¹_ℚ` with `L_X = O_X`, `L_{X²} = O_{X²}`, the
canonical `Δ^* O_{X²} ≅ O_X`, and the factorization isomorphism
`O_{X²}|_{X²-Δ} ≅ (O_X ⊠ O_X)|_{X²-Δ}` twisted by the unit `(t ⊗ 1 - 1 ⊗ t)^k` of `X² - Δ`. For
`k ≠ 0` the twist is not a rescaling by a constant, so the datum is not isomorphic to the trivial
one (`k = 0`).
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose. -/
def twistedFactorizationLine (k : ℤ) : FactorizationLineBundle diagPull offPull boxSqPull where
  lineX := 𝟙_ (ModuleCat.{0} RX)
  lineXX := 𝟙_ (ModuleCat.{0} RXX)
  diagIso := (Functor.Monoidal.εIso diagPull).symm
  offDiagIso := unitSmulIso _ (diagEqUnit ^ k) ≪≫
    offPull.mapIso ((λ_ (𝟙_ (ModuleCat.{0} RXX))).symm ≪≫
      (Functor.Monoidal.εIso pr₁Pull ⊗ᵢ Functor.Monoidal.εIso pr₂Pull))

/-- The translation `t ↦ t + 1` of `X = 𝔸¹_ℚ` on its coordinate ring. -/
def transX : RX →ₐ[ℚ] RX := Polynomial.aeval (Polynomial.X + 1)

/-- The translation `(t₁, t₂) ↦ (t₁ + 1, t₂ + 1)` of `X²` on its coordinate ring. -/
def transXX : RXX →ₐ[ℚ] RXX := Algebra.TensorProduct.map transX transX

/-- The translation of `X²` preserves the diagonal: it fixes `t ⊗ 1 - 1 ⊗ t`. -/
lemma transXX_diagEq : transXX diagEq = diagEq := by
  simp [transXX, transX, diagEq, Algebra.TensorProduct.map_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add]

/-- The translation of `X² - Δ` on its coordinate ring. -/
def transOff : ROff →+* ROff :=
  IsLocalization.Away.lift diagEq (g := (algebraMap RXX ROff).comp transXX.toRingHom)
    (by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, transXX_diagEq]
      exact IsLocalization.Away.algebraMap_isUnit diagEq)

/-- For a commutative square of rings `g ∘ f = k ∘ h`, the canonical isomorphism
`g_* f_* ≅ k_* h_*` of extensions of scalars. -/
def extendScalarsSquare {R₁ R₂ R₃ R₄ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [CommRing R₄] {f : R₁ →+* R₂} {g : R₂ →+* R₄} {h : R₁ →+* R₃} {k : R₃ →+* R₄}
    (e : g.comp f = k.comp h) :
    ModuleCat.extendScalars.{0} f ⋙ ModuleCat.extendScalars.{0} g ≅
      ModuleCat.extendScalars.{0} h ⋙ ModuleCat.extendScalars.{0} k :=
  (ModuleCat.extendScalarsComp f g).symm ≪≫ eqToIso (by rw [e]) ≪≫
    ModuleCat.extendScalarsComp h k

/-- The translation commutes with the diagonal `Δ : X → X²`. -/
lemma trans_lmul' :
    transX.toRingHom.comp (Algebra.TensorProduct.lmul' ℚ (S := RX)).toRingHom =
      (Algebra.TensorProduct.lmul' ℚ (S := RX)).toRingHom.comp transXX.toRingHom := by
  have h : transX.comp (Algebra.TensorProduct.lmul' ℚ (S := RX)) =
      (Algebra.TensorProduct.lmul' ℚ (S := RX)).comp transXX :=
    Algebra.TensorProduct.ext' fun a b => by
      simp [transXX, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
  exact congrArg AlgHom.toRingHom h

/-- The translation commutes with the first projection `p₁ : X² → X`. -/
lemma trans_includeLeft :
    transXX.toRingHom.comp (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := RX)
      (B := RX)).toRingHom =
      (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := RX)
        (B := RX)).toRingHom.comp transX.toRingHom := by
  ext a <;> simp [transXX, Algebra.TensorProduct.map_tmul]

/-- The translation commutes with the second projection `p₂ : X² → X`. -/
lemma trans_includeRight :
    transXX.toRingHom.comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := RX)
      (B := RX)).toRingHom =
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := RX)
        (B := RX)).toRingHom.comp transX.toRingHom := by
  ext a <;> simp [transXX, Algebra.TensorProduct.map_tmul]

/-- The translation commutes with the open immersion `X² - Δ → X²`. -/
lemma trans_algebraMap :
    transOff.comp (algebraMap RXX ROff) = (algebraMap RXX ROff).comp transXX.toRingHom :=
  IsLocalization.Away.lift_comp _ _

/-- The pullback `τ^*` along the translation of `X`. -/
abbrev transXPull : ModuleCat.{0} RX ⥤ ModuleCat.{0} RX :=
  ModuleCat.extendScalars transX.toRingHom

/-- The pullback `τ^*` along the translation of `X²`. -/
abbrev transXXPull : ModuleCat.{0} RXX ⥤ ModuleCat.{0} RXX :=
  ModuleCat.extendScalars transXX.toRingHom

/-- The translation `τ^*` on modules over `ℚ[t] ⊗ ℚ[t]` commutes with `L ↦ p₁^* L ⊗ p₂^* L`:
`τ^*(p₁^* L ⊗ p₂^* L) ≅ τ^* p₁^* L ⊗ τ^* p₂^* L ≅ p₁^* τ^* L ⊗ p₂^* τ^* L`. -/
def transBoxComm : (pr₁Pull ⊗ pr₂Pull) ⋙ transXXPull ≅ transXPull ⋙ (pr₁Pull ⊗ pr₂Pull) :=
  (NatIso.ofComponents
      (fun L => (Functor.Monoidal.μIso transXXPull (pr₁Pull.obj L) (pr₂Pull.obj L)).symm)
      (fun f => by simp) :
      (pr₁Pull ⊗ pr₂Pull) ⋙ transXXPull ≅ (pr₁Pull ⋙ transXXPull) ⊗ (pr₂Pull ⋙ transXXPull)) ≪≫
    (extendScalarsSquare trans_includeLeft ⊗ᵢ extendScalarsSquare trans_includeRight) ≪≫
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp) :
      (transXPull ⋙ pr₁Pull) ⊗ (transXPull ⋙ pr₂Pull) ≅ transXPull ⋙ (pr₁Pull ⊗ pr₂Pull))

/-- The pullback along the translation `τ : t ↦ t + 1` of `X = 𝔸¹_ℚ` (and `τ × τ` of `X²`, which
preserves `Δ` and `X² - Δ`), on line bundles on `X`, `X²` and `X² - Δ`, with the canonical
isomorphisms `Δ^* τ^* ≅ τ^* Δ^*`, `j^* τ^* ≅ τ^* j^*` and
`τ^* c^*(L ⊠ L) ≅ c^*(τ^* L ⊠ τ^* L)` of extension of scalars.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose. -/
def translationPullbackData :
    FactorizationLineBundle.PullbackData diagPull offPull boxSqPull diagPull offPull boxSqPull
    where
  f₁ := transXPull
  f₂ := transXXPull
  f₂' := ModuleCat.extendScalars transOff
  diagComm := extendScalarsSquare trans_lmul'
  restrComm := extendScalarsSquare trans_algebraMap
  boxSqComm := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (extendScalarsSquare trans_algebraMap) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight transBoxComm offPull ≪≫
    Functor.associator _ _ _

/-- Extension of scalars is additive on morphisms. -/
lemma extendScalars_map_add {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {M N : ModuleCat.{0} R} (φ ψ : M ⟶ N) :
    (ModuleCat.extendScalars f).map (φ + ψ) =
      (ModuleCat.extendScalars f).map φ + (ModuleCat.extendScalars f).map ψ := by
  ext m
  let := f.toAlgebra
  exact TensorProduct.tmul_add (1 : S) (φ m) (ψ m)

/-- `(𝟙 + 𝟙) ⊗ (𝟙 + 𝟙) = 4 • 𝟙`. -/
lemma two_tensor_two {R : Type} [CommRing R] (M N : ModuleCat.{0} R) :
    (𝟙 M + 𝟙 M) ⊗ₘ (𝟙 N + 𝟙 N) = 𝟙 (M ⊗ N) + 𝟙 (M ⊗ N) + (𝟙 (M ⊗ N) + 𝟙 (M ⊗ N)) := by
  simp only [MonoidalPreadditive.tensor_add, tensorHom_id, MonoidalPreadditive.add_whiskerRight,
    id_whiskerRight]

/-- `e ≫ (𝟙 + 𝟙) = e + e`. -/
lemma comp_two {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (e : M ⟶ N) :
    e ≫ (𝟙 N + 𝟙 N) = e + e := by
  rw [Preadditive.comp_add, Category.comp_id]

/-- The unit `2` of the coordinate ring of `X² - Δ`. -/
noncomputable def twoUnit : ROffˣ :=
  Units.map (algebraMap ℚ ROff : ℚ →* ROff) (Units.mk0 2 two_ne_zero)

/-- Multiplication by the unit `2` on a line bundle on `X² - Δ` is `𝟙 + 𝟙`. -/
lemma unitSmulIso_two_hom (M : ModuleCat.{0} ROff) :
    (unitSmulIso M twoUnit).hom = 𝟙 M + 𝟙 M := by
  ext x
  change ((twoUnit : ROffˣ) : ROff) • x = x + x
  have h2 : ((twoUnit : ROffˣ) : ROff) = 2 := by
    change algebraMap ℚ ROff 2 = 2
    rw [← Nat.cast_ofNat, map_natCast]
    exact Nat.cast_ofNat
  rw [h2, two_smul]

/-- `twistedFactorizationLine k` with its factorization isomorphism rescaled by the constant
unit `2` of `X² - Δ`: `O_X`, `O_{X²}`, the canonical `Δ^* O_{X²} ≅ O_X`, and the factorization
isomorphism twisted by `2 (t ⊗ 1 - 1 ⊗ t)^k`. -/
noncomputable def rescaledTwistedLine (k : ℤ) :
    FactorizationLineBundle diagPull offPull boxSqPull where
  lineX := (twistedFactorizationLine k).lineX
  lineXX := (twistedFactorizationLine k).lineXX
  diagIso := (twistedFactorizationLine k).diagIso
  offDiagIso := (twistedFactorizationLine k).offDiagIso ≪≫ unitSmulIso _ twoUnit

/-- A morphism of factorization line bundles on `X = 𝔸¹_ℚ`, from `twistedFactorizationLine k`
to `rescaledTwistedLine k`: multiplication by `2` on `L_X = O_X` and on `L_{X²} = O_{X²}`.
It commutes with `Δ^* O_{X²} ≅ O_X` (both ways `2`), and with the factorization isomorphisms
because `c^*(- ⊠ -)` sends `2` to `2 ⊗ 2 = 4`, which the rescaled twist `2 (t ⊗ 1 - 1 ⊗ t)^k`
matches against `2` on `O_{X²}|_{X²-Δ}`. Its components are neither identities nor zero
(`doubleHom_homX_ne_id`).
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose. -/
noncomputable def doubleHom (k : ℤ) : twistedFactorizationLine k ⟶ rescaledTwistedLine k where
  homX := 𝟙 _ + 𝟙 _
  homXX := 𝟙 _ + 𝟙 _
  diag_comm := by
    change diagPull.map (𝟙 _ + 𝟙 _) ≫ (twistedFactorizationLine k).diagIso.hom =
      (twistedFactorizationLine k).diagIso.hom ≫ (𝟙 _ + 𝟙 _)
    rw [extendScalars_map_add, CategoryTheory.Functor.map_id, Preadditive.add_comp,
      Preadditive.comp_add, Category.id_comp, Category.comp_id]
  offDiag_comm := by
    change offPull.map (𝟙 _ + 𝟙 _) ≫ ((twistedFactorizationLine k).offDiagIso.hom ≫
        (unitSmulIso _ twoUnit).hom) =
      (twistedFactorizationLine k).offDiagIso.hom ≫
        offPull.map ((pr₁Pull ⊗ pr₂Pull).map (𝟙 _ + 𝟙 _))
    rw [unitSmulIso_two_hom, Monoidal.tensorObj_map]
    simp only [Functor.comp_obj, Monoidal.tensorObj_obj, extendScalars_map_add,
      CategoryTheory.Functor.map_id, Preadditive.add_comp, Category.id_comp,
      AlgHom.toRingHom_eq_coe]
    erw [two_tensor_two]
    simp only [extendScalars_map_add, CategoryTheory.Functor.map_id, Preadditive.comp_add,
      Category.comp_id]
    erw [comp_two]

/-- The `O_X` component of `doubleHom k` is not the identity (`1 + 1 ≠ 1` in `ℚ[t]`). -/
lemma doubleHom_homX_ne_id (k : ℤ) : (doubleHom k).homX ≠ 𝟙 _ := by
  intro h
  have h1 := congrArg (fun φ : (twistedFactorizationLine k).lineX ⟶ _ => φ.hom (1 : RX)) h
  change (1 : RX) + 1 = 1 at h1
  norm_num at h1

/-- The model of `FactorizationLineBundle.Hom` at the concrete twist `k = 1`: multiplication by `2`
on `O_X` and on `O_{X²}`, from `twistedFactorizationLine 1` (factorization isomorphism twisted by
the non-constant unit `t ⊗ 1 - 1 ⊗ t` of `X² - Δ`) to `rescaledTwistedLine 1` (the same twist
times `2`), on `X = 𝔸¹_ℚ`. Neither component is the identity (`doubleHomOne_homX_ne_id`).
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose. -/
noncomputable def doubleHomOne :
    FactorizationLineBundle.Hom (twistedFactorizationLine 1) (rescaledTwistedLine 1) :=
  doubleHom 1

/-- The `O_X` component of `doubleHomOne` is not the identity. -/
lemma doubleHomOne_homX_ne_id : doubleHomOne.homX ≠ 𝟙 _ :=
  doubleHom_homX_ne_id 1

end RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.DeterminantLine
