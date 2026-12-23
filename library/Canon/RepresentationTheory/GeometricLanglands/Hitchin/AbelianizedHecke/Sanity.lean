import Canon.RepresentationTheory.GeometricLanglands.Hitchin.AbelianizedHecke

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Cameral.AbelianizedHeckeSanity

open AlgebraicGeometry.Cameral

variable {W : Type*} [Group W] [Fintype W] {M : Type*} [AddCommGroup M] [DistribMulAction W M]
  {P₁ P₀ : Type*} [AddCommGroup P₁] [AddCommGroup P₀] [DistribMulAction W P₁]
  [DistribMulAction W P₀] {A : Type*} [AddCommGroup A] {ι : Type*} {Q : ι → Type*}
  [∀ i, AddCommGroup (Q i)] {𝔇 : PicardDatum W M P₁ P₀ A Q} {N : Type*} [Group N]
  {R : CompatiblePair 𝔇} {ν : N →* W} {τ : Multiplicative (M →+ A) →* N}
  {Lα : ∀ i, Set {n : N // ν n = 𝔇.reflection i}} {X : Type*} [MulAction W X]

omit [Fintype W] in
/-- Spectral data with the same bundle, isomorphisms `i(n)` and framings are equal. -/
theorem spectralDatum_ext (y z : SpectralDatum R ν τ Lα) (hL : y.bundle = z.bundle)
    (ht : ∀ n, (y.twist n).iso = (z.twist n).iso) (hf : y.framing = z.framing) : y = z := by
  obtain ⟨⟨L, t, tw, _, f, _⟩, _⟩ := y
  obtain ⟨⟨L', t', tw', _, f', _⟩, _⟩ := z
  dsimp only at hL ht hf
  subst hL hf
  obtain rfl : t = t' := MonoidHom.ext fun n => TwistedAut.ext ((tw n).trans (tw' n).symm) (ht n)
  rfl

omit [Fintype W] in
/-- Characterisation: `(L, i, b) ⊗ (E, φ, e) = (L ⊗ E, i ⊗ φ, b ⊗ e)` at an arbitrary
`W`-equivariant `E`: the bundle is `L + E`, the twist at `n` keeps its Weyl element and has
isomorphism `i(n) + φ_{ν n}`, and the framings are `b + e`. -/
theorem tensor_components (y : SpectralDatum R ν τ Lα) (E : EquivariantSpectralDatum 𝔇) :
    (y.tensor E).bundle = y.bundle + E.bundle ∧
      (∀ n, ((y.tensor E).twist n).weyl = (y.twist n).weyl ∧
        ((y.tensor E).twist n).iso = (y.twist n).iso + E.equivariance (ν n)) ∧
      ∀ i n, (y.tensor E).framing i n = y.framing i n + E.framing i := by
  refine ⟨rfl, fun n => ⟨rfl, ?_⟩, fun _ _ => rfl⟩
  show (y.twist n).iso + E.equivariance (y.twist n).weyl = _
  rw [y.twist_weyl n]

omit [Fintype W] in
/-- Characterisation: `(w, i) ⊗ φ = (w, i + φ_w)` at an arbitrary `W`-equivariant `(E, φ)`: the
Weyl element is kept and `φ_w` is added to the isomorphism. -/
theorem twistedAut_tensor_components {L : M →+ P₀} (E : EquivariantSpectralDatum 𝔇)
    (a : TwistedAut R L) :
    (TwistedAut.tensor E a).weyl = a.weyl ∧
      (TwistedAut.tensor E a).iso = a.iso + E.equivariance a.weyl :=
  ⟨rfl, rfl⟩

/-- `S^{μ,x̃} = Nm(μ(𝒪(x̃)))` has bundle `⊗_w (wμ)_* 𝒪(w x̃)`. -/
theorem normPointBundle_bundle_eq (O : X →[W] P₀) (μ : M →+ ℤ) (x : X) :
    (normPointBundle 𝔇 O μ x).bundle = pointBundle O μ x := by
  refine Finset.sum_congr rfl fun w _ => ?_
  ext χ
  simp only [torusTransport_apply, cocharPush, AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply,
    zmultiplesHom_apply, O.map_smul]
  exact smul_comm _ _ _

/-- Characterisation: `^LTrans^{μ,x̃}` tensors the bundle `L` with `⊗_w (wμ)_* 𝒪(w x̃)`. -/
theorem translation_bundle (O : X →[W] P₀) (μ : M →+ ℤ) (x : X) (y : SpectralDatum R ν τ Lα) :
    (y.translation O μ x).bundle = y.bundle + pointBundle O μ x := by
  rw [← normPointBundle_bundle_eq (𝔇 := 𝔇)]; rfl

/-- Degenerate: the zero cocharacter translates by nothing, `^LTrans^{0,x̃} = id`. -/
theorem translation_zero (O : X →[W] P₀) (x : X) (y : SpectralDatum R ν τ Lα) :
    y.translation O 0 x = y := by
  refine spectralDatum_ext _ _ ?_ (fun n => ?_) (funext fun i => funext fun n => ?_)
  · show y.bundle + ∑ w : W, torusTransport P₀ w (cocharPush 0 (O x)) = y.bundle
    simp only [cocharPush, AddMonoidHom.mk'_apply, AddMonoidHom.comp_zero, map_zero,
      Finset.sum_const_zero, add_zero]
  · show (y.twist n).iso + 0 = _; rw [add_zero]
  · show y.framing i n + 0 = _; rw [add_zero]

/-- Agreement with formula (12): `Trans_{λ,x̃}` tensors with `S^{λ,x̃} = ⊗_w (wλ)_* 𝒪(w x̃)`, not
with its inverse. -/
theorem translationEquiv_bundle (O : X →[W] P₀) (μ : M →+ ℤ) (x : X)
    (y : SpectralDatum R ν τ Lα) :
    (SpectralDatum.translationEquiv O μ x y).bundle = y.bundle + pointBundle O μ x :=
  translation_bundle O μ x y

/-- Characterisation: `Trans_{λ',x̃} ∘ Trans_{λ,x̃} = Trans_{λ+λ',x̃}` (an action of `Λ`). -/
theorem translationEquiv_add (O : X →[W] P₀) (μ μ' : M →+ ℤ) (x : X) :
    (SpectralDatum.translationEquiv (R := R) (τ := τ) (Lα := Lα) O μ x).trans
      (SpectralDatum.translationEquiv O μ' x) = SpectralDatum.translationEquiv O (μ + μ') x := by
  refine Equiv.ext fun y => spectralDatum_ext _ _ ?_ (fun n => ?_)
    (funext fun i => funext fun n => ?_)
  · show y.bundle + ∑ w : W, torusTransport P₀ w (cocharPush μ (O x)) +
      ∑ w : W, torusTransport P₀ w (cocharPush μ' (O x)) =
        y.bundle + ∑ w : W, torusTransport P₀ w (cocharPush (μ + μ') (O x))
    simp only [cocharPush, AddMonoidHom.mk'_apply, AddMonoidHom.comp_add, map_add,
      Finset.sum_add_distrib, add_assoc]
  · show (y.twist n).iso + 0 + 0 = (y.twist n).iso + 0; rw [add_zero]
  · show y.framing i n + 0 + 0 = y.framing i n + 0; rw [add_zero]

/-- Degenerate: `Trans_{0,x̃}` is the identity automorphism. -/
theorem translationEquiv_zero (O : X →[W] P₀) (x : X) :
    SpectralDatum.translationEquiv (R := R) (τ := τ) (Lα := Lα) O 0 x = Equiv.refl _ :=
  Equiv.ext fun y => translation_zero O x y

end AlgebraicGeometry.Cameral.AbelianizedHeckeSanity

namespace CategoryTheory.DelignePicardCategory.AbelianizedHeckeSanity

open CategoryTheory.DelignePicardCategory

variable {K₁ K₀ L₁ L₀ : Type*} [CommGroup K₁] [CommGroup K₀] [CommGroup L₁] [CommGroup L₀]
  {dK : K₁ →* K₀} {dL : L₁ →* L₀} {M : Type u} [CommGroup M]

/-- `[ℤ → 0]`. -/
abbrev dK₀ : Multiplicative ℤ →* Unit := 1

/-- `[0 → ℤˣ]`. -/
abbrev dL₀ : Unit →* ℤˣ := 1

/-- The pairing `⟨n, π⟩ = πⁿ` of `[ℤ → 0]` and `[0 → ℤˣ]` into `ℤˣ`. -/
def zpowPairing : Pairing dK₀ dL₀ ℤˣ where
  left := MonoidHom.mk' (fun n => MonoidHom.mk' (fun π => π ^ Multiplicative.toAdd n)
    fun a b => mul_zpow a b _) fun n n' => MonoidHom.ext fun π => by
      simp only [MonoidHom.mk'_apply, MonoidHom.mul_apply, toAdd_mul, zpow_add]
  right := 1
  left_d _ _ := by simp only [MonoidHom.mk'_apply, MonoidHom.one_apply, one_zpow]

/-- `[ℤ →(·2) ℤ]`, written multiplicatively. -/
abbrev dTwo : Multiplicative ℤ →* Multiplicative ℤ := zpowGroupHom 2

/-- The product pairing `[ℤ →(·2) ℤ] × [ℤ →(·2) ℤ] → ℤ[1]`, `⟨κ, π⟩ = κπ`, `⟨c, h⟩ = ch`; the
chain law is `κ (2h) = (2κ) h`. Every term of both complexes is `ℤ` and both halves are
non-zero. -/
def mulPairing : Pairing dTwo dTwo (Multiplicative ℤ) where
  left := MonoidHom.mk' (fun κ => MonoidHom.mk' (fun π => Multiplicative.ofAdd
    (Multiplicative.toAdd κ * Multiplicative.toAdd π)) fun a b => by
      simp only [toAdd_mul, mul_add, ofAdd_add]) fun a b => MonoidHom.ext fun π => by
    simp only [MonoidHom.mk'_apply, MonoidHom.mul_apply, toAdd_mul, add_mul, ofAdd_add]
  right := MonoidHom.mk' (fun c => MonoidHom.mk' (fun h => Multiplicative.ofAdd
    (Multiplicative.toAdd c * Multiplicative.toAdd h)) fun a b => by
      simp only [toAdd_mul, mul_add, ofAdd_add]) fun a b => MonoidHom.ext fun π => by
    simp only [MonoidHom.mk'_apply, MonoidHom.mul_apply, toAdd_mul, add_mul, ofAdd_add]
  left_d κ h := by
    simp only [MonoidHom.mk'_apply, zpowGroupHom_apply, toAdd_zpow, smul_eq_mul]
    ring_nf

/-- Non-instance of triviality: both halves of `mulPairing` are non-zero: `⟨1, 1⟩ = 1 ∈ ℤ`
(not the unit `0`) on `K⁻¹ × L⁰` and on `K⁰ × L⁻¹`. -/
theorem mulPairing_ne_one :
    mulPairing.left (.ofAdd 1) (.ofAdd 1) ≠ 1 ∧ mulPairing.right (.ofAdd 1) (.ofAdd 1) ≠ 1 := by
  constructor <;> decide

end CategoryTheory.DelignePicardCategory.AbelianizedHeckeSanity

namespace AlgebraicGeometry.PoincareResidueDatum.AbelianizedHeckeSanity

variable {S P M H Hc : Type u} [Fintype S] [Nonempty S] [CommGroup P] [CommGroup M] [CommGroup H]
  [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc)

variable {S' H' Hc' : Type u} [Fintype S'] [Nonempty S'] [CommGroup H'] [CommGroup Hc']
  {𝔇' : PoincareResidueDatum S' P M H' Hc'}

/-- Characterisation: for `S ⊂ S'` the restriction of characters `(Π∨)^{S'} → (Π∨)^S` and the
extension by `1`, `Π^S → Π^{S'}`, are adjoint for the `K⁻¹ × L⁰` halves of the pairings:
`⟨χ|_S, π⟩_S = ⟨χ, π ⊔ 1⟩_{S'}`. -/
theorem comparison_left_adjoint (φ : 𝔇.Comparison 𝔇') (χ : S' → (P →* M)) (π : S → P) :
    𝔇.biPicardPairing.left (φ.restrictDual χ) π = 𝔇'.biPicardPairing.left χ (φ.extendOne π) := by
  show (∏ s, χ (φ.emb s) (π s))⁻¹ = (∏ s', χ s' (Function.extend φ.emb π 1 s'))⁻¹
  congr 1
  refine Fintype.prod_of_injective φ.emb φ.emb.injective _ _ (fun s' hs => ?_) fun s => ?_
  · rw [Function.extend_apply' _ _ _ hs, Pi.one_apply, map_one]
  · rw [φ.emb.injective.extend_apply]

end AlgebraicGeometry.PoincareResidueDatum.AbelianizedHeckeSanity

