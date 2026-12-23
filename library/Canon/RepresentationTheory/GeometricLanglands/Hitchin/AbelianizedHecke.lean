import Canon.AlgebraicGeometry.Hitchin.SpectralData
import Canon.AlgebraicGeometry.Stack.BunG.PicardFunctor

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Cameral

variable {W : Type*} [Group W] {M : Type*} [AddCommGroup M] [DistribMulAction W M]
  {P₁ P₀ : Type*} [AddCommGroup P₁] [AddCommGroup P₀] [DistribMulAction W P₁]
  [DistribMulAction W P₀] {A : Type*} [AddCommGroup A] {ι : Type*} {Q : ι → Type*}
  [∀ i, AddCommGroup (Q i)] {𝔇 : PicardDatum W M P₁ P₀ A Q} {N : Type*} [Group N]
  {R : CompatiblePair 𝔇} {ν : N →* W} {τ : Multiplicative (M →+ A) →* N}
  {Lα : ∀ i, Set {n : N // ν n = 𝔇.reflection i}}

/-- `(w, i) ↦ (w, i ⊗ φ_w)`, `Aut_R(L) → Aut_R(L ⊗ E)` for a `W`-equivariant
`(E, φ_w : w ⋆ E ≅ E)`.
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered (formula (A.2), p. 71; restated on
spectral data, p. 72).
Catalogue: rt-con-abelianized-hecke-translation-l-trans-x. -/
def TwistedAut.tensor {L : M →+ P₀} (E : EquivariantSpectralDatum 𝔇) :
    TwistedAut R L →* TwistedAut R (L + E.bundle) where
  toFun a := ⟨a.weyl, a.iso + E.equivariance a.weyl, by
    rw [AddMonoidHom.comp_add, map_add, add_add_add_comm, a.iso_hom, E.equivariance_hom,
      add_right_comm]⟩
  map_one' := TwistedAut.ext rfl (by
    have h := E.equivariance_mul 1 1; rw [mul_one, map_one, AddMonoid.End.one_apply] at h
    show R.trans 1 1 + E.equivariance 1 = R.trans 1 1
    rw [left_eq_add.mp h, add_zero])
  map_mul' a b := TwistedAut.ext rfl (by
    show a.iso + torusTransport P₁ a.weyl b.iso - R.trans a.weyl b.weyl +
        E.equivariance (a.weyl * b.weyl) = a.iso + E.equivariance a.weyl +
          torusTransport P₁ a.weyl (b.iso + E.equivariance b.weyl) - R.trans a.weyl b.weyl
    rw [E.equivariance_mul, map_add]; abel)

/-- `(L, i, b) ⊗ (E, φ, e) = (L ⊗ E, i ⊗ φ, b ⊗ e)`: a spectral datum tensored with a spectral
datum of type `(𝒪^×, 0)` (a gerbe over `Tors_{C̃,ᴸT}` is acted on by `ᴸT`-torsors).
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered (formula (A.2), p. 71; restated on
spectral data, p. 72).
Catalogue: rt-con-abelianized-hecke-translation-l-trans-x. -/
def SpectralDatum.tensor (x : SpectralDatum R ν τ Lα) (E : EquivariantSpectralDatum 𝔇) :
    SpectralDatum R ν τ Lα where
  bundle := x.bundle + E.bundle
  twist := (TwistedAut.tensor E).comp x.twist
  twist_weyl n := x.twist_weyl n
  twist_torus t := by
    show TwistedAut.tensor E (x.twist (τ t)) = _; rw [x.twist_torus]
    refine TwistedAut.ext rfl ?_
    have h := E.equivariance_mul 1 1; rw [mul_one, map_one, AddMonoid.End.one_apply] at h
    show R.trans 1 1 + 𝔇.const.comp (Multiplicative.toAdd t) + E.equivariance 1 =
      R.trans 1 1 + 𝔇.const.comp (Multiplicative.toAdd t)
    rw [left_eq_add.mp h, add_zero]
  framing i n := x.framing i n + E.framing i
  framing_torsor i c n n' h := by
    rw [map_add, x.framing_torsor i c n n' h, map_sub, map_sub, map_add]; abel
  compatible i n := by
    show (𝔇.restrict i).comp ((x.twist n.1.1).iso + E.equivariance (x.twist n.1.1).weyl) +
      R.rootIso i = -cocharPush (𝔇.coroot i) (x.framing i n + E.framing i)
    rw [x.twist_weyl, n.1.2, AddMonoidHom.comp_add, map_add, neg_add, ← x.compatible i n,
      ← E.compatible i]
    abel

variable [Fintype W] {X : Type*} [MulAction W X]

/-- The abelianized Hecke translation `^LTrans^{μ,x̃}(L, i, b) = (L ⊗ S, i, b ⊗ s)` for
`(S, id, s) = S^{μ,x̃} = Nm(μ(𝒪_C̃(x̃)))`, `μ ∈ char(G) = cochar(ᴸG)` and `x̃ ∈ C̃`
(`O : C̃ → Pic(C̃)`, `x̃ ↦ 𝒪(x̃)`).
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered (formula (A.2), p. 71; restated on
spectral data, p. 72).
Catalogue: rt-con-abelianized-hecke-translation-l-trans-x. -/
def SpectralDatum.translation (O : X →[W] P₀) (μ : M →+ ℤ) (x : X)
    (y : SpectralDatum R ν τ Lα) : SpectralDatum R ν τ Lα :=
  y.tensor (normPointBundle 𝔇 O μ x)

/-- The abelianized Hecke operator `Trans_{λ,x̃}`, `λ ∈ Λ` any cocharacter (not only dominant),
as an automorphism of `Higgs_C̃` (spectral data on `C̃`) with inverse `Trans_{−λ,x̃}`.
`S^{λ,x̃} = Nm(λ(𝒪(x̃)))` has bundle `⊗_w (wλ)_* 𝒪(w x̃)` (`pointBundle`, formula (12)).
See more: donagi-pantev-langlands-hitchin, §4.3-4.4, unnumbered (named in the statement of
Theorem B, strategy given in §4.4).
Catalogue: rt-con-abelianized-hecke-operators-trans-x-higgs-stack-cameral-cove. -/
def SpectralDatum.translationEquiv (O : X →[W] P₀) (μ : M →+ ℤ) (x : X) :
    SpectralDatum R ν τ Lα ≃ SpectralDatum R ν τ Lα :=
  have ext : ∀ y z : SpectralDatum R ν τ Lα, y.bundle = z.bundle →
      (∀ n, (y.twist n).iso = (z.twist n).iso) → y.framing = z.framing → y = z := by
    rintro ⟨⟨L, t, tw, _, f, _⟩, _⟩ ⟨⟨L', t', tw', _, f', _⟩, _⟩ hL ht hf
    dsimp only at hL ht hf
    subst hL hf
    obtain rfl : t = t' := MonoidHom.ext fun n => TwistedAut.ext ((tw n).trans (tw' n).symm) (ht n)
    rfl
  have key (μ' : M →+ ℤ) (y : SpectralDatum R ν τ Lα) :
      (y.translation O μ' x).translation O (-μ') x = y := by
    refine ext _ _ ?_ (fun n => ?_) (funext fun i => funext fun n => ?_)
    · simp only [SpectralDatum.translation, SpectralDatum.tensor, normPointBundle, torusNorm,
        cocharPush, AddMonoidHom.mk'_apply, add_zero, AddMonoidHom.comp_neg, map_neg,
        Finset.sum_neg_distrib, add_neg_cancel_right]
    · show (y.twist n).iso + 0 + 0 = _; rw [add_zero, add_zero]
    · show y.framing i n + 0 + 0 = _; rw [add_zero, add_zero]
  { toFun := SpectralDatum.translation O μ x
    invFun := SpectralDatum.translation O (-μ) x
    left_inv := key μ
    right_inv := fun y => by simpa only [neg_neg] using key (-μ) y }

end AlgebraicGeometry.Cameral

namespace CategoryTheory.DelignePicardCategory

variable {K₁ K₀ L₁ L₀ : Type*} [CommGroup K₁] [CommGroup K₀] [CommGroup L₁] [CommGroup L₀]

/-- A pairing `K• × L• → M[1]` of two-term complexes `d : K⁻¹ → K⁰`, `d : L⁻¹ → L⁰`, at chain
level: `⟨κ, π⟩` on `K⁻¹ × L⁰`, `⟨c, h⟩` on `K⁰ × L⁻¹`, bimultiplicative, with
`⟨κ, d h⟩ = ⟨d κ, h⟩` (vanishing on `K⁻¹ ⊗ L⁻¹`).
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
structure Pairing (dK : K₁ →* K₀) (dL : L₁ →* L₀) (M : Type u) [CommGroup M] where
  /-- `⟨κ, π⟩`, `κ ∈ K⁻¹`, `π ∈ L⁰`. -/ left : K₁ →* L₀ →* M
  /-- `⟨c, h⟩`, `c ∈ K⁰`, `h ∈ L⁻¹`. -/ right : K₀ →* L₁ →* M
  left_d (κ : K₁) (h : L₁) : left κ (dL h) = right (dK κ) h

variable {dK : K₁ →* K₀} {dL : L₁ →* L₀} {M : Type u} [CommGroup M] (p : Pairing dK dL M)

/-- The value `⟨κ, π⟩ ⟨c', h⟩ ∈ M` of `(κ, h) : (c, π) → (c', π')`.
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
def Pairing.value {a b : DelignePicardCategory dK × DelignePicardCategory dL} (f : a ⟶ b) : M :=
  p.left (f.1 : {κ : K₁ // dK κ * a.1.as = b.1.as}).1 a.2.as *
    p.right b.1.as (f.2 : {h : L₁ // dL h * a.2.as = b.2.as}).1

variable {K₁' K₀' : Type*} [CommGroup K₁'] [CommGroup K₀'] {dK' : K₁' →* K₀'}

/-- The functor `P(K•) ⥤ P(K'•)` of a chain map `(f⁻¹, f⁰) : K• → K'•`,
`f⁰ ∘ d = d' ∘ f⁻¹`: `k ↦ f⁰ k`, `κ ↦ f⁻¹ κ`.
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
def functorOfChainMap (f₁ : K₁ →* K₁') (f₀ : K₀ →* K₀') (h : ∀ κ, f₀ (dK κ) = dK' (f₁ κ)) :
    DelignePicardCategory dK ⥤ DelignePicardCategory dK' where
  obj a := ⟨f₀ a.as⟩
  map {a b} κ := ⟨f₁ (κ : {κ : K₁ // dK κ * a.as = b.as}).1, by rw [← h, ← map_mul, κ.2]⟩
  map_id _ := Subtype.ext (map_one f₁)
  map_comp f g := Subtype.ext (map_mul f₁ g.1 f.1)

end CategoryTheory.DelignePicardCategory

namespace AlgebraicGeometry.PoincareResidueDatum

variable {S P M H Hc : Type u} [Fintype S] [Nonempty S] [CommGroup P] [CommGroup M] [CommGroup H]
  [CommGroup Hc] (𝔇 : PoincareResidueDatum S P M H Hc)

/-- BD's canonical pairing `K_S• × L_S• → μ∞[1]`, `K_S• = [(Π∨)^S → H¹_c]`,
`L_S• = [H¹(X∖S, Π(1)) → Π^S]`: `⟨c, h⟩ = (h, c)_P` and `⟨χ, π⟩ = (∏_s χ_s(π_s))⁻¹`.
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
def biPicardPairing : CategoryTheory.DelignePicardCategory.Pairing 𝔇.coboundary 𝔇.res M where
  left := MonoidHom.mk' (fun χ => MonoidHom.mk' (fun π => (∏ s, χ s (π s))⁻¹) fun π π' => by
    simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib, mul_inv]) fun χ χ' => by
      ext π; simp only [MonoidHom.mk'_apply, MonoidHom.mul_apply, Pi.mul_apply,
        MonoidHom.mul_apply, Finset.prod_mul_distrib, mul_inv]
  right := 𝔇.poincare.flip
  left_d χ h := by
    rw [MonoidHom.flip_apply, 𝔇.poincare_coboundary]; rfl

variable {S' H' Hc' : Type u} [Fintype S'] [Nonempty S'] [CommGroup H'] [CommGroup Hc']

/-- The comparison of BD's data for `S ⊂ S'`: the restriction `(Π∨)^{S'} → (Π∨)^S` and extension
by zero `H¹_c(X∖S', Π∨) → H¹_c(X∖S, Π∨)` (a chain map `K_{S'}• → K_S•`), the restriction
`H¹(X∖S, Π(1)) → H¹(X∖S', Π(1))` and extension by `1` `Π^S → Π^{S'}` (a chain map
`L_S• → L_{S'}•`), adjoint for the pairings: `(h|_{X∖S'}, c)_P = (h, j_! c)_P`. The restriction
of characters and the extension by `1` are determined by `S ↪ S'` (`restrictDual`, `extendOne`);
their adjointness `⟨χ|_S, π⟩ = ⟨χ, π ⊔ 1⟩` holds by definition of `biPicardPairing`. That the
chain maps are quasi-isomorphisms is not imposed.
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
structure Comparison (𝔇' : PoincareResidueDatum S' P M H' Hc') where
  /-- `S ↪ S'`. -/ emb : S ↪ S'
  /-- Extension by zero `j_! : H¹_c(X∖S', Π∨) → H¹_c(X∖S, Π∨)`. -/ extc : Hc' →* Hc
  /-- Restriction `H¹(X∖S, Π(1)) → H¹(X∖S', Π(1))`. -/ restr : H →* H'
  extc_coboundary (χ : S' → (P →* M)) : extc (𝔇'.coboundary χ) = 𝔇.coboundary (χ ∘ emb)
  res_restr (h : H) : 𝔇'.res (restr h) = Function.extend emb (𝔇.res h) 1
  poincare_restr (h : H) (c : Hc') : 𝔇'.poincare (restr h) c = 𝔇.poincare h (extc c)

variable {𝔇} {𝔇' : PoincareResidueDatum S' P M H' Hc'} (φ : 𝔇.Comparison 𝔇')

/-- The restriction `(Π∨)^{S'} → (Π∨)^S`, `χ ↦ χ|_S`, degree `-1` of `K_{S'}• → K_S•`.
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
def Comparison.restrictDual : (S' → (P →* M)) →* (S → (P →* M)) :=
  MonoidHom.mk' (fun χ => χ ∘ φ.emb) fun _ _ => rfl

/-- The extension by `1`, `Π^S → Π^{S'}`, degree `0` of `L_S• → L_{S'}•`.
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
def Comparison.extendOne : (S → P) →* (S' → P) :=
  Function.ExtendByOne.hom P φ.emb

/-- The functor `P(K_{S'}•) ⥤ P(K_S•)` (BD: `Π∨tors(X)` for `S'` and for `S` identified).
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
def Comparison.functorK :
    CategoryTheory.DelignePicardCategory 𝔇'.coboundary ⥤
      CategoryTheory.DelignePicardCategory 𝔇.coboundary :=
  CategoryTheory.DelignePicardCategory.functorOfChainMap φ.restrictDual φ.extc φ.extc_coboundary

/-- The functor `P(L_S•) ⥤ P(L_{S'}•)` (BD: `Π(1)gerbes(X)` for `S` and for `S'` identified).
See more: beilinson-drinfeld-hitchin, (153), §4.1.5.
Catalogue: rt-con-bi-picard-functor-tors-gerbes-∞tors-independence-s. -/
def Comparison.functorL :
    CategoryTheory.DelignePicardCategory 𝔇.res ⥤ CategoryTheory.DelignePicardCategory 𝔇'.res :=
  CategoryTheory.DelignePicardCategory.functorOfChainMap φ.restr φ.extendOne
    fun h => (φ.res_restr h).symm

end AlgebraicGeometry.PoincareResidueDatum
