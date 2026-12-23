import Canon.RepresentationTheory.Endoscopy.Basic
import Canon.RepresentationTheory.Smooth.Parahoric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.Matrix

universe u w

noncomputable section

namespace Endoscopy

variable {W : Type u} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} (ρG : W →* MulAut Ghat) {ι : Type w}
  (D : ι → Subgroup W)

/-- An endoscopic datum `(G', ᴸG', s', ξ')` for `G`: `G'` quasi-split `(Ĝ', ρ')`, `ᴸG' = Ĝ' ⋊[φ] W`
with the outer action of `ρ'`, `s' ∈ Ĝ` semisimple, `ξ' : ᴸG' → ᴸG` an `L`-embedding extending
`η : Ĝ' ↪ Ĝ` with `η(Ĝ') = Cent(s', Ĝ)°` and `ξ'(u) s' = s' ξ'(u) a(u)`, `a : W → Z(Ĝ)` locally
trivial (`a = σ ↦ σ⁻¹(z) z⁻¹` on each `D v`, `z ∈ Z(Ĝ)`).

The quasi-split group `G'` is given by its dual group `Ĝ'` and the outer action of `W` on it. An
action `ρ'` through a finite quotient of the Galois group represents this outer action; it need not
preserve a splitting of `Ĝ'`.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 199, prose, around (27.9)).
See more: arthur-intro-trace-formula, (27.9), §27, p. 199.
Catalogue: nt-def-endoscopic-datum. -/
structure LanglandsShelstadDatum where
  /-- The dual group `Ĝ'`. -/ Hhat : Type
  /-- The group structure of `Ĝ'`. -/
  [group : Group Hhat]
  /-- The topology of `Ĝ'` (the analytic topology of `Ĝ'(ℂ)` in the source). -/
  [topologicalSpace : TopologicalSpace Hhat]
  /-- The `L`-action of `W` on `Ĝ'`; it determines the quasi-split `G'`. -/
  ρH : W →* MulAut Hhat
  /-- The kernel of `ρ'` is open. -/
  isOpen_ker : IsOpen (ρH.ker : Set W)
  /-- The kernel of `ρ'` has finite index, so `ρ'` factors through a finite quotient. -/
  finiteIndex_ker : ρH.ker.FiniteIndex
  /-- The action of `W` defining the split extension `ᴸG' = Ĝ' ⋊[φ] W`. -/
  φ : W →* MulAut Hhat
  /-- `ᴸG'` induces the outer action of `G'`: `φ w = Int(h) ∘ ρ' w`. -/
  outer_eq : ∀ w, ∃ h : Hhat, ∀ x, φ w x = h * ρH w x * h⁻¹
  /-- The element `s' ∈ Ĝ`. -/ s : Ghat
  /-- `s'` is semisimple. -/ isSemisimple_s : Module.End.IsSemisimple (Matrix.toLin'
    ((s : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
  /-- The restriction `η : Ĝ' → Ĝ` of `ξ'`. -/ η : Hhat →* Ghat
  /-- `η` is a topological embedding, so `Ĝ'` is identified with its image `η(Ĝ') ≤ Ĝ`. -/
  isEmbedding_η : Topology.IsEmbedding η
  /-- The `L`-embedding `ξ' : ᴸG' → ᴸG` (over `W`, extending `η`). -/
  ξ : LMorphism φ ρG η
  /-- `ξ'(Ĝ') = Cent(s', Ĝ)°`. -/
  range_eq : (η.range : Set Ghat) = connectedComponentIn (Subgroup.centralizer {s} : Set Ghat) 1
  /-- (27.9): `ξ'(u) s' = s' ξ'(u) a(u)`, `a` central-valued and locally trivial. -/
  exists_cocycle : ∃ a : W → Ghat, (∀ w, a w ∈ Subgroup.center Ghat) ∧
    (∀ x, ξ.toHom x * .inl s = .inl s * ξ.toHom x * .inl (a x.right)) ∧
    ∀ i, ∃ z ∈ Subgroup.center Ghat, ∀ w ∈ D i, a w = (ρG w).symm z * z⁻¹

namespace LanglandsShelstadDatum

attribute [instance] group topologicalSpace
variable {ρG D}

/-- `Z(ξ')`: the centraliser in `Ĝ` of `ξ'(ᴸG')`.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 199, prose, after the definition).
See more: arthur-intro-trace-formula, §27, p. 199, unnumbered.
Catalogue: nt-def-isomorphism-of-endoscopic-data. -/
def centralizerξ (E : LanglandsShelstadDatum ρG D) : Subgroup Ghat :=
  (Subgroup.centralizer (Set.range E.ξ.toHom)).comap SemidirectProduct.inl

/-- `(β, g)` is an isomorphism `E₁ → E₂`: `β : ᴸG'₂ ≃ ᴸG'₁` over `W` (dual to `α`),
`ξ'₁ ∘ β = Int(g⁻¹) ∘ ξ'₂` and `s'₁ = g⁻¹ (s'₂ z) g`, `z ∈ Z(Ĝ) Z(ξ'₂)°`, i.e.
`g s'₁ g⁻¹ ∈ s'₂ Z(Ĝ) Z(ξ'₂)°` (Langlands–Shelstad (1.2); `z` inside the conjugation, as
`Z(ξ'₁)° = g⁻¹ Z(ξ'₂)° g`).
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 199, prose, after the definition).
See more: arthur-intro-trace-formula, §27, p. 199, unnumbered.
Catalogue: nt-def-isomorphism-of-endoscopic-data. -/
def IsIsoVia (E₁ E₂ : LanglandsShelstadDatum ρG D) (β : E₂.Hhat ⋊[E₂.φ] W ≃* E₁.Hhat ⋊[E₁.φ] W)
    (g : Ghat) : Prop :=
  (∀ x, (β x).right = x.right) ∧
    (∀ x, E₁.ξ.toHom (β x) = .inl g⁻¹ * E₂.ξ.toHom x * .inl g) ∧
    ∃ z₁ ∈ Subgroup.center Ghat, ∃ z₂ ∈ connectedComponentIn (E₂.centralizerξ : Set Ghat) 1,
      E₁.s = g⁻¹ * (E₂.s * (z₁ * z₂)) * g

/-- Isomorphism of endoscopic data.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 199, prose, after the definition).
See more: arthur-intro-trace-formula, §27, p. 199, unnumbered.
Catalogue: nt-def-isomorphism-of-endoscopic-data. -/
def Iso (E₁ E₂ : LanglandsShelstadDatum ρG D) : Prop := ∃ β g, IsIsoVia E₁ E₂ β g

/-- `Aut_G(G')`, as the duals `β` of the self-isomorphisms `α` of `E`.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 199, prose, after the definition).
See more: arthur-intro-trace-formula, §27, p. 199, unnumbered.
Catalogue: nt-def-isomorphism-of-endoscopic-data. -/
def autSet (E : LanglandsShelstadDatum ρG D) : Set (MulAut (E.Hhat ⋊[E.φ] W)) :=
  {β | ∃ g, IsIsoVia E E β g}

/-- `E` is elliptic: `Z(ξ')° ⊆ Z(Ĝ)` (the image of `ξ'` lies in no proper Levi `ᴸM`).
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 200, prose, opening paragraph).
See more: arthur-intro-trace-formula, §27, p. 200, unnumbered.
Catalogue: nt-def-elliptic-endoscopic-datum. -/
def IsElliptic (E : LanglandsShelstadDatum ρG D) : Prop :=
  connectedComponentIn (E.centralizerξ : Set Ghat) 1 ⊆ Subgroup.center Ghat

/-- `Out_G(G') = Aut_G(G') / Int(Ĝ')`, as a set of cosets of the inner automorphisms by `Ĝ'`.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 200, prose, opening paragraph).
See more: arthur-intro-trace-formula, §27, p. 200, unnumbered.
Catalogue: nt-def-elliptic-endoscopic-datum. -/
def outSet (E : LanglandsShelstadDatum ρG D) :
    Set (MulAut (E.Hhat ⋊[E.φ] W) ⧸ (MulAut.conj.comp SemidirectProduct.inl).range) :=
  QuotientGroup.mk '' E.autSet

end LanglandsShelstadDatum

/-- `E_ell(G)`: elliptic endoscopic data for `G` modulo isomorphism.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 200, prose, opening paragraph).
See more: arthur-intro-trace-formula, §27, p. 200, unnumbered.
Catalogue: nt-def-elliptic-endoscopic-datum. -/
def EllipticEndoscopicData : Type _ :=
  Quot fun E E' : {E : LanglandsShelstadDatum ρG D // E.IsElliptic} => E.1.Iso E'.1

variable {Γ Th : Type*} [Group Γ] [CommGroup Th] [TopologicalSpace Th] [IsTopologicalGroup Th]
  (ρT : Γ →* MulAut Th) (Z : Subgroup Th) {ι' : Type*} (Dv : ι' → Subgroup Γ)

/-- The preimage in `T̂` of `(T̂/Z(Ĝ))^Γ`: the `t` with `σ(t) t⁻¹ ∈ Z(Ĝ)` for all `σ`.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered.
Catalogue: nt-def-the-subgroups-k-t-fv-and-k-t-f. -/
def invariantsModCenter : Subgroup Th := ⨅ σ, Z.comap ((ρT σ).toMonoidHom / MonoidHom.id Th)

/-- `π_0((T̂/Z(Ĝ))^Γ)`.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered.
Catalogue: nt-def-the-subgroups-k-t-fv-and-k-t-f. -/
abbrev ComponentsModCenter : Type _ :=
  (invariantsModCenter ρT Z ⧸ Z.subgroupOf (invariantsModCenter ρT Z)) ⧸
    Subgroup.connectedComponentOfOne (invariantsModCenter ρT Z ⧸ Z.subgroupOf _)

/-- `K(T/F) ≤ π_0((T̂/Z(Ĝ))^Γ)`: classes whose image in `H¹(F, Z(Ĝ))` is trivial on every
decomposition group `Dv i`, i.e. `t ∈ Z(Ĝ) · T̂^{Dv i}`; `K(T/F_v)` is `Γ = Γ_v`, one place `⊤`.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered.
Catalogue: nt-def-the-subgroups-k-t-fv-and-k-t-f. -/
def torusKernelGroup : Subgroup (ComponentsModCenter ρT Z) :=
  ((⨅ i, Z ⊔ ⨅ σ ∈ Dv i, ((ρT σ).toMonoidHom / MonoidHom.id Th).ker).subgroupOf
    (invariantsModCenter ρT Z)).map ((QuotientGroup.mk' _).comp (QuotientGroup.mk' _))

/-- (27.10) `f'(δ') = f_G^κ(δ) = Σ_{γ_A ∼ δ} f_G(γ_A) κ(γ_A)` if `δ'` corresponds to `(δ, κ)`
(`img δ'`), `0` if `δ'` is not an image; `C δ` the adelic classes in the stable class `δ`.
See more: clay-harmonic-analysis-trace-formula, Formula (27.10).
See more: arthur-intro-trace-formula, equation (27.10), p. 201.
Catalogue: nt-con-the-transform-f-f-g. -/
def kappaTransform {Δ' Δ : Type*} {K C : Δ → Type*} (img : Δ' → Option (Σ δ, K δ))
    (pair : ∀ δ, K δ → C δ → ℂ) (fG : ∀ δ, C δ → ℂ) (δ' : Δ') : ℂ :=
  (img δ').elim 0 fun p => ∑' γ, fG p.1 γ * pair p.1 p.2 γ

/-- The global transfer `H(G(𝔸), ζ) → SI(G'_+(𝔸), ζ'_+)`: a linear map sending each pure tensor
`⊗_v f_v` (`pH`) of a restricted family (`f_v = eH v = 1_{K_v}` for almost all `v`) to `⊗_v f'_v`
(`pS`), `f_v ↦ f'_v` the local transfers `t v`, with `t v (1_{K_v}) = 1_{K'_v}` (`eS v`) for
almost all `v` (the fundamental lemma), so `⊗_v f'_v` is again restricted.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (pp. 203-204, prose).
See more: arthur-intro-trace-formula, pp. 203-204, prose.
Catalogue: nt-con-the-presumed-global-transfer-mapping-f-f. -/
structure GlobalTransfer {V : Type*} {Hv Sv : V → Type*} [∀ v, AddCommGroup (Hv v)]
    [∀ v, Module ℂ (Hv v)] [∀ v, AddCommGroup (Sv v)] [∀ v, Module ℂ (Sv v)] {H S : Type*}
    [AddCommGroup H] [Module ℂ H] [AddCommGroup S] [Module ℂ S] (t : ∀ v, Hv v →ₗ[ℂ] Sv v)
    (eH : ∀ v, Hv v) (eS : ∀ v, Sv v) (pH : (∀ v, Hv v) → H) (pS : (∀ v, Sv v) → S) where
  /-- The mapping `f ↦ f'`. -/ toLinearMap : H →ₗ[ℂ] S
  /-- The fundamental lemma at almost all `v`: `(1_{K_v})' = 1_{K'_v}`. -/
  eventually_map_unit : ∀ᶠ v in Filter.cofinite, t v (eH v) = eS v
  /-- `(⊗_v f_v)' = ⊗_v f'_v` for restricted families `f`. -/
  map_pure : ∀ f, (∀ᶠ v in Filter.cofinite, f v = eH v) →
    toLinearMap (pH f) = pS fun v => t v (f v)

open HopfAlgebra in
/-- The fundamental lemma for the transfer relation `Matches` (`h` is a transfer of `f`): the
transfer of `1_{K_v}` is `1_{K'_{+v}}`, `K_v = G(𝒪_v)`, `K'_{+v} = G'_+(𝒪_v)` hyperspecial, with
`H` a model of `G` and `H'` a model of the `z`-extension `G'_+`; the passage from `1_{K'_{+v}}` to
its image in `H(G'_+(F_v), η_{+v})` is absorbed into `Matches`.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 203, prose).
Catalogue: nt-def-fundamental-lemma. -/
def FundamentalLemma (O : Type*) [CommRing O] (H H' : Type*) [CommRing H] [HopfAlgebra O H]
    [CommRing H'] [HopfAlgebra O H'] (F : Type*) [CommRing F] [Algebra O F]
    (Matches : (Points O H F → ℂ) → (Points O H' F → ℂ) → Prop) : Prop :=
  Matches ((AlgebraicGeometry.hyperspecialSubgroup O H F : Set (Points O H F)).indicator 1)
    ((AlgebraicGeometry.hyperspecialSubgroup O H' F : Set (Points O H' F)).indicator 1)

/-- (27.11) `S^{G'}_{G-reg,ell}(f') = Σ_{δ'} b^G(δ') f'(δ')`, `b^G(δ') = a^G(δ) ι(G_δ, G')` for
`δ'` corresponding to `δ` (`0` off the images, where `f' = 0`).
See more: clay-harmonic-analysis-trace-formula, Formula (27.11).
See more: arthur-intro-trace-formula, equation (27.11), p. 201.
Catalogue: nt-con-the-stable-linear-form-g-reg-ell-f. -/
def stableRegEllForm {Δ' Δ : Type*} {K : Δ → Type*} (img : Δ' → Option (Σ δ, K δ))
    (aG ιG : Δ → ℂ) (f' : Δ' → ℂ) : ℂ :=
  ∑' δ', (img δ').elim 0 (fun p => aG p.1 * ιG p.1) * f' δ'

/-- `η_+ = LL(p ∘ ξ'_+ ∘ s)`: the character of `C'_+(𝔸)/C'_+(F)` (`A`) dual, under the
correspondence `LL` for tori, to `W → ᴸG' → ᴸG'_+ → ᴸĈ'_+`, `s` a section (`π ∘ s = id`) of the
projection `π : ᴸG' → W`. The hypothesis `_hp` is the dual exact sequence `Ĝ' → Ĝ'_+ → Ĉ'_+`:
`p ∘ ξ'_+` kills `Ĝ' = ker π`, which makes `η_+` independent of the section `s`.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 203, prose).
Catalogue: nt-con-the-character-on-c-a-c-f. -/
def etaPlus {L Lp Lc A : Type*} [Group L] [Group Lp] [Group Lc] [Group A] (π : L →* W)
    (s : W →* L) (_hs : π.comp s = MonoidHom.id W) (ξ : L →* Lp) (p : Lp →* Lc)
    (_hp : π.ker ≤ (p.comp ξ).ker) (LL : (W →* Lc) → A →* ℂˣ) : A →* ℂˣ :=
  LL (p.comp (ξ.comp s))

/-- The `H`-regular part `Σ_{γ H-regular} c(γ)` of `Σ_γ c(γ)` (`c = a^G f_G` gives
`I_{H-reg,ell}(f)`, `c = b^G f'` gives `S^{G'}_{H-reg,ell}(f')`): `γ` is `H`-regular when
`α(rep γ) ≠ 1` for every root `α ∈ Φ_H` of `H` on the common maximal torus `T ∋ rep γ`.
See more: clay-harmonic-analysis-trace-formula, §27, unnumbered (p. 204, prose).
See more: arthur-intro-trace-formula, p. 204, prose.
Catalogue: nt-con-the-h-regular-part-i-h-reg-ell-f. -/
def hRegularPart {Γc T M : Type*} [Monoid T] [Monoid M] (rep : Γc → T) (ΦH : Set (T →* M))
    (c : Γc → ℂ) : ℂ :=
  ∑' γ, {γ | ∀ α ∈ ΦH, α (rep γ) ≠ 1}.indicator c γ

end Endoscopy
