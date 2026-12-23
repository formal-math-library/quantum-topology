import Canon.RepresentationTheory.Soergel.Classical.Character
import Canon.RepresentationTheory.Soergel.BottSamelson
import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphCategory.Model
import Canon.RepresentationTheory.Soergel.LightLeaves
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.RingTheory.Localization.FractionRing

universe u w

open Module TensorProduct CategoryTheory CategoryTheory.Limits MonoidalCategory LaurentPolynomial
  Idempotents

noncomputable section

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*}
  [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- `G(-d)` is a graded summand of `BS(ω)` (equivalently `G` is a degree-`0` summand of
`BS(ω)(d)`, `M(n)ᵢ = M_{i+n}`): bimodule maps `ι : G → BS(ω)`, `π : BS(ω) → G` with `π ∘ ι = id`,
`ι(Gᵢ) ⊆ BS(ω)_{i+d}` and `π(BS(ω)_{i+d}) ⊆ Gᵢ` (`d = 0`: a degree-`0` summand).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered.
Catalogue: rt-def-intersection-form-soergel-bimodule. -/
def IsGradedSummand (G : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k (Dual k h)))
    (ω : List B) (d : ℤ) : Prop :=
  ∃ (ι : G.commBimod →ₗ[𝓡 ⊗[k] 𝓡] P.BottSamelson cs ω)
    (π : P.BottSamelson cs ω →ₗ[𝓡 ⊗[k] 𝓡] G.commBimod), π ∘ₗ ι = LinearMap.id ∧
    ∀ i, (∀ m ∈ G.grading i, ι m ∈ P.bottSamelsonGrading cs ω (i + d)) ∧
      ∀ b ∈ P.bottSamelsonGrading cs ω (i + d), π b ∈ G.grading i

end CoxeterMatrix.Realization

namespace Bimodule.InvariantForm

variable {k h : Type u} [Field k] [LinearOrder k] [AddCommGroup h] [Module k h]
  [Module.Finite k h] {G : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k (Dual k h))}
  {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `F` is the intersection form on `B_x`: (a) `ρ` is strictly dominant, `ρ(α_s^∨) > 0` for every
`s`; (b) `G` is `B_x`: nonzero, with no degree-`0` idempotents but `0`, `1`, a degree-`0` summand
of `BS(ω)` for every reduced word `ω` of `x`, and no shift `G(d)` a summand of `BS(ω)` for
`ℓ(ω) < ℓ(x)`; (c) the lowest piece `(Ḡ)^{-ℓ(x)}` is nonzero, and `⟨c, ρ^{ℓ(x)} c⟩ > 0` (read in
`R₀ = k`) for every `c ∈ G^{-ℓ(x)}` with nonzero image in `Ḡ`. Both `>` are in an ordered field
`k` (`[IsStrictOrderedRing k]` is a binder: the order is tied to the field operations).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered.
Catalogue: rt-def-intersection-form-soergel-bimodule. -/
@[nolint unusedArguments]
def IsIntersectionForm [IsStrictOrderedRing k]
    (F : InvariantForm (SymmetricAlgebra.evenGrading k (Dual k h)) G)
    (P : M.Realization k h) (cs : CoxeterSystem M W) (x : W) (ρ : Dual k h) : Prop :=
  (∀ s, 0 < ρ (P.coroot s)) ∧
  (Nontrivial G.bimod ∧
    (∀ e : G.commBimod →ₗ[SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)]
      G.commBimod, e ∘ₗ e = e → (∀ i, ∀ m ∈ G.grading i, e m ∈ G.grading i) →
        e = 0 ∨ e = LinearMap.id) ∧
    (∀ ω, cs.IsReduced ω → cs.wordProd ω = x → P.IsGradedSummand cs G ω 0) ∧
    ∀ (ω : List B) (d : ℤ), ω.length < cs.length x → ¬P.IsGradedSummand cs G ω d) ∧
  (∃ c ∈ G.grading (-(cs.length x : ℤ)), c ∉ G.rightPositive) ∧
    ∀ c ∈ G.grading (-(cs.length x : ℤ)), c ∉ G.rightPositive →
      0 < SymmetricAlgebra.algebraMapInv (F.form c
        (((SymmetricAlgebra.ι k (Dual k h) ρ ^ cs.length x) ⊗ₜ[k]
          (1 : (SymmetricAlgebra k (Dual k h))ᵐᵒᵖ)) • c))

end Bimodule.InvariantForm

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*}
  [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝓠" => FractionRing (SymmetricAlgebra k (Dual k h))
local notation "𝓗" => cs.iwahoriHeckeAlgebra
  (CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1) fun _ _ _ ↦ rfl)

/-- Base change on the right, `R ⊗ R → R ⊗ Q`, `Q = Frac(R)`.
See more: Elias–Williamson, *Soergel calculus*, §3.6, prose.
Catalogue: rt-con-bsbim-q-sbim-q-stdbim-q-localization-functor. -/
def localizationRingHom : 𝓡 ⊗[k] 𝓡 →+* 𝓡 ⊗[k] 𝓠 :=
  (Algebra.TensorProduct.map (AlgHom.id k 𝓡) (IsScalarTower.toAlgHom k 𝓡 𝓠)).toRingHom

/-- `BSBim_Q`: the `(R, Q)`-bimodules isomorphic to a finite direct sum `⨁ᵢ BS(xᵢ) ⊗_R Q` (the
empty sum `0` included; that they are `Q`-bimodules is a result), `BS(x)` in Canon's quotient
presentation `Realization.BottSamelson` (the summands of `SC²`).
See more: Elias–Williamson, *Soergel calculus*, §3.6, prose.
Catalogue: rt-con-bsbim-q-sbim-q-stdbim-q-localization-functor. -/
def IsLocalizedBottSamelson : ObjectProperty (ModuleCat.{u} (𝓡 ⊗[k] 𝓠)) := fun N ↦
  ∃ (n : ℕ) (x : Fin n → List B), Nonempty (N ≅ ⨁ fun i ↦
    (ModuleCat.extendScalars (localizationRingHom (k := k) (h := h))).obj
      (ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.BottSamelson cs (x i))))

/-- `StdBim_Q`: the `(R, Q)`-bimodules isomorphic to a finite direct sum `⨁ᵢ Q_{xᵢ}`,
`Q_x = R_x ⊗_R Q`.
See more: Elias–Williamson, *Soergel calculus*, §3.6, prose.
Catalogue: rt-con-bsbim-q-sbim-q-stdbim-q-localization-functor. -/
def IsLocalizedStandard : ObjectProperty (ModuleCat.{u} (𝓡 ⊗[k] 𝓠)) := fun N ↦
  ∃ (n : ℕ) (x : Fin n → W), Nonempty (N ≅ ⨁ fun i ↦
    (ModuleCat.extendScalars (localizationRingHom (k := k) (h := h))).obj
      (P.gradedStandardBimodule cs (x i) 0).commBimod)

/-- `SBim_Q = Kar(BSBim_Q)`.
See more: Elias–Williamson, *Soergel calculus*, §3.6, prose.
Catalogue: rt-con-bsbim-q-sbim-q-stdbim-q-localization-functor. -/
abbrev LocalizedSBim : Type _ := Karoubi (P.IsLocalizedBottSamelson cs).FullSubcategory

/-- Localization `SBim = Kar(SC²) → SBim_Q`: on `SC²` (Canon's `BottSamelsonSum`, finite sums of
shifted `BS(xₐ)(nₐ)`, degree-`0` maps), `⨁ₐ BS(xₐ)(nₐ) ↦ ⨁ₐ BS(xₐ) ⊗_R Q`, forgetting the shifts
through the carrier (`- ⊗_R Q` preserves finite biproducts), extended to Karoubi envelopes.
See more: Elias–Williamson, *Soergel calculus*, §3.6, prose.
Catalogue: rt-con-bsbim-q-sbim-q-stdbim-q-localization-functor. -/
def localizationFunctor : Karoubi (P.BottSamelsonSum cs) ⥤ P.LocalizedSBim cs :=
  (functorExtension₂ _ _).obj <| ObjectProperty.lift _
    (({ obj X := ModuleCat.of (𝓡 ⊗[k] 𝓡) X.Carrier
        map f := ModuleCat.ofHom f.1 } : P.BottSamelsonSum cs ⥤ ModuleCat.{u} (𝓡 ⊗[k] 𝓡)) ⋙
      ModuleCat.extendScalars (localizationRingHom (k := k) (h := h)))
    fun X ↦ by
      let e := (Fintype.equivFin X.ι).symm
      have := preservesBiproduct_of_preservesCoproduct
        (ModuleCat.extendScalars (localizationRingHom (k := k) (h := h)))
        (f := fun i ↦ ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.BottSamelson cs (X.word (e i))))
      exact ⟨_, fun i ↦ X.word (e i), ⟨(ModuleCat.extendScalars _).mapIso
        ((LinearEquiv.piCongrLeft (𝓡 ⊗[k] 𝓡) (fun a ↦ P.BottSamelson cs (X.word a))
          e).symm.toModuleIso ≪≫ (ModuleCat.biproductIsoPi fun i ↦
          ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.BottSamelson cs (X.word (e i)))).symm) ≪≫
        (ModuleCat.extendScalars _).mapBiproduct _⟩⟩

namespace DiagrammaticHeckeModel

variable {P cs} (D : P.DiagrammaticHeckeModel.{_, w} cs)

/-- `R₊ · Hom(X, Y)`: the span of `f ↦ r f` (a box `r` on the left), `r` in the augmentation ideal.
See more: Elias–Williamson, *Soergel calculus*, Definition 6.23.
Catalogue: rt-def-diagrammatic-character. -/
def augmentationMultiples (X Y : D.C) : Submodule k (X ⟶ Y) :=
  Submodule.span k {φ | ∃ (r : 𝓡) (f : X ⟶ Y), SymmetricAlgebra.algebraMapInv r = 0 ∧
    φ = (λ_ X).inv ≫ (D.gens.box r : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ X ≫ (λ_ X).hom ≫ f}

/-- `grk_R (N / L) = Σᵢ dim_k (Nⁱ / Nⁱ ∩ (R₊ Hom + L)) vⁱ` for `L ⊆ N ⊆ Hom(X, Y)`, `Nⁱ = N ∩ Homⁱ`
for the grading `G` of `D` (Canon's `DiagrammaticHeckeModel.Grading`).
See more: Elias–Williamson, *Soergel calculus*, Definition 6.23.
Catalogue: rt-def-diagrammatic-character. -/
def gradedRank (G : D.Grading) {X Y : D.C} (N L : Submodule k (X ⟶ Y)) : ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (Nat.castRingHom ℤ) <| multiplicityPoly fun i ↦
    finrank k (↥(N ⊓ G.deg X Y i) ⧸
      (D.augmentationMultiples X Y ⊔ L).comap (N ⊓ G.deg X Y i).subtype)

/-- The diagrammatic character `ch(B(m)) = vᵐ Σ_w grk Hom_{Kar(D^{≥w})}(B, B_w) H_w` of an object
`(X(m), e)` of `Karoubi G.Shifted` (`e` of degree `0`), `B = (X, e)`, `B_w` of the chosen reduced
word of `w`: `Hom = {f | e f ≡ f} / LL_{≱w}`. It is defined on `Karoubi G.Shifted` rather than on
`KaroubiEnvelope G = Karoubi (Mat_ G.Shifted)`: the `B_w` are objects there, and on a formal sum
`ch` would need the graded rank of a product of Hom spaces; additivity of `ch` is a result.
See more: Elias–Williamson, *Soergel calculus*, Definition 6.23.
Catalogue: rt-def-diagrammatic-character. -/
def diagrammaticCharacter (G : D.Grading) (X : Karoubi G.Shifted) : 𝓗 :=
  (T X.X.shift : ℤ[T;T⁻¹]) • ∑ᶠ w : W, D.gradedRank G
      ((D.cellularIdeal {y | ¬cs.BruhatLE w y} (isBruhatIdeal_compl_ge cs w) X.X.obj
        (D.word (cs.exists_isReduced w).choose)).comap
        (Linear.leftComp k _ X.p.1 - LinearMap.id))
      (D.cellularIdeal {y | ¬cs.BruhatLE w y} (isBruhatIdeal_compl_ge cs w) X.X.obj
        (D.word (cs.exists_isReduced w).choose)) •
    cs.iwahoriHeckeStandard _ w

/-- `X ∈ Kar(D)` (`Karoubi G.Shifted`: idempotent of degree `0`, degree-`0` maps) is `B_w`: it is
indecomposable (`X ≠ 0`, only idempotents `0`, `1`); it is a summand of `B_ω` (unshifted) for
every reduced word `ω` of `w`; and it is a summand of no shift `B_ω(d)` with `ℓ(ω) < ℓ(w)`.
See more: Elias–Williamson, *Soergel calculus*, Remark 3.17.
See more: Williamson, *Schubert calculus and torsion explosion*, §2, unnumbered.
Catalogue: rt-def-p-canonical-basis. -/
def IsIndecomposableSummand (G : D.Grading) (w : W) (X : Karoubi G.Shifted) : Prop :=
  (¬IsZero X ∧ ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) ∧
    (∀ ω, cs.IsReduced ω → w = cs.wordProd ω →
      Nonempty (Retract X ((toKaroubi _).obj (⟨D.word ω, 0⟩ : G.Shifted)))) ∧
    ∀ (ω : List B) (d : ℤ), ω.length < cs.length w →
      IsEmpty (Retract X ((toKaroubi _).obj (⟨D.word ω, d⟩ : G.Shifted)))

/-- `(Σ aᵢ bᵢ, Σ cⱼ bⱼ) = Σ āᵢ cⱼ grk Hom(B_i, B_j)` on `ℤ[v^±]⟨b_s⟩ = ℤ[v^±][FreeMonoid S]`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 43, prose (unnumbered).
Catalogue: rt-def-semilinear-product-free-algebra-b-i-induced-hom-spaces-dc1. -/
def semilinearProduct (G : D.Grading) (a c : MonoidAlgebra ℤ[T;T⁻¹] (FreeMonoid B)) :
    ℤ[T;T⁻¹] :=
  a.coeff.sum fun i x ↦ c.coeff.sum fun j y ↦
    invert x * y * D.gradedRank G (X := D.word i.toList) (Y := D.word j.toList) ⊤ ⊥

end DiagrammaticHeckeModel

end CoxeterMatrix.Realization

namespace CoxeterMatrix.Realization.DiagrammaticHeckeModel

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k] [AddCommGroup h]
  [Module k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

/-- `b = ᵖH_w = ch(B_w)`, the p-canonical basis element of `w`, for a balanced, Demazure surjective
realization over a field `k` of characteristic `p`. Here `B_w` is an object of the Karoubi envelope
of the diagrammatic category (`GraphCategory`: graphs modulo the relations), with formal shifts,
graded by the degrees of graphs.
See more: Elias–Williamson, *Soergel calculus*, Remark 3.17.
See more: Williamson, *Schubert calculus and torsion explosion*, §2, unnumbered.
Catalogue: rt-def-p-canonical-basis. -/
@[nolint unusedArguments]
def IsPCanonicalBasisElement (_hb : P.IsBalanced) (hd : P.IsDemazureSurjective) (w : W)
    (b : cs.iwahoriHeckeAlgebra
      (CoxeterMatrix.HeckeParameters.lusztig (fun _ ↦ -1) fun _ _ _ ↦ rfl)) : Prop :=
  ∃ X : Karoubi (ComplementaryLemmas.GraphCategory.grading P cs hd).Shifted,
    (ComplementaryLemmas.GraphCategory.model P cs hd).IsIndecomposableSummand _ w X ∧
      (ComplementaryLemmas.GraphCategory.model P cs hd).diagrammaticCharacter _ X = b

/-- The characteristic `p` of the field `k` occurs as torsion: `ᵖH_x ≠ H̲_x = Σ_y p̄_{y,x} H_y`
(Soergel's normalisation) for some `x`.
See more: Williamson, *Schubert calculus and torsion explosion*, §2, unnumbered.
Catalogue: rt-def-p-torsion-intersection-cohomology-schubert-varieties. -/
def HasTorsion (hb : P.IsBalanced) (hd : P.IsDemazureSurjective) : Prop :=
  ∃ x b, IsPCanonicalBasisElement P cs hb hd x b ∧ b ≠ ∑ᶠ y ∈ {y | cs.BruhatLE y x},
    invert (cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) y x) • cs.iwahoriHeckeStandard _ y

end CoxeterMatrix.Realization.DiagrammaticHeckeModel
