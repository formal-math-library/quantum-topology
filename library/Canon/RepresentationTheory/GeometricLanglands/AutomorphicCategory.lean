import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Canon.ClassicalLanglands.AlgebraicStack
import Canon.RepresentationTheory.GeometricLanglands.BunG.DeterminantLine
import Canon.RepresentationTheory.GeometricLanglands.NilpotentSheaf
import Canon.RepresentationTheory.GeometricLanglands.LocSys.Spectral
import Canon.RepresentationTheory.Lie.BrylinskiKostant
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

universe w v u

open CategoryTheory Limits Opposite Pseudofunctor TensorProduct Polynomial

noncomputable section

namespace ComplementaryLemmas.Gerbe

open AlgebraicGeometry

/-- The map `f : T' → T` covers the point `t` in the fppf topology: it is flat and locally of finite
presentation, and `t` lies in its image. -/
structure CoversPoint {S : Scheme.{u}} {T' T : Over S} (f : T' ⟶ T) (t : T.left) : Prop where
  flat : Flat f.left
  locallyOfFinitePresentation : LocallyOfFinitePresentation f.left
  mem_range : t ∈ Set.range f.left.base

end ComplementaryLemmas.Gerbe

namespace ComplementaryLemmas.HiggsWeight

open AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory AddMonObj

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}

variable (p A) in
/-- The category of Higgs bundles over connected test schemes. -/
abbrev ConnectedFamily : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun a : HiggsStack p A => ConnectedSpace a.toBun.base.left

/-- The torsor has a section and the Higgs field is `0`. -/
def IsTrivial (a : HiggsStack p A) : Prop :=
  (∃ s : (Over.pullback p).obj a.toBun.base ⟶ a.toBun.torsor.tot, s ≫ a.toBun.torsor.proj = 𝟙 _) ∧
    a.sec = toUnit _ ≫ ζ[A.tot]

end ComplementaryLemmas.HiggsWeight

namespace AlgebraicGeometry

open ComplementaryLemmas.Gerbe ComplementaryLemmas.HiggsWeight

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}

/-- The sheaf-theoretic setting of an automorphic category: Betti, de Rham or étale.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.12.1, unnumbered.
Catalogue: rt-def-automorphic-sheaves-bun-g. -/
inductive Bun.SheafSetting
  /-- Betti: sheaves of `ℂ`-vector spaces in the complex topology. -/
  | betti
  /-- de Rham: D-modules. -/
  | deRham
  /-- Étale: ind-constructible sheaves of `k`-vector spaces. -/
  | etale

/-- `Aut(Bun_G) ⊆ Shv(Bun_G)` in the setting `s` (`E` the ambient category of that setting):
`AUT_B = SHV^B_N` and `AUT_et = SHV^cons_N` (nilpotent singular support), `AUT_dR = SHV_dR`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.12.1, unnumbered.
Catalogue: rt-def-automorphic-sheaves-bun-g. -/
def Bun.Sheaves.automorphic {U : ObjectProperty (Bun p 𝒢)} (E : Bun.Sheaves.{w, v} p A U) :
    Bun.SheafSetting → ObjectProperty E.Shv
  | .betti => E.nilpotent
  | .deRham => ⊤
  | .etale => E.nilpotent

set_option linter.checkUnivs false in
variable (p 𝒢) in
/-- A `μ₂`-gerbe over `Bun_𝒢^dR`, for `2` invertible on `S`: a category fibred in groupoids over
`Bun_𝒢^dR` such that, fppf-locally on the test scheme, every point of `Bun_𝒢^dR` has a lift, two
lifts of isomorphic points are isomorphic over that isomorphism, and the automorphisms of a lift
over the identity are exactly the two elements `±1` of `μ₂`, naturally in the lift. Descent is not
asked: the category stands for its associated stack, which has the same crystals.
Convention: the gerbe is given by a fibred category whose associated stack it is, so objects and morphisms need not glue; as `2` is invertible, locally for the fppf topology and for the étale one mean the same.
See more: glc-i-construction-functor, §1.1.4 (previewed in §0.1.1).
See more: glc-v-multiplicity-one, §0.1.1.
See more: glc-ii-kac-moody-fle, §0.1.1, unnumbered (synopsis after Theorem 0.1.2).
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
structure Bun.MuTwoGerbe where
  /-- The total category of the gerbe. -/
  Obj : Type w
  [category : Category.{v} Obj]
  /-- The projection to `Bun_𝒢^dR`. -/
  proj : Obj ⥤ Bun.DeRham p 𝒢
  isFiberedInGroupoids : proj.IsFiberedInGroupoids
  /-- The automorphism `-1 ∈ μ₂` of each object. -/
  sign (g : Obj) : g ⟶ g
  sign_sign (g : Obj) : sign g ≫ sign g = 𝟙 g
  sign_natural {g h : Obj} (f : g ⟶ h) : f ≫ sign h = sign g ≫ f
  proj_sign (g : Obj) : proj.map (sign g) = 𝟙 (proj.obj g)
  /-- `-1 ≠ 1` over every nonempty test scheme. -/
  sign_ne (g : Obj) (hg : Nonempty (proj.obj g).base.left) : sign g ≠ 𝟙 g
  /-- Near each point `t` of the test scheme, an automorphism over the identity is `1` or `-1`. -/
  exists_eq_or_eq_sign {g : Obj} (e : g ⟶ g) (he : proj.map e = 𝟙 (proj.obj g))
    (t : (proj.obj g).base.left) : ∃ (h : Obj) (f : h ⟶ g),
      CoversPoint (Bun.DeRham.toBase.map (proj.map f)) t ∧ (f ≫ e = f ∨ f ≫ e = f ≫ sign g)
  /-- Near each point `t` of its test scheme, a point `a` of `Bun_𝒢^dR` has a lift. -/
  exists_lift (a : Bun.DeRham p 𝒢) (t : a.base.left) : ∃ (g : Obj) (f : proj.obj g ⟶ a),
    CoversPoint (Bun.DeRham.toBase.map f) t
  /-- Near each point `t` of the test scheme, an isomorphism of the images of `g₁` and `g₂` lifts. -/
  exists_iso_lift {g₁ g₂ : Obj} (e : proj.obj g₁ ≅ proj.obj g₂) (t : (proj.obj g₁).base.left) :
    ∃ (g : Obj) (f₁ : g ⟶ g₁) (f₂ : g ⟶ g₂), proj.map f₁ ≫ e.hom = proj.map f₂ ∧
      CoversPoint (Bun.DeRham.toBase.map (proj.map f₁)) t

attribute [instance] Bun.MuTwoGerbe.category

/-- A half-twisted crystal (an object of the heart of `D-mod_{1/2}(Bun_G)`): a quasi-coherent
crystal on the gerbe `𝔊` on which `-1 ∈ μ₂` acts by `-1`.
See more: glc-i-construction-functor, §1.1.4 (previewed in §0.1.1).
See more: glc-v-multiplicity-one, §0.1.1.
See more: glc-ii-kac-moody-fle, §0.1.1, unnumbered (synopsis after Theorem 0.1.2).
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
structure Bun.TwistedCrystal (𝔊 : Bun.MuTwoGerbe.{w, v} p 𝒢) extends
    CartesianModule (𝔊.proj ⋙ Bun.DeRham.toBase) where
  isQuasicoherent (g : 𝔊.Obj) : SheafOfModules.IsQuasicoherent
    (R := ((Over.pullback (𝟙 S)).obj (functor.obj g).base).left.ringCatSheaf) (functor.obj g).fiber
  sign_acts (g : 𝔊.Obj) : functor.map (𝔊.sign g) =
    letI : Preadditive ((relativeModules (𝟙 S)).obj ⟨op (functor.obj g).base⟩) :=
      inferInstanceAs (Preadditive ((Over.pullback (𝟙 S)).obj (functor.obj g).base).left.Modules)
    CoGrothendieck.Hom.mk (𝟙 _) (-CoGrothendieck.Hom.fiber (𝟙 (functor.obj g)))

namespace Bun.TwistedCrystal

variable {𝔊 : Bun.MuTwoGerbe.{w, v} p 𝒢}

/-- A morphism of half-twisted crystals: maps `M_g → N_g` of modules over the identity of each
test scheme, natural in `g ∈ 𝔊` (so compatible with `-1 ∈ μ₂`).
See more: glc-i-construction-functor, §1.1.4 (previewed in §0.1.1).
See more: glc-v-multiplicity-one, §0.1.1.
See more: glc-ii-kac-moody-fle, §0.1.1, unnumbered (synopsis after Theorem 0.1.2).
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
@[ext]
structure Hom (M N : Bun.TwistedCrystal 𝔊) where
  /-- The natural maps `M_g → N_g`. -/
  hom : M.functor ⟶ N.functor
  over : Functor.whiskerRight hom (CoGrothendieck.forget _) =
    eqToHom (M.functor_forget.trans N.functor_forget.symm)

/-- The category of half-twisted crystals on `𝔊` (the heart of `D-mod_{1/2}(Bun_G)`).
See more: glc-i-construction-functor, §1.1.4 (previewed in §0.1.1).
See more: glc-v-multiplicity-one, §0.1.1.
See more: glc-ii-kac-moody-fle, §0.1.1, unnumbered (synopsis after Theorem 0.1.2).
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
instance category : Category (Bun.TwistedCrystal 𝔊) where
  Hom := Hom
  id M := ⟨𝟙 _, by rw [Functor.whiskerRight_id']; exact (eqToHom_refl _ _).symm⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Functor.whiskerRight_comp, f.over, g.over, eqToHom_trans]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

end Bun.TwistedCrystal

variable (p A) in
/-- The weight filtration `W₀ = Higgs ⊇ W₋₁ = Higgs⁰ ⊇ W₋₂ = BZ(G) ⊇ 0` of the Higgs stack. `Higgs⁰`
is the neutral component, that of the trivial torsor with Higgs field `0`, and `BZ(G)` is given by
its automorphisms of each Higgs bundle: those by which the centre of `𝒢` acts. So both fields are
determined. `Gr₀` is the set of components of `Higgs`, which is `π₁(G)` by a theorem, and
`Gr₋₁ = Higgs⁰/BZ(G)`; that it is an abelian variety over `B - Δ` is not recorded.
See more: donagi-pantev-langlands-hitchin, §5.2, unnumbered.
Catalogue: rt-def-weight-filtration-higgs-stack-generalized-1-motive. -/
structure HiggsStack.WeightFiltration where
  /-- `W₋₁ Higgs = Higgs⁰`. -/
  neutral : ObjectProperty (HiggsStack p A)
  /-- Over a connected test scheme, `Higgs⁰` consists of the Higgs bundles that are joined to a
  trivial one by Higgs bundles over connected test schemes; it is tested on connected schemes. -/
  neutral_iff (a : HiggsStack p A) : neutral a ↔ ∀ b : ConnectedFamily p A, Nonempty (b.obj ⟶ a) →
    ∃ c : ConnectedFamily p A, IsTrivial c.obj ∧ Zigzag c b
  /-- `W₋₂ Higgs = BZ(G)`, by its automorphisms of each Higgs bundle. -/
  central (a : HiggsStack p A) : Subgroup (Aut a)
  /-- They are the translations `x ↦ z(π(x)) x` by the sections `z` of the centre of `𝒢`. -/
  mem_central_iff {a : HiggsStack p A} (e : Aut a) : e ∈ central a ↔
    Bun.Hom.base e.hom.1 = 𝟙 a.toBun.base ∧
      ∃ z ∈ (GroupScheme.center 𝒢).obj (op ((Over.pullback p).obj a.toBun.base)),
        Bun.Hom.tot e.hom.1 = (a.toBun.torsor.proj ≫ z) • 𝟙 a.toBun.torsor.tot

end AlgebraicGeometry

namespace ComplementaryLemmas.RegularCentralizer

variable {ι X Λ : Type*} [AddCommGroup X] [AddCommGroup Λ] (P : RootDatum ι X Λ) {R : Type*}
  [CommRing R]

/-- The Weyl group of a root datum acting on the cocharacter lattice `Λ`: the reflection `s_α` is
`l ↦ l - α(l) α^∨`. -/
def weylRep : Representation ℤ P.weylGroup Λ where
  toFun w := (RootPairing.Equiv.coweightEquiv P P (w⁻¹ : P.weylGroup)).toLinearMap
  map_one' := by ext; simp
  map_mul' v w := by
    ext
    simp [RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.coweightEquiv_comp_toLin]

/-- The ideal `(s_α r - r)` of the ramification divisor `D_α`, the subscheme of `Spec R` fixed by
the reflection `s_α`, for an action `σ` of the Weyl group on `R`. -/
def ramificationIdeal (σ : P.weylGroup →* RingAut R) (i : ι) : Ideal R :=
  Ideal.span (Set.range fun r : R => σ (RootPairing.weylGroup.ofIdx P i) r - r)

/-- The value `α(t)|_{D_α}`, an invertible function on the ramification divisor `D_α`, of a section
`t` of the torus over `Spec R`. -/
def rootValue (σ : P.weylGroup →* RingAut R) (i : ι) :
    Λ ⊗[ℤ] Additive Rˣ →ₗ[ℤ] Additive (R ⧸ ramificationIdeal P σ i)ˣ :=
  (TensorProduct.lid ℤ _).toLinearMap ∘ₗ TensorProduct.map (P.root' i) (MonoidHom.toAdditive
    (Units.map (Ideal.Quotient.mk (ramificationIdeal P σ i)).toMonoidHom)).toIntLinearMap

end ComplementaryLemmas.RegularCentralizer

namespace AlgebraicGeometry

open ComplementaryLemmas.RegularCentralizer

variable {W : Type*} [Group W] {Λ : Type*} [AddCommGroup Λ] {R : Type*} [CommRing R]

/-- `T̄(U) = (Λ ⊗ 𝒪^×(p⁻¹U))^W`, the larger sheaf of all invariant sections: `R = Γ(p⁻¹U, 𝒪)` with
the `W`-action `σ` of the cameral cover and `ρ` the Weyl action on the cocharacter lattice `Λ`.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered, p. 18.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
def regularCentralizerBarSections (ρ : Representation ℤ W Λ) (σ : W →* RingAut R) :
    Submodule ℤ (Λ ⊗[ℤ] Additive Rˣ) :=
  iInf fun w : W => LinearMap.eqLocus (TensorProduct.map (ρ w)
    (MonoidHom.toAdditive (Units.map (σ w).toMonoidHom)).toIntLinearMap) LinearMap.id

/-- `T(U) = {t ∈ T̄(U) : α(t)|_{D_α} = 1 for every root α}`, the sheaf of regular centralizers of the
group with root datum `P` (cocharacter lattice `Λ`): `R = Γ(p⁻¹U, 𝒪)` with the action `σ` of the
Weyl group on the cameral cover, and `D_α` the ramification divisor of `α`. For `2 ∈ Rˣ` it is
Ngô's `AlgebraicGroup.jFlat`, which asks `α(t(x)) ≠ -1` at the geometric points `x` of `D_α`.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered, p. 18.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
def regularCentralizerSections {ι X : Type*} [AddCommGroup X] (P : RootDatum ι X Λ)
    (σ : P.weylGroup →* RingAut R) : Submodule ℤ (Λ ⊗[ℤ] Additive Rˣ) :=
  regularCentralizerBarSections (weylRep P) σ ⊓ iInf fun i : ι => LinearMap.ker (rootValue P σ i)

end AlgebraicGeometry

namespace GeometricLanglands

/-- `suppˣ(M) ⊆ ǧ*/(Ǧ × 𝔾_m)`, as a conical closed subset of `Spec A = ǧ*` (`𝒜 i = Sym^i ǧ`):
the coarse support of `oblv(M)`, `oblv : D-mod(Bun_G) → D-mod(Bun_G) ⊗_{Rep(Ǧ)} Vect`, under the
action `φ` of `Sym(ǧ[-2])` from the Hecke functors at `x` (Corollary 12.4.6).
See more: arinkin-gaitsgory-singular-support, §12.8.3, unnumbered.
Catalogue: rt-def-support-supp-d-module-bung-point-x. -/
def supportAtPoint {A : Type*} [CommRing A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜]
    {D : Type*} [Category D] {E : Type*} [Category E] [Preadditive E] [HasShift E ℤ]
    (φ : EvenCentralAction 𝒜 E) (oblv : D ⥤ E) (M : D) : Set (PrimeSpectrum A) :=
  φ.coarseSupport (oblv.obj M)

end GeometricLanglands

namespace LieModule

variable (K L M : Type*) [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M]

/-- `P_μ(V, q) = Σ_{i ≥ 0} q^{2i} dim(V_i(μ)/V_{i-1}(μ))`, `V_i(μ) = V(μ) ∩ ker N^{i+1}`,
`V_{-1}(μ) = 0`; the terms vanish for `i ≥ dim V`.
See more: ginzburg-perverse-loop-group, (1.11.1), pp. 22-23.
Catalogue: rt-not-poincar-polynomial-nilpotent-weight-filtration. -/
def nilpotentPoincarePolynomial (H : LieSubalgebra K L) (χ : H → K) (N : L) : ℤ[X] :=
  let F := brylinskiKostantWeightFiltration K L M H χ N
  ∑ i ∈ Finset.range (Module.finrank K M), C ((Module.finrank K (F i) : ℤ) -
    if i = 0 then 0 else (Module.finrank K (F (i - 1)) : ℤ)) * X ^ (2 * i)

end LieModule
