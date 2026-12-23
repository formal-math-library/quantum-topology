import Canon.RepresentationTheory.GeometricLanglands.AutomorphicCategory
import Canon.AlgebraicGeometry.Group.Reductive.RegularCentralizer
import Canon.Lemmas.ComplementaryLemmas.Gerbe.ProductWithGroup
import Canon.Lemmas.ComplementaryLemmas.HiggsWeight.CentralAutomorphisms
import Canon.Lemmas.ComplementaryLemmas.HiggsWeight.SpecialLinearCentre
import Canon.Lemmas.ComplementaryLemmas.RegularCentralizer.LineAction
import Canon.Lemmas.FoundationalLemmas.Isocrystal.CocharacterTorsion
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

universe w v u

open CategoryTheory Limits Opposite
open Pseudofunctor TensorProduct Polynomial

noncomputable section

/-- `ℤˣ = W(SL₂)` acting on the cocharacter lattice `ℤ` by sign. -/
def automorphicSignRep :
    Representation ℤ ℤˣ ℤ :=
  (algebraMap ℤ (Module.End ℤ ℤ)).toMonoidHom.comp
    (Units.coeHom ℤ)

/-- The unit `2 ∈ ℚˣ`. -/
def automorphicTwoUnit : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- `N = E₁₂ : (a, b) ↦ (b, 0)` on `ℚ²`. -/
def shiftN :
    Module.End ℚ (ℚ × ℚ) :=
  LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

/-- The sign representation multiplies by the sign. -/
theorem signRep_apply (ε : ℤˣ) (k : ℤ) :
    automorphicSignRep ε k = (ε : ℤ) * k :=
  rfl

/-- The empty set is conical closed (the zero locus of `1`). -/
theorem isConicalClosed_empty {R : Type*} [CommRing R]
    {𝒜 : ℕ → AddSubgroup R} [GradedRing 𝒜] :
    PrimeSpectrum.IsConicalClosed 𝒜 ∅ := by
  refine ⟨{1}, ?_, ?_⟩
  · intro r hr
    refine ⟨0, ?_⟩
    rw [Set.mem_singleton_iff.1 hr]
    exact SetLike.GradedOne.one_mem
  · exact (PrimeSpectrum.zeroLocus_empty_of_one_mem (Set.mem_singleton 1)).symm

attribute [local instance 100]
  LieRing.ofAssociativeRing

/-- The weight space of the zero weight of the zero subalgebra is everything. -/
theorem weightSpace_bot_eq_top :
    (LieModule.weightSpace (ℚ × ℚ)
        (0 : (⊥ : LieSubalgebra ℚ (Module.End ℚ (ℚ × ℚ))) → ℚ) : Submodule ℚ (ℚ × ℚ)) =
      ⊤ := by
  refine eq_top_iff.2 fun m _ => ?_
  show m ∈ LieModule.weightSpace (ℚ × ℚ) _
  rw [LieModule.mem_weightSpace]
  rintro ⟨z, hz⟩
  obtain rfl : z = 0 := by rwa [LieSubalgebra.mem_bot] at hz
  simp only [Pi.zero_apply, zero_smul, zero_lie,
    LieSubalgebra.coe_bracket_of_module]

/-- `ker E₁₂` is a line. -/
theorem finrank_ker_shiftN :
    Module.finrank ℚ (LinearMap.ker shiftN) = 1 := by
  have hrange : LinearMap.ker shiftN = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := by
    rw [shiftN,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 LinearMap.inl_injective),
      LinearMap.ker_snd]
  rw [hrange]
  exact (LinearEquiv.ofInjective (LinearMap.inl ℚ ℚ ℚ)
    LinearMap.inl_injective).finrank_eq.symm.trans (Module.finrank_self ℚ)

/-- `E₁₂² = 0`. -/
theorem shiftN_sq :
    shiftN ^ 2 = 0 := by
  rw [pow_two]
  ext <;>
    simp only [shiftN, Module.End.mul_apply, Function.comp_apply, LinearMap.coe_comp,
      LinearMap.coe_snd, LinearMap.coe_inl, LinearMap.coe_inr, LinearMap.zero_apply,
      LinearMap.zero_comp, Prod.snd_zero, Prod.fst_zero]

/-- `dim ℚ² = 2`. -/
theorem finrank_prod_rat :
    Module.finrank ℚ (ℚ × ℚ) = 2 := by
  norm_num [Module.finrank_prod, Module.finrank_self]

namespace AlgebraicGeometry

variable {Y B : Scheme.{u}} {q : Y ⟶ B}
variable {G : Over Y} [GrpObj G] {V : HiggsCoefficient q G}

section Automorphic

variable {P : ObjectProperty (Bun q G)} (D : Bun.Sheaves.{w, v} q V P)

/-- `AUT_dR = SHV_dR`: in the de Rham setting every sheaf is automorphic.
Catalogue: rt-def-automorphic-sheaves-bun-g. -/
theorem Bun.Sheaves.automorphic_deRham (K : D.Shv) :
    D.automorphic .deRham K :=
  True.intro

/-- Zero objects are automorphic in every setting (`SS(0) = ∅ ⊆ Nilp`).
Catalogue: rt-def-automorphic-sheaves-bun-g. -/
theorem Bun.Sheaves.automorphic_of_isZero (c : Bun.SheafSetting) {K : D.Shv}
    (hK : IsZero K) : D.automorphic c K := by
  have hcone : D.nilpotent K := by
    intro x hx
    rw [D.singSupp_of_isZero hK] at hx
    exact False.elim hx
  cases c
  · exact hcone
  · trivial
  · exact hcone

/-- A sheaf whose singular support leaves `Nilp` is not Betti-automorphic.
Catalogue: rt-def-automorphic-sheaves-bun-g. -/
theorem Bun.Sheaves.not_automorphic_betti {K : D.Shv} {x : HiggsStack q V}
    (hx : D.singSupp K x) (hout : ¬ globalNilpotentCone q V x) :
    ¬ D.automorphic .betti K := by
  intro hK
  have hcone : D.nilpotent K := hK
  exact hout (hcone x hx)

end Automorphic

section Twisted

variable {𝔛 : Bun.MuTwoGerbe.{w, v} q G}

/-- `-1 ∈ μ₂` is an automorphism of each object of the gerbe.
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
theorem Bun.MuTwoGerbe.isIso_sign (x : 𝔛.Obj) : IsIso (𝔛.sign x) :=
  ⟨⟨𝔛.sign x, 𝔛.sign_sign x, 𝔛.sign_sign x⟩⟩

/-- `-1 ∈ μ₂` lies over the identity of the test scheme.
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
theorem Bun.MuTwoGerbe.toBase_map_sign (x : 𝔛.Obj) :
    (𝔛.proj ⋙ Bun.DeRham.toBase).map (𝔛.sign x) = 𝟙 _ := by
  rw [CategoryTheory.Functor.comp_map, 𝔛.proj_sign,
    CategoryTheory.Functor.map_id]
  rfl

/-- The fibres of a `μ₂`-gerbe are groupoids: a map over an isomorphism is an isomorphism.
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
theorem Bun.MuTwoGerbe.isIso_of_isIso_proj {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X}
    [GrpObj 𝒢] {𝔊 : Bun.MuTwoGerbe.{w, v} p 𝒢} {g h : 𝔊.Obj} (f : g ⟶ h)
    [IsIso (𝔊.proj.map f)] : IsIso f :=
  have := 𝔊.isFiberedInGroupoids.isStronglyCartesian f
  CategoryTheory.Functor.IsStronglyCartesian.isIso_of_base_isIso 𝔊.proj (𝔊.proj.map f) f

/-- Every automorphism over the identity of an object of a `μ₂`-gerbe has trivial square, locally on
the test scheme: `μ₄` does not act on a `μ₂`-gerbe.
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
theorem Bun.MuTwoGerbe.exists_comp_comp_self {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X}
    [GrpObj 𝒢] (𝔊 : Bun.MuTwoGerbe.{w, v} p 𝒢) {g : 𝔊.Obj}
    (e : g ⟶ g) (he : 𝔊.proj.map e = 𝟙 (𝔊.proj.obj g)) (t : (𝔊.proj.obj g).base.left) :
    ∃ (h : 𝔊.Obj) (f : h ⟶ g), t ∈ Set.range (Bun.DeRham.toBase.map (𝔊.proj.map f)).left.base ∧
      f ≫ e ≫ e = f := by
  obtain ⟨h, f, hf, h1 | h1⟩ := 𝔊.exists_eq_or_eq_sign e he t
  · exact ⟨h, f, hf.mem_range, by rw [← Category.assoc, h1, h1]⟩
  · refine ⟨h, f, hf.mem_range, ?_⟩
    rw [← Category.assoc, h1, Category.assoc, ← 𝔊.sign_natural, ← Category.assoc, h1,
      Category.assoc, 𝔊.sign_sign, Category.comp_id]

/-- A `μ₂`-gerbe over `Bun_𝒢^dR` is neither empty nor thin as soon as `Bun_𝒢^dR` has a point over a
nonempty test scheme: some object lifts it, and its automorphisms contain `𝟙 ≠ -1`.
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
theorem Bun.MuTwoGerbe.exists_not_subsingleton_end (b : Bun.DeRham q G)
    (y : b.base.left) : ∃ x : 𝔛.Obj, ¬ Subsingleton (x ⟶ x) := by
  obtain ⟨x, _, hcov⟩ := 𝔛.exists_lift b y
  obtain ⟨z, _⟩ := hcov.mem_range
  refine ⟨x, fun hthin => ?_⟩
  exact 𝔛.sign_ne x ⟨z⟩ (Subsingleton.elim _ _)

/-- On a half-twisted crystal `-1 ∈ μ₂` acts over the identity of the base.
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
theorem Bun.TwistedCrystal.base_map_sign (K : Bun.TwistedCrystal 𝔛) (x : 𝔛.Obj) :
    CoGrothendieck.Hom.base (K.functor.map (𝔛.sign x)) = 𝟙 _ := by
  have hsign := K.sign_acts x
  exact congrArg CoGrothendieck.Hom.base hsign

/-- A crystal pulled back from `Bun_𝒢^dR` is half-twisted only if `2 = 0` on its fibres.
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
theorem Bun.TwistedCrystal.fiber_add_self_of_untwisted (K : Bun.TwistedCrystal 𝔛)
    (L : CartesianModule (Bun.DeRham.toBase (p := q) (𝒢 := G)))
    (hKL : K.functor = 𝔛.proj ⋙ L.functor) (x : 𝔛.Obj) :
    CoGrothendieck.Hom.fiber (𝟙 (K.functor.obj x)) +
      CoGrothendieck.Hom.fiber (𝟙 (K.functor.obj x)) = 0 := by
  -- The pulled back crystal does not see `-1`, whereas the twist makes it act by a sign.
  have htriv : K.functor.map (𝔛.sign x) = 𝟙 _ := by
    rw [hKL]
    simp [𝔛.proj_sign]
  have hsign := K.sign_acts x
  rw [htriv, CoGrothendieck.Hom.ext_iff] at hsign
  obtain ⟨_, hneg⟩ := hsign
  simp only [eqToHom_refl, Category.comp_id] at hneg
  nth_rewrite 1 [hneg]
  exact neg_add_cancel _

end Twisted

end AlgebraicGeometry

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {p : X ⟶ S}
variable {𝒢 : Over X} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}

section Weight

open ComplementaryLemmas.HiggsWeight CartesianMonoidalCategory

variable (p A) in
/-- The weight filtration of the Higgs stack of any group scheme `𝒢`.
Catalogue: rt-def-weight-filtration-higgs-stack-generalized-1-motive. -/
def HiggsStack.weightFiltration : HiggsStack.WeightFiltration p A where
  neutral a := ∀ b : ConnectedFamily p A, Nonempty (b.obj ⟶ a) →
    ∃ c : ConnectedFamily p A, IsTrivial c.obj ∧ Zigzag c b
  neutral_iff _ := Iff.rfl
  central := centralSubgroup
  mem_central_iff _ := Iff.rfl

/-- The weight filtration is determined by the Higgs stack.
Catalogue: rt-def-weight-filtration-higgs-stack-generalized-1-motive. -/
theorem HiggsStack.WeightFiltration.subsingleton :
    Subsingleton (HiggsStack.WeightFiltration p A) where
  allEq := by
    rintro ⟨n, hn, c, hc⟩ ⟨n', hn', c', hc'⟩
    obtain rfl : n = n' := funext fun a => propext ((hn a).trans (hn' a).symm)
    obtain rfl : c = c' := funext fun a => Subgroup.ext fun e => (hc e).trans (hc' e).symm
    rfl

variable (Φ : HiggsStack.WeightFiltration p A)

/-- `Higgs⁰` is a substack: pullbacks of its Higgs bundles lie in it.
Catalogue: rt-def-weight-filtration-higgs-stack-generalized-1-motive. -/
theorem HiggsStack.WeightFiltration.neutral_of_hom {a b : HiggsStack p A} (f : a ⟶ b)
    (h : Φ.neutral b) : Φ.neutral a :=
  (Φ.neutral_iff a).2 fun c ⟨g⟩ => (Φ.neutral_iff b).1 h c ⟨g ≫ f⟩

/-- The pullback of a trivial torsor with Higgs field `0` is one. -/
theorem isTrivial_of_hom {a b : HiggsStack p A} (f : a ⟶ b) (h : IsTrivial b) : IsTrivial a := by
  obtain ⟨⟨s, hs⟩, h0⟩ := h
  refine ⟨⟨(Bun.Hom.isPullback f.1).lift ((Over.pullback p).map (Bun.Hom.base f.1) ≫ s) (𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]),
    (Bun.Hom.isPullback f.1).lift_snd _ _ _⟩, ?_⟩
  refine f.2.symm.trans ((congrArg (Bun.Hom.tot f.1 ≫ ·) h0).trans ?_)
  rw [← Category.assoc]
  congr 1
  exact toUnit_unique _ _

/-- The trivial torsor with Higgs field `0` lies in `Higgs⁰`.
Catalogue: rt-def-weight-filtration-higgs-stack-generalized-1-motive. -/
theorem HiggsStack.WeightFiltration.neutral_of_isTrivial {a : HiggsStack p A} (h : IsTrivial a) :
    Φ.neutral a :=
  (Φ.neutral_iff a).2 fun b ⟨f⟩ => ⟨b, isTrivial_of_hom f h, Zigzag.refl b⟩

/-- A locally constant degree of torsors which is `0` on trivial torsors is `0` on `Higgs⁰`: the
Higgs bundles of other degrees lie in other components.
Catalogue: rt-def-weight-filtration-higgs-stack-generalized-1-motive. -/
theorem HiggsStack.WeightFiltration.degree_eq_zero {Λ : Type*} [Zero Λ]
    {deg : ∀ a : Bun p 𝒢, a.base.left → Λ} (hdeg : ∀ a, IsLocallyConstant (deg a))
    (hmap : ∀ {a b : Bun p 𝒢} (f : a ⟶ b) (t), deg a t = deg b ((Bun.Hom.base f).left t))
    (h0 : ∀ a : HiggsStack p A, IsTrivial a → ∀ t, deg a.toBun t = 0) {a : HiggsStack p A}
    (hT : ConnectedSpace a.toBun.base.left) (ha : Φ.neutral a) (t : a.toBun.base.left) :
    deg a.toBun t = 0 := by
  obtain ⟨c, hc, hz⟩ := (Φ.neutral_iff a).1 ha ⟨a, hT⟩ ⟨𝟙 a⟩
  suffices H : ∀ b : ConnectedFamily p A, Zigzag c b → ∀ t, deg b.obj.toBun t = 0 from
    H _ hz t
  intro b hb
  induction hb with
  | refl => exact h0 _ hc
  | @tail b b' _ hbb ih =>
    intro t
    obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := hbb
    · have := b.property
      have := b'.property
      obtain ⟨t₀⟩ := (inferInstance : Nonempty b.obj.toBun.base.left)
      rw [(hdeg b'.obj.toBun).apply_eq_of_isPreconnected isPreconnected_univ
        (Set.mem_univ t) (Set.mem_univ ((Bun.Hom.base f.hom.1).left t₀)), ← hmap]
      exact ih t₀
    · rw [hmap f.hom.1]
      exact ih _

/-- If the centre acts trivially on the coefficients, as it does in the adjoint representation,
then `W₋₂ = BZ(G)`: the central automorphisms of a Higgs bundle over `T` are the sections over
`X × T` of the centre of `𝒢`.
Catalogue: rt-def-weight-filtration-higgs-stack-generalized-1-motive. -/
theorem HiggsStack.WeightFiltration.nonempty_central_mulEquiv (hA : CentreActsTrivially A)
    (a : HiggsStack p A) :
    Nonempty (Φ.central a ≃* centreSections 𝒢 ((Over.pullback p).obj a.toBun.base)) := by
  rw [HiggsStack.WeightFiltration.subsingleton.elim Φ (HiggsStack.weightFiltration p A)]
  exact ⟨centralEquiv hA a⟩

/-- The central automorphisms of an `SL₂`-Higgs bundle over an integral test scheme, for the point
as curve, are the two elements `±1`.
Catalogue: rt-def-weight-filtration-higgs-stack-generalized-1-motive. -/
theorem HiggsStack.WeightFiltration.exists_card_central_slTwo
    (Φ : HiggsStack.WeightFiltration (𝟙 (Spec (CommRingCat.of ℚ))) (zeroCoefficient slTwo)) :
    ∃ a : HiggsStack (𝟙 (Spec (CommRingCat.of ℚ))) (zeroCoefficient slTwo),
      IsTrivial a ∧ Nat.card (Φ.central a) = 2 := by
  obtain ⟨a, ha, h⟩ := exists_trivial (𝟙 (Spec (CommRingCat.of ℚ))) (zeroCoefficient slTwo)
    (Over.mk (𝟙 _))
  refine ⟨a, h, ?_⟩
  obtain ⟨e⟩ := Φ.nonempty_central_mulEquiv (centreActsTrivially_zeroCoefficient slTwo) a
  have : IsDomain (ClassicalLanglands.globalFunctions
      ((Over.pullback (𝟙 (Spec (CommRingCat.of ℚ)))).obj a.toBun.base)) := by
    rw [ha]
    exact isDomain_globalFunctions_point
  rw [Nat.card_congr e.toEquiv, card_centreSections_slTwo]

end Weight

/-- `1 ⊗ (-1)` is `W`-invariant: it lies in `T̄`.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
theorem mem_regularCentralizerBarSections_neg_one : (1 : ℤ) ⊗ₜ Additive.ofMul (-1 : ℚˣ) ∈
    regularCentralizerBarSections automorphicSignRep
      (1 : ℤˣ →* RingAut ℚ) := by
  refine (Submodule.mem_iInf _).2 fun τ => ?_
  obtain rfl | rfl := Int.units_eq_one_or τ
  · change automorphicSignRep 1 1 ⊗ₜ[ℤ]
      Additive.ofMul (-1 : ℚˣ) = (1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul (-1 : ℚˣ)
    rfl
  · change automorphicSignRep (-1) 1 ⊗ₜ[ℤ]
      Additive.ofMul (-1 : ℚˣ) = (1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul (-1 : ℚˣ)
    have hneg : ((-1 : ℤˣ) : ℤ) * 1 = -1 := by norm_num
    rw [signRep_apply, hneg, neg_tmul, ← tmul_neg, ← ofMul_inv, inv_neg_one]

/-- `1 ⊗ 2` is not `W`-invariant (`s · (1 ⊗ 2) = 1 ⊗ 2⁻¹`): it is not in `T̄`.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
theorem not_mem_regularCentralizerBarSections_two : (1 : ℤ) ⊗ₜ
    Additive.ofMul automorphicTwoUnit ∉ regularCentralizerBarSections
      automorphicSignRep (1 : ℤˣ →* RingAut ℚ) := by
  intro hsec
  have hrefl := (Submodule.mem_iInf _).1 hsec (-1)
  change automorphicSignRep (-1) 1 ⊗ₜ[ℤ]
      Additive.ofMul automorphicTwoUnit = (1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul automorphicTwoUnit
    at hrefl
  -- Contract `ℤ ⊗ ℚˣ` to `ℚˣ` and compare the resulting rational numbers.
  have hcontr := congrArg (TensorProduct.lid ℤ (Additive ℚˣ)) hrefl
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, signRep_apply] at hcontr
  have hval := congrArg (fun y => ((Additive.toMul y : ℚˣ) : ℚ)) hcontr
  norm_num [automorphicTwoUnit] at hval

end AlgebraicGeometry

namespace AlgebraicGeometry

section SplitTorus

variable (L : Type) [AddCommGroup L]

/-- The map `Λ ⊗ R^× → Λ ⊗ S^×` of a ring map `R → S`. -/
def torusMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    L ⊗[ℤ] Additive Aˣ →ₗ[ℤ] L ⊗[ℤ] Additive Bˣ :=
  TensorProduct.map LinearMap.id
    (MonoidHom.toAdditive (Units.map φ.toMonoidHom)).toIntLinearMap

/-- `torusMap f (l ⊗ u) = l ⊗ f(u)`. -/
theorem torusMap_tmul {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (m : L)
    (a : Additive Aˣ) :
    torusMap L φ (m ⊗ₜ a) = m ⊗ₜ Additive.ofMul (Units.map φ.toMonoidHom a.toMul) :=
  rfl

/-- `torusMap` of the identity. -/
theorem torusMap_id (A : Type) [CommRing A] : torusMap L (RingHom.id A) = LinearMap.id :=
  TensorProduct.ext' fun _ _ => rfl

/-- `torusMap` is functorial. -/
theorem torusMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B)
    (ψ : B →+* C) : torusMap L (ψ.comp φ) = torusMap L ψ ∘ₗ torusMap L φ :=
  TensorProduct.ext' fun _ _ => rfl

/-- The split torus `Λ ⊗ 𝔾_m` over `ℤ`, as a group functor: `R ↦ Λ ⊗ R^×`. -/
def splitTorusGrp :
    CommAlgCat.{0} ℤ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Multiplicative (L ⊗[ℤ] Additive Aˣ))
  map φ :=
    GrpCat.ofHom (AddMonoidHom.toMultiplicative (torusMap L φ.hom.toRingHom).toAddMonoidHom)
  map_id A := by
    refine GrpCat.hom_ext (MonoidHom.ext fun z => ?_)
    exact congrArg Multiplicative.ofAdd (LinearMap.congr_fun (torusMap_id L A) z.toAdd)
  map_comp φ ψ := by
    refine GrpCat.hom_ext (MonoidHom.ext fun z => ?_)
    exact congrArg Multiplicative.ofAdd (LinearMap.congr_fun
      (torusMap_comp L φ.hom.toRingHom ψ.hom.toRingHom) z.toAdd)

variable {L} {H : Type} [Group H]

/-- The linear automorphism `ρ w ⊗ id` of `Λ ⊗ R^×`. -/
def torusTwist (r : Representation ℤ H L) (h : H) (A : Type) [CommRing A] :
    L ⊗[ℤ] Additive Aˣ ≃ₗ[ℤ] L ⊗[ℤ] Additive Aˣ :=
  TensorProduct.congr
    (LinearMap.GeneralLinearGroup.toLinearEquiv (r.asGroupHom h)) (LinearEquiv.refl ℤ _)

/-- `ρ w ⊗ id` commutes with `torusMap f`. -/
theorem torusTwist_comm (r : Representation ℤ H L) (h : H) {A B : Type} [CommRing A]
    [CommRing B] (φ : A →+* B) :
    (torusTwist r h B).toLinearMap ∘ₗ torusMap L φ =
      torusMap L φ ∘ₗ (torusTwist r h A).toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

/-- `ρ 1 ⊗ id = id`. -/
theorem torusTwist_one (r : Representation ℤ H L) (A : Type) [CommRing A] :
    (torusTwist r 1 A).toLinearMap = LinearMap.id := by
  ext m a
  change r 1 m ⊗ₜ _ = m ⊗ₜ _
  rw [map_one]
  rfl

/-- `ρ (a b) ⊗ id = (ρ a ⊗ id) ∘ (ρ b ⊗ id)`. -/
theorem torusTwist_mul (r : Representation ℤ H L) (g h : H) (A : Type) [CommRing A] :
    (torusTwist r (g * h) A).toLinearMap =
      (torusTwist r g A).toLinearMap ∘ₗ (torusTwist r h A).toLinearMap := by
  ext m a
  change r (g * h) m ⊗ₜ _ = r g (r h m) ⊗ₜ _
  rw [map_mul]
  rfl

/-- `ρ w ⊗ id` as an automorphism of the group functor `Λ ⊗ 𝔾_m`. -/
def splitTorusAut (r : Representation ℤ H L) (h : H) : splitTorusGrp L ≅ splitTorusGrp L :=
  NatIso.ofComponents
    (fun A => MulEquiv.toGrpIso (AddEquiv.toMultiplicative (torusTwist r h A).toAddEquiv))
    (fun {A B} φ => by
      refine GrpCat.hom_ext (MonoidHom.ext fun z => ?_)
      exact congrArg Multiplicative.ofAdd
        (LinearMap.congr_fun (torusTwist_comm r h φ.hom.toRingHom) z.toAdd))

/-- The action `w ↦ ρ w ⊗ id` of `W` on `Λ ⊗ 𝔾_m`. -/
def splitTorusAct (r : Representation ℤ H L) : H →* Aut (splitTorusGrp L) where
  toFun h := splitTorusAut r h
  map_one' := by
    refine Iso.ext (NatTrans.ext (funext fun A => GrpCat.hom_ext (MonoidHom.ext fun z => ?_)))
    exact congrArg Multiplicative.ofAdd (LinearMap.congr_fun (torusTwist_one r A) z.toAdd)
  map_mul' g h := by
    refine Iso.ext (NatTrans.ext (funext fun A => GrpCat.hom_ext (MonoidHom.ext fun z => ?_)))
    exact congrArg Multiplicative.ofAdd (LinearMap.congr_fun (torusTwist_mul r g h A) z.toAdd)

variable {A : Type} [CommRing A]

/-- The ring automorphisms `σ w` of `R`, as `ℤ`-algebra automorphisms. -/
def intAlgAut (s : H →* RingAut A) : H →* (A ≃ₐ[ℤ] A) where
  toFun h := (s h).toIntAlgEquiv
  map_one' := AlgEquiv.ext fun a => DFunLike.congr_fun (map_one s) a
  map_mul' g h := AlgEquiv.ext fun a => DFunLike.congr_fun (map_mul s g h) a

/-- `R ⊗_ℤ ℤ`, the point `Spec ℤ` of the Weil restriction along `Spec R → Spec ℤ`. -/
abbrev baseChangeZ (B : Type) [CommRing B] : CommAlgCat.{0} ℤ :=
  (MonoidalCategory.tensorLeft (CommAlgCat.of ℤ B)).obj (CommAlgCat.of ℤ ℤ)

/-- `Λ ⊗ R^× → Λ ⊗ (R ⊗_ℤ ℤ)^×`, `t ↦ t ⊗ 1`, an isomorphism. -/
abbrev torusBaseChange {Λ : Type} [AddCommGroup Λ] {R : Type} [CommRing R] :
    Λ ⊗[ℤ] Additive Rˣ →ₗ[ℤ]
      Λ ⊗[ℤ] Additive (baseChangeZ R)ˣ :=
  torusMap Λ
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[ℤ] ℤ)

/-- `t ↦ t ⊗ 1` is injective (`R ⊗_ℤ ℤ ≅ R`). -/
theorem torusBaseChange_injective :
    Function.Injective (torusBaseChange (Λ := L) (R := A)) := by
  have hring : (Algebra.TensorProduct.rid ℤ ℤ A).toRingEquiv.toRingHom.comp
      Algebra.TensorProduct.includeLeftRingHom = RingHom.id A :=
    RingHom.ext fun a => by simp
  have hleft (m : L ⊗[ℤ] Additive Aˣ) :
      torusMap L ((Algebra.TensorProduct.rid ℤ ℤ A).toRingEquiv.toRingHom :
        baseChangeZ A →+* A) (torusBaseChange m) = m := by
    rw [← LinearMap.comp_apply, ← torusMap_comp, hring, torusMap_id]
    rfl
  intro m n hmn
  rw [← hleft m, hmn, hleft n]

/-- Ngô's diagonal action of `w` on `Λ ⊗ (R ⊗_ℤ ℤ)^×` is `ρ w ⊗ σ w`, through `t ↦ t ⊗ 1`. -/
theorem weylTwist_torusBaseChange (r : Representation ℤ H L) (s : H →* RingAut A) (h : H)
    (z : L ⊗[ℤ] Additive Aˣ) :
    ((AlgebraicGroup.weylTwist A (splitTorusGrp L) (intAlgAut s) (splitTorusAct r) h).app
      (CommAlgCat.of ℤ ℤ)).hom (Multiplicative.ofAdd (torusBaseChange z)) =
    Multiplicative.ofAdd (torusBaseChange (TensorProduct.map (r h)
      (MonoidHom.toAdditive (Units.map (s h).toMonoidHom)).toIntLinearMap z)) := by
  have hmaps : (torusTwist r h _).toLinearMap ∘ₗ
      torusMap L (Algebra.TensorProduct.map (intAlgAut s h).toAlgHom (AlgHom.id ℤ ℤ)).toRingHom ∘ₗ
        torusBaseChange = torusBaseChange ∘ₗ TensorProduct.map (r h)
          (MonoidHom.toAdditive (Units.map (s h).toMonoidHom)).toIntLinearMap := by
    ext m a
    rfl
  exact congrArg Multiplicative.ofAdd (LinearMap.congr_fun hmaps z)

/-- `T̄(R) = (Λ ⊗ R^×)^W` is Ngô's `J¹` (`AlgebraicGroup.jOnePoints`, the `W`-fixed points of the
diagonal action on the Weil restriction of `Λ ⊗ 𝔾_m` along `Spec R → Spec ℤ`) at the point `Spec ℤ`,
through `Λ ⊗ R^× ≅ Λ ⊗ (R ⊗_ℤ ℤ)^×`.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
theorem mem_regularCentralizerBarSections_iff_mem_jOnePoints {Λ : Type} [AddCommGroup Λ]
    {W : Type} [Group W] {R : Type} [CommRing R] (ρ : Representation ℤ W Λ)
    (σ : W →* RingAut R) (x : Λ ⊗[ℤ] Additive Rˣ) :
    x ∈ regularCentralizerBarSections ρ σ ↔
      Multiplicative.ofAdd (torusBaseChange x) ∈
        AlgebraicGroup.jOnePoints R (splitTorusGrp Λ) (intAlgAut σ) (splitTorusAct ρ)
          (CommAlgCat.of ℤ ℤ) := by
  rw [regularCentralizerBarSections, Submodule.mem_iInf]
  rw [AlgebraicGroup.jOnePoints]
  refine Iff.trans ?_ (Iff.symm Subgroup.mem_iInf)
  refine forall_congr' fun w => (LinearMap.mem_eqLocus).trans ?_
  have hdiag := weylTwist_torusBaseChange ρ σ w x
  constructor
  · intro hx
    change ((AlgebraicGroup.weylTwist R (splitTorusGrp Λ) (intAlgAut σ) (splitTorusAct ρ) w).app
      (CommAlgCat.of ℤ ℤ)).hom (Multiplicative.ofAdd (torusBaseChange x)) = _
    exact hdiag.trans (congrArg (fun m => Multiplicative.ofAdd (torusBaseChange m)) hx)
  · intro hx
    have hx' :
        ((AlgebraicGroup.weylTwist R (splitTorusGrp Λ) (intAlgAut σ) (splitTorusAct ρ) w).app
          (CommAlgCat.of ℤ ℤ)).hom (Multiplicative.ofAdd (torusBaseChange x)) =
        Multiplicative.ofAdd (torusBaseChange x) := hx
    exact torusBaseChange_injective (Multiplicative.ofAdd.injective (hdiag.symm.trans hx'))

end SplitTorus

end AlgebraicGeometry

namespace ComplementaryLemmas.RegularCentralizer

open AlgebraicGeometry

variable {ι X Λ : Type*} [AddCommGroup X] [AddCommGroup Λ] {P : RootDatum ι X Λ} {R : Type*}
  [CommRing R] {σ : P.weylGroup →* RingAut R}

/-- The reflection `s_α` acts on cocharacters by `l ↦ l - α(l) α^∨`. -/
theorem weylRep_ofIdx (i : ι) (l : Λ) :
    weylRep P (RootPairing.weylGroup.ofIdx P i) l = l - P.root' i l • P.coroot i := by
  show RootPairing.Equiv.coweightEquiv P P (RootPairing.Equiv.reflection P i)⁻¹ l = _
  rw [RootPairing.Equiv.reflection_inv, RootPairing.Equiv.reflection_coweightEquiv]
  exact P.coreflection_apply i l

/-- For an invariant section `t` and a character `χ`, the power of exponent `⟨χ, α^∨⟩` of
`α(t)` is `1` on the ramification divisor of `α`. -/
theorem pairing_smul_rootValue {t : Λ ⊗[ℤ] Additive Rˣ}
    (ht : t ∈ regularCentralizerBarSections (weylRep P) σ) (i : ι) (χ : X) :
    P.toLinearMap χ (P.coroot i) • rootValue P σ i t = 0 := by
  have h := (Submodule.mem_iInf _).1 ht (RootPairing.weylGroup.ofIdx P i)
  have key (z : Λ ⊗[ℤ] Additive Rˣ) :
      (TensorProduct.lid ℤ _) (TensorProduct.map (P.toLinearMap χ) (MonoidHom.toAdditive
        (Units.map (Ideal.Quotient.mk (ramificationIdeal P σ i)).toMonoidHom)).toIntLinearMap
        (TensorProduct.map (weylRep P (RootPairing.weylGroup.ofIdx P i))
          (MonoidHom.toAdditive (Units.map (σ (RootPairing.weylGroup.ofIdx P i)).toMonoidHom)
            ).toIntLinearMap z)) =
      (TensorProduct.lid ℤ _) (TensorProduct.map (P.toLinearMap χ) (MonoidHom.toAdditive
        (Units.map (Ideal.Quotient.mk (ramificationIdeal P σ i)).toMonoidHom)).toIntLinearMap z) -
      P.toLinearMap χ (P.coroot i) • rootValue P σ i z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add, zsmul_add]
      abel
    | tmul l x =>
      have hx : Units.map (Ideal.Quotient.mk (ramificationIdeal P σ i)).toMonoidHom
          (Units.map (σ (RootPairing.weylGroup.ofIdx P i)).toMonoidHom x.toMul) =
          Units.map (Ideal.Quotient.mk (ramificationIdeal P σ i)).toMonoidHom x.toMul :=
        Units.ext (Ideal.Quotient.eq.2 (Ideal.subset_span ⟨(x.toMul : R), rfl⟩))
      change P.toLinearMap χ (weylRep P (RootPairing.weylGroup.ofIdx P i) l) •
          Additive.ofMul (Units.map (Ideal.Quotient.mk (ramificationIdeal P σ i)).toMonoidHom
            (Units.map (σ (RootPairing.weylGroup.ofIdx P i)).toMonoidHom x.toMul)) =
        P.toLinearMap χ l • Additive.ofMul
            (Units.map (Ideal.Quotient.mk (ramificationIdeal P σ i)).toMonoidHom x.toMul) -
          P.toLinearMap χ (P.coroot i) • P.root' i l • Additive.ofMul
            (Units.map (Ideal.Quotient.mk (ramificationIdeal P σ i)).toMonoidHom x.toMul)
      rw [hx, weylRep_ofIdx, map_sub, map_smul, sub_smul, smul_smul, smul_eq_mul, mul_comm]
  exact sub_eq_self.1 ((key t).symm.trans (congrArg (fun z => (TensorProduct.lid ℤ _)
    (TensorProduct.map (P.toLinearMap χ) (MonoidHom.toAdditive (Units.map (Ideal.Quotient.mk
      (ramificationIdeal P σ i)).toMonoidHom)).toIntLinearMap z)) (LinearMap.mem_eqLocus.1 h)))

/-- `T ⊆ T̄`.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
theorem regularCentralizerSections_le :
    regularCentralizerSections P σ ≤ regularCentralizerBarSections (weylRep P) σ :=
  inf_le_left

/-- For an invariant section `t` the function `α(t)` on the ramification divisor of `α` has square
`1`.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
theorem two_smul_rootValue {t : Λ ⊗[ℤ] Additive Rˣ}
    (ht : t ∈ regularCentralizerBarSections (weylRep P) σ) (i : ι) :
    (2 : ℤ) • rootValue P σ i t = 0 := by
  rw [← P.root_coroot_two i]
  exact pairing_smul_rootValue ht i (P.root i)

/-- `T = T̄` when every coroot pairs to `1` with some character, as for a simply connected group.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
theorem regularCentralizerSections_eq_bar (h : ∀ i, ∃ χ : X, P.toLinearMap χ (P.coroot i) = 1) :
    regularCentralizerSections P σ = regularCentralizerBarSections (weylRep P) σ :=
  le_antisymm inf_le_left (le_inf le_rfl fun t ht => (Submodule.mem_iInf _).2 fun i => by
    obtain ⟨χ, hχ⟩ := h i
    have := pairing_smul_rootValue ht i χ
    rw [hχ, one_smul] at this
    exact this)

section RankOne

open FoundationalLemmas.Isocrystal

variable (P : RootDatum ι ℤ ℤ)

/-- In rank one a reflection acts on cocharacters by `-1`. -/
theorem weylRep_ofIdx_one (i : ι) : weylRep P (RootPairing.weylGroup.ofIdx P i) 1 = -1 := by
  have h : P.root' i (P.coroot i) = P.coroot i * P.root' i 1 := by
    conv_lhs => rw [← mul_one (P.coroot i), ← smul_eq_mul, map_smul, smul_eq_mul]
  have h2 : P.root' i (P.coroot i) = 2 := P.root_coroot_two i
  rw [weylRep_ofIdx, smul_eq_mul, mul_comm, ← h, h2]
  norm_num

/-- In rank one an element of the Weyl group acts on the cocharacter `1` by a sign. -/
theorem weylRep_one_eq (w : P.weylGroup) : weylRep P w 1 = 1 ∨ weylRep P w 1 = -1 := by
  have h : weylRep P w 1 * weylRep P w⁻¹ 1 = 1 := by
    have h1 : weylRep P w⁻¹ (weylRep P w 1) = 1 := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel]
      exact LinearMap.congr_fun (map_one (weylRep P)) 1
    conv_lhs at h1 => rw [← mul_one (weylRep P w 1), ← smul_eq_mul, map_smul, smul_eq_mul]
    exact h1
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

/-- `1 ⊗ u = 1 ⊗ v` only for `u = v`. -/
theorem one_tmul_injective {u v : Rˣ}
    (h : (1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul u = (1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul v) : u = v := by
  have := congrArg (TensorProduct.lid ℤ (Additive Rˣ)) h
  rwa [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul] at this

/-- Over the universal cameral cover `𝔱 → 𝔱 // W` of a group of rank one the global sections of `T̄`
are `1` and `-1`.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
theorem mem_regularCentralizerBarSections_lineAction (i : ι) (t : ℤ ⊗[ℤ] Additive ℚ[X]ˣ) :
    t ∈ regularCentralizerBarSections (weylRep P) (lineAction P) ↔
      t = 0 ∨ t = 1 ⊗ₜ Additive.ofMul (-1) := by
  constructor
  · intro ht
    obtain ⟨u, rfl⟩ : ∃ u : ℚ[X]ˣ, t = 1 ⊗ₜ Additive.ofMul u :=
      ⟨(TensorProduct.lid ℤ _ t).toMul, ((TensorProduct.lid ℤ _).symm_apply_apply t).symm⟩
    obtain ⟨c, hc, hu⟩ := Polynomial.isUnit_iff.1 u.isUnit
    have h : weylRep P (RootPairing.weylGroup.ofIdx P i) 1 ⊗ₜ[ℤ] Additive.ofMul
        (Units.map (lineAction P (RootPairing.weylGroup.ofIdx P i)).toMonoidHom u) =
        (1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul u :=
      (Submodule.mem_iInf _).1 ht (RootPairing.weylGroup.ofIdx P i)
    have hfix : Units.map (lineAction P (RootPairing.weylGroup.ofIdx P i)).toMonoidHom u = u := by
      refine Units.ext ?_
      show lineAction P _ (u : ℚ[X]) = u
      rw [← hu]
      exact signAction_C _ c
    rw [hfix, weylRep_ofIdx_one, neg_tmul, ← tmul_neg, ← ofMul_inv] at h
    have h2 : u * u = 1 := by
      have := one_tmul_injective h
      nth_rewrite 1 [← this]
      exact inv_mul_cancel u
    rcases mul_self_eq_one_iff.1 (by simpa using congrArg Units.val h2 :
      (u : ℚ[X]) * u = 1) with h3 | h3
    · left
      rw [show u = 1 from Units.ext h3, ofMul_one, tmul_zero]
    · right
      rw [show u = -1 from Units.ext h3]
  · rintro (rfl | rfl)
    · exact Submodule.zero_mem _
    · refine (Submodule.mem_iInf _).2 fun w => LinearMap.mem_eqLocus.2 ?_
      have hfix : Units.map (lineAction P w).toMonoidHom (-1) = -1 :=
        Units.ext (by
          show lineAction P w (-1) = -1
          rw [map_neg, map_one])
      show weylRep P w 1 ⊗ₜ[ℤ] Additive.ofMul (Units.map (lineAction P w).toMonoidHom (-1)) =
        (1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul (-1 : ℚ[X]ˣ)
      rw [hfix]
      rcases weylRep_one_eq P w with h | h <;> rw [h]
      rw [neg_tmul, ← tmul_neg, ← ofMul_inv, inv_neg_one]

/-- The origin lies on the ramification divisor of the line over its quotient by `±1`. -/
theorem ramificationIdeal_lineAction_le (i : ι) :
    ramificationIdeal P (lineAction P) i ≤ RingHom.ker (evalRingHom (0 : ℚ)) :=
  Ideal.span_le.2 (by
    rintro _ ⟨r, rfl⟩
    show eval 0 (lineAction P _ r - r) = 0
    rw [eval_sub]
    exact sub_eq_zero.2 (eval_zero_signAction _ r))

/-- Over the universal cameral cover of `PGL₂` the only global section of `T` is `1`, the centre of
`PGL₂`: the invariant section `-1` is not `1` on the ramification divisor.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
theorem regularCentralizerSections_pglTwo :
    regularCentralizerSections pglTwo (lineAction pglTwo) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun t ht => ?_
  rcases (mem_regularCentralizerBarSections_lineAction pglTwo 0 t).1 ht.1 with h | rfl
  · exact h
  · exfalso
    have h : (1 : ℤ) • Additive.ofMul (Units.map (Ideal.Quotient.mk
        (ramificationIdeal pglTwo (lineAction pglTwo) 0)).toMonoidHom (-1)) = 0 :=
      (Submodule.mem_iInf _).1 ht.2 0
    rw [one_smul, ofMul_eq_zero] at h
    have h2 : Ideal.Quotient.mk (ramificationIdeal pglTwo (lineAction pglTwo) 0) (-1) =
        Ideal.Quotient.mk _ 1 := (congrArg Units.val h).trans (map_one _).symm
    have h3 := ramificationIdeal_lineAction_le pglTwo 0 (Ideal.Quotient.eq.1 h2)
    rw [RingHom.mem_ker] at h3
    norm_num at h3

/-- Over the universal cameral cover of `SL₂`, the group dual to `PGL₂`, the global sections of `T`
are `1` and `-1`, the centre of `SL₂`.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
theorem mem_regularCentralizerSections_slTwo (t : ℤ ⊗[ℤ] Additive ℚ[X]ˣ) :
    t ∈ regularCentralizerSections pglTwo.flip (lineAction pglTwo.flip) ↔
      t = 0 ∨ t = 1 ⊗ₜ Additive.ofMul (-1) := by
  rw [regularCentralizerSections_eq_bar]
  · exact mem_regularCentralizerBarSections_lineAction pglTwo.flip 0 t
  · intro i
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩

end RankOne

end ComplementaryLemmas.RegularCentralizer

namespace ComplementaryLemmas.RegularCentralizer

open AlgebraicGeometry MonoidalCategory

variable {ι X Λ : Type} [AddCommGroup X] [AddCommGroup Λ] (P : RootDatum ι X Λ) {R : Type}
  [CommRing R] (σ : P.weylGroup →* RingAut R)

/-- The root `α` as a character of the split torus `Λ ⊗ 𝔾_m`, on the points of `K`. -/
def rootCharacter (i : ι) (K : CommAlgCat.{0} ℤ) : (splitTorusGrp Λ).obj K →* Kˣ :=
  (AddMonoidHom.toMultiplicativeLeft ((TensorProduct.lid ℤ (Additive Kˣ)).toLinearMap ∘ₗ
    TensorProduct.map (P.root' i) LinearMap.id).toAddMonoidHom :
      Multiplicative (Λ ⊗[ℤ] Additive Kˣ) →* Kˣ)

/-- The value of the root `α` on a section `t`, at a point of the ramification divisor of `α`. -/
theorem rootCharacter_map (i : ι) {K : Type} [CommRing K] [Algebra ℤ K]
    (f : R ⊗[ℤ] ℤ →ₐ[ℤ] K) (g : R ⧸ ramificationIdeal P σ i →+* K)
    (h : ∀ r, g (Ideal.Quotient.mk _ r) = f (r ⊗ₜ 1)) (t : Λ ⊗[ℤ] Additive Rˣ) :
    rootCharacter P i (CommAlgCat.of ℤ K) (((splitTorusGrp Λ).map (CommAlgCat.ofHom f)).hom
      (Multiplicative.ofAdd (torusBaseChange t))) =
      Units.map g.toMonoidHom (rootValue P σ i t).toMul := by
  have key : (TensorProduct.lid ℤ (Additive Kˣ)).toLinearMap ∘ₗ
      TensorProduct.map (P.root' i) LinearMap.id ∘ₗ torusMap Λ f.toRingHom ∘ₗ torusBaseChange =
      (MonoidHom.toAdditive (Units.map g.toMonoidHom)).toIntLinearMap ∘ₗ rootValue P σ i := by
    refine TensorProduct.ext' fun l x => ?_
    have hx : Units.map f.toRingHom.toMonoidHom (Units.map
        (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[ℤ] ℤ).toMonoidHom x.toMul) =
        Units.map g.toMonoidHom (Units.map
          (Ideal.Quotient.mk (ramificationIdeal P σ i)).toMonoidHom x.toMul) :=
      Units.ext (h x.toMul).symm
    show P.root' i l • Additive.ofMul (Units.map f.toRingHom.toMonoidHom (Units.map
        (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[ℤ] ℤ).toMonoidHom x.toMul)) =
      (MonoidHom.toAdditive (Units.map g.toMonoidHom)).toIntLinearMap (P.root' i l •
        Additive.ofMul (Units.map
          (Ideal.Quotient.mk (ramificationIdeal P σ i)).toMonoidHom x.toMul))
    rw [hx, map_smul]
    rfl
  exact congrArg Additive.toMul (LinearMap.congr_fun key t)

/-- A function of square `1` whose values at the points of algebraically closed fields are never
`-1` is `1`. -/
theorem eq_one_of_ne_neg_one {A : Type} [CommRing A] (u : Aˣ) (hu : u * u = 1)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (g : A →+* K), g u ≠ -1) : u = 1 := by
  have hunit : IsUnit ((u : A) + 1) := by
    by_contra hn
    obtain ⟨m, hm, hum⟩ := exists_max_ideal_of_mem_nonunits hn
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    refine h (AlgebraicClosure (A ⧸ m)) ((algebraMap _ _).comp (Ideal.Quotient.mk m)) ?_
    have h1 : Ideal.Quotient.mk m ((u : A) + 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hum
    rw [map_add, map_one] at h1
    rw [RingHom.comp_apply, eq_neg_of_add_eq_zero_left h1, map_neg, map_one]
  have h1 : ((u : A) + 1) * ((u : A) - 1) = 0 := by
    have := congrArg Units.val hu
    rw [Units.val_mul, Units.val_one] at this
    linear_combination this
  exact Units.ext (sub_eq_zero.1 ((hunit.mul_right_eq_zero).1 h1))

/-- For `2 ∈ Rˣ` the sections of `T` are the points of Ngô's `J♭` (`AlgebraicGroup.jFlat`) over
`Spec ℤ`, for the covering `Spec R → Spec ℤ` and the torus `Λ ⊗ 𝔾_m`.
Catalogue: rt-def-sheaf-regular-centralizers-attached-cameral-cover. -/
theorem mem_regularCentralizerSections_iff_mem_jFlat (h2 : IsUnit (2 : R))
    {t : Λ ⊗[ℤ] Additive Rˣ} (ht : t ∈ regularCentralizerBarSections (weylRep P) σ) :
    t ∈ regularCentralizerSections P σ ↔
      (⟨Multiplicative.ofAdd (torusBaseChange t),
        (mem_regularCentralizerBarSections_iff_mem_jOnePoints _ σ t).1 ht⟩ :
        AlgebraicGroup.jOnePoints R (splitTorusGrp Λ) (intAlgAut σ) (splitTorusAct (weylRep P))
          (CommAlgCat.of ℤ ℤ)) ∈
      (AlgebraicGroup.jFlat R (splitTorusGrp Λ) (intAlgAut σ) (splitTorusAct (weylRep P))
        (RootPairing.weylGroup.ofIdx P) (rootCharacter P)).obj (CommAlgCat.of ℤ ℤ) := by
  constructor
  · intro h i K _ _ _ x hx
    have hfix (r : R) : x.hom (σ (RootPairing.weylGroup.ofIdx P i) r ⊗ₜ 1) = x.hom (r ⊗ₜ 1) :=
      DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hx) (r ⊗ₜ 1)
    let g : R ⧸ ramificationIdeal P σ i →+* K := Ideal.Quotient.lift _
      (x.hom.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom) fun a ha => by
        refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ ha
        rintro _ ⟨r, rfl⟩
        refine (map_sub _ _ _).trans (sub_eq_zero.2 (hfix r))
    have hval := rootCharacter_map P σ i x.hom g (fun r => rfl) t
    rw [show rootValue P σ i t = 0 from (Submodule.mem_iInf _).1 h.2 i, toMul_zero, map_one]
      at hval
    intro hneg
    have h1 : (1 : Kˣ) = -1 := hval.symm.trans hneg
    have h3 : (2 : K) = 0 := by
      have := congrArg Units.val h1
      rw [Units.val_one, Units.val_neg, Units.val_one, eq_neg_iff_add_eq_zero] at this
      rw [← this]
      norm_num
    have h4 := (h2.map (x.hom.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)).ne_zero
    rw [map_ofNat] at h4
    exact h4 h3
  · intro h
    refine ⟨ht, (Submodule.mem_iInf _).2 fun i => LinearMap.mem_ker.2 ?_⟩
    refine Additive.toMul.injective (eq_one_of_ne_neg_one _ ?_ fun K _ _ g hg => ?_)
    · have := congrArg Additive.toMul (two_smul_rootValue ht i)
      rwa [two_zsmul] at this
    · let f : R ⊗[ℤ] ℤ →ₐ[ℤ] K := ((g.comp (Ideal.Quotient.mk _)).comp
        (Algebra.TensorProduct.rid ℤ ℤ R).toRingEquiv.toRingHom).toIntAlgHom
      have hf (r : R) (n : ℤ) : f (r ⊗ₜ n) = g (Ideal.Quotient.mk _ (n • r)) := rfl
      refine h i K (CommAlgCat.ofHom f) (CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)) ?_
      · induction z using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | tmul r n =>
          show f (σ (RootPairing.weylGroup.ofIdx P i) r ⊗ₜ n) = f (r ⊗ₜ n)
          rw [hf, hf]
          refine congrArg g (Ideal.Quotient.eq.2 ?_)
          rw [← smul_sub]
          exact Submodule.smul_of_tower_mem _ n (Ideal.subset_span ⟨r, rfl⟩)
      · have := rootCharacter_map P σ i f g (fun r => by rw [hf, one_smul]) t
        exact this.trans (Units.ext hg)

end ComplementaryLemmas.RegularCentralizer

namespace GeometricLanglands

variable {R : Type*} [CommRing R] {𝓡 : ℕ → AddSubgroup R} [GradedRing 𝓡]
variable {C : Type*} [Category C]
variable {T : Type*} [Category T] [Preadditive T] [HasShift T ℤ]
variable (ψ : EvenCentralAction 𝓡 T) (F : C ⥤ T)

/-- `suppˣ(M)` lies in every conical closed `Y` with `oblv(M)` supported on `Y`.
Catalogue: rt-def-support-supp-d-module-bung-point-x. -/
theorem supportAtPoint_subset {Z : Set (PrimeSpectrum R)} {m : C}
    (hZ : PrimeSpectrum.IsConicalClosed 𝓡 Z) (hm : ψ.withSupport Z (F.obj m)) :
    supportAtPoint ψ F m ⊆ Z := by
  unfold supportAtPoint
  unfold EvenCentralAction.coarseSupport
  refine Set.iInter_subset_of_subset Z ?_
  refine Set.iInter_subset_of_subset hZ ?_
  exact Set.iInter_subset _ hm

/-- `suppˣ(M) = ∅` when `oblv(M) = 0`.
Catalogue: rt-def-support-supp-d-module-bung-point-x. -/
theorem supportAtPoint_eq_empty_of_isZero {m : C} (hm : IsZero (F.obj m)) :
    supportAtPoint ψ F m = ∅ := by
  refine Set.subset_empty_iff.1 (supportAtPoint_subset ψ F isConicalClosed_empty ?_)
  exact fun _ _ _ _ _ k => hm.eq_of_src k 0

end GeometricLanglands

namespace LieModule

/-- For `H = ⊥`, `μ = 0` the filtration is `ker N^{i+1}`. -/
theorem weightFiltration_shiftN (n : ℕ) :
    brylinskiKostantWeightFiltration ℚ (Module.End ℚ (ℚ × ℚ)) (ℚ × ℚ) ⊥ 0 shiftN n =
      LinearMap.ker (shiftN ^ (n + 1)) := by
  rw [brylinskiKostantWeightFiltration,
    weightSpace_bot_eq_top, top_inf_eq]
  rfl

/-- `P_0(ℚ², q) = 1 + q²` for `N = E₁₂`: `V_0 = ker N` is a line, `V_1 = ℚ²`.
Catalogue: rt-not-poincar-polynomial-nilpotent-weight-filtration. -/
theorem nilpotentPoincarePolynomial_shiftN : nilpotentPoincarePolynomial ℚ
    (Module.End ℚ (ℚ × ℚ)) (ℚ × ℚ) ⊥ 0 shiftN = 1 + X ^ 2 := by
  have hline : Module.finrank ℚ (brylinskiKostantWeightFiltration ℚ
      (Module.End ℚ (ℚ × ℚ)) (ℚ × ℚ) ⊥ 0 shiftN 0) = 1 := by
    rw [weightFiltration_shiftN 0, zero_add, pow_one]
    exact finrank_ker_shiftN
  have hplane : Module.finrank ℚ (brylinskiKostantWeightFiltration ℚ
      (Module.End ℚ (ℚ × ℚ)) (ℚ × ℚ) ⊥ 0 shiftN 1) = 2 := by
    rw [weightFiltration_shiftN 1, shiftN_sq, LinearMap.ker_zero, finrank_top]
    exact finrank_prod_rat
  simp only [nilpotentPoincarePolynomial, eq_intCast, Int.cast_sub,
    Int.cast_natCast, Int.cast_ite, Int.cast_zero, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, hline, Nat.cast_one, ↓reduceIte,
    sub_zero, mul_zero, pow_zero, mul_one, hplane, Nat.cast_ofNat,
    one_ne_zero, Nat.add_one_sub_one, add_right_inj, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, X_ne_zero,
    mul_eq_right₀, finrank_prod_rat]
  norm_num

/-- `P_0(ℚ², q) = 2` for `N = 0`: `V_0 = ℚ²`.
Catalogue: rt-not-poincar-polynomial-nilpotent-weight-filtration. -/
theorem nilpotentPoincarePolynomial_zero : nilpotentPoincarePolynomial ℚ
    (Module.End ℚ (ℚ × ℚ)) (ℚ × ℚ) ⊥ 0 0 = 2 := by
  have hfull (n : ℕ) : Module.finrank ℚ (brylinskiKostantWeightFiltration ℚ
      (Module.End ℚ (ℚ × ℚ)) (ℚ × ℚ) ⊥ 0 0 n) = 2 := by
    rw [brylinskiKostantWeightFiltration,
      weightSpace_bot_eq_top, top_inf_eq, brylinskiKostantFiltration,
      map_zero, zero_pow (Nat.succ_ne_zero n), LinearMap.ker_zero, finrank_top,
      finrank_prod_rat]
  simp only [nilpotentPoincarePolynomial, finrank_prod_rat, hfull,
    Nat.cast_ofNat, eq_intCast, Int.cast_sub, Int.cast_ofNat, Int.cast_ite,
    Int.cast_zero, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, ↓reduceIte, sub_zero, mul_zero, pow_zero,
    mul_one, one_ne_zero, sub_self, zero_mul,
    add_zero]

end LieModule

namespace AutomorphicCategorySanity

open AlgebraicGeometry

attribute [-instance]
  CoGrothendieck.categoryStruct

/-- The two elements `-1` and `1` of `μ₂ = ℤˣ` are distinct. -/
theorem units_neg_one_ne_one :
    (-1 : ℤˣ) ≠ 1 := by
  decide

/-- `ℚ` as a commutative ring. -/
abbrev ringQ :
    CommRingCat.{0} :=
  .of ℚ

/-- The coordinate ring `ℚ[x]` of the affine line. -/
abbrev ringA1 :
    CommRingCat.{0} :=
  .of ℚ[X]

/-- The curve `𝔸¹_ℚ → Spec ℚ`. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- The Hopf algebra `ℚ[t, t⁻¹]` of `𝔾_m`. -/
abbrev ringGm :
    CommRingCat.{0} :=
  .of (LaurentPolynomial ℚ)

/-- `𝔾_m` over `Spec ℚ`. -/
abbrev gmQ :
    Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

/-- `𝔾_m` over `Spec ℚ` as a group object of `Sch/Spec ℚ`. -/
instance :
    GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

/-- The constant group scheme `𝔾_m × 𝔸¹ → 𝔸¹`. -/
abbrev gmA1 :
    Over (Spec ringA1) :=
  Over.mk (pullback.snd gmQ.hom affineLine)

/-- `𝔾_m × 𝔸¹` over `𝔸¹` as a group object. -/
instance :
    GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

section Const

variable {K : Type*} [Category K]
variable (Φ : Pseudofunctor (LocallyDiscrete Kᵒᵖ) Cat.{v, w})
variable {d : K} (τ : 𝟭 K ⟶ (Functor.const K).obj d)
variable (M : Φ.obj ⟨op d⟩)

/-- The naturality square `τ_b ∘ g = τ_a`, transported to `LocallyDiscrete Kᵒᵖ`. -/
theorem toLoc_comp_eq {a b : K} (g : a ⟶ b) :
    (τ.app b).op.toLoc ≫ g.op.toLoc =
      (τ.app a).op.toLoc := by
  have hτ : (g ≫ τ.app b : a ⟶ d) = τ.app a :=
    (τ.naturality g).trans (Category.comp_id _)
  exact congrArg (fun k : a ⟶ d => k.op.toLoc) hτ

/-- The section `x ↦ (x, t_x^* N)` of `∫ᶜ F`, with the pseudofunctor's comparison
isomorphisms `t_x^* N ≅ f^* t_y^* N` as transition maps. -/
def constSection :
    K ⥤ CoGrothendieck Φ where
  obj a := ⟨a, (Φ.map (τ.app a).op.toLoc).toFunctor.obj M⟩
  map {a b} g :=
    ⟨g, (Φ.mapComp' (τ.app b).op.toLoc g.op.toLoc
      (τ.app a).op.toLoc (toLoc_comp_eq τ g)).hom.toNatTrans.app M⟩
  map_id a := by
    ext
    · exact rfl
    · simp [CategoryTheory.Pseudofunctor.mapComp'_comp_id_hom_app]
  map_comp g h := by
    ext
    · exact rfl
    · simp only [CoGrothendieck.categoryStruct_comp_fiber,
        eqToHom_refl]
      rw [Φ.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc
        (τ.app _).op.toLoc h.op.toLoc g.op.toLoc
        (τ.app _).op.toLoc (h.op.toLoc ≫ g.op.toLoc) (τ.app _).op.toLoc
        (toLoc_comp_eq τ h) rfl (toLoc_comp_eq τ g) M]
      simp [CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp]

/-- The transition maps of `constSection` are isomorphisms. -/
instance isIso_constSection_fiber {a b : K}
    (g : a ⟶ b) :
    IsIso ((constSection Φ τ M).map g).fiber := by
  have hcomp : IsIso ((Φ.mapComp' (τ.app b).op.toLoc g.op.toLoc
      (τ.app a).op.toLoc (toLoc_comp_eq τ g)).hom.toNatTrans.app M) :=
    inferInstance
  exact hcomp

end Const

section Twist

variable {K : Type*} [Category K]
variable {Φ : Pseudofunctor (LocallyDiscrete Kᵒᵖ) Cat.{v, w}}
  [∀ i, Preadditive (Φ.obj i)]

/-- The morphism `(f, n • φ)` of `∫ᶜ F`, for `(f, φ)` and `n : ℤ`. -/
def zsmulHom (k : ℤ) {x y : CoGrothendieck Φ} (α : x ⟶ y) :
    x ⟶ y :=
  ⟨α.base, k • α.fiber⟩

/-- Scaling leaves the base component alone. -/
@[simp]
theorem zsmulHom_base (k : ℤ) {x y : CoGrothendieck Φ} (α : x ⟶ y) :
    (zsmulHom k α).base = α.base :=
  rfl

/-- Scaling by `k` multiplies the fibre component by `k`. -/
@[simp]
theorem zsmulHom_fiber (k : ℤ) {x y : CoGrothendieck Φ} (α : x ⟶ y) :
    (zsmulHom k α).fiber = k • α.fiber :=
  rfl

/-- Scaling by `1` changes nothing. -/
theorem zsmulHom_one {x y : CoGrothendieck Φ} (α : x ⟶ y) :
    zsmulHom 1 α = α := by
  have hone : (1 : ℤ) • α.fiber = α.fiber := by rw [one_smul]
  exact congrArg (fun β => (⟨α.base, β⟩ : x ⟶ y)) hone

/-- Scaling an identity by `-1` gives the pair `(𝟙, -𝟙)`. -/
theorem zsmulHom_neg_one_id (x : CoGrothendieck Φ) :
    zsmulHom (-1) (𝟙 x) =
      ⟨𝟙 x.base, -CoGrothendieck.Hom.fiber (𝟙 x)⟩ := by
  have hneg (α : x ⟶ x) : zsmulHom (-1) α = ⟨α.base, -α.fiber⟩ := by
    rw [zsmulHom, neg_one_smul]
  exact hneg (𝟙 x)

/-- When the transition functors are additive, scalars multiply under composition:
`(k • α) ≫ (l • β) = (k l) • (α ≫ β)`. -/
theorem zsmulHom_comp [∀ {i j} (g : i ⟶ j), (Φ.map g).toFunctor.Additive]
    (k l : ℤ) {x y z : CoGrothendieck Φ} (α : x ⟶ y) (β : y ⟶ z) :
    zsmulHom k α ≫ zsmulHom l β =
      zsmulHom (k * l) (α ≫ β) := by
  refine CoGrothendieck.Hom.ext _ _ (Eq.refl _) ?_
  simp only [CoGrothendieck.categoryStruct_comp_fiber, zsmulHom_fiber,
    zsmulHom_base, Functor.map_zsmul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  erw [Category.comp_id]
  rw [mul_comm k l]
  exact smul_smul l k _

/-- Multiplying an isomorphism `g` by a unit `ε` of `ℤ` gives an isomorphism, with inverse
`ε⁻¹ • g⁻¹`. -/
theorem isIso_units_zsmul {D : Type*} [Category D] [Preadditive D] {x y : D}
    (ε : ℤˣ) (g : x ⟶ y) [IsIso g] :
    IsIso ((ε : ℤ) • g) := by
  refine ⟨⟨((ε⁻¹ : ℤˣ) : ℤ) • inv g, ?_, ?_⟩⟩
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      IsIso.hom_inv_id, smul_smul, Units.mul_inv, one_smul]
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      IsIso.inv_hom_id, smul_smul, Units.inv_mul, one_smul]

/-- Scaling by a unit `ε` preserves invertibility of the fibre component. -/
theorem isIso_zsmulHom_fiber (ε : ℤˣ) {x y : CoGrothendieck Φ}
    (α : x ⟶ y) (hα : IsIso α.fiber) :
    IsIso (zsmulHom (ε : ℤ) α).fiber :=
  isIso_units_zsmul ε α.fiber

/-- An arrow of `Bμ₂ = SingleObj ℤˣ`, as the element of `μ₂ = ℤˣ` it is. -/
def signOf {i j : SingleObj ℤˣ}
    (ε : i ⟶ j) : ℤˣ :=
  ε

variable [∀ {i j} (g : i ⟶ j), (Φ.map g).toFunctor.Additive]
variable {W : Type*} [Category W]

/-- The sign twist `G ⊠ sign` of a section `G` of `∫ᶜ F` over `Y`, on `Y × Bμ₂`
(`μ₂ = ℤˣ`): the same fibres, and `(f, ε)` acting by `ε · G(f)`. -/
def signTwist (A : W ⥤ CoGrothendieck Φ) :
    W × SingleObj ℤˣ ⥤ CoGrothendieck Φ where
  obj i := A.obj i.1
  map g := zsmulHom (signOf g.2 : ℤ) (A.map g.1)
  map_id i := by
    change zsmulHom ((1 : ℤˣ) : ℤ) (A.map (𝟙 i.1)) = 𝟙 (A.obj i.1)
    rw [Units.val_one, A.map_id, zsmulHom_one]
  map_comp g h := by
    change zsmulHom (((signOf h.2 * signOf g.2 : ℤˣ) : ℤ)) (A.map (g.1 ≫ h.1)) =
      zsmulHom (signOf g.2 : ℤ) (A.map g.1) ≫ zsmulHom (signOf h.2 : ℤ) (A.map h.1)
    rw [A.map_comp, Units.val_mul, mul_comm]
    exact (zsmulHom_comp _ _ _ _).symm

/-- On `A ⊠ sign` the arrow `(𝟙, -1)` is multiplication by `-1` in the fibre. -/
theorem signTwist_map_neg_one (A : W ⥤ CoGrothendieck Φ)
    (i : W × SingleObj ℤˣ) :
    (signTwist A).map
        (((𝟙 i.1 : i.1 ⟶ i.1), ((-1 : ℤˣ) : i.2 ⟶ i.2)) : i ⟶ i) =
      ⟨𝟙 ((signTwist A).obj i).base,
        -CoGrothendieck.Hom.fiber (𝟙 ((signTwist A).obj i))⟩ := by
  change zsmulHom ((-1 : ℤˣ) : ℤ) (A.map (𝟙 i.1)) = _
  rw [A.map_id, Units.val_neg, Units.val_one]
  exact zsmulHom_neg_one_id (A.obj i.1)

end Twist

section Unit

variable {B : Scheme.{u}}

/-- The structure maps `T → S`, a cone over the identity of `Sch/S` with vertex `S`. -/
def toTerminal (B : Scheme.{u}) :
    𝟭 (Over B) ⟶ (Functor.const (Over B)).obj (Over.mk (𝟙 B)) where
  app T := Over.homMk T.hom
  naturality _ _ h := by
    ext
    simp

/-- The structure sheaf `𝒪` of `S ×_S S` as a module of the fibre over `S`. -/
abbrev unitOnS (B : Scheme.{u}) :
    (relativeModules (𝟙 B)).obj ⟨op (Over.mk (𝟙 B))⟩ :=
  SheafOfModules.unit
    ((Over.pullback (𝟙 B)).obj (Over.mk (𝟙 B))).left.ringCatSheaf

section Quasicoherent

variable {V W : Scheme.{u}}

/-- `U ↦ f⁻¹ U` is final (`⊤` is terminal among the opens `V` with `U ≤ f⁻¹ V`). -/
instance opensMap_final (g : V ⟶ W) :
    (TopologicalSpace.Opens.map g.base).Final := by
  refine ⟨fun U => ?_⟩
  have htop : IsTerminal (StructuredArrow.mk (Y := ⊤) (homOfLE le_top) :
      StructuredArrow U (TopologicalSpace.Opens.map g.base)) :=
    IsTerminal.ofUniqueHom
      (fun _ => StructuredArrow.homMk (homOfLE le_top)
        (Subsingleton.elim _ _))
      (fun _ _ => StructuredArrow.ext _ _
        (Subsingleton.elim _ _))
  exact isConnected_of_isTerminal _ htop

/-- Pushforward of modules along a morphism of schemes is a right adjoint. -/
instance pushforward_isRightAdjoint (g : V ⟶ W) :
    (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint := by
  have hadj := Scheme.Modules.pullbackPushforwardAdjunction g
  exact hadj.isRightAdjoint

/-- `𝒪_Y` is quasi-coherent (it is `𝒪_Y^{⊕ 1}`, free). -/
theorem isQuasicoherent_unit (V : Scheme.{u}) :
    SheafOfModules.IsQuasicoherent (R := V.ringCatSheaf)
      (SheafOfModules.unit V.ringCatSheaf) := by
  have hrank : SheafOfModules.IsQuasicoherent (R := V.ringCatSheaf)
      (SheafOfModules.free (R := V.ringCatSheaf) PUnit.{u + 1}) :=
    inferInstance
  refine (SheafOfModules.isQuasicoherent V.ringCatSheaf).prop_of_iso
    (coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit V.ringCatSheaf)) hrank

/-- `f^* 𝒪_Z ⟶ 𝒪_Y`, an isomorphism. -/
def pullbackUnitHom (g : V ⟶ W) :
    (Scheme.Modules.pullback g).obj (SheafOfModules.unit W.ringCatSheaf)
      ⟶ SheafOfModules.unit V.ringCatSheaf :=
  SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom

/-- `f^* 𝒪_Z ⟶ 𝒪_Y` is an isomorphism. -/
instance (g : V ⟶ W) :
    IsIso (pullbackUnitHom g) := by
  exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

/-- `f^* 𝒪_Z ≅ 𝒪_Y`. -/
def pullbackUnitIso (g : V ⟶ W) :
    (Scheme.Modules.pullback g).obj (SheafOfModules.unit W.ringCatSheaf)
      ≅ SheafOfModules.unit V.ringCatSheaf :=
  asIso (pullbackUnitHom g)

end Quasicoherent

/-- The fibre `(T → S)^* 𝒪_S` of `unitModule` over `T` is quasi-coherent. -/
theorem isQuasicoherent_unitFibre (U : Over B) :
    SheafOfModules.IsQuasicoherent
      (R := ((Over.pullback (𝟙 B)).obj U).left.ringCatSheaf)
      (((relativeModules (𝟙 B)).map
        ((toTerminal B).app U).op.toLoc).toFunctor.obj (unitOnS B)) := by
  have hU := isQuasicoherent_unit ((Over.pullback (𝟙 B)).obj U).left
  have j := pullbackUnitIso ((Over.pullback (𝟙 B)).map
    (Over.homMk U.hom : U ⟶ Over.mk (𝟙 B))).left
  refine (SheafOfModules.isQuasicoherent
    ((Over.pullback (𝟙 B)).obj U).left.ringCatSheaf).prop_of_iso j.symm hU

/-- The fibres of `T ↦ Mod(T ×_S S)` are preadditive. -/
instance fibrePreadditive (i : LocallyDiscrete (Over B)ᵒᵖ) :
    Preadditive ((relativeModules (𝟙 B)).obj i) :=
  inferInstanceAs
    (Preadditive ((Over.pullback (𝟙 B)).obj i.as.unop).left.Modules)

/-- The transition functors of `T ↦ Mod(T ×_S S)` are additive. -/
instance fibreAdditive {i j : LocallyDiscrete (Over B)ᵒᵖ} (g : i ⟶ j) :
    ((relativeModules (𝟙 B)).map g).toFunctor.Additive :=
  inferInstanceAs
    (Scheme.Modules.pullback _).Additive

end Unit

section Gerbe

variable {B : Scheme.{u}}

/-- The identity covers every point. -/
theorem coversPoint_id {S : Scheme.{u}} (T : Over S) (t : T.left) :
    ComplementaryLemmas.Gerbe.CoversPoint (𝟙 T) t :=
  ⟨inferInstanceAs (Flat (𝟙 T.left)), inferInstanceAs (LocallyOfFinitePresentation (𝟙 T.left)),
    t, rfl⟩

/-- The trivial `μ₂`-gerbe `Bun_𝒢^dR × Bμ₂` over `Bun_𝒢^dR`, `μ₂ = ℤˣ`; `-1` acts on
`(a, ⋆)` as `(𝟙 a, -1)`. -/
abbrev trivialGerbe {Z : Scheme.{u}} (q : Z ⟶ B)
    (H : Over Z) [GrpObj H] :
    Bun.MuTwoGerbe.{u + 1, u} q H where
  Obj := Bun.DeRham q H × SingleObj ℤˣ
  proj := CategoryTheory.Prod.fst (Bun.DeRham q H) (SingleObj ℤˣ)
  isFiberedInGroupoids := ComplementaryLemmas.Gerbe.isFiberedInGroupoids_fst _ _
  sign m := ((𝟙 m.1 : m.1 ⟶ m.1), ((-1 : ℤˣ) : m.2 ⟶ m.2))
  sign_sign _ := Prod.ext (Category.id_comp _) (Int.units_mul_self (-1))
  sign_natural g := Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (mul_comm (-1 : ℤˣ) g.2)
  proj_sign _ := rfl
  sign_ne _ _ heq := units_neg_one_ne_one <| congrArg Prod.snd heq
  exists_eq_or_eq_sign {m} e he x :=
    ⟨m, 𝟙 m, coversPoint_id _ x,
      (Int.units_eq_one_or (signOf e.2)).imp
        (fun h => (Category.id_comp e).trans (Prod.ext he h))
        (fun h => congrArg (𝟙 m ≫ ·) (Prod.ext he h))⟩
  exists_lift b x :=
    ⟨(b, SingleObj.star ℤˣ), 𝟙 b, coversPoint_id _ x⟩
  exists_iso_lift {m _} j x :=
    ⟨m, 𝟙 m, (j.hom, (1 : ℤˣ)), Category.id_comp _, coversPoint_id _ x⟩

end Gerbe

/-- The trivial `μ₂`-gerbe over `Bun_{𝔾_m}^dR = Pic(X)^dR` for the curve `X = 𝔸¹_ℚ → Spec ℚ`:
the category `Pic(X)^dR × Bμ₂` (`μ₂ = ℤˣ`), projecting to `Pic(X)^dR`, with `-1 ∈ μ₂` acting on
every object as `(𝟙, -1)` — central, of order two, not the identity, over identities; every
point lifts, and any two lifts are isomorphic over an isomorphism of their images.
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
def trivialGerbeA1 :
    Bun.MuTwoGerbe.{1, 0} affineLine gmA1 :=
  trivialGerbe affineLine gmA1

section Twisted

variable {B Z : Scheme.{u}} (q : Z ⟶ B)
variable (H : Over Z) [GrpObj H]

/-- The structure sheaf `𝒪` of `Bun_𝒢`, the section `(T, P) ↦ (T, (T → S)^* 𝒪_S)` of
families of modules over `Bun_𝒢^dR`. -/
abbrev unitSection :
    Bun.DeRham q H ⥤ CoGrothendieck (relativeModules (𝟙 B)) :=
  Bun.DeRham.toBase ⋙
    constSection (relativeModules (𝟙 B)) (toTerminal B) (unitOnS B)

/-- The half-twisted crystal `𝒪 ⊠ sign` on the trivial `μ₂`-gerbe over `Bun_𝒢^dR`. -/
def twistedUnitCrystal :
    Bun.TwistedCrystal (trivialGerbe q H) where
  functor := signTwist (unitSection q H)
  functor_forget := rfl
  cartesian g := isIso_zsmulHom_fiber (signOf g.2) _
    (isIso_constSection_fiber _ _ _ (Bun.DeRham.toBase.map g.1))
  isQuasicoherent m := isQuasicoherent_unitFibre m.1.base
  sign_acts m := by
    rw [show (trivialGerbe q H).sign m =
      (((𝟙 m.1 : m.1 ⟶ m.1), ((-1 : ℤˣ) : m.2 ⟶ m.2)) : m ⟶ m) from rfl]
    refine (signTwist_map_neg_one (unitSection q H) m).trans ?_
    rfl

end Twisted

/-- The half-twisted crystal `𝒪 ⊠ sign` on the trivial `μ₂`-gerbe `Pic(X)^dR × Bμ₂` over
`Bun_{𝔾_m}^dR = Pic(X)^dR` (curve `X = 𝔸¹_ℚ → Spec ℚ`): the fibre over `((T, P), ⋆)` is the
pullback `(T → S)^* 𝒪_S`, the structure sheaf of `T ×_S S ≅ T` (quasi-coherent); a map `(f, ε)`
acts by `ε` times the comparison isomorphism `(T' → S)^* 𝒪_S ≅ f^* (T → S)^* 𝒪_S`; so
`-1 ∈ μ₂` acts by `-1`.
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
def twistedUnitCrystalA1 :
    Bun.TwistedCrystal trivialGerbeA1 :=
  twistedUnitCrystal affineLine gmA1

/-- The identity of `𝒪 ⊠ sign`, a morphism of half-twisted crystals.
Catalogue: rt-def-automorphic-category-half-twisted-d-modules-bun-g. -/
def twistedUnitCrystalA1Id :
    Bun.TwistedCrystal.Hom twistedUnitCrystalA1 twistedUnitCrystalA1 :=
  𝟙 twistedUnitCrystalA1

end AutomorphicCategorySanity
