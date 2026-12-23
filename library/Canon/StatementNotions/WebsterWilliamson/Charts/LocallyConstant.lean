import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafOfModules
import Canon.StatementNotions.WebsterWilliamson.Charts.Site
import Canon.StatementNotions.WebsterWilliamson.OpenPart
import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Locally constant functions on a closed substack of a quotient stack

The zeros of semi-invariant functions form a closed substack of a quotient stack. The locally
constant functions on it, with values in a projective system of modules with a Frobenius
automorphism, form a sheaf on the charts of the quotient stack.

## Main definitions

* `WebsterWilliamson.QuotientStack.locallyConstantSheaf F M θ Z`: the sheaf of the locally constant
  functions on the zeros of the functions in `Z`.
* `WebsterWilliamson.QuotientStack.valueEnd F θ Z`: its endomorphism `θ`.
* `WebsterWilliamson.Charts.constantSheaf F ℓ Z b`: the twists of the constant `ℓ`-adic sheaf.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

namespace Chart

variable (Z : Set (SemiInvariant S)) (p : Chart S F)

/-- The closed subset of a chart where the functions in `Z` vanish. -/
def locus : Set (PrimeSpectrum p.ring) :=
  {P | ∀ c ∈ Z, c.value p.point ∈ P.asIdeal}

variable {p} {q r : Chart S F} [Fintype k] [Algebra.IsAlgebraic k F]

theorem associated_value (c : SemiInvariant S) (f : p ⟶ q) :
    Associated (f.algHom (c.value q.point)) (c.value p.point) := by
  rw [c.map_value, ← f.translation_smul]
  exact c.associated_value_smul _ _

theorem comap_mem_locus {f : p ⟶ q} {P : PrimeSpectrum p.ring} :
    P.comap f.algHom.toRingHom ∈ q.locus Z ↔ P ∈ p.locus Z :=
  forall₂_congr fun c _ ↦ P.asIdeal.mem_iff_of_associated (associated_value c f)

/-- The map of closed subsets that a morphism of charts induces. -/
def locusMap (f : p ⟶ q) : C(p.locus Z, q.locus Z) where
  toFun P := ⟨P.1.comap f.algHom.toRingHom, (comap_mem_locus Z).2 P.2⟩
  continuous_toFun :=
    ((PrimeSpectrum.continuous_comap f.algHom.toRingHom).comp continuous_subtype_val).subtype_mk _

theorem IsEtale.isOpenMap_comap {f : p ⟶ q} (hf : IsEtale f) :
    IsOpenMap (PrimeSpectrum.comap f.algHom.toRingHom) := by
  let : Algebra q.ring p.ring := f.algHom.toRingHom.toAlgebra
  have : Algebra.Etale q.ring p.ring := hf.etale
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

theorem IsEtale.isOpenMap_locusMap {f : p ⟶ q} (hf : IsEtale f) : IsOpenMap (locusMap Z f) := by
  rintro _ ⟨U, hU, rfl⟩
  refine ⟨_, hf.isOpenMap_comap U hU, ?_⟩
  ext ⟨Q, hQ⟩
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨⟨P, (comap_mem_locus Z).1 hQ⟩, hP, rfl⟩
  · rintro ⟨⟨P, hP'⟩, hP, h⟩
    exact ⟨P, hP, congrArg Subtype.val h⟩

end Chart

variable [Fintype k] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
  (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)

/-- The map of values that a morphism of charts induces: the transition map of the levels and the
power of the Frobenius automorphism `θ`. -/
def valueMap {p q : Chart S F} (f : p ⟶ q) : M.obj (.op q.level) ⟶ M.obj (.op p.level) :=
  M.map (homOfLE f.level_le).op ≫ (θ ^ f.power).hom.app _

@[simp]
theorem valueMap_id (p : Chart S F) : valueMap M θ (𝟙 p) = 𝟙 _ := by
  simp only [valueMap, Chart.power_id, zpow_zero]
  exact (Category.comp_id _).trans (M.map_id _)

theorem valueMap_comp {p q r : Chart S F} (f : p ⟶ q) (g : q ⟶ r) :
    valueMap M θ (f ≫ g) = valueMap M θ g ≫ valueMap M θ f := by
  have h : M.map (homOfLE (f ≫ g).level_le).op = M.map (homOfLE g.level_le).op ≫
      M.map (homOfLE f.level_le).op := by rw [← M.map_comp]; rfl
  have h' : (θ ^ (f ≫ g).power).hom = (θ ^ g.power).hom ≫ (θ ^ f.power).hom :=
    congrArg Iso.hom (zpow_add θ f.power g.power)
  simp only [valueMap, h, h', NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]

theorem Chart.IsEtale.bijective_valueMap {p q : Chart S F} {f : p ⟶ q} (hf : Chart.IsEtale f) :
    Function.Bijective (valueMap M θ f) := by
  have h₁ : IsIso (homOfLE f.level_le) := ⟨homOfLE hf.level_eq.ge, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩
  have h₂ : IsIso (M.map (homOfLE f.level_le).op) := inferInstance
  have h₃ : IsIso (θ ^ f.power).hom := Iso.isIso_hom _
  have h₄ : IsIso ((θ ^ f.power).hom.app (.op p.level)) := inferInstance
  have : IsIso (valueMap M θ f) := IsIso.comp_isIso
  exact ConcreteCategory.bijective_of_isIso _

variable {M} in
theorem valueMap_comp_hom_app {p q : Chart S F} (f : p ⟶ q) :
    valueMap M θ f ≫ θ.hom.app _ = θ.hom.app _ ≫ valueMap M θ f := by
  have h : (θ ^ f.power).hom ≫ θ.hom = θ.hom ≫ (θ ^ f.power).hom :=
    congrArg Iso.hom ((Commute.refl θ).zpow_right f.power).eq
  simp only [valueMap, Category.assoc, ← NatTrans.comp_app, h]
  simp

variable (Z : Set (SemiInvariant S))

variable (F) in
/-- The presheaf of the locally constant functions on the zeros of the functions in `Z`. -/
def locallyConstantPresheaf : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj p := .of R (LocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level)))
  map f := ModuleCat.ofHom ((LocallyConstant.mapₗ R (valueMap M θ f.unop).hom).comp
    (LocallyConstant.comapₗ R (Chart.locusMap Z f.unop)))
  map_id p := by
    ext s P
    change (valueMap M θ (𝟙 p.unop)).hom (s _) = s P
    rw [valueMap_id]
    rfl
  map_comp f g := by
    ext s P
    change (valueMap M θ (g.unop ≫ f.unop)).hom (s _) = _
    rw [valueMap_comp]
    rfl

theorem isSheaf_locallyConstantPresheaf :
    Presheaf.IsSheaf (etaleTopology S F) (locallyConstantPresheaf F M θ Z) := by
  refine isSheaf_of_isSheaf_forget fun p R hR x hx ↦ ?_
  let x' {q : Chart S F} (f : q ⟶ p) (hf : R f) :
    LocallyConstant (q.locus Z) (M.obj (.op q.level)) := x f hf
  have cover (P : p.locus Z) : ∃ (q : Chart S F) (f : q ⟶ p) (Q : q.locus Z), R f ∧
      Chart.IsEtale f ∧ Chart.locusMap Z f Q = P := by
    obtain ⟨q, f, hf, hf', Q, hQ⟩ := hR P.1
    exact ⟨q, f, ⟨Q, (Chart.comap_mem_locus Z).1 (hQ ▸ P.2)⟩, hf, hf', Subtype.ext hQ⟩
  choose q f Q hf hf' hQ using cover
  choose s hs using fun P ↦ ((hf' P).bijective_valueMap M θ).2 (x' (f P) (hf P) (Q P))
  have key {q' : Chart S F} (g : q' ⟶ p) (hg : R g) (Q' : q'.locus Z) :
      valueMap M θ g (s (Chart.locusMap Z g Q')) = x' g hg Q' := by
    set P := Chart.locusMap Z g Q' with hP
    obtain ⟨r, a, b, T, ha, hab, hT, hT'⟩ := (hf' P).exists_pullback (f := g) Q'.1 (Q P).1
      (congrArg Subtype.val (hP.symm.trans (hQ P).symm))
    let T' : r.locus Z := ⟨T, (Chart.comap_mem_locus Z).1 (hT ▸ Q'.2)⟩
    have h₁ : Chart.locusMap Z a T' = Q' := Subtype.ext hT
    have h₂ : Chart.locusMap Z b T' = Q P := Subtype.ext hT'
    have h₃ : valueMap M θ a (x' g hg Q') = valueMap M θ b (x' (f P) (hf P) (Q P)) := by
      rw [← h₁, ← h₂]
      exact DFunLike.congr_fun (F := LocallyConstant (r.locus Z) (M.obj (.op r.level)))
        (hx a b hg (hf P) hab) T'
    apply (ha.bijective_valueMap M θ).1
    rw [h₃, ← hs P]
    simp only [← ConcreteCategory.comp_apply, ← valueMap_comp, hab]
  have hs' : IsLocallyConstant s := by
    refine (IsLocallyConstant.iff_exists_open s).2 fun P ↦ ?_
    obtain ⟨U, hU, hPU, hU'⟩ :=
      (IsLocallyConstant.iff_exists_open _).1 (x' (f P) (hf P)).isLocallyConstant (Q P)
    refine ⟨_, (hf' P).isOpenMap_locusMap Z U hU, ⟨Q P, hPU, hQ P⟩, ?_⟩
    rintro _ ⟨Q', hQ', rfl⟩
    apply ((hf' P).bijective_valueMap M θ).1
    exact (key _ (hf P) Q').trans ((hU' Q' hQ').trans (hs P).symm)
  refine ⟨(⟨s, hs'⟩ : LocallyConstant (p.locus Z) (M.obj (.op p.level))), fun q' g hg ↦
    LocallyConstant.ext fun Q' ↦ key g hg Q', fun t ht ↦ LocallyConstant.ext fun P ↦ ?_⟩
  let t' : LocallyConstant (p.locus Z) (M.obj (.op p.level)) := t
  apply ((hf' P).bijective_valueMap M θ).1
  have h := DFunLike.congr_fun (F := LocallyConstant ((q P).locus Z) (M.obj (.op (q P).level)))
    (ht (f P) (hf P)) (Q P)
  exact (congrArg (fun P' ↦ valueMap M θ (f P) (t' P')) (hQ P).symm).trans (h.trans (hs P).symm)

variable (F) in
/-- The sheaf of the locally constant functions on the closed substack where the functions in `Z`
vanish, with values in a projective system `M` of modules with a Frobenius automorphism `θ`. -/
def locallyConstantSheaf : WeilSheaf S F R :=
  ⟨locallyConstantPresheaf F M θ Z, isSheaf_locallyConstantPresheaf M θ Z⟩

variable {M}

variable (F) in
/-- The endomorphism of the sheaf of the locally constant functions that applies `θ` to the values.
-/
def valueEnd : End (locallyConstantSheaf F M θ Z) := ObjectProperty.homMk
  { app p := ModuleCat.ofHom (LocallyConstant.mapₗ R (θ.hom.app (.op p.unop.level)).hom)
    naturality p _ f := ModuleCat.hom_ext <| LinearMap.ext fun
      (s : LocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level))) ↦
        LocallyConstant.ext fun P ↦ ConcreteCategory.congr_hom (valueMap_comp_hom_app θ f.unop)
          (s (Chart.locusMap Z f.unop P)) }

end WebsterWilliamson.QuotientStack

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

variable (k) in
/-- If `ℓ` is invertible in `k`, then the number of elements of `k` is an `ℓ`-adic unit. -/
theorem isUnit_natCard : IsUnit (Nat.card k : ℤ_[ℓ]) := by
  obtain ⟨n, hp, h⟩ := FiniteField.card k (ringChar k)
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.card_eq_fintype_card, h]
  refine Nat.Coprime.pow_right _ ((Nat.coprime_primes Fact.out hp).2 ?_)
  rintro rfl
  exact NeZero.ne ((ringChar k : ℕ) : k) (ringChar.Nat.cast_ringChar)

/-- Multiplication by a unit. -/
def scalarAut {C : Type*} [Category C] {R : Type*} [CommRing R] [Preadditive C] [Linear R C]
    (M : C) : Rˣ →* Aut M :=
  (Aut.unitsEndEquivAut M).toMonoidHom.comp (Units.map (algebraMap R (End M)).toMonoidHom)

/-- The Tate twist `Λ_Z(b)` of the constant `ℓ`-adic sheaf on the closed substack where the
functions in `Z` vanish: the locally constant functions with values in the integers modulo the
powers of `ℓ`, on which the geometric Frobenius automorphism acts by `q ^ (-b)`. -/
def Charts.constantSheaf (Z : Set (SemiInvariant S)) (b : ℤ) : WeilSheaf S F ℤ_[ℓ] :=
  locallyConstantSheaf F
    (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : ℤ_[ℓ])})))
    (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b))) Z

end WebsterWilliamson
