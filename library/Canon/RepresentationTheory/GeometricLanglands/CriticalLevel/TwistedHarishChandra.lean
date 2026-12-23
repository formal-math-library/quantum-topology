import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Cohomology
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center
import Canon.RepresentationTheory.GeometricLanglands.TwistedHarishChandra
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.CategoryTheory.Monoidal.Action.End

universe w

open CategoryTheory Limits MonoidalCategory TensorProduct CochainComplex.HomComplex

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.HarishChandraPair

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
  (P : HarishChandraPair k g K) (one : LieAlgebra.center k g)

/-- A `(𝔤, K)′`-module, an object of `M(𝔤, K)′`: a module over the Harish-Chandra pair `(𝔤′, K)`,
so that the derivative of the action of `K` is the action of `𝔨 ≤ 𝔤′`, on which the central
`1 ∈ 𝔤′` acts as the identity. The source has `K′ = K × 𝔾_m` in place of `K`; its factor `𝔾_m` acts
by scalars, and is left out.
See more: Beilinson–Drinfeld, Quantization of Hitchin, §7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
structure TwistedModule where
  /-- The underlying space. -/ carrier : Type w
  [addCommGroup : AddCommGroup carrier] [module : Module k carrier]
  [lieRingModule : LieRingModule g carrier] [lieModule : LieModule k g carrier]
  /-- The `K`-action, `1` acting as the identity. -/ str : P.TwistedGKModule one carrier

attribute [instance] TwistedModule.addCommGroup TwistedModule.module TwistedModule.lieRingModule
  TwistedModule.lieModule

/-- The category `M(𝔤, K)′`: morphisms are the `k`-linear maps commuting with `𝔤′` and with `K`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
instance : Category (TwistedModule.{w} P one) where
  Hom M N := {f : M.carrier →ₗ[k] N.carrier // (∀ (x : g) v, f ⁅x, v⁆ = ⁅x, f v⁆) ∧
    ∀ κ v, f (M.str.rep κ v) = N.str.rep κ (f v)}
  id M := ⟨LinearMap.id, fun _ _ => rfl, fun _ _ => rfl⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun x v => by simp only [LinearMap.comp_apply, f.2.1, g.2.1],
    fun κ v => by simp only [LinearMap.comp_apply, f.2.2, g.2.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The morphisms `M ⟶ N` of `M(𝔤, K)′` as a `k`-subspace of the `k`-linear maps: intertwiners
are closed under sums and scalars.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
def TwistedModule.homSubmodule (M N : TwistedModule.{w} P one) :
    Submodule k (M.carrier →ₗ[k] N.carrier) where
  carrier := {f | (∀ (x : g) v, f ⁅x, v⁆ = ⁅x, f v⁆) ∧ ∀ κ v, f (M.str.rep κ v) = N.str.rep κ (f v)}
  add_mem' hf hg := ⟨fun x v => by
      simp only [LinearMap.add_apply, hf.1 x v, hg.1 x v, lie_add],
    fun κ v => by simp only [LinearMap.add_apply, hf.2 κ v, hg.2 κ v, map_add]⟩
  zero_mem' := ⟨fun x v => by simp only [LinearMap.zero_apply, lie_zero],
    fun κ v => by simp only [LinearMap.zero_apply, map_zero]⟩
  smul_mem' c f hf := ⟨fun x v => by simp only [LinearMap.smul_apply, hf.1 x v, lie_smul],
    fun κ v => by simp only [LinearMap.smul_apply, hf.2 κ v, map_smul]⟩

/-- Pointwise addition of morphisms of `M(𝔤, K)′`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
instance (M N : TwistedModule.{w} P one) : AddCommGroup (M ⟶ N) :=
  inferInstanceAs (AddCommGroup (TwistedModule.homSubmodule P one M N))

/-- Pointwise scalar multiplication of morphisms of `M(𝔤, K)′`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
instance (M N : TwistedModule.{w} P one) : Module k (M ⟶ N) :=
  inferInstanceAs (Module k (TwistedModule.homSubmodule P one M N))

/-- `M(𝔤, K)′` is preadditive (pointwise addition of intertwiners).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
instance : Preadditive (TwistedModule.{w} P one) where
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

/-- `M(𝔤, K)′` is `k`-linear.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
instance : Linear k (TwistedModule.{w} P one) where
  smul_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)

/-- A Harish-Chandra complex, an object of `C(kΩ × 𝔤, K)′`: a `(kΩ × 𝔤′, K′)`-complex on which
`𝔾_m` acts by the standard character. `kΩ` is `𝔨` in degrees `-1, 0` with `d = id`.
See more: Beilinson–Drinfeld, Quantization of Hitchin, §7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
structure TwistedComplex where
  /-- The underlying complex. -/ complex : CochainComplex (ModuleCat.{w} k) ℤ
  /-- The action `r` of `𝔤′`. -/ act : g →ₗ⁅k⁆ End complex
  act_one : act one = 1
  /-- The action `l` of `kΩ⁰ = 𝔨`. -/ kAct : P.lieAlgebra →ₗ⁅k⁆ End complex
  /-- The contractions `i_ξ`, `ξ ∈ kΩ⁻¹`. -/
  contraction : P.lieAlgebra →ₗ[k] Cochain complex complex (-1)
  δ_contraction (ξ : P.lieAlgebra) : δ (-1) 0 (contraction ξ) = Cochain.ofHom (kAct ξ)
  contraction_comm (ξ η : P.lieAlgebra) :
    (contraction ξ).comp (contraction η) (show (-1 : ℤ) + -1 = -2 by norm_num) +
      (contraction η).comp (contraction ξ) (show (-1 : ℤ) + -1 = -2 by norm_num) = 0
  kAct_contraction (ξ η : P.lieAlgebra) :
    (contraction η).comp (Cochain.ofHom (kAct ξ)) (add_zero _) -
      (Cochain.ofHom (kAct ξ)).comp (contraction η) (zero_add _) = contraction ⁅ξ, η⁆
  act_kAct (x : g) (ξ : P.lieAlgebra) : Commute (act x) (kAct ξ)
  act_contraction (x : g) (ξ : P.lieAlgebra) :
    (contraction ξ).comp (Cochain.ofHom (act x)) (add_zero _) =
      (Cochain.ofHom (act x)).comp (contraction ξ) (zero_add _)
  /-- The action of `K`. -/ rep : K →* End complex
  rep_act (κ : K) (x : g) : rep κ * act x = act ((P.Ad κ : Module.End k g) x) * rep κ
  rep_kAct (κ : K) (ξ : P.lieAlgebra) : rep κ * kAct ξ = kAct ⟨_, P.Ad_mem κ ξ ξ.2⟩ * rep κ
  rep_contraction (κ : K) (ξ : P.lieAlgebra) :
    (contraction ξ).comp (Cochain.ofHom (rep κ)) (add_zero _) =
      (Cochain.ofHom (rep κ)).comp (contraction ⟨_, P.Ad_mem κ ξ ξ.2⟩) (zero_add _)
  locallyFinite (n : ℤ) (v : complex.X n) : ∃ W : Submodule k (complex.X n), v ∈ W ∧
    FiniteDimensional k W ∧ ∀ κ, W ≤ W.comap ((rep κ : complex ⟶ complex).f n).hom
  /-- In each degree the action of `K` has regular matrix coefficients, and its derivative is the
  action `r + l` of `𝔨` through the diagonal `𝔨 → 𝔤′ × kΩ`. -/
  hasDerivative (n : ℤ) : ComplementaryLemmas.ActsByDerivative P
    (fun κ => ((rep κ : complex ⟶ complex).f n).hom)
      fun ξ => ((act ξ + kAct ξ : complex ⟶ complex).f n).hom

/-- The category `C(kΩ × 𝔤, K)′`: morphisms are the chain maps commuting with `𝔤′`, `kΩ` and `K`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
instance : Category (TwistedComplex.{w} P one) where
  Hom T U := {f : T.complex ⟶ U.complex //
    (∀ x, (T.act x : T.complex ⟶ T.complex) ≫ f = f ≫ U.act x) ∧
    (∀ ξ, (T.kAct ξ : T.complex ⟶ T.complex) ≫ f = f ≫ U.kAct ξ) ∧
    (∀ κ, (T.rep κ : T.complex ⟶ T.complex) ≫ f = f ≫ U.rep κ) ∧
    ∀ ξ p q (h : p + -1 = q), (T.contraction ξ).v p q h ≫ f.f q = f.f p ≫ (U.contraction ξ).v p q h}
  id T := ⟨𝟙 _, fun _ => by simp only [Category.comp_id, Category.id_comp],
    fun _ => by simp only [Category.comp_id, Category.id_comp],
    fun _ => by simp only [Category.comp_id, Category.id_comp],
    fun _ _ _ _ => by simp only [HomologicalComplex.id_f, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.1 ≫ g.1, fun x => by rw [reassoc_of% (f.2.1 x), g.2.1 x, Category.assoc],
    fun ξ => by rw [reassoc_of% (f.2.2.1 ξ), g.2.2.1 ξ, Category.assoc],
    fun κ => by rw [reassoc_of% (f.2.2.2.1 κ), g.2.2.2.1 κ, Category.assoc],
    fun ξ p q h => by simp only [HomologicalComplex.comp_f]
                      rw [reassoc_of% (f.2.2.2.2 ξ p q h), g.2.2.2.2 ξ p q h, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The underlying complex of `k`-modules of a Harish-Chandra complex.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
def TwistedComplex.forget : TwistedComplex.{w} P one ⥤ CochainComplex (ModuleCat.{w} k) ℤ where
  obj T := T.complex
  map f := f.1

/-- The quasi-isomorphisms of Harish-Chandra complexes: the morphisms inducing isomorphisms on all
cohomology modules (computed on the underlying complexes; the cohomology lies in `M(𝔤, K)′`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
def TwistedComplex.quasiIso : MorphismProperty (TwistedComplex.{w} P one) :=
  (HomologicalComplex.quasiIso (ModuleCat.{w} k) (ComplexShape.up ℤ)).inverseImage
    (TwistedComplex.forget P one)

variable {P one} in
open HomologicalComplex in
/-- The action of `K` on the cohomology of a Harish-Chandra complex is algebraic, and its derivative
is the action `r` of `𝔨 ≤ 𝔤′`: the other summand `l_ξ = [d, i_ξ]` is a boundary. -/
theorem _root_.ComplementaryLemmas.TwistedComplex.isAlgebraic_homology (T : TwistedComplex.{w} P one)
    (n : ℤ) {σ : Representation k K (T.complex.homology n)}
    (hσ : ∀ κ v, σ κ v = (homologyMap (T.rep κ : T.complex ⟶ T.complex) n).hom v) :
    P.regular.IsAlgebraic σ fun ξ =>
      (homologyMap (T.act (P.lieEquiv ξ) : T.complex ⟶ T.complex) n).hom := by
  let ρ : Representation k K (T.complex.X n) :=
    { toFun κ := ((T.rep κ : T.complex ⟶ T.complex).f n).hom
      map_one' := by rw [map_one]; rfl
      map_mul' κ κ' := by rw [map_mul]; rfl }
  have h : P.regular.IsAlgebraic ρ fun ξ => ((T.act (P.lieEquiv ξ) + T.kAct (P.lieEquiv ξ) :
      T.complex ⟶ T.complex).f n).hom := ⟨T.locallyFinite n, T.hasDerivative n⟩
  refine h.homology (fun _ _ => rfl) (fun _ _ => rfl) hσ fun ξ v => ?_
  rw [homologyMap_add, ComplementaryLemmas.homologyMap_eq_zero_of_δ (T.δ_contraction _), add_zero]

open HomologicalComplex in
/-- The cohomology functor `H^n : C(kΩ × 𝔤, K)′ → M(𝔤, K)′`: the action `r` of `𝔤′` and the action
of `K` descend to the cohomology of the underlying complex, and `l_ξ = [d, i_ξ]` becomes zero there.
See more: Beilinson–Drinfeld, Quantization of Hitchin, §7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
noncomputable def TwistedComplex.homologyFunctor (n : ℤ) :
    TwistedComplex.{w} P one ⥤ TwistedModule.{w} P one where
  obj T :=
    letI : LieRingModule g (T.complex.homology n) :=
      { bracket x v := (homologyMap (T.act x : T.complex ⟶ T.complex) n).hom v
        add_lie x y v := by
          rw [map_add]
          exact congrArg (fun f => ModuleCat.Hom.hom f v)
            (homologyMap_add (T.act x : T.complex ⟶ T.complex) (T.act y) n)
        lie_add x v w := map_add _ v w
        leibniz_lie x y v := by
          have e : (T.act ⁅x, y⁆ : T.complex ⟶ T.complex) =
              (T.act y : T.complex ⟶ T.complex) ≫ T.act x - (T.act x : T.complex ⟶ T.complex) ≫
                T.act y := by
            rw [LieHom.map_lie, Ring.lie_def]
            rfl
          change (homologyMap (T.act x : T.complex ⟶ T.complex) n).hom
              ((homologyMap (T.act y : T.complex ⟶ T.complex) n).hom v) =
            (homologyMap (T.act ⁅x, y⁆ : T.complex ⟶ T.complex) n).hom v +
              (homologyMap (T.act y : T.complex ⟶ T.complex) n).hom
                ((homologyMap (T.act x : T.complex ⟶ T.complex) n).hom v)
          rw [e, homologyMap_sub, homologyMap_comp, homologyMap_comp]
          simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.sub_apply,
            LinearMap.comp_apply, sub_add_cancel] }
    letI : LieModule k g (T.complex.homology n) :=
      { smul_lie c x v := by
          change (homologyMap (T.act (c • x) : T.complex ⟶ T.complex) n).hom v =
            c • (homologyMap (T.act x : T.complex ⟶ T.complex) n).hom v
          rw [map_smul]
          exact congrArg (fun f => ModuleCat.Hom.hom f v)
            (ShortComplex.homologyMap_smul
              ((shortComplexFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) n).map
                (T.act x : T.complex ⟶ T.complex)) c)
        lie_smul c x v := map_smul _ c v }
    let ρ : Representation k K (T.complex.homology n) :=
      { toFun κ := (homologyMap (T.rep κ : T.complex ⟶ T.complex) n).hom
        map_one' := by
          rw [map_one]
          exact congrArg ModuleCat.Hom.hom (homologyMap_id _ n)
        map_mul' κ κ' := by
          rw [map_mul]
          exact congrArg ModuleCat.Hom.hom (homologyMap_comp
            (T.rep κ' : T.complex ⟶ T.complex) (T.rep κ : T.complex ⟶ T.complex) n) }
    have hρ := ComplementaryLemmas.TwistedComplex.isAlgebraic_homology T n (σ := ρ) fun _ _ => rfl
    { carrier := T.complex.homology n
      str :=
        { rep := ρ
          locallyFinite := hρ.locallyFinite
          hasDerivative := hρ.hasDerivative
          rep_lie κ x v := by
            change (homologyMap (T.rep κ : T.complex ⟶ T.complex) n).hom
              ((homologyMap (T.act x : T.complex ⟶ T.complex) n).hom v) =
              (homologyMap (T.act _ : T.complex ⟶ T.complex) n).hom
              ((homologyMap (T.rep κ : T.complex ⟶ T.complex) n).hom v)
            have := congrArg (fun f : End T.complex =>
              (homologyMap (f : T.complex ⟶ T.complex) n).hom v) (T.rep_act κ x)
            simp only [End.mul_def, homologyMap_comp, ModuleCat.hom_comp,
              LinearMap.comp_apply] at this
            exact this
          one_lie v := by
            change (homologyMap (T.act one : T.complex ⟶ T.complex) n).hom v = v
            rw [T.act_one]
            exact congrArg (fun f : T.complex.homology n ⟶ T.complex.homology n => f.hom v)
              (homologyMap_id _ n) } }
  map {T U} f := ⟨(homologyMap f.1 n).hom, fun x v => by
      change (homologyMap f.1 n).hom ((homologyMap (T.act x : T.complex ⟶ T.complex) n).hom v) =
        (homologyMap (U.act x : U.complex ⟶ U.complex) n).hom ((homologyMap f.1 n).hom v)
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← homologyMap_comp, f.2.1 x,
        homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply],
    fun κ v => by
      change (homologyMap f.1 n).hom ((homologyMap (T.rep κ : T.complex ⟶ T.complex) n).hom v) =
        (homologyMap (U.rep κ : U.complex ⟶ U.complex) n).hom ((homologyMap f.1 n).hom v)
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← homologyMap_comp, f.2.2.2.1 κ,
        homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]⟩
  map_id T := Subtype.ext (congrArg ModuleCat.Hom.hom (homologyMap_id T.complex n))
  map_comp f g := Subtype.ext (congrArg ModuleCat.Hom.hom (homologyMap_comp f.1 g.1 n))

/-- `D(𝔤, K)′`: the Harish-Chandra complexes localized at the quasi-isomorphisms.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.1, unnumbered.
Catalogue: rt-def-categories-m-c-d-twisted-harish-chandra-modules-complexes. -/
abbrev TwistedDerived : Type _ := (TwistedComplex.quasiIso.{w} P one).Localization

end LieAlgebra.HarishChandraPair

namespace CategoryTheory.Functor

variable {T A : Type*} [Category T] [Category A] [Preadditive A] [CategoryWithHomology A]

/-- The `𝔤`-quasi-isomorphisms for `D : K_Ω(𝔤, K) → K(𝔤, K)`: the morphisms `f` with
`H^n(D f)` an isomorphism for all `n` (`H_𝔤^n T = H^n(D T)`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §7.7.9, unnumbered.
Catalogue: rt-con-g-quasi-isomorphisms-localized-category-d. -/
def gQuasiIso (D : T ⥤ HomotopyCategory A (ComplexShape.up ℤ)) : MorphismProperty T :=
  (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).inverseImage D

/-- `D^Ω_(𝔤,K)`: the localization of `K_Ω(𝔤, K)` at the `𝔤`-quasi-isomorphisms.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §7.7.9, unnumbered.
Catalogue: rt-con-g-quasi-isomorphisms-localized-category-d. -/
abbrev GQuasiIsoLocalization (D : T ⥤ HomotopyCategory A (ComplexShape.up ℤ)) : Type _ :=
  D.gQuasiIso.Localization

end CategoryTheory.Functor

namespace LieModule

variable (k g A V : Type*) [Field k] [LieRing g] [LieAlgebra k g] [CommRing A] [Algebra k A]
  [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]

/-- The Lie algebroid `𝔤 ⊗ O_Z` (`Z = Spec A`, anchor `f ⊗ x ↦ f α(x)`) acting on the sections
`V ⊗ O_Z` of the trivial bundle with fibre the `𝔤`-module `V`:
`(f ⊗ x)(h ⊗ v) = f α(x)(h) ⊗ v + f h ⊗ x · v`.
See more: Frenkel, Lectures on the Langlands program and CFT, §7.4, p. 80, prose.
Catalogue: rt-con-lie-algebroid-action-sheaf-v-o-h-g. -/
noncomputable def algebroidAction (α : g →ₗ⁅k⁆ Derivation k A A) :
    A ⊗[k] g →ₗ[k] Module.End k (A ⊗[k] V) :=
  TensorProduct.lift <|
    ((LinearMap.llcomp k A A A).compl₁₂ (LinearMap.mul k A)
      (({ toFun := fun D => (D : A →ₗ[k] A), map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } : Derivation k A A →ₗ[k] A →ₗ[k] A) ∘ₗ
        (α : g →ₗ[k] Derivation k A A))).compr₂ (LinearMap.rTensorHom V) +
    (LinearMap.llcomp k (A ⊗[k] V) (A ⊗[k] V) (A ⊗[k] V)).compl₁₂
      (LinearMap.rTensorHom V ∘ₗ LinearMap.mul k A)
      (LinearMap.lTensorHom A ∘ₗ (LieModule.toEnd k g V : g →ₗ[k] Module.End k V))

end LieModule

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

attribute [local instance] endofunctorMonoidalCategory

variable {S H D : Type*} [Category S] [MonoidalCategory S] [Category H] [MonoidalCategory H]
  [Category D]

/-- The restriction of an Action of `H` on `D` along a monoidal functor `F : S ⥤ H`,
`c ∗ d = F(c) ∗ d`: the `P`-Module structure of an `H`-Module (`P ⊂ H`), and the Action of
`Rep ^LG` through a tensor functor `V ↦ V_F`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §5.4.7, unnumbered.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §5.4.9, unnumbered.
Catalogue: rt-con-twisted-harish-chandra-modules-their-p-module-structure. -/
abbrev restrictAlong [MonoidalLeftAction H D] (F : S ⥤ H) [F.Monoidal] : MonoidalLeftAction S D :=
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop H D)

variable {Hc C : Type*} [Category Hc] [MonoidalCategory Hc] [Category C]

/-- The Hecke Action `∗` of `H` on `D` as the right derived functor of the pre-Hecke Action
`∗ᶜ` of `H_c` on `C`: `L_H : H_c → H` (monoidal: `H` carries the localized tensor product),
`L_C : C → D` localize at `W_H`, `W_C`, the comparison `L_C(F ∗ᶜ V) → L_H F ∗ L_C V` exhibits
`∗` as the right derived functor of `L_C ∘ ∗ᶜ`, and it carries the associativity and unit
constraints of `∗ᶜ` to those of `∗` (§7.8.2: the constraints of `∗` are induced from those
of `∗ᶜ`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §7.9.5, unnumbered.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §7.8.2, unnumbered.
Catalogue: rt-con-hecke-action-h-d-hc. -/
structure DerivedAction [MonoidalLeftAction Hc C] [MonoidalLeftAction H D] (LH : Hc ⥤ H)
    [LH.Monoidal] (LC : C ⥤ D) (WH : MorphismProperty Hc) (WC : MorphismProperty C)
    [WH.ContainsIdentities] [WC.ContainsIdentities] [LH.IsLocalization WH]
    [LC.IsLocalization WC] where
  /-- The comparison `L_C(F ∗ᶜ V) ⟶ L_H F ∗ L_C V`. -/
  comparison : Functor.uncurry.obj (curriedAction Hc C) ⋙ LC ⟶
    LH.prod LC ⋙ Functor.uncurry.obj (curriedAction H D)
  isRightDerived :
    (Functor.uncurry.obj (curriedAction H D)).IsRightDerivedFunctor comparison (WH.prod WC)
  /-- The comparison carries the associativity constraint of `∗ᶜ` to that of `∗`. -/
  comparison_assoc (F₁ F₂ : Hc) (V : C) :
    LC.map (αₗ F₁ F₂ V).hom ≫ comparison.app (F₁, F₂ ⊙ₗ V) ≫
        LH.obj F₁ ⊴ₗ comparison.app (F₂, V) =
      comparison.app (F₁ ⊗ F₂, V) ≫ Functor.OplaxMonoidal.δ LH F₁ F₂ ⊵ₗ LC.obj V ≫
        (αₗ (LH.obj F₁) (LH.obj F₂) (LC.obj V)).hom
  /-- The comparison carries the unit constraint of `∗ᶜ` to that of `∗`. -/
  comparison_unit (V : C) :
    LC.map (λₗ V).hom =
      comparison.app (𝟙_ Hc, V) ≫ Functor.OplaxMonoidal.η LH ⊵ₗ LC.obj V ≫ (λₗ (LC.obj V)).hom

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace AlgebraicGeometry

variable {k A P H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing P] [Algebra k P]
  [Algebra A P] [IsScalarTower k A P] [CommRing H] [HopfAlgebra k H]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- `V ↦ V_F` on morphisms: a map of `H`-comodules `f : V → W` induces `V_F → W_F`, the
restriction of `1 ⊗ f` to the cotensor products; on objects the functor is `DerOTorsor.twist`.
See more: Beilinson–Drinfeld, Quantization of Hitchin, §5.4.9, unnumbered.
Catalogue: rt-con-tensor-functor-hecke-action-associated-aut-z-o-equivariant-l. -/
def DerOTorsor.twistMap (F : DerOTorsor k A P H) {δV : V →ₗ[k] H ⊗[k] V}
    {δW : W →ₗ[k] H ⊗[k] W} (f : V →ₗ[k] W) (hf : δW ∘ₗ f = f.lTensor H ∘ₗ δV) :
    F.twist δV →ₗ[A] F.twist δW :=
  (AlgebraTensorModule.lTensor A P f).restrict fun x hx ↦ by
    have h₁ (y : P ⊗[k] V) : AlgebraTensorModule.rTensor k W F.coaction.toLinearMap
        (AlgebraTensorModule.lTensor A P f y) =
          f.lTensor (P ⊗[k] H) (AlgebraTensorModule.rTensor k V F.coaction.toLinearMap y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul p v => simp only [AlgebraTensorModule.lTensor_tmul, AlgebraTensorModule.rTensor_tmul,
          LinearMap.lTensor_tmul]
      | add y z hy hz => simp only [map_add, hy, hz]
    have h₂ (y : P ⊗[k] V) : (AlgebraTensorModule.assoc k k A P H W).symm
        (AlgebraTensorModule.lTensor A P δW (AlgebraTensorModule.lTensor A P f y)) =
          f.lTensor (P ⊗[k] H) ((AlgebraTensorModule.assoc k k A P H V).symm
            (AlgebraTensorModule.lTensor A P δV y)) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul p v =>
        simp only [AlgebraTensorModule.lTensor_tmul]
        rw [show δW (f v) = f.lTensor H (δV v) from LinearMap.congr_fun hf v]
        induction δV v using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.tmul_zero]
        | tmul h v' => simp only [LinearMap.lTensor_tmul, AlgebraTensorModule.assoc_symm_tmul]
        | add w w' hw hw' => simp only [map_add, TensorProduct.tmul_add, hw, hw']
      | add y z hy hz => simp only [map_add, hy, hz]
    simp only [DerOTorsor.twist, LinearMap.mem_eqLocus, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe] at hx ⊢
    rw [h₁, hx, ← h₂]

variable (H) in
/-- The coaction of `H` on `V ⊗ W` (the tensor product of `Rep ^LG`):
`v ⊗ w ↦ h h' ⊗ (v' ⊗ w')` for `δ_V v = h ⊗ v'`, `δ_W w = h' ⊗ w'` (multiplication in
`H = O(^LG)`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §5.4.9, unnumbered.
Catalogue: rt-con-tensor-functor-hecke-action-associated-aut-z-o-equivariant-l. -/
def tensorCoaction (δV : V →ₗ[k] H ⊗[k] V) (δW : W →ₗ[k] H ⊗[k] W) :
    V ⊗[k] W →ₗ[k] H ⊗[k] (V ⊗[k] W) :=
  (LinearMap.mul' k H).rTensor (V ⊗[k] W) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k H V H W).toLinearMap ∘ₗ TensorProduct.map δV δW

/-- The tensor structure of `V ↦ V_F`: `V_F ⊗_A W_F → (V ⊗ W)_F`,
`(p ⊗ v) ⊗ (q ⊗ w) ↦ pq ⊗ (v ⊗ w)` on the cotensor products (`ρ` is an algebra map), for the
coaction `tensorCoaction` on `V ⊗ W`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §5.4.9, unnumbered.
Catalogue: rt-con-tensor-functor-hecke-action-associated-aut-z-o-equivariant-l. -/
noncomputable def DerOTorsor.twistTensor (F : DerOTorsor k A P H) (δV : V →ₗ[k] H ⊗[k] V)
    (δW : W →ₗ[k] H ⊗[k] W) :
    F.twist δV ⊗[A] F.twist δW →ₗ[A] F.twist (tensorCoaction H δV δW) :=
  ((AlgebraTensorModule.rTensor k (V ⊗[k] W) (LinearMap.mul' A P) ∘ₗ
      (AlgebraTensorModule.tensorTensorTensorComm k k A A P V P W).toLinearMap) ∘ₗ
    TensorProduct.map (F.twist δV).subtype (F.twist δW).subtype).codRestrict _ fun z ↦ by
    let m := AlgebraTensorModule.rTensor k (V ⊗[k] W) (LinearMap.mul' A P) ∘ₗ
      (AlgebraTensorModule.tensorTensorTensorComm k k A A P V P W).toLinearMap
    let Φ := (LinearMap.mul' k (P ⊗[k] H)).rTensor (V ⊗[k] W) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k (P ⊗[k] H) V (P ⊗[k] H) W).toLinearMap
    have hm (p q : P) (v : V) (w : W) : m ((p ⊗ₜ v) ⊗ₜ (q ⊗ₜ w)) = (p * q) ⊗ₜ (v ⊗ₜ w) := by
      simp only [m, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        AlgebraTensorModule.tensorTensorTensorComm_tmul, AlgebraTensorModule.rTensor_tmul,
        LinearMap.mul'_apply]
    have h₁ (x : P ⊗[k] V) (y : P ⊗[k] W) :
        AlgebraTensorModule.rTensor k (V ⊗[k] W) F.coaction.toLinearMap (m (x ⊗ₜ y)) =
          Φ (AlgebraTensorModule.rTensor k V F.coaction.toLinearMap x ⊗ₜ
            AlgebraTensorModule.rTensor k W F.coaction.toLinearMap y) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
      | tmul p v =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
        | tmul q w =>
          simp only [hm, Φ, AlgebraTensorModule.rTensor_tmul, AlgHom.toLinearMap_apply, map_mul,
            LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
            TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
            LinearMap.mul'_apply]
    have h₂ (x : P ⊗[k] V) (y : P ⊗[k] W) :
        (AlgebraTensorModule.assoc k k A P H (V ⊗[k] W)).symm
          (AlgebraTensorModule.lTensor A P (tensorCoaction H δV δW) (m (x ⊗ₜ y))) =
        Φ ((AlgebraTensorModule.assoc k k A P H V).symm (AlgebraTensorModule.lTensor A P δV x) ⊗ₜ
          (AlgebraTensorModule.assoc k k A P H W).symm
            (AlgebraTensorModule.lTensor A P δW y)) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
      | tmul p v =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
        | tmul q w =>
          simp only [hm, AlgebraTensorModule.lTensor_tmul, tensorCoaction, LinearMap.coe_comp,
            Function.comp_apply, TensorProduct.map_tmul]
          induction δV v using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
          | add s s' hs hs' =>
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hs, hs']
          | tmul h v' =>
            induction δW w using TensorProduct.induction_on with
            | zero => simp only [TensorProduct.tmul_zero, map_zero]
            | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
            | tmul h' w' =>
              simp only [Φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
                TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
                LinearMap.mul'_apply, AlgebraTensorModule.assoc_symm_tmul,
                Algebra.TensorProduct.tmul_mul_tmul]
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, Submodule.zero_mem]
    | add z z' hz hz' => simp only [map_add]; exact Submodule.add_mem _ hz hz'
    | tmul x y =>
      have hx := x.2
      have hy := y.2
      change m ((x : P ⊗[k] V) ⊗ₜ (y : P ⊗[k] W)) ∈ F.twist (tensorCoaction H δV δW)
      simp only [DerOTorsor.twist, LinearMap.mem_eqLocus, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe] at hx hy ⊢
      rw [h₁, hx, hy, h₂]

/-- The unit of the tensor structure of `V ↦ V_F`: `A → k_F`, `a ↦ a ⊗ 1`, for the trivial
comodule `k` (`1 ↦ 1 ⊗ 1`); `ρ(a) = a ⊗ 1` since `ρ` is an `A`-algebra map.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §5.4.9, unnumbered.
Catalogue: rt-con-tensor-functor-hecke-action-associated-aut-z-o-equivariant-l. -/
noncomputable def DerOTorsor.twistUnit (F : DerOTorsor k A P H) :
    A →ₗ[A] F.twist (TensorProduct.mk k H k 1) :=
  LinearMap.toSpanSingleton A _ ⟨1 ⊗ₜ 1, by
    simp only [DerOTorsor.twist, LinearMap.mem_eqLocus, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, AlgebraTensorModule.rTensor_tmul, AlgebraTensorModule.lTensor_tmul,
      AlgHom.toLinearMap_apply, map_one, TensorProduct.mk_apply,
      AlgebraTensorModule.assoc_symm_tmul, Algebra.TensorProduct.one_def]⟩

end AlgebraicGeometry
