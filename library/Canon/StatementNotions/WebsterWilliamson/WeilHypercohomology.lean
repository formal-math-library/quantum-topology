import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Functors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.NullSystems
import Canon.StatementNotions.WebsterWilliamson.RationalSystem
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Hypercohomology

A Weil sheaf on a quotient stack over a finite field has global sections over the algebraic closure,
and the Weil group acts on them. Their derived functors are the hypercohomology of complexes of Weil
sheaves. For complexes with rational coefficients it is a representation of the Weil group over the
algebraic closure of the `ℓ`-adic numbers.

## Main definitions

* `WebsterWilliamson.Weil.globalSections K`: the global sections of a projective system of sheaves.
* `WebsterWilliamson.Weil.globalSections.representation V`: the action of the Weil group on the
  global sections of a Weil sheaf.
* `WebsterWilliamson.Weil.pushforward S F R`: the direct image to a point.
* `WebsterWilliamson.Weil.derivedPushforward S F R j`: the derived functors of the direct image.
* `WebsterWilliamson.Weil.hypercohomology S F E j`: the hypercohomology in degree `j`.
-/

open CategoryTheory Idempotents TensorProduct

noncomputable section

/-- A linear map between representations of the integers is equivariant, if it commutes with the
generator. -/
theorem Representation.map_apply_of_generator {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {ρ : Representation R (Multiplicative ℤ) V}
    {ρ' : Representation R (Multiplicative ℤ) W} {f : V →ₗ[R] W}
    (h : ∀ x, f (ρ (.ofAdd 1) x) = ρ' (.ofAdd 1) (f x)) (g : Multiplicative ℤ) (x : V) :
    f (ρ g x) = ρ' g (f x) := by
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
  induction n generalizing x with
  | zero => simp
  | succ n hn =>
    rw [ofAdd_add, map_mul, map_mul]
    exact (hn _).trans (congrArg _ (h x))
  | pred n hn =>
    have h' : f (ρ (.ofAdd 1)⁻¹ x) = ρ' (.ofAdd 1)⁻¹ (f x) :=
      (ρ'.inv_apply_eq_iff.2 ((congrArg f (ρ.self_inv_apply _ x)).symm.trans (h _))).symm
    rw [sub_eq_add_neg, ofAdd_add, map_mul, map_mul, ofAdd_neg 1]
    exact (hn _).trans (congrArg _ h')

namespace WebsterWilliamson

/-- The extension of scalars for representations of a monoid. -/
def extendRep (R K G : Type) [CommRing R] [CommRing K] [Algebra R K] [Monoid G] :
    Rep.{1} R G ⥤ Rep.{1} K G where
  obj V := .of ((Module.End.baseChangeHom R K V).toMonoidHom.comp V.ρ)
  map {V W} f := Rep.ofHom ⟨LinearMap.baseChange K f.hom.toLinearMap, fun g ↦ by
    change LinearMap.baseChange K _ ∘ₗ LinearMap.baseChange K (V.ρ g) =
      LinearMap.baseChange K (W.ρ g) ∘ₗ LinearMap.baseChange K _
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, f.hom.isIntertwining']⟩
  map_id _ := Rep.hom_ext (Representation.IntertwiningMap.ext LinearMap.baseChange_id)
  map_comp f g := Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.baseChange_comp (f := f.hom.toLinearMap) (g := g.hom.toLinearMap)))

instance {R K G : Type} [CommRing R] [CommRing K] [Algebra R K] [Monoid G] :
    (extendRep R K G).Additive where
  map_add := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.baseChange_add _ _))

theorem extendRep_map_smul {C : Type*} [Category* C] [Preadditive C] {R K G : Type} [CommRing R]
    [CommRing K] [Algebra R K] [Monoid G] [Linear R C] (F : C ⥤ Rep.{1} R G) [F.Linear R] ⦃X Y : C⦄
    (r : R) (f : X ⟶ Y) :
    (F ⋙ extendRep R K G).map (r • f) = algebraMap R K r • (F ⋙ extendRep R K G).map f := by
  have h {V W : Rep.{1} R G} (g : V ⟶ W) :
      (extendRep R K G).map (r • g) = algebraMap R K r • (extendRep R K G).map g :=
    Rep.hom_ext (Representation.IntertwiningMap.ext ((LinearMap.baseChange_smul r _).trans
      (algebraMap_smul K r (LinearMap.baseChange K g.hom.toLinearMap)).symm))
  exact (congrArg (extendRep R K G).map (F.map_smul r f)).trans (h _)

namespace Weil

section Sections

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The global sections of a projective system of sheaves on a quotient stack: the families of
sections that are compatible with the restriction maps and with the maps of the system. -/
def globalSections (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) :
    Submodule R (∀ (m : ℕᵒᵖ) (p : (LisseEtale S F)ᵒᵖ), (K.obj m).obj.obj p) where
  carrier := {s | (∀ m ⦃p q⦄ (f : p ⟶ q), (K.obj m).obj.map f (s m p) = s m q) ∧
    ∀ ⦃m n⦄ (f : m ⟶ n) p, (K.map f).hom.app p (s m p) = s n p}
  add_mem' hs ht := ⟨fun m p q f ↦ by simp [hs.1 m f, ht.1 m f],
    fun m n f p ↦ by simp [hs.2 f p, ht.2 f p]⟩
  zero_mem' := ⟨fun _ _ _ _ ↦ map_zero _, fun _ _ _ _ ↦ map_zero _⟩
  smul_mem' c s hs := ⟨fun m p q f ↦ by simp [hs.1 m f], fun m n f p ↦ by simp [hs.2 f p]⟩

namespace globalSections

variable {K L : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- The map of global sections that a map of projective systems induces. -/
def map (φ : K ⟶ L) : globalSections K →ₗ[R] globalSections L where
  toFun s := ⟨fun m p ↦ (φ.app m).hom.app p (s.1 m p),
    fun m _ _ f ↦ (congr($((φ.app m).hom.naturality f) (s.1 m _))).symm.trans
      (congrArg _ (s.2.1 m f)),
    fun _ _ f p ↦ (congr(($(φ.naturality f)).hom.app p (s.1 _ p))).symm.trans
      (congrArg _ (s.2.2 f p))⟩
  map_add' _ _ := Subtype.ext (funext₂ fun _ _ ↦ map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext₂ fun _ _ ↦ map_smul _ _ _)

theorem bijective_map (φ : K ⟶ L) [IsIso φ] : Function.Bijective (map φ) :=
  Function.bijective_iff_has_inverse.2 ⟨map (inv φ), fun s ↦ Subtype.ext (funext₂ fun m p ↦
    congr(($(IsIso.hom_inv_id φ).app m).hom.app p (s.1 m p))), fun s ↦ Subtype.ext
      (funext₂ fun m p ↦ congr(($(IsIso.inv_hom_id φ).app m).hom.app p (s.1 m p)))⟩

variable (K) in
/-- The pullback of global sections under the Frobenius automorphism. -/
def pullback : globalSections K →ₗ[R] globalSections ((frobeniusPullback S F R).obj K) where
  toFun s := ⟨fun m _ ↦ s.1 m _, fun m _ _ _ ↦ s.2.1 m _, fun _ _ f _ ↦ s.2.2 f _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bijective_pullback : Function.Bijective (pullback K) := by
  let Φ := (LisseEtale.conj (S := S) (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm).op
  have h (p) : ∃ q, Φ.obj q = p := ⟨.op ((LisseEtale.conj _).obj p.unop),
    congrArg Opposite.op (LisseEtale.conj_obj_conj_symm_obj _ p.unop)⟩
  choose ψ hψ using h
  have key (t : globalSections ((frobeniusPullback S F R).obj K)) (m) {p q}
      (f : Φ.obj p ⟶ Φ.obj q) : (K.obj m).obj.map f (t.1 m p) = t.1 m q := by
    obtain ⟨g, rfl⟩ := Φ.map_surjective f
    exact t.2.1 m g
  refine ⟨fun s t h ↦ Subtype.ext (funext₂ fun m p ↦ ?_), fun t ↦ ⟨⟨fun m p ↦
    (K.obj m).obj.map (eqToHom (hψ p)) (t.1 m (ψ p)), fun m p q f ↦ ?_, fun m n f p ↦ ?_⟩,
      Subtype.ext (funext₂ fun m p ↦ key t m _)⟩⟩
  · rw [← hψ p]
    exact congr($h.1 m _)
  · have h {a b c d} (e : a = b) (f : b ⟶ c) (e' : d = c) (x : (K.obj m).obj.obj a) :
        (K.obj m).obj.map f ((K.obj m).obj.map (eqToHom e) x) = (K.obj m).obj.map (eqToHom e')
          ((K.obj m).obj.map (eqToHom e ≫ f ≫ eqToHom e'.symm) x) := by
      subst e e'
      simp
    exact (h (hψ p) f (hψ q) (t.1 m _)).trans (congrArg _ (key t m _))
  · exact congr($((K.map f).hom.naturality (eqToHom (hψ p))) (t.1 m _)).trans
      (congrArg _ (t.2.2 f _))

variable (V : WeilSystem S F R)

/-- The geometric Frobenius automorphism of the global sections of a Weil sheaf. -/
def frobenius : globalSections V.obj.a ≃ₗ[R] globalSections V.obj.a :=
  haveI : IsIso V.obj.str := V.property
  .ofBijective (map V.obj.str ∘ₗ pullback V.obj.a)
    (.comp (g := map V.obj.str) (bijective_map _) bijective_pullback)

theorem frobenius_apply (s : globalSections V.obj.a) (m p) :
    (frobenius V s).1 m p = (V.obj.str.app m).hom.app p (s.1 m _) := rfl

/-- The action of the Weil group on the global sections of a Weil sheaf. The generator acts as the
geometric Frobenius automorphism. -/
def representation : Representation R (Multiplicative ℤ) (globalSections V.obj.a) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (zpowersHom _ (frobenius V))

variable {V} {W : WeilSystem S F R} (φ : V ⟶ W)

theorem map_frobenius (s : globalSections V.obj.a) :
    map φ.hom.f (frobenius V s) = frobenius W (map φ.hom.f s) :=
  Subtype.ext <| funext₂ fun m p ↦ congr((($(φ.hom.h)).app m).hom.app p (s.1 m _)).symm

theorem representation_generator (s : globalSections V.obj.a) :
    representation V (.ofAdd 1) s = frobenius V s :=
  congr($(zpow_one (frobenius V)) s)

theorem map_representation (g : Multiplicative ℤ) (s : globalSections V.obj.a) :
    map φ.hom.f (representation V g s) = representation W g (map φ.hom.f s) :=
  Representation.map_apply_of_generator (fun s ↦ by
    rw [representation_generator, representation_generator, map_frobenius]) g s

end globalSections

open globalSections in
variable (S F R) in
/-- The direct image of Weil sheaves on a quotient stack to a point: the global sections over the
algebraic closure, with the action of the Weil group. -/
def pushforward : WeilSystem S F R ⥤ Rep.{1} R (Multiplicative ℤ) where
  obj V := .of (representation V)
  map φ := Rep.ofHom ⟨map φ.hom.f, fun g ↦ LinearMap.ext fun s ↦ map_representation φ g s⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (pushforward S F R).Additive where
  map_add := rfl

instance : (pushforward S F R).Linear R where
  map_smul _ _ := rfl

end Sections

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F]

/-- The derived functors of the direct image of Weil sheaves to a point. -/
def derivedPushforward (R : Type) [CommRing R] (j : ℤ) :
    DerivedCategory.Plus (WeilSystem S F R) ⥤ Rep.{1} R (Multiplicative ℤ) :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  (pushforward S F R).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ j

instance (R : Type) [CommRing R] (j : ℤ) : (derivedPushforward S F R j).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

instance (R : Type) [CommRing R] (j : ℤ) : (derivedPushforward S F R j).Linear R :=
  inferInstanceAs ((_ ⋙ _).Linear R)

section Localisation

variable {S F} {R : Type} [CommRing R]

/-- The global sections of the members from the `r`-th one on are those of the system. -/
theorem globalSections.bijective_map_transitionMap (V : WeilSystem S F R) (r : ℕ) :
    Function.Bijective (map ((transitionMap S F R r).app V).hom.f) :=
  ⟨fun s t h ↦ Subtype.ext (funext₂ fun m p ↦
    (s.2.2 (homOfLE (m.unop.le_add_right r)).op p).symm.trans (congr($(h).1
      (.op (m.unop + r)) p).trans (t.2.2 (homOfLE (m.unop.le_add_right r)).op p))),
    fun s ↦ ⟨⟨fun m p ↦ s.1 (.op (m.unop + r)) p, fun _ ↦ s.2.1 _, fun _ _ _ ↦ s.2.2 _⟩,
      Subtype.ext (funext₂ fun _ ↦ s.2.2 _)⟩⟩

instance (V : WeilSystem S F R) (r : ℕ) :
    IsIso ((pushforward S F R).map ((transitionMap S F R r).app V)) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (globalSections.bijective_map_transitionMap V r)

/-- The derived functors of the direct image to a point are zero on the complexes whose cohomology
is zero in the sense of Artin and Rees. -/
theorem isInvertedBy_derivedPushforward (j : ℤ) :
    (cohomologyProperty (nullSystem S F R)).trW.IsInvertedBy (derivedPushforward S F R j) :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  .of_comp _ _ (isInvertedBy_rightDerivedFunctorPlus _ fun _ ⟨r, hr⟩ ↦
    isZero_rightDerivedFunctorPlus_singleFunctor _ (τ := transitionMap S F R r)
      (fun _ ↦ inferInstance) (transitionMap_app_eq_zero hr)) _

end Localisation

/-- The derived functors of the direct image of `ℓ`-adic Weil sheaves to a point. -/
def adicPushforward (R : Type) [CommRing R] (j : ℤ) :
    AdicComplex S F R ⥤ Rep.{1} R (Multiplicative ℤ) :=
  Localization.lift (derivedPushforward S F R j) (isInvertedBy_derivedPushforward j)
    (AdicComplex.of S F R)

/-- The direct image of a complex of projective systems. -/
def adicPushforwardIso (R : Type) [CommRing R] (j : ℤ) :
    AdicComplex.of S F R ⋙ adicPushforward S F R j ≅ derivedPushforward S F R j :=
  Localization.fac _ _ _

instance (R : Type) [CommRing R] (j : ℤ) : (adicPushforward S F R j).Additive :=
  (Localization.functor_additive_iff (AdicComplex.of S F R)
    (cohomologyProperty (nullSystem S F R)).trW _).2
      (Functor.additive_of_iso (adicPushforwardIso S F R j).symm)

instance (R : Type) [CommRing R] (j : ℤ) : (adicPushforward S F R j).Linear R :=
  have : Localization.Lifting (AdicComplex.of S F R) (cohomologyProperty (nullSystem S F R)).trW
      (derivedPushforward S F R j) (adicPushforward S F R j) := ⟨adicPushforwardIso S F R j⟩
  (Localization.functor_linear_iff (AdicComplex.of S F R)
    (cohomologyProperty (nullSystem S F R)).trW R (derivedPushforward S F R j) _).1 inferInstance

variable [S.IsAlgebraic] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] (j : ℤ)

/-- The hypercohomology in degree `j` of complexes with rational coefficients, over the algebraic
closure `F`: the derived functor of the direct image to a point. It is a vector space over the
algebraic closure of the `ℓ`-adic numbers. The Weil group acts on it, and the generator acts as the
geometric Frobenius automorphism.

See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.11
Convention: the value is the vector space of p.10 together with the Frobenius automorphism of p.11, which is the geometric one: its eigenvalue on the second cohomology of the projective line is `q`. An `ℓ`-adic sheaf is a projective system and its global sections are the limit, so the derived functor is continuous `ℓ`-adic cohomology. The complexes are bounded. -/
def hypercohomology :
    RationalComplex S F E ⥤ Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℤ) :=
  (functorExtension _ _).obj <| ScalarExtension.lift
    (((constructibleComplex S F E).ι ⋙ adicPushforward S F _ j) ⋙ extendRep _ _ _)
      (extendRep_map_smul _)

instance : (hypercohomology S F E j).Additive :=
  inferInstanceAs ((functorExtension _ _).obj _).Additive

instance : (hypercohomology S F E j).Linear (AlgebraicClosure ℚ_[ℓ]) :=
  inferInstanceAs (((functorExtension _ _).obj _).Linear _)

end Weil

end WebsterWilliamson
