import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Functors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.StatementNotions.WebsterWilliamson.Charts.RationalComplex
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology

/-!
# Hypercohomology

A Weil sheaf on a quotient stack over a finite field has global sections over the algebraic closure,
and the Weil group acts on them. Their derived functors are the hypercohomology of complexes of Weil
sheaves. For complexes with rational coefficients it is a representation of the Weil group over the
algebraic closure of the `ℓ`-adic numbers.

## Main definitions

* `WebsterWilliamson.Charts.geometricSections E`: the global sections of `E` over the algebraic
  closure.
* `WebsterWilliamson.Charts.geometricSections.representation E`: the action of the Weil group.
* `WebsterWilliamson.Charts.pushforward S F R`: the direct image to a point.
* `WebsterWilliamson.Charts.hypercohomology S F E j`: the hypercohomology in degree `j`.
-/

open CategoryTheory Idempotents TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack.Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (p : Chart S F) (n : ℤ)

/-- The conjugate of a chart under a power of the Frobenius automorphism: the same map to the
quotient stack, with another structure over `F`. -/
def conj : Chart S F :=
  let φ := (algebraMap F p.ring).comp (frobenius k F ^ (-n) : F ≃ₐ[k] F).toRingEquiv.toRingHom
  have h (c : k) : algebraMap k p.ring c = φ (algebraMap k F c) :=
    (IsScalarTower.algebraMap_apply k F p.ring c).trans
      (congrArg (algebraMap F p.ring) ((frobenius k F ^ (-n)).commutes c).symm)
  have h' : φ.FiniteType := .comp (RingHom.finiteType_algebraMap.2 inferInstance)
    (.of_surjective _ (frobenius k F ^ (-n)).surjective)
  @Chart.mk _ _ S F _ _ p.ring _ _ φ.toAlgebra
    (@IsScalarTower.of_algebraMap_eq _ _ _ _ _ _ _ φ.toAlgebra _ h) h' p.point p.isSmooth p.level

/-- The map from a chart to its conjugate. -/
def toConj : p ⟶ p.conj n :=
  .mk (AlgHom.id k p.ring) n (fun c ↦ congrArg (algebraMap F p.ring) (by
    rw [zpow_neg]
    exact (frobenius k F ^ n).symm_apply_apply c)) 1 ((one_smul _ _).trans (mapPoint_id _).symm)
    le_rfl

variable {p n}

/-- A map between charts is the map from the first chart to a conjugate, followed by a map that is
linear over `F`. -/
theorem exists_toConj_comp {q : Chart S F} (f : p ⟶ q) (hf : f.power = n) :
    ∃ g : p.conj n ⟶ q, g.power = 0 ∧ p.toConj n ≫ g = f := by
  subst hf
  refine ⟨.mk (p := p.conj f.power) f.algHom 0 (fun c ↦ ?_) f.translation f.translation_smul
    f.level_le, rfl, Hom.ext (AlgHom.id_comp _) (add_zero _) ?_⟩
  · refine Eq.trans ?_ (f.algHom_frobenius ((frobenius k F ^ (-f.power)) c))
    rw [← AlgEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
    rfl
  · exact (mul_one _).trans (mapGroup_id _)

end WebsterWilliamson.QuotientStack.Chart

namespace WebsterWilliamson.Charts

open QuotientStack

variable {k : Type} [Field k] [Fintype k]

section Sections

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {R : Type} [CommRing R]

/-- The global sections of a Weil sheaf over the algebraic closure `F`: the families of sections on
all charts that are compatible with the maps that are linear over `F`. -/
def geometricSections (E : WeilSheaf S F R) : Submodule R (∀ p : Chart S F, E.obj.obj (.op p)) where
  carrier := {s | ∀ ⦃p q : Chart S F⦄ (f : p ⟶ q), f.power = 0 → E.obj.map f.op (s q) = s p}
  add_mem' hs ht p q f hf := by simp [hs f hf, ht f hf]
  zero_mem' p q f hf := by simp
  smul_mem' c s hs p q f hf := by simp [hs f hf]

namespace geometricSections

variable {E : WeilSheaf S F R} (s : geometricSections E)

theorem map_eq_map {p q r : Chart S F} {n : ℤ} (f : p ⟶ q) (g : p ⟶ r) (hf : f.power = n)
    (hg : g.power = n) : E.obj.map f.op (s.1 q) = E.obj.map g.op (s.1 r) := by
  obtain ⟨f', hf', rfl⟩ := Chart.exists_toConj_comp f hf
  obtain ⟨g', hg', rfl⟩ := Chart.exists_toConj_comp g hg
  simp [s.2 f' hf', s.2 g' hg']

/-- The action of an element of the Weil group on the global sections over the algebraic closure. -/
def weilAction (n : ℤ) : geometricSections E →ₗ[R] geometricSections E where
  toFun s := ⟨fun p ↦ E.obj.map (p.toConj n).op (s.1 (p.conj n)), fun p q f hf ↦ by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    exact map_eq_map s _ _ ((congrArg (· + n) hf).trans (zero_add n)) rfl⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smul _ _ _)

/-- Let `f` be a map from a chart `p` to a chart `q` that on `F` is the inverse of the `n`-th power
of the Frobenius automorphism. The image of a global section `s` under the `n`-th power of the
geometric Frobenius automorphism is on `p` the inverse image of `s` on `q`. -/
theorem weilAction_apply {p q : Chart S F} (f : p ⟶ q) {n : ℤ} (hf : f.power = n) :
    (weilAction n s).1 p = E.obj.map f.op (s.1 q) :=
  map_eq_map s _ _ rfl hf

theorem weilAction_add (m n : ℤ) : weilAction (m + n) s = weilAction m (weilAction n s) :=
  Subtype.ext <| funext fun p ↦ by
    refine (weilAction_apply s (p.toConj m ≫ (p.conj m).toConj n) rfl).trans ?_
    rw [op_comp, Functor.map_comp]
    rfl

theorem weilAction_zero : weilAction 0 s = s :=
  Subtype.ext <| funext fun _ ↦ s.2 _ rfl

variable (E) in
/-- The action of the Weil group on the global sections over the algebraic closure. The generator
acts as the geometric Frobenius automorphism. -/
def representation : Representation R (Multiplicative ℤ) (geometricSections E) where
  toFun n := weilAction n.toAdd
  map_one' := LinearMap.ext weilAction_zero
  map_mul' _ _ := LinearMap.ext fun s ↦ weilAction_add s _ _

variable {E' : WeilSheaf S F R} (φ : E ⟶ E')

/-- The map of global sections that a map of sheaves induces. -/
def map : geometricSections E →ₗ[R] geometricSections E' where
  toFun s := ⟨fun p ↦ φ.hom.app (.op p) (s.1 p), fun _ q f hf ↦
    (congr($(φ.hom.naturality f.op) (s.1 q))).symm.trans (congrArg _ (s.2 f hf))⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smul _ _ _)

theorem map_weilAction (n : ℤ) : map φ (weilAction n s) = weilAction n (map φ s) :=
  Subtype.ext <| funext fun p ↦ congr($(φ.hom.naturality (p.toConj n).op) (s.1 _))

end geometricSections

open geometricSections in
variable (S F R) in
/-- The direct image of Weil sheaves on a quotient stack to a point: the global sections over the
algebraic closure, with the action of the Weil group. -/
def pushforward : WeilSheaf S F R ⥤ Rep.{1} R (Multiplicative ℤ) where
  obj E := .of (representation E)
  map φ := Rep.ofHom ⟨map φ, fun n ↦ LinearMap.ext fun s ↦ map_weilAction s φ n.toAdd⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (pushforward S F R).Additive where
  map_add := rfl

instance : (pushforward S F R).Linear R where
  map_smul _ _ := rfl

end Sections

variable (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]

/-- The derived functors of the direct image of Weil sheaves to a point. -/
def derivedPushforward (R : Type) [CommRing R] (j : ℤ) :
    DerivedCategory.Plus (WeilSheaf S F R) ⥤ Rep.{1} R (Multiplicative ℤ) :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  (pushforward S F R).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ j

instance (R : Type) [CommRing R] (j : ℤ) : (derivedPushforward S F R j).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

instance (R : Type) [CommRing R] (j : ℤ) : (derivedPushforward S F R j).Linear R :=
  inferInstanceAs ((_ ⋙ _).Linear R)

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] (j : ℤ)

/-- The hypercohomology in degree `j` of complexes with rational coefficients, over the algebraic
closure `F`: the derived functor of the direct image to a point. The Weil group acts on it, and its
generator acts as the geometric Frobenius automorphism. The coefficients are extended to the
algebraic closure of the `ℓ`-adic numbers. -/
def hypercohomology :
    RationalComplex S F E ⥤ Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℤ) :=
  (functorExtension _ _).obj <| ScalarExtension.lift
    (((constructibleComplex S F (IntegerRing E) ℓ).ι ⋙ derivedPushforward S F _ j) ⋙
      extendRep _ _ _) (extendRep_map_smul _)

instance : (hypercohomology S F E j).Additive :=
  inferInstanceAs ((functorExtension _ _).obj _).Additive

instance : (hypercohomology S F E j).Linear (AlgebraicClosure ℚ_[ℓ]) :=
  inferInstanceAs (((functorExtension _ _).obj _).Linear _)

end WebsterWilliamson.Charts
