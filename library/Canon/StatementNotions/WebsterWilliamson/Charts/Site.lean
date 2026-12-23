import Canon.Lemmas.StatementNotions.WebsterWilliamson.Etale.TensorPrime
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Canon.StatementNotions.WebsterWilliamson.QuotientStack
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# The smooth étale site of a quotient stack, with its Frobenius map

The charts of a quotient stack over a finite field `k` are the smooth maps to it from affine
varieties over an algebraic closure `F` of `k`. They form a site with étale coverings.

The morphisms of charts are allowed to be semilinear: on `F` they may be a power of the Frobenius
automorphism. So the Weil group acts on a sheaf on this site, that is, it is a Weil sheaf. A chart
also carries a level, and the levels form a projective system. So a sheaf on this site is a
projective system of Weil sheaves, such as the system of the sheaves of integers modulo `ℓ ^ m`.

## Main definitions

* `WebsterWilliamson.QuotientStack.Chart S F`: the category of the charts.
* `WebsterWilliamson.QuotientStack.etaleTopology S F`: the étale topology.
* `WebsterWilliamson.Charts.WeilSheaf S F R`: the Weil sheaves of `R`-modules.
* `WebsterWilliamson.Charts.WeilComplex S F ℓ`: the derived category of the `ℓ`-adic Weil sheaves.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]

/-- The charts of a quotient stack over `k`: the smooth maps to it from affine varieties over the
field `F`, each with a level in a projective system. -/
def Chart : Type 1 :=
  (A : Type) × (_ : CommRing A) × (_ : Algebra k A) × (_ : Algebra F A) ×
    {p : S.Points A × ℕ // IsScalarTower k F A ∧ Algebra.FiniteType F A ∧ IsSmooth p.1}

variable {S F}

namespace Chart

section

variable (p : Chart S F)

/-- The algebra of functions on the variety. -/
def ring : Type := p.1

instance : CommRing p.ring := p.2.1

instance : Algebra k p.ring := p.2.2.1

instance : Algebra F p.ring := p.2.2.2.1

instance : IsScalarTower k F p.ring := p.2.2.2.2.2.1

instance : Algebra.FiniteType F p.ring := p.2.2.2.2.2.2.1

/-- The map from the variety to the space. -/
def point : S.Points p.ring := p.2.2.2.2.1.1

/-- The map from the variety to the quotient stack. -/
def object : S.groupoid.obj (.of k p.ring) := ⟨(), p.point⟩

theorem isSmooth : IsSmooth p.point := p.2.2.2.2.2.2.2

/-- The level in a projective system. -/
def level : ℕ := p.2.2.2.2.1.2

end

/-- The chart with the given algebra, point and level. -/
def mk (A : Type) [CommRing A] [Algebra k A] [Algebra F A] [h : IsScalarTower k F A]
    [h' : Algebra.FiniteType F A] (x : S.Points A) (hx : IsSmooth x) (m : ℕ) : Chart S F :=
  ⟨A, _, _, _, (x, m), h, h', hx⟩

variable [Fintype k] [Algebra.IsAlgebraic k F]

variable (k F) in
/-- The Frobenius automorphism `c ↦ c ^ q` of the field `F`, with `q` the number of elements
of `k`. -/
abbrev frobenius : F ≃ₐ[k] F := FiniteField.frobeniusAlgEquivOfAlgebraic k F

/-- A morphism of charts over a quotient stack: a map of functions that on the field `F` is the
inverse of a power of the Frobenius automorphism, and an isomorphism of the maps to the quotient
stack. The level does not fall. -/
def Hom (p q : Chart S F) : Type :=
  (f : q.ring →ₐ[k] p.ring) × (p.object ⟶ (S.groupoid.map (CommAlgCat.ofHom f)).obj q.object) ×
    {n : ℤ // (∀ c : F, f (algebraMap F _ ((frobenius k F ^ n) c)) = algebraMap F _ c) ∧
      p.level ≤ q.level}

namespace Hom

variable {p q : Chart S F}

section

variable (f : Hom p q)

/-- The map of functions. -/
def algHom : q.ring →ₐ[k] p.ring := f.1

/-- The power of the Frobenius automorphism. -/
def power : ℤ := f.2.2.1

theorem algHom_frobenius (c : F) :
    f.algHom (algebraMap F _ ((frobenius k F ^ f.power) c)) = algebraMap F _ c :=
  f.2.2.2.1 c

/-- The element of the group that relates the two maps to the space. -/
def translation : S.Group p.ring := f.2.1.1

theorem translation_smul : f.translation • p.point = mapPoint f.algHom q.point := f.2.1.2

include f in
theorem level_le : p.level ≤ q.level := f.2.2.2.2

end

/-- The morphism with the given map of functions, power and element of the group. -/
def mk (f : q.ring →ₐ[k] p.ring) (n : ℤ)
    (hf : ∀ c : F, f (algebraMap F _ ((frobenius k F ^ n) c)) = algebraMap F _ c)
    (g : S.Group p.ring) (hg : g • p.point = mapPoint f q.point) (h : p.level ≤ q.level) :
    Hom p q :=
  ⟨f, ⟨g, hg⟩, n, hf, h⟩

section

variable {f : q.ring →ₐ[k] p.ring} {n : ℤ} {g : S.Group p.ring} (hf hg h)

@[simp]
theorem algHom_mk : (mk f n hf g hg h).algHom = f := rfl

@[simp]
theorem power_mk : (mk f n hf g hg h).power = n := rfl

@[simp]
theorem translation_mk : (mk f n hf g hg h).translation = g := rfl

end

@[ext]
theorem ext {f g : Hom p q} (h : f.algHom = g.algHom) (h' : f.power = g.power)
    (h'' : f.translation = g.translation) : f = g := by
  obtain ⟨f, t, n, hf⟩ := f
  obtain ⟨g, t', n', hg⟩ := g
  obtain rfl : f = g := h
  obtain rfl : n = n' := h'
  obtain rfl : t = t' := Subtype.ext h''
  rfl

end Hom

instance : Category (Chart S F) where
  Hom := Hom
  id p := .mk (AlgHom.id k _) 0 (by simp) 1 (by simp) le_rfl
  comp f g := .mk (f.algHom.comp g.algHom) (f.power + g.power)
    (fun c ↦ by
      rw [add_comm, zpow_add, AlgEquiv.mul_apply, AlgHom.comp_apply, g.algHom_frobenius,
        f.algHom_frobenius])
    (mapGroup f.algHom g.translation * f.translation)
    (by rw [mul_smul, f.translation_smul, ← mapPoint_smul, g.translation_smul, mapPoint_comp])
    (f.level_le.trans g.level_le)
  id_comp f := Hom.ext (AlgHom.comp_id _) (zero_add _)
    ((congrArg (· * _) (mapGroup_id _)).trans (mul_one _))
  comp_id f := Hom.ext (AlgHom.id_comp _) (add_zero _)
    ((congrArg (· * _) (map_one _)).trans (one_mul _))
  assoc f g h := Hom.ext (AlgHom.comp_assoc ..) (add_assoc ..) (by
    change mapGroup (f.algHom.comp g.algHom) _ * (_ * _) = mapGroup _ (_ * _) * _
    rw [mapGroup_comp, map_mul, mul_assoc])

variable {p q r : Chart S F}

@[simp]
theorem algHom_id : (𝟙 p : p ⟶ p).algHom = AlgHom.id k _ := rfl

@[simp]
theorem power_id : (𝟙 p : p ⟶ p).power = 0 := rfl

@[simp]
theorem translation_id : (𝟙 p : p ⟶ p).translation = 1 := rfl

@[simp]
theorem algHom_comp (f : p ⟶ q) (g : q ⟶ r) : (f ≫ g).algHom = f.algHom.comp g.algHom := rfl

@[simp]
theorem power_comp (f : p ⟶ q) (g : q ⟶ r) : (f ≫ g).power = f.power + g.power := rfl

@[simp]
theorem translation_comp (f : p ⟶ q) (g : q ⟶ r) :
    (f ≫ g).translation = mapGroup f.algHom g.translation * f.translation := rfl

/-- A morphism of charts is étale, if it is linear over `F`, keeps the level, and is étale. -/
def IsEtale (f : p ⟶ q) : Prop :=
  f.power = 0 ∧ p.level = q.level ∧ f.algHom.toRingHom.Etale

theorem IsEtale.power_eq {f : p ⟶ q} (hf : IsEtale f) : f.power = 0 := hf.1

theorem IsEtale.level_eq {f : p ⟶ q} (hf : IsEtale f) : p.level = q.level := hf.2.1

theorem IsEtale.etale {f : p ⟶ q} (hf : IsEtale f) : f.algHom.toRingHom.Etale := hf.2.2

theorem IsEtale.id : IsEtale (𝟙 p) :=
  ⟨rfl, rfl, .of_bijective Function.bijective_id⟩

theorem IsEtale.comp {f : p ⟶ q} {g : q ⟶ r} (hf : IsEtale f) (hg : IsEtale g) :
    IsEtale (f ≫ g) :=
  ⟨by simp [hf.power_eq, hg.power_eq], hf.level_eq.trans hg.level_eq,
    RingHom.Etale.stableUnderComposition _ _ hg.etale hf.etale⟩

section OfEtale

variable (p) (A : Type) [CommRing A] [Algebra p.ring A] [Algebra.Etale p.ring A]

/-- An étale algebra over a chart is a chart. -/
def ofEtale : Chart S F :=
  letI := Algebra.compHom A (algebraMap k p.ring)
  letI := Algebra.compHom A (algebraMap F p.ring)
  haveI : IsScalarTower k F A := .of_algebraMap_eq fun c ↦
    congrArg (algebraMap p.ring A) (IsScalarTower.algebraMap_apply k F p.ring c)
  haveI : IsScalarTower F p.ring A := .of_algebraMap_eq fun _ ↦ rfl
  haveI : Algebra.FiniteType F A := .trans (S := p.ring) inferInstance inferInstance
  .mk A (mapPoint ⟨algebraMap p.ring A, fun _ ↦ rfl⟩ p.point)
    (p.isSmooth.mapPoint _ (RingHom.formallyEtale_algebraMap.2 inferInstance)) p.level

instance : Algebra p.ring (p.ofEtale A).ring := inferInstanceAs (Algebra p.ring A)

instance : Algebra.Etale p.ring (p.ofEtale A).ring := inferInstanceAs (Algebra.Etale p.ring A)

instance : IsScalarTower k p.ring (p.ofEtale A).ring := .of_algebraMap_eq fun _ ↦ rfl

instance : IsScalarTower F p.ring (p.ofEtale A).ring := .of_algebraMap_eq fun _ ↦ rfl

/-- The map to a chart from an étale algebra over it. -/
def ofEtaleMap : p.ofEtale A ⟶ p :=
  .mk (IsScalarTower.toAlgHom k p.ring _) 0
    (fun c ↦ (IsScalarTower.algebraMap_apply F p.ring _ c).symm) 1 (one_smul _ _) le_rfl

theorem isEtale_ofEtaleMap : IsEtale (p.ofEtaleMap A) :=
  ⟨rfl, rfl, RingHom.etale_algebraMap.2 inferInstance⟩

end OfEtale

/-- Étale morphisms of charts have base changes: two points of charts over the same point, one of
them on an étale chart, come from one point of an étale chart over the other. -/
theorem IsEtale.exists_pullback {f : p ⟶ r} {h : q ⟶ r} (hh : IsEtale h)
    (P : PrimeSpectrum p.ring) (Q : PrimeSpectrum q.ring)
    (hPQ : P.comap f.algHom.toRingHom = Q.comap h.algHom.toRingHom) :
    ∃ (s : Chart S F) (h' : s ⟶ p) (f' : s ⟶ q) (T : PrimeSpectrum s.ring), IsEtale h' ∧
      h' ≫ f = f' ≫ h ∧ T.comap h'.algHom.toRingHom = P ∧ T.comap f'.algHom.toRingHom = Q := by
  let : Algebra r.ring p.ring := f.algHom.toRingHom.toAlgebra
  let : Algebra r.ring q.ring := h.algHom.toRingHom.toAlgebra
  have : Algebra.Etale r.ring q.ring := hh.etale
  obtain ⟨T, hT₁, hT₂⟩ := exists_primeSpectrum_tensorProduct P Q hPQ
  let s := p.ofEtale (p.ring ⊗[r.ring] q.ring)
  let i : p.ring →ₐ[k] s.ring := IsScalarTower.toAlgHom k _ _
  have e (c : r.ring) : (Algebra.TensorProduct.includeRight (R := r.ring) (A := p.ring)).toRingHom
      (h.algHom c) = i (f.algHom c) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm
  let j : q.ring →ₐ[k] s.ring :=
    ⟨(Algebra.TensorProduct.includeRight (R := r.ring)).toRingHom, fun c ↦ by
      rw [← h.algHom.commutes, ← i.commutes, ← f.algHom.commutes]
      exact e _⟩
  have e' : j.comp h.algHom = i.comp f.algHom := AlgHom.ext e
  refine ⟨s, p.ofEtaleMap _, .mk j f.power (fun c ↦ ?_) ((mapGroup j h.translation)⁻¹ *
    mapGroup i f.translation) ?_ ?_, T, isEtale_ofEtaleMap _ _, ?_, hT₁, hT₂⟩
  · have h₁ := h.algHom_frobenius ((frobenius k F ^ f.power) c)
    rw [hh.power_eq, zpow_zero, AlgEquiv.one_apply] at h₁
    rw [← h₁]
    refine (e _).trans ?_
    rw [f.algHom_frobenius]
    exact (IsScalarTower.algebraMap_apply F p.ring s.ring c).symm
  · change _ • mapPoint i p.point = _
    rw [mul_smul, ← mapPoint_smul, f.translation_smul, ← mapPoint_comp, ← e', mapPoint_comp,
      ← h.translation_smul, mapPoint_smul, inv_smul_smul]
  · exact f.level_le.trans_eq hh.level_eq.symm
  · refine Hom.ext e'.symm ?_ ?_
    · exact (zero_add _).trans ((congrArg (f.power + ·) hh.power_eq).trans (add_zero _)).symm
    · exact (mul_one _).trans (mul_inv_cancel_left _ _).symm

end Chart

variable (S F) [Fintype k] [Algebra.IsAlgebraic k F]

open Chart in
/-- The étale topology on the charts: a sieve covers a chart, if every point of the chart lies in
the image of an étale morphism of the sieve. -/
def etaleTopology : GrothendieckTopology (Chart S F) where
  sieves p := {R | ∀ P : PrimeSpectrum p.ring, ∃ (q : Chart S F) (f : q ⟶ p), R f ∧ IsEtale f ∧
    P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom)}
  top_mem' p P := ⟨p, 𝟙 p, trivial, .id, P, rfl⟩
  pullback_stable' p q R f hR P := by
    obtain ⟨r, h, hR, hh, Q, hQ⟩ := hR (P.comap f.algHom.toRingHom)
    obtain ⟨s, h', f', T, hh', e, h₁, -⟩ := hh.exists_pullback P Q hQ.symm
    exact ⟨s, h', by rw [Sieve.pullback_apply, e]; exact R.downward_closed hR f', hh', T, h₁⟩
  transitive' p R hR R' hR' P := by
    obtain ⟨q, f, hf, hf', Q, rfl⟩ := hR P
    obtain ⟨s, g, hg, hg', T, rfl⟩ := hR' hf Q
    exact ⟨s, g ≫ f, hg, hg'.comp hf', T, rfl⟩

namespace Chart

variable {S F} (p : Chart S F) {A : Type} [CommRing A] [Algebra F A] [Algebra k A]
  [IsScalarTower k F A] [Algebra.FiniteType F A] (e : p.ring ≃ₐ[F] A)

/-- The chart with another model of its algebra of functions. -/
def ofAlgEquiv : Chart S F :=
  .mk A (mapPoint (AlgHom.restrictScalars k e.toAlgHom) p.point)
    (p.isSmooth.mapPoint _ (RingHom.Etale.of_bijective e.bijective).formallyEtale) p.level

/-- A chart does not depend on the model of its algebra of functions. -/
def ofAlgEquivIso : p.ofAlgEquiv e ≅ p :=
  let a : p.ring →ₐ[k] A := AlgHom.restrictScalars k e.toAlgHom
  let b : A →ₐ[k] p.ring := AlgHom.restrictScalars k e.symm.toAlgHom
  have h : b.comp a = AlgHom.id k _ := AlgHom.ext e.symm_apply_apply
  { hom := .mk a 0 e.commutes 1 (one_smul _ _) le_rfl
    inv := .mk b 0 e.symm.commutes 1 (by
      rw [one_smul]
      refine Eq.trans ?_ (mapPoint_comp b a p.point)
      rw [h, mapPoint_id]) le_rfl
    hom_inv_id := Hom.ext (AlgHom.ext e.apply_symm_apply) rfl
      ((mul_one _).trans (map_one (mapGroup a)))
    inv_hom_id := Hom.ext h rfl ((mul_one _).trans (map_one (mapGroup b))) }

instance : EssentiallySmall.{0} (Chart S F) := by
  let D := Σ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) F)),
    {x : S.Points (MvPolynomial (Fin n) F ⧸ I) // IsSmooth x} × ℕ
  let f (d : D) : Skeleton (Chart S F) := toSkeleton
    (.mk (MvPolynomial (Fin d.1) F ⧸ d.2.1) d.2.2.1.1 d.2.2.1.2 d.2.2.2)
  have hf : Function.Surjective f := fun X ↦ by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep X
    have : Algebra.FiniteType F p.ring := inferInstance
    obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
    let q := p.ofAlgEquiv (Ideal.quotientKerAlgEquivOfSurjective hg).symm
    exact ⟨⟨n, RingHom.ker g, ⟨q.point, q.isSmooth⟩, q.level⟩, congr_toSkeleton_of_iso
      (p.ofAlgEquivIso _)⟩
  exact (essentiallySmall_iff _).2 ⟨small_of_surjective hf, inferInstance⟩

end Chart

instance (R : Type) [Ring R] : Abelian (Sheaf (etaleTopology S F) (ModuleCat.{0} R)) :=
  inferInstance

instance (R : Type) [Ring R] : HasDerivedCategory (Sheaf (etaleTopology S F) (ModuleCat.{0} R)) :=
  HasDerivedCategory.standard _

end WebsterWilliamson.QuotientStack

namespace WebsterWilliamson.Charts

/-- The category of the Weil sheaves of `R`-modules on a quotient stack over a finite field: the
sheaves of `R`-modules on its charts. They are the projective systems of sheaves on the lisse-étale
site of the quotient stack over `F`, each with an isomorphism with its inverse image under the
Frobenius map, by `WebsterWilliamson.QuotientStack.SchemeAction.exists_weilSheaf_equivalence`.

Let `F` be an algebraic closure of the finite field, and let the quotients of `R` by the powers of
`ℓ` be finite. The constructible Weil sheaves on a variety are the constructible `ℓ`-adic sheaves
`M` with their Frobenius maps `Fr^* M ≅ M`, by
`WebsterWilliamson.SmallSite.exists_weilSheaf_equivalence`. Those on a quotient stack are the
equivariant constructible `ℓ`-adic sheaves, by
`WebsterWilliamson.QuotientStack.exists_equivalence_equivariant`. -/
abbrev WeilSheaf {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] (R : Type) [Ring R] : Type _ :=
  Sheaf (S.etaleTopology F) (ModuleCat.{0} R)

/-- The category of the `ℓ`-adic Weil complexes on a quotient stack: the bounded below derived
category of the Weil sheaves of modules over the `ℓ`-adic integers. -/
abbrev WeilComplex {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime] : Type _ :=
  DerivedCategory.Plus (WeilSheaf S F ℤ_[ℓ])

end WebsterWilliamson.Charts
