import Canon.Lemmas.StatementNotions.WebsterWilliamson.Etale.TensorPrime
import Canon.StatementNotions.WebsterWilliamson.QuotientStack
import Mathlib.RingTheory.RingHom.Etale

/-!
# The lisse-étale site of a quotient stack

The objects of the lisse-étale site of a quotient stack over a separable algebraic extension `F` of
its base field are the smooth maps to it from affine schemes of finite type over `F`, and the
coverings are étale.

## Main definitions

* `WebsterWilliamson.QuotientStack.LisseEtale S F`: the category of the smooth affine schemes over
  a quotient stack.
* `WebsterWilliamson.QuotientStack.lisseEtaleTopology S F`: the étale topology on it.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k]

/-- The smooth maps to a quotient stack over `k` from affine schemes of finite type over a separable
algebraic extension `F` of `k`. They are the affine schemes that are smooth over the stack over `F`
and have a lift to the space: `QuotientStack.SchemeAction.isSmooth_iff`. The group is that of a
smooth presentation, as an Artin stack has. For a group that is not smooth this is a mere default:
over the quotient of a point by the roots of unity whose order is the characteristic, only the empty
scheme is an object (`LisseEtale.Sanity.subsingleton_ring_of_charP`).

See more: ben-zvi-sakellaridis-venkatesh-relative p.157
Convention: `F = k` gives the lisse-étale site of the stack, an algebraic closure `F` that of the stack over `F`, where Weil sheaves live; the maps to the stack are those that lift to the space, as all maps do étale-locally for a smooth group; the category structure on this type has the maps over the stack. -/
@[nolint unusedArguments]
def LisseEtale (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [Algebra.IsSeparable k F] :
    Type 1 :=
  {p : (A : CommAlgCat.{0} k) × (F →ₐ[k] A) × S.Points A //
    p.2.1.toRingHom.FiniteType ∧ IsSmooth p.2.2}

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F]

namespace LisseEtale

section

variable (p : LisseEtale S F)

/-- The algebra of functions on the scheme. -/
def ring : CommAlgCat.{0} k := p.1.1

/-- The map from the scheme to the spectrum of `F`. -/
def structureMap : F →ₐ[k] p.ring := p.1.2.1

/-- The map from the scheme to the space. -/
def point : S.Points p.ring := p.1.2.2

/-- The map from the scheme to the quotient stack. -/
def object : S.groupoid.obj p.ring := ⟨(), p.point⟩

theorem finiteType : p.structureMap.toRingHom.FiniteType := p.2.1

theorem isSmooth : IsSmooth p.point := p.2.2

end

/-- A morphism of schemes over a quotient stack: a map of functions that is linear over `F`, and an
isomorphism of the maps to the quotient stack. -/
def Hom (p q : LisseEtale S F) : Type :=
  (f : q.ring →ₐ[k] p.ring) ×
    {_g : p.object ⟶ (S.groupoid.map (CommAlgCat.ofHom f)).obj q.object //
      f.comp q.structureMap = p.structureMap}

namespace Hom

variable {p q : LisseEtale S F}

section

variable (f : Hom p q)

/-- The map of functions. -/
def algHom : q.ring →ₐ[k] p.ring := f.1

/-- The element of the group that relates the two maps to the space. -/
def translation : S.Group p.ring := f.2.1.1

theorem translation_smul : f.translation • p.point = mapPoint f.algHom q.point := f.2.1.2

theorem comp_structureMap : f.algHom.comp q.structureMap = p.structureMap := f.2.2

end

/-- The morphism with the given map of functions and element of the group. -/
def mk (f : q.ring →ₐ[k] p.ring) (hf : f.comp q.structureMap = p.structureMap)
    (g : S.Group p.ring) (hg : g • p.point = mapPoint f q.point) : Hom p q :=
  ⟨f, ⟨g, hg⟩, hf⟩

@[ext]
theorem ext {f g : Hom p q} (h : f.algHom = g.algHom) (h' : f.translation = g.translation) :
    f = g := by
  obtain ⟨f, t, hf⟩ := f
  obtain ⟨g, t', hg⟩ := g
  obtain rfl : f = g := h
  obtain rfl : t = t' := Subtype.ext h'
  rfl

end Hom

instance : Category (LisseEtale S F) where
  Hom := Hom
  id p := .mk (AlgHom.id k _) (AlgHom.id_comp _) 1 ((one_smul _ _).trans (mapPoint_id _).symm)
  comp f g := .mk (f.algHom.comp g.algHom)
    (by rw [AlgHom.comp_assoc, g.comp_structureMap, f.comp_structureMap])
    (mapGroup f.algHom g.translation * f.translation)
    (by rw [mul_smul, f.translation_smul, ← mapPoint_smul, g.translation_smul, mapPoint_comp])
  id_comp f := Hom.ext (AlgHom.comp_id _) ((congrArg (· * _) (mapGroup_id _)).trans (mul_one _))
  comp_id f := Hom.ext (AlgHom.id_comp _) ((congrArg (· * _) (map_one _)).trans (one_mul _))
  assoc f g h := Hom.ext (AlgHom.comp_assoc ..) <|
    (congrArg (· * (mapGroup f.algHom g.translation * f.translation))
      (mapGroup_comp f.algHom g.algHom h.translation)).trans ((mul_assoc ..).symm.trans
        (congrArg (· * f.translation) (map_mul (mapGroup f.algHom) ..).symm))

variable {p q r : LisseEtale S F}

@[simp]
theorem algHom_id : (𝟙 p : p ⟶ p).algHom = AlgHom.id k _ := rfl

@[simp]
theorem translation_id : (𝟙 p : p ⟶ p).translation = 1 := rfl

@[simp]
theorem algHom_comp (f : p ⟶ q) (g : q ⟶ r) : (f ≫ g).algHom = f.algHom.comp g.algHom := rfl

@[simp]
theorem translation_comp (f : p ⟶ q) (g : q ⟶ r) :
    (f ≫ g).translation = mapGroup f.algHom g.translation * f.translation := rfl

/-- A morphism is étale, if the map of functions is étale. -/
def IsEtale (f : p ⟶ q) : Prop := f.algHom.toRingHom.Etale

theorem IsEtale.id : IsEtale (𝟙 p) :=
  .of_bijective Function.bijective_id

theorem IsEtale.comp {f : p ⟶ q} {g : q ⟶ r} (hf : IsEtale f) (hg : IsEtale g) :
    IsEtale (f ≫ g) :=
  RingHom.Etale.stableUnderComposition _ _ hg hf

section OfEtale

variable (p) (A : Type) [CommRing A] [Algebra k A] [Algebra p.ring A] [IsScalarTower k p.ring A]
  [Algebra.Etale p.ring A]

/-- An étale algebra over an object of the site. -/
def ofEtale : LisseEtale S F :=
  ⟨⟨.of k A, (IsScalarTower.toAlgHom k p.ring A).comp p.structureMap,
    mapPoint (IsScalarTower.toAlgHom k p.ring A) p.point⟩,
    .comp (RingHom.finiteType_algebraMap.2 inferInstance) p.finiteType,
    p.isSmooth.mapPoint _ (RingHom.formallyEtale_algebraMap.2 inferInstance)⟩

/-- The map from an étale algebra over an object of the site. -/
def ofEtaleMap : p.ofEtale A ⟶ p :=
  .mk (p := p.ofEtale A) (IsScalarTower.toAlgHom k p.ring A) rfl 1 (one_smul _ _)

theorem isEtale_ofEtaleMap : IsEtale (p.ofEtaleMap A) :=
  (RingHom.etale_algebraMap (R := p.ring) (S := A)).2 inferInstance

end OfEtale

/-- Étale morphisms have base changes: two points over the same point, one of them on an étale
scheme, come from one point of an étale scheme over the other. -/
theorem IsEtale.exists_pullback {f : p ⟶ r} {h : q ⟶ r} (hh : IsEtale h)
    (P : PrimeSpectrum p.ring) (Q : PrimeSpectrum q.ring)
    (hPQ : P.comap f.algHom.toRingHom = Q.comap h.algHom.toRingHom) :
    ∃ (s : LisseEtale S F) (h' : s ⟶ p) (f' : s ⟶ q) (T : PrimeSpectrum s.ring), IsEtale h' ∧
      h' ≫ f = f' ≫ h ∧ T.comap h'.algHom.toRingHom = P ∧ T.comap f'.algHom.toRingHom = Q := by
  let : Algebra r.ring p.ring := f.algHom.toRingHom.toAlgebra
  let : Algebra r.ring q.ring := h.algHom.toRingHom.toAlgebra
  have : IsScalarTower k r.ring p.ring := .of_algebraMap_eq fun c ↦ (f.algHom.commutes c).symm
  have : Algebra.Etale r.ring q.ring := hh
  obtain ⟨T, hT₁, hT₂⟩ := exists_primeSpectrum_tensorProduct P Q hPQ
  let s := p.ofEtale (p.ring ⊗[r.ring] q.ring)
  let i : p.ring →ₐ[k] s.ring := IsScalarTower.toAlgHom k p.ring (p.ring ⊗[r.ring] q.ring)
  have e (c : r.ring) : (Algebra.TensorProduct.includeRight (R := r.ring) (A := p.ring)).toRingHom
      (h.algHom c) = i (f.algHom c) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm
  let j : q.ring →ₐ[k] s.ring :=
    ⟨(Algebra.TensorProduct.includeRight (R := r.ring)).toRingHom, fun c ↦ by
      rw [← h.algHom.commutes, ← i.commutes, ← f.algHom.commutes]
      exact e _⟩
  have e' : j.comp h.algHom = i.comp f.algHom := AlgHom.ext e
  refine ⟨s, p.ofEtaleMap _, .mk j ?_ ((mapGroup j h.translation)⁻¹ * mapGroup i f.translation) ?_,
    T, isEtale_ofEtaleMap _ _, ?_, hT₁, hT₂⟩
  · rw [← h.comp_structureMap, ← AlgHom.comp_assoc, e', AlgHom.comp_assoc, f.comp_structureMap]
    rfl
  · change _ • mapPoint i p.point = _
    rw [mul_smul, ← mapPoint_smul, f.translation_smul, ← mapPoint_comp, ← e', mapPoint_comp,
      ← h.translation_smul, mapPoint_smul, inv_smul_smul]
  · exact Hom.ext e'.symm ((mul_one _).trans (mul_inv_cancel_left _ _).symm)

end LisseEtale

variable (S F)

open LisseEtale in
/-- The étale topology on the lisse-étale site: a sieve covers an object, if every point of the
object lies in the image of an étale morphism of the sieve. The sheaves are those on all schemes
that are smooth over the stack over `F`: `QuotientStack.SchemeAction.isEquivalence_toSmoothOver`.

See more: ben-zvi-sakellaridis-venkatesh-relative p.157 -/
def lisseEtaleTopology : GrothendieckTopology (LisseEtale S F) where
  sieves p := {R | ∀ P : PrimeSpectrum p.ring, ∃ (q : LisseEtale S F) (f : q ⟶ p), R f ∧ IsEtale f ∧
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

end WebsterWilliamson.QuotientStack
