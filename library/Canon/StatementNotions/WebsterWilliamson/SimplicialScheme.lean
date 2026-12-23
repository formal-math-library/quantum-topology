import Canon.Lemmas.StatementNotions.WebsterWilliamson.Etale.TensorPrime
import Canon.StatementNotions.WebsterWilliamson.QuotientStack
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.RingTheory.RingHom.Etale

/-!
# The étale site of a simplicial scheme

The quotient of a variety `X` by an algebraic group `G` has a simplicial scheme with the schemes
`G ^ n × X`. The sheaves on a simplicial scheme are the sheaves on a site: its objects are the
schemes that are étale over one of the schemes of the simplicial scheme, and its morphisms lie over
the simplicial maps. All schemes are given by their points with values in algebras.

## Main definitions

* `WebsterWilliamson.QuotientStack.simplicialScheme S`: the simplicial scheme `(G ^ n × X)_n`.
* `WebsterWilliamson.SimplicialEtale X`: the affine schemes that are étale over a simplicial scheme.
* `WebsterWilliamson.SimplicialEtale.topology X`: the étale topology on them.
-/

open CategoryTheory Simplicial Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

variable {k : Type}

section

variable [CommRing k]

/-- The simplicial scheme of a quotient stack `[X / G]`: the nerve of its groupoid. An `n`-simplex
is a chain of `n` maps of the groupoid, which is a point of `G ^ n × X`.

See more: ginzburg-perverse-loop-group p.82 -/
def QuotientStack.simplicialScheme (S : QuotientStack k) : CommAlgCat.{0} k ⥤ SSet.{0} :=
  S.groupoid ⋙ Grpd.forgetToCat ⋙ nerveFunctor

variable {X : CommAlgCat.{0} k ⥤ Type} {A B : CommAlgCat.{0} k}

/-- A map `x` from the spectrum of `A` to a space `X` is étale: it has the unique lifting property
for the quotients by ideals with square zero. -/
def IsEtalePoint (x : X.obj A) : Prop :=
  ∀ (B : CommAlgCat.{0} k) (I : Ideal B), I ^ 2 = ⊥ → ∀ (y : X.obj B) (f : A →ₐ[k] B ⧸ I),
    X.map (CommAlgCat.ofHom f) x = X.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)) y →
      ∃! f' : A →ₐ[k] B, (Ideal.Quotient.mkₐ k I).comp f' = f ∧ X.map (CommAlgCat.ofHom f') x = y

/-- The composition of an étale map with an étale map of affine schemes is étale. -/
theorem IsEtalePoint.map {x : X.obj A} (hx : IsEtalePoint x) (u : A →ₐ[k] B)
    (hu : u.toRingHom.FormallyEtale) : IsEtalePoint (X.map (CommAlgCat.ofHom u) x) := by
  intro D I hI y f h
  have e {E : Type} [CommRing E] [Algebra k E] (g : B →ₐ[k] E) :
      X.map (CommAlgCat.ofHom (g.comp u)) x =
        X.map (CommAlgCat.ofHom g) (X.map (CommAlgCat.ofHom u) x) :=
    congr($(X.map_comp (CommAlgCat.ofHom u) (CommAlgCat.ofHom g)) x)
  obtain ⟨f₀, ⟨h₁, h₂⟩, h₃⟩ := hx D I hI y (f.comp u) ((e f).trans h)
  let : Algebra A B := u.toRingHom.toAlgebra
  let : Algebra A D := f₀.toRingHom.toAlgebra
  have : Algebra.FormallyEtale A B := hu
  let fA : B →ₐ[A] D ⧸ I := ⟨f.toRingHom, fun a ↦ (congr($h₁ a)).symm⟩
  obtain ⟨f₁, h₄⟩ := (Algebra.FormallyEtale.comp_bijective (R := A) (A := B) I hI).2 fA
  let f₂ : B →ₐ[k] D := ⟨f₁.toRingHom, fun c ↦
    (congrArg f₁ (u.commutes c).symm).trans ((f₁.commutes _).trans (f₀.commutes c))⟩
  have h₅ : f₂.comp u = f₀ := AlgHom.ext f₁.commutes
  refine ⟨f₂, ⟨AlgHom.ext fun b ↦ congr($h₄ b), ?_⟩, fun g ⟨hg, hg'⟩ ↦ ?_⟩
  · rw [← e, h₅, h₂]
  · have h₆ : g.comp u = f₀ := h₃ _ ⟨by rw [← AlgHom.comp_assoc, hg], (e g).trans hg'⟩
    let gA : B →ₐ[A] D := ⟨g.toRingHom, fun a ↦ congr($h₆ a)⟩
    have h₇ : gA = f₁ := (Algebra.FormallyEtale.comp_bijective (R := A) (A := B) I hI).1
      (AlgHom.ext fun b ↦ (congr($hg b)).trans (congr($h₄ b)).symm)
    exact AlgHom.ext fun b ↦ congr($h₇ b)

end

variable [Field k]

/-- An affine scheme of finite type that is étale over one of the schemes of a simplicial scheme.

See more: ginzburg-perverse-loop-group p.82 -/
structure SimplicialEtale (X : CommAlgCat.{0} k ⥤ SSet.{0}) : Type 1 where
  /-- The degree in the simplicial scheme. -/
  degree : SimplexCategory
  /-- The algebra of functions on the scheme. -/
  ring : CommAlgCat.{0} k
  /-- The map from the scheme to the simplicial scheme. -/
  simplex : (X ⋙ (evaluation _ _).obj (op degree)).obj ring
  finiteType : Algebra.FiniteType k ring
  isEtalePoint : IsEtalePoint simplex

namespace SimplicialEtale

variable {X : CommAlgCat.{0} k ⥤ SSet.{0}}

theorem map_comp_app {A B C : CommAlgCat.{0} k} (f : A →ₐ[k] B) (g : B →ₐ[k] C)
    {d : SimplexCategoryᵒᵖ} (x : (X.obj A).obj d) : (X.map (CommAlgCat.ofHom (g.comp f))).app d x =
      (X.map (CommAlgCat.ofHom g)).app d ((X.map (CommAlgCat.ofHom f)).app d x) :=
  congr(($(X.map_comp (CommAlgCat.ofHom f) (CommAlgCat.ofHom g))).app d x)

/-- A morphism of schemes over a simplicial scheme: a map of schemes over a simplicial map. -/
@[ext]
structure Hom (p q : SimplicialEtale X) where
  /-- The simplicial map. -/
  face : q.degree ⟶ p.degree
  /-- The map of functions. -/
  algHom : q.ring →ₐ[k] p.ring
  map_simplex : (X.obj p.ring).map face.op p.simplex =
    (X.map (CommAlgCat.ofHom algHom)).app (op q.degree) q.simplex

instance : Category (SimplicialEtale X) where
  Hom := Hom
  id p := ⟨𝟙 _, .id k _, congr($((X.obj p.ring).map_id _) p.simplex).trans
    congr(($(X.map_id p.ring)).app (op p.degree) p.simplex).symm⟩
  comp {p q r} f g := ⟨g.face ≫ f.face, f.algHom.comp g.algHom, by
    rw [op_comp, Functor.map_comp_apply, f.map_simplex]
    exact (NatTrans.naturality_apply (X.map (CommAlgCat.ofHom f.algHom)) g.face.op _).symm.trans
      ((congrArg _ g.map_simplex).trans (map_comp_app _ _ _).symm)⟩
  id_comp _ := Hom.ext (Category.comp_id _) (AlgHom.id_comp _)
  comp_id _ := Hom.ext (Category.id_comp _) (AlgHom.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..).symm (AlgHom.comp_assoc ..)

variable {p q r : SimplicialEtale X}

@[simp]
theorem face_id : Hom.face (𝟙 p) = 𝟙 p.degree := rfl

@[simp]
theorem algHom_id : Hom.algHom (𝟙 p) = AlgHom.id k p.ring := rfl

@[simp]
theorem face_comp (f : p ⟶ q) (g : q ⟶ r) : (f ≫ g).face = g.face ≫ f.face := rfl

@[simp]
theorem algHom_comp (f : p ⟶ q) (g : q ⟶ r) : (f ≫ g).algHom = f.algHom.comp g.algHom := rfl

/-- A morphism is étale, if it stays in one degree and the map of functions is étale. -/
def IsEtale (f : p ⟶ q) : Prop := IsIso f.face ∧ f.algHom.toRingHom.Etale

theorem IsEtale.id : IsEtale (𝟙 p) :=
  ⟨inferInstanceAs (IsIso (𝟙 _)), .of_bijective Function.bijective_id⟩

theorem IsEtale.comp {f : p ⟶ q} {g : q ⟶ r} (hf : IsEtale f) (hg : IsEtale g) :
    IsEtale (f ≫ g) :=
  have := hf.1
  have := hg.1
  ⟨inferInstanceAs (IsIso (g.face ≫ f.face)), RingHom.Etale.stableUnderComposition _ _ hg.2 hf.2⟩

/-- Étale morphisms have base changes: two points over the same point, one of them on an étale
scheme, come from one point of an étale scheme over the other. -/
theorem IsEtale.exists_pullback {f : p ⟶ r} {h : q ⟶ r} (hh : IsEtale h)
    (P : PrimeSpectrum p.ring) (Q : PrimeSpectrum q.ring)
    (hPQ : P.comap f.algHom.toRingHom = Q.comap h.algHom.toRingHom) :
    ∃ (s : SimplicialEtale X) (h' : s ⟶ p) (f' : s ⟶ q) (T : PrimeSpectrum s.ring), IsEtale h' ∧
      h' ≫ f = f' ≫ h ∧ T.comap h'.algHom.toRingHom = P ∧ T.comap f'.algHom.toRingHom = Q := by
  have := hh.1
  let : Algebra r.ring p.ring := f.algHom.toRingHom.toAlgebra
  let : Algebra r.ring q.ring := h.algHom.toRingHom.toAlgebra
  have : IsScalarTower k r.ring p.ring := .of_algebraMap_eq fun c ↦ (f.algHom.commutes c).symm
  have : Algebra.Etale r.ring q.ring := hh.2
  obtain ⟨T, hT₁, hT₂⟩ := exists_primeSpectrum_tensorProduct P Q hPQ
  let A : CommAlgCat.{0} k := .of k (p.ring ⊗[r.ring] q.ring)
  let i : p.ring →ₐ[k] A := IsScalarTower.toAlgHom k p.ring (p.ring ⊗[r.ring] q.ring)
  have hi : i.toRingHom.Etale :=
    (RingHom.etale_algebraMap (R := p.ring) (S := p.ring ⊗[r.ring] q.ring)).2 inferInstance
  have e (c : r.ring) : (Algebra.TensorProduct.includeRight (R := r.ring) (A := p.ring)).toRingHom
      (h.algHom c) = i (f.algHom c) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm
  let j : q.ring →ₐ[k] A :=
    ⟨(Algebra.TensorProduct.includeRight (R := r.ring)).toRingHom, fun c ↦ by
      rw [← h.algHom.commutes, ← i.commutes, ← f.algHom.commutes]
      exact e _⟩
  have e' : j.comp h.algHom = i.comp f.algHom := AlgHom.ext e
  let s : SimplicialEtale X := ⟨p.degree, A, (X.map (CommAlgCat.ofHom i)).app _ p.simplex,
    p.finiteType.trans (RingHom.finiteType_algebraMap.1
      (RingHom.FiniteType.of_finitePresentation hi.finitePresentation)),
    p.isEtalePoint.map i hi.formallyEtale⟩
  let h' : s ⟶ p :=
    ⟨𝟙 _, i, congr($((X.obj A).map_id _) ((X.map (CommAlgCat.ofHom i)).app _ p.simplex))⟩
  have e₁ : (X.obj A).map f.face.op s.simplex =
      (X.obj A).map h.face.op ((X.map (CommAlgCat.ofHom j)).app _ q.simplex) := by
    refine (NatTrans.naturality_apply (X.map (CommAlgCat.ofHom i)) f.face.op p.simplex).symm.trans
      ((congrArg _ f.map_simplex).trans (Eq.trans ?_ ((congrArg _ h.map_simplex.symm).trans
        (NatTrans.naturality_apply (X.map (CommAlgCat.ofHom j)) h.face.op q.simplex))))
    rw [← map_comp_app, ← map_comp_app, e']
  let f' : s ⟶ q := ⟨inv h.face ≫ f.face, j, by
    rw [op_comp, Functor.map_comp_apply]
    refine (congrArg _ e₁).trans ?_
    rw [← Functor.map_comp_apply, ← op_comp]
    simp⟩
  exact ⟨s, h', f', T, ⟨inferInstanceAs (IsIso (𝟙 _)), hi⟩,
    Hom.ext ((Category.comp_id _).trans (IsIso.hom_inv_id_assoc _ _).symm) e'.symm, hT₁, hT₂⟩

variable (X) in
/-- The étale topology on the affine schemes that are étale over a simplicial scheme: a sieve covers
an object, if every point of the object lies in the image of an étale morphism of the sieve.

See more: ginzburg-perverse-loop-group p.82 -/
def topology : GrothendieckTopology (SimplicialEtale X) where
  sieves p := {T | ∀ P : PrimeSpectrum p.ring, ∃ (q : SimplicialEtale X) (f : q ⟶ p), T f ∧
    IsEtale f ∧ P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom)}
  top_mem' p P := ⟨p, 𝟙 p, trivial, .id, P, rfl⟩
  pullback_stable' p q R f hR P := by
    obtain ⟨r, h, hR, hh, Q, hQ⟩ := hR (P.comap f.algHom.toRingHom)
    obtain ⟨s, h', f', T, hh', e, h₁, -⟩ := hh.exists_pullback P Q hQ.symm
    exact ⟨s, h', by rw [Sieve.pullback_apply, e]; exact R.downward_closed hR f', hh', T, h₁⟩
  transitive' p R hR R' hR' P := by
    obtain ⟨q, f, hf, hf', Q, rfl⟩ := hR P
    obtain ⟨s, g, hg, hg', T, rfl⟩ := hR' hf Q
    exact ⟨s, g ≫ f, hg, hg'.comp hf', T, rfl⟩

end SimplicialEtale

end WebsterWilliamson
