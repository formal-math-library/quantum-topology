import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting
import Canon.TangleGeneral.Local.Proofs.CellPushout
import Canon.TangleGeneral.Local.Proofs.Coherent
import Canon.TangleGeneral.Local.Proofs.Replacement
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# The calculus of pointed maps over a fixed base

Let the sources be under a fixed base `A₀`, for instance the subdiagrams of the tangles that
contain the empty ones.  The pointed maps into a target with Kan levels are contravariant in the
source: a monomorphism gives a Kan fibration, a pushout along a monomorphism gives a pullback
along a Kan fibration, the union of an increasing sequence gives the limit, and a levelwise weak
equivalence or a local map gives a weak equivalence.

## Main definitions

* `TangleGeneral.Local.pointedPrecomp f w C x`: restriction of pointed maps along `f`.

## Main results

* `TangleGeneral.Local.fibration_pointedPrecomp`: monomorphisms give Kan fibrations.
* `TangleGeneral.Local.isPullback_pointedPrecomp_of_isPushout`: pushouts give pullbacks.
* `TangleGeneral.Local.isLimitPointedCone`: colimits of sequences give limits.
* `TangleGeneral.Local.IsLocal.isWeakEquivalence_pointedPrecomp`: local maps give weak
  equivalences of pointed maps into Segal spaces with Kan levels.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ}

section General

variable {A₀ A B D : NUpleSimplicialSpace.{u} N} {j : A₀ ⟶ A} {i : A₀ ⟶ B} {h : A₀ ⟶ D}
  {C : NUpleSimplicialSpace.{u} N}

/-- Restriction of pointed maps along a map `f` of sources under the fixed base. -/
def pointedPrecomp (f : B ⟶ A) (w : i ≫ f = j) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    pointedMapSpace j C x ⟶ pointedMapSpace i C x :=
  pointedMapSpace.map (𝟙 A₀) f (by rw [w, Category.id_comp]) C x

/-- The underlying transformation of a restricted pointed map. -/
@[reassoc]
theorem pointedPrecomp_forget (f : B ⟶ A) (w : i ≫ f = j) (C : NUpleSimplicialSpace.{u} N)
    (x : C.Obj) : pointedPrecomp f w C x ≫ pointedMapSpace.forget i C x =
      pointedMapSpace.forget j C x ≫ coherentNat.precomp f C :=
  pointedMapSpace.map_forget _ _ _ C x

/-- Restrictions of pointed maps compose. -/
theorem pointedPrecomp_comp (g : D ⟶ B) (f : B ⟶ A) (v : h ≫ g = i) (w : i ≫ f = j)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    pointedPrecomp f w C x ≫ pointedPrecomp g v C x =
      pointedPrecomp (g ≫ f) (by rw [← Category.assoc, v, w]) C x := by
  unfold pointedPrecomp
  rw [pointedMapSpace.map_comp]
  congr 1

/-- The induced map of homotopy fibre products along a map in the first place, the other two
being identities, is a base change. -/
theorem isPullback_hoPullback_map {X X' Y Z : SSet.{u}} {a : X' ⟶ X} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z} (γ : Z ⟶ Z) (hγ : γ = 𝟙 Z) (hf : f' ≫ γ = a ≫ f) (hg : g ≫ γ = 𝟙 Y ≫ g) :
    IsPullback (hoPullback.map a (𝟙 Y) γ hf hg) (hoPullback.fst f' g) (hoPullback.fst f g) a := by
  subst hγ
  obtain rfl : f' = a ≫ f := by simpa using hf
  exact isPullback_hoPullback_map_fst a f g

/-- Pointed maps out of `A` are the pointed maps out of `B` with an extension of their underlying
transformation to `A`. -/
theorem isPullback_pointedPrecomp (f : B ⟶ A) (w : i ≫ f = j)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    IsPullback (pointedPrecomp f w C x) (pointedMapSpace.forget j C x)
      (pointedMapSpace.forget i C x) (coherentNat.precomp f C) :=
  isPullback_hoPullback_map (a := coherentNat.precomp f C) _ (coherentNat.precomp_id A₀ C)
    (by rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, Category.id_comp, w])
    (by rw [coherentNat.precomp_id, Category.comp_id, Category.id_comp])

/-- Restriction of pointed maps along a monomorphism is a Kan fibration. -/
theorem fibration_pointedPrecomp (f : B ⟶ A) [Mono f] (w : i ≫ f = j)
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) :
    Fibration (pointedPrecomp f w C x) :=
  have := HigherCat.Bridge.fibration_precomp f hC
  fibration_of_isPullback (isPullback_pointedPrecomp f w C x).flip

/-- Pointed maps into a diagram of Kan complexes form a Kan complex. -/
theorem kanComplex_pointedMapSpace {B₀ : NUpleSimplicialSpace.{u} N} (k : B₀ ⟶ B)
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) :
    SSet.KanComplex (pointedMapSpace k C x) :=
  have := HigherCat.Bridge.kanComplex_coherentNat B hC
  have := HigherCat.Bridge.kanComplex_coherentNat B₀ hC
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  kanComplex_hoPullback _ _

/-- Restriction of pointed maps is a weak equivalence when restriction of coherent
transformations is one. -/
theorem isWeakEquivalence_pointedPrecomp (f : B ⟶ A) (w : i ≫ f = j)
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (hf : IsWeakEquivalence (coherentNat.precomp f C))
    (x : C.Obj) : IsWeakEquivalence (pointedPrecomp f w C x) :=
  isWeakEquivalence_pointedMap _ _ _ hC
    (by rw [coherentNat.precomp_id]; exact isWeakEquivalence_id _) hf x

/-- Restriction of pointed maps along a levelwise weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_pointedPrecomp_of_levelwise (f : B ⟶ A) (w : i ≫ f = j)
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (hf : ∀ d, IsWeakEquivalence (f.app d)) (x : C.Obj) :
    IsWeakEquivalence (pointedPrecomp f w C x) :=
  isWeakEquivalence_pointedPrecomp f w hC (HigherCat.Bridge.isWeakEquivalence_precomp hf hC) x

/-- Pointed maps turn pushouts of sources under the base into pullbacks. -/
theorem isPullback_pointedPrecomp_of_isPushout {P Q R S : NUpleSimplicialSpace.{u} N}
    {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S} {d : R ⟶ S} (sq : IsPushout a b c d) {p : A₀ ⟶ P}
    {q : A₀ ⟶ Q} {r : A₀ ⟶ R} {s : A₀ ⟶ S} (ha : p ≫ a = q) (hb : p ≫ b = r) (hc : q ≫ c = s)
    (hd : r ≫ d = s) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    IsPullback (pointedPrecomp c hc C x) (pointedPrecomp d hd C x) (pointedPrecomp a ha C x)
      (pointedPrecomp b hb C x) := by
  have houter := (isPullback_pointedPrecomp c hc C x).paste_vert
    (isPullback_coherentNat_precomp sq C)
  rw [← pointedPrecomp_forget d hd C x, ← pointedPrecomp_forget a ha C x] at houter
  exact houter.of_bot (by simp only [pointedPrecomp_comp, sq.w])
    (isPullback_pointedPrecomp b hb C x)

section Sequence

variable {E : ℕ ⥤ NUpleSimplicialSpace.{u} N} {c : Cocone E} {e : ∀ n, A₀ ⟶ E.obj n}
  {s : A₀ ⟶ c.pt}

/-- The pointed maps out of the stages of a sequence, as a diagram. -/
@[simps]
def pointedFunctor (he : ∀ {m n : ℕ} (f : m ⟶ n), e m ≫ E.map f = e n)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) : ℕᵒᵖ ⥤ SSet.{u} where
  obj n := pointedMapSpace (e n.unop) C x
  map f := pointedPrecomp (E.map f.unop) (he f.unop) C x
  map_id n := by
    simp only [pointedPrecomp, unop_id, E.map_id]
    exact pointedMapSpace.map_id _ C x
  map_comp f g := by
    rw [pointedPrecomp_comp]
    simp only [unop_comp, E.map_comp]

/-- The restrictions of the pointed maps out of a cocone to the stages. -/
def pointedCone (he : ∀ {m n : ℕ} (f : m ⟶ n), e m ≫ E.map f = e n)
    (hs : ∀ n, e n ≫ c.ι.app n = s) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    Cone (pointedFunctor he C x) where
  pt := pointedMapSpace s C x
  π :=
    { app := fun n => pointedPrecomp (c.ι.app n.unop) (hs n.unop) C x
      naturality := fun n m f => by
        refine (Category.id_comp _).trans (Eq.symm ?_)
        refine (pointedPrecomp_comp _ _ (he f.unop) (hs _) C x).trans ?_
        simp only [Cocone.w] }

/-- Pointed maps out of the colimit of a sequence under the base are the limit of those out of
its stages. -/
def isLimitPointedCone (hc : IsColimit c) (he : ∀ {m n : ℕ} (f : m ⟶ n), e m ≫ E.map f = e n)
    (hs : ∀ n, e n ≫ c.ι.app n = s) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    IsLimit (pointedCone he hs C x) := by
  let L := HigherCat.Bridge.isLimitMapConeCoherentNat hc C
  let under : ∀ t : Cone (pointedFunctor he C x),
      Cone (E.op ⋙ HigherCat.Bridge.coherentNatFunctor C) := fun t =>
    { pt := t.pt
      π :=
        { app := fun n => t.π.app n ≫ pointedMapSpace.forget (e n.unop) C x
          naturality := fun n m f => by
            refine (Category.id_comp _).trans ?_
            refine (congrArg (· ≫ _) (t.w f).symm).trans ((Category.assoc _ _ _).trans ?_)
            exact (congrArg (t.π.app n ≫ ·) (pointedPrecomp_forget _ (he f.unop) C x)).trans
              (Category.assoc _ _ _).symm } }
  have hL : ∀ (t : Cone (pointedFunctor he C x)) (n : ℕ),
      L.lift (under t) ≫ coherentNat.precomp (c.ι.app n) C =
        t.π.app (op n) ≫ pointedMapSpace.forget (e n) C x :=
    fun t n => L.fac (under t) (op n)
  let glue : ∀ t : Cone (pointedFunctor he C x), t.pt ⟶ pointedMapSpace s C x := fun t =>
    (isPullback_pointedPrecomp (c.ι.app 0) (hs 0) C x).lift (t.π.app (op 0))
      (L.lift (under t)) (hL t 0).symm
  refine ⟨glue, fun t n => ?_, fun t m hm => ?_⟩
  · change glue t ≫ pointedPrecomp (c.ι.app n.unop) (hs n.unop) C x = t.π.app n
    refine (isPullback_pointedPrecomp (E.map (homOfLE (Nat.zero_le n.unop))) (he _) C x).hom_ext
      ?_ ?_
    · refine Eq.trans ((Category.assoc _ _ _).trans ((congrArg (glue t ≫ ·)
        (pointedPrecomp_comp _ _ (he _) (hs n.unop) C x)).trans ?_))
        (t.w (homOfLE (Nat.zero_le n.unop)).op).symm
      simp only [Cocone.w]
      exact IsPullback.lift_fst _ _ _ _
    · refine (Category.assoc _ _ _).trans ((congrArg (glue t ≫ ·)
        (pointedPrecomp_forget _ (hs n.unop) C x)).trans ?_)
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (IsPullback.lift_snd _ _ _ _))).trans (hL t n.unop)
  · refine (isPullback_pointedPrecomp (c.ι.app 0) (hs 0) C x).hom_ext ?_ ?_
    · exact (hm (op 0)).trans (IsPullback.lift_fst _ _ _ _).symm
    · refine Eq.trans ?_ (IsPullback.lift_snd _ _ _ _).symm
      refine L.uniq (under t) (m ≫ pointedMapSpace.forget s C x) fun n => ?_
      change (m ≫ _) ≫ coherentNat.precomp (c.ι.app n.unop) C = _
      refine ((Category.assoc _ _ _).trans ((congrArg (m ≫ ·)
        (pointedPrecomp_forget _ (hs n.unop) C x).symm).trans ?_))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hm n))

end Sequence

end General

section Targets

variable {A B : Diagram N} {C : Diagram N}

/-- Restriction of pointed maps along a local map is a weak equivalence. -/
theorem IsLocal.isWeakEquivalence_pointedPrecomp {f : B ⟶ A} (h : IsLocal f) {A₀ : Diagram N}
    {j : A₀ ⟶ A} {i : A₀ ⟶ B} (w : i ≫ f = j) (hK : ∀ d, SSet.KanComplex (C.obj d))
    (hS : IsNUpleSegal C) (x : NUpleSimplicialSpace.Obj C) :
    HigherCat.IsWeakEquivalence (pointedPrecomp f w C x) :=
  TangleGeneral.Local.isWeakEquivalence_pointedPrecomp f w hK
    (h.isWeakEquivalence_coherentNat_precomp hS hK) x

end Targets

end TangleGeneral.Local
