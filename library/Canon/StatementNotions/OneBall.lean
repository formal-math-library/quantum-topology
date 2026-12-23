/-
The category of oriented one-dimensional balls and families of embeddings of the unit interval.
-/
import Canon.StatementNotions.PLHomeoGroup
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Order.Interval.Basic

/-!
# Oriented `1`-balls

An oriented `1`-ball is a piecewise-linear manifold of any shape that is homeomorphic to the unit
interval, with a direction.  The category of all of them is equivalent to the one of the intervals
`[a, b]` with `a < b` and their increasing piecewise-linear homeomorphisms, which therefore stands
for it.  A homeomorphism of the unit interval, and a map that pushes the interval away from its ends
to make room for collars there, are both increasing embeddings of the interval in itself; families
of these form a simplicial monoid.

## Main definitions

* `FurtherNotions.OrientedArc`: the category of all piecewise-linear `1`-balls with a direction.
* `PLBlob.OneBall`: this category, in the form of the equivalent category of intervals.
* `PLBlob.embeddings T`: the simplicial monoid of embeddings of `[0, 1]` in itself that fix `T`.
-/

open CategoryTheory Set

noncomputable section

namespace FurtherNotions

open PLBlob

/-- The categories equivalent to `C`, each with a functor to `C` that is an equivalence. -/
def EquivalentCategory (C : Type) [Category.{0} C] : Type 1 :=
  Σ (Obj : Type) (_ : Category.{0} Obj), {F : Obj ⥤ C // F.IsEquivalence}

/-- The objects. -/
abbrev EquivalentCategory.Obj {C : Type} [Category.{0} C] (E : EquivalentCategory C) : Type := E.1

instance {C : Type} [Category.{0} C] : CoeSort (EquivalentCategory C) Type :=
  ⟨EquivalentCategory.Obj⟩

/-- The piecewise-linear `1`-balls with an **orientation**, which is given by the end where they
start. -/
def OrientedArc : Type := (X : {X : Manifold 1 // X.IsBall}) × X.1.boundary

namespace OrientedArc

/-- The manifold. -/
abbrev toManifold (X : OrientedArc) : Manifold 1 := X.1.1

/-- The end where an oriented arc starts. -/
abbrev start (X : OrientedArc) : X.toManifold := X.toManifold.incl X.2

/-- The morphisms are the piecewise-linear homeomorphisms that preserve the orientation. -/
instance category : Category OrientedArc where
  Hom X Y := {f : X.toManifold.Homeo Y.toManifold // f X.start = Y.start}
  id _ := ⟨.refl _, rfl⟩
  comp f g := ⟨f.1.trans g.1, (congrArg g.1 f.2).trans g.2⟩

/-- The interval that starts at `a` and ends at `b`. -/
def interval {a b : ℝ} (h : a < b) : OrientedArc where
  fst := ⟨{ ambientDim := 1
            carrier := Icc (fun _ => a) fun _ => b
            isCompact := isCompact_Icc
            isLocallyCube := fun _ _ =>
              ⟨_, subset_rfl, self_mem_nhdsWithin, ⟨boxToCube fun _ => h⟩⟩ },
          ⟨boxToCube fun _ => h⟩⟩
  snd := ⟨fun _ => a, (mem_boundarySet_Icc_iff (fun _ : Fin 1 => h) ⟨le_rfl, fun _ => h.le⟩).2
    ⟨0, .inl rfl⟩⟩

/-- Every map of oriented arcs is an isomorphism. -/
theorem isIso {X Y : OrientedArc} (f : X ⟶ Y) : IsIso f :=
  ⟨⟨f.1.symm, (congrArg f.1.symm f.2.symm).trans (f.1.symm_apply_apply _)⟩,
    Subtype.ext (PLHomeo.ext f.1.symm_apply_apply), Subtype.ext (PLHomeo.ext f.1.apply_symm_apply)⟩

/-- Every oriented arc is homeomorphic to the unit interval. -/
theorem nonempty_hom_interval (X : OrientedArc) : Nonempty (X ⟶ interval zero_lt_one) := by
  obtain ⟨e⟩ := X.1.2
  obtain ⟨i, h⟩ := (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) (e X.start).2).1
    (Manifold.Homeo.boundary (Y := (interval zero_lt_one).toManifold) e X.2).2
  have h' (r : PLHomeo (cube 1) (cube 1)) (hr : (r (e X.start)).1 i = 0) :
      Nonempty (X ⟶ interval zero_lt_one) :=
    ⟨⟨e.trans r, Subtype.ext (funext fun j : Fin 1 => Subsingleton.elim i j ▸ hr)⟩⟩
  rcases h with h | h
  · exact h' (.refl _) h
  · refine h' (.ofAffine (reflect univ) (reflect univ)
      (AffineMap.continuous_of_finiteDimensional _) (AffineMap.continuous_of_finiteDimensional _)
      (fun _ => reflect_mem _) (fun _ => reflect_mem _) (fun _ _ => reflect_reflect _ _)
      fun _ _ => reflect_reflect _ _) ?_
    exact (reflect_apply _ _ _).trans ((if_pos (mem_univ i)).trans (sub_eq_zero.2 h.symm))

end OrientedArc

/-- The intervals `[a, b]` of the real line with `a < b`. -/
def Interval : Type := {J : NonemptyInterval ℝ // J.fst < J.snd}

namespace Interval

/-- The interval `[a, b]`. -/
def mk {a b : ℝ} (h : a < b) : Interval := ⟨⟨(a, b), h.le⟩, h⟩

/-- The points of an interval. -/
abbrev carrier (J : Interval) : Set ℝ := Icc J.1.fst J.1.snd

/-- The unit interval. -/
abbrev unit : Interval := mk zero_lt_one

/-- The first end of an interval. -/
def first (J : Interval) : J.carrier := ⟨J.1.fst, left_mem_Icc.2 J.2.le⟩

/-- The last end of an interval. -/
def last (J : Interval) : J.carrier := ⟨J.1.snd, right_mem_Icc.2 J.2.le⟩

/-- The morphisms are the increasing piecewise-linear homeomorphisms. -/
instance category : Category Interval where
  Hom J J' := {f : PLHomeo J.carrier J'.carrier // Monotone f}
  id J := ⟨.refl _, monotone_id⟩
  comp f g := ⟨f.1.trans g.1, g.2.comp f.2⟩

theorem map_first {J J' : Interval} (f : J ⟶ J') : f.1 J.first = J'.first := by
  obtain ⟨x, hx⟩ := EquivLike.surjective f.1 J'.first
  exact le_antisymm ((f.2 x.2.1).trans hx.le) (f.1 J.first).2.1

/-- An interval is homeomorphic to the manifold that it gives. -/
def coordHomeo (J : Interval) : PLHomeo J.carrier (OrientedArc.interval J.2).toManifold.carrier :=
  .ofAffine (AffineMap.pi fun _ => AffineMap.id ℝ ℝ) (AffineMap.proj (0 : Fin 1))
    (AffineMap.continuous_of_finiteDimensional _) (AffineMap.continuous_of_finiteDimensional _)
    (fun _ ht => ⟨fun _ => ht.1, fun _ => ht.2⟩) (fun _ hz => ⟨hz.1 0, hz.2 0⟩) (fun _ _ => rfl)
    fun z _ => funext fun i : Fin 1 => congrArg z (Subsingleton.elim 0 i)

/-- The intervals as oriented arcs. -/
def toOrientedArc : Interval ⥤ OrientedArc where
  obj J := .interval J.2
  map {J J'} f := ⟨J.coordHomeo.symm.trans (f.1.trans J'.coordHomeo), Subtype.ext
    (congrArg (fun x => (J'.coordHomeo x).1) (map_first f))⟩
  map_id J := Subtype.ext (PLHomeo.ext J.coordHomeo.apply_symm_apply)
  map_comp {_ J' J''} _ g := Subtype.ext <| PLHomeo.ext fun _ =>
    congrArg (fun x => J''.coordHomeo (g.1 x)) (J'.coordHomeo.symm_apply_apply _).symm

@[simp] theorem toOrientedArc_map_apply {J J' : Interval} (f : J ⟶ J') (x : J.carrier) :
    (toOrientedArc.map f).1 (J.coordHomeo x) = J'.coordHomeo (f.1 x) :=
  congrArg (fun x => J'.coordHomeo (f.1 x)) (J.coordHomeo.symm_apply_apply x)

/-- A homeomorphism of intervals that preserves the first end is increasing. -/
theorem monotone_of_map_first {J J' : Interval} (f : PLHomeo J.carrier J'.carrier)
    (h : f J.first = J'.first) : Monotone f := by
  have : Fact (J.1.fst ≤ J.1.snd) := ⟨J.2.le⟩
  rcases (map_continuous f).strictMono_of_inj_boundedOrder' (EquivLike.injective f) with hf | hf
  · exact hf.monotone
  · have h1 : f J.last < f J.first := hf (show J.1.fst < J.1.snd from J.2)
    exact absurd (f J.last).2.1 (not_le.2 (h1.trans_eq h))

theorem faithful_toOrientedArc : toOrientedArc.Faithful where
  map_injective {_ J'} f g h := Subtype.ext <| PLHomeo.ext fun x =>
    EquivLike.injective J'.coordHomeo <| (toOrientedArc_map_apply f x).symm.trans
      ((DFunLike.congr_fun (congrArg Subtype.val h) _).trans (toOrientedArc_map_apply g x))

theorem full_toOrientedArc : toOrientedArc.Full where
  map_surjective {J J'} g := by
    refine ⟨⟨J.coordHomeo.trans (g.1.trans J'.coordHomeo.symm), monotone_of_map_first _ ?_⟩,
      Subtype.ext (PLHomeo.ext fun x => ?_)⟩
    · have h := congrArg Subtype.val g.2
      have h : g.1 (J.coordHomeo J.first) = J'.coordHomeo J'.first := Subtype.ext h
      exact (congrArg J'.coordHomeo.symm h).trans (J'.coordHomeo.symm_apply_apply _)
    · exact (J'.coordHomeo.apply_symm_apply _).trans
        (congrArg g.1 (J.coordHomeo.apply_symm_apply x))

theorem essSurj_toOrientedArc : toOrientedArc.EssSurj where
  mem_essImage X :=
    have ⟨f⟩ := X.nonempty_hom_interval
    have := OrientedArc.isIso f
    ⟨.unit, ⟨(asIso f).symm⟩⟩

/-- The category of intervals is equivalent to the one of all oriented arcs. -/
instance isEquivalence_toOrientedArc : toOrientedArc.IsEquivalence where
  faithful := faithful_toOrientedArc
  full := full_toOrientedArc
  essSurj := essSurj_toOrientedArc

end Interval

end FurtherNotions

namespace PLBlob

open FurtherNotions

/-- The category of **oriented `1`-balls** and their homeomorphisms.  A `1`-ball is any
piecewise-linear manifold that is homeomorphic to the unit interval; no homeomorphism is preferred.
The category of all of them is given by an equivalent one: the intervals `[a, b]` with `a < b` and
their increasing piecewise-linear homeomorphisms.

See more: morrison-walker-blob-complex p.50 ; morrison-walker-blob-complex p.80 ; morrison-walker-blob-complex p.111
Convention: of the flavours of balls, the piecewise-linear ones with an orientation, which is the choice of the end where they start.  Every one of them is isomorphic to every interval, none preferred, so the intervals form an equivalent category and stand for all of them.  Unoriented balls, which p. 50 also allows, have no right and left modules (p. 80); turning a ball round exchanges its two orientations. -/
abbrev OneBall : EquivalentCategory OrientedArc :=
  ⟨Interval, inferInstance, Interval.toOrientedArc, inferInstance⟩

namespace OneBall

/-- The interval `[a, b]`. -/
abbrev mk {a b : ℝ} (h : a < b) : OneBall := Interval.mk h

/-- The unit interval. -/
abbrev unit : OneBall := Interval.unit

end OneBall

/-- The monoid of piecewise-linear families, over a polyhedron `P` of parameters, of increasing
embeddings of the unit interval in itself that fix the points of `T`. -/
def embeddingFamilies {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (P : Set U)
    (T : Set (Icc (0 : ℝ) 1)) : Submonoid (P → Function.End (Icc (0 : ℝ) 1)) where
  carrier := {F | IsPLFamily F ∧ (∀ p, StrictMono (F p)) ∧ ∀ p, ∀ x ∈ T, F p x = x}
  one_mem' := ⟨isPL_id.isPLFamily, fun _ => strictMono_id, fun _ _ _ => rfl⟩
  mul_mem' {F _} hF hG := ⟨hF.1.comp hG.1, fun p => (hF.2.1 p).comp (hG.2.1 p),
    fun p x hx => (congrArg (F p) (hG.2.2 p x hx)).trans (hF.2.2 p x hx)⟩

/-- The simplicial monoid of **homeomorphisms and collar maps** of the unit interval.  A collar map
adds collars at the ends and maps the result to the unit interval by a homeomorphism; like a
homeomorphism, it is given by the embedding of the interval in itself to which it restricts.  The
`n`-simplices are the piecewise-linear families of such embeddings over the standard `n`-simplex
that preserve the orientation and fix the points of `T`, multiplied by composition for each
parameter.

See more: morrison-walker-blob-complex p.57 ; morrison-walker-blob-complex p.63 ; morrison-walker-blob-complex p.105
Convention: a homeomorphism is an embedding that is onto, a collar map one that is not, the collars being what it misses; so both are composed together, and collars may shrink to length zero. -/
def embeddings (T : Set (Icc (0 : ℝ) 1)) : SimplicialObject MonCat.{0} where
  obj n := .of (embeddingFamilies (stdSimplex ℝ (Fin (n.unop.len + 1))) T)
  map θ := MonCat.ofHom
    { toFun F := ⟨fun p => F.1 (stdSimplex.map θ.unop.toOrderHom p),
        F.2.1.comp_param (isPL_stdSimplex_map _), fun _ => F.2.2.1 _, fun _ => F.2.2.2 _⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id _ := MonCat.ext fun F => Subtype.ext <| funext fun p =>
    congrArg F.1 (stdSimplex.map_id_apply p)
  map_comp θ η := MonCat.ext fun F => Subtype.ext <| funext fun p =>
    congrArg F.1 (stdSimplex.map_comp_apply η.unop.toOrderHom θ.unop.toOrderHom p).symm

end PLBlob

end
