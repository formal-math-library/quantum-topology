import Canon.HigherCat.Cell
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MultiPower
import Canon.TangleGeneral.Excision.Proofs.Stage.Bar
import Canon.TangleGeneral.Local.Proofs.Degrees

/-!
# Chains of marked arrows

A chain of marked arrows over an index is a chain of marked simplices together with a map out of
the index of the last one.  So in each dimension a bar diagram is a disjoint union of
representable diagrams, one for each chain, and a stronger condition on images, not depending on
the mark, cuts out a union of subdiagrams of these.

The file adapts `CobordismLow.Structured.Proofs.Stage.Chains` from diagrams with a monoidal
direction to diagrams in `N` directions alone.

## Main definitions

* `TangleGeneral.Local.Marked`: the category of marked simplices at all indices.
* `TangleGeneral.Local.barDegree`: one dimension of the diagonal of a bar diagram.
* `TangleGeneral.Local.imageSub`: the maps carrying a marked simplex into a condition.

## Main results

* `TangleGeneral.Local.isLocal_barDegree_incl`.
-/

open CategoryTheory Simplicial Opposite HigherCat

open Canon.MultiSimplicialSpace (isIso_of_bijective)

namespace TangleGeneral.Local

variable {N : ℕ} {X : Diagram N} {P : Type} [PartialOrder P] {G : Marking X P}
  {R R' : StableMarking X P}
  {L : SimplexCategoryᵒᵖ} {d d' : Index N}

/-- A marked simplex at some index. -/
structure Marked (G : Marking X P) (L : SimplexCategoryᵒᵖ) where
  /-- The index. -/
  idx : (Index N)
  /-- The simplex. -/
  fam : (X.obj idx).obj L
  /-- The mark. -/
  mark : P
  source : G.Holds fam mark

/-- Morphisms of marked simplices increase the mark. -/
instance : Category (Marked G L) where
  Hom x y := {g : x.idx ⟶ y.idx // (X.map g).app L x.fam = y.fam ∧ x.mark ≤ y.mark}
  id x := ⟨𝟙 _, by rw [X.map_id]; rfl, le_rfl⟩
  comp {x y z} g h := ⟨g.1 ≫ h.1, by
    rw [X.map_comp]
    exact (congrArg ((X.map h.1).app L) g.2.1).trans h.2.1, g.2.2.trans h.2.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Forgetting the map out of the index. -/
def MarkedArrow.forget : MarkedArrow G R L d ⥤ Marked G L where
  obj x := ⟨x.idx, x.fam, x.mark, x.source⟩
  map g := ⟨g.1, g.2.1, g.2.2.2⟩

/-- The maps out of the index of a marked simplex which carry it into a condition. -/
def imageSub (R : StableMarking X P) (x : Marked G L) :
    Sub (HigherCat.representable.{0} x.idx.unop) :=
  Sub.ofMem
    (fun {d _} f ↦
      R.Holds ((X.map (ULift.down (α := d.unop ⟶ x.idx.unop) f).op).app L x.fam) x.mark)
    (fun _ _ h ↦ h)
    fun {d d'} u _ f h ↦ by
      change R.Holds ((X.map ((ULift.down (α := d.unop ⟶ x.idx.unop) f).op ≫ u)).app L x.fam) x.mark
      rw [X.map_comp]
      exact R.map u h

variable {n : ℕ}

/-- The maps from the indices of a chain to the index of its last member. -/
def toLast (c : ComposableArrows (Marked G L) n) (j : Fin (n + 1)) :
    (c.obj j).idx ⟶ (c.obj (Fin.last n)).idx :=
  (c.map (homOfLE (Fin.le_last j))).1

/-- The maps to the last member commute with the chain. -/
theorem map_toLast (c : ComposableArrows (Marked G L) n) {i j : Fin (n + 1)} (h : i ⟶ j) :
    (c.map h).1 ≫ toLast c j = toLast c i :=
  (congrArg Subtype.val (c.map_comp h (homOfLE (Fin.le_last j)))).symm

/-- A chain of marked simplices with a map out of the last index, as marked arrows. -/
def liftChain (c : ComposableArrows (Marked G L) n) (w : (c.obj (Fin.last n)).idx ⟶ d)
    (h : ∀ j, R.Holds ((X.map (toLast c j ≫ w)).app L (c.obj j).fam) (c.obj j).mark) :
    ComposableArrows (MarkedArrow G R L d) n where
  obj j := ⟨(c.obj j).idx, (c.obj j).fam, (c.obj j).mark, toLast c j ≫ w, (c.obj j).source, h j⟩
  map {i j} f := ⟨(c.map f).1, (c.map f).2.1,
    show (c.map f).1 ≫ toLast c j ≫ w = toLast c i ≫ w by rw [← Category.assoc, map_toLast],
    (c.map f).2.2⟩
  map_id j := Subtype.ext
    (show (c.map (𝟙 j)).1 = 𝟙 (c.obj j).idx from congrArg Subtype.val (c.map_id j))
  map_comp f g := Subtype.ext
    (show (c.map (f ≫ g)).1 = (c.map f).1 ≫ (c.map g).1 from
      congrArg Subtype.val (c.map_comp f g))

/-- A chain of marked arrows is the lift of its chain of marked simplices. -/
theorem liftChain_forget (z : ComposableArrows (MarkedArrow G R L d) n)
    (h : ∀ j, R.Holds ((X.map (toLast (z ⋙ MarkedArrow.forget) j ≫
      (z.obj (Fin.last n)).out)).app L (z.obj j).fam) (z.obj j).mark) :
    liftChain (z ⋙ MarkedArrow.forget) (z.obj (Fin.last n)).out h = z :=
  MarkedArrow.functor_ext
    (fun j ↦ by
      have e : toLast (z ⋙ MarkedArrow.forget) j ≫ (z.obj (Fin.last n)).out = (z.obj j).out :=
        (z.map (homOfLE (Fin.le_last j))).2.2.1
      change (⟨(z.obj j).idx, (z.obj j).fam, (z.obj j).mark, toLast (z ⋙ MarkedArrow.forget) j ≫
        (z.obj (Fin.last n)).out, _, _⟩ : MarkedArrow G R L d) = z.obj j
      congr 1)
    fun _ ↦ HEq.rfl

/-- Composing out of the index commutes with lifting chains. -/
theorem liftChain_postcomp (c : ComposableArrows (Marked G L) n)
    (w : (c.obj (Fin.last n)).idx ⟶ d) (u : d ⟶ d')
    (h : ∀ j, R.Holds ((X.map (toLast c j ≫ w)).app L (c.obj j).fam) (c.obj j).mark)
    (h' : ∀ j, R.Holds ((X.map (toLast c j ≫ w ≫ u)).app L (c.obj j).fam) (c.obj j).mark) :
    liftChain c (w ≫ u) h' = liftChain c w h ⋙ MarkedArrow.postcomp u :=
  MarkedArrow.functor_ext
    (fun j ↦ by
      change (⟨(c.obj j).idx, (c.obj j).fam, (c.obj j).mark, toLast c j ≫ w ≫ u, _, _⟩ :
        MarkedArrow G R L d') = ⟨_, _, _, (toLast c j ≫ w) ≫ u, _, _⟩
      congr 1)
    fun _ ↦ HEq.rfl

/-- Lifts with equal chains and equal maps out of the last index are equal. -/
theorem liftChain_inj {c : ComposableArrows (Marked G L) n}
    {w w' : (c.obj (Fin.last n)).idx ⟶ d}
    {h : ∀ j, R.Holds ((X.map (toLast c j ≫ w)).app L (c.obj j).fam) (c.obj j).mark}
    {h' : ∀ j, R.Holds ((X.map (toLast c j ≫ w')).app L (c.obj j).fam) (c.obj j).mark}
    (e : liftChain c w h = liftChain c w' h') : w = w' := by
  have e' := congrArg (fun z ↦ (z.obj (Fin.last n))) e
  simp only [liftChain, MarkedArrow.mk.injEq, heq_eq_eq, true_and] at e'
  have hid : toLast c (Fin.last n) = 𝟙 _ := congrArg Subtype.val (c.map_id (Fin.last n))
  simpa [hid] using e'

/-- The chains in one dimension of the diagonal of a bar diagram. -/
abbrev barDegree (G : Marking X P) (R : StableMarking X P) (L : SimplexCategoryᵒᵖ) : (Diagram N) :=
  degree (diagonal.obj (barDiagram G R)) L

variable (hR : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
  R'.Holds y S → R.Holds y S)
  (hall : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} (y : (X.obj d).obj L) (S : P), R.Holds y S)
  (hmark : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S S' : P},
    R'.Holds y S → R'.Holds y S')

/-- The inclusion of a stronger condition, in one dimension. -/
def barDegreeIncl (G : Marking X P) (L : SimplexCategoryᵒᵖ) :
    barDegree G R' L ⟶ barDegree G R L :=
  degreeMap (diagonal.map (barIncl (G := G) hR)) L

/-- The representable diagrams of all chains, mapped to the chains of marked arrows. -/
def chainsMap (L : SimplexCategoryᵒᵖ) :
    sigmaDiagram (fun c : ComposableArrows (Marked G L) L.unop.len ↦
      HigherCat.representable.{0} (c.obj (Fin.last _)).idx.unop) ⟶ barDegree G R L where
  app d :=
    { app := fun _ ↦ ↾fun z ↦
        (show ComposableArrows (MarkedArrow G R L d) L.unop.len from
          liftChain z.1 (ULift.down (α := d.unop ⟶ _) z.2).op fun _ ↦ hall _ _)
      naturality := fun _ _ _ ↦ rfl }
  naturality d _ u := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    liftChain_postcomp z.1 (ULift.down (α := d.unop ⟶ _) z.2).op u (fun _ ↦ hall _ _)
      fun _ ↦ hall _ _)

include hmark in
/-- Every member of a chain whose last image satisfies a condition not depending on the mark
satisfies it. -/
theorem holds_of_last (c : ComposableArrows (Marked G L) n)
    (w : (c.obj (Fin.last n)).idx ⟶ d)
    (h : (imageSub R' (c.obj (Fin.last n))).Mem (K := d) (l := L) (ULift.up w.unop)) (j : Fin (n +
        1)) :
    R'.Holds ((X.map (toLast c j ≫ w)).app L (c.obj j).fam) (c.obj j).mark := by
  have e : (X.map (toLast c j)).app L (c.obj j).fam = (c.obj (Fin.last n)).fam :=
    (c.map (homOfLE (Fin.le_last j))).2.1
  rw [X.map_comp]
  exact hmark (show R'.Holds ((X.map w).app L ((X.map (toLast c j)).app L (c.obj j).fam)) _ by
    rw [e]
    exact h)

/-- The subdiagrams of all chains, mapped to the chains satisfying the stronger condition. -/
def chainsSubMap (L : SimplexCategoryᵒᵖ) :
    sigmaDiagram (fun c : ComposableArrows (Marked G L) L.unop.len ↦
      (imageSub R' (c.obj (Fin.last _))).toDiagram) ⟶ barDegree G R' L where
  app d :=
    { app := fun _ ↦ ↾fun z ↦
        (show ComposableArrows (MarkedArrow G R' L d) L.unop.len from
          liftChain z.1 (ULift.down (α := d.unop ⟶ _) z.2.1).op
            (holds_of_last hmark z.1 _ z.2.2))
      naturality := fun _ _ _ ↦ rfl }
  naturality d _ u := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    obtain ⟨c, w, hw⟩ := z
    exact liftChain_postcomp c (ULift.down (α := d.unop ⟶ _) w).op u
      (holds_of_last hmark c _ hw) _)

/-- Chains of marked arrows are chains with a map out of the last index. -/
theorem isIso_chainsMap (L : SimplexCategoryᵒᵖ) : IsIso (chainsMap (G := G) hall L) := by
  refine isIso_of_bijective _ fun d l ↦ ⟨?_, fun z ↦ ?_⟩
  · rintro ⟨c, w⟩ ⟨c', w'⟩ e
    obtain rfl : c = c' := congrArg (fun z : ComposableArrows (MarkedArrow G R L d) _ ↦
      z ⋙ MarkedArrow.forget) e
    exact congrArg (Sigma.mk c) (ULift.down_injective (Quiver.Hom.op_inj (liftChain_inj e)))
  · let z' : ComposableArrows (MarkedArrow G R L d) L.unop.len := z
    exact ⟨⟨z' ⋙ MarkedArrow.forget, ULift.up (z'.obj (Fin.last _)).out.unop⟩,
      liftChain_forget z' fun _ ↦ hall _ _⟩

/-- Chains satisfying the stronger condition are chains with a map in the subdiagram. -/
theorem isIso_chainsSubMap (L : SimplexCategoryᵒᵖ) :
    IsIso (chainsSubMap (G := G) hmark L) := by
  refine isIso_of_bijective _ fun d l ↦ ⟨?_, fun z ↦ ?_⟩
  · rintro ⟨c, w⟩ ⟨c', w'⟩ e
    obtain rfl : c = c' := congrArg (fun z : ComposableArrows (MarkedArrow G R' L d) _ ↦
      z ⋙ MarkedArrow.forget) e
    exact congrArg (Sigma.mk c)
      (Subtype.ext (ULift.down_injective (Quiver.Hom.op_inj (liftChain_inj e))))
  · let z' : ComposableArrows (MarkedArrow G R' L d) L.unop.len := z
    exact ⟨⟨z' ⋙ MarkedArrow.forget,
        ⟨ULift.up (z'.obj (Fin.last _)).out.unop, (z'.obj (Fin.last _)).target⟩⟩,
      liftChain_forget z' (holds_of_last hmark _ _ (z'.obj (Fin.last _)).target)⟩

include hall hmark in
/-- In each dimension a stronger condition, not depending on the mark, gives a local inclusion of
bar diagrams when it cuts out a local subdiagram of the index of every marked simplex. -/
theorem isLocal_barDegree_incl (L : SimplexCategoryᵒᵖ)
    (h : ∀ x : Marked G L, IsLocal (imageSub R' x).ι) :
    IsLocal (barDegreeIncl hR G L) := by
  have := isIso_chainsMap (G := G) hall L
  have := isIso_chainsSubMap (G := G) hmark L
  refine IsLocal.of_square
    (a := sigmaMap fun c : ComposableArrows (Marked G L) L.unop.len ↦
      (imageSub R' (c.obj (Fin.last _))).ι)
    (u := chainsSubMap hmark L) (v := chainsMap hall L) ?_ (isLocal_of_isIso _)
    (isLocal_of_isIso _) (isLocal_sigmaMap _ fun c ↦ h _)
  rfl

end TangleGeneral.Local
