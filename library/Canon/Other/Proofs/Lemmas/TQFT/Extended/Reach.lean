import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ArcsEquivalence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Elbows
import Canon.Other.Proofs.Lemmas.TQFT.Extended.PresentationReduction
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ShapeSentences
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Evaluation in a bordism model reaches objects and 1-morphisms

Suppose a model of a presentation of 2-dimensional bordisms sends its generating objects to single
points, one of each sign, and its elbows to bordisms made of arcs. Then evaluation reaches every
object up to equivalence and every 1-morphism between values of words up to isomorphism.

## Main results

* `MooreBordism.isPreconnected_of_isArcs`: arcs on two ends form one arc.
* `Bord2.exists_evalHom_iso_of_isArcs`: elbows made of arcs give every bordism.
* `Bord2.Oriented.exists_map_iso`, `Bord2.Unoriented.exists_map_iso`.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon

universe v

namespace MooreBordism

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M : MooreBordism X Y}

/-- A bordism made of arcs with two ends is connected. -/
theorem isPreconnected_of_isArcs (hM : M.IsArcs) {z z' : BordismAmbient ⊕ BordismAmbient}
    (hz : M.IsEnd z) (h : ∀ w, M.IsEnd w → w = z ∨ w = z') :
    IsPreconnected M.toSubmanifold.carrier := by
  refine isPreconnected_of_forall (M.endPoint z) fun p hp ↦ ?_
  rcases M.mem_circles_or_linked hp with hC | ⟨u, u', hu, hmem⟩
  · exact absurd hC (eq_empty_iff_forall_notMem.1 (isArcs_iff_circles_eq_empty.1 hM) _)
  · obtain ⟨γ, hγ, h₁, h₂⟩ := id hu
    have hr : range γ = connectedComponentIn M.toSubmanifold.carrier p := by
      obtain ⟨t, ht⟩ := (h₁.isEnd hγ).2.2
      rw [hγ.range_eq_connectedComponentIn t, ht, ← connectedComponentIn_eq hmem]
    have hu₂ := (h₂.isEnd hγ.comp_neg).2
    rw [range_comp_neg] at hu₂
    refine ⟨_, connectedComponentIn_subset _ _, ?_, mem_connectedComponentIn hp,
      isPreconnected_connectedComponentIn⟩
    rcases h u (h₁.isEnd hγ).2.1 with rfl | rfl
    · exact hmem
    · rcases h u' hu₂.1 with rfl | rfl
      · exact hr ▸ hu₂.2
      · exact absurd rfl hu.ne

end MooreBordism

namespace Bord2

open SymmetricMonoidalBicategoryData SymmetricMonoidalComputad SymmetricMonoidalPresentation

section Generic

variable {ε : Type} [InvolutiveNeg ε] {G : SymmetricMonoidalComputad.{0}}
  {I : G.Interpretation (BordismPoints ε)} (sgn : G.Obj ≃ ε)
  (hobj : ∀ g, Nonempty ((I.obj g).DiffeoRep (BordismPoints.point (sgn g))))

include hobj in
/-- Every bordism between values of words is the value of a sentence as soon as two sentences give
elbows made of arcs on two generators of opposite signs. -/
theorem exists_evalHom_iso_of_isArcs (hε : ∀ x y : ε, y = x ∨ y = -x) {p q : G.Obj}
    (hpq : sgn q = -sgn p) (s : Sentence G.Hom .unit (.tensor (.of p) (.of q)))
    (t : Sentence G.Hom (.tensor (.of p) (.of q)) .unit) (hs : MooreBordism.IsArcs (I.evalHom s))
    (ht : MooreBordism.IsArcs (I.evalHom t)) {a b : Word G.Obj}
    (f : I.evalObj a ⟶ I.evalObj b) : ∃ k, Nonempty (I.evalHom k ≅ f) := by
  refine exists_evalHom_iso sgn hobj hε (fun x ↦ ?_) f
  obtain ⟨u, hu, hus⟩ := exists_obj_eq_singleton sgn hobj p
  obtain ⟨u', hu', hus'⟩ := exists_obj_eq_singleton sgn hobj q
  set P := pointTags.left.toFun u
  set Q := pointTags.right.toFun u'
  have hP : (I.evalObj (.tensor (.of p) (.of q))).toSubmanifold.HasSign P Fin.elim0 (sgn p) :=
    BordismPoints.hasSign_disjUnion_left hus
  have hQ : (I.evalObj (.tensor (.of p) (.of q))).toSubmanifold.HasSign Q Fin.elim0 (-sgn p) :=
    hpq ▸ BordismPoints.hasSign_disjUnion_right hus'
  have hne : P ≠ Q := fun h ↦ Bool.false_ne_true (by
    simpa [P, Q, SignedSubmanifold.Tagging.desc_left, SignedSubmanifold.Tagging.desc_right] using
      congrArg (pointTags.desc (fun _ ↦ false) (fun _ ↦ true)) h)
  have hw : (I.evalObj (.tensor (.of p) (.of q))).toSubmanifold.carrier = {P, Q} := by
    refine subset_antisymm ?_ (pair_subset (Or.inl ⟨u, hu.symm.subset rfl, rfl⟩)
      (Or.inr ⟨u', hu'.symm.subset rfl, rfl⟩))
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [hu] at hy
      exact Or.inl (by rw [show y = u from hy])
    · rw [hu'] at hy
      exact Or.inr (by rw [mem_singleton_iff, show y = u' from hy])
  have hcs : IsPreconnected (MooreBordism.toSubmanifold (I.evalHom s)).carrier := by
    refine MooreBordism.isPreconnected_of_isArcs hs (z := Sum.inr P) (z' := Sum.inr Q)
      (hw.symm.subset (mem_insert _ _)) ?_
    rintro (w | w) hw'
    · exact hw'.elim
    · exact (hw.subset hw').imp (congrArg Sum.inr) (congrArg Sum.inr)
  have hct : IsPreconnected (MooreBordism.toSubmanifold (I.evalHom t)).carrier := by
    refine MooreBordism.isPreconnected_of_isArcs ht (z := Sum.inl P) (z' := Sum.inl Q)
      (hw.symm.subset (mem_insert _ _)) ?_
    rintro (w | w) hw'
    · exact (hw.subset hw').imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact hw'.elim
  rcases hε (sgn p) x with rfl | rfl
  · exact ⟨_, P, Q, s, t, hw, hne, hP, hQ, hcs, hct⟩
  · exact ⟨_, Q, P, s, t, hw.trans (pair_comm P Q), hne.symm, hQ, (neg_neg (sgn p)).symm ▸ hP,
      hcs, hct⟩

include hobj in
/-- Every object is equivalent to the value of a word. -/
theorem exists_evalObj_areEquivalentObjects (X : BordismPoints ε) :
    ∃ w, AreEquivalentObjects (I.evalObj w) X :=
  let ⟨w, ⟨e⟩⟩ := exists_word_diffeo sgn hobj X
  ⟨w, BordismPoints.areEquivalentObjects_of_diffeo e⟩

end Generic

namespace Oriented

/-- The oriented points are the signs of points. -/
def pointSign : Point ≃ ℤˣ where
  toFun
    | .plus => 1
    | .minus => -1
  invFun u := if u = 1 then .plus else .minus
  left_inv x := by cases x <;> simp
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

variable (J : presentation.Model (BordismPoints ℤˣ))
  (hobj : ∀ x, Nonempty ((J.obj x).DiffeoRep (BordismPoints.point (pointSign x))))

include hobj in
/-- Evaluation of the oriented presentation in a model sending the generating objects to the two
points reaches every object. -/
theorem exists_obj_areEquivalentObjects (c : BordismPoints ℤˣ) :
    ∃ a, AreEquivalentObjects ((Free.evalHomomorphism J).obj a) c :=
  let ⟨w, h⟩ := exists_evalObj_areEquivalentObjects pointSign hobj c
  ⟨⟨w⟩, h⟩

include hobj in
/-- If the elbows are moreover made of arcs, evaluation reaches every 1-morphism out of the unit. -/
theorem exists_map_iso (hcoev : MooreBordism.IsArcs (J.hom Elbow.coev))
    (hev : MooreBordism.IsArcs (J.hom Elbow.ev)) (a : presentation.Free)
    (k : (Free.evalHomomorphism J).obj unit ⟶ (Free.evalHomomorphism J).obj a) :
    ∃ g, Nonempty ((Free.evalHomomorphism J).map g ≅ k) :=
  exists_evalHom_iso_of_isArcs pointSign hobj
    (fun x y ↦ (Int.units_eq_one_or x).elim (fun h ↦ h ▸ Int.units_eq_one_or y)
      fun h ↦ by rcases Int.units_eq_one_or y with h' | h' <;> simp [h, h'])
    (I := J.toInterpretation) (p := Point.plus) (q := Point.minus) rfl coevSentence evSentence
    hcoev hev k

end Oriented

namespace Unoriented

variable (J : presentation.Model (BordismPoints PUnit.{1}))
  (hobj : Nonempty ((J.obj ()).DiffeoRep (BordismPoints.point PUnit.unit)))

include hobj in
/-- Evaluation of the unoriented presentation in a model sending the generating object to the
point reaches every object. -/
theorem exists_obj_areEquivalentObjects (c : BordismPoints PUnit.{1}) :
    ∃ a, AreEquivalentObjects ((Free.evalHomomorphism J).obj a) c :=
  let ⟨w, h⟩ := exists_evalObj_areEquivalentObjects (Equiv.refl Unit) (fun _ ↦ hobj) c
  ⟨⟨w⟩, h⟩

include hobj in
/-- If the elbows are moreover made of arcs, evaluation reaches every 1-morphism out of the unit. -/
theorem exists_map_iso (hcoev : MooreBordism.IsArcs (J.hom Elbow.coev))
    (hev : MooreBordism.IsArcs (J.hom Elbow.ev)) (a : presentation.Free)
    (k : (Free.evalHomomorphism J).obj unit ⟶ (Free.evalHomomorphism J).obj a) :
    ∃ g, Nonempty ((Free.evalHomomorphism J).map g ≅ k) :=
  exists_evalHom_iso_of_isArcs (Equiv.refl Unit) (fun _ ↦ hobj)
    (fun _ _ ↦ Or.inl rfl) (I := J.toInterpretation) (p := ()) (q := ()) rfl (.of Elbow.coev)
    (.of Elbow.ev) hcoev hev k

end Unoriented

end Bord2

end Canon
