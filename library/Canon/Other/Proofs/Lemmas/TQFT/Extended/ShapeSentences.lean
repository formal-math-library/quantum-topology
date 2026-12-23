import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Computad
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ArcDecomposition
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Every bordism is the value of a sentence

Let a computad be interpreted in the bordism bicategory with one generating object for each sign,
valued at a point of that sign. Every sign-preserving bijection between values of words is then the
value of a sentence in the structure 1-morphisms. If moreover some sentences give connected elbows
of either direction for each sign, every bordism between values of words is isomorphic to the value
of a sentence.

## Main results

* `Bord2.isSentenceArcs`: bijections between values of words are values of sentences.
* `Bord2.exists_evalHom_iso`: bordisms between values of words are values of sentences.
-/

open Set Function CategoryTheory Bicategory

noncomputable section

namespace Canon

open SymmetricMonoidalComputad SignedSubmanifold

universe u v

variable {ε : Type u} [InvolutiveNeg ε]

namespace BordismPoints

/-- A bijection keeps the sign of each point. -/
theorem DiffeoRep.hasSign_toFun {X X' : BordismPoints ε} (e : X.DiffeoRep X') {p : BordismAmbient}
    {a : ε}
    (h : X.toSubmanifold.HasSign p Fin.elim0 a) :
    X'.toSubmanifold.HasSign (e.toFun p) Fin.elim0 a := by
  have h' := e.isSignedMap_toFun.2.2 p _ a h
  rwa [Subsingleton.elim
    (fderivWithin ℝ e.toFun X.toSubmanifold.carrier p ∘ Fin.elim0) Fin.elim0] at h'

/-- A bijection of disjoint unions which matches the two one-point first summands is one of the
second summands beside them. -/
theorem DiffeoRep.exists_right {A A' B B' : BordismPoints ε}
    (f : (A.disjUnion B).DiffeoRep (A'.disjUnion B')) {x x' : BordismAmbient}
    (hA : A.toSubmanifold.carrier = {x}) (hA' : A'.toSubmanifold.carrier = {x'})
    (hf : f.toFun (pointTags.left.toFun x) = pointTags.left.toFun x') :
    ∃ f' : B.DiffeoRep B', ∀ u ∈ B.toSubmanifold.carrier,
      f.toFun (pointTags.right.toFun u) = pointTags.right.toFun (f'.toFun u) := by
  have hx : pointTags.left.toFun x ∈ (A.disjUnion B).toSubmanifold.carrier :=
    Or.inl ⟨x, hA ▸ rfl, rfl⟩
  have key : ∀ u ∈ B.toSubmanifold.carrier,
      ∃ w ∈ B'.toSubmanifold.carrier, f.toFun (pointTags.right.toFun u) =
          pointTags.right.toFun w := by
    intro u hu
    have hu' : pointTags.right.toFun u ∈ (A.disjUnion B).toSubmanifold.carrier :=
      Or.inr ⟨u, hu, rfl⟩
    rcases f.isSignedMap_toFun.1 hu' with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
    · rw [hA'] at hw
      obtain rfl : w = x' := hw
      have := f.left_inv.injOn hu' hx (he.symm.trans hf.symm)
      exact absurd ((pointTags.desc_right (fun _ ↦ true) (fun _ ↦ false) u).symm.trans
        ((congrArg _ this).trans (pointTags.desc_left _ _ x))) Bool.false_ne_true
    · exact ⟨w, hw, he.symm⟩
  have key' : ∀ w ∈ B'.toSubmanifold.carrier,
      ∃ u ∈ B.toSubmanifold.carrier, f.invFun (pointTags.right.toFun w) =
          pointTags.right.toFun u := by
    intro w hw
    have hw' : pointTags.right.toFun w ∈ (A'.disjUnion B').toSubmanifold.carrier :=
      Or.inr ⟨w, hw, rfl⟩
    rcases f.isSignedMap_invFun.1 hw' with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · rw [hA] at hu
      obtain rfl : u = x := hu
      have := (f.right_inv hw').symm.trans ((congrArg f.toFun he.symm).trans hf)
      exact absurd ((pointTags.desc_right (fun _ ↦ true) (fun _ ↦ false) w).symm.trans
        ((congrArg _ this).trans (pointTags.desc_left _ _ x'))) Bool.false_ne_true
    · exact ⟨u, hu, he.symm⟩
  have hfwd : ∀ u ∈ B.toSubmanifold.carrier, f.toFun (pointTags.right.toFun u) =
      pointTags.right.toFun (pointTags.desc id id (f.toFun (pointTags.right.toFun u))) :=
          fun u hu ↦ by
    obtain ⟨w, -, he⟩ := key u hu
    rw [he, pointTags.desc_right, id]
  have hbwd : ∀ w ∈ B'.toSubmanifold.carrier, f.invFun (pointTags.right.toFun w) =
      pointTags.right.toFun (pointTags.desc id id (f.invFun (pointTags.right.toFun w))) :=
    fun w hw ↦ by
      obtain ⟨u, -, he⟩ := key' w hw
      rw [he, pointTags.desc_right, id]
  refine ⟨DiffeoRep.ofBijOn (fun u ↦ pointTags.desc id id (f.toFun (pointTags.right.toFun u)))
    (fun w ↦ pointTags.desc id id (f.invFun (pointTags.right.toFun w))) (fun u hu ↦ ?_)
    (fun w hw ↦ ?_) (fun u hu ↦ ?_) (fun w hw ↦ ?_) fun u a ha ↦ ?_, hfwd⟩
  · obtain ⟨w, hw, he⟩ := key u hu
    simpa [he, Tagging.desc_right] using hw
  · obtain ⟨u, hu, he⟩ := key' w hw
    simpa [he, Tagging.desc_right] using hu
  · dsimp only
    rw [← hfwd u hu, f.left_inv (Or.inr ⟨u, hu, rfl⟩), pointTags.desc_right, id]
  · dsimp only
    rw [← hbwd w hw, f.right_inv (Or.inr ⟨w, hw, rfl⟩), pointTags.desc_right, id]
  · have hu := (B.toSubmanifold.isTangentFrame ha).1
    obtain ⟨w, hw, he⟩ := key u hu
    obtain ⟨b, hb⟩ := B'.exists_hasSign_point hw
    have hsum := f.hasSign_toFun (hasSign_disjUnion_right (X := A) ha)
    rw [he] at hsum ⊢
    rw [pointTags.desc_right, id]
    exact SignedSubmanifold.hasSign_unique (hasSign_disjUnion_right hb) hsum ▸ hb

/-- The disjoint union of arcs is the arcs over the disjoint union of the bijections. -/
def arcsDisjUnionIso {X X' Y Y' : BordismPoints ε} (e : X.DiffeoRep Y) (e' : X'.DiffeoRep Y') :
    sumHom (arcsHom e) (arcsHom e') ≅ arcsHom (e.disjUnion e') :=
  TwoCell.graphIso fun _ _ ↦ rfl

/-- The exchange in the other order is the inverse exchange. -/
def arcsBraidingIso (X Y : BordismPoints ε) :
    braidingArcs Y X ≅ arcsHom (DiffeoRep.braiding X Y).symm :=
  TwoCell.graphIso fun _ _ ↦ rfl

/-- A bordism conjugated by the arcs over two bijections. -/
abbrev conjArcs {X X' Y Y' : BordismPoints ε} (e : X'.DiffeoRep X) (e' : Y'.DiffeoRep Y)
    (M : X ⟶ Y) : X' ⟶ Y' :=
  arcsHom e ≫ M ≫ arcsHom e'.symm

/-- Conjugating two bordisms side by side and composing with matching arcs conjugates their
disjoint union. -/
def conjArcsSumIso {A B P₁ P₂ Q₁ Q₂ X X' Y Y' : BordismPoints ε} (M : X ⟶ Y) (N : X' ⟶ Y')
    (e : A.DiffeoRep (X.disjUnion X')) (e' : B.DiffeoRep (Y.disjUnion Y')) (d₁ : P₁.DiffeoRep X)
    (d₂ : P₂.DiffeoRep X') (c₁ : Q₁.DiffeoRep Y) (c₂ : Q₂.DiffeoRep Y') :
    arcsHom (e.trans (d₁.disjUnion d₂).symm) ≫
        sumHom (conjArcs d₁ c₁ M) (conjArcs d₂ c₂ N) ≫
        arcsHom ((c₁.disjUnion c₂).trans e'.symm) ≅ conjArcs e e' (sumHom M N) :=
  let p : arcsHom (e.trans (d₁.disjUnion d₂).symm) ≫ arcsHom (d₁.disjUnion d₂) ≅ arcsHom e :=
    TwoCell.graphIso fun _ hu ↦ (d₁.disjUnion d₂).right_inv (e.isSignedMap_toFun.1 hu)
  let q : arcsHom (c₁.disjUnion c₂).symm ≫ arcsHom ((c₁.disjUnion c₂).trans e'.symm) ≅
      arcsHom e'.symm :=
    TwoCell.graphIso fun _ hu ↦ congrArg e'.invFun ((c₁.disjUnion c₂).right_inv hu)
  whiskerLeftIso _ (whiskerRightIso (compDisjUnionIso _ _ _ _ ≪≫
      whiskerLeftIso _ (compDisjUnionIso _ _ _ _ ≪≫
        whiskerLeftIso _ (arcsDisjUnionIso c₁.symm c₂.symm)) ≪≫
      whiskerRightIso (arcsDisjUnionIso d₁ d₂) _) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso p _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ q)

end BordismPoints

namespace Bord2

open BordismPoints

variable {G : SymmetricMonoidalComputad.{v}} (I : G.Interpretation (BordismPoints ε))
  {a b c : Word G.Obj}

/-- A bijection between values of words which, with its inverse, is the value of a sentence. -/
def IsSentenceArcs (e : (I.evalObj a).DiffeoRep (I.evalObj b)) : Prop :=
  (∃ s, Nonempty (I.evalHom (a := a) (b := b) s ≅ arcsHom e)) ∧
    ∃ s, Nonempty (I.evalHom (a := b) (b := a) s ≅ arcsHom e.symm)

variable {I}

namespace IsSentenceArcs

/-- The notion depends only on the values on the points. -/
theorem congr {e e' : (I.evalObj a).DiffeoRep (I.evalObj b)} (h : IsSentenceArcs I e)
    (he : EqOn e.toFun e'.toFun (I.evalObj a).toSubmanifold.carrier) : IsSentenceArcs I e' := by
  obtain ⟨⟨s, ⟨i⟩⟩, t, ⟨j⟩⟩ := h
  refine ⟨⟨s, ⟨i ≪≫ TwoCell.graphIso he⟩⟩, t, ⟨j ≪≫ TwoCell.graphIso fun q hq ↦ ?_⟩⟩
  show e.invFun q = e'.invFun q
  have hm := e.isSignedMap_invFun.1 hq
  rw [← e'.left_inv hm, ← he hm, e.right_inv hq]

/-- The inverse. -/
protected theorem symm {e : (I.evalObj a).DiffeoRep (I.evalObj b)} (h : IsSentenceArcs I e) :
    IsSentenceArcs I e.symm :=
  ⟨h.2, h.1⟩

/-- The identity. -/
protected theorem refl (a : Word G.Obj) : IsSentenceArcs I (DiffeoRep.refl (I.evalObj a)) :=
  ⟨⟨.id a, ⟨TwoCell.graphIso fun _ _ ↦ rfl⟩⟩, .id a, ⟨TwoCell.graphIso fun _ _ ↦ rfl⟩⟩

/-- Composites. -/
protected theorem trans {e : (I.evalObj a).DiffeoRep (I.evalObj b)}
    {e' : (I.evalObj b).DiffeoRep (I.evalObj c)} (h : IsSentenceArcs I e)
    (h' : IsSentenceArcs I e') :
    IsSentenceArcs I (e.trans e') := by
  obtain ⟨⟨s, ⟨i⟩⟩, t, ⟨j⟩⟩ := h
  obtain ⟨⟨s', ⟨i'⟩⟩, t', ⟨j'⟩⟩ := h'
  exact ⟨⟨.comp s s', ⟨whiskerRightIso i _ ≪≫ whiskerLeftIso _ i' ≪≫
      TwoCell.graphIso fun _ _ ↦ rfl⟩⟩,
    .comp t' t, ⟨whiskerRightIso j' _ ≪≫ whiskerLeftIso _ j ≪≫ TwoCell.graphIso fun _ _ ↦ rfl⟩⟩

/-- Disjoint unions. -/
protected theorem disjUnion {a' b' : Word G.Obj} {e : (I.evalObj a).DiffeoRep (I.evalObj b)}
    {e' : (I.evalObj a').DiffeoRep (I.evalObj b')} (h : IsSentenceArcs I e)
    (h' : IsSentenceArcs I e') :
    IsSentenceArcs I (a := .tensor a a') (b := .tensor b b') (e.disjUnion e') := by
  obtain ⟨⟨s, ⟨i⟩⟩, t, ⟨j⟩⟩ := h
  obtain ⟨⟨s', ⟨i'⟩⟩, t', ⟨j'⟩⟩ := h'
  exact ⟨⟨.tensor s s', ⟨sumIso i i' ≪≫ arcsDisjUnionIso e e'⟩⟩,
    .tensor t t', ⟨sumIso j j' ≪≫ arcsDisjUnionIso e.symm e'.symm⟩⟩

variable (I)

/-- Rebracketing. -/
theorem associator (a b c : Word G.Obj) : IsSentenceArcs I (a := .tensor (.tensor a b) c)
    (b := .tensor a (.tensor b c))
    (DiffeoRep.associator (I.evalObj a) (I.evalObj b) (I.evalObj c)) :=
  ⟨⟨.assoc a b c, ⟨Iso.refl _⟩⟩, .assocInv a b c, ⟨Iso.refl _⟩⟩

/-- Dropping an empty first summand. -/
theorem leftUnitor (a : Word G.Obj) :
    IsSentenceArcs I (a := .tensor .unit a) (b := a) (DiffeoRep.leftUnitor (I.evalObj a)) :=
  ⟨⟨.leftUnitor a, ⟨Iso.refl _⟩⟩, .leftUnitorInv a, ⟨Iso.refl _⟩⟩

/-- Adding an empty last summand. -/
theorem rightUnitor (a : Word G.Obj) :
    IsSentenceArcs I (a := a) (b := .tensor a .unit) (DiffeoRep.rightUnitor (I.evalObj a)).symm :=
  ⟨⟨.rightUnitor a, ⟨Iso.refl _⟩⟩, .rightUnitorInv a, ⟨Iso.refl _⟩⟩

/-- The exchange. -/
theorem braiding (a b : Word G.Obj) : IsSentenceArcs I (a := .tensor a b) (b := .tensor b a)
    (DiffeoRep.braiding (I.evalObj a) (I.evalObj b)) :=
  ⟨⟨.braiding a b, ⟨Iso.refl _⟩⟩, .braidingInv a b, ⟨arcsBraidingIso _ _⟩⟩

end IsSentenceArcs

variable (I)

/-- Any point of the value of a word can be moved into a first generator. -/
theorem exists_extract (w : Word G.Obj) {p : BordismAmbient}
    (hp : p ∈ (I.evalObj w).toSubmanifold.carrier) :
    ∃ g r, ∃ d : (I.evalObj w).DiffeoRep (I.evalObj (.tensor (.of g) r)), IsSentenceArcs I d ∧
      ∃ x ∈ (I.obj g).toSubmanifold.carrier, d.toFun p = pointTags.left.toFun x := by
  induction w generalizing p with
  | unit => exact hp.elim
  | of g => exact ⟨g, .unit, _, .rightUnitor I (.of g), p, hp, rfl⟩
  | tensor a b iha ihb =>
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨g, r, d, hd, x, hx, hdx⟩ := iha hq
      refine ⟨g, .tensor r b, _,
        (hd.disjUnion (.refl b)).trans (.associator I (.of g) r b), x, hx, ?_⟩
      show pointTags.assocMap (pointTags.unionMap d.toFun _root_.id (pointTags.left.toFun q)) = _
      simp [Tagging.unionMap_left, hdx, Tagging.assocMap, Tagging.desc_left]
    · obtain ⟨g, r, d, hd, x, hx, hdx⟩ := ihb hq
      refine ⟨g, .tensor r a, _, ((IsSentenceArcs.braiding I a b).trans
        (hd.disjUnion (.refl a))).trans (.associator I (.of g) r a), x, hx, ?_⟩
      show pointTags.assocMap (pointTags.unionMap d.toFun _root_.id
        (pointTags.braidMap (pointTags.right.toFun q))) = _
      simp [Tagging.unionMap_left, hdx, Tagging.assocMap, Tagging.braidMap, Tagging.desc_left,
        Tagging.desc_right]

variable {I} (sgn : G.Obj ≃ ε) (hobj : ∀ g, Nonempty ((I.obj g).DiffeoRep (point (sgn g))))

include hobj in
/-- The value of a generator is one point of its sign. -/
theorem exists_obj_eq_singleton (g : G.Obj) : ∃ x, (I.obj g).toSubmanifold.carrier = {x} ∧
    (I.obj g).toSubmanifold.HasSign x Fin.elim0 (sgn g) := by
  obtain ⟨e⟩ := hobj g
  have h0 : (point (sgn g)).toSubmanifold.HasSign 0 Fin.elim0 (sgn g) := ⟨rfl, rfl⟩
  refine ⟨e.invFun 0, Subset.antisymm (fun x hx ↦ ?_)
    (singleton_subset_iff.2 (e.isSignedMap_invFun.1 rfl)), e.symm.hasSign_toFun h0⟩
  rw [mem_singleton_iff, ← e.left_inv hx,
    show e.toFun x = 0 from e.isSignedMap_toFun.1 hx]

include hobj in
/-- A word without points has the unit as value, by the structure sentences. -/
theorem exists_sentenceArcs_unit (w : Word G.Obj)
    (h : (I.evalObj w).toSubmanifold.carrier = ∅) :
    ∃ d : (I.evalObj w).DiffeoRep (I.evalObj .unit), IsSentenceArcs I d := by
  induction w with
  | unit => exact ⟨_, .refl .unit⟩
  | of g =>
    obtain ⟨x, hx, -⟩ := exists_obj_eq_singleton sgn hobj g
    exact absurd (hx.symm.trans h) (singleton_ne_empty x)
  | tensor a b iha ihb =>
    obtain ⟨d, hd⟩ := iha (eq_empty_of_forall_notMem fun q hq ↦
      (h.subset (Or.inl ⟨q, hq, rfl⟩)).elim)
    obtain ⟨d', hd'⟩ := ihb (eq_empty_of_forall_notMem fun q hq ↦
      (h.subset (Or.inr ⟨q, hq, rfl⟩)).elim)
    exact ⟨_, (hd.disjUnion hd').trans (.leftUnitor I .unit)⟩

include hobj in
/-- Every sign-preserving bijection between values of words is the value of a sentence. -/
theorem isSentenceArcs (e : (I.evalObj a).DiffeoRep (I.evalObj b)) : IsSentenceArcs I e := by
  generalize hn : (I.evalObj a).toSubmanifold.carrier.ncard = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  rcases eq_empty_or_nonempty (I.evalObj a).toSubmanifold.carrier with h0 | ⟨p, hp⟩
  · obtain ⟨d, hd⟩ := exists_sentenceArcs_unit sgn hobj a h0
    obtain ⟨d', hd'⟩ := exists_sentenceArcs_unit sgn hobj b (eq_empty_of_forall_notMem fun q hq ↦
      (h0.subset (e.isSignedMap_invFun.1 hq)).elim)
    exact (hd.trans hd'.symm).congr fun q hq ↦ (h0.subset hq).elim
  obtain ⟨g, r, d, hd, x, hx, hdp⟩ := exists_extract I a hp
  obtain ⟨g', r', d', hd', x', hx', hdp'⟩ := exists_extract I b (e.isSignedMap_toFun.1 hp)
  obtain ⟨x₀, hg, hgs⟩ := exists_obj_eq_singleton sgn hobj g
  obtain ⟨x₀', hg', hgs'⟩ := exists_obj_eq_singleton sgn hobj g'
  rw [hg] at hx
  rw [hg'] at hx'
  obtain rfl : x = x₀ := hx
  obtain rfl : x' = x₀' := hx'
  set f := d.symm.trans (e.trans d')
  have hf : f.toFun (pointTags.left.toFun x) = pointTags.left.toFun x' := by
    show d'.toFun (e.toFun (d.invFun _)) = _
    rw [← hdp, d.left_inv hp, hdp']
  obtain rfl : g = g' := by
    refine sgn.injective ?_
    have h₁ := f.hasSign_toFun (hasSign_disjUnion_left (Y := I.evalObj r) hgs)
    rw [hf] at h₁
    exact SignedSubmanifold.hasSign_unique h₁ (hasSign_disjUnion_left hgs')
  obtain rfl : x = x' := singleton_eq_singleton_iff.1 (hg.symm.trans hg')
  obtain ⟨f', hf'⟩ := DiffeoRep.exists_right f hg hg hf
  have hlt : (I.evalObj r).toSubmanifold.carrier.ncard < n := by
    subst hn
    refine lt_of_le_of_lt (ncard_le_ncard_of_injOn (fun u ↦ d.invFun (pointTags.right.toFun u))
      (t := (I.evalObj a).toSubmanifold.carrier \ {p}) (fun u hu ↦ ?_)
      (fun u hu u' hu' h ↦ ?_) ((I.evalObj a).finite_carrier.sdiff))
      (ncard_sdiff_singleton_lt_of_mem hp (I.evalObj a).finite_carrier)
    · refine ⟨d.isSignedMap_invFun.1 (Or.inr ⟨u, hu, rfl⟩), fun h ↦ ?_⟩
      have := (d.right_inv (Or.inr ⟨u, hu, rfl⟩)).symm.trans ((congrArg d.toFun h).trans hdp)
      exact Bool.false_ne_true ((pointTags.desc_right (fun _ ↦ true) (fun _ ↦ false) u).symm.trans
        ((congrArg _ this).trans (pointTags.desc_left _ _ x)))
    · have h' := (d.right_inv (Or.inr ⟨u, hu, rfl⟩)).symm.trans
        ((congrArg d.toFun h).trans (d.right_inv (Or.inr ⟨u', hu', rfl⟩)))
      simpa [SignedSubmanifold.Tagging.desc_right] using congrArg (pointTags.desc id id) h'
  have hmid : IsSentenceArcs I (a := .tensor (.of g) r) (b := .tensor (.of g) r')
      ((DiffeoRep.refl (I.evalObj (.of g))).disjUnion f') :=
    (IsSentenceArcs.refl (I := I) (.of g)).disjUnion (ih _ hlt (a := r) (b := r') f' rfl)
  refine ((hd.trans hmid).trans hd'.symm).congr fun q hq ↦ ?_
  show d'.invFun (pointTags.unionMap _root_.id f'.toFun (d.toFun q)) = e.toFun q
  have hdq := d.isSignedMap_toFun.1 hq
  have hmain : pointTags.unionMap _root_.id f'.toFun (d.toFun q) = f.toFun (d.toFun q) := by
    rcases hdq with ⟨y, hy, hyq⟩ | ⟨y, hy, hyq⟩
    · rw [hg] at hy
      obtain rfl : y = x := hy
      rw [← hyq, pointTags.unionMap_left, hf]
      rfl
    · rw [← hyq, pointTags.unionMap_right, hf' y hy]
  rw [hmain, show f.toFun (d.toFun q) = d'.toFun (e.toFun (d.invFun (d.toFun q))) from rfl,
    d.left_inv hq, d'.left_inv (e.isSignedMap_toFun.1 hq)]

include hobj in
/-- Every object is in bijection with the value of a word. -/
theorem exists_word_diffeo (X : BordismPoints ε) :
    ∃ w, Nonempty ((I.evalObj w).DiffeoRep X) := by
  obtain ⟨l, ⟨e⟩⟩ := X.exists_list_diffeo
  suffices ∀ l, ∃ w, Nonempty ((I.evalObj w).DiffeoRep (pointSum l)) by
    obtain ⟨w, ⟨d⟩⟩ := this l
    exact ⟨w, ⟨d.trans e.symm⟩⟩
  intro l
  induction l with
  | nil => exact ⟨.unit, ⟨.refl _⟩⟩
  | cons a l ih =>
    obtain ⟨w, ⟨d⟩⟩ := ih
    obtain ⟨d'⟩ := hobj (sgn.symm a)
    rw [Equiv.apply_symm_apply] at d'
    exact ⟨.tensor (.of (sgn.symm a)) w, ⟨d'.disjUnion d⟩⟩

include hobj in
/-- Every bordism between values of words is isomorphic to the value of a sentence, if sentences
give connected elbows for each sign. -/
theorem exists_evalHom_iso (hε : ∀ x y : ε, y = x ∨ y = -x)
    (elbows : ∀ x : ε, ∃ (w : Word G.Obj) (p q : BordismAmbient) (s : Sentence G.Hom .unit w)
      (t : Sentence G.Hom w .unit),
      (I.evalObj w).toSubmanifold.carrier = {p, q} ∧ p ≠ q ∧
      (I.evalObj w).toSubmanifold.HasSign p Fin.elim0 x ∧
      (I.evalObj w).toSubmanifold.HasSign q Fin.elim0 (-x) ∧
      IsPreconnected (MooreBordism.toSubmanifold (I.evalHom s)).carrier ∧
      IsPreconnected (MooreBordism.toSubmanifold (I.evalHom t)).carrier)
    (f : I.evalObj a ⟶ I.evalObj b) : ∃ s, Nonempty (I.evalHom s ≅ f) := by
  let P : ∀ {X Y : BordismPoints ε}, MooreBordism X Y → Prop := fun {X Y} M ↦
    ∀ a b (e : (I.evalObj a).DiffeoRep X) (e' : (I.evalObj b).DiffeoRep Y),
      ∃ s, Nonempty (I.evalHom s ≅ conjArcs e e' M)
  have hsent : ∀ {a b : Word G.Obj} (s : Sentence G.Hom a b), P (I.evalHom s) := by
    intro a b s v w e e'
    obtain ⟨⟨t, ⟨i⟩⟩, -⟩ := isSentenceArcs sgn hobj e
    obtain ⟨-, t', ⟨i'⟩⟩ := isSentenceArcs sgn hobj e'
    exact ⟨.comp t (.comp s t'), ⟨whiskerRightIso i _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ i')⟩⟩
  suffices P f by
    obtain ⟨s, ⟨i⟩⟩ := this a b (.refl _) (.refl _)
    let j : arcsHom (DiffeoRep.refl (I.evalObj a)) ≅ 𝟙 _ := TwoCell.graphIso fun _ _ ↦ rfl
    let j' : arcsHom (DiffeoRep.refl (I.evalObj b)).symm ≅ 𝟙 _ := TwoCell.graphIso fun _ _ ↦ rfl
    exact ⟨s, ⟨i ≪≫ whiskerRightIso j _ ≪≫ λ_ _ ≪≫ whiskerLeftIso f j' ≪≫ ρ_ f⟩⟩
  refine MooreBordism.induction_arcs_elbows hε P ?_ ?_ ?_ ?_ ?_ f
  · rintro X Y M N ⟨k⟩ hM v w e e'
    obtain ⟨s, ⟨i⟩⟩ := hM v w e e'
    exact ⟨s, ⟨i ≪≫ whiskerLeftIso _ (whiskerRightIso k _)⟩⟩
  · intro X Y e₀ v w e e'
    obtain ⟨⟨s, ⟨i⟩⟩, -⟩ := isSentenceArcs sgn hobj (e.trans (e₀.trans e'.symm))
    let j : arcsHom (e.trans (e₀.trans e'.symm)) ≅ conjArcs e e' (arcsHom e₀) :=
      TwoCell.graphIso fun _ _ ↦ rfl
    exact ⟨s, ⟨i ≪≫ j⟩⟩
  · intro X Y Z M N hM hN v w e e'
    obtain ⟨m, ⟨d⟩⟩ := exists_word_diffeo sgn hobj Y
    obtain ⟨s, ⟨i⟩⟩ := hM v m e d
    obtain ⟨t, ⟨j⟩⟩ := hN m w d e'
    exact ⟨.comp s t, ⟨whiskerRightIso i _ ≪≫ whiskerLeftIso _ j ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso M ((α_ _ _ _).symm ≪≫
        whiskerRightIso (arcsEquivalence d).counit _ ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm)⟩⟩
  · intro x
    obtain ⟨w, p, q, s, t, hw, hpq, hp, hq, hs, ht⟩ := elbows x
    exact ⟨_, p, q, hw, hpq, hp, hq, I.evalHom s, I.evalHom t, hs, ht, hsent s, hsent t⟩
  · intro X Y X' Y' M N hM hN v w e e'
    obtain ⟨v₁, ⟨d₁⟩⟩ := exists_word_diffeo sgn hobj X
    obtain ⟨v₂, ⟨d₂⟩⟩ := exists_word_diffeo sgn hobj X'
    obtain ⟨w₁, ⟨c₁⟩⟩ := exists_word_diffeo sgn hobj Y
    obtain ⟨w₂, ⟨c₂⟩⟩ := exists_word_diffeo sgn hobj Y'
    obtain ⟨s₁, ⟨i₁⟩⟩ := hM v₁ w₁ d₁ c₁
    obtain ⟨s₂, ⟨i₂⟩⟩ := hN v₂ w₂ d₂ c₂
    obtain ⟨⟨l, ⟨il⟩⟩, -⟩ := isSentenceArcs sgn hobj
      (b := .tensor v₁ v₂) (e.trans (d₁.disjUnion d₂).symm)
    obtain ⟨⟨r, ⟨ir⟩⟩, -⟩ := isSentenceArcs sgn hobj
      (a := .tensor w₁ w₂) ((c₁.disjUnion c₂).trans e'.symm)
    refine ⟨.comp l (.comp (.tensor s₁ s₂) r), ⟨whiskerRightIso il _ ≪≫
      whiskerLeftIso _ (whiskerRightIso (sumIso i₁ i₂) _ ≪≫ whiskerLeftIso _ ir) ≪≫
        conjArcsSumIso M N e e' d₁ d₂ c₁ c₂⟩⟩

end Bord2

end Canon
