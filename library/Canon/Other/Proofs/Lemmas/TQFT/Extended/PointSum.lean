import Canon.Other.Proofs.Lemmas.TQFT.Extended.ArcsEquivalence
import Canon.Other.Proofs.TQFT.Extended.Point

/-!
# Every object is equivalent to a sum of signed points

The points of an object form a finite set, so a sign-preserving bijection of the points is a
diffeomorphism of objects. Splitting off one point at a time, every object is diffeomorphic, hence
equivalent in the bordism bicategory, to an iterated disjoint union of signed points.

## Main results

* `BordismPoints.DiffeoRep.ofBijOn`: a bijection of points that keeps signs is a diffeomorphism.
* `BordismPoints.exists_list_diffeo`: every object is diffeomorphic to the sum of the signed
  points of some list of signs.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε : Type*} [InvolutiveNeg ε]

/-- A point of a zero-dimensional submanifold is isolated. -/
theorem IsSubmanifold.eventually_eq {S : Set V} (hS : IsSubmanifold 0 S) {p : V} (hp : p ∈ S) :
    ∀ᶠ q in 𝓝[S] p, q = p := by
  obtain ⟨c, hc⟩ := hS p hp
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (c.isOpen_source.mem_nhds hc)] with q hq hqc
  rw [← c.param_coord q ⟨hq, hqc⟩, Subsingleton.elim (c.coord q) (c.coord p),
    c.param_coord p ⟨hp, hc⟩]

namespace BordismPoints

variable {X X' : BordismPoints ε}

/-- The sign of a point. -/
theorem exists_hasSign_point (X : BordismPoints ε) {p : BordismAmbient}
    (hp : p ∈ X.toSubmanifold.carrier) : ∃ a, X.toSubmanifold.HasSign p Fin.elim0 a := by
  obtain ⟨v, a, h⟩ := X.toSubmanifold.exists_hasSign hp
  exact ⟨a, Subsingleton.elim v Fin.elim0 ▸ h⟩

/-- A map of the points which preserves signs is a signed map. -/
theorem isSignedMap_of_hasSign {f : BordismAmbient → BordismAmbient}
    (hf : MapsTo f X.toSubmanifold.carrier X'.toSubmanifold.carrier)
    (hs : ∀ p a, X.toSubmanifold.HasSign p Fin.elim0 a →
      X'.toSubmanifold.HasSign (f p) Fin.elim0 a) :
    SignedSubmanifold.IsSignedMap f X.toSubmanifold X'.toSubmanifold := by
  refine ⟨hf, fun p hp => ?_, fun p v a h => ?_⟩
  · refine (contDiffWithinAt_const (c := f p)).congr_of_eventuallyEq ?_ rfl
    exact (X.toSubmanifold.isSubmanifold.eventually_eq hp).mono fun q hq => by rw [hq]
  · rw [Subsingleton.elim (fderivWithin ℝ f X.toSubmanifold.carrier p ∘ v) Fin.elim0]
    exact hs p a (Subsingleton.elim v Fin.elim0 ▸ h)

namespace DiffeoRep

/-- A bijection of points that preserves signs is a diffeomorphism of objects. -/
def ofBijOn (f g : BordismAmbient → BordismAmbient)
    (hf : MapsTo f X.toSubmanifold.carrier X'.toSubmanifold.carrier)
    (hg : MapsTo g X'.toSubmanifold.carrier X.toSubmanifold.carrier)
    (hgf : LeftInvOn g f X.toSubmanifold.carrier) (hfg : LeftInvOn f g X'.toSubmanifold.carrier)
    (hs : ∀ p a, X.toSubmanifold.HasSign p Fin.elim0 a →
      X'.toSubmanifold.HasSign (f p) Fin.elim0 a) : X.DiffeoRep X' where
  toFun := f
  invFun := g
  isSignedMap_toFun := isSignedMap_of_hasSign hf hs
  isSignedMap_invFun := isSignedMap_of_hasSign hg fun q b h => by
    have hq := (X'.toSubmanifold.isTangentFrame h).1
    obtain ⟨a, ha⟩ := X.exists_hasSign_point (hg hq)
    have hb := hs _ a ha
    rw [hfg hq] at hb
    exact SignedSubmanifold.hasSign_unique hb h ▸ ha
  left_inv := hgf
  right_inv := hfg

end DiffeoRep

/-- A point keeps its sign in the first summand. -/
theorem hasSign_disjUnion_left {X Y : BordismPoints ε} {p : BordismAmbient} {a : ε}
    (h : X.toSubmanifold.HasSign p Fin.elim0 a) :
    (X.disjUnion Y).toSubmanifold.HasSign (pointTags.left.toFun p) Fin.elim0 a := by
  have hp := (X.toSubmanifold.isTangentFrame h).1
  have h' := (pointTags.isSignedMap_left X.toSubmanifold Y.toSubmanifold).2.2 p _ a h
  rwa [Subsingleton.elim (fderivWithin ℝ pointTags.left.toFun X.toSubmanifold.carrier p ∘ Fin.elim0)
    Fin.elim0] at h'

/-- A point keeps its sign in the second summand. -/
theorem hasSign_disjUnion_right {X Y : BordismPoints ε} {p : BordismAmbient} {a : ε}
    (h : Y.toSubmanifold.HasSign p Fin.elim0 a) :
    (X.disjUnion Y).toSubmanifold.HasSign (pointTags.right.toFun p) Fin.elim0 a := by
  have h' := (pointTags.isSignedMap_right X.toSubmanifold Y.toSubmanifold).2.2 p _ a h
  rwa [Subsingleton.elim
    (fderivWithin ℝ pointTags.right.toFun Y.toSubmanifold.carrier p ∘ Fin.elim0) Fin.elim0] at h'

/-- An object is diffeomorphic to one of its signed points beside the others. -/
theorem exists_diffeo_point_disjUnion (X : BordismPoints ε) {p : BordismAmbient}
    (hp : p ∈ X.toSubmanifold.carrier) :
    ∃ (a : ε) (Y : BordismPoints ε), Y.toSubmanifold.carrier = X.toSubmanifold.carrier \ {p} ∧
      Nonempty (X.DiffeoRep ((point a).disjUnion Y)) := by
  classical
  obtain ⟨a, ha⟩ := X.exists_hasSign_point hp
  have hs : ∀ q, ∃ b, q ∈ X.toSubmanifold.carrier → X.toSubmanifold.HasSign q Fin.elim0 b :=
    fun q => if hq : q ∈ X.toSubmanifold.carrier then
        ⟨_, fun _ => (X.exists_hasSign_point hq).choose_spec⟩ else ⟨a, fun h => absurd h hq⟩
  choose s hs using hs
  let Y : BordismPoints ε :=
    ⟨.ofFinite (X.finite_carrier.subset (sdiff_subset (t := {p}))) s,
      (X.finite_carrier.subset sdiff_subset).isCompact⟩
  refine ⟨a, Y, rfl, ⟨DiffeoRep.ofBijOn
    (fun q => if q = p then pointTags.left.toFun 0 else pointTags.right.toFun q)
    (pointTags.desc (fun _ => p) id) (fun q hq => ?_) ?_ (fun q hq => ?_) ?_ fun q b hb => ?_⟩⟩
  · dsimp only
    split_ifs with h
    · exact Or.inl ⟨0, rfl, rfl⟩
    · exact Or.inr ⟨q, ⟨hq, h⟩, rfl⟩
  · rintro _ (⟨x, -, rfl⟩ | ⟨x, hx, rfl⟩)
    · rwa [pointTags.desc_left]
    · rw [pointTags.desc_right]
      exact hx.1
  · dsimp only
    split_ifs with h
    · rw [pointTags.desc_left, h]
    · rw [pointTags.desc_right]
      rfl
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp only [pointTags.desc_left, if_true]
      rw [show x = 0 from hx]
    · simp only [pointTags.desc_right, id_eq, if_neg (show x ≠ p from hx.2)]
  · have hq := (X.toSubmanifold.isTangentFrame hb).1
    split_ifs with h
    · subst h
      exact hasSign_disjUnion_left
        ⟨rfl, SignedSubmanifold.hasSign_unique hb ha⟩
    · exact hasSign_disjUnion_right
        ⟨⟨hq, h⟩, SignedSubmanifold.hasSign_unique hb (hs q hq)⟩

/-- The iterated disjoint union of the signed points of a list of signs. -/
def pointSum : List ε → BordismPoints ε
  | [] => empty
  | a :: l => (point a).disjUnion (pointSum l)

/-- Every object is diffeomorphic to a sum of signed points. -/
theorem exists_list_diffeo (X : BordismPoints ε) : ∃ l, Nonempty (X.DiffeoRep (pointSum l)) := by
  generalize hn : X.toSubmanifold.carrier.ncard = n
  induction n generalizing X with
  | zero =>
    have h0 : X.toSubmanifold.carrier = ∅ := (ncard_eq_zero X.finite_carrier).1 hn
    refine ⟨[], ⟨DiffeoRep.ofBijOn id id ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) fun p a h => ?_⟩⟩
    · rw [h0]
      exact mapsTo_empty _ _
    · exact fun q hq => hq.elim
    · exact absurd (X.toSubmanifold.isTangentFrame h).1 (by simp [h0])
  | succ n ih =>
    obtain ⟨p, hp⟩ := nonempty_of_ncard_ne_zero (s := X.toSubmanifold.carrier) (by omega)
    obtain ⟨a, Y, hY, ⟨e⟩⟩ := X.exists_diffeo_point_disjUnion hp
    obtain ⟨l, ⟨e'⟩⟩ := ih Y (by rw [hY, ncard_sdiff_singleton_of_mem hp, hn, Nat.add_sub_cancel])
    exact ⟨a :: l, ⟨e.trans (DiffeoRep.disjUnion (.refl _) e')⟩⟩

end BordismPoints

end Canon
