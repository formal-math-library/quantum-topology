import Canon.Topology.Knot.LocalMove
import Canon.Topology.OrientationPreserving


open Set unitInterval

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace LocalMove

variable {X : Type*} [TopologicalSpace X]

noncomputable def braidStrand {n : ℕ} (β : GeometricBraid n) (j : Fin n) (t : I) :
    (ℝ × ℝ) × ℝ :=
  (((t : ℝ), (1 + (β.strand j t).1 / (1 + |(β.strand j t).1|)) / 2),
    (β.strand j t).2 / (1 + |(β.strand j t).2|))

def braidTangle {n : ℕ} (β : GeometricBraid n) : Set ((ℝ × ℝ) × ℝ) :=
  range fun q : Fin n × I => braidStrand β q.1 q.2

noncomputable def deltaLeft : GeometricBraid 3 :=
  .ofWord [(⟨0, by norm_num⟩, true), (⟨1, by norm_num⟩, false), (⟨0, by norm_num⟩, true)]

noncomputable def deltaRight : GeometricBraid 3 :=
  .ofWord [(⟨1, by norm_num⟩, true), (⟨0, by norm_num⟩, false), (⟨1, by norm_num⟩, true)]

def IsDeltaMove (L L' : Set X) : Prop :=
  IsReplacement (braidTangle deltaLeft) (braidTangle deltaRight) L L' ∨
    IsReplacement (braidTangle deltaRight) (braidTangle deltaLeft) L L'

def IsSelfDeltaMove (L L' : Set X) : Prop :=
  ∃ (T T' : Set ((ℝ × ℝ) × ℝ)) (e : (ℝ × ℝ) × ℝ → X),
    (T = braidTangle deltaLeft ∧ T' = braidTangle deltaRight ∨
      T = braidTangle deltaRight ∧ T' = braidTangle deltaLeft) ∧
    Topology.IsOpenEmbedding e ∧ L ∩ e '' box = e '' T ∧ L' ∩ e '' box = e '' T' ∧
    L \ e '' box = L' \ e '' box ∧
    ∃ x ∈ L, e '' T ⊆ connectedComponentIn L x

/-- The chart `e` of space carries the orientation of the model picture to that of `ℝ³`.  A point
`((t, x), y)` of the model lies at the height `t`, at the place `x` counted to the right, and at the
distance `y` behind the plane of the picture, so `(t, x, y)` are positively oriented coordinates.
The chart is only continuous, and its orientation is read off the local degree. -/
def _root_.ComplementaryLemmas.LocalMove.IsPositiveChart (e : ((ℝ × ℝ) × ℝ) ≃ₜ ℝ³) : Prop :=
  ∀ q : ℝ³, IsOrientationPreservingAt (fun q : ℝ³ => e ((q 0, q 1), q 2)) q

/-- The oriented link `L'` is obtained from the oriented link `L` when, in a ball in space, the braid
`β` is replaced by the braid `β'`.  The ball is the image of the model `box` under a chart `e` that
preserves the orientation of space, the links agree outside the ball, and all strands of `β` and of
`β'` are run through upwards.  With the orientation of space, a positive crossing of the model stands
for positive crossings of links only. -/
def IsOrientedReplacement {k n : ℕ} (β β' : GeometricBraid k) (L L' : ParametrizedLink n) :
    Prop :=
  ∃ e : ((ℝ × ℝ) × ℝ) ≃ₜ ℝ³, ComplementaryLemmas.LocalMove.IsPositiveChart e ∧
    range L.toFun ∩ e '' box = e '' braidTangle β ∧
    range L'.toFun ∩ e '' box = e '' braidTangle β' ∧
    (∀ p, L.toFun p ∉ e '' box → L'.toFun p = L.toFun p) ∧
    (∀ p, L'.toFun p ∉ e '' box → L.toFun p = L'.toFun p) ∧
    (∀ j, ∃ (i : Fin n) (φ : I → ℝ), StrictMono φ ∧
      ∀ t, L.toFun (i, Circle.exp (φ t)) = e (braidStrand β j t)) ∧
    ∀ j, ∃ (i : Fin n) (φ : I → ℝ), StrictMono φ ∧
      ∀ t, L'.toFun (i, Circle.exp (φ t)) = e (braidStrand β' j t)

noncomputable def sharpLeft : GeometricBraid 4 :=
  .ofWord [(⟨1, by norm_num⟩, true), (⟨0, by norm_num⟩, true), (⟨2, by norm_num⟩, true),
    (⟨1, by norm_num⟩, true)]

noncomputable def sharpRight : GeometricBraid 4 :=
  .ofWord [(⟨1, by norm_num⟩, false), (⟨0, by norm_num⟩, false), (⟨2, by norm_num⟩, false),
    (⟨1, by norm_num⟩, false)]

noncomputable def doubleCrossingLeft : GeometricBraid 4 :=
  .ofWord [(⟨0, by norm_num⟩, true), (⟨2, by norm_num⟩, false)]

noncomputable def doubleCrossingRight : GeometricBraid 4 :=
  .ofWord [(⟨0, by norm_num⟩, false), (⟨2, by norm_num⟩, true)]

end LocalMove

namespace ParametrizedLink

variable {n : ℕ}

def IsSharpMove (L L' : ParametrizedLink n) : Prop :=
  LocalMove.IsOrientedReplacement LocalMove.sharpLeft LocalMove.sharpRight L L' ∨
    LocalMove.IsOrientedReplacement LocalMove.sharpRight LocalMove.sharpLeft L L'

def IsDoubleCrossingChange (L L' : ParametrizedLink 1) : Prop :=
  LocalMove.IsOrientedReplacement LocalMove.doubleCrossingLeft LocalMove.doubleCrossingRight
      L L' ∨
    LocalMove.IsOrientedReplacement LocalMove.doubleCrossingRight LocalMove.doubleCrossingLeft
      L L'

def DeltaLinkHomotopic (L L' : ParametrizedLink n) : Prop :=
  Relation.EqvGen (fun K K' : ParametrizedLink n => K.Isotopic K' ∨
    ∃ (T T' : Set ((ℝ × ℝ) × ℝ)) (e : ((ℝ × ℝ) × ℝ) ≃ₜ ℝ³),
      (T = LocalMove.braidTangle LocalMove.deltaLeft ∧
          T' = LocalMove.braidTangle LocalMove.deltaRight ∨
        T = LocalMove.braidTangle LocalMove.deltaRight ∧
          T' = LocalMove.braidTangle LocalMove.deltaLeft) ∧
      range K.toFun ∩ e '' LocalMove.box = e '' T ∧
      range K'.toFun ∩ e '' LocalMove.box = e '' T' ∧
      (∀ p, K.toFun p ∉ e '' LocalMove.box → K'.toFun p = K.toFun p) ∧
      (∀ p, K'.toFun p ∉ e '' LocalMove.box → K.toFun p = K'.toFun p) ∧
      ∃ x ∈ range K.toFun, e '' T ⊆ connectedComponentIn (range K.toFun) x) L L'

end ParametrizedLink
