import Canon.HigherCat.ExtendedSingular
import Canon.TangleGeneral.Continuous.Proofs.Path
import Canon.TangleGeneral.Higher.Proofs.Members
import Canon.TangleGeneral.Higher.Proofs.SheetFamily
import Mathlib.Topology.CompactOpen

/-!
# The parameters of a cap: turns of planes

A cap of a tangle of dimension `n + 1` stands over a horizontal plane, and its framing at the
centre is a path of planes from the normal plane of that plane to the base plane.  These paths,
which start at a plane through the last unit vector, are the parameters of caps.  A family of
tangles with a chosen horizontal point in each member reads one.  A path of frames from a
horizontal one to that of the last coordinates gives such a path of planes.

## Main definitions

* `TangleGeneral.Higher.CapTurn`: paths of planes from one through the vertical to the base plane.
* `TangleGeneral.Higher.capTurnSet`: the simplicial set of their families.
* `TangleGeneral.Higher.capTurnAt`: the turns at the horizontal points of a family of tangles.
* `TangleGeneral.Higher.readCapTurn`: the simplex of turns at chosen horizontal points.
* `TangleGeneral.Higher.CapFrames.plane`: the turn of a path of frames.

## Main results

* `TangleGeneral.Higher.memberFramingPath_mem_iff`: horizontal points and normal planes.
-/

open CategoryTheory Module HigherTangle HigherBord HigherCat
open TangleGeneral.Continuous (Plane PlanePath)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable (k n : ℕ)

/-- The vertical vector, the last unit vector in Euclidean coordinates. -/
def verticalVector : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
  euclidVectorL (k + (n + 1)) (lastUnit k n)

/-- **A cap turn**: a path of planes from one through the vertical to the base plane, that is a
horizontal plane with a path from its normal plane to the base plane. -/
abbrev CapTurn : Type :=
  {γ : PlanePath k (n + 1) //
    verticalVector k n ∈ (γ 0).toSubmodule ∧ γ 1 = baseGrass k (n + 1)}

/-- **The simplicial set of cap turns**: continuous families over extended simplices. -/
abbrev capTurnSet : SSet.{0} := ContinuousMap.yonedaPresheaf extSimplexTop (CapTurn k n)

/-- **A path of frames of a cap**: from a horizontal frame to that of the last coordinates. -/
abbrev CapFrames : Type :=
  {f : C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) //
    (∀ t, Function.Injective (f t)) ∧ (∀ v, f 0 v (Fin.last (k + n)) = 0) ∧
      f 1 = lastFrame k n}

variable {k n}

/-- The inner product with the vertical vector is the last coordinate. -/
theorem inner_verticalVector (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :
    inner ℝ v (verticalVector k n) = v (Sum.inr (Fin.last (k + n))) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
  refine (Finset.sum_eq_single (Fin.last (k + n) : Fin (k + (n + 1))) ?_ ?_).trans ?_
  · intro i _ hi
    simp [verticalVector, lastUnit, hi]
  · simp
  · simp [verticalVector, lastUnit]

/-- Orthogonal to a subspace is the vertical vector exactly when the subspace is horizontal. -/
theorem verticalVector_mem_orthogonal_iff
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))) :
    verticalVector k n ∈ Wᗮ ↔ ∀ v ∈ W, v (Sum.inr (Fin.last (k + n))) = 0 := by
  simp only [Submodule.mem_orthogonal, inner_verticalVector]

/-- The frame of the last coordinates gives the base plane. -/
theorem normalPlaneOf_lastFrame {L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hL : Function.Injective L) (h : L = lastFrame k n) :
    normalPlaneOf hL = baseGrass k (n + 1) := by
  have hs : (normalPlaneOf hL).toSubmodule = (baseGrass k (n + 1)).toSubmodule := by
    rw [toSubmodule_normalPlaneOf, toSubmodule_baseGrass,
      ← (basePlane 0 k (n + 1)).orthogonal_orthogonal]
    congr 1
    subst h
    refine le_antisymm ?_ fun v hv => ⟨timesPart k (n + 1) v, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact mem_orthogonal_basePlane.2 fun i => by simp [lastFrame]
    · have h' := mem_orthogonal_basePlane.1 hv
      ext (i | i)
      · exact i.elim0
      · induction i using Fin.addCases with
        | left i => simp [lastFrame, h' i]
        | right j => simp [lastFrame, timesPart]
  exact Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlaneOf hL).2.1
    (baseGrass k (n + 1)).2.1).2 hs)

/-- **The cap turn of a path of frames**: the planes orthogonal to the frames. -/
def CapFrames.plane : C(CapFrames k n, CapTurn k n) :=
  let P : C(CapFrames k n, PlanePath k (n + 1)) :=
    (⟨fun p => normalPlaneOf (p.1.2.1 p.2), continuous_normalPlaneOf
      ((continuous_subtype_val.comp continuous_fst).eval continuous_snd) fun p => p.1.2.1 p.2⟩ :
        C(CapFrames k n × I, Plane k (n + 1))).curry
  ⟨fun f => ⟨P f, by
      show verticalVector k n ∈ (normalPlaneOf (f.2.1 0)).toSubmodule
      rw [toSubmodule_normalPlaneOf, verticalVector_mem_orthogonal_iff]
      rintro _ ⟨v, rfl⟩
      exact f.2.2.1 v,
    normalPlaneOf_lastFrame (f.2.1 1) f.2.2.2⟩,
    P.continuous.subtype_mk _⟩

/-- The planes of the turn of a path of frames. -/
theorem CapFrames.plane_apply (f : CapFrames k n) (t : I) :
    (CapFrames.plane f).1 t = normalPlaneOf (f.2.1 t) :=
  rfl

variable {l : ℕ} {K : Fin (k + (n + 1)) → ℕ} (z : TangSimplex 0 k (n + 1) K l)

/-- The points of the members of a family of tangles, with their parameters. -/
abbrev MemberPoint : Type :=
  {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l // q.1 ∈ fibre z.M q.2}

/-- The points at which the members of a family of tangles have horizontal tangent spaces. -/
abbrev HorizontalPoint : Type :=
  {p : MemberPoint z //
    ∀ v ∈ tangentSpace (fibre z.M p.1.2) p.1.1, v (Sum.inr (Fin.last (k + n))) = 0}

/-- The framings of a family of tangles, as one homotopy of planes. -/
def memberFramingPath : C(MemberPoint z × I, Plane k (n + 1)) :=
  ⟨fun p => (z.framing p.1.1.2).toFun ⟨p.1.1.1, p.1.2⟩ p.2, z.continuous_framing⟩

/-- It ends at the base plane. -/
theorem memberFramingPath_one (p : MemberPoint z) :
    memberFramingPath z (p, 1) = baseGrass k (n + 1) :=
  Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (memberFramingPath z (p, 1)).2.1
    (baseGrass k (n + 1)).2.1).2
      (((z.framing p.1.2).map_one ⟨p.1.1, p.2⟩).trans toSubmodule_baseGrass.symm))

/-- **A point is horizontal exactly when its normal plane passes through the vertical.** -/
theorem memberFramingPath_mem_iff (p : MemberPoint z) :
    verticalVector k n ∈ (memberFramingPath z (p, 0)).toSubmodule ↔
      ∀ v ∈ tangentSpace (fibre z.M p.1.2) p.1.1, v (Sum.inr (Fin.last (k + n))) = 0 := by
  rw [show (memberFramingPath z (p, 0)).toSubmodule = (tangentSpace (fibre z.M p.1.2) p.1.1)ᗮ from
    (z.framing p.1.2).map_zero_eq ⟨p.1.1, p.2⟩]
  exact verticalVector_mem_orthogonal_iff _

/-- **The turns at the horizontal points**, continuous in the point and the parameter. -/
def capTurnAt : C(HorizontalPoint z, CapTurn k n) :=
  let P : C(HorizontalPoint z, PlanePath k (n + 1)) :=
    ((memberFramingPath z).comp ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(HorizontalPoint z, MemberPoint z)).prodMap (ContinuousMap.id I))).curry
  ⟨fun p => ⟨P p, (memberFramingPath_mem_iff z p.1).2 p.2, memberFramingPath_one z p.1⟩,
    P.continuous.subtype_mk _⟩

/-- The planes of the turn at a horizontal point are those of the framing. -/
theorem capTurnAt_apply (p : HorizontalPoint z) (t : I) :
    (capTurnAt z p).1 t = memberFramingPath z (p.1, t) :=
  rfl

/-- **The simplex of turns at chosen horizontal points.** -/
def readCapTurn (p : C(ExtSimplex l, HorizontalPoint z)) :
    (capTurnSet k n).obj (Opposite.op (SimplexCategory.mk l)) :=
  show C(ExtSimplex l, CapTurn k n) from (capTurnAt z).comp p

end TangleGeneral.Higher
