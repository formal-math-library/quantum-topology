import Canon.Skein.WRT.HilbertSchmidt
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Ring.Real

noncomputable section

open CategoryTheory

namespace NoncompactBaseWitness

/-- The flat pair over the real line whose transport along every path is the identity. -/
abbrev trivialPair : Skein.FlatSU2Bundle ℝ := (Functor.const _).obj (SingleObj.star _)

/-- The point of `M(ℝ)` given by the trivial pair. -/
def trivialPoint : Skein.FlatSU2Moduli ℝ := Quotient.mk _ trivialPair

/-- The source's assumption fails at the real line: it is not compact, so it is not an oriented
compact surface with boundary. -/
theorem real_not_compactSpace : ¬ CompactSpace ℝ :=
  not_compactSpace_iff.2 inferInstance

/-- The chosen homotopy class of paths from `0` to a point of the real line. -/
def fromZero (x : FundamentalGroupoid ℝ) : FundamentalGroupoid.mk (0 : ℝ) ⟶ x :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _))

/-- The moduli space over the real line is a single point: any two flat pairs over `ℝ` are
isomorphic, the isomorphism at `x` being transport back to `0` in one and forth in the other. The
witness space is not empty, but its moduli space is as small as it can be: a base with nontrivial
moduli would
need its fundamental group. -/
theorem flatSU2Moduli_real_eq (a b : Skein.FlatSU2Moduli ℝ) : a = b := by
  induction a using Quotient.inductionOn with
  | h E =>
  induction b using Quotient.inductionOn with
  | h F =>
  refine Quotient.sound ⟨NatIso.ofComponents
    (fun x => asIso (inv (E.map (fromZero x)) ≫ F.map (fromZero x))) ?_⟩
  intro x y p
  have h : fromZero y = fromZero x ≫ p :=
    @Subsingleton.elim (Path.Homotopic.Quotient (0 : ℝ) y.as) _ _ _
  simp [h]

/-- Every point of `M(ℝ)` is the class of the trivial pair. -/
theorem eq_trivialPoint (a : Skein.FlatSU2Moduli ℝ) : a = trivialPoint :=
  flatSU2Moduli_real_eq a trivialPoint

end NoncompactBaseWitness
