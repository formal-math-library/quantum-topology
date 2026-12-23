import Canon.Topology.Homotopy.PathClass
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for the homotopy class of a path

The class `Path.homotopyClass f` is compared with Mathlib's quotient of the paths by path
homotopy, and membership is expressed by a map of the square.  The classes are the classes of an
equivalence relation: each path lies in its own class, and two classes are equal or disjoint.
A reparametrisation of a path lies in its class.  In a convex set a class consists of all the
paths with the given end points; on the circle, the loop that runs once around is not in the
class of the constant loop.
-/

namespace Path

open unitInterval

variable {X : Type*} [TopologicalSpace X] {x y z : X}

/-- A path lies in its own homotopy class. -/
theorem mem_homotopyClass_self (f : Path x y) : f ∈ homotopyClass f :=
  Path.Homotopic.refl f

/-- Membership in a homotopy class is symmetric. -/
theorem mem_homotopyClass_comm {f g : Path x y} : g ∈ homotopyClass f ↔ f ∈ homotopyClass g :=
  ⟨fun h => Path.Homotopic.symm h, fun h => Path.Homotopic.symm h⟩

/-- A path `g` lies in the class of `f` exactly when there is a continuous map `H` of the square
with `H (0, s) = f s`, `H (1, s) = g s`, `H (t, 0) = x` and `H (t, 1) = y`: a deformation of `f`
into `g` through paths from `x` to `y`. -/
theorem mem_homotopyClass_iff_exists_square {f g : Path x y} :
    g ∈ homotopyClass f ↔ ∃ H : C(I × I, X), (∀ s, H (0, s) = f s) ∧ (∀ s, H (1, s) = g s) ∧
      ∀ t, H (t, 0) = x ∧ H (t, 1) = y := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.toContinuousMap, fun s => F.apply_zero s, fun s => F.apply_one s,
      fun t => ⟨F.source t, F.target t⟩⟩
  · rintro ⟨H, h0, h1, hH⟩
    exact ⟨{ toContinuousMap := H
             map_zero_left := h0
             map_one_left := h1
             prop' := fun t s hs => by
               rcases hs with rfl | rfl
               · exact (hH t).1.trans f.source.symm
               · exact (hH t).2.trans f.target.symm }⟩

/-- Two paths have the same homotopy class exactly when they are path homotopic. -/
theorem homotopyClass_eq_iff {f g : Path x y} :
    homotopyClass f = homotopyClass g ↔ f.Homotopic g := by
  constructor
  · intro h
    have hg : g ∈ homotopyClass f := h ▸ mem_homotopyClass_self g
    exact hg
  · intro h
    ext k
    exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩

/-- Two homotopy classes are equal or disjoint. -/
theorem homotopyClass_eq_or_disjoint (f g : Path x y) :
    homotopyClass f = homotopyClass g ∨ Disjoint (homotopyClass f) (homotopyClass g) := by
  by_cases h : f.Homotopic g
  · exact Or.inl (homotopyClass_eq_iff.2 h)
  · refine Or.inr (Set.disjoint_left.2 fun k hf hg => h ?_)
    exact Path.Homotopic.trans hf (Path.Homotopic.symm hg)

/-- The homotopy class of `f` is the set of the paths with the image of `f` in Mathlib's
quotient of the paths by path homotopy. -/
theorem homotopyClass_eq_preimage (f : Path x y) :
    homotopyClass f = Path.Homotopic.Quotient.mk ⁻¹' {Path.Homotopic.Quotient.mk f} := by
  ext g
  exact ⟨fun h => Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm h),
    fun h => Path.Homotopic.symm (Path.Homotopic.Quotient.eq.1 h)⟩

/-- Two paths have the same homotopy class exactly when they have the same image in Mathlib's
quotient. -/
theorem homotopyClass_eq_iff_mk_eq {f g : Path x y} :
    homotopyClass f = homotopyClass g ↔
      Path.Homotopic.Quotient.mk f = Path.Homotopic.Quotient.mk g :=
  homotopyClass_eq_iff.trans Path.Homotopic.Quotient.eq.symm

/-- A reparametrisation of a path lies in its homotopy class. -/
theorem reparam_mem_homotopyClass (f : Path x y) (φ : I → I) (hφ : Continuous φ)
    (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1) : f.reparam φ hφ hφ₀ hφ₁ ∈ homotopyClass f :=
  ⟨Path.Homotopy.reparam f φ hφ hφ₀ hφ₁⟩

/-- The class of a concatenation contains the concatenations of the paths of the two classes. -/
theorem trans_mem_homotopyClass {f f' : Path x y} {g g' : Path y z} (hf : f' ∈ homotopyClass f)
    (hg : g' ∈ homotopyClass g) : f'.trans g' ∈ homotopyClass (f.trans g) :=
  Path.Homotopic.hcomp hf hg

/-- The constant path lies in the class of a path followed by its reverse. -/
theorem refl_mem_homotopyClass_trans_symm (f : Path x y) :
    Path.refl x ∈ homotopyClass (f.trans f.symm) :=
  ⟨(Path.Homotopy.reflTransSymm f).symm⟩

/-- In a simply connected space, the homotopy class of a path consists of all the paths with the
same end points. -/
theorem homotopyClass_eq_univ_of_simplyConnectedSpace [SimplyConnectedSpace X] (f : Path x y) :
    homotopyClass f = Set.univ :=
  Set.eq_univ_of_forall fun g => SimplyConnectedSpace.paths_homotopic f g

/-- In a convex subset of a real normed space, the homotopy class of a path consists of all the
paths with the same end points. -/
theorem homotopyClass_eq_univ_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {a b : s} (f : Path a b) : homotopyClass f = Set.univ := by
  have := hs.contractibleSpace ⟨a, a.2⟩
  exact homotopyClass_eq_univ_of_simplyConnectedSpace f

/-- On the circle, the loop that runs `k` times around lies in the class of the loop that runs
`l` times around only if `k = l`. -/
theorem circle_loop_mem_homotopyClass_iff (a : ℝ) (k l : ℤ) :
    Circle.loop a k ∈ homotopyClass (Circle.loop a l) ↔ k = l := by
  constructor
  · intro h
    have h1 := Circle.fundamentalGroupEquiv_loop a k
    have h2 := Circle.fundamentalGroupEquiv_loop a l
    rw [Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm h), h2] at h1
    exact (Multiplicative.ofAdd.injective h1).symm
  · rintro rfl
    exact mem_homotopyClass_self _

/-- On the circle, the loop that runs once around is not in the class of the constant loop. -/
theorem circle_loop_one_notMem_homotopyClass_refl (a : ℝ) :
    Circle.loop a 1 ∉ homotopyClass (Path.refl (Circle.exp a)) := by
  intro h
  have h0 : Circle.loop a 0 ∈ homotopyClass (Path.refl (Circle.exp a)) := by
    have : Circle.loop a 0 = Path.refl (Circle.exp a) := by
      ext t
      simp [Circle.loop]
    rw [this]
    exact mem_homotopyClass_self _
  have h1 : Circle.loop a 1 ∈ homotopyClass (Circle.loop a 0) :=
    Path.Homotopic.trans (Path.Homotopic.symm h0) h
  exact one_ne_zero ((circle_loop_mem_homotopyClass_iff a 1 0).1 h1)

end Path
