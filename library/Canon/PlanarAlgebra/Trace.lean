/-
The loop parameters and the normalised trace of a planar algebra, after V. F. R. Jones,
Planar algebras I, section 1.
-/
import Canon.PlanarAlgebra.Basic

/-!
# The trace of a planar algebra

A planar algebra has two scalar parameters, the values of the partition function on the two
closed loops.  Closing all the strings of a tangle gives a closed network, and the partition
function of this closure, divided by the right power of the loop parameter, is a normalised
trace on each level of a spherical planar algebra.

## Main definitions

* `PlanarAlgebraB.Presentation.loopParameter`: the value of a closed loop.
* `PlanarAlgebraB.Presentation.trace`: the normalised trace on each level.

## Main results

* `PlanarAlgebraB.Presentation.trace_toFun`: the trace of the image of a combination of tangles
  is computed from that combination.
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

theorem Slice.shift_zero (g : Slice L) : g.shift 0 = g := by
  rcases g with ⟨i, t⟩
  show (0 + i, t) = (i, t)
  rw [Nat.zero_add]

/-- Closing the last string around the right is the action of an annular tangle. -/
theorem TangleB.exists_act_eq_closeRight (k : ℕ) :
    ∃ A : AnnularTangle L (k + 1) k, ∀ T : TangleB L false (k + 1) (k + 1), A.act T = T.closeRight := by
  have hv : Valid (L := Holed L) false k
      [Slice.cap k, (0, Sum.inr ⟨k + 1, none⟩), Slice.cup k] k ∧
      holes (L := L) [Slice.cap k, (0, Sum.inr ⟨k + 1, none⟩), Slice.cup k] = [k + 1] := by
    refine ⟨⟨Nat.le_refl k, ⟨?_, rfl⟩, ?_, ?_⟩, rfl⟩
    · show 0 + (k + 1) ≤ k - 0 + 2
      omega
    · show k + 2 ≤ k - 0 + 2 - (k + 1) + (k + 1)
      omega
    · show k - 0 + 2 - (k + 1) + (k + 1) - 2 + 0 = k
      omega
  refine ⟨AnnularTangle.ofWord _ hv, ?_⟩
  rintro ⟨t, ht⟩
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show fill t [Slice.cap k, (0, Sum.inr ⟨k + 1, none⟩), Slice.cup k] = Slice.cap k :: (t ++ [Slice.cup k])
  have e : t.map (Slice.shift 0) = t := by
    rw [List.map_congr_left (fun g _ => Slice.shift_zero g), List.map_id']
  simp [fill, Slice.fill, e, Slice.cap, Slice.cup]

variable {K : Type w} {P : ℕ → Type v}

section CommRing

variable [CommRing K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The kernel of a presentation is stable under closing all strings. -/
theorem Presentation.toFun_mapDomain_closure_eq_zero (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) (h : Φ.toFun k y = 0) :
    Φ.toFun 0 (MonoidAlgebra.mapDomain (TangleB.closure k) y) = 0 := by
  induction k with
  | zero =>
    have e : (TangleB.closure 0 : TangleB L false 0 0 → TangleB L false 0 0) = id := rfl
    have e' : MonoidAlgebra.mapDomain (id : TangleB L false 0 0 → TangleB L false 0 0) y = y := by
      ext; simp
    rw [e, e']
    exact h
  | succ k ih =>
    obtain ⟨A, hA⟩ := TangleB.exists_act_eq_closeRight (L := L) k
    have e : (TangleB.closure (k + 1) : TangleB L false (k + 1) (k + 1) → TangleB L false 0 0) =
        TangleB.closure k ∘ A.act := funext fun T => by
      show TangleB.closure k T.closeRight = TangleB.closure k (A.act T)
      rw [hA]
    have e' : MonoidAlgebra.mapDomain (TangleB.closure k ∘ A.act) y =
        MonoidAlgebra.mapDomain (TangleB.closure k) (MonoidAlgebra.mapDomain A.act y) := by
      ext; simp [Finsupp.mapDomain_comp]
    rw [e, e']
    exact ih _ (Φ.annular _ _ A y h)

/-- The partition function on closed networks with unshaded outer region depends only on the
image of the combination of networks. -/
theorem Presentation.partitionFunction_false_congr (Φ : Presentation K L P incl)
    {x x' : MonoidAlgebra K (TangleB L false 0 0)} (h : Φ.toFun 0 x = Φ.toFun 0 x') :
    Φ.partitionFunction false x = Φ.partitionFunction false x' := by
  classical
  have key : ∀ a b : P 0, a = b →
      (if h : ∃! c : K, algebraMap K (P 0) c = a then h.exists.choose else 0) =
        if h : ∃! c : K, algebraMap K (P 0) c = b then h.exists.choose else 0 := by
    rintro a b rfl
    rfl
  exact key _ _ h

/-- The loop parameter of a presentation: the value of the partition function on a closed loop
whose outer region is shaded iff `s`.

See more: jones-planar-algebras-i p.22
Convention: the two values of `s` give the two scalar parameters of the source, which agree for a spherical planar algebra. -/
noncomputable def Presentation.loopParameter (Φ : Presentation K L P incl) (s : Bool) : K :=
  Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L s 1 1)))

end CommRing

section Field

variable [Field K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The normalised trace of a presentation on `P k`: the partition function of the closure of
a combination of tangles presenting the element, all strings being closed around the right,
divided by the `k`-th power of the loop parameter.

See more: jones-planar-algebras-i p.24
Convention: a zero loop parameter, which no planar algebra has, is given the inverse zero; the value does not depend on the combination of tangles chosen to present the element; right closures and the loop with unshaded outer region are used, the left ones agreeing on spherical planar algebras. -/
noncomputable def Presentation.trace (Φ : Presentation K L P incl) (k : ℕ) (x : P k) : K :=
  (Φ.loopParameter false)⁻¹ ^ k *
    Φ.partitionFunction false
      (MonoidAlgebra.mapDomain (TangleB.closure k) (Function.surjInv (Φ.surjective k) x))

/-- The normalised trace of the image of a combination of tangles is computed from that
combination: the choice in `trace` is harmless. -/
theorem Presentation.trace_toFun (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) :
    Φ.trace k (Φ.toFun k y) = (Φ.loopParameter false)⁻¹ ^ k *
      Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closure k) y) := by
  unfold Presentation.trace
  congr 1
  apply Presentation.partitionFunction_false_congr
  set y' := Function.surjInv (Φ.surjective k) (Φ.toFun k y) with hy'
  have h1 : Φ.toFun k y' = Φ.toFun k y := Function.surjInv_eq (Φ.surjective k) _
  have h2 : Φ.toFun k (y' - y) = 0 := by rw [map_sub, h1, sub_self]
  have h3 := Presentation.toFun_mapDomain_closure_eq_zero Φ k _ h2
  have h4 : MonoidAlgebra.mapDomain (TangleB.closure k) y' =
      MonoidAlgebra.mapDomain (TangleB.closure k) (y' - y) +
        MonoidAlgebra.mapDomain (TangleB.closure k) y := by
    rw [← MonoidAlgebra.mapDomain_add, sub_add_cancel]
  rw [h4, map_add, h3, zero_add]

end Field

end PlanarAlgebraB
