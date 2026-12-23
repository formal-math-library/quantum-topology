/-
The modules of Vassiliev invariants of bounded order of string links.
-/
import Canon.Tangle.FiniteType

/-!
# The modules `V_n` of finite type invariants of string links

An invariant of string links on `k` strings is a function on the set of string links up to
isotopy with fixed end points. The invariants with values in a commutative ring form a module
under the pointwise operations, and those of finite type of order at most `n` form a submodule
`V_n` of it; the submodules `V_n` increase with `n`.

Main declaration: `TangleB.vassilievStringLinkInvariants`.
-/

namespace TangleB

variable {k : ℕ}

/-- The string links on `k` strings over the points `p`, in the box of height `1`. -/
def UnitStringLink (p : Fin k → ℝ) : Type :=
  {L : TangleB k 0 // L.IsStringLink p ∧ L.height = 1}

/-- The set of the string links on `k` strings over the points `p`, in the box of height `1`,
up to equivalence: string links that are isotopic with fixed end points have the same class. -/
def StringLinkClass (p : Fin k → ℝ) : Type :=
  Quot fun L L' : UnitStringLink p => L.1.FixedEndIsotopic L'.1

namespace StringLinkClass

variable {p : Fin k → ℝ}

/-- The class of a string link over the points `p` in the box of height `1`. -/
def mk (L : TangleB k 0) (hL : L.IsStringLink p) (hh : L.height = 1) : StringLinkClass p :=
  Quot.mk _ ⟨L, hL, hh⟩

open Classical in
/-- A function `f` on the classes of string links, read as a function on all tangles with `k`
arcs and no closed component: on a string link over `p` of height `1` it takes the value of `f`
at its class, and on every other tangle the value zero. -/
noncomputable def toTangleFunction {A : Type*} [Zero A] (f : StringLinkClass p → A)
    (L : TangleB k 0) : A :=
  if h : L.IsStringLink p ∧ L.height = 1 then f (Quot.mk _ ⟨L, h⟩) else 0

theorem toTangleFunction_zero {A : Type*} [Zero A] :
    toTangleFunction (0 : StringLinkClass p → A) = 0 := by
  funext L
  unfold toTangleFunction
  split_ifs <;> rfl

theorem toTangleFunction_add {A : Type*} [AddZeroClass A] (f g : StringLinkClass p → A) :
    toTangleFunction (f + g) = toTangleFunction f + toTangleFunction g := by
  funext L
  simp only [toTangleFunction, Pi.add_apply]
  split_ifs
  · rfl
  · rw [add_zero]

theorem toTangleFunction_smul {R A : Type*} [Zero A] [SMulZeroClass R A] (c : R)
    (f : StringLinkClass p → A) : toTangleFunction (c • f) = c • toTangleFunction f := by
  funext L
  simp only [toTangleFunction, Pi.smul_apply]
  split_ifs
  · rfl
  · rw [smul_zero]

end StringLinkClass

/-- The module `V_n` of the Vassiliev invariants of order at most `n`, with values in the
commutative ring `R`, of the string links on `k` strings: a submodule of the module, under
pointwise addition and multiplication by scalars, of all `R`-valued functions on the set
`TangleB.StringLinkClass p` of the string links over the points `p` in the box of height `1`
taken up to isotopy with fixed end points. Such a function is an invariant of string links, and
it lies in `V_n` when it is of finite type of order at most `n`: read as a function on string
links, it is a Vassiliev invariant of order at most `n` (`TangleB.IsVassilievStringLinkInvariant`),
so that its extension to singular string links by the Vassiliev skein relation vanishes on those
with more than `n` double points.

See more: ohtsuki-problems-invariants p.36
Convention: the strings end over given points `p` in the box of width and height `1`; values in any commutative ring, the source's case being `ℚ`; any `k`: without strings `V_n` is everything, and if the `p i` are not distinct points of the open unit interval there is no string link. -/
def vassilievStringLinkInvariants (R : Type*) [CommRing R] (p : Fin k → ℝ) (n : ℕ) :
    Submodule R (StringLinkClass p → R) where
  carrier := {f | IsVassilievStringLinkInvariant p 1 n (StringLinkClass.toTangleFunction f)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, StringLinkClass.toTangleFunction_zero]
    exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    rw [Set.mem_ofPred_eq, StringLinkClass.toTangleFunction_add]
    refine ⟨fun L L' hL hL' hh hiso => ?_, fun j K T hj hK hT => ?_⟩
    · simp only [Pi.add_apply, hf L L' hL hL' hh hiso, hg L L' hL hL' hh hiso]
    · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hf' j K T hj hK hT,
        hg' j K T hj hK hT, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    rw [Set.mem_ofPred_eq, StringLinkClass.toTangleFunction_smul]
    refine ⟨fun L L' hL hL' hh hiso => ?_, fun j K T hj hK hT => ?_⟩
    · simp only [Pi.smul_apply, hf L L' hL hL' hh hiso]
    · simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, hf' j K T hj hK hT,
        smul_zero]

end TangleB
