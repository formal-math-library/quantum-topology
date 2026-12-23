import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Mathlib.Analysis.Complex.Basic

/-!
# The superspace of supercohomology in degree four

Extended supercohomology is the cohomology theory of a spectrum with homotopy groups `ℂˣ`, `ℤ/2`
and `ℤ/2` in the degrees `0`, `-1` and `-2`, on which `Bℤ/2` acts by fermion parity `(-1)^f`.  The
space of this spectrum in degree four is a superspace `Σ⁴SH`.  It is given here by the cocycles of
Wang and Gu.  A cocycle has three layers: the Majorana layer `n₂`, the fermion layer `n₃` and the
phases `ν₄`, cochains of the degrees two, three and four with

* `dn₂ = 0`,
* `dn₃ = t ∪ n₂ + n₂ ∪ n₂`,
* `dν₄ = (-1) ^ (t ∪ n₃ + n₃ ∪₁ n₃ + n₃ ∪₂ dn₃)`, up to fourth roots of unity that depend on `t`
  and `dn₃` alone,

where the 2-cocycle `t` is the twist by fermion parity.  These cocycles form a space over `B²ℤ/2`,
and `Σ⁴SH` is its homotopy fibre: its simplices are cocycles with a trivialisation of the twist.

## Main definitions

* `StatementNotions.Supercocycle A ι`: the twisted cocycles on the simplex with vertices `ι`, with
  phases in the group `A`.
* `StatementNotions.Supersimplex ι`: the simplices of `Σ⁴SH` with vertices `ι`.
* `StatementNotions.supercohomologySpace`: the superspace `Σ⁴SH`.
-/

open CategoryTheory Simplicial Opposite HigherFusion

namespace StatementNotions

namespace Supercocycle

variable {ι : Type}

/-- Steenrod's product `n ∪₁ n` of a cochain `n` of degree three with itself. -/
def cupOneSelf (n : ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) : ZMod 2 :=
  n a d e f * n a b c d + n a b e f * n b c d e + n a b c f * n c d e f

/-- Steenrod's product `n ∪₂ q` of cochains of the degrees three and four. -/
def cupTwo (n : ι → ι → ι → ι → ZMod 2) (q : ι → ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) :
    ZMod 2 :=
  n a b c d * q a b d e f + n a c d e * q a b c e f + n a d e f * q a b c d f +
    (n a b c d + n a b d e + n a b e f) * q b c d e f

/-- The twist that a cochain `γ` of degree one trivialises: the coboundary of `γ`. -/
def twist (γ : ι → ι → ZMod 2) (a b c : ι) : ZMod 2 :=
  γ b c + γ a c + γ a b

/-- The twist is a cocycle. -/
theorem twist_closed (γ : ι → ι → ZMod 2) (a b c d : ι) :
    twist γ b c d + twist γ a c d + twist γ a b d + twist γ a b c = 0 := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  simp only [twist]
  linear_combination h2 (γ a b) + h2 (γ a c) + h2 (γ a d) + h2 (γ b c) + h2 (γ b d) + h2 (γ c d)

variable (t n₂ : ι → ι → ι → ZMod 2) (n₃ : ι → ι → ι → ι → ZMod 2)

/-- The coboundary `t ∪ n₂ + n₂ ∪ n₂` of the fermion layer. -/
def fermionCoboundary (a b c d e : ι) : ZMod 2 :=
  (t a b c + n₂ a b c) * n₂ c d e

/-- The imaginary unit, as a unit. -/
noncomputable def imaginaryUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The coboundary `O₅[n₃]` of the phases, a function of the twist `t`, the fermion layer `n₃` and
its coboundary `q`.  The exponents are taken modulo two. -/
noncomputable def phaseCoboundary (q : ι → ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) : ℂˣ :=
  (-1) ^ (t a b c * n₃ c d e f + cupOneSelf n₃ a b c d e f + cupTwo n₃ q a b c d e f +
      t a b d * q b c d e f).val *
    (-1) ^ (q a c d e f * q a b c d f +
      t a c d * (q a b c e f + q a b c d f + q a b c d e)).val *
    imaginaryUnit ^ (q a b c e f * q a b c d e).val *
    (-imaginaryUnit) ^ ((q b c d e f + q a c d e f + q a b d e f) * q a b c d f).val

end Supercocycle

/-- A twisted supercohomology cocycle of degree four on the simplex with vertices `ι`.  It consists
of the twist `ω₂`, the Majorana layer `n₂`, the fermion layer `n₃` and the phases `ν₄`, which lie in
a group `A` of nonzero complex numbers.  The cochains are functions of all tuples of vertices.

See more: Wang and Gu, Construction and classification of symmetry-protected topological phases in interacting fermion systems, Phys. Rev. X 10 (2020), 031055
Convention: the layer `n₁` of p+ip superconductors is left out; the phases lie in any group `A` of nonzero complex numbers, which is the unit circle in the source; no symmetry reverses time; the exponents of i and -i in `O₅[n₃]` are taken modulo two, as in the source, since the unreduced sums give no cocycle. -/
@[ext]
structure Supercocycle (A : Subgroup ℂˣ) (ι : Type) where
  /-- The twist `ω₂`. -/
  twistCocycle : ι → ι → ι → ZMod 2
  /-- The Majorana layer `n₂`. -/
  majorana : ι → ι → ι → ZMod 2
  /-- The fermion layer `n₃`. -/
  fermion : ι → ι → ι → ι → ZMod 2
  /-- The phases `ν₄`. -/
  phase : ι → ι → ι → ι → ι → ℂˣ
  /-- The phases lie in `A`. -/
  phase_mem (a b c d e : ι) : phase a b c d e ∈ A := by simp
  /-- The twist is a cocycle. -/
  twist_coboundary (a b c d : ι) :
    twistCocycle b c d + twistCocycle a c d + twistCocycle a b d + twistCocycle a b c = 0
  /-- The Majorana layer is a cocycle. -/
  majorana_coboundary (a b c d : ι) :
    majorana b c d + majorana a c d + majorana a b d + majorana a b c = 0
  /-- The coboundary of the fermion layer. -/
  fermion_coboundary (a b c d e : ι) :
    fermion b c d e + fermion a c d e + fermion a b d e + fermion a b c e + fermion a b c d =
      Supercocycle.fermionCoboundary twistCocycle majorana a b c d e
  /-- The coboundary of the phases. -/
  phase_coboundary (a b c d e f : ι) :
    phase b c d e f / phase a c d e f * phase a b d e f / phase a b c e f * phase a b c d f /
        phase a b c d e =
      Supercocycle.phaseCoboundary twistCocycle fermion
        (Supercocycle.fermionCoboundary twistCocycle majorana) a b c d e f

open Supercocycle

/-- A simplex of the superspace `Σ⁴SH` with vertices `ι`: a supercohomology cocycle, whose phases
are any nonzero complex numbers, together with a trivialisation of its twist. -/
structure Supersimplex (ι : Type) extends Supercocycle ⊤ ι where
  /-- The trivialisation of the twist. -/
  parity : ι → ι → ZMod 2
  /-- The twist is the coboundary of the trivialisation. -/
  twistCocycle_eq : twistCocycle = twist parity

namespace Supersimplex

variable {ι κ : Type}

@[ext]
theorem ext {x y : Supersimplex ι} (h : x.parity = y.parity) (h₂ : x.majorana = y.majorana)
    (h₃ : x.fermion = y.fermion) (h₄ : x.phase = y.phase) : x = y := by
  obtain ⟨x, p, hx⟩ := x
  obtain ⟨y, q, hy⟩ := y
  obtain rfl : p = q := h
  obtain rfl : x = y := Supercocycle.ext (hx.trans hy.symm) h₂ h₃ h₄
  rfl

/-- The coboundary of the fermion layer. -/
theorem coboundary_fermion (x : Supersimplex ι) (a b c d e : ι) :
    x.fermion b c d e + x.fermion a c d e + x.fermion a b d e + x.fermion a b c e +
      x.fermion a b c d = fermionCoboundary (twist x.parity) x.majorana a b c d e := by
  rw [← x.twistCocycle_eq]
  exact x.fermion_coboundary a b c d e

/-- The coboundary of the phases. -/
theorem coboundary_phase (x : Supersimplex ι) (a b c d e f : ι) :
    x.phase b c d e f / x.phase a c d e f * x.phase a b d e f / x.phase a b c e f *
        x.phase a b c d f / x.phase a b c d e =
      phaseCoboundary (twist x.parity) x.fermion
        (fermionCoboundary (twist x.parity) x.majorana) a b c d e f := by
  rw [← x.twistCocycle_eq]
  exact x.phase_coboundary a b c d e f

/-- The pullback of a cocycle along a map of vertices. -/
def pullback (φ : κ → ι) (x : Supersimplex ι) : Supersimplex κ where
  twistCocycle a b c := x.twistCocycle (φ a) (φ b) (φ c)
  majorana a b c := x.majorana (φ a) (φ b) (φ c)
  fermion a b c d := x.fermion (φ a) (φ b) (φ c) (φ d)
  phase a b c d e := x.phase (φ a) (φ b) (φ c) (φ d) (φ e)
  phase_mem _ _ _ _ _ := x.phase_mem _ _ _ _ _
  twist_coboundary _ _ _ _ := x.twist_coboundary _ _ _ _
  majorana_coboundary _ _ _ _ := x.majorana_coboundary _ _ _ _
  fermion_coboundary _ _ _ _ _ := x.fermion_coboundary _ _ _ _ _
  phase_coboundary _ _ _ _ _ _ := x.phase_coboundary _ _ _ _ _ _
  parity a b := x.parity (φ a) (φ b)
  twistCocycle_eq := by
    rw [x.twistCocycle_eq]
    rfl

/-- A coboundary has no coboundary. -/
theorem twist_add (γ : ι → ι → ZMod 2) (p : ι → ZMod 2) :
    twist (fun a b => γ a b + (p a + p b)) = twist γ := by
  funext a b c
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  simp only [twist]
  linear_combination h2 (p a) + h2 (p b) + h2 (p c)

/-- Fermion parity acts on a cocycle through a function `p` of the vertices with values in `ℤ/2`,
by translating the trivialisation of the twist by the coboundary of `p`. -/
def translate (p : ι → ZMod 2) (x : Supersimplex ι) : Supersimplex ι :=
  { x with
    parity := fun a b => x.parity a b + (p a + p b)
    twistCocycle_eq := x.twistCocycle_eq.trans (twist_add _ _).symm }

/-- The value of a string of elements of `ℤ/2` on the edge from the first vertex to a given one. -/
def potential {n : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj n) (i : Fin (n.unop.len + 1)) : ZMod 2 :=
  (@id Parity.{0} (z.map (homOfLE (Fin.zero_le i)))).down.toAdd

theorem potential_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (z : BZTwo.{0}.X.obj m)
    (i : Fin (n.unop.len + 1)) :
    potential (BZTwo.{0}.X.map θ z) i =
      potential z (θ.unop.toOrderHom i) - potential z (θ.unop.toOrderHom 0) := by
  have h : z.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom i))) =
      z.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫
        z.map (homOfLE (θ.unop.toOrderHom.monotone (Fin.zero_le i))) := by
    rw [← z.map_comp]
    rfl
  have h' := congrArg (fun w : Parity.{0} => w.down.toAdd) h
  exact eq_sub_of_add_eq h'.symm

theorem translate_potential_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (z : BZTwo.{0}.X.obj m)
    (x : Supersimplex (Fin (n.unop.len + 1))) : translate (potential (BZTwo.{0}.X.map θ z)) x =
      translate (fun i => potential z (θ.unop.toOrderHom i)) x := by
  have h (u v w : ZMod 2) : u - w + (v - w) = u + v := by
    revert u v w
    decide
  simp only [translate, potential_map, h]

theorem translate_zero (x : Supersimplex ι) : translate (fun _ => 0) x = x := by
  simp only [translate, add_zero]

theorem translate_add (p q : ι → ZMod 2) (x : Supersimplex ι) :
    translate (fun i => p i + q i) x = translate p (translate q x) := by
  simp only [translate, add_assoc, add_comm, add_left_comm]

end Supersimplex

open Supersimplex

/-- The superspace `Σ⁴SH` of supercohomology in degree four.  It is equivalent to the component of
`sVect` in the Witt superspace `HigherFusion.witt`, by which the first source defines it:
`areEquivalent_supercohomologySpace_wittCover`.

Its `n`-simplices are the twisted supercohomology cocycles of degree four on the `n`-simplex with a
trivialisation of the twist, and fermion parity `Bℤ/2` translates the trivialisation.  This is the
explicit form that the source names beside its definition, the extended supercohomology of Wang and
Gu.  Proved are also
* the groups that the source lists: `exists_extension_circle`, `exists_homotopy_two`,
  `exists_homotopy_three`, `exists_homotopy_four`;
* what it deduces on p. 59: `classifiesFermionicFusion`;
* the maps from the point, which are the Witt classes of the `C` with `C ⊠ sVect` in the component:
  `nonempty_addEquiv_wittClassesOverSVect`.

See more: dhjnppry-classification-fusion-2 p.46
See more: johnson-freyd-classification-topological-orders p.23
See more: johnson-freyd-classification-topological-orders p.26
Convention: the explicit form of the superspace, which the passage names beside the definition: cocycles of extended supercohomology, twisted by a class in degree two of `B²ℤ/2`. It is equivalent to the connective cover of the definition: `areEquivalent_supercohomologySpace_wittCover`. -/
def supercohomologySpace : Superspace.{0} where
  X :=
    { obj n := Supersimplex (Fin (n.unop.len + 1))
      map θ := ↾(pullback θ.unop.toOrderHom) }
  mod :=
    { smul :=
        { app := fun n => ↾fun x => translate (potential x.1) x.2
          naturality := fun m n θ => by
            ext ⟨z, x⟩ : 3
            exact translate_potential_map θ z (pullback θ.unop.toOrderHom x) }
      one_smul := by
        ext n x : 4
        exact translate_zero x.2
      mul_smul := by
        ext n x : 4
        exact translate_add (potential x.1.1) (potential x.1.2) x.2 }

end StatementNotions
