/-
The central elements of the Chekhov–Fock algebras on a Farey set attached to the punctures.
-/
import Canon.QuantumTeichmuller.InnerChekhovFock

/-!
# Central elements attached to the cusps

On a Farey set a puncture of the surface is an orbit of cusps.  An edge of an ideal triangulation
has two ends; each lift of the edge runs into two cusps, and counting those in the orbit of a
given cusp gives the number of ends of the edge at the puncture.  The Weyl ordered monomial with
these exponents is the element attached to the puncture, and the one with all exponents `1` the
element attached to the surface.

## Main definitions

* `FareySet.IdealTriangulation.cuspEndCount T c i`: the number of ends of the edge `i` at the
  puncture under the cusp `c`.
* `FareySet.IdealTriangulation.cuspElement κ T c`: the element `P` of that puncture.
* `FareySet.IdealTriangulation.surfaceElement κ T`: the element `H`.
* `FareySet.IdealTriangulation.cuspFraction κ T c`, `FareySet.IdealTriangulation.surfaceFraction κ T`:
  the same elements in the fraction algebra.

## Main results

* `FareySet.IdealTriangulation.cuspEndCount_eq`: the count can be read on every lift.
* `FareySet.IdealTriangulation.cuspEndCount_smul`: it depends only on the orbit of the cusp.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

open Classical in
/-- The number, `0`, `1` or `2`, of ends of the edge `i` of the ideal triangulation `T` that
converge to the puncture under the cusp `c`: of the two cusps at the ends of a lift of the edge,
those that are images of `c` under the group are counted.  Every lift gives the same number
(`FareySet.IdealTriangulation.cuspEndCount_eq`).

See more: bonahon-liu-quantum-teichmuller-representations p.9 ; bonahon-liu-quantum-teichmuller-representations p.12
Convention: a puncture is the orbit of a cusp and is named by any cusp `c` in it; boundary edges, absent in the source, are counted as well. -/
noncomputable def cuspEndCount (T : IdealTriangulation G p cusp ι) (c : C) (i : ι) : ℕ :=
  Sym2.lift ⟨fun a b => (if a ∈ MulAction.orbit G c then 1 else 0) +
    if b ∈ MulAction.orbit G c then 1 else 0, fun _ _ => add_comm _ _⟩ (T.exists_label_eq i).choose

open Classical in
/-- The number of ends at a puncture can be read on any lift of the edge. -/
theorem cuspEndCount_eq (T : IdealTriangulation G p cusp ι) (c : C) {a b : C} {i : ι}
    (h : T.label s(a, b) = some i) :
    T.cuspEndCount c i = (if a ∈ MulAction.orbit G c then 1 else 0) +
      if b ∈ MulAction.orbit G c then 1 else 0 := by
  obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i h (T.exists_label_eq i).choose_spec
  have key : ∀ x, g • x ∈ MulAction.orbit G c ↔ x ∈ MulAction.orbit G c := fun x => by
    rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]
  rw [cuspEndCount, ← hg]
  simp only [Sym2.map_mk, Sym2.lift_mk, key]

/-- The number of ends depends only on the orbit of the cusp. -/
theorem cuspEndCount_smul (T : IdealTriangulation G p cusp ι) (g : G) (c : C) (i : ι) :
    T.cuspEndCount (g • c) i = T.cuspEndCount c i := by
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ a b => rw [T.cuspEndCount_eq _ hs, T.cuspEndCount_eq _ hs, MulAction.orbit_smul]

variable [Fintype ι] {R : Type*} [CommRing R]

/-- The element `P` of the Chekhov–Fock algebra of `T` attached to the puncture under the cusp
`c`: the Weyl ordered monomial in which the generator of each inner edge has as exponent the
number of ends of the edge at the puncture.  It is central when the surface has no boundary.

See more: bonahon-liu-quantum-teichmuller-representations p.12
Convention: the puncture is named by a cusp over it; `κ` is a unit of a commutative ring in the place of `q`; surfaces with boundary are allowed, with the monomial on the inner edges. -/
noncomputable def cuspElement (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (c : C) :
    T.InnerChekhovFock R κ :=
  Skein.QuantumTorus.e κ T.edgeFormInner fun i => (T.cuspEndCount c i.1 : ℤ)

/-- The element `H` of the Chekhov–Fock algebra of `T`: the Weyl ordered product of the
generators of all the inner edges.  When the surface has no boundary it is central and its square
is the product of the elements of the punctures, one cusp being taken over each.

See more: bonahon-liu-quantum-teichmuller-representations p.12
Convention: `κ` is a unit of a commutative ring in the place of `q`; surfaces with boundary are allowed, with the product over the inner edges. -/
noncomputable def surfaceElement (κ : Rˣ) (T : IdealTriangulation G p cusp ι) :
    T.InnerChekhovFock R κ :=
  Skein.QuantumTorus.e κ T.edgeFormInner fun _ => 1

variable [IsDomain R]

/-- The element `P` of the puncture under the cusp `c`, in the fraction algebra of `T`.  When the
surface has no boundary the coordinate changes send the element of one triangulation to that of
the other.

See more: bonahon-liu-quantum-teichmuller-representations p.12 ; bonahon-liu-quantum-teichmuller-representations p.21
Convention: the puncture is named by a cusp over it; `κ` is a unit of a commutative domain. -/
noncomputable def cuspFraction (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (c : C) :
    T.InnerFractionAlgebra R κ :=
  Skein.QuantumTorus.toFractionField κ T.edgeFormInner (T.cuspElement κ c)

/-- The element `H` in the fraction algebra of `T`.  When the surface has no boundary the
coordinate changes send the element of one triangulation to that of the other.

See more: bonahon-liu-quantum-teichmuller-representations p.12 ; bonahon-liu-quantum-teichmuller-representations p.21
Convention: `κ` is a unit of a commutative domain. -/
noncomputable def surfaceFraction (κ : Rˣ) (T : IdealTriangulation G p cusp ι) :
    T.InnerFractionAlgebra R κ :=
  Skein.QuantumTorus.toFractionField κ T.edgeFormInner (T.surfaceElement κ)

end IdealTriangulation

end FareySet
