/-
Isotopy through a group of homeomorphisms, and the normal subgroup of the members isotopic to
the identity.
-/
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Isotopy classes in a group of homeomorphisms

Let `G` be a subgroup of the group `X ≃ₜ X` of self-homeomorphisms of a topological space, for
instance the homeomorphisms that fix a subset pointwise, or the orientation-preserving
diffeomorphisms of a manifold.  Two homeomorphisms are *isotopic through `G`* when a homotopy
joins them all of whose stages are members of `G`.

## Main definitions

* `Homeomorph.IsotopicThrough G f g`: the relation just described.
* `Homeomorph.isotopicToOne G`: the members of `G` isotopic to the identity through `G`, as a
  subgroup of `G`.  It is normal, and the quotient `G ⧸ Homeomorph.isotopicToOne G` is the group
  of isotopy classes of members of `G`; two members have the same class exactly when they are
  isotopic through `G` (`Homeomorph.mk_eq_mk_iff_isotopicThrough`).
-/

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] (G : Subgroup (X ≃ₜ X)) (f g : X ≃ₜ X)

/-- Two self-homeomorphisms `f`, `g` of `X` are isotopic through the subgroup `G` when there is
a homotopy from `f` to `g` each of whose stages `x ↦ F (t, x)` is a member of `G`.  In particular
`f` and `g` are then themselves members of `G`. -/
def IsotopicThrough : Prop :=
  ContinuousMap.HomotopicWith (f : C(X, X)) (g : C(X, X)) fun h => ∃ k ∈ G, (k : C(X, X)) = h

variable {G f g}

/-- Unfolded form: an isotopy through `G` is a jointly continuous family `F (t, x)`, `t` in the
unit interval, that starts at `f`, ends at `g`, and is at each time the map of a member of `G`. -/
theorem isotopicThrough_iff :
    IsotopicThrough G f g ↔ ∃ F : C(unitInterval × X, X),
      (∀ x, F (0, x) = f x) ∧ (∀ x, F (1, x) = g x) ∧ ∀ t, ∃ k ∈ G, ∀ x, k x = F (t, x) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨F.toContinuousMap, F.apply_zero, F.apply_one, fun t => ?_⟩
    obtain ⟨k, hk, hkF⟩ := F.prop t
    exact ⟨k, hk, fun x => congrArg (fun φ : C(X, X) => φ x) hkF⟩
  · rintro ⟨F, h0, h1, hF⟩
    refine ⟨{ toContinuousMap := F, map_zero_left := h0, map_one_left := h1, prop' := fun t => ?_ }⟩
    obtain ⟨k, hk, hkF⟩ := hF t
    exact ⟨k, hk, ContinuousMap.ext hkF⟩

namespace IsotopicThrough

variable {f' g' k : X ≃ₜ X}

/-- A member of `G` is isotopic to itself through `G`. -/
theorem refl (hf : f ∈ G) : IsotopicThrough G f f :=
  isotopicThrough_iff.2 ⟨(f : C(X, X)).comp ContinuousMap.snd, fun _ => rfl, fun _ => rfl,
    fun _ => ⟨f, hf, fun _ => rfl⟩⟩

/-- Isotopy through `G` is symmetric. -/
theorem symm (h : IsotopicThrough G f g) : IsotopicThrough G g f :=
  ContinuousMap.HomotopicWith.symm h

/-- Isotopy through `G` is transitive. -/
theorem trans (h : IsotopicThrough G f g) (h' : IsotopicThrough G g k) :
    IsotopicThrough G f k :=
  ContinuousMap.HomotopicWith.trans h h'

/-- The first of two homeomorphisms isotopic through `G` is a member of `G`. -/
theorem mem_left (h : IsotopicThrough G f g) : f ∈ G := by
  obtain ⟨F, h0, -, hF⟩ := isotopicThrough_iff.1 h
  obtain ⟨k, hk, hkF⟩ := hF 0
  have hkf : k = f := Homeomorph.ext fun x => (hkF x).trans (h0 x)
  exact hkf ▸ hk

/-- The second of two homeomorphisms isotopic through `G` is a member of `G`. -/
theorem mem_right (h : IsotopicThrough G f g) : g ∈ G :=
  h.symm.mem_left

/-- Isotopies through `G` can be composed stage by stage. -/
theorem mul (h : IsotopicThrough G f f') (h' : IsotopicThrough G g g') :
    IsotopicThrough G (f * g) (f' * g') := by
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 h
  obtain ⟨F', h0', h1', hF'⟩ := isotopicThrough_iff.1 h'
  refine isotopicThrough_iff.2 ⟨⟨fun p => F (p.1, F' p), by fun_prop⟩, fun x => ?_, fun x => ?_,
    fun t => ?_⟩
  · simp [h0, h0']
  · simp [h1, h1']
  · obtain ⟨k, hk, hkF⟩ := hF t
    obtain ⟨k', hk', hkF'⟩ := hF' t
    exact ⟨k * k', G.mul_mem hk hk', fun x => by simp [hkF, hkF']⟩

/-- Inverses of homeomorphisms isotopic through `G` are isotopic through `G`. -/
theorem inv (h : IsotopicThrough G f g) : IsotopicThrough G f⁻¹ g⁻¹ := by
  have h1 : IsotopicThrough G (f⁻¹ * g * g⁻¹) (f⁻¹ * f * g⁻¹) :=
    ((refl (G.inv_mem h.mem_left)).mul h.symm).mul (refl (G.inv_mem h.mem_right))
  simpa using h1

/-- A member of `G` isotopic to the identity stays so after conjugation by a member of `G`. -/
theorem conj (h : IsotopicThrough G f 1) (hg : g ∈ G) : IsotopicThrough G (g * f * g⁻¹) 1 := by
  have h1 : IsotopicThrough G (g * f * g⁻¹) (g * 1 * g⁻¹) :=
    ((refl hg).mul h).mul (refl (G.inv_mem hg))
  simpa using h1

/-- The product of two members of `G` isotopic to the identity is isotopic to the identity. -/
theorem mul_one (h : IsotopicThrough G f 1) (h' : IsotopicThrough G g 1) :
    IsotopicThrough G (f * g) 1 := by
  simpa using h.mul h'

/-- The inverse of a member of `G` isotopic to the identity is isotopic to the identity. -/
theorem inv_one (h : IsotopicThrough G f 1) : IsotopicThrough G f⁻¹ 1 := by
  simpa using h.inv

end IsotopicThrough

variable (G)

/-- The members of a group `G` of self-homeomorphisms of `X` that are isotopic to the identity
through `G`: those joined to the identity by a homotopy every stage of which is a member of
`G`.  They form a normal subgroup of `G`; the quotient `G ⧸ Homeomorph.isotopicToOne G` is the
group of isotopy classes of members of `G`.

See more: bigelow-braid-groups-linear p.1
See more: clay-rolfsen-ordered-groups p.87
Convention: stated for any group G of self-homeomorphisms of any space; an isotopy is a homotopy, continuous in time and point together, every stage of which is a member of G; isotopy relative to a set is the case of a group whose members fix that set pointwise. -/
def isotopicToOne : Subgroup G where
  carrier := {g | IsotopicThrough G g 1}
  one_mem' := IsotopicThrough.refl G.one_mem
  mul_mem' := fun ha hb => IsotopicThrough.mul_one ha hb
  inv_mem' := fun ha => IsotopicThrough.inv_one ha

variable {G}

/-- Membership in `isotopicToOne G` is isotopy to the identity through `G`. -/
theorem mem_isotopicToOne {g : G} : g ∈ isotopicToOne G ↔ IsotopicThrough G g 1 :=
  Iff.rfl

instance isotopicToOne_normal : (isotopicToOne G).Normal where
  conj_mem _ hn g := IsotopicThrough.conj hn g.2

/-- Two members of `G` have the same class modulo `isotopicToOne G` exactly when they are
isotopic through `G`. -/
theorem mk_eq_mk_iff_isotopicThrough {f g : G} :
    (QuotientGroup.mk f : G ⧸ isotopicToOne G) = QuotientGroup.mk g ↔
      IsotopicThrough G f g := by
  rw [QuotientGroup.eq, mem_isotopicToOne]
  constructor
  · intro h
    have h1 : IsotopicThrough G ((g : X ≃ₜ X) * ((f : X ≃ₜ X)⁻¹ * g)⁻¹) (g * 1⁻¹) :=
      (IsotopicThrough.refl g.2).mul (IsotopicThrough.inv h)
    have h2 : IsotopicThrough G (f : X ≃ₜ X) g := by simpa using h1
    exact h2
  · intro h
    have h1 : IsotopicThrough G ((f : X ≃ₜ X)⁻¹ * f) ((f : X ≃ₜ X)⁻¹ * g) :=
      (IsotopicThrough.refl (G.inv_mem f.2)).mul h
    have h2 : IsotopicThrough G 1 ((f : X ≃ₜ X)⁻¹ * g) := by simpa using h1
    exact h2.symm

end Homeomorph
