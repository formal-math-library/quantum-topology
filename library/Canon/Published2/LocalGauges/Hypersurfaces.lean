/-
The flat structure dual to co-oriented hypersurfaces.
-/
import Canon.Lemmas.Links2.LocalGauges.Sign
import Canon.Published2.LocalGauges

/-!
# Flat structures dual to hypersurfaces

A closed hypersurface of a space, with a direction in which paths cross it, defines a class of the
first cohomology of the space: the value on a loop is the number of its crossings, counted with
signs. With an element of a group `G` for every component of the hypersurface the crossings are the
holonomies of a flat structure with values in `G`.

## Main definition

* `Published2.LocalGauges.ofHypersurfaces`: the flat structure of a family of hypersurfaces.
-/

namespace Published2.LocalGauges

variable {X T : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- The flat structure **dual to co-oriented hypersurfaces**.  The hypersurfaces are disjoint closed
subsets with closed union; the one with the index `t` is the set of zeros of a function `f t` on an
open set `U t` that meets no other of them, and is crossed in the direction in which `f t` grows.  A
path that crosses it once, in this direction, has the holonomy `g t`, and a path that meets none of
the hypersurfaces has the holonomy `1`.  For `G = ℤ` and `g t = 1` the holonomy of a loop is its
intersection number with the union of the hypersurfaces.

See more: standard textbooks
Convention: as a flat structure given by local gauges: the gauge is `1` off the hypersurfaces, and on `U t` it is `g t` where `f t` is positive and `1` elsewhere. -/
noncomputable def ofHypersurfaces (g : T → G) {U : T → Set X} {f : T → X → ℝ}
    (isOpen : ∀ t, IsOpen (U t)) (continuousOn : ∀ t, ContinuousOn (f t) (U t))
    (isClosed : IsClosed (⋃ t, U t ∩ f t ⁻¹' {0}))
    (disjoint : ∀ t t', ∀ x ∈ U t ∩ U t', f t' x = 0 → t = t') : LocalGauges (Option T) X G where
  baseSet
    | none => (⋃ t, U t ∩ f t ⁻¹' {0})ᶜ
    | some t => U t
  isOpen_baseSet
    | none => isClosed.isOpen_compl
    | some t => isOpen t
  exists_mem_baseSet x := by
    by_cases hx : x ∈ ⋃ t, U t ∩ f t ⁻¹' {0}
    · obtain ⟨t, ht, -⟩ := Set.mem_iUnion.1 hx
      exact ⟨some t, ht⟩
    · exact ⟨none, hx⟩
  gauge
    | none => fun _ => 1
    | some t => fun x => if 0 < f t x then g t else 1
  isLocallyConstant i j := by
    have key : ∀ (S : Set X) (t : T), S ⊆ U t → (∀ x ∈ S, f t x ≠ 0) →
        IsLocallyConstant fun x : S => if 0 < f t x then g t else 1 := fun S t hS h =>
      isLocallyConstant_ite_pos ((continuousOn t).mono hS).domRestrict (fun x => h x x.2) (g t) 1
    have off : ∀ x ∈ (⋃ t, U t ∩ f t ⁻¹' {0})ᶜ, ∀ t, x ∈ U t → f t x ≠ 0 := fun x hx t ht h =>
      hx (Set.mem_iUnion.2 ⟨t, ht, h⟩)
    rcases i with _ | t <;> rcases j with _ | t'
    · exact IsLocallyConstant.const (1 * 1⁻¹)
    · exact (IsLocallyConstant.const 1).mul
        (key _ t' Set.inter_subset_right fun x hx => off x hx.1 t' hx.2).inv
    · exact (key _ t Set.inter_subset_left fun x hx => off x hx.2 t hx.1).mul
        (IsLocallyConstant.const 1⁻¹)
    · by_cases e : t = t'
      · subst e
        simp only [mul_inv_cancel]
        exact IsLocallyConstant.const 1
      · exact (key _ t Set.inter_subset_left fun x hx h => e (disjoint t' t x hx.symm h).symm).mul
          (key _ t' Set.inter_subset_right fun x hx h => e (disjoint t t' x hx h)).inv

end Published2.LocalGauges
