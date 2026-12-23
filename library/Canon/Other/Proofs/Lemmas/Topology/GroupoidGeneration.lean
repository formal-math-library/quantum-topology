import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.Topology.Subpath

/-!
# Properties of paths

A property of the morphisms of a fundamental groupoid which holds on identities, compositions and
inverses holds everywhere as soon as it holds on the paths inside the members of a family of
neighbourhoods.

## Main definitions

* `Canon.HoldsAlong`: a property of morphisms at the class of a path.

## Main results

* `Canon.HoldsAlong.of_short`: it suffices to know a property on short paths.
-/

open CategoryTheory Set Topology
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A property of morphisms of the fundamental groupoid at the class of a path. -/
def HoldsAlong (W : MorphismProperty (FundamentalGroupoid X)) {a b : X} (p : Path a b) : Prop :=
  W (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))

namespace HoldsAlong

variable {W : MorphismProperty (FundamentalGroupoid X)} {a b c : X} {p q : Path a b}

theorem of_homotopic (h : p.Homotopic q) (hq : HoldsAlong W q) : HoldsAlong W p :=
  cast (congrArg (fun f : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b => W f)
    ((FundamentalGroupoid.fromPath_eq_iff_homotopic p q).2 h).symm) hq

theorem pathCast {a' b' : X} (ha : a' = a) (hb : b' = b) (h : HoldsAlong W p) :
    HoldsAlong W (p.cast ha hb) := by
  subst ha hb
  exact h

section

variable [W.IsMultiplicative]

theorem refl (a : X) : HoldsAlong W (Path.refl a) := W.id_mem ⟨a⟩

theorem trans (hp : HoldsAlong W p) {q : Path b c} (hq : HoldsAlong W q) :
    HoldsAlong W (p.trans q) :=
  W.comp_mem _ _ hp hq

variable (hinv : ∀ {x y : FundamentalGroupoid X} (f : x ⟶ y), W f → W (Groupoid.inv f))

omit [W.IsMultiplicative] in
include hinv in
theorem symm (hp : HoldsAlong W p) : HoldsAlong W p.symm := hinv _ hp

include hinv in
/-- A side of a square holds if the other three do. -/
theorem of_trans_homotopic {d : X} {l : Path a c} {m : Path b d} {r : Path c d}
    (h : (p.trans m).Homotopic (l.trans r)) (hl : HoldsAlong W l) (hm : HoldsAlong W m)
    (hr : HoldsAlong W r) : HoldsAlong W p := by
  have e : p.Homotopic ((l.trans r).trans m.symm) :=
    (Path.Homotopic.trans ⟨(Path.Homotopy.transRefl p).symm⟩
      (Path.Homotopic.hcomp (Path.Homotopic.refl p) ⟨Path.Homotopy.reflTransSymm m⟩)).trans
      (Path.Homotopic.trans ⟨(Path.Homotopy.transAssoc p m m.symm).symm⟩
        (Path.Homotopic.hcomp h (Path.Homotopic.refl _)))
  exact of_homotopic e ((hl.trans hr).trans (symm hinv hm))

/-- A property holds along every path if it holds along the paths inside the neighbourhoods. -/
theorem of_short (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x)
    (h : ∀ z {a b : X} (p : Path a b), range p ⊆ U z → HoldsAlong W p) {a b : X} (γ : Path a b) :
    HoldsAlong W γ := by
  obtain ⟨t, ht₀, hmono, ⟨m, hm⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun z : X => γ ⁻¹' interior (U z))
      (fun z => isOpen_interior.preimage γ.continuous)
      fun s _ => mem_iUnion.2 ⟨γ s, mem_interior_iff_mem_nhds.2 (hU _)⟩
  have key : ∀ j, HoldsAlong W (γ.subpath (t 0) (t j)) := by
    intro j
    induction j with
    | zero => rw [Path.subpath_self]; exact refl _
    | succ j ih =>
      refine of_homotopic ⟨(Path.Homotopy.subpathTransSubpath γ (t 0) (t j) (t (j + 1))).symm⟩
        (ih.trans ?_)
      obtain ⟨z, hz⟩ := hsub j
      refine h z _ ?_
      rw [Path.range_subpath_of_le γ _ _ (hmono j.le_succ)]
      exact image_subset_iff.2 fun s hs => interior_subset (s := U z) (hz hs)
  have h1 := key m
  rw [ht₀, hm m le_rfl, Path.subpath_zero_one] at h1
  exact h1.pathCast γ.source.symm γ.target.symm

end

end HoldsAlong

end Canon

end
