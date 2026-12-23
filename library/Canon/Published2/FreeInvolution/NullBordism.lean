/-
A closed manifold with a free involution is the boundary of a twisted interval bundle.
-/
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Published2.FreeInvolution.IntervalBundle

/-!
# A closed manifold with a free involution bounds

The twisted interval bundle of a free involution of a closed manifold `X` has the boundary `X`.

## Main definitions

* `Published2.FreeInvolution.nullBordism ν`: the twisted interval bundle of `ν` as a bordism from
  the empty manifold to `X`.
-/

noncomputable section

namespace Published2.FreeInvolution

open scoped Manifold ContDiff
open Set Unoriented.BordismB BordismB

variable {m : ℕ} {X : ClosedManifold m} (ν : FreeInvolution X)

private theorem injective_collar :
    Function.Injective fun p => IntervalBundle.mk ν (cylinderOutCollar X.carrier p) := by
  intro p q h
  rcases (IntervalBundle.mk_eq_mk_iff ν).1 h with h | h
  · exact (injective_cylinderOutCollar h).symm
  · have h₁ := cylinderOutCollar_fst_gt p
    have h₂ := cylinderOutCollar_fst_gt q
    rw [h] at h₂
    change 1 / 2 < 1 - ((cylinderOutCollar X.carrier p).1 : ℝ) at h₂
    linarith

private theorem boundary_eq :
    (𝓡∂ (m + 1)).boundary ν.IntervalBundle =
      (fun p : EuclideanHalfSpace 1 × (ClosedManifold.empty m).carrier =>
          (isEmptyElim p.2 : ν.IntervalBundle)) '' {p | p.1.1 0 = 0} ∪
        (fun p => IntervalBundle.mk ν (cylinderOutCollar X.carrier p)) '' {p | p.1.1 0 = 0} := by
  refine ((IntervalBundle.isLocalDiffeomorph_mk ν).image_boundary (by simp)
    Quot.mk_surjective).symm.trans ?_
  rw [boundary_cylinder_halfSpace]
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩
    · have h : cylinderOutCollar X.carrier (p.1, ν.toFun p.2) =
          (unitInterval.symm (cylinderInCollar X.carrier p).1, ν.toFun p.2) := by
        refine Prod.ext (Subtype.ext ?_) rfl
        change _ = 1 - ((cylinderInCollar X.carrier p).1 : ℝ)
        rw [cylinderOutCollar_fst, cylinderInCollar_fst]
      exact Or.inr ⟨(p.1, ν.toFun p.2), hp, ((IntervalBundle.mk_eq_mk_iff ν).2 (Or.inr h)).symm⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  · rintro (⟨p, -, -⟩ | ⟨p, hp, rfl⟩)
    · exact isEmptyElim p.2
    · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩

/-- The twisted interval bundle of a free involution `ν` of `X`, as a **bordism from the empty
manifold to `X`**: its boundary is `X`, the point `x` being the image of `(1, x)`.  It is the
mapping cylinder of the double covering of `X` over the quotient of `X` by `ν`.

See more: standard textbooks -/
def nullBordism : Unoriented.BordismB (ClosedManifold.empty m) X where
  carrier := ν.IntervalBundle
  inCollar p := isEmptyElim p.2
  outCollar p := IntervalBundle.mk ν (cylinderOutCollar X.carrier p)
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar (fun p => isEmptyElim p.2)
    fun p => (isLocalDiffeomorph_cylinderOutCollar_halfSpace m p).comp _ _
      (IntervalBundle.isLocalDiffeomorph_mk ν _)
  injective_collar := Manifold.injective_elimCollar (fun p => isEmptyElim p.2)
    ν.injective_collar (Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.2)
  boundary_eq_image_collar := boundary_eq_elimCollar ν.boundary_eq

end Published2.FreeInvolution
