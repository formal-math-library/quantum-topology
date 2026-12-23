/-
The action of the first cohomology group of a manifold on its spin structures.
-/
import Canon.Manifold.SpinStructure
import Canon.Published2.OrientedFrames.Principal

/-!
# Spin structures and the first cohomology group

A class of the first cohomology group `H¹(M; ℤ/2)` of a connected oriented manifold `M` changes the
values of a spin structure: the value on a loop of frames is multiplied by the value of the class on
the loop of the base points.

## Main definitions

* `Published2.SpinStructure.cohomologyAction o p₀`: the action of `H¹(M; ℤ/2)` on spin structures.
-/

open scoped Manifold
open Manifold Published2.OrientedFrames

noncomputable section

namespace Published2.SpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]

/-- The **action of the first cohomology group** `H¹(M; ℤ/2)` on the spin structures of a connected
oriented manifold `M`.  A class `α` sends the spin structure `σ` to the spin structure whose value
on a loop `γ` of frames is `σ(γ) · α(π γ)`, where `π γ` is the loop of the base points of the
frames.

See more: ohtsuki-problems-invariants p.143
See more: klug-arf-proper-link p.22
Convention: as `M` is connected, `H¹(M; ℤ/2)` is the group of homomorphisms from the fundamental group of `M` to the group `{1, -1}`, written multiplicatively. -/
@[implicit_reducible]
def cohomologyAction (o : Manifold.Orientation I M) (p₀ : OrientedFrameBundle o) :
    MulAction (FundamentalGroup M (projection o p₀) →* ℤˣ) (SpinStructureB o p₀) where
  smul α σ := ⟨σ.1 * α.comp (FundamentalGroup.map (projection o) p₀), (σ.twist α).2⟩
  one_smul σ := Subtype.ext (mul_one σ.1)
  mul_smul α β σ := Subtype.ext (by
    change σ.1 * (α * β).comp _ = σ.1 * β.comp _ * α.comp _
    rw [MonoidHom.mul_comp, mul_comm (α.comp _), mul_assoc])

end Published2.SpinStructure
