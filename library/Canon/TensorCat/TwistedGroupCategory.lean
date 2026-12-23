/-
The twisted group category of a 2-cocycle with values in hermitian lines.
-/
import Canon.GroupCohomology.HermitianLineCocycle
import Canon.Lemmas.GroupCohomology.HermitianLine
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Rigid
import Canon.TensorCat.TC.Cells

/-!
# The twisted group category of a finite group

For a finite group `G` and a 2-cocycle `τ` on `G` with values in hermitian lines, the twisted
group category `Vect^τ[G]` is the tensor category of finite-dimensional `G`-graded complex
vector spaces with the convolution product twisted by the lines of `τ`. It is the value at
the point of the gauge theory with finite gauge group `G` and level `τ` in dimension three.

* `groupCohomology.HermitianLineCocycle.frameCocycle`: the 3-cocycle with values in the units
  of `ℂ` that `θ` takes on a frame.
* `TensorCat.VecG.finTensorCat k ω`: the category `Vec_G^ω` of a finite group, bundled as a
  finite tensor category.
* `TensorCat.twistedGroupCategory τ`: the twisted group category, as a finite tensor
  category over `ℂ`.

The category is built in the bases that a frame of `τ` gives, where it is the matrix model
`TensorCat.VecG` of the inverse of the 3-cocycle of the frame.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

universe w v

/-- The 3-cocycle of a frame `k` of a 2-cocycle with values in hermitian lines, with values
in the units of `ℂ`: its value at `x y z` is
`θ x y z (k y z) (k (x * y) z) (k x (y * z)) (k x y)`. -/
noncomputable def _root_.groupCohomology.HermitianLineCocycle.frameCocycle {G : Type v}
    [Group G] (τ : HermitianLineCocycle G) (k : τ.Frame) : mulCocycles₃ G ℂˣ :=
  ⟨τ.frameValue k, τ.isMulCocycle₃_frameValue k⟩

/-- The category `Vec_G^ω` of a finite group `G` over a field `k`, with its tensor product,
as a finite tensor category. -/
noncomputable def VecG.finTensorCat (k : Type w) [Field k] {G : Type v} [Group G] [Finite G]
    (ω : mulCocycles₃ G kˣ) : FinTensorCat.{w, w, max 1 v} k where
  carrier := VecG k ω
  isFiniteAbelian := inferInstance
  tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k _ ⟨inferInstance⟩
  rigid := ⟨inferInstance⟩

/-- The twisted group category `Vect^τ[G]` of a finite group `G` and a 2-cocycle `τ` on `G`
with values in hermitian lines, as a finite tensor category over `ℂ`: the finite-dimensional
`G`-graded complex vector spaces with the convolution product twisted by the lines of `τ`,
the part of degree `y` of `W * W'` being the direct sum of the spaces
`K x x' ⊗ W_x ⊗ W'_{x'}` over the pairs with `x * x' = y`, and with the associativity
constraint that `θ` gives.

See more: fhlt-tqft-compact-lie-groups p.14
Convention: written in the bases of a frame of `τ`: objects are finite graded sets and the constraint from `(W * W') * W''` to `W * (W' * W'')`, the identification of lines given by `θ`, is the inverse of the value of `θ` on the frame; the frame is chosen, two frames give tensor equivalent categories.

For a frame `k` of `τ`, a graded vector space is given by a homogeneous basis and a linear
map by its matrix; the vectors `k x x' ⊗ w ⊗ w'`, for basis vectors `w` of degree `x` and
`w'` of degree `x'`, are a basis of the twisted convolution. The function `θ x y z` is linear
in the vectors of `K y z` and `K x (y * z)`, the lines of `W * (W' * W'')`, and
conjugate-linear in those of `K (x * y) z` and `K x y`, the lines of `(W * W') * W''`: it
pairs the second pair of lines with the first, and the associativity constraint is the
isometry from the second pair to the first with this pairing. On the vectors of the frame it
is the number `(θ x y z (k y z) (k (x * y) z) (k x (y * z)) (k x y))⁻¹`, so the category is
`TensorCat.VecG ℂ (τ.frameCocycle k)⁻¹`. -/
noncomputable def twistedGroupCategory {G : Type} [Group G] [Finite G]
    (τ : HermitianLineCocycle G) : FinTensorCat.{0, 0, 1} ℂ :=
  VecG.finTensorCat ℂ (τ.frameCocycle (Classical.choice τ.nonempty_frame))⁻¹

end TensorCat
