import Canon.StringNet.Loop
import Canon.Lemmas.StringNet.LoopSlide
import Canon.TensorCat.Simples
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The plaquette operators of the string-net model

Adding loops around the vertices of a cell decomposition is compatible with the local
relations between coloured graphs, so it gives linear operators on the string-net space of the
surface without the vertices. The operator `B_p` of a vertex `p` adds a small loop around `p`
coloured by the sum of the simple objects, weighted by their dimensions and divided by the
sum of the squares of the dimensions.

## Main definitions

* `StringNet.loops`: the operator that adds a loop around every vertex.
* `StringNet.plaquette`: the operator `B_p`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The operator on the string-net space that adds a loop coloured `a v` around every vertex
`v`, with the morphism `κ d` in the corner of a face after its side `d`. -/
noncomputable def cornerLoops (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ) :
    space k C M o base →ₗ[k] space k C M o base :=
  lift (fun X ψ => mk k M o base (loopColour o a X) fun f => cornerVertex o base a κ X f (ψ f))
    (fun X ψ ψ₁ ψ₂ f h hf => mk_add f
      (fun f' hf' => ⟨by rw [(h f' hf').1], by rw [(h f' hf').2]⟩)
      (by rw [hf, cornerVertex_add]))
    (fun X ψ ψ₁ f c h hf => mk_smul f c (fun f' hf' => by rw [h f' hf'])
      (by rw [hf, cornerVertex_smul]))
    (fun _ _ g ψ => mk_cornerVertex_slide o base a κ g ψ)

/-- The operator on the string-net space of the surface without the vertices of `M` that adds
to a coloured graph, for every vertex `v`, a small loop around `v` coloured by `a v`. -/
noncomputable def loops (a : V → C) : space k C M o base →ₗ[k] space k C M o base :=
  cornerLoops k M o base a fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _

/-- The operator `B_p` of the vertex `p` on the string-net space of the surface without the
vertices of `M`: it adds to a coloured graph a small loop around `p` coloured by the sum of the
simple objects `i`, each weighted by its dimension `d_i`, divided by the sum of the squares of
the dimensions.

See more: kirillov-string-net-turaev-viro p.9
See more: kirillov-string-net-turaev-viro p.10
Convention: `d_i` is `0` when the dimension of the chosen representative of `i` is not a unique scalar multiple of the identity of the unit object, a sum over infinitely many classes is `0`, and `0⁻¹ = 0`; none of these defaults is met for a spherical fusion category in characteristic zero. -/
noncomputable def plaquette (p : V) : space k C M o base →ₗ[k] space k C M o base :=
  (∑ᶠ i : TensorCat.SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
    ∑ᶠ i : TensorCat.SimpleClass C,
      PivotalCategoryB.scalarDim k i.out • loops k M o base (loopAt p i.out)

end StringNet
