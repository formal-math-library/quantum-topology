import Canon.Lemmas.GradedAlgebra.TensorPieces
import Canon.RingTheory.GradedAlgebra.PiAlgebra

/-!
# The tensor product of `π`-algebras

The tensor product of two `π`-algebras `L` and `L'` over `K` is the `π`-algebra with the pieces
`L_α ⊗ L'_α`, in which only elements of the same degree are paired, multiplied factor by
factor. It is a subalgebra of the tensor product of the two algebras.
-/

universe u v w w'

namespace PiAlgebra

open TensorProduct

variable {π : Type u} [Group π] {K : Type v} [CommRing K]

/-- The image of `L_α ⊗ L'_α` in the tensor product `L ⊗ L'` of the underlying algebras of two
`π`-algebras. -/
def tensorPiece (L : PiAlgebra.{u, v, w} π K) (L' : PiAlgebra.{u, v, w'} π K) (α : π) :
    Submodule K (L.Carrier ⊗[K] L'.Carrier) :=
  LinearMap.range (TensorProduct.map (L.piece α).subtype (L'.piece α).subtype)

theorem one_mem_tensorPiece (L : PiAlgebra.{u, v, w} π K) (L' : PiAlgebra.{u, v, w'} π K) :
    (1 : L.Carrier ⊗[K] L'.Carrier) ∈ tensorPiece L L' 1 :=
  Submodule.one_mem_range_map_subtype L.one_mem L'.one_mem

theorem mul_mem_tensorPiece (L : PiAlgebra.{u, v, w} π K) (L' : PiAlgebra.{u, v, w'} π K)
    {α β : π} {x y : L.Carrier ⊗[K] L'.Carrier} (hx : x ∈ tensorPiece L L' α)
    (hy : y ∈ tensorPiece L L' β) : x * y ∈ tensorPiece L L' (α * β) :=
  Submodule.range_map_subtype_mul_mem (fun _ ha _ hb => L.mul_mem ha hb)
    (fun _ ha _ hb => L'.mul_mem ha hb) hx hy

/-- The subalgebra of the tensor product `L ⊗ L'` of the underlying algebras of two
`π`-algebras that is the sum over `α` of the images of `L_α ⊗ L'_α`. -/
def tensorSubalgebra (L : PiAlgebra.{u, v, w} π K) (L' : PiAlgebra.{u, v, w'} π K) :
    Subalgebra K (L.Carrier ⊗[K] L'.Carrier) :=
  (⨆ α, tensorPiece L L' α).toSubalgebra
    (Submodule.mem_iSup_of_mem 1 (one_mem_tensorPiece L L'))
    fun _ _ hx hy => Submodule.mul_mem_iSup_of_mul_mem
      (fun _ _ _ hx _ hy => mul_mem_tensorPiece L L' hx hy) hx hy

theorem range_val_tensorSubalgebra (L : PiAlgebra.{u, v, w} π K)
    (L' : PiAlgebra.{u, v, w'} π K) :
    LinearMap.range (tensorSubalgebra L L').val.toLinearMap = ⨆ α, tensorPiece L L' α :=
  Submodule.ext fun _ => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨_, hx⟩, rfl⟩⟩

theorem iSupIndep_tensorPiece (L : PiAlgebra.{u, v, w} π K) (L' : PiAlgebra.{u, v, w'} π K) :
    iSupIndep (tensorPiece L L') :=
  Submodule.iSupIndep_range_map_subtype L.independent L.iSup_piece L'.piece

theorem finite_comap_tensorPiece (L : PiAlgebra.{u, v, w} π K) (L' : PiAlgebra.{u, v, w'} π K)
    (α : π) :
    Module.Finite K ((tensorPiece L L' α).comap (tensorSubalgebra L L').val.toLinearMap) :=
  Module.Finite.equiv (Submodule.comapRangeMapSubtypeEquiv Subtype.val_injective
    ((Submodule.exists_retraction_of_iSupIndep L.independent L.iSup_piece α).imp fun _ h => h.1)
    ((Submodule.exists_retraction_of_iSupIndep L'.independent L'.iSup_piece α).imp
      fun _ h => h.1)
    ((le_iSup (tensorPiece L L') α).trans (range_val_tensorSubalgebra L L').ge)).symm

theorem projective_comap_tensorPiece (L : PiAlgebra.{u, v, w} π K)
    (L' : PiAlgebra.{u, v, w'} π K) (α : π) :
    Module.Projective K
      ((tensorPiece L L' α).comap (tensorSubalgebra L L').val.toLinearMap) :=
  Module.Projective.of_equiv (Submodule.comapRangeMapSubtypeEquiv Subtype.val_injective
    ((Submodule.exists_retraction_of_iSupIndep L.independent L.iSup_piece α).imp fun _ h => h.1)
    ((Submodule.exists_retraction_of_iSupIndep L'.independent L'.iSup_piece α).imp
      fun _ h => h.1)
    ((le_iSup (tensorPiece L L') α).trans (range_val_tensorSubalgebra L L').ge)).symm

/-- The tensor product `L ⊗ L'` of two `π`-algebras `L` and `L'` over `K`: the `π`-algebra
`⨁ α, L_α ⊗ L'_α`, whose piece of degree `α` is `L_α ⊗ L'_α`, the tensor product over `K` of
the pieces of the same degree `α` of `L` and of `L'`, with the product
`(a ⊗ a') * (b ⊗ b') = a * b ⊗ a' * b'`. It is realised in the tensor product `L ⊗ L'` of the
underlying `K`-algebras, in which the maps `L_α ⊗ L'_α → L ⊗ L'` are injective with independent
images: the underlying algebra is the subalgebra that is the sum of these images, and the piece
of degree `α` is the image of `L_α ⊗ L'_α`.

See more: turaev-hqft-dimension-2-group-algebras p.14 -/
noncomputable def tensor (L : PiAlgebra.{u, v, w} π K) (L' : PiAlgebra.{u, v, w'} π K) :
    PiAlgebra.{u, v, max w w'} π K where
  Carrier := tensorSubalgebra L L'
  piece α := (tensorPiece L L' α).comap (tensorSubalgebra L L').val.toLinearMap
  independent := Submodule.iSupIndep_comap_of_injective Subtype.val_injective
    (iSupIndep_tensorPiece L L')
  iSup_piece := Submodule.iSup_comap_eq_top_of_range_eq Subtype.val_injective
    (range_val_tensorSubalgebra L L')
  finite α := finite_comap_tensorPiece L L' α
  projective α := projective_comap_tensorPiece L L' α
  mul_mem ha hb := mul_mem_tensorPiece L L' ha hb
  one_mem := one_mem_tensorPiece L L'

/-- The inclusion of the tensor product of two `π`-algebras into the tensor product of their
underlying algebras. -/
def tensorVal (L : PiAlgebra.{u, v, w} π K) (L' : PiAlgebra.{u, v, w'} π K) :
    (L.tensor L').Carrier →ₐ[K] L.Carrier ⊗[K] L'.Carrier :=
  (tensorSubalgebra L L').val

end PiAlgebra
