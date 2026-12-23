/-
The n-valent vertex of a web as a morphism.
-/
import Canon.Lemmas.Links3.SLnSkein.StrandPower

/-!
# The vertex of an `SL_n` web as a morphism

## Main definitions

* `Published3.SLnVector.VectorCat.vertex`: the `n`-valent vertex as a morphism from the unit to
  the `n`-th tensor power of a strand.
-/

open CategoryTheory MonoidalCategory

namespace Published3.SLnVector.VectorCat

/-- The `n`-valent **vertex as a morphism** `𝟙 ⟶ V^{⊗n}` of the category of the vector
representation of quantum `sl_n`: the linear map that sends `1` to the tensor
`Published3.SLnVector.vertexTensor v n`, where `x_0 ⊗ x_1 ⊗ ⋯` is read as `x_0 ⊗ (x_1 ⊗ (⋯ ⊗ 1))`.

See more: sikora-skein-theory-su p.10
Convention: `q = v^(2n)` is any complex number other than `0`; the tensor is that of the page, multiplied by a power of `v` and with the basis numbered in the opposite order. -/
noncomputable def vertex (v : ℂˣ) (n : ℕ) :
    𝟙_ (VectorCat v n) ⟶ BraidRep.tensorPow (strand v n) n :=
  ObjectProperty.homMk <| FDComod.ofHom
    (LinearMap.toSpanSingleton ℂ _ (ofTensor v n n (vertexTensor v n))) <| by
      obtain ⟨f, hf⟩ := exists_hom_vertexTensor v n
      rw [← hf]
      exact FDComod.Hom.comm f

end Published3.SLnVector.VectorCat
