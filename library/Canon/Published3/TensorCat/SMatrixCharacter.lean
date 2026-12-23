import Canon.Lemmas.Export.Category.SplitSMatrix
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.TensorCat.Premodular

/-!
# The characters of the Grothendieck ring given by the S-matrix

A row of the S-matrix of a pre-modular category, divided by the dimension of its simple object, is a
character of the Grothendieck ring.

* `Published3.sMatrixCharacter h a`: this character, for the row of the class `a`.
-/

namespace Published3

open CategoryTheory TensorCat

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a pre-modular category exactly one ring homomorphism from the Grothendieck ring to the field
sends the classes of the simple objects `Y` to `s_{X,Y} / dim X`. -/
theorem existsUnique_sMatrixCharacter (h : IsPremodular k θ) (a : SimpleClass C) :
    ∃! χ : GrothendieckRing C →+* k, ∀ b : SimpleClass C,
      χ (GrothendieckRing.mk b.out) = sMatrix k θ a b / ribbonScalarDim k θ a.out := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨χ, hχ⟩ := Export.exists_grothendieckRingHom_column k h.2.1
    (fun X _ f => (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X) f).imp
      fun _ => Eq.symm) a (ribbonScalarDim_ne_zero k θ a.out)
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  refine ⟨χ, fun c => hχ c.out, fun χ' hχ' => ?_⟩
  have h' : χ'.toAddMonoidHom.toIntLinearMap = χ.toAddMonoidHom.toIntLinearMap :=
    b.ext fun c => by
      rw [hb]
      exact (hχ' c).trans (hχ c.out).symm
  exact RingHom.ext fun x => LinearMap.congr_fun h' x

/-- The **character of the Grothendieck ring given by a simple object** `X` of a pre-modular
category: the ring homomorphism that sends the class of a simple object `Y` to the quotient
`s_{X,Y} / dim X` of an entry of the S-matrix by the dimension of `X`.

See more: egno-tensor-categories p.243 -/
noncomputable def sMatrixCharacter (h : IsPremodular k θ) (a : SimpleClass C) :
    GrothendieckRing C →+* k :=
  (existsUnique_sMatrixCharacter h a).choose

end Published3
