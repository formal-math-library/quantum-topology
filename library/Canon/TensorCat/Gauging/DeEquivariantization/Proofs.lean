/-
Proof that de-equivariantization gives braided G-crossed fusion categories.
-/
import Canon.TensorCat.Gauging.DeEquivariantization.Statements
import Canon.Lemmas.TensorCat.Gauging.DeEquivBridge
import Canon.Lemmas.TensorCat.Gauging.DeEquivFusion

/-!
# De-equivariantization is braided G-crossed: proof
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj

universe v w u

/-- De-equivariantization of a braided fusion category along a Tannakian subcategory is a braided
`G`-crossed fusion category.

Route: the construction of §4.4.3 of Drinfeld–Gelaki–Nikshych–Ostrik (after Kirillov and Müger).
The algebra `A` is commutative, has trivial double braiding with itself and is split by the
translations (`TensorCat.Gauging.imageSplitting`). The double braiding with `A`, through the
idempotents of that splitting, cuts every module into parts twisted by a translation, which is
the grading (`TensorCat.Gauging.exists_moduleGrading`); the braiding of `D` descends to the
crossed braiding (`TensorCat.Gauging.exists_isModuleCrossed`). The modules form a fusion
category because `A` is separable: semisimplicity by averaging over the separability section,
duals because every module is a retract of a free module and the free module functor is
monoidal (`TensorCat.Gauging.nonempty_rigidCategory_mod`,
`TensorCat.Gauging.isFusion_mod_of_rigid`). Departures: the sketch in the book of Etingof,
Gelaki, Nikshych and Ostrik, with the tensor automorphisms of the fibre functor for the grading and
the crossed product category for the braiding, is not followed; rigidity and semisimplicity are
obtained from separability rather than quoted, and the embedding of the representations is taken
through the Drinfeld centre of `D` (`TensorCat.Gauging.braidedViaCenter_eq`). -/
theorem deEquivariantization_braidedGCrossed_proved {k : Type v} [Field k] [IsAlgClosed k]
    [CharZero k]
    {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] [IsFusion k D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [IsIdempotentComplete D]
    (ι : Rep.FinDim k G ⥤ D) [ι.Braided] [ι.Full] (hι : IsTensorFunctor k ι) :
    IsCommMonObj (deEquivAlgebra ι).X ∧
      Function.Bijective (fun a : k => a • η[(deEquivAlgebra ι).X]) ∧
      deEquivTranslation ι (1 : G) = 𝟙 _ ∧
      (∀ g h : G, deEquivTranslation ι h ≫ deEquivTranslation ι g = deEquivTranslation ι (g * h)) ∧
      (letI := deEquivTensorCategory ι
       IsFusion k (Mod D (deEquivAlgebra ι).X) ∧
         ∃ S : BraidedGCrossed k G (Mod D (deEquivAlgebra ι).X),
           IsDeEquivariantization ι S) := by
  refine Gauging.braidedViaCenter_eq ι ▸ ⟨Gauging.isCommMonObj_ofBraided ι,
    Gauging.bijective_smul_one_ofBraided ι hι, Gauging.regularTranslation_one ι,
    Gauging.regularTranslation_comp ι, Gauging.isFusion_deEquiv ι hι, ?_⟩
  obtain ⟨S, hS⟩ := Gauging.exists_isModuleCrossed_ofBraided ι hι
  exact ⟨S, hS.isDeEquivariantization hι⟩

end TensorCat

end
