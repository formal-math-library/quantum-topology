import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic
import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic.Sanity

open CategoryTheory MonoidalCategory Module

namespace RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Basic

open CoxeterMatrix.Realization CoxeterMatrix.Realization.GradedA1

theorem foldr_n (n : ℕ) :
    (((List.replicate n (0 : Fin 1)).map SoergelGenerators.gradedA1.obj).foldr (· ⊗ ·)
      (𝟙_ Obj)).n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, List.foldr_cons, Obj.tensorObj_n, ih]
    show 1 + n = n + 1
    omega

/-- The Elias–Williamson diagrammatic category `D(𝔥, W)` for `A₁` over `ℚ` (`𝔥 = ℚ`, `α = 2x`),
realised over `L = ℚ[T, T⁻¹]` (the polynomial ring with the root inverted, `T` of degree `2`) as
the category of Bott–Samelson objects `B_s^{⊗ n}` with `B_s = L ⊕ L_s` (untwisted plus `s`-twisted
standard bimodule; maps are matrices over `L` between the standard summands), on the generators
`SoergelGenerators.gradedA1`. Every one-colour relation (Frobenius object, needle, barbell `= α`,
polynomial forcing) holds, the boxes `R → End(𝟙)` are injective and every object is a
Bott–Samelson object. -/
noncomputable abbrev heckeA1 : realA1.DiagrammaticHeckeModel cs₁ where
  C := Obj
  gens := SoergelGenerators.gradedA1
  root_surjective s y := ⟨y / 2, by
    simp [CoxeterMatrix.Realization.Sanity.a1_root]
    ring⟩
  multiColour J hJ := absurd hJ (by
    have := J.card_le_univ
    simp only [Fintype.card_fin] at this
    omega)
  obj_iso X := ⟨List.replicate X.n 0, ⟨eqToIso (Obj.ext (foldr_n X.n).symm)⟩⟩
  box_injective := SoergelGenerators.gradedA1_box_injective
  unit := SoergelGenerators.gradedA1_unit
  unit' := SoergelGenerators.gradedA1_unit'
  counit := SoergelGenerators.gradedA1_counit
  counit' := SoergelGenerators.gradedA1_counit'
  assoc := SoergelGenerators.gradedA1_assoc
  coassoc := SoergelGenerators.gradedA1_coassoc
  frobenius := SoergelGenerators.gradedA1_frobenius
  needle := SoergelGenerators.gradedA1_needle
  barbell := SoergelGenerators.gradedA1_barbell
  forcing := SoergelGenerators.gradedA1_forcing

/-- The inclusion functor `ι : D_{S₁} → D_{S₂}` of Elias–Williamson, Remark 5.6, in the case
`S₁ = S₂ = {s}` (`A₁` over `ℚ`, `e = id`, `ψ = id`) on the model `heckeA1`: the identity functor of
`D(𝔥, W)`, sending every generator (dots, trivalent vertices, boxes) to itself. -/
theorem generatorFunctorA1 :
    Nonempty (CoxeterMatrix.Realization.GeneratorFunctor heckeA1.gens heckeA1.gens id
      (AlgHom.id ℚ (SymmetricAlgebra ℚ (Dual ℚ ℚ)))) :=
  CoxeterMatrix.Realization.GeneratorFunctor.nonempty_id _

end RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Basic
