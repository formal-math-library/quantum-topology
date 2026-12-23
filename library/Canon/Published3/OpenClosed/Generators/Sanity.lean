/-
Tests for the generators of the open-closed cobordism category.
-/
import Canon.Published3.OpenClosed.Generators
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Canon.Lemmas.OpenClosedTFT.Transformation.Generation

/-!
# Tests for the generators of `2Cob^ext`

Every morphism is glued from the ten generators.  Each generator is a connected surface of genus
zero without windows, and along its boundary the intervals follow each other as in the pictures of
the source.  The zipper carries the closed unit to the open one.
-/

namespace Published3.OpenClosed.GeneratorsSanity

open CategoryTheory MonoidalCategory OpenClosedWord

/-- A class of morphisms which contains the ten generators, the exchanges and the identities and is
closed under gluing and disjoint union contains every morphism. -/
theorem mem_of_generatorHom {W : MorphismProperty OpenClosedWord} (hW : IsTensorClosed W)
    (h : ∀ g, W (generatorHom g)) ⦃a b : OpenClosedWord⦄ (f : a ⟶ b) : W f := by
  refine planarGenerators.mem_of_isTensorClosed hW ?_ f
  rintro _ _ _ (_ | _)
  exacts [h .mulOpen, h .unitOpen, h .comulOpen, h .counitOpen, h .mulClosed, h .unitClosed,
    h .comulClosed, h .counitClosed, h .zipper, h .cozipper]

/-- The closed generators, the zipper and the cozipper are connected surfaces of genus zero without
windows. -/
theorem isPlanar_closed : IsPlanar (generatorHom .mulClosed) 1 ∧
    IsPlanar (generatorHom .comulClosed) 1 ∧ IsPlanar (generatorHom .unitClosed) 1 ∧
    IsPlanar (generatorHom .counitClosed) 1 ∧ IsPlanar (generatorHom .zipper) 1 ∧
    IsPlanar (generatorHom .cozipper) 1 :=
  ⟨planarGenerators.isPlanar_mulC, planarGenerators.isPlanar_comulC, planarGenerators.isPlanar_oneC,
    planarGenerators.isPlanar_counitC, planarGenerators.isPlanar_ι, planarGenerators.isPlanar_ιStar⟩

/-- The open generators are discs.  On the boundary of the multiplication the first factor is
followed by the second and then by the product; on the boundary of the comultiplication the source
is followed by the second factor and then by the first. -/
theorem isPlanar_open : IsPlanar (generatorHom .mulOpen) mulSucc ∧
    IsPlanar (generatorHom .comulOpen) comulSucc ∧ IsPlanar (generatorHom .unitOpen) 1 ∧
    IsPlanar (generatorHom .counitOpen) 1 :=
  ⟨planarGenerators.isPlanar_mulA, planarGenerators.isPlanar_comulA, planarGenerators.isPlanar_oneA,
    planarGenerators.isPlanar_counitA⟩

/-- The zipper carries the closed unit to the open one. -/
theorem unitClosed_zipper :
    generatorHom .unitClosed ≫ generatorHom .zipper = generatorHom .unitOpen :=
  planarGenerators.one_ι

/-- The open multiplication is not commutative. -/
theorem braiding_mulOpen_ne :
    (β_ interval interval).hom ≫ generatorHom .mulOpen ≠ generatorHom .mulOpen := by
  intro h
  obtain ⟨i⟩ := (h ▸ planarGenerators.isPlanar_mulOp :
    IsPlanar (generatorHom .mulOpen) mulOpSucc).nonempty_iso planarGenerators.isPlanar_mulA
  let := OpenClosedTFT.Intervals.decEq
  exact absurd (DFunLike.congr_fun i.succ_eq (Sum.inl firstInterval)) (by decide)

end Published3.OpenClosed.GeneratorsSanity
