/-
Tests for the knowledgeable Frobenius algebra object of the open-closed cobordism category.
-/
import Canon.Published3.OpenClosed.KnowledgeableFrobenius
import Canon.Lemmas.OpenClosedTFT.Free
import Canon.Lemmas.OpenClosedTFT.GeneratorValues

/-!
# Tests for the knowledgeable Frobenius algebra object

The category `2Cob^ext` is free on its knowledgeable Frobenius algebra object.  The sphere and the
disc with free boundary, which close up the units of the two algebras, are not the empty surface,
and a window is not an identity.  Along the boundary of the surface of the open multiplication the
first factor is followed by the second and then by the product, so the two factors do not commute.
-/

namespace Published3.OpenClosed.KnowledgeableFrobeniusSanity

universe v u

open CategoryTheory MonoidalCategory OpenClosedWord MonObj ComonObj OpenClosedTFT

/-- The category of open-closed cobordisms is free on its knowledgeable Frobenius algebra object. -/
theorem isFree :
    IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.{1, 0, v, u} knowledgeableFrobenius :=
  planarGenerators.isFree

/-- The sphere, the unit of the circle followed by its counit, is not empty. -/
theorem sphere_ne_id : η[knowledgeableFrobenius.C] ≫ ε[knowledgeableFrobenius.C] ≠ 𝟙 _ := by
  intro e
  obtain ⟨Z, φ, ψ, h⟩ := OpenClosedTQFT.exists_generatorValues
    (OpenClosedTQFT.scalarData 2 two_ne_zero)
  have hc := h.cap ((Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map discHom).hom (1 : ℂ))
  rw [h.disc] at hc
  have h1 : (Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map discHom) ≫
      (Z.map capHom ≫ Functor.OplaxMonoidal.η Z.toFunctor) = 𝟙 _ := by
    rw [Category.assoc, ← Z.toFunctor.map_comp_assoc, show discHom ≫ capHom = 𝟙 _ from e]
    simp
  have h2 : (1 : ℂ) = (2 * 2 : ℂ) * 1 := (congrArg (fun f => f.hom (1 : ℂ)) h1).symm.trans hc
  norm_num at h2

/-- The disc with free boundary, the unit of the interval followed by its counit, is not empty. -/
theorem disc_ne_id : η[knowledgeableFrobenius.A] ≫ ε[knowledgeableFrobenius.A] ≠ 𝟙 _ := by
  intro e
  obtain ⟨Z, φ, ψ, h⟩ := OpenClosedTQFT.exists_generatorValues
    (OpenClosedTQFT.scalarData 2 two_ne_zero)
  have hc := h.halfDiscCap ((Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map halfDiscHom).hom (1 : ℂ))
  rw [h.halfDisc] at hc
  have h1 : (Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map halfDiscHom) ≫
      (Z.map halfDiscCapHom ≫ Functor.OplaxMonoidal.η Z.toFunctor) = 𝟙 _ := by
    rw [Category.assoc, ← Z.toFunctor.map_comp_assoc,
      show halfDiscHom ≫ halfDiscCapHom = 𝟙 _ from e]
    simp
  have h2 : (1 : ℂ) = (2 : ℂ) * 1 := (congrArg (fun f => f.hom (1 : ℂ)) h1).symm.trans hc
  norm_num at h2

/-- A cylinder with a window, the zipper followed by the cozipper, is not the cylinder. -/
theorem window_ne_id : knowledgeableFrobenius.ι ≫ knowledgeableFrobenius.ιStar ≠ 𝟙 _ := by
  intro e
  obtain ⟨Z, φ, ψ, h⟩ := OpenClosedTQFT.exists_generatorValues
    (OpenClosedTQFT.scalarData 2 two_ne_zero)
  have h1 : Z.map zipperHom ≫ Z.map cozipperHom = 𝟙 _ := by
    rw [← Z.toFunctor.map_comp, show zipperHom ≫ cozipperHom = 𝟙 _ from e, Z.toFunctor.map_id]
  have h2 := congrArg (fun f => φ (f.hom
    ((Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map discHom).hom (1 : ℂ)))) h1
  change φ ((Z.map cozipperHom).hom ((Z.map zipperHom).hom _)) = φ _ at h2
  rw [h.cozipper, h.zipper, h.disc] at h2
  have h4 : (2 : ℂ)⁻¹ * 1 = 1 := h2.trans h.disc
  norm_num at h4

/-- On the surface of the open multiplication the free boundary leads from the first factor to the
second, from there to the product and back. -/
theorem order_mul : IsPlanar (l := interval ⊗ interval) (m := interval)
    μ[knowledgeableFrobenius.A] mulSucc :=
  planarGenerators.isPlanar_mulA

/-- The open multiplication is not commutative. -/
theorem mul_ne_braiding_mul : (β_ knowledgeableFrobenius.A knowledgeableFrobenius.A).hom ≫
    μ[knowledgeableFrobenius.A] ≠ μ[knowledgeableFrobenius.A] := by
  intro h
  have hop : IsPlanar ((β_ interval interval).hom ≫ mergeHom) mulOpSucc :=
    planarGenerators.isPlanar_mulOp
  have e : (β_ interval interval).hom ≫ mergeHom = mergeHom := h
  obtain ⟨i⟩ := (e ▸ hop : IsPlanar mergeHom mulOpSucc).nonempty_iso planarGenerators.isPlanar_mulA
  exact absurd (DFunLike.congr_fun i.succ_eq (Sum.inl firstInterval)) (by decide)

end Published3.OpenClosed.KnowledgeableFrobeniusSanity
