import Canon.Frobenius.OpenClosed.BoundaryTheory.Sanity
import Canon.Lemmas.Links3.OpenClosed.SingleBoundary
import Canon.Lemmas.Links3.OpenClosed.States
import Canon.Published3.OpenClosed.BoundaryImage

/-!
# Adjoining the image of a projection: tests

* The new boundary condition is an image of `p`, and `a` is the direct sum of it and of an image of
  `1 - p`.
* The new theory is the only one on the larger category that restricts to the old one.
* In the theory whose open states are the complex `2 × 2` matrices, those of the image of a matrix
  unit are a line.
-/

noncomputable section

namespace Published3.OpenClosed.BoundaryImageSanity

open CategoryTheory Idempotents Limits _root_.OpenClosed Module

universe u v u₁ w

section General

variable {B : Type u} [Category.{v} B] {a : B} (p : a ⟶ a) (hp : p ≫ p = p)

variable {p hp} in
theorem hom_ext {x y : WithImage p hp} {f g : x ⟶ y} (h : f.hom.f = g.hom.f) : f = g :=
  InducedCategory.hom_ext (Karoubi.hom_ext _ _ h)

/-- The old boundary conditions among the new ones. -/
abbrev inclusion : B ⥤ WithImage p hp where
  obj b := (some b : Option B)
  map f := ⟨(toKaroubi B).map f⟩

/-- The image of `p`. -/
abbrev image : WithImage p hp := (none : Option B)

/-- The inclusion of the image into `a`. -/
abbrev imageι : image p hp ⟶ (inclusion p hp).obj a :=
  ⟨⟨p, (congrArg (_ ≫ ·) (Category.comp_id p)).trans hp⟩⟩

/-- The projection of `a` onto the image. -/
abbrev imageπ : (inclusion p hp).obj a ⟶ image p hp :=
  ⟨⟨p, (Category.id_comp _).trans hp⟩⟩

/-- The new object is an image of `p`. -/
theorem image_splits : imageι p hp ≫ imageπ p hp = 𝟙 _ ∧
    imageπ p hp ≫ imageι p hp = (inclusion p hp).map p :=
  ⟨hom_ext hp, hom_ext hp⟩

/-- The morphisms into the image are the morphisms into `a` that `p` fixes. -/
theorem existsUnique_to_image {c : B} (f : c ⟶ a) (hf : f ≫ p = f) :
    ∃! g : (inclusion p hp).obj c ⟶ image p hp, g ≫ imageι p hp = (inclusion p hp).map f := by
  refine ⟨(inclusion p hp).map f ≫ imageπ p hp, hom_ext ?_, fun g hg => ?_⟩
  · change (f ≫ p) ≫ p = f
    rw [hf, hf]
  · rw [← hg, Category.assoc, (image_splits p hp).1, Category.comp_id]

variable {k : Type u₁} [Field k] [Preadditive B] [Linear k B] {C : CommFrobeniusAlgebra.{u₁, w} k}
  (T : BoundaryTheory C B)

/-- The new theory restricts to the old one. -/
theorem isRestriction : T.IsRestriction (adjoinImage T p hp) (inclusion p hp) :=
  ⟨fun _ _ => rfl, fun _ _ => hom_ext ((Category.id_comp _).trans (Category.comp_id _))⟩

/-- The closed states act on the image through their action on `a`. -/
theorem toEnd_image (S : BoundaryTheory C (WithImage p hp)) (c : C) :
    S.toEnd (image p hp) c = imageι p hp ≫ S.toEnd ((inclusion p hp).obj a) c ≫ imageπ p hp := by
  rw [← Category.assoc, ← S.central, Category.assoc, (image_splits p hp).1]
  exact (Category.comp_id _).symm

/-- A theory is determined by its traces and its closed-to-open maps. -/
theorem theory_ext {S T : BoundaryTheory C B}
    (h₁ : ∀ b ψ, S.boundaryTrace b ψ = T.boundaryTrace b ψ)
    (h₂ : ∀ b c, S.toEnd b c = T.toEnd b c) : S = T := by
  have h₃ (b : B) : S.adjoint b = T.adjoint b :=
    BoundaryTheorySanity.adjoint_unique T b _ fun ψ c => by rw [S.adjoint_spec, h₁, h₂]
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := T
  obtain rfl := funext fun b => LinearMap.ext (h₁ b)
  obtain rfl := funext fun b => AlgHom.ext (h₂ b)
  obtain rfl := funext h₃
  rfl

/-- The new theory is the only one that restricts to the old one. -/
theorem eq_adjoinImage (T' : BoundaryTheory C (WithImage p hp))
    (h : T.IsRestriction T' (inclusion p hp)) : T' = adjoinImage T p hp := by
  obtain ⟨hs, hs'⟩ := image_splits p hp
  refine theory_ext (fun x ψ => ?_) fun x c => ?_
  · match x with
    | some b => exact h.1 b ψ.hom.f
    | none =>
      calc T'.boundaryTrace (image p hp) ψ
        _ = T'.boundaryTrace _ ((ψ ≫ imageι p hp) ≫ imageπ p hp) := by
          rw [Category.assoc, hs, Category.comp_id]
        _ = T'.boundaryTrace _ ((inclusion p hp).map ψ.hom.f) := by
          rw [T'.boundaryTrace_comm]
          congr 1
          exact hom_ext ψ.hom.comm
        _ = _ := h.1 a ψ.hom.f
  · match x with
    | some b => exact (h.2 b c).trans ((isRestriction p hp T).2 b c).symm
    | none => rw [toEnd_image, toEnd_image, h.2, (isRestriction p hp T).2]

/-- Where the complementary idempotent has an image `b` already, `a` is the direct sum of the image
of `p` and `b`. -/
theorem exists_isBilimit {b : B} (i : b ⟶ a) (r : a ⟶ b) (h₁ : i ≫ r = 𝟙 b)
    (h₂ : r ≫ i = 𝟙 a - p) :
    ∃ c : BinaryBicone (image p hp) ((inclusion p hp).obj b),
      c.pt = (inclusion p hp).obj a ∧ Nonempty c.IsBilimit := by
  have hr : p ≫ r = 0 := by
    rw [← Category.comp_id r, ← h₁, ← Category.assoc r, h₂, ← Category.assoc, Preadditive.comp_sub,
      Category.comp_id, hp, sub_self, zero_comp]
  have hi : i ≫ p = 0 := by
    rw [← Category.id_comp i, ← h₁, Category.assoc, Category.assoc, ← Category.assoc r, h₂,
      Preadditive.sub_comp, Category.id_comp, hp, sub_self, comp_zero]
  refine ⟨{ pt := (inclusion p hp).obj a
            fst := imageπ p hp
            snd := (inclusion p hp).map r
            inl := imageι p hp
            inr := (inclusion p hp).map i
            inl_fst := (image_splits p hp).1
            inl_snd := hom_ext hr
            inr_fst := hom_ext hi
            inr_snd := hom_ext h₁ }, rfl,
    ⟨isBinaryBilimitOfTotal _ ?_⟩⟩
  refine hom_ext ?_
  change p ≫ p + r ≫ i = 𝟙 a
  rw [hp, h₂, add_sub_cancel]

end General

section Matrices

/-- The boundary condition whose open states are the complex `2 × 2` matrices. -/
abbrev star : SingleObj matrixStates.openAlgebra := SingleObj.star _

/-- The matrix unit `E₀₀`. -/
abbrev corner : star ⟶ star := (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem corner_corner : corner ≫ corner = corner :=
  (Matrix.single_mul_single_same (1 : ℂ) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) 1).trans
    (by rw [one_mul])

/-- The identity of the image of `E₀₀` has trace `1`. -/
theorem boundaryTrace_corner :
    (adjoinImage (singleBoundary matrixStates) corner corner_corner).boundaryTrace
      (image corner corner_corner) (𝟙 _) = 1 :=
  Matrix.trace_single_eq_same (0 : Fin 2) (1 : ℂ)

/-- The open states of the image of `E₀₀` are a line. -/
theorem finrank_corner :
    finrank ℂ (image corner corner_corner ⟶ image corner corner_corner) = 1 := by
  have h := BoundaryTheorySanity.finrank_hom
    (adjoinImage (singleBoundary matrixStates) corner corner_corner)
    (image corner corner_corner) (image corner corner_corner)
  have h₁ : (adjoinImage (singleBoundary matrixStates) corner corner_corner).adjoint
      (image corner corner_corner) (𝟙 _) = (1 : ℂ) :=
    Matrix.trace_single_eq_same (0 : Fin 2) (1 : ℂ)
  rw [h₁] at h
  have h₂ : matrixStates.closedAlgebra.form ((1 : ℂ) * (1 : ℂ)) = 1 := mul_one 1
  exact_mod_cast h.trans h₂

end Matrices

end Published3.OpenClosed.BoundaryImageSanity

end
