/-
Vectors of cylinder pieces glued with themselves.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSpanned

/-!
# Idempotents of cylinders

Two pieces glued along the prism over their common word give a piece of the glued bordism with the
canonical gluing of their spaces at colours of the words.  For one piece of the cylinder of a
word this is a product on its space, read back on the piece along the unitors.  At simple colours
the space is a line, the product of a nonzero vector with itself is not zero, and so the line has
exactly one nonzero idempotent.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.Piece.seamPiece`, `seamGlue`: two glued pieces.
* `ShortProofs.TuraevViroExtended.Pieces.cylinderSeam`, `Piece.selfGlue`: the product.

## Main results

* `Piece.finrank_space_cylinder`: the line.
* `Piece.existsUnique_idempotent`: **the idempotent.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open BordismPresentation.Surfaces (circles)
open scoped TensorProduct DirectSum Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {A₀ : MarkedCurve circle} {κ : CircleColours k C}

/-- The cylinder glued with itself twice is the cylinder: the two unitors. -/
def cylinderSeam (w : FreeMonoidalCategory PUnit.{1}) :
    CollarDiffeo (BordismB.glue (BordismB.glue (BordismB.cylinder (circles w))
      (BordismB.cylinder (circles w))) (BordismB.cylinder (circles w)))
      (BordismB.cylinder (circles w)) :=
  (seamDiffeo (BordismB.cylinder (circles w)) (BordismB.cylinder (circles w))).trans
    (exists_rightUnitorDiffeo (BordismB.cylinder (circles w))).choose

/-- Bilinear maps which make up a bijection of the sum of the tensor products vanish at no pair
of nonzero vectors. -/
theorem apply_ne_zero_of_bijective_toModule {K ι : Type*} [Field K] [DecidableEq ι]
    {V W : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module K (W i)] {U : Type*} [AddCommGroup U] [Module K U]
    (Φ : ∀ i, V i →ₗ[K] W i →ₗ[K] U)
    (h : Bijective (DirectSum.toModule K ι U fun i => TensorProduct.lift (Φ i))) (i : ι) {x : V i}
    {y : W i} (hx : x ≠ 0) (hy : y ≠ 0) : Φ i x y ≠ 0 := by
  intro h0
  have hxy : DirectSum.lof K ι (fun i => V i ⊗[K] W i) i (x ⊗ₜ y) = 0 := h.1 (by
    rw [DirectSum.toModule_lof, TensorProduct.lift.tmul, map_zero, h0])
  have ht : x ⊗ₜ[K] y = 0 := DirectSum.of_injective i (hxy.trans (map_zero _).symm)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hx
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero K hy
  have h' := congrArg (TensorProduct.lift
    (LinearMap.compl₁₂ (LinearMap.mul K K) φ ψ)) ht
  rw [TensorProduct.lift.tmul, map_zero] at h'
  exact mul_ne_zero hφ hψ h'

namespace Piece

section Seam

variable {a b c : FreeMonoidalCategory PUnit.{1}} {f : BordismB (circles a) (circles b)}
  {g : BordismB (circles b) (circles c)} (P : Piece (wordCurve A₀ a) (wordCurve A₀ b) f)
  (Q : Piece (wordCurve A₀ b) (wordCurve A₀ c) g)

/-- Two pieces glued along the prism over the middle word. -/
def seamPiece : Piece (wordCurve A₀ a) (wordCurve A₀ c)
    (BordismB.glue (BordismB.glue f (BordismB.cylinder (circles b))) g) :=
  (exists_isPrismPiece (isGluing_glueL_glueR f (BordismB.cylinder (circles b)))
    (isGluing_glueL_glueR _ g) P Q).choose

/-- The seam piece is glued along the prism. -/
theorem exists_isPrismPiece_seamPiece : ∃ gA gR, IsPrismPiece (seamPiece P Q) P Q
    (glueL _ _ ∘ glueL _ _) (glueR _ _) (glueL _ _ ∘ glueR f (BordismB.cylinder (circles b)))
    gA gR :=
  (exists_isPrismPiece (isGluing_glueL_glueR f (BordismB.cylinder (circles b)))
    (isGluing_glueL_glueR _ g) P Q).choose_spec

/-- The canonical gluing into the seam piece. -/
def seamGlued : Glued.{0} k ⟨r.1, r.2.1⟩ P Q (seamPiece P Q) :=
  (exists_isPrismPiece_seamPiece P Q).choose_spec.choose_spec.glued.{0}
    (isGluing_glueL_glueR f (BordismB.cylinder (circles b))) (isGluing_glueL_glueR _ g) rfl k
    ⟨r.1, r.2.1⟩ r.2.2.1

/-- **The gluing of two pieces at colours of the words.** -/
def seamGlue (X : WordColour κ.Colour a) (z : WordColour κ.Colour b)
    (Y : WordColour κ.Colour c) :
    colourSpace r κ P X z →ₗ[k] colourSpace r κ Q z Y →ₗ[k] colourSpace r κ (seamPiece P Q) X Y :=
  (seamGlued (r := r) P Q).glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
    (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
    fun j => κ.pairing (letterColour b z j)

/-- Over all colours of the middle word the gluing is bijective. -/
theorem bijective_seamGlue [Unique A₀.Letter] [DecidableEq (WordColour κ.Colour b)]
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour c) :
    Bijective (DirectSum.toModule k (WordColour κ.Colour b)
      (colourSpace r κ (seamPiece P Q) X Y)
      fun z => TensorProduct.lift (seamGlue P Q X z Y)) := by
  classical
  have : Fintype ((wordCurve A₀ b).Letter → κ.Colour) := Fintype.ofFinite _
  exact bijective_toModule_comp_equiv (letterColourEquiv κ.Colour b)
    (fun l => TensorProduct.lift ((seamGlued (r := r) P Q).glue (κ.obj ∘ letterColour c Y)
      (κ.dual ∘ l) (κ.obj ∘ l) (κ.dual ∘ letterColour a X) fun j => κ.pairing (l j)))
    ((seamGlued (r := r) P Q).bijective_glue (κ.obj ∘ letterColour c Y)
      (κ.dual ∘ letterColour a X) κ.obj κ.dual κ.pairing κ.bijective_tubeGlue)

/-- The gluing of two nonzero vectors is not zero. -/
theorem seamGlue_ne_zero [Unique A₀.Letter] (X : WordColour κ.Colour a)
    (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c) {x : colourSpace r κ P X z}
    {y : colourSpace r κ Q z Y} (hx : x ≠ 0) (hy : y ≠ 0) : seamGlue P Q X z Y x y ≠ 0 := by
  classical
  exact apply_ne_zero_of_bijective_toModule (fun z => seamGlue P Q X z Y)
    (bijective_seamGlue (r := r) P Q X Y) z hx hy

end Seam

variable {w : FreeMonoidalCategory PUnit.{1}}
  (P : Piece (wordCurve A₀ w) (wordCurve A₀ w) (BordismB.cylinder (circles w)))
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)

/-- **The product on the space of a piece of a cylinder.** -/
def selfGlue (X : WordColour κ.Colour w) :
    colourSpace r κ P X X →ₗ[k] colourSpace r κ P X X →ₗ[k] colourSpace r κ P X X :=
  (seamGlue P P X X X).compr₂
    ((seamPiece P P).valueEquiv k r D P _ _ hD₀ (cylinderSeam w)).toLinearMap

variable [Unique A₀.Letter]
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))

include hdim hobj hdual in
/-- **The space of a piece of a cylinder at a simple colouring is a line.** -/
theorem finrank_space_cylinder (X : WordColour κ.Colour w) :
    Module.finrank k (colourSpace r κ P X X) = 1 := by
  refine (congrArg₂ (fun U W => Module.finrank k (P.space k ⟨r.1, r.2.1⟩ U W))
    (funext fun j => hobj (letterColour w X j))
    (funext fun j => hdual (letterColour w X j))).trans ?_
  exact (finrank_space_symbol k hdim ⟨r.1, r.2.1⟩ (.id w) P (σ₀ ∘ letterColour w X)
    (σ₀ ∘ letterColour w X)).trans (if_pos rfl)

/-- A line with a product which vanishes at no nonzero vector has one nonzero idempotent. -/
theorem existsUnique_idempotent_of_line {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h : Module.finrank K V = 1) (μ : V →ₗ[K] V →ₗ[K] V) (hμ : ∀ x, x ≠ 0 → μ x x ≠ 0) :
    ∃! x, x ≠ 0 ∧ μ x x = x := by
  obtain ⟨e, he, hspan⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c, hc⟩ := hspan (μ e e)
  have hc0 : c ≠ 0 := fun h0 => hμ e he (by rw [← hc, h0, zero_smul])
  refine ⟨c⁻¹ • e, ⟨smul_ne_zero (inv_ne_zero hc0) he, ?_⟩, fun y ⟨hy, hyy⟩ => ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, ← hc, smul_smul]
    rw [inv_mul_cancel₀ hc0, mul_one]
  · obtain ⟨d, rfl⟩ := hspan y
    have hd : d ≠ 0 := fun h0 => hy (by rw [h0, zero_smul])
    simp only [map_smul, LinearMap.smul_apply, ← hc, smul_smul] at hyy
    have := smul_left_injective K he hyy
    rw [show d = c⁻¹ from
      eq_inv_of_mul_eq_one_left (mul_left_cancel₀ hd (this.trans (mul_one d).symm))]

include hdim hobj hdual in
/-- **The idempotent of a cylinder at a simple colouring**: exactly one. -/
theorem existsUnique_idempotent (X : WordColour κ.Colour w) :
    ∃! u : colourSpace r κ P X X, u ≠ 0 ∧ selfGlue P D hD₀ X u u = u :=
  existsUnique_idempotent_of_line (finrank_space_cylinder P hdim σ₀ hobj hdual X) _
    fun _ hx h0 => seamGlue_ne_zero P P X X X hx hx
      (((seamPiece P P).valueEquiv k r D P _ _ hD₀ (cylinderSeam w)).map_eq_zero_iff.1 h0)

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
