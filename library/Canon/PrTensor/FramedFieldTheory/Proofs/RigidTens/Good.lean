/-
Morphisms of pointed objects labelled in `RigidTens`.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Points

/-!
# Good morphisms of pointed objects

In a monoidal category labelled by tensor categories and bimodule categories, a point of an
object is framed when an isomorphism from the label of a cp-rigid tensor category carries the
point of that category to it. A morphism between pointed objects is good when, in such frames, it
is the label of a bimodule category with enough compact projectives. The frames do not matter,
and good morphisms are closed under composition and under products.

* `BraidedDualizability.TensBridge.LabelData.IsFramed`, `IsGood`.
* `IsGood.exists_rep`: the frames do not matter.
* `IsGood.comp`, `IsGood.tensor`: closure.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas

namespace BraidedDualizability.TensBridge.LabelData

variable {k : Type u} [Field k] {H : Type v} [Category.{v} H] [MonoidalCategory H]
  (L : LabelData k H) {x y z : H} {p : 𝟙_ H ⟶ x} {q : 𝟙_ H ⟶ y} {r : 𝟙_ H ⟶ z}

/-- A frame of a pointed object: a cp-rigid tensor category labelling it, point to point. -/
structure Frame (p : 𝟙_ H ⟶ x) where
  /-- The tensor category. -/
  cat : TensCat k
  isCpRigid : IsCpRigid k cat.carrier
  /-- The identification. -/
  iso : L.obj cat ≅ x
  point_iso : L.point cat ≫ iso.hom = p

/-- A point has a frame. -/
def IsFramed (p : 𝟙_ H ⟶ x) : Prop :=
  Nonempty (L.Frame p)

/-- In some frames of the two pointed objects the morphism is the label of a bimodule category
with enough compact projectives. -/
def IsGood (p : 𝟙_ H ⟶ x) (q : 𝟙_ H ⟶ y) (f : x ⟶ y) : Prop :=
  ∃ (a : L.Frame p) (b : L.Frame q) (M : BimodCatB a.cat b.cat),
    IsRigidTensOneCell M ∧ a.iso.hom ≫ f = L.hom M ≫ b.iso.hom

variable {L}

theorem IsGood.source {f : x ⟶ y} (h : L.IsGood p q f) : L.IsFramed p :=
  ⟨h.choose⟩

theorem IsGood.target {f : x ⟶ y} (h : L.IsGood p q f) : L.IsFramed q :=
  ⟨h.choose_spec.choose⟩

variable (L)

/-- The composite of the labels of two cells of `RigidTens` is the label of one. -/
theorem exists_rigid_comp {A B C : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C}
    (hM : IsRigidTensOneCell M) (hN : IsRigidTensOneCell N) :
    ∃ Q : BimodCatB A C, IsRigidTensOneCell Q ∧ L.hom Q = L.hom M ≫ L.hom N := by
  obtain ⟨Q, ⟨c⟩⟩ := exists_bimodComposite M N
  exact ⟨Q, isRigidTensOneCell_composite c hM hN, L.hom_composite c⟩

variable {L}

/-- Two frames of one point differ by the label of a cell of `RigidTens`. -/
theorem Frame.exists_change (a b : L.Frame p) :
    ∃ N : BimodCatB a.cat b.cat, IsRigidTensOneCell N ∧ L.hom N = a.iso.hom ≫ b.iso.inv :=
  L.exists_rigid_of_point a.isCpRigid b.isCpRigid
    (by rw [← cancel_mono b.iso.hom]; simp [a.point_iso, b.point_iso])

/-- A good morphism is labelled in `RigidTens` in all frames. -/
theorem IsGood.exists_rep {f : x ⟶ y} (h : L.IsGood p q f) (a : L.Frame p) (b : L.Frame q) :
    ∃ M : BimodCatB a.cat b.cat, IsRigidTensOneCell M ∧ a.iso.hom ≫ f = L.hom M ≫ b.iso.hom := by
  obtain ⟨a', b', M, hM, e⟩ := h
  obtain ⟨N, hN, eN⟩ := a.exists_change a'
  obtain ⟨N', hN', eN'⟩ := b'.exists_change b
  obtain ⟨Q, hQ, eQ⟩ := L.exists_rigid_comp hN hM
  obtain ⟨Q', hQ', eQ'⟩ := L.exists_rigid_comp hQ hN'
  refine ⟨Q', hQ', ?_⟩
  rw [eQ', eQ, eN, eN']
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← e, Iso.inv_hom_id_assoc]

/-- Good morphisms are closed under composition. -/
theorem IsGood.comp {f : x ⟶ y} {g : y ⟶ z} (hf : L.IsGood p q f) (hg : L.IsGood q r g) :
    L.IsGood p r (f ≫ g) := by
  obtain ⟨a, b, M, hM, e⟩ := hf
  obtain ⟨c⟩ := hg.target
  obtain ⟨N, hN, e'⟩ := hg.exists_rep b c
  obtain ⟨Q, hQ, eQ⟩ := L.exists_rigid_comp hM hN
  exact ⟨a, c, Q, hQ, by rw [reassoc_of% e, e', eQ, Category.assoc]⟩

/-- The identity of a framed point is good. -/
theorem IsFramed.isGood_id (h : L.IsFramed p) : L.IsGood p p (𝟙 x) := by
  obtain ⟨a⟩ := h
  exact ⟨a, a, BimodCatB.regular a.cat,
    ⟨a.isCpRigid, a.isCpRigid, a.isCpRigid.hasEnoughCompactProjectives⟩,
    by rw [L.hom_regular, Category.comp_id, Category.id_comp]⟩

/-- A frame moves along an isomorphism. -/
abbrev Frame.map (a : L.Frame p) (e : x ≅ y) : L.Frame (p ≫ e.hom) :=
  ⟨a.cat, a.isCpRigid, a.iso ≪≫ e, by rw [Iso.trans_hom, reassoc_of% a.point_iso]⟩

/-- An isomorphism is good between a framed point and its image. -/
theorem IsFramed.isGood_iso (h : L.IsFramed p) (e : x ≅ y) : L.IsGood p (p ≫ e.hom) e.hom := by
  obtain ⟨a⟩ := h
  exact ⟨a, a.map e, BimodCatB.regular a.cat,
    ⟨a.isCpRigid, a.isCpRigid, a.isCpRigid.hasEnoughCompactProjectives⟩,
    by rw [L.hom_regular]; exact (Category.id_comp _).symm⟩

/-- The inverse of an isomorphism is good between the image of a framed point and it. -/
theorem IsFramed.isGood_iso_inv (h : L.IsFramed p) (e : x ≅ y) :
    L.IsGood (p ≫ e.hom) p e.inv := by
  obtain ⟨a⟩ := h
  exact ⟨a.map e, a, BimodCatB.regular a.cat,
    ⟨a.isCpRigid, a.isCpRigid, a.isCpRigid.hasEnoughCompactProjectives⟩,
    by rw [L.hom_regular]; simp⟩

/-- The identity is a frame of the unit. -/
def unitFrame : L.Frame (𝟙 (𝟙_ H)) :=
  ⟨(BrTensCat.vect k).toTensCat, isCpRigid_moduleCat k, L.unitIso.symm,
    by rw [L.point_vect]; exact Iso.hom_inv_id _⟩

/-- The unit is framed. -/
theorem isFramed_unit : L.IsFramed (𝟙 (𝟙_ H)) :=
  ⟨unitFrame⟩

/-- The product of two frames over a product of their tensor categories. -/
abbrev Frame.tensor {p : 𝟙_ H ⟶ x} {q : 𝟙_ H ⟶ y} (a : L.Frame p) (b : L.Frame q) {E : TensCat k}
    (P : TensCat.Product a.cat b.cat E) : L.Frame (tensorPoint p q) :=
  ⟨E, (rigidTens k).obj_product P a.isCpRigid b.isCpRigid,
    L.pointedProduct P ≪≫ tensorIso a.iso b.iso, by
    rw [Iso.trans_hom, reassoc_of% L.point_comp_pointedProduct P, tensorPoint, tensorPoint]
    simp [tensorHom_comp_tensorHom, a.point_iso, b.point_iso]⟩

/-- Products of framed points are framed. -/
theorem IsFramed.tensor (hp : L.IsFramed p) (hq : L.IsFramed q) :
    L.IsFramed (tensorPoint p q) := by
  obtain ⟨a⟩ := hp
  obtain ⟨b⟩ := hq
  obtain ⟨E, ⟨P⟩⟩ := exists_tensProduct a.cat b.cat
  exact ⟨a.tensor b P⟩

/-- Good morphisms are closed under products. -/
theorem IsGood.tensor {x' y' : H} {p' : 𝟙_ H ⟶ x'} {q' : 𝟙_ H ⟶ y'} {f : x ⟶ y} {g : x' ⟶ y'}
    (hf : L.IsGood p q f) (hg : L.IsGood p' q' g) :
    L.IsGood (tensorPoint p p') (tensorPoint q q') (f ⊗ₘ g) := by
  obtain ⟨a, b, M, hM, e⟩ := hf
  obtain ⟨a', b', N, hN, e'⟩ := hg
  obtain ⟨E, ⟨P⟩⟩ := exists_tensProduct a.cat a'.cat
  obtain ⟨F, ⟨P'⟩⟩ := exists_tensProduct b.cat b'.cat
  obtain ⟨Q, ⟨eQ⟩⟩ := exists_externalProduct M N P P'
  refine ⟨a.tensor a' P, b.tensor b' P', Q, isRigidTensOneCell_product eQ hM hN, ?_⟩
  simp only [Frame.tensor, Iso.trans_hom, tensorIso_hom, Category.assoc,
    tensorHom_comp_tensorHom, e, e']
  rw [← tensorHom_comp_tensorHom, ← Category.assoc, L.pointedProduct_natural eQ,
    Category.assoc]

end BraidedDualizability.TensBridge.LabelData

end
