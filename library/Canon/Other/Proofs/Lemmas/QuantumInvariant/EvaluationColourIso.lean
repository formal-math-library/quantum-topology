import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.TensorList
import Canon.Other.Proofs.Lemmas.Category.Rigidity.PairingComparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Other.Proofs.QuantumInvariant.Evaluation

/-!
# Evaluation is natural in the colours

Isomorphisms between two colourings of the strands by objects carry the morphism of a diagram for
one colouring to that for the other. In particular a closed diagram has the same morphism for
isomorphic colours.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Isomorphisms on the factors give one on the tensor product of a list. -/
def tensorListMapIso {α : Type w} {f g : α → C} (φ : ∀ a, f a ≅ g a) :
    ∀ l, tensorList f l ≅ tensorList g l
  | [] => Iso.refl _
  | a :: l => tensorIso (φ a) (tensorListMapIso φ l)

lemma tensorListMapIso_hom {α : Type w} {f g : α → C} (φ : ∀ a, f a ≅ g a) :
    ∀ l, (tensorListMapIso φ l).hom = tensorListMap (fun a => (φ a).hom) l
  | [] => rfl
  | a :: l => congrArg ((φ a).hom ⊗ₘ ·) (tensorListMapIso_hom φ l)

lemma tensorListMapIso_append {α : Type w} {f g : α → C} (φ : ∀ a, f a ≅ g a) (l m : List α) :
    (tensorListMapIso φ (l ++ m)).hom ≫ (tensorListAppendIso g l m).hom =
      (tensorListAppendIso f l m).hom ≫
        ((tensorListMapIso φ l).hom ⊗ₘ (tensorListMapIso φ m).hom) := by
  simp only [tensorListMapIso_hom, tensorListMap_append]

lemma conjugate_whiskerLeft {P P' L L' Q Q' R R' S S' : C} {i : P ⟶ L ⊗ Q} {i' : P' ⟶ L' ⊗ Q'}
    {o : R ≅ L ⊗ S} {o' : R' ≅ L' ⊗ S'} {p : P ⟶ P'} {r : R ⟶ R'} {u : L ⟶ L'} {q : Q ⟶ Q'}
    {s : S ⟶ S'} {m : Q ⟶ S} {m' : Q' ⟶ S'} (hi : p ≫ i' = i ≫ (u ⊗ₘ q))
    (ho : r ≫ o'.hom = o.hom ≫ (u ⊗ₘ s)) (hm : m ≫ s = q ≫ m') :
    (i ≫ L ◁ m ≫ o.inv) ≫ r = p ≫ i' ≫ L' ◁ m' ≫ o'.inv := by
  have ho' : o.inv ≫ r = (u ⊗ₘ s) ≫ o'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, ho]
  rw [Category.assoc, Category.assoc, ho', reassoc_of% hi, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hm, Category.id_comp,
    Category.comp_id]

lemma conjugate_whiskerRight {P P' L L' Q Q' R R' S S' : C} {i : P ⟶ Q ⊗ L} {i' : P' ⟶ Q' ⊗ L'}
    {o : R ≅ S ⊗ L} {o' : R' ≅ S' ⊗ L'} {p : P ⟶ P'} {r : R ⟶ R'} {u : L ⟶ L'} {q : Q ⟶ Q'}
    {s : S ⟶ S'} {m : Q ⟶ S} {m' : Q' ⟶ S'} (hi : p ≫ i' = i ≫ (q ⊗ₘ u))
    (ho : r ≫ o'.hom = o.hom ≫ (s ⊗ₘ u)) (hm : m ≫ s = q ≫ m') :
    (i ≫ m ▷ L ≫ o.inv) ≫ r = p ≫ i' ≫ m' ▷ L' ≫ o'.inv := by
  have ho' : o.inv ≫ r = (s ⊗ₘ u) ≫ o'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, ho]
  rw [Category.assoc, Category.assoc, ho', reassoc_of% hi, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hm, Category.id_comp,
    Category.comp_id]

lemma rightUnitor_square {A A' B B' : C} {α : A ⟶ A'} {β : B ⟶ B'} {c : A ⊗ B ⟶ B ⊗ A}
    {c' : A' ⊗ B' ⟶ B' ⊗ A'} (h : c ≫ (β ⊗ₘ α) = (α ⊗ₘ β) ≫ c') :
    (A ◁ (ρ_ B).hom ≫ c ≫ B ◁ (ρ_ A).inv) ≫ (β ⊗ₘ α ⊗ₘ 𝟙 (𝟙_ C)) =
      (α ⊗ₘ β ⊗ₘ 𝟙 (𝟙_ C)) ≫ A' ◁ (ρ_ B').hom ≫ c' ≫ B' ◁ (ρ_ A').inv := by
  simp only [← id_tensorHom, Category.assoc]
  rw [tensorHom_comp_tensorHom, Category.id_comp, tensorHom_id, tensorHom_id,
    ← rightUnitor_inv_naturality, ← Category.comp_id β, ← tensorHom_comp_tensorHom,
    reassoc_of% h, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, rightUnitor_naturality, Category.comp_id]

lemma cup_square {A A' B B' : C} {α : A ⟶ A'} {β : B ⟶ B'} {c : 𝟙_ C ⟶ A ⊗ B}
    {c' : 𝟙_ C ⟶ A' ⊗ B'} (h : c ≫ (α ⊗ₘ β) = c') :
    (c ≫ A ◁ (ρ_ B).inv) ≫ (α ⊗ₘ β ⊗ₘ 𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) ≫ c' ≫ A' ◁ (ρ_ B').inv := by
  subst h
  simp only [← id_tensorHom, Category.assoc, Category.id_comp, tensorHom_comp_tensorHom,
    Category.comp_id, tensorHom_id, ← rightUnitor_inv_naturality]

lemma cap_square {A A' B B' : C} {α : A ⟶ A'} {β : B ⟶ B'} {c : A ⊗ B ⟶ 𝟙_ C}
    {c' : A' ⊗ B' ⟶ 𝟙_ C} (h : (α ⊗ₘ β) ≫ c' = c) :
    (A ◁ (ρ_ B).hom ≫ c) ≫ 𝟙 (𝟙_ C) = (α ⊗ₘ β ⊗ₘ 𝟙 (𝟙_ C)) ≫ A' ◁ (ρ_ B').hom ≫ c' := by
  subst h
  simp only [← id_tensorHom, Category.comp_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, tensorHom_id, rightUnitor_naturality]

variable [RightRigidCategory C]

section Twist

variable [BraidedCategory C] [RibbonCategory C]

open RibbonCategory

lemma leftEvaluation_natural {X Y : C} (e : X ≅ Y) :
    (e.hom ⊗ₘ (rightDualMapIso e.symm).hom) ≫ leftEvaluation Y = leftEvaluation X := by
  simp only [leftEvaluation, ← tensorHom_id]
  rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, twist_naturality,
    ← rightDualMapIso_evaluation e, ← BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

lemma leftCoevaluation_natural {X Y : C} (e : X ≅ Y) :
    leftCoevaluation X ≫ ((rightDualMapIso e.symm).hom ⊗ₘ e.hom) = leftCoevaluation Y := by
  simp only [leftCoevaluation, ← id_tensorHom, Category.assoc]
  rw [tensorHom_comp_tensorHom, Category.id_comp, ← twist_naturality,
    ← coevaluation_rightDualMapIso e, Category.assoc, BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom, Category.comp_id]

end Twist

variable {κ : Type w} {F F' : κ → C}

/-- The isomorphism of the objects of an end induced by isomorphisms of the colours. -/
def endObjectMapIso (e : ∀ c, F c ≅ F' c) : ∀ a : TangleEnd κ, endObject F a ≅ endObject F' a
  | (c, true) => e c
  | (c, false) => rightDualMapIso (e c).symm

/-- The isomorphism of the objects of a line of ends induced by isomorphisms of the colours. -/
abbrev endsObjectMapIso (e : ∀ c, F c ≅ F' c) (s : List (TangleEnd κ)) :
    endsObject F s ≅ endsObject F' s :=
  tensorListMapIso (endObjectMapIso e) s

lemma padEnds_natural (e : ∀ c, F c ≅ F' c) (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    {f : endsObject F s ⟶ endsObject F t} {f' : endsObject F' s ⟶ endsObject F' t}
    (h : f ≫ (endsObjectMapIso e t).hom = (endsObjectMapIso e s).hom ≫ f') :
    padEnds F l r f ≫ (endsObjectMapIso e (l ++ (t ++ r))).hom =
      (endsObjectMapIso e (l ++ (s ++ r))).hom ≫ padEnds F' l r f' :=
  conjugate_whiskerLeft (tensorListMapIso_append _ l (s ++ r)) (tensorListMapIso_append _ l
      (t ++ r))
    (conjugate_whiskerRight (tensorListMapIso_append _ s r) (tensorListMapIso_append _ t r) h)

namespace SlicedTangle

variable [BraidedCategory C] [RibbonCategory C]

omit [RibbonCategory C] in
lemma crossingMap_natural (e : ∀ c, F c ≅ F' c) (a b : TangleEnd κ) (o : Bool) :
    crossingMap F a b o ≫ ((endObjectMapIso e b).hom ⊗ₘ (endObjectMapIso e a).hom) =
      ((endObjectMapIso e a).hom ⊗ₘ (endObjectMapIso e b).hom) ≫ crossingMap F' a b o := by
  cases o
  · simp only [crossingMap]
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, BraidedCategory.braiding_naturality]
  · exact (BraidedCategory.braiding_naturality _ _).symm

lemma cupMap_natural (e : ∀ c, F c ≅ F' c) : ∀ a : TangleEnd κ,
    cupMap F a ≫ ((endObjectMapIso e a).hom ⊗ₘ (endObjectMapIso e a.flip).hom) = cupMap F' a
  | (c, true) => coevaluation_rightDualMapIso (e c)
  | (c, false) => leftCoevaluation_natural (e c)

lemma capMap_natural (e : ∀ c, F c ≅ F' c) : ∀ a : TangleEnd κ,
    ((endObjectMapIso e a).hom ⊗ₘ (endObjectMapIso e a.flip).hom) ≫ capMap F' a = capMap F a
  | (c, true) => leftEvaluation_natural (e c)
  | (c, false) => rightDualMapIso_evaluation (e c)

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)}
  {G' : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F' s ⟶ endsObject F' t)}

lemma Generator.eval_natural (e : ∀ c, F c ≅ F' c)
    (hG : ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
      G box ≫ (endsObjectMapIso e t).hom = (endsObjectMapIso e s).hom ≫ G' box) :
    ∀ g : Generator κ Coupon,
    g.eval F G ≫ (endsObjectMapIso e g.tgt).hom =
      (endsObjectMapIso e g.src).hom ≫ g.eval F' G'
  | .crossing a b o => rightUnitor_square (crossingMap_natural e a b o)
  | .cup a => cup_square (cupMap_natural e a)
  | .cap a => cap_square (capMap_natural e a)
  | .coupon box => hG box

/-- Isomorphic colours give a diagram the same morphism, read through the isomorphisms of its
ends, when they carry the morphisms of the coupons to each other. -/
lemma evalPath_natural (e : ∀ c, F c ≅ F' c)
    (hG : ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
      G box ≫ (endsObjectMapIso e t).hom = (endsObjectMapIso e s).hom ≫ G' box) :
    ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon)) (h : IsPath s w t),
    evalPath F G w h ≫ (endsObjectMapIso e t).hom =
      (endsObjectMapIso e s).hom ≫ evalPath F' G' w h
  | s, t, [], h => by
    obtain rfl : s = t := h
    simp [evalPath]
  | s, t, x :: w, h => by
    obtain ⟨rfl, h₂⟩ := h
    simp only [evalPath, eqToHom_refl, Category.id_comp, Category.assoc,
      evalPath_natural e hG w h₂]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (padEnds_natural e x.left x.right (x.gen.eval_natural e hG))

/-- Isomorphic colours give a diagram without coupons the same morphism, read through the
isomorphisms of its ends. -/
theorem eval_natural (e : ∀ c, F c ≅ F' c) {s t : List (TangleEnd κ)}
    (d : SlicedTangle κ (NoCoupon κ) s t) :
    d.eval F (noCouponMap F) ≫ (endsObjectMapIso e t).hom =
      (endsObjectMapIso e s).hom ≫ d.eval F' (noCouponMap F') :=
  evalPath_natural e (fun _ _ box => nomatch box) d.slices d.isPath

/-- A closed diagram without coupons has the same morphism for isomorphic colours. -/
theorem eval_closed_congr (e : ∀ c, F c ≅ F' c)
    (d : SlicedTangle κ (NoCoupon κ) ([] : List (TangleEnd κ)) []) :
    d.eval F (noCouponMap F) = d.eval F' (noCouponMap F') := by
  have h := eval_natural e d
  exact ((Category.comp_id _).symm.trans h).trans (Category.id_comp _)

end SlicedTangle

end Canon
