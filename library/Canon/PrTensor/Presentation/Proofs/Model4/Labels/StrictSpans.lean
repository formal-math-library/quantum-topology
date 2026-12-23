import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowSpans
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.TriangleCells

/-!
# Natural spans of composition from strict triangles

Let `φ : G ⟶ W` map to a complete space. Strict triangles of `G`, morphisms between them and
morphisms between these, all with prescribed faces, make the composition witnesses of `W` a
natural span for the images of the faces: for arrows, for the arrows between them in the spaces
of all arrows, and one dimension further up. The images have names of their own, so that the spaces
of arrows between them are compared without unfolding the images.

## Main definitions and results

* `BraidedDualizability.BrTensModel.isNaturalSpan_strictHoms_two`, `isNaturalSpan_strictHoms_three`,
  `isNaturalSpan_strictCells`: spans from strict morphisms of witnesses over any square.
* `BraidedDualizability.BrTensModel.isNaturalSpan_triangles`,
  `isNaturalSpan_triangleHoms`, `isNaturalSpan_triangleCells`: spans from strict triangles in
  dimension four.
* `isNaturalSpan_triangles_two`, `isNaturalSpan_triangles_three`,
  `isNaturalSpan_triangleHoms_three`: the first two in lower dimensions.

All indices are numerals, so that no symbolic index, specialised later, has to be compared with
a numeral inside iterated spaces of arrows; the index of a space whose arrows are taken again is
written as a successor.
-/

universe v

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom mapCell₁ mapCell₂ mapCell₃ faceMap cell cell₃ cell₄
  Simplices IsComposite)
open PrTensor.BrTensPresentation (IsNaturalSpan arrowsOver)
open TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.BrTensModel

/-- Equal objects of a complete space are equivalent. -/
theorem isEquivalentObj_of_eq {n : ℕ} {V : NUpleSimplicialSpace.{v} n}
    (hV : IsCompleteNFoldSegal V) {a b : V.Obj} (h : a = b) : IsEquivalentObj V a b :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal hV _ _).2 (congrArg SSet.π₀.mk h)

section Squares

variable {n : ℕ} {T A P W : NUpleSimplicialSpace.{v} (n + 1)} {α : T ⟶ A} {s t : T.Obj}
  {a b : A.Obj} {p : T ⟶ P} {π : P ⟶ W}

/-- Over a square, and a map of its target, the strict morphisms between two objects of the corner
give a square of spaces of all arrows. -/
theorem strictOverSquare {Y : NUpleSimplicialSpace.{v} (n + 1)} {ψ : A ⟶ Y} {φ : Y ⟶ W}
    (e : p ≫ π = α ≫ ψ ≫ φ) (ha : objMap α s = a) (hb : objMap α t = b) :
    (homToMap p s t ≫ homSpaceArrow P (objMap p s) (objMap p t)) ≫ (curryMap π).app (op ⦋1⦌) =
      strictFace α ha hb ≫ homToMap ψ a b ≫
        arrowsOver φ (objMap ψ a) (objMap ψ b) := by
  refine (strictSquare e ha hb).trans (congrArg (strictFace α ha hb ≫ ·) ?_)
  have h : homSpaceMap ψ a b ≫ homSpaceMap φ (objMap ψ a) (objMap ψ b) ≫
        homSpaceArrow W (objMap φ (objMap ψ a)) (objMap φ (objMap ψ b)) =
      homSpaceMap ψ a b ≫ homSpaceArrow Y (objMap ψ a) (objMap ψ b) ≫
        (curryMap φ).app (op ⦋1⦌) := by
    refine congrArg (homSpaceMap ψ a b ≫ ·) ?_
    rw [← homSpaceMapOfEq_rfl]
    exact homSpaceMapOfEq_homSpaceArrow φ rfl rfl
  refine (congrArg (fun f => (homTo A a b ≫ f) ≫ homSpaceArrow W _ _)
    (homSpaceMap_comp ψ φ a b)).trans ?_
  exact ((Category.assoc _ _ _).trans
    (congrArg (homTo A a b ≫ ·) ((Category.assoc _ _ _).trans h))).trans
      (Category.assoc _ _ _).symm

end Squares

section Witness

variable {n : ℕ} {G W : NUpleSimplicialSpace.{v} (n + 1)} (φ : G ⟶ W) (x y z : G.Obj)

/-- The witness of a strict triangle along a map. -/
def triWitness : triSpace x y z ⟶ W.compSpace (objMap φ x) (objMap φ y) (objMap φ z) :=
  triTo x y z ≫ compSpaceMap φ x y z

/-- The first side of the witness of a strict triangle is its face. -/
theorem triWitness_first :
    triWitness φ x y z ≫ W.compFirst (objMap φ x) (objMap φ y) (objMap φ z) =
      triFace₂ x y z ≫ homToMap φ x y := by
  rw [triWitness, Category.assoc, compSpaceMap_comp_compFirst, ← Category.assoc,
    triTo_comp_compFirst, Category.assoc]
  rfl

/-- The second side of the witness of a strict triangle is its face. -/
theorem triWitness_second :
    triWitness φ x y z ≫ W.compSecond (objMap φ x) (objMap φ y) (objMap φ z) =
      triFace₀ x y z ≫ homToMap φ y z := by
  rw [triWitness, Category.assoc, compSpaceMap_comp_compSecond, ← Category.assoc,
    triTo_comp_compSecond, Category.assoc]
  rfl

/-- The long side of the witness of a strict triangle is its face. -/
theorem triWitness_composite :
    triWitness φ x y z ≫ W.compComposite (objMap φ x) (objMap φ y) (objMap φ z) =
      triFace₁ x y z ≫ homToMap φ x z := by
  rw [triWitness, Category.assoc, compSpaceMap_comp_compComposite, ← Category.assoc,
    triTo_comp_compComposite, Category.assoc]
  rfl

end Witness

section Named

variable {n : ℕ} {G W : NUpleSimplicialSpace.{v} (n + 1)} (φ : G ⟶ W) {x y z : G.Obj}
  {x' y' z' : W.Obj}

/-- Strict triangles give witnesses of composition between named images, over their faces. -/
theorem exists_triWitness (hx : MapsObj φ x x') (hy : MapsObj φ y y') (hz : MapsObj φ z z') :
    ∃ p : triSpace x y z ⟶ W.compSpace x' y' z',
      p ≫ W.compFirst x' y' z' = triFace₂ x y z ≫ homToMapOfEq φ hx hy ∧
      p ≫ W.compSecond x' y' z' = triFace₀ x y z ≫ homToMapOfEq φ hy hz ∧
      p ≫ W.compComposite x' y' z' = triFace₁ x y z ≫ homToMapOfEq φ hx hz := by
  subst hx hy hz
  exact ⟨triWitness φ x y z, triWitness_first φ x y z, triWitness_second φ x y z,
    triWitness_composite φ x y z⟩

end Named

section Strict

variable {n : ℕ} {Q P A' B' C' Y₁ Y₂ Y₃ A B C : NUpleSimplicialSpace.{v} (n + 1)} {p : Q ⟶ P}
  {π₁ : P ⟶ A} {π₂ : P ⟶ B} {π₃ : P ⟶ C} {α : Q ⟶ A'} {β : Q ⟶ B'} {γ : Q ⟶ C'}
  {T : Type*} {S : T → T → Type*} {t : T → Q.Obj} {a : T → A'.Obj} {b : T → B'.Obj}
  {c : T → C'.Obj} {Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object}
  {Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object}
  {Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object}

/-- Strict witnesses with given faces, and strict morphisms between them, make a natural span over
the named images of the faces. -/
theorem isNaturalSpan_of_strict {ψ₁ : A' ⟶ A} {ψ₂ : B' ⟶ B} {ψ₃ : C' ⟶ C}
    (e₁ : p ≫ π₁ = α ≫ ψ₁) (e₂ : p ≫ π₂ = β ≫ ψ₂) (e₃ : p ≫ π₃ = γ ≫ ψ₃)
    (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B) (hC : IsCompleteNFoldSegal C)
    {gA : T → A.Obj} {gB : T → B.Obj} {gC : T → C.Obj}
    {nA : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' → (B.homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' → (C.homSpace (gC τ) (gC τ')).Obj}
    (ha : ∀ τ, objMap α (t τ) = a τ) (hb : ∀ τ, objMap β (t τ) = b τ)
    (hc : ∀ τ, objMap γ (t τ) = c τ) (eA : ∀ τ, MapsObj ψ₁ (a τ) (gA τ))
    (eB : ∀ τ, MapsObj ψ₂ (b τ) (gB τ)) (eC : ∀ τ, MapsObj ψ₃ (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'), MapsObj (homToMapOfEq ψ₁ (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'), MapsObj (homToMapOfEq ψ₂ (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'), MapsObj (homToMapOfEq ψ₃ (eC τ) (eC τ')) (Fc s) (nC s))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ w : (Hom (t τ) (t τ')).Object,
      mapCell₁ α w.1 = (Fa s).1 ∧ mapCell₁ β w.1 = (Fb s).1 ∧ mapCell₁ γ w.1 = (Fc s).1) :
    IsNaturalSpan π₁ π₂ π₃ (T := T) (S := S) (fun τ => (gA τ, gB τ, gC τ))
      (fun s => (nA s, nB s, nC s)) := by
  refine isNaturalSpan_of_squares e₁ e₂ e₃ hA hB hC t a b c ha hb hc eA eB eC fun {τ τ'} s => ?_
  obtain ⟨w, h₁, h₂, h₃⟩ := hs s
  exact ⟨objMap (homTo _ _ _) w,
    isEquivalentObj_of_eq (isCompleteNFoldSegal_homSpace hA _ _)
      ((congrArg (objMap (homSpaceMapOfEq ψ₁ (eA τ) (eA τ')))
        (objMap_homSpaceMapOfEq_homTo α (ha τ) (ha τ') w (Fa s) h₁)).trans (dA s)),
    isEquivalentObj_of_eq (isCompleteNFoldSegal_homSpace hB _ _)
      ((congrArg (objMap (homSpaceMapOfEq ψ₂ (eB τ) (eB τ')))
        (objMap_homSpaceMapOfEq_homTo β (hb τ) (hb τ') w (Fb s) h₂)).trans (dB s)),
    isEquivalentObj_of_eq (isCompleteNFoldSegal_homSpace hC _ _)
      ((congrArg (objMap (homSpaceMapOfEq ψ₃ (eC τ) (eC τ')))
        (objMap_homSpaceMapOfEq_homTo γ (hc τ) (hc τ') w (Fc s) h₃)).trans (dC s))⟩

/-- The same over factored maps, for the images of the named ones along the second factors. -/
theorem isNaturalSpan_of_strict_factored {ψ₁ : A' ⟶ Y₁} {ψ₂ : B' ⟶ Y₂} {ψ₃ : C' ⟶ Y₃}
    {φ₁ : Y₁ ⟶ A} {φ₂ : Y₂ ⟶ B} {φ₃ : Y₃ ⟶ C} (e₁ : p ≫ π₁ = α ≫ ψ₁ ≫ φ₁)
    (e₂ : p ≫ π₂ = β ≫ ψ₂ ≫ φ₂) (e₃ : p ≫ π₃ = γ ≫ ψ₃ ≫ φ₃) (hA : IsCompleteNFoldSegal A)
    (hB : IsCompleteNFoldSegal B) (hC : IsCompleteNFoldSegal C)
    {gA : T → Y₁.Obj} {gB : T → Y₂.Obj} {gC : T → Y₃.Obj}
    {nA : ∀ {τ τ' : T}, S τ τ' → (Y₁.homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' → (Y₂.homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' → (Y₃.homSpace (gC τ) (gC τ')).Obj}
    (ha : ∀ τ, objMap α (t τ) = a τ) (hb : ∀ τ, objMap β (t τ) = b τ)
    (hc : ∀ τ, objMap γ (t τ) = c τ) (eA : ∀ τ, MapsObj ψ₁ (a τ) (gA τ))
    (eB : ∀ τ, MapsObj ψ₂ (b τ) (gB τ)) (eC : ∀ τ, MapsObj ψ₃ (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'), MapsObj (homToMapOfEq ψ₁ (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'), MapsObj (homToMapOfEq ψ₂ (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'), MapsObj (homToMapOfEq ψ₃ (eC τ) (eC τ')) (Fc s) (nC s))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ w : (Hom (t τ) (t τ')).Object,
      mapCell₁ α w.1 = (Fa s).1 ∧ mapCell₁ β w.1 = (Fb s).1 ∧ mapCell₁ γ w.1 = (Fc s).1) :
    IsNaturalSpan π₁ π₂ π₃ (T := T) (S := S)
      (fun τ => (objMap φ₁ (gA τ), objMap φ₂ (gB τ), objMap φ₃ (gC τ)))
      (fun s => (objMap (homSpaceMap φ₁ _ _) (nA s), objMap (homSpaceMap φ₂ _ _) (nB s),
        objMap (homSpaceMap φ₃ _ _) (nC s))) := by
  refine isNaturalSpan_of_factored e₁ e₂ e₃ hA hB hC t a b c ha hb hc eA eB eC fun {τ τ'} s => ?_
  obtain ⟨w, h₁, h₂, h₃⟩ := hs s
  exact ⟨objMap (homTo _ _ _) w,
    (congrArg (objMap (homSpaceMapOfEq ψ₁ (eA τ) (eA τ')))
      (objMap_homSpaceMapOfEq_homTo α (ha τ) (ha τ') w (Fa s) h₁)).trans (dA s),
    (congrArg (objMap (homSpaceMapOfEq ψ₂ (eB τ) (eB τ')))
      (objMap_homSpaceMapOfEq_homTo β (hb τ) (hb τ') w (Fb s) h₂)).trans (dB s),
    (congrArg (objMap (homSpaceMapOfEq ψ₃ (eC τ) (eC τ')))
      (objMap_homSpaceMapOfEq_homTo γ (hc τ) (hc τ') w (Fc s) h₃)).trans (dC s)⟩

end Strict

/-- Strict triangles, and strict morphisms between them, make composition a natural span over the
named images of their faces. -/
theorem isNaturalSpan_triangles {G W : NUpleSimplicialSpace.{v} 4} {φ : G ⟶ W}
    (hW : IsCompleteNFoldSegal W) {x y z : G.Obj} {x' y' z' : W.Obj} (hx : MapsObj φ x x')
    (hy : MapsObj φ y y') (hz : MapsObj φ z z') {T : Type*} {S : T → T → Type*}
    {a : T → (Hom x y).Object} {b : T → (Hom y z).Object} {c : T → (Hom x z).Object}
    {Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object}
    {Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object}
    {Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object}
    {gA : T → Obj (n := 2 + 1) (W.homSpace x' y')} {gB : T → Obj (n := 2 + 1) (W.homSpace y' z')}
    {gC : T → Obj (n := 2 + 1) (W.homSpace x' z')}
    {nA : ∀ {τ τ' : T}, S τ τ' → ((W.homSpace x' y').homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' → ((W.homSpace y' z').homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' → ((W.homSpace x' z').homSpace (gC τ) (gC τ')).Obj}
    (eA : ∀ τ, MapsObj (n := 2 + 1) (homToMapOfEq φ hx hy) (a τ) (gA τ))
    (eB : ∀ τ, MapsObj (n := 2 + 1) (homToMapOfEq φ hy hz) (b τ) (gB τ))
    (eC : ∀ τ, MapsObj (n := 2 + 1) (homToMapOfEq φ hx hz) (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq φ hx hy) (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq φ hy hz) (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq φ hx hz) (eC τ) (eC τ')) (Fc s) (nC s))
    (σ : T → Simplices G 2) (hσ : ∀ τ, IsComposite (a τ) (b τ) (c τ) (σ τ))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ ω : (Hom (σ τ) (σ τ')).Object,
      mapCell₁ (faceMap G 2) ω.1 = cell (Fa s) ∧ mapCell₁ (faceMap G 0) ω.1 = cell (Fb s) ∧
        mapCell₁ (faceMap G 1) ω.1 = cell (Fc s)) :
    IsNaturalSpan (W.compFirst x' y' z') (W.compSecond x' y' z') (W.compComposite x' y' z')
      (T := T) (S := S) (fun τ => (gA τ, gB τ, gC τ)) (fun s => (nA s, nB s, nC s)) := by
  obtain ⟨p, e₁, e₂, e₃⟩ := exists_triWitness φ hx hy hz
  refine isNaturalSpan_of_strict e₁ e₂ e₃ (isCompleteNFoldSegal_homSpace hW _ _)
    (isCompleteNFoldSegal_homSpace hW _ _) (isCompleteNFoldSegal_homSpace hW _ _)
    (t := fun τ => triObj (σ τ) (hσ τ)) (fun τ => objMap_triFace₂_triObj _ (hσ τ))
    (fun τ => objMap_triFace₀_triObj _ (hσ τ)) (fun τ => objMap_triFace₁_triObj _ (hσ τ)) eA eB eC
    dA dB dC fun {τ τ'} s => ?_
  obtain ⟨ω, h₂, h₀, h₁⟩ := hs s
  obtain ⟨w, -, h⟩ := exists_triHom (triObj (σ τ) (hσ τ)) (triObj (σ τ') (hσ τ')) ω h₂ h₀ h₁
  exact ⟨w, h⟩

/-- `isNaturalSpan_triangles` in dimension three. -/
theorem isNaturalSpan_triangles_three {G W : NUpleSimplicialSpace.{v} 3} {φ : G ⟶ W}
    (hW : IsCompleteNFoldSegal W) {x y z : G.Obj} {x' y' z' : W.Obj} (hx : MapsObj φ x x')
    (hy : MapsObj φ y y') (hz : MapsObj φ z z') {T : Type*} {S : T → T → Type*}
    {a : T → (Hom x y).Object} {b : T → (Hom y z).Object} {c : T → (Hom x z).Object}
    {Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object}
    {Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object}
    {Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object}
    {gA : T → Obj (n := 1 + 1) (W.homSpace x' y')} {gB : T → Obj (n := 1 + 1) (W.homSpace y' z')}
    {gC : T → Obj (n := 1 + 1) (W.homSpace x' z')}
    {nA : ∀ {τ τ' : T}, S τ τ' → ((W.homSpace x' y').homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' → ((W.homSpace y' z').homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' → ((W.homSpace x' z').homSpace (gC τ) (gC τ')).Obj}
    (eA : ∀ τ, MapsObj (n := 1 + 1) (homToMapOfEq φ hx hy) (a τ) (gA τ))
    (eB : ∀ τ, MapsObj (n := 1 + 1) (homToMapOfEq φ hy hz) (b τ) (gB τ))
    (eC : ∀ τ, MapsObj (n := 1 + 1) (homToMapOfEq φ hx hz) (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq φ hx hy) (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq φ hy hz) (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq φ hx hz) (eC τ) (eC τ')) (Fc s) (nC s))
    (σ : T → Simplices G 2) (hσ : ∀ τ, IsComposite (a τ) (b τ) (c τ) (σ τ))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ ω : (Hom (σ τ) (σ τ')).Object,
      mapCell₁ (faceMap G 2) ω.1 = cell (Fa s) ∧ mapCell₁ (faceMap G 0) ω.1 = cell (Fb s) ∧
        mapCell₁ (faceMap G 1) ω.1 = cell (Fc s)) :
    IsNaturalSpan (W.compFirst x' y' z') (W.compSecond x' y' z') (W.compComposite x' y' z')
      (T := T) (S := S) (fun τ => (gA τ, gB τ, gC τ)) (fun s => (nA s, nB s, nC s)) := by
  obtain ⟨p, e₁, e₂, e₃⟩ := exists_triWitness φ hx hy hz
  refine isNaturalSpan_of_strict e₁ e₂ e₃ (isCompleteNFoldSegal_homSpace hW _ _)
    (isCompleteNFoldSegal_homSpace hW _ _) (isCompleteNFoldSegal_homSpace hW _ _)
    (t := fun τ => triObj (σ τ) (hσ τ)) (fun τ => objMap_triFace₂_triObj _ (hσ τ))
    (fun τ => objMap_triFace₀_triObj _ (hσ τ)) (fun τ => objMap_triFace₁_triObj _ (hσ τ)) eA eB eC
    dA dB dC fun {τ τ'} s => ?_
  obtain ⟨ω, h₂, h₀, h₁⟩ := hs s
  obtain ⟨w, -, h⟩ := exists_triHom (triObj (σ τ) (hσ τ)) (triObj (σ τ') (hσ τ')) ω h₂ h₀ h₁
  exact ⟨w, h⟩

/-- `isNaturalSpan_triangles` in dimension two. -/
theorem isNaturalSpan_triangles_two {G W : NUpleSimplicialSpace.{v} 2} {φ : G ⟶ W}
    (hW : IsCompleteNFoldSegal W) {x y z : G.Obj} {x' y' z' : W.Obj} (hx : MapsObj φ x x')
    (hy : MapsObj φ y y') (hz : MapsObj φ z z') {T : Type*} {S : T → T → Type*}
    {a : T → (Hom x y).Object} {b : T → (Hom y z).Object} {c : T → (Hom x z).Object}
    {Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object}
    {Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object}
    {Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object}
    {gA : T → Obj (n := 0 + 1) (W.homSpace x' y')} {gB : T → Obj (n := 0 + 1) (W.homSpace y' z')}
    {gC : T → Obj (n := 0 + 1) (W.homSpace x' z')}
    {nA : ∀ {τ τ' : T}, S τ τ' → ((W.homSpace x' y').homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' → ((W.homSpace y' z').homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' → ((W.homSpace x' z').homSpace (gC τ) (gC τ')).Obj}
    (eA : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq φ hx hy) (a τ) (gA τ))
    (eB : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq φ hy hz) (b τ) (gB τ))
    (eC : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq φ hx hz) (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq φ hx hy) (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq φ hy hz) (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq φ hx hz) (eC τ) (eC τ')) (Fc s) (nC s))
    (σ : T → Simplices G 2) (hσ : ∀ τ, IsComposite (a τ) (b τ) (c τ) (σ τ))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ ω : (Hom (σ τ) (σ τ')).Object,
      mapCell₁ (faceMap G 2) ω.1 = cell (Fa s) ∧ mapCell₁ (faceMap G 0) ω.1 = cell (Fb s) ∧
        mapCell₁ (faceMap G 1) ω.1 = cell (Fc s)) :
    IsNaturalSpan (W.compFirst x' y' z') (W.compSecond x' y' z') (W.compComposite x' y' z')
      (T := T) (S := S) (fun τ => (gA τ, gB τ, gC τ)) (fun s => (nA s, nB s, nC s)) := by
  obtain ⟨p, e₁, e₂, e₃⟩ := exists_triWitness φ hx hy hz
  refine isNaturalSpan_of_strict e₁ e₂ e₃ (isCompleteNFoldSegal_homSpace hW _ _)
    (isCompleteNFoldSegal_homSpace hW _ _) (isCompleteNFoldSegal_homSpace hW _ _)
    (t := fun τ => triObj (σ τ) (hσ τ)) (fun τ => objMap_triFace₂_triObj _ (hσ τ))
    (fun τ => objMap_triFace₀_triObj _ (hσ τ)) (fun τ => objMap_triFace₁_triObj _ (hσ τ)) eA eB eC
    dA dB dC fun {τ τ'} s => ?_
  obtain ⟨ω, h₂, h₀, h₁⟩ := hs s
  obtain ⟨w, -, h⟩ := exists_triHom (triObj (σ τ) (hσ τ)) (triObj (σ τ') (hσ τ')) ω h₂ h₀ h₁
  exact ⟨w, h⟩

/-- Over a square of witnesses in dimension two, strict morphisms between two witnesses with given
faces, and morphisms between these, make a natural span in the spaces of all arrows, over the named
images of the faces. -/
theorem isNaturalSpan_strictHoms_two {Q P A' B' C' A B C : NUpleSimplicialSpace.{v} 2}
    {p : Q ⟶ P} {π₁ : P ⟶ A} {π₂ : P ⟶ B} {π₃ : P ⟶ C} {α : Q ⟶ A'} {β : Q ⟶ B'}
    {γ : Q ⟶ C'} {ψ₁ : A' ⟶ A} {ψ₂ : B' ⟶ B} {ψ₃ : C' ⟶ C} (e₁ : p ≫ π₁ = α ≫ ψ₁)
    (e₂ : p ≫ π₂ = β ≫ ψ₂) (e₃ : p ≫ π₃ = γ ≫ ψ₃) (hA : IsCompleteNFoldSegal A)
    (hB : IsCompleteNFoldSegal B) (hC : IsCompleteNFoldSegal C) {s t : Q.Obj} {f f₁ : A'.Obj}
    {g g₁ : B'.Obj} {h h₁ : C'.Obj} {f' f₁' : Obj (n := 1 + 1) A}
    {g' g₁' : Obj (n := 1 + 1) B} {h' h₁' : Obj (n := 1 + 1) C}
    (ea : objMap α s = f) (ea₁ : objMap α t = f₁) (eb : objMap β s = g) (eb₁ : objMap β t = g₁)
    (ec : objMap γ s = h) (ec₁ : objMap γ t = h₁) (hf : MapsObj (n := 1 + 1) ψ₁ f f')
    (hf₁ : MapsObj (n := 1 + 1) ψ₁ f₁ f₁') (hg : MapsObj (n := 1 + 1) ψ₂ g g')
    (hg₁ : MapsObj (n := 1 + 1) ψ₂ g₁ g₁') (hh : MapsObj (n := 1 + 1) ψ₃ h h')
    (hh₁ : MapsObj (n := 1 + 1) ψ₃ h₁ h₁') {T : Type*} {S : T → T → Type*}
    (v : T → (Hom s t).Object) {a : T → (Hom f f₁).Object} {b : T → (Hom g g₁).Object}
    {c : T → (Hom h h₁).Object} {Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object}
    {Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object}
    {Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object}
    {gA : T → Obj (n := 0 + 1) (A.homSpace f' f₁')} {gB : T → Obj (n := 0 + 1) (B.homSpace g' g₁')}
    {gC : T → Obj (n := 0 + 1) (C.homSpace h' h₁')}
    {nA : ∀ {τ τ' : T}, S τ τ' → ((A.homSpace f' f₁').homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' → ((B.homSpace g' g₁').homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' → ((C.homSpace h' h₁').homSpace (gC τ) (gC τ')).Obj}
    (ha : ∀ τ, mapCell₁ α (v τ).1 = (a τ).1) (hb : ∀ τ, mapCell₁ β (v τ).1 = (b τ).1)
    (hc : ∀ τ, mapCell₁ γ (v τ).1 = (c τ).1)
    (eA : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq ψ₁ hf hf₁) (a τ) (gA τ))
    (eB : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq ψ₂ hg hg₁) (b τ) (gB τ))
    (eC : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq ψ₃ hh hh₁) (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq ψ₁ hf hf₁) (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq ψ₂ hg hg₁) (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq ψ₃ hh hh₁) (eC τ) (eC τ')) (Fc s) (nC s))
    (hs : ∀ {τ τ' : T} (σ : S τ τ'), ∃ w : (Hom (v τ) (v τ')).Object,
      mapCell₂ α (cell w) = cell (Fa σ) ∧ mapCell₂ β (cell w) = cell (Fb σ) ∧
        mapCell₂ γ (cell w) = cell (Fc σ)) :
    IsNaturalSpan ((curryMap π₁).app (op ⦋1⦌)) ((curryMap π₂).app (op ⦋1⦌))
      ((curryMap π₃).app (op ⦋1⦌)) (T := T) (S := S)
      (fun τ => (objMap (homSpaceArrow A f' f₁') (gA τ), objMap (homSpaceArrow B g' g₁') (gB τ),
        objMap (homSpaceArrow C h' h₁') (gC τ)))
      (fun s => (objMap (homSpaceMap (homSpaceArrow A f' f₁') _ _) (nA s),
        objMap (homSpaceMap (homSpaceArrow B g' g₁') _ _) (nB s),
        objMap (homSpaceMap (homSpaceArrow C h' h₁') _ _) (nC s))) := by
  refine isNaturalSpan_of_strict_factored (strictSquareOfEq e₁ ea ea₁ hf hf₁)
    (strictSquareOfEq e₂ eb eb₁ hg hg₁) (strictSquareOfEq e₃ ec ec₁ hh hh₁)
    (isCompleteNFoldSegal_arrows hA ⦋1⦌) (isCompleteNFoldSegal_arrows hB ⦋1⦌)
    (isCompleteNFoldSegal_arrows hC ⦋1⦌) (t := v) (fun τ => objMap_strictFace _ _ _ _ _ (ha τ))
    (fun τ => objMap_strictFace _ _ _ _ _ (hb τ)) (fun τ => objMap_strictFace _ _ _ _ _ (hc τ))
    eA eB eC dA dB dC fun {τ τ'} σ => ?_
  obtain ⟨w, k₁, k₂, k₃⟩ := hs σ
  exact ⟨w, Subtype.ext k₁, Subtype.ext k₂, Subtype.ext k₃⟩

/-- `isNaturalSpan_strictHoms_two` in dimension three. -/
theorem isNaturalSpan_strictHoms_three {Q P A' B' C' A B C : NUpleSimplicialSpace.{v} 3}
    {p : Q ⟶ P} {π₁ : P ⟶ A} {π₂ : P ⟶ B} {π₃ : P ⟶ C} {α : Q ⟶ A'} {β : Q ⟶ B'}
    {γ : Q ⟶ C'} {ψ₁ : A' ⟶ A} {ψ₂ : B' ⟶ B} {ψ₃ : C' ⟶ C} (e₁ : p ≫ π₁ = α ≫ ψ₁)
    (e₂ : p ≫ π₂ = β ≫ ψ₂) (e₃ : p ≫ π₃ = γ ≫ ψ₃) (hA : IsCompleteNFoldSegal A)
    (hB : IsCompleteNFoldSegal B) (hC : IsCompleteNFoldSegal C) {s t : Q.Obj} {f f₁ : A'.Obj}
    {g g₁ : B'.Obj} {h h₁ : C'.Obj} {f' f₁' : Obj (n := 2 + 1) A}
    {g' g₁' : Obj (n := 2 + 1) B} {h' h₁' : Obj (n := 2 + 1) C}
    (ea : objMap α s = f) (ea₁ : objMap α t = f₁) (eb : objMap β s = g) (eb₁ : objMap β t = g₁)
    (ec : objMap γ s = h) (ec₁ : objMap γ t = h₁) (hf : MapsObj (n := 2 + 1) ψ₁ f f')
    (hf₁ : MapsObj (n := 2 + 1) ψ₁ f₁ f₁') (hg : MapsObj (n := 2 + 1) ψ₂ g g')
    (hg₁ : MapsObj (n := 2 + 1) ψ₂ g₁ g₁') (hh : MapsObj (n := 2 + 1) ψ₃ h h')
    (hh₁ : MapsObj (n := 2 + 1) ψ₃ h₁ h₁') {T : Type*} {S : T → T → Type*}
    (v : T → (Hom s t).Object) {a : T → (Hom f f₁).Object} {b : T → (Hom g g₁).Object}
    {c : T → (Hom h h₁).Object} {Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object}
    {Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object}
    {Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object}
    {gA : T → Obj (n := 1 + 1) (A.homSpace f' f₁')} {gB : T → Obj (n := 1 + 1) (B.homSpace g' g₁')}
    {gC : T → Obj (n := 1 + 1) (C.homSpace h' h₁')}
    {nA : ∀ {τ τ' : T}, S τ τ' → ((A.homSpace f' f₁').homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' → ((B.homSpace g' g₁').homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' → ((C.homSpace h' h₁').homSpace (gC τ) (gC τ')).Obj}
    (ha : ∀ τ, mapCell₁ α (v τ).1 = (a τ).1) (hb : ∀ τ, mapCell₁ β (v τ).1 = (b τ).1)
    (hc : ∀ τ, mapCell₁ γ (v τ).1 = (c τ).1)
    (eA : ∀ τ, MapsObj (n := 1 + 1) (homToMapOfEq ψ₁ hf hf₁) (a τ) (gA τ))
    (eB : ∀ τ, MapsObj (n := 1 + 1) (homToMapOfEq ψ₂ hg hg₁) (b τ) (gB τ))
    (eC : ∀ τ, MapsObj (n := 1 + 1) (homToMapOfEq ψ₃ hh hh₁) (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq ψ₁ hf hf₁) (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq ψ₂ hg hg₁) (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq ψ₃ hh hh₁) (eC τ) (eC τ')) (Fc s) (nC s))
    (hs : ∀ {τ τ' : T} (σ : S τ τ'), ∃ w : (Hom (v τ) (v τ')).Object,
      mapCell₂ α (cell w) = cell (Fa σ) ∧ mapCell₂ β (cell w) = cell (Fb σ) ∧
        mapCell₂ γ (cell w) = cell (Fc σ)) :
    IsNaturalSpan ((curryMap π₁).app (op ⦋1⦌)) ((curryMap π₂).app (op ⦋1⦌))
      ((curryMap π₃).app (op ⦋1⦌)) (T := T) (S := S)
      (fun τ => (objMap (homSpaceArrow A f' f₁') (gA τ), objMap (homSpaceArrow B g' g₁') (gB τ),
        objMap (homSpaceArrow C h' h₁') (gC τ)))
      (fun s => (objMap (homSpaceMap (homSpaceArrow A f' f₁') _ _) (nA s),
        objMap (homSpaceMap (homSpaceArrow B g' g₁') _ _) (nB s),
        objMap (homSpaceMap (homSpaceArrow C h' h₁') _ _) (nC s))) := by
  refine isNaturalSpan_of_strict_factored (strictSquareOfEq e₁ ea ea₁ hf hf₁)
    (strictSquareOfEq e₂ eb eb₁ hg hg₁) (strictSquareOfEq e₃ ec ec₁ hh hh₁)
    (isCompleteNFoldSegal_arrows hA ⦋1⦌) (isCompleteNFoldSegal_arrows hB ⦋1⦌)
    (isCompleteNFoldSegal_arrows hC ⦋1⦌) (t := v) (fun τ => objMap_strictFace _ _ _ _ _ (ha τ))
    (fun τ => objMap_strictFace _ _ _ _ _ (hb τ)) (fun τ => objMap_strictFace _ _ _ _ _ (hc τ))
    eA eB eC dA dB dC fun {τ τ'} σ => ?_
  obtain ⟨w, k₁, k₂, k₃⟩ := hs σ
  exact ⟨w, Subtype.ext k₁, Subtype.ext k₂, Subtype.ext k₃⟩

/-- Strict morphisms between two strict triangles, and morphisms between these, make composition a
natural span in the spaces of all arrows, over the named images of their faces. -/
theorem isNaturalSpan_triangleHoms {G W : NUpleSimplicialSpace.{v} 4} {φ : G ⟶ W}
    (hW : IsCompleteNFoldSegal W) {x y z : G.Obj} {x' y' z' : W.Obj} {hx : MapsObj φ x x'}
    {hy : MapsObj φ y y'} {hz : MapsObj φ z z'} {f f₁ : (Hom x y).Object}
    {g g₁ : (Hom y z).Object} {h h₁ : (Hom x z).Object}
    {f' f₁' : Obj (n := 2 + 1) (W.homSpace x' y')} {g' g₁' : Obj (n := 2 + 1) (W.homSpace y' z')}
    {h' h₁' : Obj (n := 2 + 1) (W.homSpace x' z')}
    (hf : MapsObj (n := 2 + 1) (homToMapOfEq φ hx hy) f f')
    (hf₁ : MapsObj (n := 2 + 1) (homToMapOfEq φ hx hy) f₁ f₁')
    (hg : MapsObj (n := 2 + 1) (homToMapOfEq φ hy hz) g g')
    (hg₁ : MapsObj (n := 2 + 1) (homToMapOfEq φ hy hz) g₁ g₁')
    (hh : MapsObj (n := 2 + 1) (homToMapOfEq φ hx hz) h h')
    (hh₁ : MapsObj (n := 2 + 1) (homToMapOfEq φ hx hz) h₁ h₁') {σ σ₁ : Simplices G 2}
    (hσ : IsComposite f g h σ) (hσ₁ : IsComposite f₁ g₁ h₁ σ₁) {T : Type*} {S : T → T → Type*}
    {a : T → (Hom f f₁).Object} {b : T → (Hom g g₁).Object} {c : T → (Hom h h₁).Object}
    {Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object}
    {Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object}
    {Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object}
    {gA : T → Obj (n := 1 + 1) ((W.homSpace x' y').homSpace f' f₁')}
    {gB : T → Obj (n := 1 + 1) ((W.homSpace y' z').homSpace g' g₁')}
    {gC : T → Obj (n := 1 + 1) ((W.homSpace x' z').homSpace h' h₁')}
    {nA : ∀ {τ τ' : T}, S τ τ' →
      (((W.homSpace x' y').homSpace f' f₁').homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' →
      (((W.homSpace y' z').homSpace g' g₁').homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' →
      (((W.homSpace x' z').homSpace h' h₁').homSpace (gC τ) (gC τ')).Obj}
    (eA : ∀ τ, MapsObj (n := 1 + 1) (homToMapOfEq (homToMapOfEq φ hx hy) hf hf₁) (a τ) (gA τ))
    (eB : ∀ τ, MapsObj (n := 1 + 1) (homToMapOfEq (homToMapOfEq φ hy hz) hg hg₁) (b τ) (gB τ))
    (eC : ∀ τ, MapsObj (n := 1 + 1) (homToMapOfEq (homToMapOfEq φ hx hz) hh hh₁) (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hx hy)
        hf hf₁) (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hy hz)
        hg hg₁) (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hx hz)
        hh hh₁) (eC τ) (eC τ')) (Fc s) (nC s))
    (r : T → (Hom σ σ₁).Object)
    (hr : ∀ τ, mapCell₁ (faceMap G 2) (r τ).1 = cell (a τ) ∧
      mapCell₁ (faceMap G 0) (r τ).1 = cell (b τ) ∧ mapCell₁ (faceMap G 1) (r τ).1 = cell (c τ))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ ω : (Hom (r τ) (r τ')).Object,
      mapCell₂ (faceMap G 2) (cell ω) = cell₃ (Fa s) ∧
        mapCell₂ (faceMap G 0) (cell ω) = cell₃ (Fb s) ∧
        mapCell₂ (faceMap G 1) (cell ω) = cell₃ (Fc s)) :
    IsNaturalSpan ((curryMap (W.compFirst x' y' z')).app (op ⦋1⦌))
      ((curryMap (W.compSecond x' y' z')).app (op ⦋1⦌))
      ((curryMap (W.compComposite x' y' z')).app (op ⦋1⦌)) (T := T) (S := S)
      (fun τ => (objMap (homSpaceArrow _ f' f₁') (gA τ), objMap (homSpaceArrow _ g' g₁') (gB τ),
        objMap (homSpaceArrow _ h' h₁') (gC τ)))
      (fun s => (objMap (homSpaceMap (homSpaceArrow _ f' f₁') _ _) (nA s),
        objMap (homSpaceMap (homSpaceArrow _ g' g₁') _ _) (nB s),
        objMap (homSpaceMap (homSpaceArrow _ h' h₁') _ _) (nC s))) := by
  obtain ⟨p, e₁, e₂, e₃⟩ := exists_triWitness φ hx hy hz
  choose v hv hv₂ hv₀ hv₁ using fun τ =>
    exists_triHom (triObj σ hσ) (triObj σ₁ hσ₁) (r τ) (hr τ).1 (hr τ).2.1 (hr τ).2.2
  refine isNaturalSpan_strictHoms_three e₁ e₂ e₃ (isCompleteNFoldSegal_homSpace hW _ _)
    (isCompleteNFoldSegal_homSpace hW _ _) (isCompleteNFoldSegal_homSpace hW _ _)
    (objMap_triFace₂_triObj _ hσ) (objMap_triFace₂_triObj _ hσ₁) (objMap_triFace₀_triObj _ hσ)
    (objMap_triFace₀_triObj _ hσ₁) (objMap_triFace₁_triObj _ hσ) (objMap_triFace₁_triObj _ hσ₁)
    hf hf₁ hg hg₁ hh hh₁ v hv₂ hv₀ hv₁ eA eB eC dA dB dC fun {τ τ'} s => ?_
  obtain ⟨ω, h₂, h₀, h₁⟩ := hs s
  exact exists_triHom₂_of_eq (v τ) (v τ') (hv τ) (hv τ') ω h₂ h₀ h₁

/-- `isNaturalSpan_triangleHoms` in dimension three. -/
theorem isNaturalSpan_triangleHoms_three {G W : NUpleSimplicialSpace.{v} 3} {φ : G ⟶ W}
    (hW : IsCompleteNFoldSegal W) {x y z : G.Obj} {x' y' z' : W.Obj} {hx : MapsObj φ x x'}
    {hy : MapsObj φ y y'} {hz : MapsObj φ z z'} {f f₁ : (Hom x y).Object}
    {g g₁ : (Hom y z).Object} {h h₁ : (Hom x z).Object}
    {f' f₁' : Obj (n := 1 + 1) (W.homSpace x' y')} {g' g₁' : Obj (n := 1 + 1) (W.homSpace y' z')}
    {h' h₁' : Obj (n := 1 + 1) (W.homSpace x' z')}
    (hf : MapsObj (n := 1 + 1) (homToMapOfEq φ hx hy) f f')
    (hf₁ : MapsObj (n := 1 + 1) (homToMapOfEq φ hx hy) f₁ f₁')
    (hg : MapsObj (n := 1 + 1) (homToMapOfEq φ hy hz) g g')
    (hg₁ : MapsObj (n := 1 + 1) (homToMapOfEq φ hy hz) g₁ g₁')
    (hh : MapsObj (n := 1 + 1) (homToMapOfEq φ hx hz) h h')
    (hh₁ : MapsObj (n := 1 + 1) (homToMapOfEq φ hx hz) h₁ h₁') {σ σ₁ : Simplices G 2}
    (hσ : IsComposite f g h σ) (hσ₁ : IsComposite f₁ g₁ h₁ σ₁) {T : Type*} {S : T → T → Type*}
    {a : T → (Hom f f₁).Object} {b : T → (Hom g g₁).Object} {c : T → (Hom h h₁).Object}
    {Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object}
    {Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object}
    {Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object}
    {gA : T → Obj (n := 0 + 1) ((W.homSpace x' y').homSpace f' f₁')}
    {gB : T → Obj (n := 0 + 1) ((W.homSpace y' z').homSpace g' g₁')}
    {gC : T → Obj (n := 0 + 1) ((W.homSpace x' z').homSpace h' h₁')}
    {nA : ∀ {τ τ' : T}, S τ τ' →
      (((W.homSpace x' y').homSpace f' f₁').homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' →
      (((W.homSpace y' z').homSpace g' g₁').homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' →
      (((W.homSpace x' z').homSpace h' h₁').homSpace (gC τ) (gC τ')).Obj}
    (eA : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq (homToMapOfEq φ hx hy) hf hf₁) (a τ) (gA τ))
    (eB : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq (homToMapOfEq φ hy hz) hg hg₁) (b τ) (gB τ))
    (eC : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq (homToMapOfEq φ hx hz) hh hh₁) (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hx hy)
        hf hf₁) (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hy hz)
        hg hg₁) (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hx hz)
        hh hh₁) (eC τ) (eC τ')) (Fc s) (nC s))
    (r : T → (Hom σ σ₁).Object)
    (hr : ∀ τ, mapCell₁ (faceMap G 2) (r τ).1 = cell (a τ) ∧
      mapCell₁ (faceMap G 0) (r τ).1 = cell (b τ) ∧ mapCell₁ (faceMap G 1) (r τ).1 = cell (c τ))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ ω : (Hom (r τ) (r τ')).Object,
      mapCell₂ (faceMap G 2) (cell ω) = cell₃ (Fa s) ∧
        mapCell₂ (faceMap G 0) (cell ω) = cell₃ (Fb s) ∧
        mapCell₂ (faceMap G 1) (cell ω) = cell₃ (Fc s)) :
    IsNaturalSpan ((curryMap (W.compFirst x' y' z')).app (op ⦋1⦌))
      ((curryMap (W.compSecond x' y' z')).app (op ⦋1⦌))
      ((curryMap (W.compComposite x' y' z')).app (op ⦋1⦌)) (T := T) (S := S)
      (fun τ => (objMap (homSpaceArrow _ f' f₁') (gA τ), objMap (homSpaceArrow _ g' g₁') (gB τ),
        objMap (homSpaceArrow _ h' h₁') (gC τ)))
      (fun s => (objMap (homSpaceMap (homSpaceArrow _ f' f₁') _ _) (nA s),
        objMap (homSpaceMap (homSpaceArrow _ g' g₁') _ _) (nB s),
        objMap (homSpaceMap (homSpaceArrow _ h' h₁') _ _) (nC s))) := by
  obtain ⟨p, e₁, e₂, e₃⟩ := exists_triWitness φ hx hy hz
  choose v hv hv₂ hv₀ hv₁ using fun τ =>
    exists_triHom (triObj σ hσ) (triObj σ₁ hσ₁) (r τ) (hr τ).1 (hr τ).2.1 (hr τ).2.2
  refine isNaturalSpan_strictHoms_two e₁ e₂ e₃ (isCompleteNFoldSegal_homSpace hW _ _)
    (isCompleteNFoldSegal_homSpace hW _ _) (isCompleteNFoldSegal_homSpace hW _ _)
    (objMap_triFace₂_triObj _ hσ) (objMap_triFace₂_triObj _ hσ₁) (objMap_triFace₀_triObj _ hσ)
    (objMap_triFace₀_triObj _ hσ₁) (objMap_triFace₁_triObj _ hσ) (objMap_triFace₁_triObj _ hσ₁)
    hf hf₁ hg hg₁ hh hh₁ v hv₂ hv₀ hv₁ eA eB eC dA dB dC fun {τ τ'} s => ?_
  obtain ⟨ω, h₂, h₀, h₁⟩ := hs s
  exact exists_triHom₂_of_eq (v τ) (v τ') (hv τ) (hv τ') ω h₂ h₀ h₁

-- Three dimensions of iterated spaces of arrows are costly to elaborate.
set_option maxHeartbeats 800000 in
/-- Over a square of witnesses, strict 2-morphisms between two strict morphisms of witnesses with
given faces, and morphisms between these, make a natural span two dimensions up, over the named
images of the faces. -/
theorem isNaturalSpan_strictCells {Q P A' B' C' A B C : NUpleSimplicialSpace.{v} 3} {p : Q ⟶ P}
    {π₁ : P ⟶ A} {π₂ : P ⟶ B} {π₃ : P ⟶ C} {α : Q ⟶ A'} {β : Q ⟶ B'} {γ : Q ⟶ C'}
    {ψ₁ : A' ⟶ A} {ψ₂ : B' ⟶ B} {ψ₃ : C' ⟶ C} (e₁ : p ≫ π₁ = α ≫ ψ₁) (e₂ : p ≫ π₂ = β ≫ ψ₂)
    (e₃ : p ≫ π₃ = γ ≫ ψ₃) (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B)
    (hC : IsCompleteNFoldSegal C) {s t : Q.Obj} {f f₁ : A'.Obj} {g g₁ : B'.Obj} {h h₁ : C'.Obj}
    {f' f₁' : Obj (n := 2 + 1) A} {g' g₁' : Obj (n := 2 + 1) B} {h' h₁' : Obj (n := 2 + 1) C}
    (ea : objMap α s = f) (ea₁ : objMap α t = f₁) (eb : objMap β s = g) (eb₁ : objMap β t = g₁)
    (ec : objMap γ s = h) (ec₁ : objMap γ t = h₁) (hf : MapsObj (n := 2 + 1) ψ₁ f f')
    (hf₁ : MapsObj (n := 2 + 1) ψ₁ f₁ f₁') (hg : MapsObj (n := 2 + 1) ψ₂ g g')
    (hg₁ : MapsObj (n := 2 + 1) ψ₂ g₁ g₁') (hh : MapsObj (n := 2 + 1) ψ₃ h h')
    (hh₁ : MapsObj (n := 2 + 1) ψ₃ h₁ h₁') {v v₁ : (Hom s t).Object}
    {m m₁ : (Hom f f₁).Object} {n n₁ : (Hom g g₁).Object} {q q₁ : (Hom h h₁).Object}
    {m' m₁' : Obj (n := 1 + 1) (A.homSpace f' f₁')} {n' n₁' : Obj (n := 1 + 1) (B.homSpace g' g₁')}
    {q' q₁' : Obj (n := 1 + 1) (C.homSpace h' h₁')} (hvm : mapCell₁ α v.1 = m.1)
    (hvm₁ : mapCell₁ α v₁.1 = m₁.1) (hvn : mapCell₁ β v.1 = n.1) (hvn₁ : mapCell₁ β v₁.1 = n₁.1)
    (hvq : mapCell₁ γ v.1 = q.1) (hvq₁ : mapCell₁ γ v₁.1 = q₁.1)
    (hm : MapsObj (n := 1 + 1) (homToMapOfEq ψ₁ hf hf₁) m m')
    (hm₁ : MapsObj (n := 1 + 1) (homToMapOfEq ψ₁ hf hf₁) m₁ m₁')
    (hn : MapsObj (n := 1 + 1) (homToMapOfEq ψ₂ hg hg₁) n n')
    (hn₁ : MapsObj (n := 1 + 1) (homToMapOfEq ψ₂ hg hg₁) n₁ n₁')
    (hq : MapsObj (n := 1 + 1) (homToMapOfEq ψ₃ hh hh₁) q q')
    (hq₁ : MapsObj (n := 1 + 1) (homToMapOfEq ψ₃ hh hh₁) q₁ q₁') {T : Type*}
    {S : T → T → Type*} (u : T → (Hom v v₁).Object) {a : T → (Hom m m₁).Object}
    {b : T → (Hom n n₁).Object} {c : T → (Hom q q₁).Object}
    {Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object}
    {Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object}
    {Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object}
    {gA : T → Obj (n := 0 + 1) ((A.homSpace f' f₁').homSpace m' m₁')}
    {gB : T → Obj (n := 0 + 1) ((B.homSpace g' g₁').homSpace n' n₁')}
    {gC : T → Obj (n := 0 + 1) ((C.homSpace h' h₁').homSpace q' q₁')}
    {nA : ∀ {τ τ' : T}, S τ τ' →
      (((A.homSpace f' f₁').homSpace m' m₁').homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' →
      (((B.homSpace g' g₁').homSpace n' n₁').homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' →
      (((C.homSpace h' h₁').homSpace q' q₁').homSpace (gC τ) (gC τ')).Obj}
    (ha : ∀ τ, mapCell₂ α (cell (u τ)) = cell (a τ))
    (hb : ∀ τ, mapCell₂ β (cell (u τ)) = cell (b τ))
    (hc : ∀ τ, mapCell₂ γ (cell (u τ)) = cell (c τ))
    (eA : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq (homToMapOfEq ψ₁ hf hf₁) hm hm₁) (a τ) (gA τ))
    (eB : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq (homToMapOfEq ψ₂ hg hg₁) hn hn₁) (b τ) (gB τ))
    (eC : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq (homToMapOfEq ψ₃ hh hh₁) hq hq₁) (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq ψ₁ hf hf₁)
        hm hm₁) (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq ψ₂ hg hg₁)
        hn hn₁) (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq ψ₃ hh hh₁)
        hq hq₁) (eC τ) (eC τ')) (Fc s) (nC s))
    (hs : ∀ {τ τ' : T} (σ : S τ τ'), ∃ z : (Hom (u τ) (u τ')).Object,
      mapCell₃ α (cell₃ z) = cell₃ (Fa σ) ∧ mapCell₃ β (cell₃ z) = cell₃ (Fb σ) ∧
        mapCell₃ γ (cell₃ z) = cell₃ (Fc σ)) :
    IsNaturalSpan ((curryMap ((curryMap π₁).app (op ⦋1⦌))).app (op ⦋1⦌))
      ((curryMap ((curryMap π₂).app (op ⦋1⦌))).app (op ⦋1⦌))
      ((curryMap ((curryMap π₃).app (op ⦋1⦌))).app (op ⦋1⦌)) (T := T) (S := S)
      (fun τ => (objMap (arrowsOver (homSpaceArrow A f' f₁') m' m₁') (gA τ),
        objMap (arrowsOver (homSpaceArrow B g' g₁') n' n₁') (gB τ),
        objMap (arrowsOver (homSpaceArrow C h' h₁') q' q₁') (gC τ)))
      (fun s => (objMap (homSpaceMap (arrowsOver (homSpaceArrow A f' f₁') m' m₁') _ _) (nA s),
        objMap (homSpaceMap (arrowsOver (homSpaceArrow B g' g₁') n' n₁') _ _) (nB s),
        objMap (homSpaceMap (arrowsOver (homSpaceArrow C h' h₁') q' q₁') _ _) (nC s))) := by
  refine isNaturalSpan_of_strict_factored
    (strictOverSquareOfEq (strictSquareOfEq e₁ ea ea₁ hf hf₁) (objMap_strictFace _ _ _ _ _ hvm)
      (objMap_strictFace _ _ _ _ _ hvm₁) hm hm₁)
    (strictOverSquareOfEq (strictSquareOfEq e₂ eb eb₁ hg hg₁) (objMap_strictFace _ _ _ _ _ hvn)
      (objMap_strictFace _ _ _ _ _ hvn₁) hn hn₁)
    (strictOverSquareOfEq (strictSquareOfEq e₃ ec ec₁ hh hh₁) (objMap_strictFace _ _ _ _ _ hvq)
      (objMap_strictFace _ _ _ _ _ hvq₁) hq hq₁)
    (isCompleteNFoldSegal_arrows (isCompleteNFoldSegal_arrows hA ⦋1⦌) ⦋1⦌)
    (isCompleteNFoldSegal_arrows (isCompleteNFoldSegal_arrows hB ⦋1⦌) ⦋1⦌)
    (isCompleteNFoldSegal_arrows (isCompleteNFoldSegal_arrows hC ⦋1⦌) ⦋1⦌) (t := u)
    (fun τ => objMap_strictFace _ _ _ _ _ (Subtype.ext (ha τ)))
    (fun τ => objMap_strictFace _ _ _ _ _ (Subtype.ext (hb τ)))
    (fun τ => objMap_strictFace _ _ _ _ _ (Subtype.ext (hc τ))) eA eB eC dA dB dC
    fun {τ τ'} σ => ?_
  obtain ⟨z, k₁, k₂, k₃⟩ := hs σ
  exact ⟨z, Subtype.ext (Subtype.ext k₁), Subtype.ext (Subtype.ext k₂),
    Subtype.ext (Subtype.ext k₃)⟩

/-- A triangle with given morphisms as faces comes from the space of strict triangles. -/
theorem exists_triObj {n : ℕ} {G : NUpleSimplicialSpace.{v} (n + 1)} {x y z : G.Obj}
    {f : (Hom x y).Object} {g : (Hom y z).Object} {h : (Hom x z).Object} {σ : Simplices G 2}
    (hσ : IsComposite f g h σ) : ∃ s : (triSpace x y z).Obj, objMap (triι x y z) s = σ ∧
      objMap (triFace₂ x y z) s = f ∧ objMap (triFace₀ x y z) s = g ∧
        objMap (triFace₁ x y z) s = h :=
  ⟨triObj σ hσ, rfl, objMap_triFace₂_triObj _ hσ, objMap_triFace₀_triObj _ hσ,
    objMap_triFace₁_triObj _ hσ⟩

-- Four dimensions of iterated spaces of arrows are costly to elaborate.
set_option maxHeartbeats 800000 in
/-- Morphisms between two morphisms of strict triangles, and morphisms between these, make
composition a natural span in the spaces of all arrows, two dimensions up, over the named images of
their faces. -/
theorem isNaturalSpan_triangleCells {G W : NUpleSimplicialSpace.{v} 4} {φ : G ⟶ W}
    (hW : IsCompleteNFoldSegal W) {x y z : G.Obj} {x' y' z' : W.Obj} {hx : MapsObj φ x x'}
    {hy : MapsObj φ y y'} {hz : MapsObj φ z z'} {f f₁ : (Hom x y).Object}
    {g g₁ : (Hom y z).Object} {h h₁ : (Hom x z).Object}
    {f' f₁' : Obj (n := 2 + 1) (W.homSpace x' y')} {g' g₁' : Obj (n := 2 + 1) (W.homSpace y' z')}
    {h' h₁' : Obj (n := 2 + 1) (W.homSpace x' z')}
    {hf : MapsObj (n := 2 + 1) (homToMapOfEq φ hx hy) f f'}
    {hf₁ : MapsObj (n := 2 + 1) (homToMapOfEq φ hx hy) f₁ f₁'}
    {hg : MapsObj (n := 2 + 1) (homToMapOfEq φ hy hz) g g'}
    {hg₁ : MapsObj (n := 2 + 1) (homToMapOfEq φ hy hz) g₁ g₁'}
    {hh : MapsObj (n := 2 + 1) (homToMapOfEq φ hx hz) h h'}
    {hh₁ : MapsObj (n := 2 + 1) (homToMapOfEq φ hx hz) h₁ h₁'} {σ σ₁ : Simplices G 2}
    (hσ : IsComposite f g h σ) (hσ₁ : IsComposite f₁ g₁ h₁ σ₁)
    {m m₁ : (Hom f f₁).Object} {n n₁ : (Hom g g₁).Object} {q q₁ : (Hom h h₁).Object}
    {m' m₁' : Obj (n := 1 + 1) ((W.homSpace x' y').homSpace f' f₁')}
    {n' n₁' : Obj (n := 1 + 1) ((W.homSpace y' z').homSpace g' g₁')}
    {q' q₁' : Obj (n := 1 + 1) ((W.homSpace x' z').homSpace h' h₁')}
    (hm : MapsObj (n := 1 + 1) (homToMapOfEq (homToMapOfEq φ hx hy) hf hf₁) m m')
    (hm₁ : MapsObj (n := 1 + 1) (homToMapOfEq (homToMapOfEq φ hx hy) hf hf₁) m₁ m₁')
    (hn : MapsObj (n := 1 + 1) (homToMapOfEq (homToMapOfEq φ hy hz) hg hg₁) n n')
    (hn₁ : MapsObj (n := 1 + 1) (homToMapOfEq (homToMapOfEq φ hy hz) hg hg₁) n₁ n₁')
    (hq : MapsObj (n := 1 + 1) (homToMapOfEq (homToMapOfEq φ hx hz) hh hh₁) q q')
    (hq₁ : MapsObj (n := 1 + 1) (homToMapOfEq (homToMapOfEq φ hx hz) hh hh₁) q₁ q₁')
    {r r₁ : (Hom σ σ₁).Object}
    (hr : mapCell₁ (faceMap G 2) r.1 = cell m ∧ mapCell₁ (faceMap G 0) r.1 = cell n ∧
      mapCell₁ (faceMap G 1) r.1 = cell q)
    (hr₁ : mapCell₁ (faceMap G 2) r₁.1 = cell m₁ ∧ mapCell₁ (faceMap G 0) r₁.1 = cell n₁ ∧
      mapCell₁ (faceMap G 1) r₁.1 = cell q₁) {T : Type*} {S : T → T → Type*}
    {a : T → (Hom m m₁).Object} {b : T → (Hom n n₁).Object} {c : T → (Hom q q₁).Object}
    {Fa : ∀ {τ τ' : T}, S τ τ' → (Hom (a τ) (a τ')).Object}
    {Fb : ∀ {τ τ' : T}, S τ τ' → (Hom (b τ) (b τ')).Object}
    {Fc : ∀ {τ τ' : T}, S τ τ' → (Hom (c τ) (c τ')).Object}
    {gA : T → Obj (n := 0 + 1) (((W.homSpace x' y').homSpace f' f₁').homSpace m' m₁')}
    {gB : T → Obj (n := 0 + 1) (((W.homSpace y' z').homSpace g' g₁').homSpace n' n₁')}
    {gC : T → Obj (n := 0 + 1) (((W.homSpace x' z').homSpace h' h₁').homSpace q' q₁')}
    {nA : ∀ {τ τ' : T}, S τ τ' →
      ((((W.homSpace x' y').homSpace f' f₁').homSpace m' m₁').homSpace (gA τ) (gA τ')).Obj}
    {nB : ∀ {τ τ' : T}, S τ τ' →
      ((((W.homSpace y' z').homSpace g' g₁').homSpace n' n₁').homSpace (gB τ) (gB τ')).Obj}
    {nC : ∀ {τ τ' : T}, S τ τ' →
      ((((W.homSpace x' z').homSpace h' h₁').homSpace q' q₁').homSpace (gC τ) (gC τ')).Obj}
    (eA : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hx hy) hf hf₁)
      hm hm₁) (a τ) (gA τ))
    (eB : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hy hz) hg hg₁)
      hn hn₁) (b τ) (gB τ))
    (eC : ∀ τ, MapsObj (n := 0 + 1) (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hx hz) hh hh₁)
      hq hq₁) (c τ) (gC τ))
    (dA : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hx hy) hf hf₁)
        hm hm₁) (eA τ) (eA τ')) (Fa s) (nA s))
    (dB : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hy hz) hg hg₁)
        hn hn₁) (eB τ) (eB τ')) (Fb s) (nB s))
    (dC : ∀ {τ τ' : T} (s : S τ τ'),
      MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq (homToMapOfEq φ hx hz) hh hh₁)
        hq hq₁) (eC τ) (eC τ')) (Fc s) (nC s))
    (w : T → (Hom r r₁).Object)
    (hw : ∀ τ, mapCell₂ (faceMap G 2) (cell (w τ)) = cell₃ (a τ) ∧
      mapCell₂ (faceMap G 0) (cell (w τ)) = cell₃ (b τ) ∧
      mapCell₂ (faceMap G 1) (cell (w τ)) = cell₃ (c τ))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ ω : (Hom (w τ) (w τ')).Object,
      mapCell₃ (faceMap G 2) (cell₃ ω) = cell₄ (Fa s) ∧
        mapCell₃ (faceMap G 0) (cell₃ ω) = cell₄ (Fb s) ∧
        mapCell₃ (faceMap G 1) (cell₃ ω) = cell₄ (Fc s)) :
    IsNaturalSpan ((curryMap ((curryMap (W.compFirst x' y' z')).app (op ⦋1⦌))).app (op ⦋1⦌))
      ((curryMap ((curryMap (W.compSecond x' y' z')).app (op ⦋1⦌))).app (op ⦋1⦌))
      ((curryMap ((curryMap (W.compComposite x' y' z')).app (op ⦋1⦌))).app (op ⦋1⦌)) (T := T)
      (S := S) (fun τ => (objMap (arrowsOver (homSpaceArrow _ f' f₁') m' m₁') (gA τ),
        objMap (arrowsOver (homSpaceArrow _ g' g₁') n' n₁') (gB τ),
        objMap (arrowsOver (homSpaceArrow _ h' h₁') q' q₁') (gC τ)))
      (fun s => (objMap (homSpaceMap (arrowsOver (homSpaceArrow _ f' f₁') m' m₁') _ _) (nA s),
        objMap (homSpaceMap (arrowsOver (homSpaceArrow _ g' g₁') n' n₁') _ _) (nB s),
        objMap (homSpaceMap (arrowsOver (homSpaceArrow _ h' h₁') q' q₁') _ _) (nC s))) := by
  obtain ⟨p, e₁, e₂, e₃⟩ := exists_triWitness φ hx hy hz
  obtain ⟨s, rfl, ea, eb, ec⟩ := exists_triObj hσ
  obtain ⟨t, rfl, ea₁, eb₁, ec₁⟩ := exists_triObj hσ₁
  obtain ⟨v, rfl, hv₂, hv₀, hv₁⟩ := exists_triHom s t r hr.1 hr.2.1 hr.2.2
  obtain ⟨v', rfl, hv₂', hv₀', hv₁'⟩ := exists_triHom s t r₁ hr₁.1 hr₁.2.1 hr₁.2.2
  choose u hu hu₂ hu₀ hu₁ using
    fun τ => exists_triHom₂ v v' (w τ) (hw τ).1 (hw τ).2.1 (hw τ).2.2
  refine isNaturalSpan_strictCells e₁ e₂ e₃ (isCompleteNFoldSegal_homSpace hW _ _)
    (isCompleteNFoldSegal_homSpace hW _ _) (isCompleteNFoldSegal_homSpace hW _ _) ea ea₁ eb eb₁ ec
    ec₁ hf hf₁ hg hg₁ hh hh₁ hv₂ hv₂' hv₀ hv₀' hv₁ hv₁' hm hm₁ hn hn₁ hq hq₁ u hu₂ hu₀ hu₁ eA eB eC
    dA dB dC fun {τ τ'} s => ?_
  obtain ⟨ω, h₂, h₀, h₁⟩ := hs s
  exact exists_triHom₃ (u τ) (u τ') (hu τ) (hu τ') ω h₂ h₀ h₁

end BraidedDualizability.BrTensModel

end
