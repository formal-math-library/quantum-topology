import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeCompat

/-!
# Morphisms of centred collages on a triangle from their faces

A morphism of collages on a triangle respects central systems as soon as its three faces do, with
the same comparisons at each vertex, since a crossing crosses a cell of one face. An icon fixes
the images as soon as two of its faces do.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystem.Compat.ofFaces`: comparison data from faces.

## Main results

* `restrict_ofFaces_two`, `restrict_ofFaces_zero`, `restrict_ofFaces_one`: its faces are the
  given ones.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.exists_of_faces`: a morphism of centred
  collages from those of the faces.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.exists_icon_of_faces`: icons from faces.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {B B' : Collage k (Fin 3)} {F G : CollageHom B B'} {S : CentralSystem B A br}
  {S' : CentralSystem B' A br}

/-- The inclusion of a face of the triangle. -/
abbrev faceMap (i : Fin 3) : Fin 2 →o Fin 3 :=
  (SimplexCategory.δ (n := 1) i).toOrderHom

namespace CentralSystem.Compat

variable (c₂ : Compat (F.restrict (faceMap 2)) (S.restrict (faceMap 2)) (S'.restrict (faceMap 2)))
  (c₀ : Compat (F.restrict (faceMap 0)) (S.restrict (faceMap 0)) (S'.restrict (faceMap 0)))
  (c₁ : Compat (F.restrict (faceMap 1)) (S.restrict (faceMap 1)) (S'.restrict (faceMap 1)))

/-- The comparisons at the three vertices. -/
def verticesIso : ∀ (q : Fin 3) (a : A), (S'.obj q).obj a ≅ (F.app q q le_rfl).obj ((S.obj q).obj a)
  | 0 => c₂.iso 0
  | 1 => c₂.iso 1
  | 2 => c₀.iso 1

variable (h₀ : ∀ a, c₁.iso 0 a = c₂.iso 0 a) (h₁ : ∀ a, c₀.iso 0 a = c₂.iso 1 a)
  (h₂ : ∀ a, c₁.iso 1 a = c₀.iso 1 a)

/-- A morphism of collages on a triangle respects central systems if its three faces do, with the
same comparisons at the vertices. -/
def ofFaces : Compat F S S' where
  iso := verticesIso c₂ c₀
  naturality q {a b} f := by
    fin_cases q
    · exact c₂.naturality 0 f
    · exact c₂.naturality 1 f
    · exact c₀.naturality 1 f
  iso_μ q a a' := by
    fin_cases q
    · exact c₂.iso_μ 0 a a'
    · exact c₂.iso_μ 1 a a'
    · exact c₀.iso_μ 1 a a'
  iso_ε q := by
    fin_cases q
    · exact c₂.iso_ε 0
    · exact c₂.iso_ε 1
    · exact c₀.iso_ε 1
  iso_cross {p q} g a X := by
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    · exact c₂.iso_cross (p := 0) (q := 0) le_rfl a X
    · exact c₂.iso_cross (p := 0) (q := 1) (by decide) a X
    · change B'.mulRight le_rfl g (c₂.iso 0 a).hom _ ≫ _ =
        _ ≫ B'.mulLeft g le_rfl _ (c₀.iso 1 a).hom ≫ _
      rw [← h₀ a, ← h₂ a]
      exact c₁.iso_cross (p := 0) (q := 1) (by decide) a X
    · exact c₂.iso_cross (p := 1) (q := 1) le_rfl a X
    · change B'.mulRight le_rfl g (c₂.iso 1 a).hom _ ≫ _ =
        _ ≫ B'.mulLeft g le_rfl _ (c₀.iso 1 a).hom ≫ _
      rw [← h₁ a]
      exact c₀.iso_cross (p := 0) (q := 1) (by decide) a X
    · exact c₀.iso_cross (p := 1) (q := 1) le_rfl a X

/-- Its first face is the given one. -/
theorem restrict_ofFaces_two : (ofFaces c₂ c₀ c₁ h₀ h₁ h₂).restrict (faceMap 2) = c₂ :=
  Compat.ext (funext fun q ↦ by fin_cases q <;> rfl)

/-- Its second face is the given one. -/
theorem restrict_ofFaces_zero : (ofFaces c₂ c₀ c₁ h₀ h₁ h₂).restrict (faceMap 0) = c₀ :=
  Compat.ext (funext fun q ↦ by
    fin_cases q
    · exact (funext h₁).symm
    · rfl)

/-- Its middle face is the given one. -/
theorem restrict_ofFaces_one : (ofFaces c₂ c₀ c₁ h₀ h₁ h₂).restrict (faceMap 1) = c₁ :=
  Compat.ext (funext fun q ↦ by
    fin_cases q
    · exact (funext h₀).symm
    · exact (funext h₂).symm)

/-- An icon fixes the images if its restrictions to the first two faces do. -/
theorem icon_comm_of_faces (c : Compat F S S') (c' : Compat G S S') (w : F ⟶ G)
    (e₂ : ∀ q a, ((c.restrict (faceMap 2)).iso q a).hom ≫
        (((CollageHom.restrictFunctor (faceMap 2)).map w).app q q le_rfl).app
            (((S.restrict (faceMap 2)).obj q).obj a) = ((c'.restrict (faceMap 2)).iso q a).hom)
    (e₀ : ∀ q a, ((c.restrict (faceMap 0)).iso q a).hom ≫
        (((CollageHom.restrictFunctor (faceMap 0)).map w).app q q le_rfl).app
            (((S.restrict (faceMap 0)).obj q).obj a) = ((c'.restrict (faceMap 0)).iso q a).hom)
    (q : Fin 3) (a : A) :
    (c.iso q a).hom ≫ (w.app q q le_rfl).app ((S.obj q).obj a) = (c'.iso q a).hom := by
  fin_cases q
  · exact e₂ 0 a
  · exact e₂ 1 a
  · exact e₀ 1 a

end CentralSystem.Compat

namespace CentredCollage.Hom

variable {A A' : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [BraidedCategory A]
  [Preadditive A] [Linear k A] [Category.{u} A'] [MonoidalCategory A'] [BraidedCategory A']
  [Preadditive A'] [Linear k A']

/-- A morphism of centred collages between equal ones. -/
theorem exists_heq {Q : Type} [Preorder Q] {M M' N N' : CentredCollage k Q A A'} (hM : M = M')
    (hN : N = N') (F : CollageHom M.collage N.collage) (K : Hom M' N') (h : HEq F K.hom) :
    ∃ L : Hom M N, L.hom = F ∧ HEq L K := by
  subst hM hN
  exact ⟨K, (eq_of_heq h).symm, HEq.rfl⟩

/-- Equal morphisms compare the images of the first category equally. -/
theorem left_iso_heq {Q : Type} [Preorder Q] {M N : CentredCollage k Q A A'} {K K' : Hom M N}
    (h : K = K') (q : Q) (a : A) : HEq (K.left.iso q a) (K'.left.iso q a) := by
  subst h; rfl

/-- Equal morphisms compare the images of the second category equally. -/
theorem right_iso_heq {Q : Type} [Preorder Q] {M N : CentredCollage k Q A A'} {K K' : Hom M N}
    (h : K = K') (q : Q) (b : A') : HEq (K.right.iso q b) (K'.right.iso q b) := by
  subst h; rfl

variable {M N : CentredCollage k (Fin 3) A A'}

/-- A morphism of collages on a triangle whose faces are those of morphisms of centred collages
agreeing at the vertices is one of centred collages with these faces. -/
theorem exists_of_faces (F : CollageHom M.collage N.collage)
    (L₂ : Hom (M.restrict (faceMap 2)) (N.restrict (faceMap 2)))
    (L₀ : Hom (M.restrict (faceMap 0)) (N.restrict (faceMap 0)))
    (L₁ : Hom (M.restrict (faceMap 1)) (N.restrict (faceMap 1)))
    (e₂ : L₂.hom = F.restrict (faceMap 2)) (e₀ : L₀.hom = F.restrict (faceMap 0))
    (e₁ : L₁.hom = F.restrict (faceMap 1))
    (h₀ : HEq (L₁.restrict sourcePoint) (L₂.restrict sourcePoint))
    (h₁ : HEq (L₀.restrict sourcePoint) (L₂.restrict targetPoint))
    (h₂ : HEq (L₁.restrict targetPoint) (L₀.restrict targetPoint)) :
    ∃ L : Hom M N, L.hom = F ∧ L.restrict (faceMap 2) = L₂ ∧ L.restrict (faceMap 0) = L₀ ∧
      L.restrict (faceMap 1) = L₁ := by
  obtain ⟨_, l₂, r₂⟩ := L₂
  obtain ⟨_, l₀, r₀⟩ := L₀
  obtain ⟨_, l₁, r₁⟩ := L₁
  subst e₂ e₀ e₁
  have a₀ a := eq_of_heq (left_iso_heq (eq_of_heq h₀) 0 a)
  have a₁ a := eq_of_heq (left_iso_heq (eq_of_heq h₁) 0 a)
  have a₂ a := eq_of_heq (left_iso_heq (eq_of_heq h₂) 0 a)
  have b₀ b := eq_of_heq (right_iso_heq (eq_of_heq h₀) 0 b)
  have b₁ b := eq_of_heq (right_iso_heq (eq_of_heq h₁) 0 b)
  have b₂ b := eq_of_heq (right_iso_heq (eq_of_heq h₂) 0 b)
  exact ⟨⟨F, .ofFaces l₂ l₀ l₁ a₀ a₁ a₂, .ofFaces r₂ r₀ r₁ b₀ b₁ b₂⟩, rfl,
    Hom.ext rfl (heq_of_eq (CentralSystem.Compat.restrict_ofFaces_two l₂ l₀ l₁ a₀ a₁ a₂))
      (heq_of_eq (CentralSystem.Compat.restrict_ofFaces_two r₂ r₀ r₁ b₀ b₁ b₂)),
    Hom.ext rfl (heq_of_eq (CentralSystem.Compat.restrict_ofFaces_zero l₂ l₀ l₁ a₀ a₁ a₂))
      (heq_of_eq (CentralSystem.Compat.restrict_ofFaces_zero r₂ r₀ r₁ b₀ b₁ b₂)),
    Hom.ext rfl (heq_of_eq (CentralSystem.Compat.restrict_ofFaces_one l₂ l₀ l₁ a₀ a₁ a₂))
      (heq_of_eq (CentralSystem.Compat.restrict_ofFaces_one r₂ r₀ r₁ b₀ b₁ b₂))⟩

/-- An icon of morphisms of collages on a triangle whose first two faces are those of icons of
centred collages is an icon of centred collages. -/
theorem exists_icon_of_faces {L L' : Hom M N} (w : L.hom ⟶ L'.hom)
    (η₂ : L.restrict (faceMap 2) ⟶ L'.restrict (faceMap 2))
    (η₀ : L.restrict (faceMap 0) ⟶ L'.restrict (faceMap 0))
    (e₂ : η₂.icon = (CollageHom.restrictFunctor (faceMap 2)).map w)
    (e₀ : η₀.icon = (CollageHom.restrictFunctor (faceMap 0)).map w) :
    ∃ η : L ⟶ L', η.icon = w :=
  ⟨⟨w, CentralSystem.Compat.icon_comm_of_faces L.left L'.left w
      (fun q a ↦ e₂ ▸ η₂.left_comm q a) (fun q a ↦ e₀ ▸ η₀.left_comm q a),
    CentralSystem.Compat.icon_comm_of_faces L.right L'.right w
      (fun q b ↦ e₂ ▸ η₂.right_comm q b) (fun q b ↦ e₀ ▸ η₀.right_comm q b)⟩, rfl⟩

end CentredCollage.Hom

end BraidedDualizability.BrTensModel

end
