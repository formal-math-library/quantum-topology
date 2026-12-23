import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Renormalized
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.Renormalized

/-- A set graded by the coweight lattice `ℤ = Gr_{𝔾_m}(k)`. -/
structure LatticeSet where
  /-- The underlying set. -/
  carrier : Type
  /-- The grading (the support map to the lattice). -/
  deg : carrier → ℤ

/-- Grading-preserving maps. -/
instance : Category LatticeSet where
  Hom M N := {f : M.carrier → N.carrier // ∀ x, N.deg (f x) = M.deg x}
  id _ := ⟨id, fun _ ↦ rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun x ↦ (g.2 _).trans (f.2 x)⟩

theorem LatticeSet.hom_ext {M N : LatticeSet} {f g : M ⟶ N} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The characters of `^LG = 𝔾_m` (the irreducible representations), `⊗` the addition. -/
abbrev Char := Discrete (Multiplicative ℤ)

/-- The Hecke functor `H_n ⋆ -`: translation of the grading by `n`. -/
instance : MonoidalLeftAction Char LatticeSet where
  actionObj c M := ⟨M.carrier, fun x ↦ M.deg x + c.as.toAdd⟩
  actionHomLeft f M := ⟨id, fun x ↦ by
    change M.deg x + _ = M.deg x + _; rw [Discrete.eq_of_hom f]⟩
  actionHomRight _ _ _ f := ⟨f.1, fun x ↦ congrArg (· + _) (f.2 x)⟩
  actionAssocIso c c' M :=
    { hom := ⟨id, fun x ↦ by
        change M.deg x + c'.as.toAdd + c.as.toAdd = M.deg x + (c.as * c'.as).toAdd
        rw [toAdd_mul]; ring⟩
      inv := ⟨id, fun x ↦ by
        change M.deg x + (c.as * c'.as).toAdd = M.deg x + c'.as.toAdd + c.as.toAdd
        rw [toAdd_mul]; ring⟩ }
  actionUnitIso M :=
    { hom := ⟨id, fun x ↦ by change M.deg x = M.deg x + (1 : Multiplicative ℤ).toAdd; simp⟩
      inv := ⟨id, fun x ↦ by change M.deg x + (1 : Multiplicative ℤ).toAdd = M.deg x; simp⟩ }
  actionHom_def := by intros; rfl
  actionHomRight_id := by intros; rfl
  id_actionHomLeft := by intros; rfl
  actionHom_comp := by intros; rfl
  actionAssocIso_hom_naturality := by intros; rfl
  actionUnitIso_hom_naturality := by intros; rfl
  whiskerLeft_actionHomLeft := by intros; rfl
  whiskerRight_actionHomLeft := by intros; rfl
  associator_actionHom := by intros; rfl
  leftUnitor_actionHom := by intros; rfl
  rightUnitor_actionHom := by intros; rfl

/-- Sets act by the product (multiplicity spaces), keeping the grading. -/
instance : MonoidalLeftAction Type LatticeSet where
  actionObj X M := ⟨X × M.carrier, fun p ↦ M.deg p.2⟩
  actionHomLeft f _ := ⟨fun p ↦ (f p.1, p.2), fun _ ↦ rfl⟩
  actionHomRight _ _ _ f := ⟨fun p ↦ (p.1, f.1 p.2), fun p ↦ f.2 p.2⟩
  actionAssocIso _ _ _ :=
    { hom := ⟨fun p ↦ (p.1.1, p.1.2, p.2), fun _ ↦ rfl⟩
      inv := ⟨fun p ↦ ((p.1, p.2.1), p.2.2), fun _ ↦ rfl⟩ }
  actionUnitIso _ :=
    { hom := ⟨fun p ↦ p.2, fun _ ↦ rfl⟩
      inv := ⟨fun x ↦ (PUnit.unit, x), fun _ ↦ rfl⟩ }
  actionHom_def := by intros; rfl
  actionHomRight_id := by intros; rfl
  id_actionHomLeft := by intros; rfl
  actionHom_comp := by intros; rfl
  actionAssocIso_hom_naturality := by intros; rfl
  actionUnitIso_hom_naturality := by intros; rfl
  whiskerLeft_actionHomLeft := by intros; rfl
  whiskerRight_actionHomLeft := by intros; rfl
  associator_actionHom := by intros; rfl
  leftUnitor_actionHom := by intros; rfl
  rightUnitor_actionHom := by intros; rfl

/-- Each Hecke functor commutes with the multiplicity action. -/
instance (c : Char) : (actionLeft LatticeSet c).LeftLinear Type where
  μₗ _ _ := ⟨id, fun _ ↦ rfl⟩
  μₗ_naturality_left := by intros; rfl
  μₗ_naturality_right := by intros; rfl
  μₗ_associativity := by intros; rfl
  μₗ_unitality := by intros; rfl
  δₗ _ _ := ⟨id, fun _ ↦ rfl⟩
  δₗ_naturality_left := by intros; rfl
  δₗ_naturality_right := by intros; rfl
  δₗ_associativity := by intros; rfl
  δₗ_unitality_inv := by intros; rfl
  μₗ_comp_δₗ := by intros; rfl
  δₗ_comp_μₗ := by intros; rfl

/-- The fibre functor of `Rep 𝔾_m` at the trivial torsor: each character has a one-point fibre. -/
def fibre : Char ⥤ Type := Discrete.functor fun _ ↦ PUnit

/-- The fibre functor is monoidal. -/
instance : (fibre).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ :=
        { hom := TypeCat.ofHom fun _ ↦ PUnit.unit
          inv := TypeCat.ofHom fun _ ↦ (PUnit.unit, PUnit.unit) } }

/-- The Hecke eigensheaf `⊕_λ δ_λ ⊗ S` on `Gr_{𝔾_m}` with multiplicity space `S`: the set `ℤ × S`
graded by the first factor, with `α_n : (m, s) ↦ (m + n, s)`.
See more: frenkel-langlands-loop-groups, formula (10.3-24), the abelian case `G = 𝔾_m`. -/
def regular (S : Type) : HeckeEigenobject LatticeSet fibre where
  obj := ⟨ℤ × S, Prod.fst⟩
  iso c :=
    { hom := ⟨fun p : ℤ × S ↦ (PUnit.unit, (p.1 + c.as.toAdd, p.2)), fun _ ↦ rfl⟩
      inv := ⟨fun p : PUnit × (ℤ × S) ↦ (p.2.1 - c.as.toAdd, p.2.2), fun p ↦ by
        change p.2.1 - c.as.toAdd + c.as.toAdd = p.2.1
        ring⟩
      hom_inv_id := LatticeSet.hom_ext (funext fun p : ℤ × S ↦
        Prod.ext (add_sub_cancel_right _ _) rfl)
      inv_hom_id := LatticeSet.hom_ext (funext fun p : PUnit × (ℤ × S) ↦
        Prod.ext rfl (Prod.ext (sub_add_cancel _ _) rfl)) }
  iso_naturality f := LatticeSet.hom_ext (funext fun p : ℤ × S ↦ by
    change (PUnit.unit, (p.1 + _, p.2)) = (PUnit.unit, (p.1 + _, p.2))
    rw [Discrete.eq_of_hom f])
  iso_tensor c c' := LatticeSet.hom_ext (funext fun p : ℤ × S ↦ by
    change (PUnit.unit, (p.1 + (c.as * c'.as).toAdd, p.2)) =
      (PUnit.unit, (p.1 + c'.as.toAdd + c.as.toAdd, p.2))
    rw [toAdd_mul, add_comm c.as.toAdd, add_assoc])
  iso_unit := LatticeSet.hom_ext (funext fun p : ℤ × S ↦ by
    change (PUnit.unit, (p.1 + (1 : Multiplicative ℤ).toAdd, p.2)) = (PUnit.unit, (p.1, p.2))
    simp)

/-- The Hecke eigensheaf `⊕_λ δ_λ ⊗ k²`, multiplicity space the two-element set.
See more: frenkel-langlands-loop-groups, formula (10.3-24), the abelian case `G = 𝔾_m`. -/
def regularBool : HeckeEigenobject LatticeSet fibre := regular Bool

/-- The morphism of Hecke eigensheaves `ℤ × S → ℤ × S'` induced by a map of multiplicity spaces. -/
def regularMap {S S' : Type} (g : S → S') : HeckeEigenobject.Hom (regular S) (regular S') where
  hom := ⟨fun p : ℤ × S ↦ (p.1, g p.2), fun _ ↦ rfl⟩
  comm _ := rfl

/-- The non-identity automorphism of `⊕_λ δ_λ ⊗ k²` swapping the two multiplicity summands, a
morphism of Hecke eigenobjects.
See more: frenkel-langlands-loop-groups, formula (10.3-24), the abelian case `G = 𝔾_m`. -/
def regularSwap : HeckeEigenobject.Hom regularBool regularBool := regularMap not

/-- The swap is not the identity. -/
theorem regularSwap_ne_id : regularSwap.hom ≠ 𝟙 regularBool.obj := fun h ↦ by
  have := congrArg (fun f : regularBool.obj ⟶ regularBool.obj ↦ (f.1 ((0 : ℤ), true)).2) h
  exact Bool.false_ne_true this

end RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.Renormalized
