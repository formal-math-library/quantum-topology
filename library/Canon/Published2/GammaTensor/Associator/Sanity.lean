import Canon.Lemmas.CobordismLurie.HomotopyBicategory.BarTwoCells
import Canon.Lemmas.HigherCat.BarGammaInvertible
import Canon.Lemmas.HigherCat.BarParallelPairs
import Canon.Lemmas.Links2.GammaTensor.Strict
import Canon.Published2.GammaTensor.Associator

/-!
# Tests for the associativity of the tensor product

There is exactly one associativity isomorphism, and it is an isomorphism. In the symmetric monoidal
2-category with one object, one 1-morphism and the natural numbers as 2-morphisms there are also
other natural transformations.
-/

namespace Published2.GammaTensorAssociatorTests

universe u

open CategoryTheory Bicategory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLurie GammaTensor StatementNotions

section Unique

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {hA : IsSymmetricMonoidal A}
  {a b c ab bc abc a₂ b₂ c₂ ab₂ bc₂ abc₂ : (A.obj (1 : ℕ)).Obj}
  (p : TripleWitness hA a b c ab bc abc) (p₂ : TripleWitness hA a₂ b₂ c₂ ab₂ bc₂ abc₂)

/-- There is exactly one associativity isomorphism. -/
theorem isAssociator_iff (α) : p.IsAssociator p₂ α ↔ α = (p.associator p₂).hom := by
  have := p.isEquivalence_factors p₂
  refine ⟨fun h => ?_, fun h u => h ▸ p.associator_hom_app_factors p₂ u⟩
  exact ((Functor.whiskeringLeft _ _ _).obj (p.factors p₂)).map_injective
    (NatTrans.ext (funext fun u => (h u).trans (p.associator_hom_app_factors p₂ u).symm))

/-- It is an isomorphism from `(f ⊗ g) ⊗ h` to `f ⊗ (g ⊗ h)`. -/
theorem isIso_app_of_isAssociator {α} (h : p.IsAssociator p₂ α)
    (f : (⟨a⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟶ ⟨a₂⟩)
    (g : (⟨b⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟶ ⟨b₂⟩)
    (k : (⟨c⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟶ ⟨c₂⟩) :
    IsIso (show (p.left.tensorHom p₂.left).obj ((p.first.tensorHom p₂.first).obj (f, g), k) ⟶
      (p.right.tensorHom p₂.right).obj (f, (p.last.tensorHom p₂.last).obj (g, k)) from
        α.app ((f, g), k)) := by
  rw [(isAssociator_iff p p₂ α).1 h]
  exact inferInstanceAs (IsIso ((p.associator p₂).hom.app ((f, g), k)))

end Unique

section Cells

/-- A 2-morphism from the identity of `o` to itself acts on all 1-morphisms from `o` to `o`. -/
def centre {B : Type*} [Bicategory B] {o : B} (θ : 𝟙 o ⟶ 𝟙 o) : 𝟭 (o ⟶ o) ⟶ 𝟭 (o ⟶ o) where
  app g := (ρ_ g).inv ≫ g ◁ θ ≫ (ρ_ g).hom
  naturality g g' η := by
    simp only [Functor.id_obj, Functor.id_map, Category.assoc, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange_assoc, rightUnitor_naturality]

/-- On the identity it is the 2-morphism. -/
theorem centre_app_id {B : Type*} [Bicategory B] {o : B} (θ : 𝟙 o ⟶ 𝟙 o) :
    (centre θ).app (𝟙 o) = θ := by
  simp [centre, unitors_inv_equal]

/-- If there is one 1-morphism and there are two 2-morphisms, then there are different natural
transformations between isomorphic functors to the category of 1-morphisms. -/
theorem exists_natTrans_ne {B C : Type*} [Bicategory B] [Category C] {o : B}
    (hs : Subsingleton (o ⟶ o)) {φ ψ : 𝟙 o ⟶ 𝟙 o} (h : φ ≠ ψ) {F G : C ⥤ (o ⟶ o)} (e : F ≅ G)
    (x : C) : ∃ α β : F ⟶ G, α ≠ β := by
  refine ⟨e.hom ≫ Functor.whiskerLeft G (centre φ), e.hom ≫ Functor.whiskerLeft G (centre ψ),
    fun h' => h ?_⟩
  have h'' := NatTrans.congr_app ((cancel_epi _).1 h') x
  simp only [Functor.whiskerLeft_app] at h''
  rw [← centre_app_id φ, ← centre_app_id ψ]
  exact hs.elim (G.obj x) (𝟙 o) ▸ h''

/-- The symmetric monoidal 2-category with one object, one 1-morphism and the natural numbers as
2-morphisms. -/
abbrev natCells : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  (barGamma 2).obj (AddCommMonCat.of ℕ)

/-- It has one 1-morphism. -/
theorem subsingleton_hom {hX : IsNFoldSegal (natCells.obj (1 : ℕ))}
    (x y : HomotopyBicategory (natCells.obj (1 : ℕ)) hX) : Subsingleton (x ⟶ y) := by
  refine ⟨fun f g => congrArg HomotopyBicategory.homMk
    (?_ : HomotopyBicategory.Hom.arrow f = HomotopyBicategory.Hom.arrow g)⟩
  have : Subsingleton (((natCells.obj (1 : ℕ)).obj
      (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌) :=
    barGamma.subsingleton_obj (A := ℕ) 1 (i := 1) rfl
  exact hoPullback.fst_app_injective ((barGamma.hasConstantPaths_obj ℕ 1 _).tensor
    (barGamma.hasConstantPaths_obj ℕ 1 _)) _ _ (this.elim _ _)

/-- An isomorphism of n-fold Segal spaces is faithful on 2-morphisms. -/
theorem faithful_mapFunctor_inv {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (e : X ≅ Y) (a b : HomotopyBicategory Y hY) :
    ((homotopyBicategoryMap (hY := hX) e.inv).mapFunctor a b).Faithful := by
  have h (f : Y ⟶ Y) (hf : 𝟙 Y = f) :
      ((homotopyBicategoryMap (hX := hY) (hY := hY) f).mapFunctor a b).Faithful := by
    subst hf
    have h : (homotopyBicategoryMap (hX := hY) (hY := hY) (𝟙 Y)).mapFunctor a b = 𝟭 _ :=
      (congrArg (fun q => FirstHoCat.map q) (simplexSpaceMap_id ![a.obj, b.obj])).trans
        FirstHoCat.map_id
    exact h ▸ Functor.Faithful.id
  have H : (homotopyBicategoryMap (hX := hY) (hY := hY) (e.inv ≫ e.hom)).mapFunctor a b =
      (homotopyBicategoryMap (hY := hX) e.inv).mapFunctor a b ⋙
        (homotopyBicategoryMap (hY := hY) e.hom).mapFunctor _ _ :=
    simplexDiagramMap_comp e.inv e.hom (DiagramMap.image_pair _ _ _) (DiagramMap.image_pair _ _ _) _
  have : ((homotopyBicategoryMap (hY := hX) e.inv).mapFunctor a b ⋙
      (homotopyBicategoryMap (hY := hY) e.hom).mapFunctor _ _).Faithful :=
    H ▸ h _ e.inv_hom_id.symm
  exact Functor.Faithful.of_comp _ ((homotopyBicategoryMap (hY := hY) e.hom).mapFunctor _ _)

/-- Different 2-morphisms over one 1-morphism stay different under an isomorphism. -/
theorem exists_ne_of_iso {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)
    (hY : IsNFoldSegal Y) (e : X ≅ Y) (y : Y.Obj)
    (h : ∃ W : (Y.homSpace y y).Obj, ∃ u v : SSet.π₀
      (((Y.homSpace y y).homSpace W W).obj (op (zeroIndex n))), u ≠ v) :
    ∃ (f : (⟨objMap e.inv y⟩ : HomotopyBicategory X hX) ⟶ ⟨objMap e.inv y⟩) (φ ψ : f ⟶ f),
      φ ≠ ψ := by
  obtain ⟨W, u, v, h⟩ := h
  have := faithful_mapFunctor_inv hX hY e ⟨y⟩ ⟨y⟩
  obtain ⟨φ, ψ, h⟩ : ∃ φ ψ : @Quiver.Hom (FirstHoCat (Y.homSpace y y)
    (isSegalSpace_zeroSlice (hY.homSpace y y))) _ ⟨W⟩ ⟨W⟩, φ ≠ ψ := ⟨u, v, h⟩
  exact ⟨_, _, _, fun e' =>
    h (((homotopyBicategoryMap (hY := hX) e.inv).mapFunctor ⟨y⟩ ⟨y⟩).map_injective e')⟩

/-- It has different 2-morphisms. -/
theorem exists_ne_cells {hX : IsNFoldSegal (natCells.obj (1 : ℕ))}
    (o : HomotopyBicategory (natCells.obj (1 : ℕ)) hX) : ∃ φ ψ : 𝟙 o ⟶ 𝟙 o, φ ≠ ψ := by
  have hs : Subsingleton (natCells.obj (1 : ℕ)).Obj :=
    barGamma.subsingleton_obj (A := ℕ) 1 (i := 0) rfl
  have two (k : Fin 0 → SimplexCategory) (hk : k = fun _ => ⦋1⦌) :
      ∃ c d : (barSet 0 (Fin 1 → ℕ)).obj (op k), c ≠ d := by
    subst hk
    exact ⟨(barSet.cubeEquiv (k := 0) (Fin 1 → ℕ)).symm 0, (barSet.cubeEquiv (k := 0) _).symm 1,
      fun h => zero_ne_one ((barSet.cubeEquiv (k := 0) (Fin 1 → ℕ)).symm.injective h)⟩
  obtain ⟨c, d, hcd⟩ := two (zeroIndex 0) (funext fun i => i.elim0)
  obtain ⟨f, φ, ψ, h⟩ := exists_ne_of_iso hX (bar_isNFoldSegal _) (barGammaObjIso ℕ 1) _
    (exists_two_cells_bar_of_ne (n := 0) (Fin 1 → ℕ) (barSet.zero _ _) (op (zeroIndex 0)) hcd)
  obtain rfl : ⟨objMap (barGammaObjIso ℕ 1).inv (barSet.zero _ _)⟩ = o :=
    congrArg HomotopyBicategory.mk (hs.elim _ o.obj)
  obtain rfl := (subsingleton_hom _ _).elim f (𝟙 _)
  exact ⟨φ, ψ, h⟩

/-- In the symmetric monoidal 2-category with one object, one 1-morphism and the natural numbers as
2-morphisms some natural transformation from `(f ⊗ g) ⊗ h` to `f ⊗ (g ⊗ h)` is not the associativity
isomorphism. -/
theorem exists_not_isAssociator : ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (hA : IsSymmetricMonoidal A) (o : (A.obj (1 : ℕ)).Obj)
    (p : TripleWitness hA o o o o o o) (α : _), ¬ p.IsAssociator p α := by
  have hs : Subsingleton (natCells.obj (1 : ℕ)).Obj :=
    barGamma.subsingleton_obj (A := ℕ) 1 (i := 0) rfl
  have hA : IsSymmetricMonoidal natCells := isSymmetricMonoidal_barGamma ℕ
  let p : TripleWitness hA (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) :=
    ⟨fun _ => 0, .ofEq (hs.elim _ _), .ofEq (hs.elim _ _), .ofEq (hs.elim _ _),
      .ofEq (hs.elim _ _), .ofEq (hs.elim _ _), .ofEq (hs.elim _ _)⟩
  obtain ⟨φ, ψ, h⟩ := exists_ne_cells (hX := hA.1 (1 : ℕ)) ⟨fun _ => 0⟩
  obtain ⟨α, β, hαβ⟩ := exists_natTrans_ne (subsingleton_hom _ _) h (p.associator p)
    ((𝟙 _, 𝟙 _), 𝟙 _)
  refine ⟨natCells, hA, _, p, ?_⟩
  by_contra! H
  exact hαβ (((isAssociator_iff p p _).1 (H α)).trans ((isAssociator_iff p p _).1 (H β)).symm)

end Cells

end Published2.GammaTensorAssociatorTests
