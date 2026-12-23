/-
Tests for induced modules over the algebra of functions on a group.
-/
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedModule
import Canon.Lemmas.TensorCat.Gauging.RepFunctor
import Canon.Published2.DeEquivariantization.Induced
import Canon.Published2.Induction.Sanity
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Data.Rat.Init

/-!
# Tests for induced modules over the algebra of functions on a group

* A function on the group acts on the summand of `g` as the multiplication by its value at `g`.
* Without its module structure the induced module is the induced equivariant object.
* When idempotents split in the category, it is equivalent to the category of modules.
* In graded vector spaces, the function that is one at the unit element and zero elsewhere acts on
  the summand of the unit element as the identity.
-/

namespace Published2.DeEquivariantization.InducedSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat MonObj
open scoped Obj

universe w v u

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {a : GroupAction G C}

section

theorem whiskerRight_comp_tensorHom_leftUnitor [MonoidalPreadditive C] [MonoidalLinear k C]
    {A X Y : C} {x : 𝟙_ C ⟶ A} {v : A ⟶ 𝟙_ C} {c : k} (h : x ≫ v = c • 𝟙 (𝟙_ C)) (p : X ⟶ Y) :
    x ▷ X ≫ (v ⊗ₘ p) ≫ (λ_ Y).hom = c • (λ_ X).hom ≫ p := by
  rw [whiskerRight_comp_tensorHom_assoc, h, MonoidalCategory.tensorHom_def, Category.assoc,
    leftUnitor_naturality]
  simp

variable {F : Rep.FinDim k G ⥤ Equivariant a} [F.Monoidal]
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia F e) [∀ g, (a.F g).Linear k] [HasFiniteBiproducts C]

/-- A function on `G` acts on the summand `T_g X` of the induced module as the multiplication by its
value at `g`. -/
theorem smul_inducedModule [MonoidalPreadditive C] [MonoidalLinear k C] (X : C)
    (f : (Rep.FinDim.regularAlgebraMon k G).X.obj.V) (g : G) :
    e _ f ▷ (⨁ fun g => (a.F g).obj X) ≫
        (ModObj.smul (M := (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X)
          (X := (inducedModule he X).X)).1 ≫
          biproduct.π (fun g => (a.F g).obj X) g =
      eval k g f • (λ_ _).hom ≫ biproduct.π (fun g => (a.F g).obj X) g :=
  (congrArg (e _ f ▷ _ ≫ ·) (biproduct.lift_π _ _)).trans
    (whiskerRight_comp_tensorHom_leftUnitor (comp_value he g f) _)

/-- Without its module structure, the induced module is the induced equivariant object. -/
theorem inducedFunctor_comp_forget : inducedFunctor he ⋙ Mod.forget _ =
    Induction.functor a.toCategoryGroupAction ⋙
      (EquivariantObject.equivalenceEquivariant a).inverse :=
  rfl

end

section Action

open InductionSanity Preadditive

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C] {T : CategoryGroupAction G C}

/-- A morphism of induced objects is induced if it respects the summand of the unit element. -/
theorem exists_functor_map_eq {X Y : C} (φ : Induction.obj T X ⟶ Induction.obj T Y)
    (hφ : (biproduct.π (fun g => (T.F g).obj X) 1 ≫ biproduct.ι (fun g => (T.F g).obj X) 1) ≫
      φ.hom = φ.hom ≫ biproduct.π (fun g => (T.F g).obj Y) 1 ≫
        biproduct.ι (fun g => (T.F g).obj Y) 1) :
    ∃ ψ, (Induction.functor T).map ψ = φ := by
  have key (f : (⨁ fun g => (T.F g).obj X) ⟶ ⨁ fun g => (T.F g).obj Y)
      (hf : (biproduct.π (fun g => (T.F g).obj X) 1 ≫ biproduct.ι (fun g => (T.F g).obj X) 1) ≫ f =
        f ≫ biproduct.π (fun g => (T.F g).obj Y) 1 ≫ biproduct.ι (fun g => (T.F g).obj Y) 1) :
      ∃ ψ, T.unitIso.inv.app X ≫ biproduct.ι (fun g => (T.F g).obj X) 1 ≫
        biproduct.map (fun g => (T.F g).map ψ) =
          T.unitIso.inv.app X ≫ biproduct.ι (fun g => (T.F g).obj X) 1 ≫ f := by
    let ψ : X ⟶ Y := T.unitIso.inv.app X ≫ biproduct.ι (fun g => (T.F g).obj X) 1 ≫ f ≫
      biproduct.π (fun g => (T.F g).obj Y) 1 ≫ T.unitIso.hom.app Y
    have h := T.unitIso.inv.naturality ψ
    simp only [Functor.id_map] at h
    refine ⟨ψ, ?_⟩
    rw [biproduct.ι_map, ← reassoc_of% h]
    simp [ψ, ← hf]
  obtain ⟨ψ, hψ⟩ := key φ.hom hφ
  exact ⟨ψ, EquivariantObject.hom_ext (biproduct.hom_ext' _ _ fun g =>
    (map_unitIso_inv_ι T _ _ ((Induction.functor T).map ψ).comm g).symm.trans
      ((congrArg (fun f => (T.F g).map f ≫ _) hψ).trans (map_unitIso_inv_ι T _ _ φ.comm g)))⟩

/-- An equivariant object is induced if it has orthogonal idempotents with sum one that the group
permutes. -/
theorem exists_iso_obj [Fintype G] [DecidableEq G] [IsIdempotentComplete C]
    (M : EquivariantObject T) {p : G → (M.obj ⟶ M.obj)}
    (hp : ∀ g h, p g ≫ p h = if g = h then p g else 0) (hsum : ∑ g, p g = 𝟙 _)
    (hu : ∀ h g, (T.F h).map (p g) ≫ (M.u h).hom = (M.u h).hom ≫ p (h * g)) :
    ∃ (Y : C) (H : Induction.obj T Y ≅ M), ∀ g,
      (biproduct.π (fun g => (T.F g).obj Y) g ≫ biproduct.ι (fun g => (T.F g).obj Y) g) ≫
        H.hom.hom = H.hom.hom ≫ p g := by
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split M.obj (p 1)
    ((hp 1 1).trans (if_pos rfl))
  have hu' (g : G) : (T.F g).map (p 1) ≫ (M.u g).hom = (M.u g).hom ≫ p g := by
    simpa using hu g 1
  have hi (g : G) : ((T.F g).map i ≫ (M.u g).hom) ≫ p g = (T.F g).map i ≫ (M.u g).hom := by
    rw [Category.assoc, ← hu', ← Functor.map_comp_assoc, ← hri, reassoc_of% hir]
  have hr (g : G) : p g ≫ (M.u g).inv ≫ (T.F g).map r = (M.u g).inv ≫ (T.F g).map r := by
    rw [← cancel_epi (M.u g).hom, ← reassoc_of% hu', Iso.hom_inv_id_assoc,
      ← Functor.map_comp, ← hri, Category.assoc, hir, Category.comp_id]
  have hHK : biproduct.desc (fun g => (T.F g).map i ≫ (M.u g).hom) ≫
      biproduct.lift (fun g => (M.u g).inv ≫ (T.F g).map r) = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun g => biproduct.hom_ext _ _ fun h => ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    obtain rfl | hg := eq_or_ne g h
    · simp [← Functor.map_comp, hir]
    · rw [biproduct.ι_π_ne _ hg, ← hr h, ← Category.assoc, ← hi g, Category.assoc,
        reassoc_of% hp, if_neg hg]
      simp
  have hKH : biproduct.lift (fun g => (M.u g).inv ≫ (T.F g).map r) ≫
      biproduct.desc (fun g => (T.F g).map i ≫ (M.u g).hom) = 𝟙 _ := by
    refine (congrArg (_ ≫ ·) ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (IsBilimit.total (biproduct.isBilimit _)).symm))).trans ?_
    simp only [sum_comp, comp_sum, ← hsum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [← Functor.map_comp_assoc, hri, hu']
  refine ⟨Y, EquivariantObject.isoMk ⟨_, _, hHK, hKH⟩ (structureIso_desc T M i), fun g => ?_⟩
  have key (g : G) : (biproduct.π (fun g => (T.F g).obj Y) g ≫
      biproduct.ι (fun g => (T.F g).obj Y) g) ≫
        biproduct.desc (fun g => (T.F g).map i ≫ (M.u g).hom) =
      biproduct.desc (fun g => (T.F g).map i ≫ (M.u g).hom) ≫ p g := by
    refine biproduct.hom_ext' _ _ fun h => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc, ← hi h, Category.assoc _ _ (p g),
      hp]
    obtain rfl | hg := eq_or_ne h g
    · simp [hi]
    · simp [biproduct.ι_π_ne_assoc _ hg, hg]
  exact key g

/-- Two modules are isomorphic if an isomorphism of the underlying objects respects the actions. -/
theorem nonempty_iso_of_smul {D : Type u} [Category.{v} D] [MonoidalCategory D] {A : D} [MonObj A]
    {M N : Mod D A} (E : M.X ≅ N.X)
    (h : ModObj.smul (M := A) (X := M.X) ≫ E.hom = A ◁ E.hom ≫ ModObj.smul (M := A) (X := N.X)) :
    Nonempty (M ≅ N) :=
  have : IsModHom A E.hom := ⟨h⟩
  ⟨⟨E.hom⟩, ⟨E.inv⟩, Mod.hom_ext _ _ E.hom_inv_id, Mod.hom_ext _ _ E.inv_hom_id⟩

omit [Group G] in
/-- An endomorphism of a direct sum that is the identity on one summand and zero on the others. -/
theorem eq_of_comp_π_eq_single_smul {k : Type w} [Field k] [Linear k C] [DecidableEq G]
    {P : G → C} {f : ⨁ P ⟶ ⨁ P} {x : G}
    (h : ∀ g, f ≫ biproduct.π P g = (Pi.single x (1 : k) : G → k) g • biproduct.π P g) :
    f = biproduct.π P x ≫ biproduct.ι P x := by
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [h, Category.assoc]
  obtain rfl | hg := eq_or_ne g x
  · simp
  · rw [biproduct.ι_π_ne _ hg.symm, Pi.single_eq_of_ne hg, zero_smul, comp_zero]

/-- The functor to the induced objects is faithful. -/
theorem faithful_functor (T : CategoryGroupAction G C) : (Induction.functor T).Faithful where
  map_injective {X Y} f f' h := by
    have h1 := congrArg (biproduct.ι (fun g => (T.F g).obj X) 1 ≫ ·)
      (congrArg EquivariantObject.Hom.hom h)
    have h2 (f : X ⟶ Y) : biproduct.ι (fun g => (T.F g).obj X) 1 ≫
        ((Induction.functor T).map f).hom =
          (T.F 1).map f ≫ biproduct.ι (fun g => (T.F g).obj Y) 1 :=
      biproduct.ι_map (fun g => (T.F g).map f) 1
    exact (T.F 1).map_injective ((cancel_mono _).1 ((h2 f).symm.trans (h1.trans (h2 f'))))

end Action

section Equivalence

open Gauging

variable [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [∀ g, (a.F g).Linear k]
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)

/-- The function that is one at `x` and zero elsewhere acts on the induced module as the projection
to the summand of `x`. -/
theorem pointAct_inducedModule [Fintype G] [DecidableEq G] {P : RegularPoints T}
    (hP : ∀ x, P.point x = e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single x (1 : k) : G → k))
    (X : C) (x : G) : P.pointAct (inducedModule he X) x =
      biproduct.π (fun g => (a.F g).obj X) x ≫ biproduct.ι (fun g => (a.F g).obj X) x := by
  refine eq_of_comp_π_eq_single_smul (k := k) fun g => ?_
  have h := smul_inducedModule he X (Pi.single x (1 : k) : G → k) g
  rw [← hP x] at h
  exact (Category.assoc _ _ _).trans ((congrArg ((λ_ _).inv ≫ ·)
    ((Category.assoc _ _ _).trans h)).trans
      (by rw [Linear.comp_smul, Iso.inv_hom_id_assoc]; rfl))

/-- When idempotents split in `C`, the functor from `C` to the modules over the algebra of functions
on `G` in the equivariantization of `C` is an equivalence. -/
theorem isEquivalence_inducedFunctor [IsIdempotentComplete C] :
    (inducedFunctor he).IsEquivalence := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨P, hP⟩ := exists_regularPoints T he
  refine { faithful := ?_, full := ⟨fun {X Y} f => ?_⟩, essSurj := ⟨fun M => ?_⟩ }
  · have := faithful_functor a.toCategoryGroupAction
    exact Functor.Faithful.of_comp_eq (inducedFunctor_comp_forget he)
  · let φ : Induction.obj a.toCategoryGroupAction X ⟶ Induction.obj a.toCategoryGroupAction Y :=
      (EquivariantObject.equivalenceEquivariant a).functor.map f.hom
    obtain ⟨ψ, hψ⟩ := exists_functor_map_eq φ ((congrArg (· ≫ f.hom.1)
      (pointAct_inducedModule he hP X 1).symm).trans ((P.pointAct_naturality f 1).trans
        (congrArg (f.hom.1 ≫ ·) (pointAct_inducedModule he hP Y 1))))
    exact ⟨ψ, Mod.hom_ext _ _
      (congrArg (EquivariantObject.equivalenceEquivariant a).inverse.map hψ)⟩
  · obtain ⟨Y, H, hH⟩ := exists_iso_obj
      ((EquivariantObject.equivalenceEquivariant a).functor.obj M.X) (P.pointAct_comp M)
        (P.sum_pointAct M) (P.map_pointAct M)
    let E : (inducedModule he Y).X ≅ M.X :=
      (EquivariantObject.equivalenceEquivariant a).inverse.mapIso H
    exact ⟨Y, nonempty_iso_of_smul E (P.smul_comp_of_pointAct (M := inducedModule he Y) (N := M)
      E.hom fun x => (congrArg (· ≫ E.hom.1) (pointAct_inducedModule he hP Y x)).trans (hH x))⟩

end Equivalence

section Example

open Gauging groupCohomology

/-- In graded vector spaces, the function that is one at the unit element and zero at the other
element acts on the summand of the unit element as the identity. -/
theorem smul_single (S : BraidedGCrossed ℚ ℤˣ (VecG ℚ (1 : mulCocycles₃ ℤˣ ℚˣ))) (X) :
    repVec _ (Rep.FinDim.regularAlgebraMon ℚ ℤˣ).X (Pi.single 1 1 : ℤˣ → ℚ) ▷ _ ≫
        (Equivariant.forget _).map (ModObj.smul
          (M := ((repFunctor S.action).mapMon.obj (Rep.FinDim.regularAlgebraMon ℚ ℤˣ)).X)
          (X := (inducedModule (isRepEmbeddingVia_repFunctor S) X).X)) ≫
            biproduct.π (fun g => (S.action.F g).obj X) 1 =
      (λ_ _).hom ≫ biproduct.π (fun g => (S.action.F g).obj X) 1 :=
  (smul_inducedModule (isRepEmbeddingVia_repFunctor S) X (Pi.single 1 1 : ℤˣ → ℚ) 1).trans
    ((congrArg (· • _) (Pi.single_eq_same (M := fun _ : ℤˣ => ℚ) 1 1)).trans (one_smul ℚ _))

end Example

end Published2.DeEquivariantization.InducedSanity
