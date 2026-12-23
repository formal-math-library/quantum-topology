import Canon.Lemmas.GroupCohomology.SignCocycle
import Canon.Lemmas.TensorCat.BoundaryStrip.FusionEquivalence
import Canon.Lemmas.TensorCat.BoundaryStrip.NonCommutingEndofunctors
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.SelfInverseTwist
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.GappedBoundary.Excitation
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Tests for boundary excitations

* Boundary excitations: they are the modules over the algebra of boundary strips, a strip
  `(x, u, v)` acting by `u`, `x` and `v`, the product of two strips being the stacked one and the
  empty strip acting as one; a morphism of excitations is a map that commutes with all strips.
  A module endofunctor `F` gives the excitation `Hom(a, F b)`; the string of the unit object
  acts invertibly, so there is no excitation on nonzero spaces with vanishing strips. Conversely
  a finite-dimensional representation of the strips by their product, unit and slides comes from
  one excitation, and over a finite semisimple category every excitation is that of a module
  endofunctor, morphisms being those of module endofunctors.
* The vacuum: its spaces are the morphisms of `M`, for vector spaces over themselves one state
  between unit labels, and every string passes it by acting on the morphism.
* Fusion: composition exhibits the vacuum as its own fusion with itself, every excitation is its
  own fusion with the vacuum on either side, composition of module endofunctors is fusion, the
  fused excitation is unique up to isomorphism, and the zero pairing is no fusion.
* Example: on the boundary of the toric code by graded vector spaces over themselves a charge is
  not the vacuum, two charges fuse to it, and every excitation is made of the two.
* Fusion equivalences: the module endofunctors of vector spaces, with the opposite composition,
  are the excitations; a category with zero unit object is not; states of the unit join by
  composition. Two categories with a fusion equivalence onto the excitations of one boundary are
  tensor equivalent, so graded vector spaces with the sign cocycle as associator are not the
  excitations on the boundary of the toric code.
-/

namespace TensorCat.BoundaryExcitationSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open BoundaryExcitation

universe w v u v₂ u₂

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

section Strips

variable (E : BoundaryExcitation k C M)

/-- The action of the strip made of a string `x`, of `u` before the excitation and of `v` after
it. -/
def act {a b a' b' : M} (x : C) (u : a' ⟶ x ⊙ₗ a) (v : x ⊙ₗ b ⟶ b') :
    E.obj a b →ₗ[k] E.obj a' b' :=
  E.mapRight a' v ∘ₗ E.mapLeft _ u ∘ₗ E.strip x a b

/-- The empty strip acts as one. -/
theorem act_unit (a b : M) (e : E.obj a b) :
    act E (𝟙_ C) (λₗ a).inv (λₗ b).hom e = e := by
  simp only [act, LinearMap.comp_apply, E.strip_unit]
  rw [← E.mapLeft_comp, Iso.inv_hom_id, E.mapLeft_id, ← E.mapRight_comp, Iso.inv_hom_id,
    E.mapRight_id]

/-- Two strips act one after the other as the stacked strip. -/
theorem act_act {a b a' b' a'' b'' : M} (x y : C) (u : a' ⟶ x ⊙ₗ a) (v : x ⊙ₗ b ⟶ b')
    (u' : a'' ⟶ y ⊙ₗ a') (v' : y ⊙ₗ b' ⟶ b'') (e : E.obj a b) :
    act E y u' v' (act E x u v e) =
      act E (y ⊗ x) (u' ≫ y ⊴ₗ u ≫ (αₗ y x a).inv) ((αₗ y x b).hom ≫ y ⊴ₗ v ≫ v') e := by
  simp only [act, LinearMap.comp_apply, E.strip_mapRight, E.strip_mapLeft, E.strip_tensor,
    ← E.mapLeft_comp, E.mapRight_mapLeft, ← E.mapRight_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- A morphism of strings slides from one side of the excitation to the other. -/
theorem act_slide {a b a' b' : M} {x y : C} (g : x ⟶ y) (u : a' ⟶ x ⊙ₗ a) (v : y ⊙ₗ b ⟶ b')
    (e : E.obj a b) : act E x u (g ⊵ₗ b ≫ v) e = act E y (u ≫ g ⊵ₗ a) v e := by
  simp only [act, LinearMap.comp_apply, E.mapRight_mapLeft, E.mapRight_comp, E.mapLeft_comp,
    ← E.strip_slide g a b e]

/-- The change of the label before an excitation is the action of a strip without string. -/
theorem mapLeft_eq_act {a a' b : M} (f : a' ⟶ a) (e : E.obj a b) :
    E.mapLeft b f e = act E (𝟙_ C) (f ≫ (λₗ a).inv) (λₗ b).hom e := by
  simp only [act, LinearMap.comp_apply, E.strip_unit, ← E.mapLeft_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, E.mapRight_mapLeft, ← E.mapRight_comp, E.mapRight_id]

/-- The change of the label after an excitation is the action of a strip without string. -/
theorem mapRight_eq_act {a b b' : M} (g : b ⟶ b') (e : E.obj a b) :
    E.mapRight a g e = act E (𝟙_ C) (λₗ a).inv ((λₗ b).hom ≫ g) e := by
  simp only [act, LinearMap.comp_apply, E.strip_unit, ← E.mapLeft_comp, Iso.inv_hom_id,
    E.mapLeft_id, ← E.mapRight_comp, Iso.inv_hom_id_assoc]

/-- Morphisms of excitations are the maps that commute with the action of all strips. -/
theorem exists_hom_iff_commute_act (E' : BoundaryExcitation k C M)
    (φ : ∀ a b : M, E.obj a b →ₗ[k] E'.obj a b) :
    (∃ f : E ⟶ E', Hom.app f = φ) ↔
      ∀ {a b a' b' : M} (x : C) (u : a' ⟶ x ⊙ₗ a) (v : x ⊙ₗ b ⟶ b') (e : E.obj a b),
        φ a' b' (act E x u v e) = act E' x u v (φ a b e) := by
  constructor
  · rintro ⟨f, rfl⟩ a b a' b' x u v e
    simp only [act, LinearMap.comp_apply, f.mapRight_app, f.mapLeft_app, f.strip_app]
  · intro h
    refine ⟨⟨φ, fun b f e => ?_, fun a _ _ g e => ?_, fun x a b e => ?_⟩, rfl⟩
    · rw [mapLeft_eq_act, mapLeft_eq_act, h]
    · rw [mapRight_eq_act, mapRight_eq_act, h]
    · simpa [act, E.mapLeft_id, E.mapRight_id, E'.mapLeft_id, E'.mapRight_id] using
        h x (𝟙 _) (𝟙 _) e

/-- The string of the unit object is pulled around an excitation invertibly. -/
theorem strip_unit_injective (a b : M) : Function.Injective (E.strip (𝟙_ C) a b) := by
  intro e e' h
  simpa only [act, LinearMap.comp_apply, h] using
    (act_unit E a b e).symm.trans ((congrArg (fun t => E.mapRight a (λₗ b).hom
      (E.mapLeft _ (λₗ a).inv t)) h).trans (act_unit E a b e'))

/-- Non-example: excitations with vanishing strips are zero. -/
theorem subsingleton_of_strip_eq_zero (h : ∀ x a b, E.strip x a b = 0) (a b : M) :
    Subsingleton (E.obj a b) :=
  ⟨fun e e' => strip_unit_injective E a b (by simp [h])⟩

end Strips

section Representation

variable {V : M → M → ModuleCat.{v₂} k}
  (α : ∀ {a b a' b' : M} (x : C),
    (a' ⟶ x ⊙ₗ a) →ₗ[k] (x ⊙ₗ b ⟶ b') →ₗ[k] V a b →ₗ[k] V a' b')
  (hone : ∀ (a b : M) (e : V a b), α (𝟙_ C) (λₗ a).inv (λₗ b).hom e = e)
  (hmul : ∀ {a b a' b' a'' b'' : M} (x y : C) (u : a' ⟶ x ⊙ₗ a) (v : x ⊙ₗ b ⟶ b')
    (u' : a'' ⟶ y ⊙ₗ a') (v' : y ⊙ₗ b' ⟶ b'') (e : V a b),
    α y u' v' (α x u v e) =
      α (y ⊗ x) (u' ≫ y ⊴ₗ u ≫ (αₗ y x a).inv) ((αₗ y x b).hom ≫ y ⊴ₗ v ≫ v') e)
  (hslide : ∀ {a b a' b' : M} {x y : C} (g : x ⟶ y) (u : a' ⟶ x ⊙ₗ a) (v : y ⊙ₗ b ⟶ b')
    (e : V a b), α x u (g ⊵ₗ b ≫ v) e = α y (u ≫ g ⊵ₗ a) v e)

include hmul hslide

/-- A strip without string after a strip changes its two ends. -/
theorem rep_unit_rep {a b a' b' a'' b'' : M} (x : C) (u : a' ⟶ x ⊙ₗ a) (v : x ⊙ₗ b ⟶ b')
    (f : a'' ⟶ a') (g : b' ⟶ b'') (e : V a b) :
    α (𝟙_ C) (f ≫ (λₗ a').inv) ((λₗ b').hom ≫ g) (α x u v e) = α x (f ≫ u) (v ≫ g) e := by
  rw [hmul]
  have h : (αₗ (𝟙_ C) x b).hom ≫ 𝟙_ C ⊴ₗ v ≫ (λₗ b').hom ≫ g =
      (λ_ x).hom ⊵ₗ b ≫ v ≫ g := by simp
  rw [h, hslide]
  exact congrArg (fun t => α x t (v ≫ g) e) (by simp)

/-- A strip without string before a strip changes the middle of it. -/
theorem rep_rep_unit {a b a' b' a'' b'' : M} (x : C) (f : a' ⟶ a) (g : b ⟶ b')
    (u : a'' ⟶ x ⊙ₗ a') (v : x ⊙ₗ b' ⟶ b'') (e : V a b) :
    α x u v (α (𝟙_ C) (f ≫ (λₗ a).inv) ((λₗ b).hom ≫ g) e) =
      α x (u ≫ x ⊴ₗ f) (x ⊴ₗ g ≫ v) e := by
  rw [hmul]
  have h : (αₗ x (𝟙_ C) b).hom ≫ x ⊴ₗ ((λₗ b).hom ≫ g) ≫ v =
      (ρ_ x).hom ⊵ₗ b ≫ x ⊴ₗ g ≫ v := by simp
  rw [h, hslide]
  exact congrArg (fun t => α x t (x ⊴ₗ g ≫ v) e) (by simp)

omit hmul hslide in
/-- The changes of the two labels as one strip without string. -/
def repChange {a a' b b' : M} (f : a' ⟶ a) (g : b ⟶ b') : V a b →ₗ[k] V a' b' :=
  α (𝟙_ C) (f ≫ (λₗ a).inv) ((λₗ b).hom ≫ g)

/-- Changes of labels compose. -/
theorem repChange_repChange {a a' a'' b b' b'' : M} (f : a' ⟶ a) (g : b ⟶ b') (f' : a'' ⟶ a')
    (g' : b' ⟶ b'') (e : V a b) :
    repChange α f' g' (repChange α f g e) = repChange α (f' ≫ f) (g ≫ g') e := by
  simp [repChange, rep_unit_rep α hmul hslide]

/-- A change of labels after a strip changes its two ends. -/
theorem repChange_rep {a b a' b' a'' b'' : M} (x : C) (u : a' ⟶ x ⊙ₗ a) (v : x ⊙ₗ b ⟶ b')
    (f : a'' ⟶ a') (g : b' ⟶ b'') (e : V a b) :
    repChange α f g (α x u v e) = α x (f ≫ u) (v ≫ g) e :=
  rep_unit_rep α hmul hslide x u v f g e

include hone

/-- The excitation of a finite-dimensional representation of the strips. -/
def ofRep [∀ a b, Module.Finite k (V a b)] : BoundaryExcitation k C M where
  obj := V
  finite a b := inferInstance
  mapLeft {a a'} b :=
    { toFun := fun f => repChange α f (𝟙 b)
      map_add' := fun f f' => by simp [repChange, Preadditive.add_comp, map_add]
      map_smul' := fun r f => by simp [repChange, Linear.smul_comp, map_smul] }
  mapRight a {b b'} :=
    { toFun := fun g => repChange α (𝟙 a) g
      map_add' := fun g g' => by simp [repChange, Preadditive.comp_add, map_add]
      map_smul' := fun r g => by simp [repChange, Linear.comp_smul, map_smul] }
  strip x a b := α x (𝟙 _) (𝟙 _)
  mapLeft_id a b e := by simp [repChange, hone]
  mapLeft_comp b f g e := by simp [repChange_repChange α hmul hslide]
  mapRight_id a b e := by simp [repChange, hone]
  mapRight_comp a _ _ _ f g e := by simp [repChange_repChange α hmul hslide]
  mapRight_mapLeft f g e := by simp [repChange_repChange α hmul hslide]
  strip_mapLeft x _ _ b f e :=
    (rep_rep_unit α hmul hslide x f (𝟙 b) (𝟙 _) (𝟙 _) e).trans
      ((by simp : _ = α x ((x ⊴ₗ f) ≫ 𝟙 _) (𝟙 _ ≫ 𝟙 _) e).trans
        (rep_unit_rep α hmul hslide x (𝟙 _) (𝟙 _) (x ⊴ₗ f) (𝟙 _) e).symm)
  strip_mapRight x a _ _ g e :=
    (rep_rep_unit α hmul hslide x (𝟙 a) g (𝟙 _) (𝟙 _) e).trans
      ((by simp : _ = α x (𝟙 _ ≫ 𝟙 _) (𝟙 _ ≫ x ⊴ₗ g) e).trans
        (rep_unit_rep α hmul hslide x (𝟙 _) (𝟙 _) (𝟙 _) (x ⊴ₗ g) e).symm)
  strip_slide {x y} g a b e := by
    change repChange α (𝟙 _) (g ⊵ₗ b) (α x (𝟙 _) (𝟙 _) e) =
      repChange α (g ⊵ₗ a) (𝟙 _) (α y (𝟙 _) (𝟙 _) e)
    simpa [repChange_rep α hmul hslide] using hslide g (𝟙 _) (𝟙 _) e
  strip_tensor x y a b e := by
    change _ = repChange α (αₗ x y a).hom (𝟙 _)
      (repChange α (𝟙 _) (αₗ x y b).inv (α x (𝟙 _) (𝟙 _) (α y (𝟙 _) (𝟙 _) e)))
    simp [hmul y x, repChange_rep α hmul hslide]
  strip_unit a b e := by
    change _ = repChange α (λₗ a).hom (𝟙 _) (repChange α (𝟙 a) (λₗ b).inv e)
    rw [repChange_repChange α hmul hslide]
    simp [repChange]

/-- Example: a representation of the strips is the action of the strips on its excitation. -/
theorem act_ofRep [∀ a b, Module.Finite k (V a b)] {a b a' b' : M} (x : C) (u : a' ⟶ x ⊙ₗ a)
    (v : x ⊙ₗ b ⟶ b') (e : V a b) :
    act (ofRep α hone hmul hslide) x u v e = α x u v e := by
  change repChange α (𝟙 _) v (repChange α u (𝟙 _) (α x (𝟙 _) (𝟙 _) e)) = α x u v e
  simp [repChange_rep α hmul hslide]

end Representation

section ModuleFunctors

variable [Preadditive C] [Linear k C] [ActionLinear k C M]

/-- Example: over a finite semisimple category every excitation is that of a module
endofunctor. -/
theorem exists_iso_excitation [IsAlgClosed k] [RightRigidCategory C] [IsFiniteAbelian k M]
    [IsSemisimple M] (E : BoundaryExcitation k C M) :
    ∃ F : ModuleEnd k C M, Nonempty (E ≅ BoundaryStrip.excitation F) := by
  obtain ⟨F, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := BoundaryStrip.excitationFunctor k C M) E
  exact ⟨F.unmop, ⟨i.symm⟩⟩

/-- Over a finite semisimple category the states of an excitation are morphisms into the values
of one module endofunctor. -/
theorem exists_equiv_hom [IsAlgClosed k] [RightRigidCategory C] [IsFiniteAbelian k M]
    [IsSemisimple M] (E : BoundaryExcitation k C M) :
    ∃ F : ModuleEnd k C M, ∀ a b : M,
      Nonempty (E.obj a b ≃ₗ[k] (a ⟶ F.toFunctor.obj b)) := by
  obtain ⟨F, ⟨i⟩⟩ := exists_iso_excitation E
  refine ⟨F, fun a b => ⟨{ i.hom.app a b with
    invFun := fun x => i.inv.app a b x
    left_inv := fun x => congrArg (fun t => Hom.app t a b x) i.hom_inv_id
    right_inv := fun x => congrArg (fun t => Hom.app t a b x) i.inv_hom_id }⟩⟩

/-- A morphism between the excitations of two module endofunctors composes all states with the
components of one and only one morphism of the endofunctors. -/
theorem existsUnique_natTrans [IsLocallyFinite k M] (F G : oppositeDualCat k C M)
    (φ : (BoundaryStrip.excitationFunctor k C M).obj F ⟶
      (BoundaryStrip.excitationFunctor k C M).obj G) :
    ∃! ν : F ⟶ G, ∀ (a b : M) (e : a ⟶ F.unmop.toFunctor.obj b),
      φ.app a b e = (e ≫ (ModuleEnd.natTrans ν.unmop).app b : a ⟶ G.unmop.toFunctor.obj b) := by
  obtain ⟨ν, rfl⟩ := (BoundaryStrip.excitationFunctor k C M).map_surjective φ
  refine ⟨ν, fun a b e => rfl, fun ν' h => ?_⟩
  exact (BoundaryStrip.excitationFunctor k C M).map_injective
    (Hom.ext (funext₂ fun a b => LinearMap.ext fun e => (h a b e).symm))

end ModuleFunctors

section Linear

variable [Preadditive C] [Linear k C] [ActionLinear k C M] [IsLocallyFinite k M]

/-- Example: a module endofunctor `F` is the excitation with states `Hom(a, F b)`. -/
theorem excitation_obj (F : ModuleEnd k C M) (a b : M) :
    (BoundaryStrip.excitation F).obj a b = ModuleCat.of k (a ⟶ F.toFunctor.obj b) :=
  rfl

/-- A string passes the excitation of `F` by the structure morphism of `F`. -/
theorem excitation_strip (F : ModuleEnd k C M) (x : C) (a b : M)
    (e : a ⟶ F.toFunctor.obj b) :
    (BoundaryStrip.excitation F).strip x a b e =
      (x ⊴ₗ e ≫ Functor.LaxLeftLinear.μₗ F.toFunctor x b : _ ⟶ _) :=
  rfl

/-- The states of the vacuum are the morphisms of `M`. -/
theorem vacuum_obj (a b : M) : (vacuum k C M).obj a b = ModuleCat.of k (a ⟶ b) :=
  rfl

/-- A string passes the vacuum by acting on the morphism. -/
theorem vacuum_strip (x : C) {a b : M} (e : a ⟶ b) :
    (vacuum k C M).strip x a b e = (x ⊴ₗ e : _ ⟶ _) :=
  rfl

/-- A strip acts on the vacuum by composition. -/
theorem act_vacuum {a b a' b' : M} (x : C) (u : a' ⟶ x ⊙ₗ a) (v : x ⊙ₗ b ⟶ b') (e : a ⟶ b) :
    act (vacuum k C M) x u v e = (u ≫ x ⊴ₗ e ≫ v : a' ⟶ b') :=
  Category.assoc u (x ⊴ₗ e) v

/-- Composition exhibits an excitation as its fusion with the vacuum after it. -/
def vacuumFusion (E : BoundaryExcitation k C M) : Fusion (vacuum k C M) E E where
  pairing a b c :=
    LinearMap.mk₂ k (fun (g : b ⟶ c) (e : E.obj a b) => E.mapRight a g e)
      (fun g g' e => LinearMap.congr_fun ((E.mapRight a).map_add g g') e)
      (fun r g e => LinearMap.congr_fun ((E.mapRight a).map_smul r g) e)
      (fun g _ _ => map_add (E.mapRight a g) _ _) (fun _ g _ => map_smul (E.mapRight a g) _ _)
  pairing_mapLeft b c f g e := E.mapRight_mapLeft f g e
  pairing_mapRight a b {_ _} f g e := E.mapRight_comp a g f e
  balanced a {_ _} c f g e := (E.mapRight_comp a f g e).symm
  pairing_strip x a b c g e := (E.strip_mapRight x a g e).symm
  universal a c N ν hν := by
    refine ⟨ν c (𝟙 c : c ⟶ c), fun b g e => ?_, fun h hh => LinearMap.ext fun e => ?_⟩
    · change ν c (𝟙 c : c ⟶ c) (E.mapRight a g e) = _
      rw [hν g (𝟙 c : c ⟶ c) e]
      exact congrArg (fun t => ν b t e) (Category.comp_id g)
    · exact (congrArg h (E.mapRight_id a c e).symm).trans (hh c (𝟙 c : c ⟶ c) e)

/-- Composition exhibits an excitation as its fusion with the vacuum before it. -/
def fusionVacuum (E : BoundaryExcitation k C M) : Fusion E (vacuum k C M) E where
  pairing a b c :=
    LinearMap.mk₂ k (fun (e : E.obj b c) (g : a ⟶ b) => E.mapLeft c g e)
      (fun _ _ g => map_add (E.mapLeft c g) _ _) (fun _ _ g => map_smul (E.mapLeft c g) _ _)
      (fun e g g' => LinearMap.congr_fun ((E.mapLeft c).map_add g g') e)
      (fun r e g => LinearMap.congr_fun ((E.mapLeft c).map_smul r g) e)
  pairing_mapLeft b c f e g := E.mapLeft_comp c f g e
  pairing_mapRight a b {_ _} f e g := (E.mapRight_mapLeft g f e).symm
  balanced a {_ _} c f e g := E.mapLeft_comp c g f e
  pairing_strip x a b c e g := (E.strip_mapLeft x c g e).symm
  universal a c N ν hν := by
    refine ⟨(ν a).flip (𝟙 a : a ⟶ a), fun b e g => ?_, fun h hh => LinearMap.ext fun e => ?_⟩
    · change ν a (E.mapLeft c g e) (𝟙 a : a ⟶ a) = _
      rw [← hν g e (𝟙 a : a ⟶ a)]
      exact congrArg (ν b e) (Category.id_comp g)
    · exact (congrArg h (E.mapLeft_id a c e).symm).trans (hh a e (𝟙 a : a ⟶ a))

/-- The vacuum fused with itself is the vacuum, two morphisms being joined by composition, the
first factor of the fusion being the morphism that follows. -/
theorem fusionVacuum_pairing {a b c : M} (g : b ⟶ c) (f : a ⟶ b) :
    (fusionVacuum (vacuum k C M)).pairing a b c g f = (f ≫ g : a ⟶ c) :=
  rfl

/-- Example: composition of module endofunctors is fusion, the first factor of the opposite
composition giving the first factor of the fusion. -/
theorem excitationFusion_pairing (F G : oppositeDualCat k C M) {a b c : M}
    (x : b ⟶ F.unmop.toFunctor.obj c) (y : a ⟶ G.unmop.toFunctor.obj b) :
    (BoundaryStrip.excitationFusion F G).pairing a b c x y =
      (y ≫ G.unmop.toFunctor.map x : _ ⟶ _) :=
  rfl

end Linear

section Fusion

variable {E E' E₁ E₂ : BoundaryExcitation k C M}

/-- The states of a fusion are spanned by joined states: maps that agree on them are equal. -/
theorem fusion_hom_ext (P : Fusion E E' E₁) {a c : M} {N : ModuleCat.{v₂} k}
    {h h' : E₁.obj a c →ₗ[k] N}
    (H : ∀ b e e', h (P.pairing a b c e e') = h' (P.pairing a b c e e')) : h = h' := by
  refine (P.universal a c N (fun b => (P.pairing a b c).compr₂ h') fun b b' f e e' => ?_).unique
    (fun b e e' => H b e e') fun _ _ _ => rfl
  exact congrArg h' (P.balanced a c f e e')

/-- Any two fusions of the same excitations are isomorphic by a map that respects joining. -/
theorem exists_iso_of_fusion (P : Fusion E E' E₁) (Q : Fusion E E' E₂) :
    ∃ i : E₁ ≅ E₂, ∀ a b c e e',
      i.hom.app a c (P.pairing a b c e e') = Q.pairing a b c e e' := by
  choose φ hφ _ using fun a c => (P.universal a c (E₂.obj a c) (fun b => Q.pairing a b c)
    fun _ _ f e e' => Q.balanced a c f e e')
  choose ψ hψ _ using fun a c => (Q.universal a c (E₁.obj a c) (fun b => P.pairing a b c)
    fun _ _ f e e' => P.balanced a c f e e')
  have h₁ : ∀ a c t, ψ a c (φ a c t) = t := fun a c => LinearMap.congr_fun (fusion_hom_ext P
    (h := ψ a c ∘ₗ φ a c) (h' := LinearMap.id) fun b e e' => by simp [hφ, hψ])
  have h₂ : ∀ a c t, φ a c (ψ a c t) = t := fun a c => LinearMap.congr_fun (fusion_hom_ext Q
    (h := φ a c ∘ₗ ψ a c) (h' := LinearMap.id) fun b e e' => by simp [hφ, hψ])
  have hl : ∀ {a a' : M} (c : M) (f : a' ⟶ a) t,
      φ a' c (E₁.mapLeft c f t) = E₂.mapLeft c f (φ a c t) := fun {a a'} c f =>
    LinearMap.congr_fun (fusion_hom_ext P (h := φ a' c ∘ₗ E₁.mapLeft c f)
      (h' := E₂.mapLeft c f ∘ₗ φ a c) fun b e e' => by
        simp [hφ, ← P.pairing_mapLeft, ← Q.pairing_mapLeft])
  have hr : ∀ (a : M) {c c' : M} (f : c ⟶ c') t,
      φ a c' (E₁.mapRight a f t) = E₂.mapRight a f (φ a c t) := fun a {c c'} f =>
    LinearMap.congr_fun (fusion_hom_ext P (h := φ a c' ∘ₗ E₁.mapRight a f)
      (h' := E₂.mapRight a f ∘ₗ φ a c) fun b e e' => by
        simp [hφ, ← P.pairing_mapRight, ← Q.pairing_mapRight])
  have hs : ∀ (x : C) (a c : M) t,
      φ _ _ (E₁.strip x a c t) = E₂.strip x a c (φ a c t) := fun x a c =>
    LinearMap.congr_fun (fusion_hom_ext P (h := φ _ _ ∘ₗ E₁.strip x a c)
      (h' := E₂.strip x a c ∘ₗ φ a c) fun b e e' => by
        simp [hφ, ← P.pairing_strip, ← Q.pairing_strip])
  refine ⟨{ hom := ⟨φ, @hl, @hr, hs⟩
            inv := ⟨ψ, ?_, ?_, ?_⟩
            hom_inv_id := ?_
            inv_hom_id := ?_ }, fun a b c => hφ a c b⟩
  · intro a a' c f t
    apply Function.LeftInverse.injective (h₁ a' c)
    rw [hl, h₂, h₂]
  · intro a c c' f t
    apply Function.LeftInverse.injective (h₁ a c')
    rw [hr, h₂, h₂]
  · intro x a c t
    apply Function.LeftInverse.injective (h₁ _ _)
    rw [hs, h₂, h₂]
  · exact Hom.ext (funext₂ fun a c => LinearMap.ext (h₁ a c))
  · exact Hom.ext (funext₂ fun a c => LinearMap.ext (h₂ a c))

/-- Non-example: the zero pairing exhibits no nonzero excitation as a fusion. -/
theorem subsingleton_of_pairing_eq_zero (P : Fusion E E' E₁)
    (h : ∀ a b c, P.pairing a b c = 0) (a c : M) : Subsingleton (E₁.obj a c) :=
  subsingleton_of_forall_eq 0 fun t => LinearMap.congr_fun
    (fusion_hom_ext P (h := (LinearMap.id : E₁.obj a c →ₗ[k] E₁.obj a c)) (h' := 0)
      fun b e e' => by simp [h]) t

end Fusion

section FusionEquivalence

variable [Preadditive C] [Linear k C] [ActionLinear k C M] [IsLocallyFinite k M]
  {D : Type*} [Category D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- The endomorphisms of the unit are those of the vacuum. -/
theorem nonempty_unit_end_equiv (F : FusionEquivalence (k := k) (C := C) (M := M) D) :
    Nonempty ((𝟙_ D ⟶ 𝟙_ D) ≃ (vacuum k C M ⟶ vacuum k C M)) :=
  ⟨F.equiv.fullyFaithfulFunctor.homEquiv.trans (F.unitIso.homCongr F.unitIso)⟩

/-- Non-example: a category with zero unit object does not describe the excitations of a
nonzero boundary. -/
theorem isEmpty_of_isZero_unit (h : IsZero (𝟙_ D)) (m : M) (hm : 𝟙 m ≠ 0) :
    IsEmpty (FusionEquivalence (k := k) (C := C) (M := M) D) :=
  ⟨fun F => hm (by
    have h0 : ∀ y : (F.equiv.functor.obj (𝟙_ D)).obj m m, y = 0 := fun y => by
      have := F.map_add_smul (𝟙 (𝟙_ D)) (𝟙 (𝟙_ D)) 1 m m y
      rw [h.eq_of_src ((1 : k) • 𝟙 (𝟙_ D) + 𝟙 (𝟙_ D)) (𝟙 _), F.equiv.functor.map_id,
        one_smul] at this
      exact add_left_cancel (this.symm.trans (add_zero y).symm)
    have h1 : ∀ y : (vacuum k C M).obj m m,
        F.unitIso.hom.app m m (F.unitIso.inv.app m m y) = y := fun y =>
      congrArg (fun t => Hom.app t m m y) F.unitIso.inv_hom_id
    exact (h1 (𝟙 m : m ⟶ m)).symm.trans
      ((congrArg (F.unitIso.hom.app m m) (h0 _)).trans (map_zero _)))⟩

/-- The unit laws at work: states of the image of the unit join as morphisms of `M` compose. -/
theorem unitIso_pairing (F : FusionEquivalence (k := k) (C := C) (M := M) D) (a b c : M)
    (x : (F.equiv.functor.obj (𝟙_ D)).obj b c) (y : (F.equiv.functor.obj (𝟙_ D)).obj a b) :
    F.unitIso.hom.app a c ((F.equiv.functor.map (λ_ (𝟙_ D)).hom).app a c
        ((F.fusion (𝟙_ D) (𝟙_ D)).pairing a b c x y)) =
      ((show a ⟶ b from F.unitIso.hom.app a b y) ≫ (show b ⟶ c from F.unitIso.hom.app b c x) :
        a ⟶ c) := by
  exact (congrArg (F.unitIso.hom.app a c) (F.unit_fusion (𝟙_ D) a b c x y)).trans
    (F.unitIso.hom.mapRight_app a _ y)

end FusionEquivalence

section Transport

variable {E E' E'' F F' F'' : BoundaryExcitation k C M}

theorem hom_inv_app (i : E ≅ F) (a b : M) (x : E.obj a b) : i.inv.app a b (i.hom.app a b x) = x :=
  congrArg (fun t => Hom.app t a b x) i.hom_inv_id

theorem inv_hom_app (i : E ≅ F) (a b : M) (x : F.obj a b) : i.hom.app a b (i.inv.app a b x) = x :=
  congrArg (fun t => Hom.app t a b x) i.inv_hom_id

/-- A fusion of excitations is a fusion of isomorphic ones. -/
def fusionOfIso (P : Fusion E E' E'') (i : F ≅ E) (i' : F' ≅ E') (i'' : E'' ≅ F'') :
    Fusion F F' F'' where
  pairing a b c := ((P.pairing a b c).compl₁₂ (i.hom.app b c) (i'.hom.app a b)).compr₂
    (i''.hom.app a c)
  pairing_mapLeft b c f e e' := by
    simp [i'.hom.mapLeft_app, P.pairing_mapLeft, i''.hom.mapLeft_app]
  pairing_mapRight a b {_ _} f e e' := by
    simp [i.hom.mapRight_app, P.pairing_mapRight, i''.hom.mapRight_app]
  balanced a {b b'} c f e e' := by
    simp [i'.hom.mapRight_app, P.balanced, i.hom.mapLeft_app]
  pairing_strip x a b c e e' := by
    simp [i.hom.strip_app, i'.hom.strip_app, P.pairing_strip, i''.hom.strip_app]
  universal a c N ν hν := by
    obtain ⟨h, hh, hu⟩ := P.universal a c N
      (fun b => (ν b).compl₁₂ (i.inv.app b c) (i'.inv.app a b)) fun b b' f e e' => by
        simp [i'.inv.mapRight_app, i.inv.mapLeft_app, hν]
    refine ⟨h ∘ₗ i''.inv.app a c, fun b e e' => ?_, fun h' hh' => ?_⟩
    · simp [hom_inv_app, hh]
    · rw [← hu (h' ∘ₗ i''.hom.app a c) fun b e e' => ?_]
      · ext x
        simp [inv_hom_app]
      · simpa [inv_hom_app] using hh' b (i.inv.app b c e) (i'.inv.app a b e')

end Transport

section Unique

variable [Fact (∀ (x : C) (a b : M), IsLinearMap k fun e : a ⟶ b => x ⊴ₗ e)] [IsLocallyFinite k M]
  {D : Type*} [Category D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {D' : Type*} [Category D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']

section States

variable (Φ : FusionEquivalence (k := k) (C := C) (M := M) D)

theorem map_comp_app {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (a b : M)
    (x : (Φ.equiv.functor.obj X).obj a b) :
    (Φ.equiv.functor.map (f ≫ g)).app a b x =
      (Φ.equiv.functor.map g).app a b ((Φ.equiv.functor.map f).app a b x) :=
  congrArg (fun t => Hom.app t a b x) (Φ.equiv.functor.map_comp f g)

theorem whiskerRight_app {X Y : D} (f : X ⟶ Y) (Z : D) (a b c : M)
    (x : (Φ.equiv.functor.obj X).obj b c) (y : (Φ.equiv.functor.obj Z).obj a b) :
    (Φ.equiv.functor.map (f ▷ Z)).app a c ((Φ.fusion X Z).pairing a b c x y) =
      (Φ.fusion Y Z).pairing a b c ((Φ.equiv.functor.map f).app b c x) y := by
  have h := Φ.fusion_natural f (𝟙 Z) a b c x y
  rw [tensorHom_id, Φ.equiv.functor.map_id] at h
  exact h

theorem whiskerLeft_app (X : D) {Y Z : D} (f : Y ⟶ Z) (a b c : M)
    (x : (Φ.equiv.functor.obj X).obj b c) (y : (Φ.equiv.functor.obj Y).obj a b) :
    (Φ.equiv.functor.map (X ◁ f)).app a c ((Φ.fusion X Y).pairing a b c x y) =
      (Φ.fusion X Z).pairing a b c x ((Φ.equiv.functor.map f).app a b y) := by
  have h := Φ.fusion_natural (𝟙 X) f a b c x y
  rw [id_tensorHom, Φ.equiv.functor.map_id] at h
  exact h

/-- Morphisms out of a product are equal when they agree on joined states. -/
theorem tensor_hom_ext {X Y Z : D} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ a b c x y, (Φ.equiv.functor.map f).app a c ((Φ.fusion X Y).pairing a b c x y) =
      (Φ.equiv.functor.map g).app a c ((Φ.fusion X Y).pairing a b c x y)) : f = g :=
  Φ.equiv.functor.map_injective (Hom.ext (funext₂ fun a c =>
    fusion_hom_ext (Φ.fusion X Y) fun b x y => h a b c x y))

/-- Morphisms out of a triple product are equal when they agree on joined states. -/
theorem tensor_tensor_hom_ext {X Y Z W : D} {f g : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : ∀ a b c d x y z,
      (Φ.equiv.functor.map f).app a d ((Φ.fusion (X ⊗ Y) Z).pairing a b d
        ((Φ.fusion X Y).pairing b c d x y) z) =
      (Φ.equiv.functor.map g).app a d ((Φ.fusion (X ⊗ Y) Z).pairing a b d
        ((Φ.fusion X Y).pairing b c d x y) z)) : f = g := by
  refine tensor_hom_ext Φ fun a b d t z => ?_
  exact LinearMap.congr_fun (fusion_hom_ext (Φ.fusion X Y)
    (h := (Φ.equiv.functor.map f).app a d ∘ₗ ((Φ.fusion (X ⊗ Y) Z).pairing a b d).flip z)
    (h' := (Φ.equiv.functor.map g).app a d ∘ₗ ((Φ.fusion (X ⊗ Y) Z).pairing a b d).flip z)
    fun c x y => h a b c d x y z) t

end States

/-- The excitations determine the monoidal category: two categories with a fusion equivalence
onto the excitations of one boundary are tensor equivalent. -/
theorem isTensorEquivalent_of_fusionEquivalence
    (Φ : FusionEquivalence (k := k) (C := C) (M := M) D)
    (Ψ : FusionEquivalence (k := k) (C := C) (M := M) D') : IsTensorEquivalent k D D' := by
  let T : D ⥤ D' := Φ.equiv.functor ⋙ Ψ.equiv.inverse
  let θ : ∀ X, Ψ.equiv.functor.obj (T.obj X) ≅ Φ.equiv.functor.obj X :=
    fun X => Ψ.equiv.counitIso.app (Φ.equiv.functor.obj X)
  have hθ : ∀ {X Y : D} (f : X ⟶ Y) (a b : M) (x : (Ψ.equiv.functor.obj (T.obj X)).obj a b),
      (θ Y).hom.app a b ((Ψ.equiv.functor.map (T.map f)).app a b x) =
        (Φ.equiv.functor.map f).app a b ((θ X).hom.app a b x) := fun f a b x =>
    congrArg (fun t => Hom.app t a b x)
      (Ψ.equiv.counitIso.hom.naturality (Φ.equiv.functor.map f))
  have inj : ∀ (X : D) (a b : M), Function.Injective ((θ X).hom.app a b) := fun X a b =>
    Function.LeftInverse.injective (hom_inv_app (θ X) a b)
  choose m hm using fun X Y : D => exists_iso_of_fusion (Ψ.fusion (T.obj X) (T.obj Y))
    (fusionOfIso (Φ.fusion X Y) (θ X) (θ Y) (θ (X ⊗ Y)).symm)
  let μ : ∀ X Y : D, T.obj X ⊗ T.obj Y ≅ T.obj (X ⊗ Y) :=
    fun X Y => Ψ.equiv.functor.preimageIso (m X Y)
  have hμ : ∀ (X Y : D) (a b c : M) (x : (Ψ.equiv.functor.obj (T.obj X)).obj b c)
      (y : (Ψ.equiv.functor.obj (T.obj Y)).obj a b),
      (θ (X ⊗ Y)).hom.app a c ((Ψ.equiv.functor.map (μ X Y).hom).app a c
        ((Ψ.fusion (T.obj X) (T.obj Y)).pairing a b c x y)) =
      (Φ.fusion X Y).pairing a b c ((θ X).hom.app b c x) ((θ Y).hom.app a b y) := by
    intro X Y a b c x y
    have h : Ψ.equiv.functor.map (μ X Y).hom = (m X Y).hom := Ψ.equiv.functor.map_preimage _
    rw [h, hm]
    exact inv_hom_app (θ (X ⊗ Y)) a c _
  let ι : Ψ.equiv.functor.obj (𝟙_ D') ≅ Ψ.equiv.functor.obj (T.obj (𝟙_ D)) :=
    Ψ.unitIso ≪≫ Φ.unitIso.symm ≪≫ (θ (𝟙_ D)).symm
  let ε : 𝟙_ D' ≅ T.obj (𝟙_ D) := Ψ.equiv.functor.preimageIso ι
  have hε : ∀ (a b : M) (x : (Ψ.equiv.functor.obj (𝟙_ D')).obj a b),
      Φ.unitIso.hom.app a b ((θ (𝟙_ D)).hom.app a b
        ((Ψ.equiv.functor.map ε.hom).app a b x)) = Ψ.unitIso.hom.app a b x := by
    intro a b x
    have h : Ψ.equiv.functor.map ε.hom = ι.hom := Ψ.equiv.functor.map_preimage _
    rw [h]
    exact (congrArg (Φ.unitIso.hom.app a b) (inv_hom_app (θ (𝟙_ D)) a b _)).trans
      (inv_hom_app Φ.unitIso a b _)
  let core : T.CoreMonoidal :=
    { εIso := ε
      μIso := μ
      μIso_hom_natural_left := fun {X Y} f Z => tensor_hom_ext Ψ fun a b c x y => inj _ _ _ (by
        rw [map_comp_app, map_comp_app, whiskerRight_app, hμ, hθ, hθ, hμ, whiskerRight_app])
      μIso_hom_natural_right := fun {X Y} Z f => tensor_hom_ext Ψ fun a b c x y => inj _ _ _ (by
        rw [map_comp_app, map_comp_app, whiskerLeft_app, hμ, hθ, hθ, hμ, whiskerLeft_app])
      associativity := fun X Y Z => tensor_tensor_hom_ext Ψ fun a b c d x y z => inj _ _ _ (by
        simp only [map_comp_app, whiskerRight_app, whiskerLeft_app, Ψ.fusion_assoc, hθ, hμ,
          Φ.fusion_assoc])
      left_unitality := fun X => tensor_hom_ext Ψ fun a b c x y => inj _ _ _ (by
        simp only [map_comp_app, whiskerRight_app, hθ, hμ, Φ.unit_fusion, Ψ.unit_fusion, hε]
        exact (θ X).hom.mapRight_app a _ y)
      right_unitality := fun X => tensor_hom_ext Ψ fun a b c x y => inj _ _ _ (by
        simp only [map_comp_app, whiskerLeft_app, hθ, hμ, Φ.fusion_unit, Ψ.fusion_unit, hε]
        exact (θ X).hom.mapLeft_app c _ x) }
  have hlin : ∀ {X Y : D} (f g : X ⟶ Y) (r : k), T.map (r • f + g) = r • T.map f + T.map g := by
    intro X Y f g r
    refine Ψ.equiv.functor.map_injective (Hom.ext (funext₂ fun a b => LinearMap.ext fun x => ?_))
    apply inj
    rw [hθ, Φ.map_add_smul, Ψ.map_add_smul, map_add, map_smul, hθ, hθ]
  have : T.Monoidal := core.toMonoidal
  have : T.Additive := ⟨fun {X Y f g} => by simpa using hlin f g 1⟩
  have : T.Linear k := ⟨fun {X Y} f r => by simpa [T.map_zero] using hlin f 0 r⟩
  exact ⟨T, inferInstance, IsTensorFunctor.of_isEquivalence T, inferInstance⟩

end Unique

section VectorSpaces

/-- The vacuum of finite-dimensional vector spaces over themselves has one state between unit
labels. -/
theorem finrank_vacuum_vec :
    haveI := fgModuleCat_isFusion (k := ℚ)
    Module.finrank ℚ
      ((vacuum ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj (𝟙_ _) (𝟙_ _)) = 1 := by
  have := fgModuleCat_isFusion (k := ℚ)
  exact ((LinearEquiv.ofBijective (Algebra.linearMap ℚ (End (𝟙_ (FGModuleCat.{0} ℚ))))
    IsFusion.unit_end).finrank_eq).symm.trans (Module.finrank_self ℚ)

/-- The string of a line passes the vacuum of vector spaces without killing it. -/
theorem vacuum_vec_strip_ne_zero :
    haveI := fgModuleCat_isFusion (k := ℚ)
    (vacuum ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).strip (𝟙_ _) (𝟙_ _) (𝟙_ _) ≠ 0 := by
  have := fgModuleCat_isFusion (k := ℚ)
  intro h
  have h1 := strip_unit_injective (vacuum ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ))
    (𝟙_ _) (𝟙_ _) (a₁ := (𝟙 _ : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ _)) (a₂ := 0)
    ((LinearMap.congr_fun h _).trans (map_zero _).symm)
  exact id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end h1

/-- Example: the module endofunctors of vector spaces with the opposite composition are the
excitations of the boundary of vector spaces over themselves, with their fusion. -/
theorem nonempty_fusionEquivalence_vec :
    haveI := fgModuleCat_isFusion (k := ℂ)
    Nonempty (FusionEquivalence (k := ℂ) (C := FGModuleCat.{0} ℂ) (M := FGModuleCat.{0} ℂ)
      (oppositeDualCat ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ))) := by
  have := fgModuleCat_isFusion (k := ℂ)
  exact BoundaryStrip.nonempty_fusionEquivalence

end VectorSpaces

section Order

attribute [local instance] MonoidalCategory.selfLeftAction

/-- The order of fusion is seen: the graded vector spaces of the symmetric group on three letters
as their own boundary have a fusion equivalence, and for each one some product of endofunctors
goes to no fusion of the images in the other order. -/
theorem fusionEquivalence_order :
    Nonempty (FusionEquivalence (k := ℂ) (C := BoundaryStrip.PermVec) (M := BoundaryStrip.PermVec)
        (oppositeDualCat ℂ BoundaryStrip.PermVec BoundaryStrip.PermVec)) ∧
      ∀ Φ : FusionEquivalence (k := ℂ) (C := BoundaryStrip.PermVec) (M := BoundaryStrip.PermVec)
          (oppositeDualCat ℂ BoundaryStrip.PermVec BoundaryStrip.PermVec),
        ∃ F G, IsEmpty (Fusion (Φ.equiv.functor.obj G) (Φ.equiv.functor.obj F)
          (Φ.equiv.functor.obj (F ⊗ G))) := by
  refine ⟨BoundaryStrip.nonempty_fusionEquivalence, fun Φ => ?_⟩
  obtain ⟨F, G, h⟩ := BoundaryStrip.exists_not_nonempty_iso_tensor_comm
  refine ⟨F, G, ⟨fun P => h ?_⟩⟩
  obtain ⟨i, -⟩ := exists_iso_of_fusion P (Φ.fusion G F)
  exact ⟨Φ.equiv.functor.preimageIso i⟩

end Order

section SmoothBoundary

attribute [local instance] MonoidalCategory.selfLeftAction

open MonoidalOpposite groupCohomology

/-- Vector spaces graded by the group of order two, the strings of the toric code. -/
abbrev SignVec : Type 1 :=
  VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)

/-- The line of degree `s`. -/
abbrev signLine (s : ZMod 2) : SignVec := VecG.single ℂ _ (Multiplicative.ofAdd s)

/-- The charge on the boundary of the toric code given by graded vector spaces over themselves:
tensoring on the right with the line of degree one. -/
noncomputable def charge : oppositeDualCat ℂ SignVec SignVec :=
  haveI : ∀ X : SignVec, PreservesFiniteColimits (tensorRight X) := fun X =>
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _
  mop (rightMul ℂ SignVec (signLine 1))

/-- A charge is not the vacuum: between two unit labels it has no state but zero. -/
theorem isEmpty_charge_iso_vacuum :
    IsEmpty ((BoundaryStrip.excitationFunctor ℂ SignVec SignVec).obj charge ≅
      vacuum ℂ SignVec SignVec) := by
  refine ⟨fun i => ?_⟩
  have hz : ∀ f : signLine 0 ⟶ signLine 0 ⊗ signLine 1, f = 0 := fun f => by
    refine VecG.hom_ext fun p q => VecG.mat_eq_zero f ?_
    change Multiplicative.ofAdd (0 : ZMod 2) ≠
      Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
    decide
  let a := signLine 0
  have h0 : i.inv.app a a (𝟙 a : a ⟶ a) = 0 := hz (i.inv.app a a (𝟙 a : a ⟶ a))
  have h1 : (𝟙 a : a ⟶ a) = 0 :=
    (congrArg (fun t => Hom.app t a a (𝟙 a : a ⟶ a)) i.inv_hom_id).symm.trans
      ((congrArg (i.hom.app a a) h0).trans (map_zero _))
  have h2 := congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit) h1
  exact absurd h2 (by simp)

/-- Two charges fuse to the vacuum. -/
theorem exists_fusion_charge_charge :
    ∃ E : BoundaryExcitation ℂ SignVec SignVec,
      Nonempty (Fusion ((BoundaryStrip.excitationFunctor ℂ SignVec SignVec).obj charge)
        ((BoundaryStrip.excitationFunctor ℂ SignVec SignVec).obj charge) E) ∧
      Nonempty (E ≅ vacuum ℂ SignVec SignVec) := by
  have : ∀ X : SignVec, PreservesFiniteColimits (tensorRight X) := fun X =>
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _
  obtain ⟨j⟩ : Nonempty (signLine 1 ⊗ signLine 1 ≅ 𝟙_ SignVec) := by
    obtain ⟨e⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    obtain ⟨u⟩ := VecG.nonempty_unit_iso_single (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
    exact ⟨e ≪≫ eqToIso (congrArg _ (by decide)) ≪≫ u.symm⟩
  have r : charge ⊗ charge ≅ 𝟙_ (oppositeDualCat ℂ SignVec SignVec) :=
    (rightMulTensorIso ℂ SignVec (signLine 1) (signLine 1) ≪≫
      ((rightMulFunctor ℂ SignVec).mapIso j).unmop ≪≫ (rightMulUnitIso ℂ SignVec).symm).mop
  refine ⟨_, ⟨BoundaryStrip.excitationFusion charge charge⟩,
    ⟨(BoundaryStrip.excitationFunctor ℂ SignVec SignVec).mapIso r ≪≫
      { hom :=
          { app := fun a b => LinearMap.id
            mapLeft_app := fun _ _ _ => rfl
            mapRight_app := fun _ _ _ _ _ => rfl
            strip_app := fun x a b (e : a ⟶ b) => Category.comp_id (x ⊴ₗ e) }
        inv :=
          { app := fun a b => LinearMap.id
            mapLeft_app := fun _ _ _ => rfl
            mapRight_app := fun _ _ _ _ _ => rfl
            strip_app := fun x a b (e : a ⟶ b) => (Category.comp_id (x ⊴ₗ e)).symm }
        hom_inv_id := rfl
        inv_hom_id := rfl }⟩⟩

/-- Every excitation of this boundary is tensoring on the right with a graded vector space, a sum
of vacua and charges. -/
theorem exists_iso_rightMul (E : BoundaryExcitation ℂ SignVec SignVec) :
    haveI : ∀ X : SignVec, PreservesFiniteColimits (tensorRight X) := fun X =>
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _
    ∃ X : SignVec, Nonempty (E ≅ BoundaryStrip.excitation (rightMul ℂ SignVec X)) := by
  have : ∀ X : SignVec, PreservesFiniteColimits (tensorRight X) := fun X =>
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _
  obtain ⟨F, ⟨i⟩⟩ := exists_iso_excitation E
  exact ⟨_, ⟨i ≪≫ (BoundaryStrip.excitationFunctor ℂ SignVec SignVec).mapIso
    (rightMulObjIso ℂ SignVec F).symm.mop⟩⟩

/-- Non-example: the graded vector spaces with the sign cocycle as associator have the simple
objects and the fusion rules of the excitations on the boundary of the toric code, and they are
not these excitations. -/
theorem isEmpty_fusionEquivalence_signCocycle :
    IsEmpty (FusionEquivalence (k := ℂ) (C := SignVec) (M := SignVec)
      (VecG ℂ (mulCocycles₃.ofCircle signCocycle isMulCocycle₃_signCocycle))) := by
  refine ⟨fun Φ => ?_⟩
  have : ∀ X : SignVec, PreservesFiniteColimits (tensorRight X) := fun _ =>
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _
  obtain ⟨Ψ⟩ := BoundaryStrip.nonempty_fusionEquivalence (k := ℂ) (C := SignVec) (M := SignVec)
  refine VecG.not_isTensorEquivalent_of_selfInverseTwist (Multiplicative.ofAdd 1) (by decide) ?_ ?_
    ((isTensorEquivalent_of_fusionEquivalence Φ Ψ).trans
      (isTensorEquivalent_mop_moduleEnd_self SignVec).symm)
  · intro h
    have h1 := congrArg (fun u : ℂˣ => (u : ℂ)) h
    simp only [Units.val_mul, mulCocycles₃.coe_ofCircle_apply, signCocycle_gen,
      signCocycle_one_mid, Circle.coe_neg, Circle.coe_one, Units.val_one] at h1
    norm_num at h1
  · intro y
    simp

end SmoothBoundary

end TensorCat.BoundaryExcitationSanity
