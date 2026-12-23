import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.SemifreeOperators
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module

/-!
# The action of complexes over a ring on complexes of modules over an algebra

Complexes of modules over a commutative ring `k` act on complexes of left modules over a
`k`-algebra `A` by the tensor product over `k`.  Tuples of both kinds of complexes, with the
multilinear maps that the tensor products represent, form an operator category.

## Main definitions

* `SatakeTheory.total k K`: a complex of `A`-modules as a complex of `k`-modules;
* `SatakeTheory.ActionTuple k A`: the operator category;
* `SatakeTheory.ActionTuple.toNFin k A`: its map to pointed finite sets;
* `SatakeTheory.ActionTuple.ofComplexes k A`, `SatakeTheory.ActionTuple.single k A`: the tuples of
  complexes of `k`-modules, and the single complexes of `A`-modules.
-/

universe u

open CategoryTheory DirectSum Simplicial InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory

variable (k : Type u) [CommRing k] {A : Type u} [Ring A] [Algebra k A]

section Total

variable (K L : ChainComplex (ModuleCat.{u} A) ℤ)

/-- A term of a complex of modules, in the sum of the terms. -/
noncomputable abbrev term (n : ℤ) : K.X n →ₗ[A] ⨁ n, K.X n :=
  DirectSum.lof A ℤ (fun n => K.X n) n

/-- The differential on the sum of the terms. -/
noncomputable def totalDifferential : (⨁ n, K.X n) →ₗ[A] ⨁ n, K.X n :=
  DirectSum.toModule _ _ _ fun n => (term K (n - 1)).comp (K.d n (n - 1)).hom

lemma totalDifferential_term (n : ℤ) (x : K.X n) :
    totalDifferential K (term K n x) = term K (n - 1) (K.d n (n - 1) x) :=
  DirectSum.toModule_lof (R := A) (M := fun n => K.X n) n x

lemma total_induction {P : (⨁ n, K.X n) → Prop} (x : ⨁ n, K.X n) (h₀ : P 0)
    (h₁ : ∀ n y, P (term K n y)) (h₂ : ∀ y z, P y → P z → P (y + z)) : P x :=
  DirectSum.induction_on x h₀ h₁ h₂

lemma isInternal_total : DirectSum.IsInternal fun n => (term K n).toAddMonoidHom.range := by
  classical
  let r : (⨁ n, K.X n) →+ ⨁ n, (term K n).toAddMonoidHom.range :=
    DirectSum.map fun n => (term K n).toAddMonoidHom.rangeRestrict
  have hr : Function.Surjective r :=
    (DirectSum.map_surjective _).2 fun n => (term K n).toAddMonoidHom.rangeRestrict_surjective
  have hid : ∀ x, DirectSum.coeAddMonoidHom (fun n => (term K n).toAddMonoidHom.range) (r x) =
      x := fun x => by
    induction x using total_induction with
    | h₀ => simp only [map_zero]
    | h₂ y z hy hz => simp only [map_add, hy, hz]
    | h₁ n y =>
      have e : r (term K n y) = DirectSum.of (fun n => (term K n).toAddMonoidHom.range) n
          ((term K n).toAddMonoidHom.rangeRestrict y) :=
        DirectSum.map_of (f := fun n => (term K n).toAddMonoidHom.rangeRestrict) n y
      rw [e, DirectSum.coeAddMonoidHom_of]
      rfl
  refine ⟨fun x y hxy => ?_, fun x => ⟨r x, hid x⟩⟩
  obtain ⟨a, rfl⟩ := hr x
  obtain ⟨b, rfl⟩ := hr y
  exact congrArg r ((hid a).symm.trans (hxy.trans (hid b)))

/-- A complex of left `A`-modules as a complex of `k`-modules, in the form of a dg module over the
ground algebra: the sum of its terms. -/
noncomputable def total : DGModule (groundAlgebra k).obj where
  carrier := ⨁ n, K.X n
  module := Module.compHom (⨁ n, K.X n) (algebraMap k A)
  deg n := (term K n).toAddMonoidHom.range
  isInternal := isInternal_total K
  smul_mem {m n a x} ha hx := by
    by_cases hm : m = 0
    · subst hm
      obtain ⟨y, rfl⟩ := hx
      rw [zero_add]
      exact ⟨algebraMap k A a • y, (term K n).map_smul (algebraMap k A a) y⟩
    · obtain rfl := eq_zero_of_mem_groundDeg k hm ha
      have h : algebraMap k A 0 • x = 0 := by rw [map_zero, zero_smul]
      exact h.symm ▸ zero_mem _
  d := (totalDifferential K).toAddMonoidHom
  d_mem := by
    rintro n _ ⟨x, rfl⟩
    exact ⟨K.d n (n - 1) x, (totalDifferential_term K n x).symm⟩
  d_d x := by
    show totalDifferential K (totalDifferential K x) = 0
    induction x using total_induction with
    | h₀ => simp only [map_zero]
    | h₂ y z hy hz => simp only [map_add, hy, hz, add_zero]
    | h₁ n y =>
      rw [totalDifferential_term, totalDifferential_term, ← ConcreteCategory.comp_apply,
        K.d_comp_d]
      exact map_zero _
  d_smul {m a} x ha := by
    show totalDifferential K (algebraMap k A a • x) =
      algebraMap k A 0 • x + (m.negOnePow : ℤ) • (algebraMap k A a • totalDifferential K x)
    by_cases hm : m = 0
    · subst hm
      simp
    · obtain rfl := eq_zero_of_mem_groundDeg k hm ha
      simp

end Total

/-- A chain map of complexes of left `A`-modules, on the sums of the terms. -/
noncomputable def totalMap {K L : ChainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L) :
    (⨁ n, K.X n) →ₗ[A] ⨁ n, L.X n :=
  DirectSum.lmap fun n => (f.f n).hom

lemma totalMap_term {K L : ChainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L) (n : ℤ) (x : K.X n) :
    totalMap f (term K n x) = term L n (f.f n x) :=
  DirectSum.lmap_lof (fun n => (f.f n).hom) n x

lemma totalMap_totalDifferential {K L : ChainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L)
    (x : ⨁ n, K.X n) :
    totalMap f (totalDifferential K x) = totalDifferential L (totalMap f x) := by
  induction x using total_induction with
  | h₀ => simp only [map_zero]
  | h₂ y z hy hz => simp only [map_add, hy, hz]
  | h₁ n y =>
    rw [totalDifferential_term, totalMap_term, totalMap_term, totalDifferential_term,
      ← ConcreteCategory.comp_apply, ← f.comm, ConcreteCategory.comp_apply]

variable (A) in
/-- A member of a tuple: a semifree complex of `k`-modules or a complex of left `A`-modules. -/
abbrev ActionEntry : Type (u + 1) :=
  SemifreeModule (groundAlgebra k).obj ⊕ ChainComplex (ModuleCat.{u} A) ℤ

namespace ActionEntry

variable {k}

/-- The underlying complex of `k`-modules of a member. -/
noncomputable def toDGModule (e : ActionEntry k A) : DGModule (groundAlgebra k).obj :=
  e.elim SemifreeModule.toDGModule (total k)

/-- An element of `A` multiplies the elements of a complex of `A`-modules, and leaves those of a
complex of `k`-modules as they are. -/
noncomputable def scalar (b : A) (e : ActionEntry k A) :
    e.toDGModule.carrier → e.toDGModule.carrier :=
  match e with
  | .inl _ => id
  | .inr K => fun x => b • (show ⨁ n, K.X n from x)

lemma scalar_mem (b : A) (e : ActionEntry k A) {n : ℤ} {x : e.toDGModule.carrier}
    (hx : x ∈ e.toDGModule.deg n) : scalar b e x ∈ e.toDGModule.deg n := by
  match e with
  | .inl _ => exact hx
  | .inr K =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨b • y, (term K n).map_smul b y⟩

/-- The action of an element of `A` on the homogeneous elements of a member. -/
noncomputable def scale (b : A) {e : ActionEntry k A} (x : e.toDGModule.Homog) :
    e.toDGModule.Homog :=
  ⟨x.degree, scalar b e x.val, scalar_mem b e x.mem⟩

lemma scalar_zsmul (b : A) (e : ActionEntry k A) (z : ℤ) (x : e.toDGModule.carrier) :
    scalar b e (z • x) = z • scalar b e x := by
  match e with
  | .inl _ => rfl
  | .inr K => exact smul_comm b z (show ⨁ n, K.X n from x)

end ActionEntry

variable (A) in
/-- An object of the operator category of the action of complexes of `k`-modules on complexes of
left `A`-modules by the tensor product over `k`: a finite tuple whose members are complexes of
`k`-modules and complexes of left `A`-modules.

See more: standard textbooks
Convention: the complexes of `k`-modules are semifree, so that the tensor products are the derived ones. -/
structure ActionTuple where
  /-- The positions. -/
  index : FinPtd.{u}
  /-- The complexes. -/
  obj : Fin index.card → ActionEntry k A

namespace ActionTuple

variable {k}

/-- The tuple of underlying complexes of `k`-modules. -/
noncomputable abbrev toModuleTuple (X : ActionTuple k A) : ModuleTuple.{u} k where
  alg := groundAlgebra k
  index := X.index
  obj a := (X.obj a).toDGModule

/-- A map of the underlying tuples is a *map of tuples* if its value at a complex of `A`-modules
has one complex of `A`-modules among its inputs and is linear over `A` in it, and its value at a
complex of `k`-modules has none. -/
def IsActionMap {X Y : ActionTuple k A} (F : X.toModuleTuple ⟶ Y.toModuleTuple) : Prop :=
  ∀ j, ∑ a ∈ fibre F.indexHom j, (X.obj a).isRight.toNat = (Y.obj j).isRight.toNat ∧
    ∀ (b : A) (x : ∀ a, (X.obj a).toDGModule.Homog),
      (F.maps j).toFun (fun a => ActionEntry.scale b (x a)) =
        ActionEntry.scalar b (Y.obj j) ((F.maps j).toFun x)

lemma isActionMap_id (X : ActionTuple k A) : IsActionMap (𝟙 X.toModuleTuple) := fun j =>
  ⟨by
    change ∑ a ∈ fibre (𝟙 X.index : X.index ⟶ X.index) j, (X.obj a).isRight.toNat = _
    rw [ModuleTuple.fibre_id, Finset.sum_singleton], fun _ _ => rfl⟩

lemma isActionMap_comp {X Y Z : ActionTuple k A} {F : X.toModuleTuple ⟶ Y.toModuleTuple}
    {G : Y.toModuleTuple ⟶ Z.toModuleTuple} (hF : IsActionMap F) (hG : IsActionMap G) :
    IsActionMap (F ≫ G) := fun l => by
  refine ⟨?_, fun b x => ?_⟩
  · rw [← (hG l).1]
    exact ((isPreimage_fibre F.indexHom G.indexHom l).sum _).symm.trans
      (Finset.sum_congr rfl fun j _ => (hF j).1)
  · change ((crossing _ _ _).negOnePow : ℤ) • (G.maps l).toFun (MultilinearMap.values F.maps _) =
      ActionEntry.scalar b (Z.obj l)
        (((crossing _ _ _).negOnePow : ℤ) • (G.maps l).toFun (MultilinearMap.values F.maps x))
    rw [ActionEntry.scalar_zsmul, ← (hG l).2]
    refine congrArg _ (congrArg (G.maps l).toFun (funext fun j => ?_))
    exact DGModule.Homog.ext rfl ((hF j).2 b x)

lemma isActionMap_ofComplexes {X Y : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y) :
    IsActionMap (A := A) (X := { index := X.index, obj := fun a => .inl (X.obj a) })
      (Y := { index := Y.index, obj := fun a => .inl (Y.obj a) }) F.1 :=
  fun _ => ⟨Finset.sum_eq_zero fun _ _ => rfl, fun _ _ => rfl⟩

lemma isActionMap_single {K L : ChainComplex (ModuleCat.{u} A) ℤ}
    (F : ∀ j : Fin 1, MultilinearMap (𝟙 (groundAlgebra k).obj) (fun _ : Fin 1 => total k K)
      (fibre (𝟙 (FinPtd.of.{u} 1) : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) j) (total k L))
    (hF : ∀ j (b : A) (x : Fin 1 → (total k K).Homog),
      (F j).toFun (fun a => ActionEntry.scale b (e := .inr K) (x a)) =
        ActionEntry.scalar b (.inr L) ((F j).toFun x)) :
    IsActionMap (X := { index := FinPtd.of 1, obj := fun _ => .inr K })
      (Y := { index := FinPtd.of 1, obj := fun _ => .inr L }) ⟨𝟙 _, 𝟙 _, F⟩ :=
  fun j => ⟨by
    change ∑ a ∈ fibre (𝟙 (FinPtd.of.{u} 1) : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) j, 1 = 1
    rw [ModuleTuple.fibre_id, Finset.sum_singleton], hF j⟩

/-- The maps of the operator category: pointed maps of the positions with multilinear chain maps,
which carry Koszul signs.  One into a complex of `A`-modules takes exactly one complex of
`A`-modules and is linear over `A` in it; one into a complex of `k`-modules takes none. -/
noncomputable instance category : Category.{u} (ActionTuple k A) where
  Hom X Y := {F : X.toModuleTuple ⟶ Y.toModuleTuple // IsActionMap F}
  id X := ⟨𝟙 X.toModuleTuple, isActionMap_id X⟩
  comp F G := ⟨F.1 ≫ G.1, isActionMap_comp F.2 G.2⟩
  id_comp F := Subtype.ext (Category.id_comp F.1)
  comp_id F := Subtype.ext (Category.comp_id F.1)
  assoc F G H := Subtype.ext (Category.assoc F.1 G.1 H.1)

variable (k A)

/-- The functor to pointed finite sets. -/
noncomputable def toFinPtd : ActionTuple k A ⥤ FinPtd.{u + 1} where
  obj X := FinPtd.of X.index.card
  map F := F.1.indexHom

/-- The map from the nerve to the nerve of pointed finite sets. -/
noncomputable def toNFin : nerve (ActionTuple k A) ⟶ NFin.{u + 1} where
  app _ := ↾fun X => X ⋙ toFinPtd k A
  naturality _ _ _ := rfl

/-- The tuples of complexes of `k`-modules. -/
noncomputable def ofComplexes : SemifreeOperators (groundAlgebra k) ⥤ ActionTuple k A where
  obj X := { index := X.index, obj := fun a => .inl (X.obj a) }
  map F := ⟨F.1, isActionMap_ofComplexes F⟩

/-- A complex of left `A`-modules, as a tuple with one member. -/
noncomputable def single : ChainComplex (ModuleCat.{u} A) ℤ ⥤ ActionTuple k A where
  obj K := { index := FinPtd.of 1, obj := fun _ => .inr K }
  map {K L} f := ⟨⟨𝟙 _, 𝟙 _, fun a => MultilinearMap.ofSemilinear (𝟙 (groundAlgebra k).obj)
      (fun _ => total k K) a (ModuleTuple.fibre_id a) (total k L) (totalMap f).toAddMonoidHom
      (by
        rintro n _ ⟨x, rfl⟩
        exact ⟨f.f n x, (totalMap_term f n x).symm⟩)
      (fun r x => (totalMap f).map_smul (algebraMap k A r) x)
      (totalMap_totalDifferential f)⟩,
    isActionMap_single _ fun j b x => (totalMap f).map_smul b (x j).val⟩
  map_id K := Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun j x =>
    DFunLike.congr_fun (DirectSum.lmap_id (M := fun n => K.X n)) (x j).val)
  map_comp {J K L} f g := Subtype.ext (ModuleTuple.Hom.ext
    (Category.id_comp _).symm (Category.id_comp _).symm fun j x => by
      change totalMap (f ≫ g) (x j).val =
        ((crossing (fun a : Fin 1 => some a) (fibre (fun a : Fin 1 => some a) j)
          fun a => (x a).degree).negOnePow : ℤ) • totalMap g (totalMap f (x j).val)
      rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      · exact DFunLike.congr_fun
          (DirectSum.lmap_comp (fun n => (f.f n).hom) fun n => (g.f n).hom) (x j).val
      · rintro a - b - ⟨hab, -⟩
        exact hab.ne (Subsingleton.elim a b))

end ActionTuple

end SatakeTheory
