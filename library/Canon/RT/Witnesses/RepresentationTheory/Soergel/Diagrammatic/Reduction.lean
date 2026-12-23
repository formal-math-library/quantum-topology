import Canon.RepresentationTheory.Soergel.Diagrammatic.Reduction
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.Localization.FractionRing


open CategoryTheory MonoidalCategory Module

namespace RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Reduction


abbrev csA1 := (CoxeterMatrix.A 1).toCoxeterSystem

def realA1 : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by simp
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact LinearMap.ext fun v ↦ involutive_preReflection (by simp) v
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

theorem a1_cases (w : (CoxeterMatrix.A 1).Group) : w = 1 ∨ w = csA1.simple 0 := by
  obtain ⟨ω, rfl⟩ := csA1.wordProd_surjective w
  induction ω with
  | nil => left; simp
  | cons i ω ih =>
    rw [csA1.wordProd_cons, Subsingleton.elim i 0]
    rcases ih with hω | hω <;> rw [hω]
    · right; simp
    · left; exact csA1.simple_mul_simple_self 0

theorem length_le_one (w : (CoxeterMatrix.A 1).Group) : csA1.length w ≤ 1 := by
  rcases a1_cases w with rfl | rfl
  · simp
  · exact (csA1.length_simple 0).le

theorem eq_singleton_of_descent (t : List (Fin 1)) (s : Fin 1) (ht : csA1.IsReduced t)
    (hs : csA1.length (csA1.wordProd t * csA1.simple s) < csA1.length (csA1.wordProd t)) :
    t = [s] := by
  have hlen : t.length ≤ 1 := (show csA1.length (csA1.wordProd t) = t.length from ht) ▸
    length_le_one _
  match t, hlen with
  | [], _ => simp at hs
  | [a], _ => rw [Subsingleton.elim a s]


abbrev Poly : Type := SymmetricAlgebra ℚ (Dual ℚ ℚ)

abbrev Frac : Type := FractionRing Poly

noncomputable def sRefl : Poly →ₐ[ℚ] Poly := realA1.polyAction csA1 (csA1.simple 0)

noncomputable def phi0 : Poly →+* Frac := algebraMap Poly Frac

noncomputable def phi1 : Poly →+* Frac := phi0.comp sRefl.toRingHom

noncomputable def rootQ : Frac := phi0 (SymmetricAlgebra.ι ℚ _ (realA1.root 0))

abbrev Base : Type 1 := ModuleCat.{0} Frac × ModuleCat.{0} Frac

instance : Preadditive Base where
  homGroup P Q := inferInstanceAs (AddCommGroup ((P.1 ⟶ Q.1) × (P.2 ⟶ Q.2)))
  add_comp _ _ _ _ _ _ := Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Prod.ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _)

instance : Linear ℚ Base where
  homModule P Q := inferInstanceAs (Module ℚ ((P.1 ⟶ Q.1) × (P.2 ⟶ Q.2)))
  smul_comp _ _ _ _ _ _ := Prod.ext (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Prod.ext (Linear.comp_smul _ _ _ _ _ _) (Linear.comp_smul _ _ _ _ _ _)

noncomputable abbrev bObj : Base ⥤ Base where
  obj M := (ModuleCat.of Frac (M.1 × M.2), ModuleCat.of Frac (M.2 × M.1))
  map f := (ModuleCat.ofHom (f.1.hom.prodMap f.2.hom), ModuleCat.ofHom (f.2.hom.prodMap f.1.hom))
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

abbrev compE (F G : Base ⥤ Base) : Base ⥤ Base where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

abbrev idE : Base ⥤ Base where
  obj X := X
  map f := f

@[reducible]
def endoMonoidal : MonoidalCategory (Base ⥤ Base) :=
  letI E := endofunctorMonoidalCategory (C := Base)
  { tensorObj := compE
    whiskerLeft F _ _ β :=
      { app X := β.app (F.obj X)
        naturality := (Functor.whiskerLeft F β).naturality }
    whiskerRight α H :=
      { app X := H.map (α.app X)
        naturality := (Functor.whiskerRight α H).naturality }
    tensorHom {F₁ _ _ G₂} α β :=
      { app X := β.app (F₁.obj X) ≫ G₂.map (α.app X)
        naturality := (NatTrans.hcomp α β).naturality }
    tensorUnit := idE
    associator F G H :=
      { hom := { app X := 𝟙 _ }
        inv := { app X := 𝟙 _ }
        hom_inv_id := (Functor.associator F G H).hom_inv_id
        inv_hom_id := (Functor.associator F G H).inv_hom_id }
    leftUnitor F :=
      { hom := { app X := 𝟙 _ }
        inv := { app X := 𝟙 _ }
        hom_inv_id := (Functor.leftUnitor F).hom_inv_id
        inv_hom_id := (Functor.leftUnitor F).inv_hom_id }
    rightUnitor F :=
      { hom := { app X := 𝟙 _ }
        inv := { app X := 𝟙 _ }
        hom_inv_id := (Functor.rightUnitor F).hom_inv_id
        inv_hom_id := (Functor.rightUnitor F).inv_hom_id }
    tensorHom_def := E.tensorHom_def
    id_tensorHom_id := E.id_tensorHom_id
    tensorHom_comp_tensorHom := E.tensorHom_comp_tensorHom
    whiskerLeft_id := E.whiskerLeft_id
    id_whiskerRight := E.id_whiskerRight
    associator_naturality := E.associator_naturality
    leftUnitor_naturality := E.leftUnitor_naturality
    rightUnitor_naturality := E.rightUnitor_naturality
    pentagon := E.pentagon
    triangle := E.triangle }

attribute [local instance] endoMonoidal

noncomputable def bPow : ℕ → (Base ⥤ Base)
  | 0 => idE
  | n + 1 => compE bObj (bPow n)

theorem bPow_comp (m n : ℕ) : compE (bPow m) (bPow n) = bPow (m + n) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    change compE bObj (compE (bPow m) (bPow n)) = compE bObj (bPow (m + n))
    rw [ih]

def bsProp : ObjectProperty (Base ⥤ Base) := fun F ↦ ∃ n, F = bPow n

theorem bsProp_isMonoidal : bsProp.IsMonoidal where
  prop_unit := ⟨0, rfl⟩
  prop_tensor _ _ := by
    rintro ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, bPow_comp m n⟩

abbrev DCat : Type 1 := bsProp.FullSubcategory

@[reducible]
def dcatMonoidal : MonoidalCategory DCat :=
  letI : bsProp.IsMonoidal := bsProp_isMonoidal
  letI E : MonoidalCategory DCat := inferInstance
  { tensorObj X Y := ⟨compE X.obj Y.obj, bsProp_isMonoidal.prop_tensor _ _ X.2 Y.2⟩
    whiskerLeft X _ _ f := ObjectProperty.homMk (X.1 ◁ f.hom)
    whiskerRight f Y := ObjectProperty.homMk (f.hom ▷ Y.1)
    tensorHom f g := ObjectProperty.homMk (f.hom ⊗ₘ g.hom)
    tensorUnit := ⟨idE, bsProp_isMonoidal.prop_unit⟩
    associator X Y Z := bsProp.isoMk (α_ X.1 Y.1 Z.1)
    leftUnitor X := bsProp.isoMk (λ_ X.1)
    rightUnitor X := bsProp.isoMk (ρ_ X.1)
    tensorHom_def := E.tensorHom_def
    id_tensorHom_id := E.id_tensorHom_id
    tensorHom_comp_tensorHom := E.tensorHom_comp_tensorHom
    whiskerLeft_id := E.whiskerLeft_id
    id_whiskerRight := E.id_whiskerRight
    associator_naturality := E.associator_naturality
    leftUnitor_naturality := E.leftUnitor_naturality
    rightUnitor_naturality := E.rightUnitor_naturality
    pentagon := E.pentagon
    triangle := E.triangle }

attribute [local instance] dcatMonoidal

section Maps

variable {A B : Type} [AddCommGroup A] [Module Frac A] [AddCommGroup B] [Module Frac B]

noncomputable def mergeL : (A × B) × (B × A) →ₗ[Frac] A × B :=
  (LinearMap.fst Frac A B ∘ₗ LinearMap.fst Frac _ _ +
      LinearMap.snd Frac B A ∘ₗ LinearMap.snd Frac _ _).prod
    (LinearMap.snd Frac A B ∘ₗ LinearMap.fst Frac _ _ +
      LinearMap.fst Frac B A ∘ₗ LinearMap.snd Frac _ _)

@[simp] theorem mergeL_apply (z : (A × B) × (B × A)) :
    mergeL z = (z.1.1 + z.2.2, z.1.2 + z.2.1) := rfl

noncomputable def splitL (c : Frac) : A × B →ₗ[Frac] (A × B) × (B × A) :=
  c • (LinearMap.id.prod (-(LinearEquiv.prodComm Frac A B).toLinearMap))

@[simp] theorem splitL_apply (c : Frac) (z : A × B) :
    splitL c z = ((c • z.1, c • z.2), (-(c • z.2), -(c • z.1))) := by
  ext <;> simp [splitL]

end Maps

theorem end_add_hom (f g : End (𝟙_ DCat)) : (f + g).hom = f.hom + g.hom := rfl

theorem end_smul_hom (r : ℚ) (f : End (𝟙_ DCat)) : (r • f).hom = r • f.hom := rfl

noncomputable def scalNat (p q : Frac) : idE ⟶ idE where
  app M := (ModuleCat.ofHom (p • LinearMap.id), ModuleCat.ofHom (q • LinearMap.id))
  naturality _ _ f := by
    ext x <;> simp

noncomputable def startNat : idE ⟶ bObj where
  app M := (ModuleCat.ofHom (LinearMap.inl Frac M.1 M.2),
    ModuleCat.ofHom (LinearMap.inl Frac M.2 M.1))
  naturality _ _ f := by
    ext x <;> simp

noncomputable def endNat : bObj ⟶ idE where
  app M := (ModuleCat.ofHom (rootQ • LinearMap.fst Frac M.1 M.2),
    ModuleCat.ofHom ((-rootQ) • LinearMap.fst Frac M.2 M.1))
  naturality _ _ f := by
    ext x <;> simp

noncomputable def mergeNat : compE bObj bObj ⟶ bObj where
  app M := (ModuleCat.ofHom (mergeL (A := M.1) (B := M.2)),
    ModuleCat.ofHom (mergeL (A := M.2) (B := M.1)))
  naturality _ _ f := by
    ext x <;> simp

noncomputable def splitNat : bObj ⟶ compE bObj bObj where
  app M := (ModuleCat.ofHom (splitL (A := M.1) (B := M.2) rootQ⁻¹),
    ModuleCat.ofHom (splitL (A := M.2) (B := M.1) (-rootQ)⁻¹))
  naturality _ _ f := by
    ext x <;> simp

noncomputable abbrev bsObj : DCat := ⟨bObj, 1, rfl⟩

noncomputable def boxHom : Poly →ₐ[ℚ] End (𝟙_ DCat) where
  toFun f := ObjectProperty.homMk (scalNat (phi0 f) (phi1 f))
  map_one' := by
    rw [End.one_def]
    apply InducedCategory.hom_ext
    ext M z <;> simp [scalNat] <;> rfl
  map_mul' f g := by
    rw [End.mul_def]
    apply InducedCategory.hom_ext
    ext M z <;> simp [scalNat, mul_smul]
  map_zero' := by
    apply InducedCategory.hom_ext
    ext M z <;> simp [scalNat]
  map_add' f g := by
    apply InducedCategory.hom_ext
    ext M z <;> simp [scalNat, add_smul, end_add_hom]
  commutes' r := by
    have hr : phi0 (algebraMap ℚ Poly r) = algebraMap ℚ Frac r :=
      congrArg (· r) (RingHom.ext_rat (phi0.comp (algebraMap ℚ Poly)) (algebraMap ℚ Frac))
    have hr' : phi1 (algebraMap ℚ Poly r) = algebraMap ℚ Frac r := by
      rw [phi1, RingHom.comp_apply]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      exact hr
    rw [show algebraMap ℚ (End (𝟙_ DCat)) r = r • (1 : End (𝟙_ DCat)) from
      Algebra.algebraMap_eq_smul_one r, End.one_def]
    apply InducedCategory.hom_ext
    ext M z <;> simp [scalNat, hr, hr', end_smul_hom, NatTrans.app_smul] <;>
      exact congrArg (· • z) (eq_ratCast (algebraMap ℚ Frac) r).symm

noncomputable def gensA1 : realA1.SoergelGenerators DCat where
  obj _ := bsObj
  box := boxHom
  startDot _ := ObjectProperty.homMk startNat
  endDot _ := ObjectProperty.homMk endNat
  merge _ := ObjectProperty.homMk mergeNat
  split _ := ObjectProperty.homMk splitNat
  vertex s t h := absurd (Subsingleton.elim s t) h


noncomputable def pathHomA1 (t : List (Fin 1)) (s : Fin 1) :
    gensA1.wordObj t ⟶ gensA1.wordObj (t.dropLast ++ [s]) :=
  if h : t.dropLast ++ [s] = t then eqToHom (congrArg gensA1.wordObj h.symm) else 0

theorem pathHomA1_singleton (s : Fin 1) : pathHomA1 [s] s = 𝟙 (gensA1.wordObj [s]) :=
  (dif_pos (rfl : ([s] : List (Fin 1)).dropLast ++ [s] = [s])).trans rfl

noncomputable def pathChoiceA1 : gensA1.PathChoice csA1 where
  word t _ := t.dropLast
  hom := pathHomA1
  reduced t s ht hs := by
    obtain rfl := eq_singleton_of_descent t s ht hs
    exact ht
  prod t s ht hs := by
    obtain rfl := eq_singleton_of_descent t s ht hs
    rfl
  isPath t s ht hs := by
    obtain rfl := eq_singleton_of_descent t s ht hs
    refine ⟨by simp, Quiver.Path.nil, ?_⟩
    exact (pathHomA1_singleton s).symm

end RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Reduction
