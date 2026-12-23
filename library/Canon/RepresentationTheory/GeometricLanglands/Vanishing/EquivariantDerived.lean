import Canon.AlgebraicGeometry.Stack.BunG.Coherent
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Laumon
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTower
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Triangulated.Subcategory

noncomputable section

universe w v u u₁

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory

namespace ShriekSheafFormalism

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- `D(Y)` for `Y = ⋃ Y_i` an increasing union: the inverse limit of the `D(Y_i)` along the
restrictions `j_i^*`, i.e. `K_i ∈ D(Y_i)` with `j_i^* K_{i+1} ≅ K_i`.
See more: gaitsgory-vanishing-conjecture, §0.4, prose.
Catalogue: rt-def-derived-category-d-stack. -/
structure InvLimit (Y : ℕ ⥤ C) where
  /-- `K_i ∈ D(Y_i)`. -/ obj (i : ℕ) : F.D (Y.obj i)
  /-- `j_i^* K_{i+1} ≅ K_i`. -/
  iso (i : ℕ) : (F.pull (Y.map (homOfLE (Nat.le_succ i)))).obj (obj (i + 1)) ≅ obj i

/-- `D^Σ(Y)`: `K ∈ D(Y)` with `φ_g : g^*K ≅ K`, `φ_1 = id`, `φ_{gh} = φ_h ∘ h^*φ_g`.
See more: gaitsgory-vanishing-conjecture, §0.4, prose.
Catalogue: rt-def-equivariant-derived-category-3. -/
structure EquivariantObject {G : Type u₁} [Group G] {Y : C} (ρ : G →* Aut Y) where
  /-- `K ∈ D(Y)`. -/ obj : F.D Y
  /-- `φ_g : g^*K ≅ K`. -/ iso (g : G) : (F.pull (ρ g).hom).obj obj ≅ obj
  iso_one : iso 1 = eqToIso (by rw [map_one]; rfl) ≪≫ (F.pullId Y).app obj
  iso_mul (g h : G) : iso (g * h) = eqToIso (by rw [map_mul, Aut.Aut_mul_def]; rfl) ≪≫
    (F.pullComp (ρ h).hom (ρ g).hom).app obj ≪≫ (F.pull (ρ h).hom).mapIso (iso g) ≪≫ iso h

variable {F} {Y : ℕ ⥤ C}

/-- Morphisms of `D(⋃ Y_i)`: `f_i : K_i → L_i` commuting with the `j_i^* K_{i+1} ≅ K_i`.
See more: gaitsgory-vanishing-conjecture, §0.4, prose.
Catalogue: rt-def-derived-category-d-stack. -/
@[ext]
structure InvLimit.Hom (K L : F.InvLimit Y) where
  /-- `f_i`. -/ app (i : ℕ) : K.obj i ⟶ L.obj i
  comm (i : ℕ) : (F.pull (Y.map (homOfLE (Nat.le_succ i)))).map (app (i + 1)) ≫ (L.iso i).hom =
    (K.iso i).hom ≫ app i

/-- `D(⋃ Y_i)` is a category.
See more: gaitsgory-vanishing-conjecture, §0.4, prose.
Catalogue: rt-def-derived-category-d-stack. -/
instance InvLimit.instCategory : Category (F.InvLimit Y) where
  Hom := InvLimit.Hom
  id K := ⟨fun _ ↦ 𝟙 _, fun _ ↦ by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨fun i ↦ f.app i ≫ g.app i, fun i ↦ by
    simp only [Functor.map_comp, Category.assoc, g.comm, reassoc_of% f.comm]⟩
  id_comp f := InvLimit.Hom.ext (funext fun _ ↦ Category.id_comp _)
  comp_id f := InvLimit.Hom.ext (funext fun _ ↦ Category.comp_id _)
  assoc f g h := InvLimit.Hom.ext (funext fun _ ↦ Category.assoc _ _ _)

variable {G : Type u₁} [Group G] {Y : C} {ρ : G →* Aut Y}

/-- Morphisms of `D^Σ(Y)`: `f : K → L` with `φ^L_g ∘ g^*f = f ∘ φ^K_g`.
See more: gaitsgory-vanishing-conjecture, §0.4, prose.
Catalogue: rt-def-equivariant-derived-category-3. -/
@[ext]
structure EquivariantObject.Hom (K L : F.EquivariantObject ρ) where
  /-- `f : K → L` in `D(Y)`. -/ hom : K.obj ⟶ L.obj
  comm (g : G) : (F.pull (ρ g).hom).map hom ≫ (L.iso g).hom = (K.iso g).hom ≫ hom

/-- `D^Σ(Y)` is a category.
See more: gaitsgory-vanishing-conjecture, §0.4, prose.
Catalogue: rt-def-equivariant-derived-category-3. -/
instance EquivariantObject.instCategory : Category (F.EquivariantObject ρ) where
  Hom := EquivariantObject.Hom
  id K := ⟨𝟙 _, fun _ ↦ by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun _ ↦ by
    simp only [Functor.map_comp, Category.assoc, g.comm, reassoc_of% f.comm]⟩
  id_comp f := EquivariantObject.Hom.ext (Category.id_comp f.hom)
  comp_id f := EquivariantObject.Hom.ext (Category.comp_id f.hom)
  assoc f g h := EquivariantObject.Hom.ext (Category.assoc f.hom g.hom h.hom)

variable (F ρ) in
/-- The forgetful functor `D^Σ(Y) → D(Y)`.
See more: gaitsgory-vanishing-conjecture, §2.13, unnumbered.
Catalogue: rt-def-equivariant-quotient-category-d. -/
def EquivariantObject.forget : F.EquivariantObject ρ ⥤ F.D Y where
  obj K := K.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable [Preadditive (F.D Y)] [HasZeroObject (F.D Y)] [∀ n : ℤ, (shiftFunctor (F.D Y) n).Additive]
  [Pretriangulated (F.D Y)] (degen : ObjectProperty (F.D Y))

variable (ρ) in
/-- The morphisms of `D^Σ(Y)` whose underlying morphism has its cone in `D_degen`.
See more: gaitsgory-vanishing-conjecture, §2.13, unnumbered.
Catalogue: rt-def-equivariant-quotient-category-d. -/
def EquivariantObject.degenerateW : MorphismProperty (F.EquivariantObject ρ) :=
  degen.trW.inverseImage (EquivariantObject.forget F ρ)

variable (F ρ) in
/-- `D̃^Σ(Y) = D^Σ(Y) / D^Σ_degen(Y)`, the localisation at `degenerateW`.
See more: gaitsgory-vanishing-conjecture, §2.13, unnumbered.
Catalogue: rt-def-equivariant-quotient-category-d. -/
abbrev EquivariantObject.Quotient : Type (max u₁ w) :=
  (EquivariantObject.degenerateW ρ degen).Localization

end ShriekSheafFormalism

end CategoryTheory

namespace AlgebraicGeometry

open Laumon

/-- `r • κ : Λ^i E → N` for a global function `r`: `v ↦ r|_U · κ(v)` on `U`.
See more: gaitsgory-vanishing-conjecture, §5.13, unnumbered (p. 37, prose).
Catalogue: rt-con-g-m-action-q-k-equivariant-derived-category-d-g-m. -/
def Scheme.Modules.AlternatingHom.smul {Y : Scheme.{u}} {E N : Y.Modules} {i : ℕ} (r : Γ(Y, ⊤))
    (κ : E.AlternatingHom N i) : E.AlternatingHom N i where
  app U := Y.presheaf.map (homOfLE le_top).op r • κ.app U
  naturality {U V} h v := by
    rw [AlternatingMap.smul_apply, AlternatingMap.smul_apply, κ.naturality,
      Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

namespace Drinfeld

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {L : ℕ → (family p T).Modules} {n k : ℕ}

/-- A unit `t` acting on `Q_k(T)`: `(E, κ_i) ↦ (E, t κ_i)`, all `κ_i` scaled by the same `t`.
See more: gaitsgory-vanishing-conjecture, §5.13, unnumbered (p. 37, prose).
Catalogue: rt-con-g-m-action-q-k-equivariant-derived-category-d-g-m. -/
def PluckerData.scale (t : Γ(family p T, ⊤)ˣ) (q : PluckerData p T L n k) :
    PluckerData p T L n k where
  dual := q.dual
  dual_rank := q.dual_rank
  kappa i hi hk := (q.kappa i hi hk).smul t
  nonzero i hi hk x := by
    obtain ⟨y, hy, U, hU, h⟩ := q.nonzero i hi hk x
    refine ⟨y, hy, U, hU, fun V hV hA ↦ eq_top_iff.2 ((h V hV hA).ge.trans
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun v ↦ ?_)))⟩
    have hu : IsUnit ((family p T).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
      (t : Γ(family p T, ⊤))) := t.isUnit.map _
    obtain ⟨s, hs⟩ := hu.exists_left_inv
    have e : s • ((q.kappa i hi hk).smul t).app V v = (q.kappa i hi hk).app V v := by
      simp only [Scheme.Modules.AlternatingHom.smul, AlternatingMap.smul_apply, smul_smul, hs,
        one_smul]
    exact e ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  plucker V hV a b hb hba ha m hm hm0 v w := by
    have hq := q.plucker V hV a b hb hba ha m hm hm0 v w
    beta_reduce at hq ⊢
    simp only [Scheme.Modules.AlternatingHom.smul, AlternatingMap.smul_apply,
      TensorProduct.smul_tmul_smul]
    rw [hq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp only [homOfLE_leOfHom, smul_zero]

/-- The action of `t` on the groupoid `Q_k(T)`.
See more: gaitsgory-vanishing-conjecture, §5.13, unnumbered (p. 37, prose).
Catalogue: rt-con-g-m-action-q-k-equivariant-derived-category-d-g-m. -/
def PluckerData.scaleFunctor (t : Γ(family p T, ⊤)ˣ) :
    PluckerData p T L n k ⥤ PluckerData p T L n k where
  obj := PluckerData.scale t
  map {q q'} φ := ⟨φ.iso, fun i hi hk U (v : Fin i → Γ(q.dual, U)) ↦ by
    change (_ • (q'.kappa i hi hk).app U) (fun j ↦ φ.iso.hom.app U (v j)) =
      (_ • (q.kappa i hi hk).app U) v
    rw [AlternatingMap.smul_apply, AlternatingMap.smul_apply, φ.comm]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Drinfeld

variable {X S : Scheme.{u}} (p : X ⟶ S) (ω : X.CharacterLineBundles ℤ) (n : ℕ)

/-- `Bun_n^d`: every fibre `M_t` has degree `d`.
See more: gaitsgory-vanishing-conjecture, §8.1, unnumbered.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
def BunVect.ofDegree (d : ℤ) : ObjectProperty (BunVect p n) := fun M ↦
  ∀ t, ((relativeModules.fibre p t).obj M.obj.obj.fiber).HasDegree
    (relativeModules.fibreProj p t) n d

/-- `U ⊂ Bun_n`: `Ext¹(Ω^{n-1}, M_t) = 0` on every fibre `X_t`, `Ω^a = ω.line a`.
See more: gaitsgory-vanishing-conjecture, §8.1, unnumbered.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
def BunVect.extOneVanishing : ObjectProperty (BunVect p n) := fun M ↦
  ∀ t : M.obj.obj.base.left,
    letI := HasExt.standard ((Over.pullback p).obj (relativeModules.point t)).left.Modules
    Subsingleton (Abelian.Ext.{u + 1}
      (relativeModules.constFamily p (relativeModules.point t) (ω.line ((n : ℤ) - 1)))
      ((relativeModules.fibre p t).obj M.obj.obj.fiber) 1)

/-- `V = Bun_n - U`, the closed complement: `Ext¹(Ω^{n-1}, M_t) ≠ 0` on every fibre `X_t` (every
point of `T` lies in `V`; the empty family lies in `V`).
See more: gaitsgory-vanishing-conjecture, §8.1, unnumbered.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
def BunVect.extOneNonvanishing : ObjectProperty (BunVect p n) := fun M ↦
  ∀ t : M.obj.obj.base.left,
    letI := HasExt.standard ((Over.pullback p).obj (relativeModules.point t)).left.Modules
    ¬ Subsingleton (Abelian.Ext.{u + 1}
      (relativeModules.constFamily p (relativeModules.point t) (ω.line ((n : ℤ) - 1)))
      ((relativeModules.fibre p t).obj M.obj.obj.fiber) 1)

/-- `U_d = U ∩ Bun_n^d`.
See more: gaitsgory-vanishing-conjecture, §8.1, unnumbered.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
def BunVect.extOneVanishingOfDegree (d : ℤ) : ObjectProperty (BunVect p n) := fun M ↦
  BunVect.ofDegree p n d M ∧ BunVect.extOneVanishing p ω n M

/-- `V_d = Bun_n^d - U_d = Bun_n^d ∩ V`, the closed complement of `U_d` in `Bun_n^d`: every fibre
has degree `d` and `Ext¹(Ω^{n-1}, M_t) ≠ 0`.
See more: gaitsgory-vanishing-conjecture, §8.1, unnumbered.
Catalogue: rt-def-open-substack-u-bun-n-bundles-ext-1-0-decomposition-v-u-d-v-. -/
def BunVect.extOneNonvanishingOfDegree (d : ℤ) : ObjectProperty (BunVect p n) := fun M ↦
  BunVect.ofDegree p n d M ∧ BunVect.extOneNonvanishing p ω n M

end AlgebraicGeometry
