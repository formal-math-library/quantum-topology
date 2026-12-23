import Canon.AlgebraicGeometry.IndCoh.Convolution
import Canon.AlgebraicGeometry.IndCoh.Convolution.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin

universe u

open CategoryTheory MonoidalCategory Opposite
open Limits Pretriangulated ZeroObject

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.Convolution

/-- `ℚ`-vector spaces. -/
abbrev Q : Type 1 :=
  ModuleCat.{0} ℚ

/-- The trivial shift `X⟦n⟧ = X`. -/
def trivialShiftCore (D : Type*) [Category D] :
    ShiftMkCore D ℤ where
  F := fun _ => 𝟭 D
  zero := Iso.refl _
  add := fun _ _ => Iso.refl _

instance : HasShift Q ℤ :=
  hasShiftMk Q ℤ (trivialShiftCore Q)

instance (k : ℤ) : (shiftFunctor Q k).Additive :=
  inferInstanceAs (Functor.Additive (𝟭 Q))

/-- Exactness of `A → B → C` in `Q`. -/
def Ex {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) : Prop :=
  Function.Exact p.hom q.hom

/-- Exactness is invariant under a ladder of isomorphisms. -/
theorem ex_of_iso {A₀ B₀ C₀ A₁ B₁ C₁ : Q}
    {p₀ : A₀ ⟶ B₀} {q₀ : B₀ ⟶ C₀} {p₁ : A₁ ⟶ B₁} {q₁ : B₁ ⟶ C₁}
    (α : A₀ ⟶ A₁) (β : B₀ ⟶ B₁) (γ : C₀ ⟶ C₁)
    [IsIso α] [IsIso β] [IsIso γ]
    (sq : p₀ ≫ β = α ≫ p₁) (sq' : q₀ ≫ γ = β ≫ q₁)
    (ex : Ex p₁ q₁) : Ex p₀ q₀ := by
  -- equal morphisms agree on elements
  have ev {M N : Q} {φ ψ : M ⟶ N} (e : φ = ψ) (m : M) : φ.hom m = ψ.hom m := by rw [e]
  have sqL (u : A₀) : β.hom (p₀.hom u) = p₁.hom (α.hom u) := ev sq u
  have sqR (v : B₀) : γ.hom (q₀.hom v) = q₁.hom (β.hom v) := ev sq' v
  have inj {M N : Q} (φ : M ⟶ N) [IsIso φ] : Function.Injective φ.hom := by
    intro m m' e
    have back (n : M) : (inv φ).hom (φ.hom n) = n := ev (IsIso.hom_inv_id φ) n
    calc
      m = (inv φ).hom (φ.hom m) := (back m).symm
      _ = (inv φ).hom (φ.hom m') := by rw [e]
      _ = m' := back m'
  intro v
  constructor
  · intro hv
    have hv' : q₁.hom (β.hom v) = 0 :=
      (sqR v).symm.trans (by rw [hv, map_zero])
    obtain ⟨u', hu'⟩ := (ex (β.hom v)).1 hv'
    have sec : α.hom ((inv α).hom u') = u' := ev (IsIso.inv_hom_id α) u'
    refine ⟨(inv α).hom u', inj β ?_⟩
    calc
      β.hom (p₀.hom ((inv α).hom u')) = p₁.hom (α.hom ((inv α).hom u')) := sqL _
      _ = p₁.hom u' := by rw [sec]
      _ = β.hom v := hu'
  · rintro ⟨u, rfl⟩
    have hu : q₁.hom (p₁.hom (α.hom u)) = 0 := (ex _).2 ⟨α.hom u, rfl⟩
    refine inj γ ?_
    calc
      γ.hom (q₀.hom (p₀.hom u)) = q₁.hom (β.hom (p₀.hom u)) := sqR _
      _ = q₁.hom (p₁.hom (α.hom u)) := by rw [sqL]
      _ = 0 := hu
      _ = γ.hom 0 := (map_zero γ.hom).symm

/-- Exactness does not see the sign of the first map. -/
theorem ex_neg_left {U V W : Q} {p : U ⟶ V} {q : V ⟶ W} :
    Ex (-p) q ↔ Ex p q := by
  have same (v : V) : v ∈ Set.range (-p).hom ↔ v ∈ Set.range p.hom := by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨-u, map_neg p.hom u⟩
    · rintro ⟨u, rfl⟩
      refine ⟨-u, ?_⟩
      calc
        (-p).hom (-u) = -(p.hom (-u)) := rfl
        _ = p.hom u := by rw [map_neg, neg_neg]
  exact ⟨fun e v => (e v).trans (same v), fun e v => (e v).trans (same v).symm⟩

/-- Exactness does not see the sign of the second map. -/
theorem ex_neg_right {U V W : Q} {p : U ⟶ V} {q : V ⟶ W} :
    Ex p (-q) ↔ Ex p q := by
  have same (v : V) : (-q).hom v = 0 ↔ q.hom v = 0 := by
    change -(q.hom v) = 0 ↔ _
    exact neg_eq_zero
  exact ⟨fun e v => (same v).symm.trans (e v), fun e v => (same v).trans (e v)⟩

/-- The cone of `f : X → Y`, `coker f ⊕ ker f`. -/
def coneQ {U V : Q} (p : U ⟶ V) : Q :=
  ModuleCat.of ℚ <|
    (V ⧸ LinearMap.range p.hom) × LinearMap.ker p.hom

/-- The map `Y → cone f`. -/
def coneQ₂ {U V : Q} (p : U ⟶ V) :
    V ⟶ coneQ p :=
  ModuleCat.ofHom <|
    LinearMap.prod (LinearMap.range p.hom).mkQ 0

/-- The map `cone f → X`. -/
def coneQ₃ {U V : Q} (p : U ⟶ V) :
    coneQ p ⟶ U :=
  ModuleCat.ofHom <|
    (LinearMap.ker p.hom).subtype ∘ₗ LinearMap.snd _ _ _

/-- The cone triangle `X → Y → coker f ⊕ ker f → X` is exact. -/
theorem coneQ_exact {U V : Q} (p : U ⟶ V) :
    Ex p (coneQ₂ p) ∧
      Ex (coneQ₂ p) (coneQ₃ p) ∧
      Ex (coneQ₃ p) p := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      have pair : ((Submodule.Quotient.mk v : V ⧸ LinearMap.range p.hom),
          (0 : LinearMap.ker p.hom)) = 0 := hv
      have hv₁ : (Submodule.Quotient.mk v : V ⧸ LinearMap.range p.hom) = 0 :=
        congrArg Prod.fst pair
      rw [Submodule.Quotient.mk_eq_zero] at hv₁
      exact hv₁
    · rintro ⟨u, rfl⟩
      have hu : (Submodule.Quotient.mk (p.hom u) : V ⧸ LinearMap.range p.hom) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨u, rfl⟩
      change ((Submodule.Quotient.mk (p.hom u) : V ⧸ LinearMap.range p.hom),
          (0 : LinearMap.ker p.hom)) = 0
      exact Prod.ext hu rfl
  · intro w
    constructor
    · intro hw
      have hw₀ : (w.2 : U) = 0 := hw
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ w.1
      refine ⟨v, Prod.ext hv ?_⟩
      exact Subtype.ext hw₀.symm
    · rintro ⟨v, rfl⟩
      rfl
  · intro u
    refine ⟨fun hu => ⟨(0, ⟨u, hu⟩), rfl⟩, ?_⟩
    rintro ⟨w, rfl⟩
    exact w.2.2

/-- (TR3) at one vertex: a map of exact rows extends, via a complement of `range g`. -/
theorem fill {A B C D E A' B' C' D' E' : Q}
    {p : A ⟶ B} {q : B ⟶ C} {r : C ⟶ D} {s : D ⟶ E}
    {p' : A' ⟶ B'} {q' : B' ⟶ C'} {r' : C' ⟶ D'} {s' : D' ⟶ E'}
    (α : A ⟶ A') (β : B ⟶ B') (δ : D ⟶ D') (ε : E ⟶ E')
    (pq : Ex p q) (qr : Ex q r) (rs : Ex r s)
    (pq' : Ex p' q') (qr' : Ex q' r') (rs' : Ex r' s')
    (sq₁ : p ≫ β = α ≫ p') (sq₂ : s ≫ ε = δ ≫ s') :
    ∃ γ : C ⟶ C', q ≫ γ = β ≫ q' ∧ r ≫ δ = γ ≫ r' := by
  -- every linear map has a generalized inverse
  have pseudo {M N : Q} (φ : M ⟶ N) :
      ∃ ψ : N →ₗ[ℚ] M, ∀ m : M, φ.hom (ψ (φ.hom m)) = φ.hom m := by
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range φ.hom)
    obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective
      φ.hom.rangeRestrict (LinearMap.range_rangeRestrict _)
    let ψ : N →ₗ[ℚ] M := LinearMap.ofIsCompl hK σ 0
    refine ⟨ψ, fun m => ?_⟩
    have e₁ : ψ (φ.hom m) = σ ⟨φ.hom m, ⟨m, rfl⟩⟩ :=
      LinearMap.ofIsCompl_apply_left hK ⟨φ.hom m, ⟨m, rfl⟩⟩
    have e₂ := LinearMap.congr_fun hσ ⟨φ.hom m, ⟨m, rfl⟩⟩
    rw [e₁]
    exact congrArg Subtype.val e₂
  obtain ⟨t, ht⟩ := pseudo q
  obtain ⟨w, hw⟩ := pseudo r'
  -- `t` is a section of `q` up to the image of `p`, which `q' β` kills
  have low (b : B) : q'.hom (β.hom (t (q.hom b))) = q'.hom (β.hom b) := by
    obtain ⟨a, ha⟩ := (pq (t (q.hom b) - b)).1 (by rw [map_sub, ht, sub_self])
    have move : β.hom (p.hom a) = p'.hom (α.hom a) :=
      congrArg (fun k => k.hom a) sq₁
    have gone : q'.hom (β.hom (t (q.hom b) - b)) = 0 := by
      rw [← ha, move]
      exact (pq' _).2 ⟨α.hom a, rfl⟩
    rw [map_sub β.hom, map_sub q'.hom] at gone
    exact sub_eq_zero.1 gone
  -- `δ r` takes its values in the image of `r'`
  have hits (c : C) : ∃ c' : C', r'.hom c' = δ.hom (r.hom c) := by
    have move : ε.hom (s.hom (r.hom c)) = s'.hom (δ.hom (r.hom c)) :=
      congrArg (fun k => k.hom (r.hom c)) sq₂
    have gone : s.hom (r.hom c) = 0 := (rs _).2 ⟨c, rfl⟩
    exact (rs' (δ.hom (r.hom c))).1 (by rw [← move, gone, map_zero])
  let γ : C →ₗ[ℚ] C' := q'.hom ∘ₗ β.hom ∘ₗ t + w ∘ₗ δ.hom ∘ₗ r.hom
  refine ⟨ModuleCat.ofHom γ, ?_, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
    show γ (q.hom b) = q'.hom (β.hom b)
    have gone : r.hom (q.hom b) = 0 := (qr _).2 ⟨b, rfl⟩
    calc
      γ (q.hom b) = q'.hom (β.hom (t (q.hom b))) + w (δ.hom (r.hom (q.hom b))) := rfl
      _ = q'.hom (β.hom b) := by
        rw [low, gone, map_zero δ.hom, map_zero w, add_zero]
  · refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    show δ.hom (r.hom c) = r'.hom (γ c)
    obtain ⟨c', hc'⟩ := hits c
    have gone : r'.hom (q'.hom (β.hom (t c))) = 0 := (qr' _).2 ⟨_, rfl⟩
    symm
    calc
      r'.hom (γ c) = r'.hom (q'.hom (β.hom (t c)) + w (δ.hom (r.hom c))) := rfl
      _ = r'.hom (w (r'.hom c')) := by rw [map_add r'.hom, gone, zero_add, hc']
      _ = r'.hom c' := hw c'
      _ = δ.hom (r.hom c) := hc'

/-- An exact triangle `A → B → C → A` of vector spaces. -/
def ExTri {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) (r : W ⟶ U) : Prop :=
  Ex p q ∧ Ex q r ∧ Ex r p

/-- A triangle isomorphic to an exact one is exact. -/
theorem exTri_of_iso {A₀ B₀ C₀ A₁ B₁ C₁ : Q}
    {p₀ : A₀ ⟶ B₀} {q₀ : B₀ ⟶ C₀} {r₀ : C₀ ⟶ A₀}
    {p₁ : A₁ ⟶ B₁} {q₁ : B₁ ⟶ C₁} {r₁ : C₁ ⟶ A₁}
    (α : A₀ ⟶ A₁) (β : B₀ ⟶ B₁) (γ : C₀ ⟶ C₁)
    [IsIso α] [IsIso β] [IsIso γ]
    (sq₁ : p₀ ≫ β = α ≫ p₁) (sq₂ : q₀ ≫ γ = β ≫ q₁) (sq₃ : r₀ ≫ α = γ ≫ r₁)
    (T : ExTri p₁ q₁ r₁) : ExTri p₀ q₀ r₀ := by
  refine ⟨ex_of_iso α β γ sq₁ sq₂ T.1, ?_⟩
  exact ⟨ex_of_iso β γ α sq₂ sq₃ T.2.1, ex_of_iso γ α β sq₃ sq₁ T.2.2⟩

/-- `X → X → 0 → X` is exact. -/
theorem exTri_contractible (U W : Q) (hW : IsZero W)
    (q : U ⟶ W) (r : W ⟶ U) :
    ExTri (𝟙 U) q r := by
  have allZero (w : W) : w = 0 := by
    have e : 𝟙 W = 0 := hW.eq_of_src _ _
    exact congrArg (fun k : W ⟶ W => k.hom w) e
  have dead (w : W) : r.hom w = 0 := by
    rw [allZero w]
    exact map_zero r.hom
  refine ⟨?_, ?_, ?_⟩
  · intro u
    exact ⟨fun _ => ⟨u, rfl⟩, fun _ => allZero _⟩
  · intro w
    exact ⟨fun _ => ⟨0, (allZero _).trans (allZero w).symm⟩, fun _ => dead w⟩
  · intro u
    refine ⟨fun hu => ⟨0, ?_⟩, ?_⟩
    · exact (map_zero r.hom).trans hu.symm
    · rintro ⟨w, rfl⟩
      exact dead w

/-- Rotation invariance of exact triangles. -/
theorem exTri_rotate_iff {U V W : Q}
    (p : U ⟶ V) (q : V ⟶ W) (r : W ⟶ U) :
    ExTri p q r ↔ ExTri q r (-p) :=
  ⟨fun T => ⟨T.2.1, ex_neg_right.2 T.2.2, ex_neg_left.2 T.1⟩,
    fun T => ⟨ex_neg_left.1 T.2.2, T.1, ex_neg_right.1 T.2.1⟩⟩

instance : Pretriangulated Q where
  distinguishedTriangles :=
    {D | ExTri D.mor₁ D.mor₂ D.mor₃}
  isomorphic_distinguished D hD D' φ := by
    have i₁ : IsIso φ.hom.hom₁ :=
      inferInstanceAs (IsIso (Triangle.π₁.mapIso φ).hom)
    have i₂ : IsIso φ.hom.hom₂ :=
      inferInstanceAs (IsIso (Triangle.π₂.mapIso φ).hom)
    have i₃ : IsIso φ.hom.hom₃ :=
      inferInstanceAs (IsIso (Triangle.π₃.mapIso φ).hom)
    exact exTri_of_iso φ.hom.hom₁ φ.hom.hom₂ φ.hom.hom₃
      φ.hom.comm₁ φ.hom.comm₂ φ.hom.comm₃ hD
  contractible_distinguished U :=
    exTri_contractible U _ (isZero_zero Q) _ _
  distinguished_cocone_triangle p :=
    ⟨coneQ p, coneQ₂ p, coneQ₃ p, coneQ_exact p⟩
  rotate_distinguished_triangle D :=
    exTri_rotate_iff D.mor₁ D.mor₂ D.mor₃
  complete_distinguished_triangle_morphism D D' hD hD' α β comm :=
    fill α β α β hD.1 hD.2.1 hD.2.2 hD'.1 hD'.2.1 hD'.2.2 comm comm

/-- `- ⊗ W` preserves exact triangles (every `ℚ`-vector space is flat). -/
theorem exTri_whiskerRight {U V W : Q}
    {p : U ⟶ V} {q : V ⟶ W} {r : W ⟶ U}
    (T : ExTri p q r) (N : Q) :
    ExTri (p ▷ N) (q ▷ N) (r ▷ N) := by
  have step {K L M : Q} {a : K ⟶ L} {b : L ⟶ M} (e : Ex a b) : Ex (a ▷ N) (b ▷ N) :=
    Module.Flat.rTensor_exact N e
  exact ⟨step T.1, step T.2.1, step T.2.2⟩

/-- A dualizable vector space is finite-dimensional (the zigzag writes every `x` as
`∑ ε(bᵢ ⊗ x) aᵢ` for `η(1) = ∑ aᵢ ⊗ bᵢ`). -/
theorem finite_of_exactPairing (U V : Q) [ExactPairing U V] :
    Module.Finite ℚ U := by
  classical
  obtain ⟨F, hF⟩ :=
    TensorProduct.exists_finset ((η_ U V).hom (1 : ℚ))
  have spans (u : U) : u ∈ Submodule.span ℚ (Prod.fst '' (F : Set (U × V))) := by
    have zigzag :=
      congrArg (fun k => (k ≫ (ρ_ U).hom).hom ((1 : ℚ) ⊗ₜ[ℚ] u)) <|
        ExactPairing.evaluation_coevaluation U V
    simp only [Category.comp_id, Iso.inv_hom_id, Category.assoc] at zigzag
    rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      one_smul] at zigzag
    rw [← zigzag, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply, hF]
    rw [TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun ab hab => ?_
    simp only [ModuleCat.MonoidalCategory.associator_hom_apply,
      LinearMap.comp_apply, ModuleCat.hom_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab, hab, rfl⟩)
  refine ⟨⟨F.image Prod.fst, ?_⟩⟩
  rw [Finset.coe_image]
  refine eq_top_iff.2 ?_
  exact fun u _ => spans u

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal in
/-- Exact pairings are preserved by monoidal functors. -/
@[instance_reducible]
def mapExactPairing {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  coevaluation_evaluation' := by
    have h := congrArg F.map (ExactPairing.coevaluation_evaluation X Y)
    simp only [Functor.map_comp, map_whiskerLeft, map_associator_inv, map_whiskerRight,
      map_rightUnitor, map_leftUnitor_inv, Category.assoc, μ_δ_assoc, cancel_epi] at h
    simp only [← Category.assoc] at h
    have key := (cancel_mono (μ F (𝟙_ C) Y)).1 h
    simp only [Category.assoc] at key
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
    rw [reassoc_of% key]
    simp
  evaluation_coevaluation' := by
    have h := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
    simp only [Functor.map_comp, map_whiskerLeft, map_associator, map_whiskerRight,
      map_rightUnitor_inv, map_leftUnitor, Category.assoc, μ_δ_assoc, cancel_epi] at h
    simp only [← Category.assoc] at h
    have key := (cancel_mono (μ F X (𝟙_ C))).1 h
    simp only [Category.assoc] at key
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc]
    rw [reassoc_of% key]
    simp

/-- A finite-dimensional vector space is dualizable (the rigid structure of
`FGModuleCat ℚ`, carried along the monoidal inclusion). -/
@[instance_reducible]
def hasRightDualOfFinite (V : Q)
    (hfin : Module.Finite ℚ V) : HasRightDual V :=
  letI pairing :=
    mapExactPairing
      (ModuleCat.isFG ℚ).ι (⟨V, hfin⟩ : FGModuleCat ℚ)
      (FGModuleCat.FGModuleCatDual ℚ ⟨V, hfin⟩)
  { rightDual :=
      (ModuleCat.isFG ℚ).ι.obj (FGModuleCat.FGModuleCatDual ℚ ⟨V, hfin⟩)
    exact := pairing }

/-- An extension of finite-dimensional spaces is finite-dimensional. -/
theorem finite_of_ex {U V W : Q} {p : U ⟶ V} {q : V ⟶ W}
    (e : Ex p q) [Module.Finite ℚ U] [Module.Finite ℚ W] :
    Module.Finite ℚ V := by
  have onto : Function.Exact p.hom q.hom.rangeRestrict := by
    intro v
    refine Iff.trans ?_ (e v)
    exact ⟨fun k => congrArg Subtype.val k, fun k => Subtype.ext k⟩
  refine Module.Finite.of_exact (f := p.hom) (g := q.hom.rangeRestrict) onto ?_
  exact LinearMap.surjective_rangeRestrict q.hom

/-- The t-structure of the `1`-periodic category: every object is `≤ n`, only zero is `≥ n`
(shift-invariance forces this: the heart of a `1`-periodic category is zero). -/
def periodicT :
    Triangulated.TStructure Q where
  le := fun _ => ⊤
  ge := fun _ U => IsZero U
  le_isClosedUnderIsomorphisms := fun _ => ⟨fun _ _ => trivial⟩
  ge_isClosedUnderIsomorphisms := fun _ => ⟨fun e hU => hU.of_iso e.symm⟩
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ _ _ _ _ hU := hU
  zero' _ _ _ _ hW := IsZero.eq_of_tgt hW _ _
  le_zero_le := le_refl _
  ge_one_le := le_refl _
  exists_triangle_zero_one U :=
    ⟨U, 0, trivial, isZero_zero _, 𝟙 U, 0, 0, contractible_distinguished U⟩

/-- The transpose `f^* : W^* → V^*`. -/
def dualHom {U T : Q} (p : U ⟶ T) :
    ModuleCat.of ℚ (Module.Dual ℚ T) ⟶
      ModuleCat.of ℚ (Module.Dual ℚ U) :=
  ModuleCat.ofHom p.hom.dualMap

/-- Dualising an exact sequence of vector spaces gives an exact sequence. -/
theorem ex_dualHom {U V W : Q} {p : U ⟶ V} {q : V ⟶ W}
    (e : Ex p q) : Ex (dualHom q) (dualHom p) := by
  have mid : LinearMap.ker q.hom = LinearMap.range p.hom := LinearMap.exact_iff.1 e
  have transposed : Function.Exact q.hom.dualMap p.hom.dualMap := by
    rw [LinearMap.exact_iff]
    calc
      LinearMap.ker p.hom.dualMap = (LinearMap.range p.hom).dualAnnihilator := by
        rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range]
      _ = (LinearMap.ker q.hom).dualAnnihilator := by rw [mid]
      _ = LinearMap.range q.hom.dualMap := by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  exact transposed

section Snake

lemma range_le_comap_range {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) :
    LinearMap.range p.hom ≤
      (LinearMap.range (p ≫ q).hom).comap q.hom := by
  intro y hy
  obtain ⟨u, rfl⟩ := hy
  exact ⟨u, rfl⟩

lemma ker_le_ker_comp {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) :
    LinearMap.ker p.hom ≤
      LinearMap.ker (p ≫ q).hom := by
  intro u hu
  have hu₀ : p.hom u = 0 := hu
  have hu₁ : q.hom (p.hom u) = 0 := by rw [hu₀, map_zero]
  exact hu₁

lemma range_comp_le_range {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) :
    LinearMap.range (p ≫ q).hom ≤
      LinearMap.range q.hom := by
  intro y hy
  obtain ⟨u, rfl⟩ := hy
  exact ⟨p.hom u, rfl⟩

/-- `cone f → cone (f ≫ g)`, `(ȳ, x) ↦ (g y, x)`. -/
def snake₁ {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) :
    coneQ p ⟶ coneQ (p ≫ q) :=
  ModuleCat.ofHom <|
    LinearMap.prodMap
      ((LinearMap.range p.hom).mapQ _ q.hom <| range_le_comap_range p q)
      (Submodule.inclusion <| ker_le_ker_comp p q)

/-- `cone (f ≫ g) → cone g`, `(z̄, x) ↦ (z̄, f x)`. -/
def snake₂ {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) :
    coneQ (p ≫ q) ⟶ coneQ q :=
  ModuleCat.ofHom <|
    LinearMap.prodMap
      (Submodule.factor <| range_comp_le_range p q)
      (p.hom.restrict fun _ hu => hu)

variable {X Y Z : Q}
variable (f : X ⟶ Y)
variable (g : Y ⟶ Z)

/-- `cone g → cone f`, `(z̄, y) ↦ (ȳ, 0)`, the connecting map. -/
def snake₃ {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) :
    coneQ q ⟶ coneQ p :=
  ModuleCat.ofHom <|
    LinearMap.prod
      ((LinearMap.range p.hom).mkQ ∘ₗ
        (LinearMap.ker q.hom).subtype ∘ₗ LinearMap.snd _ _ _)
      0

lemma snake₁_apply {U V W : Q} (p : U ⟶ V) (q : V ⟶ W)
    (v : V) (k : LinearMap.ker p.hom) :
    (snake₁ p q).hom (Submodule.Quotient.mk v, k) =
      (Submodule.Quotient.mk (q.hom v),
        Submodule.inclusion (ker_le_ker_comp p q) k) :=
  rfl

lemma snake₂_apply {U V W : Q} (p : U ⟶ V) (q : V ⟶ W)
    (w : W) (k : LinearMap.ker (p ≫ q).hom) :
    (snake₂ p q).hom (Submodule.Quotient.mk w, k) =
      (Submodule.Quotient.mk w, ⟨p.hom k, k.2⟩) :=
  rfl

lemma snake₃_apply {U V W : Q} (p : U ⟶ V) (q : V ⟶ W)
    (c : W ⧸ LinearMap.range q.hom) (k : LinearMap.ker q.hom) :
    (snake₃ p q).hom (c, k) =
      (Submodule.Quotient.mk (k : V), 0) :=
  rfl

/-- The snake sequence is exact at `cone (f ≫ g)`. -/
theorem ex_snake₁₂ {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) :
    Ex (snake₁ p q) (snake₂ p q) := by
  rintro ⟨c, k⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [snake₂_apply]
  constructor
  · intro dead
    have hk : p.hom k = 0 := congrArg Subtype.val (congrArg Prod.snd dead)
    obtain ⟨v, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst dead)
    exact ⟨(Submodule.Quotient.mk v, ⟨k, hk⟩), snake₁_apply p q v ⟨k, hk⟩⟩
  · rintro ⟨⟨c', l⟩, hit⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    rw [snake₁_apply] at hit
    obtain ⟨low, high⟩ := Prod.mk.inj hit
    obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).1 low
    have hu' : q.hom (p.hom u) = q.hom v - w := hu
    -- the lift `v` has to be corrected by the image of `u`
    have bottom : (Submodule.Quotient.mk w : W ⧸ LinearMap.range q.hom) = 0 := by
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨v - p.hom u, ?_⟩
      calc
        q.hom (v - p.hom u) = q.hom v - q.hom (p.hom u) := map_sub _ _ _
        _ = w := by rw [hu', sub_sub_cancel]
    have top : p.hom k = 0 := by
      rw [← high]
      exact l.2
    refine Prod.ext bottom (Subtype.ext ?_)
    exact top

/-- The snake sequence is exact at `cone g`. -/
theorem ex_snake₂₃ {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) :
    Ex (snake₂ p q) (snake₃ p q) := by
  rintro ⟨c, k⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [snake₃_apply]
  constructor
  · intro dead
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst dead)
    have gone : q.hom (p.hom u) = 0 := by
      rw [hu]
      exact k.2
    have mem : u ∈ LinearMap.ker (p ≫ q).hom := gone
    exact ⟨(Submodule.Quotient.mk w, ⟨u, mem⟩), Prod.ext rfl (Subtype.ext hu)⟩
  · rintro ⟨⟨c', l⟩, hit⟩
    obtain ⟨w', rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    rw [snake₂_apply] at hit
    have hl : p.hom l = k := congrArg Subtype.val (congrArg Prod.snd hit)
    have bottom : (Submodule.Quotient.mk (k : V) : V ⧸ LinearMap.range p.hom) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨l, hl⟩
    exact Prod.ext bottom rfl

/-- The snake sequence is exact at `cone f`. -/
theorem ex_snake₃₁ {U V W : Q} (p : U ⟶ V) (q : V ⟶ W) :
    Ex (snake₃ p q) (snake₁ p q) := by
  rintro ⟨c, k⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [snake₁_apply]
  constructor
  · intro dead
    have raw := congrArg Subtype.val (congrArg Prod.snd dead)
    have hk : (k : U) = 0 := raw
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst dead)
    have hu' : q.hom (p.hom u) = q.hom v := hu
    have mem : v - p.hom u ∈ LinearMap.ker q.hom := by
      rw [LinearMap.mem_ker, map_sub, hu', sub_self]
    have shift : p.hom (-u) = v - p.hom u - v := by simp
    have bottom : (Submodule.Quotient.mk (v - p.hom u) : V ⧸ LinearMap.range p.hom) =
        Submodule.Quotient.mk v :=
      (Submodule.Quotient.eq _).2 ⟨-u, shift⟩
    refine ⟨(0, ⟨v - p.hom u, mem⟩), ?_⟩
    rw [snake₃_apply]
    refine Prod.ext bottom (Subtype.ext ?_)
    exact hk.symm
  · rintro ⟨⟨c', l⟩, hit⟩
    rw [snake₃_apply] at hit
    obtain ⟨low, high⟩ := Prod.mk.inj hit
    obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).1 low
    have lift : q.hom (p.hom (-u)) = q.hom v := by
      calc
        q.hom (p.hom (-u)) = q.hom (v - (l : V)) := by rw [map_neg, hu, neg_sub]
        _ = q.hom v - q.hom (l : V) := map_sub _ _ _
        _ = q.hom v := by rw [LinearMap.mem_ker.1 l.2, sub_zero]
    have bottom :
        (Submodule.Quotient.mk (q.hom v) : W ⧸ LinearMap.range (p ≫ q).hom) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨-u, lift⟩
    have top : Submodule.inclusion (ker_le_ker_comp p q) k = 0 := by
      rw [← high]
      exact map_zero _
    exact Prod.ext bottom top

end Snake

/-- `T*(V/W) = (coker f ⊕ ker f)^*`, the dual of the folded tangent complex `[V → W]` of a linear
map `f : V → W` (`(coker f)^*` is `H^{-1}`, `(ker f)^*` is `H^0`). -/
def cotangentQ {U V : Q} (p : U ⟶ V) : Q :=
  ModuleCat.of ℚ <|
    Module.Dual ℚ (coneQ p)

/-- `T*(V/V) = 0`. -/
theorem isZero_cotangentQ_id (U : Q) :
    IsZero (cotangentQ (𝟙 U)) := by
  have coneTrivial (z : coneQ (𝟙 U)) : z = 0 := by
    obtain ⟨c, k⟩ := z
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have low : (Submodule.Quotient.mk u : U ⧸ LinearMap.range (𝟙 U : U ⟶ U).hom) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩
    have high : (k : U) = 0 := LinearMap.mem_ker.1 k.2
    refine Prod.ext low (Subtype.ext ?_)
    exact high
  have dualTrivial : Subsingleton (Module.Dual ℚ (coneQ (𝟙 U))) := by
    refine ⟨fun a b => LinearMap.ext fun z => ?_⟩
    rw [coneTrivial z, map_zero, map_zero]
  exact @ModuleCat.isZero_of_subsingleton _ _ (cotangentQ (𝟙 U)) dualTrivial

/-- The cartesian squares `X' = X ×_Y Y'` of vector spaces which are transversal (`f` and `g`
jointly surjective), so that the derived and the classical fibre products agree. -/
def IsTransversalCartesian {A B A' B' : Q}
    (s : A' ⟶ A) (t : A' ⟶ B') (p : A ⟶ B) (q : B' ⟶ B) : Prop :=
  s ≫ p = t ≫ q ∧
    (∀ a b, p.hom a = q.hom b → ∃! e, s.hom e = a ∧ t.hom e = b) ∧
    ∀ c, ∃ a b, c = p.hom a + q.hom b

section BaseChange

variable {A B A' B' : Q}
variable {s : A' ⟶ A} {t : A' ⟶ B'} {p : A ⟶ B} {q : B' ⟶ B}
variable (sq : IsTransversalCartesian s t p q)
include sq

lemma comm_apply (e : A') :
    p.hom (s.hom e) = q.hom (t.hom e) := by
  have ev := congrArg (fun k : A' ⟶ B => k.hom e) sq.1
  exact ev

/-- The comparison `cone f' → cone f` of a cartesian square. -/
def coneBaseChange :
    coneQ t →ₗ[ℚ] coneQ p :=
  LinearMap.prodMap
    ((LinearMap.range t.hom).mapQ
      (LinearMap.range p.hom) q.hom <| by
        rintro _ ⟨e, rfl⟩
        exact ⟨s.hom e, comm_apply sq e⟩)
    (s.hom.restrict fun e (he : t.hom e = 0) => by
      have he' : p.hom (s.hom e) = q.hom (t.hom e) := comm_apply sq e
      rw [he, map_zero] at he'
      exact he')

/-- Along a transversal cartesian square, `cone f' ≅ cone f`: `coker f' ≅ coker f` and
`ker f' ≅ ker f`. -/
theorem bijective_coneBaseChange :
    Function.Bijective (coneBaseChange sq) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨c, k⟩ dead
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have low : (Submodule.Quotient.mk (q.hom b) : B ⧸ LinearMap.range p.hom) = 0 :=
      congrArg Prod.fst dead
    have high : s.hom k = 0 := congrArg Subtype.val (congrArg Prod.snd dead)
    have zeros : p.hom 0 = q.hom 0 := by rw [map_zero, map_zero]
    have hk : (k : A') = 0 :=
      (sq.2.1 0 0 zeros).unique ⟨high, k.2⟩ ⟨map_zero _, map_zero _⟩
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 low
    obtain ⟨e, ⟨-, he⟩, -⟩ := sq.2.1 a b ha
    refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨e, he⟩) (Subtype.ext ?_)
    exact hk
  · rintro ⟨c, k⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨a, b, rfl⟩ := sq.2.2 y
    have meet : p.hom k = q.hom 0 :=
      (LinearMap.mem_ker.1 k.2).trans (map_zero q.hom).symm
    obtain ⟨e, ⟨he, he'⟩, -⟩ := sq.2.1 k 0 meet
    have diff : p.hom (-a) = q.hom b - (p.hom a + q.hom b) := by simp
    refine ⟨(Submodule.Quotient.mk b, ⟨e, he'⟩), Prod.ext ?_ (Subtype.ext he)⟩
    exact (Submodule.Quotient.eq _).2 ⟨-a, diff⟩

/-- Base change of `T*` along a transversal cartesian square. -/
def cotangentBaseChange :
    cotangentQ t ≅ cotangentQ p :=
  (LinearEquiv.ofBijective (coneBaseChange sq) <|
    bijective_coneBaseChange sq).symm.dualMap.toModuleIso

end BaseChange

/-- Non-degeneracy: the origin `0 → 𝔸¹` (a closed embedding, quasi-smooth and not smooth) has
non-zero cotangent complex `T*(pt/𝔸¹) = (ℚ^*)^*`, the (shifted) conormal. -/
theorem not_isZero_cotangent_point : ¬ IsZero
    (cotangentQ
      (0 : ModuleCat.of ℚ PUnit ⟶ ModuleCat.of ℚ ℚ)) := by
  intro vanishing
  let o : ModuleCat.of ℚ PUnit ⟶ ModuleCat.of ℚ ℚ := 0
  have collapsed := ModuleCat.subsingleton_of_isZero vanishing
  have dualTrivial : Subsingleton (Module.Dual ℚ (coneQ o)) := collapsed
  -- projection to the cokernel, which is all of `ℚ`
  let readout : Module.Dual ℚ (coneQ o) :=
    (LinearMap.range o.hom).liftQ LinearMap.id
      (by
        rintro _ ⟨z, rfl⟩
        simp [o]) ∘ₗ
      LinearMap.fst _ _ _
  have atOne : readout (Submodule.Quotient.mk 1, 0) = 1 := rfl
  have gone :=
    LinearMap.congr_fun (Subsingleton.elim readout 0) (Submodule.Quotient.mk 1, 0)
  have bad : (1 : ℚ) = 0 := atOne.symm.trans gone
  exact one_ne_zero bad

/-- Tensoring any object with a zero object on the right gives zero. -/
theorem isZero_tensor_of_isZero_right {D : Type*} [Category D] [Preadditive D]
    [MonoidalCategory D] [MonoidalPreadditive D] {Z : D} (hZ : IsZero Z) (W : D) :
    IsZero (W ⊗ Z) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, hZ.eq_of_src (𝟙 Z) 0,
    MonoidalPreadditive.whiskerLeft_zero]

/-- Every linear map of finite-dimensional spaces is quasi-smooth in this formalism (its
cotangent complex is perfect); the identity has zero cotangent complex. -/
theorem isQuasiSmooth_of_finite {V W : Q}
    [Module.Finite ℚ V] [Module.Finite ℚ W] (f : V ⟶ W) :
    Nonempty (HasRightDual (cotangentQ f)) ∧
      ∀ M : Q, periodicT.heart M → periodicT.ge (-1) (cotangentQ f ⊗ M) := by
  have finCone : Module.Finite ℚ (coneQ f) :=
    inferInstanceAs <|
      Module.Finite ℚ ((W ⧸ LinearMap.range f.hom) × LinearMap.ker f.hom)
  have finDual : Module.Finite ℚ (cotangentQ f) :=
    inferInstanceAs <| Module.Finite ℚ (Module.Dual ℚ (coneQ f))
  refine ⟨⟨hasRightDualOfFinite (cotangentQ f) finDual⟩, fun M hM => ?_⟩
  exact isZero_tensor_of_isZero_right hM.2 (cotangentQ f)

end RT.Witnesses.AlgebraicGeometry.IndCoh.Convolution

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.Convolution

/-- `M : κ × ι` is degree-preserving for the degrees `dY` of `κ` and `dX` of `ι`. -/
def IsGr {n m : Type} (e : m → ℤ) (d : n → ℤ)
    (A : Matrix m n ℚ) : Prop :=
  ∀ i j, A i j ≠ 0 → e i = d j

section IsGr

variable {n m l : Type}
variable {d : n → ℤ} {e : m → ℤ} {c : l → ℤ}

lemma isGr_zero : IsGr e d 0 :=
  fun _ _ nz => (nz rfl).elim

lemma isGr_one [DecidableEq n] :
    IsGr d d (1 : Matrix n n ℚ) := by
  intro i j nz
  by_contra off
  have apart : i ≠ j := fun same => off (congrArg d same)
  exact nz (Matrix.one_apply_ne apart)

lemma isGr_add {A B : Matrix m n ℚ}
    (hA : IsGr e d A) (hB : IsGr e d B) : IsGr e d (A + B) := by
  intro i j nz
  by_cases hz : A i j = 0
  · refine hB i j fun hz' => nz ?_
    rw [Matrix.add_apply, hz, hz', add_zero]
  · exact hA i j hz

lemma isGr_neg {A : Matrix m n ℚ}
    (hA : IsGr e d A) : IsGr e d (-A) := by
  intro i j nz
  refine hA i j fun hz => nz ?_
  rw [Matrix.neg_apply, hz, neg_zero]

lemma isGr_smul {R : Type} [SMul R ℚ] {A : Matrix m n ℚ}
    (hA : IsGr e d A) (r : R) (hr : ∀ x : ℚ, x = 0 → r • x = 0) :
    IsGr e d (r • A) := by
  intro i j nz
  refine hA i j fun hz => nz ?_
  rw [Matrix.smul_apply, hr _ hz]

lemma isGr_mul [Fintype m] {B : Matrix l m ℚ} {A : Matrix m n ℚ}
    (hB : IsGr c e B) (hA : IsGr e d A) : IsGr c d (B * A) := by
  intro i k nz
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  calc
    c i = e x := hB i x (left_ne_zero_of_mul hx)
    _ = d k := hA x k (right_ne_zero_of_mul hx)

end IsGr

/-- A finite-dimensional `ℤ`-graded `ℚ`-vector space with a homogeneous basis `ι`
(`deg i` the cohomological degree of the `i`-th basis vector). -/
structure GV where
  /-- The homogeneous basis. -/
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  /-- The degrees of the basis vectors. -/
  deg : ι → ℤ

attribute [instance] GV.fin GV.dec

/-- Degree-preserving linear maps, as matrices. -/
@[ext]
structure GV.Hom (S T : GV) where
  /-- The matrix, rows indexed by the target. -/
  mat : Matrix T.ι S.ι ℚ
  graded : IsGr T.deg S.deg mat

instance : Category GV where
  Hom := GV.Hom
  id _ := ⟨1, isGr_one⟩
  comp a b := ⟨b.mat * a.mat, isGr_mul b.graded a.graded⟩
  id_comp _ := GV.Hom.ext <| Matrix.mul_one _
  comp_id _ := GV.Hom.ext <| Matrix.one_mul _
  assoc _ _ _ := GV.Hom.ext <| (Matrix.mul_assoc _ _ _).symm

namespace GV

@[ext]
lemma hom_ext {S T : GV} {a b : S ⟶ T}
    (e : a.mat = b.mat) : a = b :=
  GV.Hom.ext e

@[simp]
lemma id_mat (S : GV) :
    (𝟙 S : S ⟶ S).mat = 1 :=
  rfl

@[simp]
lemma comp_mat {R S T : GV} (a : R ⟶ S) (b : S ⟶ T) :
    (a ≫ b).mat = b.mat * a.mat :=
  rfl

instance {S T : GV} : Zero (S ⟶ T) where
  zero := ⟨0, isGr_zero⟩

instance {S T : GV} : Add (S ⟶ T) where
  add a b := ⟨a.mat + b.mat, isGr_add a.graded b.graded⟩

instance {S T : GV} : Neg (S ⟶ T) where
  neg a := ⟨-a.mat, isGr_neg a.graded⟩

instance {S T : GV} : Sub (S ⟶ T) where
  sub a b := ⟨a.mat - b.mat, by
    rw [sub_eq_add_neg]
    exact isGr_add a.graded (isGr_neg b.graded)⟩

instance {S T : GV} : SMul ℕ (S ⟶ T) where
  smul k a := ⟨k • a.mat, isGr_smul a.graded k fun x hx => by rw [hx, smul_zero]⟩

instance {S T : GV} : SMul ℤ (S ⟶ T) where
  smul k a := ⟨k • a.mat, isGr_smul a.graded k fun x hx => by rw [hx, smul_zero]⟩

@[simp]
lemma zero_mat {S T : GV} :
    (0 : S ⟶ T).mat = 0 :=
  rfl

@[simp]
lemma add_mat {S T : GV} (a b : S ⟶ T) :
    (a + b).mat = a.mat + b.mat :=
  rfl

@[simp]
lemma neg_mat {S T : GV} (a : S ⟶ T) :
    (-a).mat = -a.mat :=
  rfl

@[simp]
lemma sub_mat {S T : GV} (a b : S ⟶ T) :
    (a - b).mat = a.mat - b.mat :=
  rfl

instance {S T : GV} : AddCommGroup (S ⟶ T) :=
  Function.Injective.addCommGroup
    (fun a : S ⟶ T => a.mat)
    (fun _ _ e => GV.Hom.ext e)
    rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive GV where
  add_comp _ _ _ a b c := hom_ext <| Matrix.mul_add c.mat a.mat b.mat
  comp_add _ _ _ a b c := hom_ext <| Matrix.add_mul b.mat c.mat a.mat

/-- The zero graded space. -/
def zeroObj : GV :=
  GV.mk Empty Empty.elim

lemma isZero_of_isEmpty (S : GV)
    [IsEmpty S.ι] : IsZero S :=
  ⟨fun _ => ⟨⟨⟨0⟩, fun _ => hom_ext (Matrix.ext fun _ i => isEmptyElim i)⟩⟩,
    fun _ => ⟨⟨⟨0⟩, fun _ => hom_ext (Matrix.ext fun i _ => isEmptyElim i)⟩⟩⟩

instance : HasZeroObject GV := by
  have vacuous : IsEmpty zeroObj.ι := inferInstanceAs (IsEmpty Empty)
  exact ⟨⟨zeroObj, isZero_of_isEmpty zeroObj⟩⟩

/-- The shift functor `X ↦ X⟦n⟧` (`deg - n`, same matrices). -/
@[simps]
def shiftF (k : ℤ) : GV ⥤ GV where
  obj S := ⟨S.ι, fun i => S.deg i - k⟩
  map a := ⟨a.mat, fun i j nz => by simp only [a.graded i j nz]⟩

/-- The identity matrix, as an isomorphism between two degree functions on `X.ι` that
agree. -/
def isoDeg (S : GV) (g : S.ι → ℤ)
    (agree : ∀ i, g i = S.deg i) :
    (⟨S.ι, g⟩ : GV) ≅ S where
  hom := ⟨1, fun i j nz => (isGr_one (d := S.deg) i j nz).trans (agree j).symm⟩
  inv := ⟨1, fun i j nz => (agree i).trans (isGr_one (d := S.deg) i j nz)⟩
  hom_inv_id := hom_ext <| Matrix.one_mul _
  inv_hom_id := hom_ext <| Matrix.one_mul _

@[simp]
lemma isoDeg_hom_mat (S : GV) (g : S.ι → ℤ) (agree) :
    (isoDeg S g agree).hom.mat = 1 :=
  rfl

@[simp]
lemma isoDeg_inv_mat (S : GV) (g : S.ι → ℤ) (agree) :
    (isoDeg S g agree).inv.mat = 1 :=
  rfl

lemma eqToHom_mat {n : Type} [Fintype n] [DecidableEq n]
    {c d : n → ℤ} (same : (⟨n, c⟩ : GV) = ⟨n, d⟩) :
    (eqToHom same).mat = 1 := by
  cases same
  rfl

lemma eqToHom_shiftF_mat {S : GV} {j k : ℤ}
    (same : (shiftF j).obj S = (shiftF k).obj S) :
    (eqToHom same).mat = (1 : Matrix S.ι S.ι ℚ) :=
  eqToHom_mat same

/-- The shift of graded spaces. -/
def shiftCore :
    ShiftMkCore GV ℤ where
  F := shiftF
  zero := NatIso.ofComponents
    (fun S => isoDeg S _ fun i => sub_zero _)
    fun a => hom_ext <| (Matrix.one_mul _).trans (Matrix.mul_one _).symm
  add j k := NatIso.ofComponents
    (fun S => isoDeg ((shiftF k).obj ((shiftF j).obj S))
      (fun i => S.deg i - (j + k))
      fun i => show S.deg i - (j + k) = S.deg i - j - k by ring)
    fun a => hom_ext <| (Matrix.one_mul _).trans (Matrix.mul_one _).symm
  assoc_hom_app i j k S := hom_ext <| by
    have units : (1 : Matrix S.ι S.ι ℚ) * 1 = 1 * 1 * 1 := by simp
    dsimp
    rw [eqToHom_shiftF_mat]
    exact units
  zero_add_hom_app k S := hom_ext <| by
    have units : (1 : Matrix S.ι S.ι ℚ) = 1 * 1 := by simp
    dsimp
    rw [eqToHom_shiftF_mat]
    exact units
  add_zero_hom_app k S := hom_ext <| by
    have units : (1 : Matrix S.ι S.ι ℚ) = 1 * 1 := by simp
    dsimp
    rw [eqToHom_shiftF_mat]
    exact units

instance : HasShift GV ℤ :=
  hasShiftMk GV ℤ shiftCore

lemma shiftFunctor_obj (S : GV) (k : ℤ) :
    S⟦k⟧ = ⟨S.ι, fun i => S.deg i - k⟩ :=
  rfl

@[simp]
lemma shiftFunctor_map_mat {S T : GV} (a : S ⟶ T) (k : ℤ) :
    (a⟦k⟧').mat = a.mat :=
  rfl

instance (k : ℤ) : (shiftFunctor GV k).Additive where
  map_add := rfl

/-- The underlying vector space `ℚ^ι` (forgetting the grading). -/
@[simps]
def U : GV ⥤ Q where
  obj S := ModuleCat.of ℚ (S.ι → ℚ)
  map a := ModuleCat.ofHom <| Matrix.toLin' a.mat
  map_id _ := ModuleCat.hom_ext <| Matrix.toLin'_one
  map_comp a b := ModuleCat.hom_ext <| Matrix.toLin'_mul b.mat a.mat

instance : U.Additive :=
  ⟨fun {_ _ a b} => ModuleCat.hom_ext <| map_add Matrix.toLin' a.mat b.mat⟩

lemma ex_iff {R S T : GV} (a : R ⟶ S) (b : S ⟶ T) :
    Ex (U.map a) (U.map b) ↔
      Function.Exact a.mat.mulVec b.mat.mulVec :=
  Iff.rfl

/-- The degree-preserving part of a matrix. -/
def maskM {n m : Type} (e : m → ℤ) (d : n → ℤ)
    (A : Matrix m n ℚ) : Matrix m n ℚ :=
  Matrix.of fun i j =>
    if e i = d j then A i j else 0

section Mask

variable {n m l : Type}
variable {d : n → ℤ} {e : m → ℤ} {c : l → ℤ}

lemma isGr_maskM (A : Matrix m n ℚ) :
    IsGr e d (maskM e d A) := by
  intro i j nz
  by_contra off
  refine nz ?_
  simp only [maskM, Matrix.of_apply, if_neg off]

lemma maskM_of_isGr {A : Matrix m n ℚ}
    (hA : IsGr e d A) : maskM e d A = A := by
  ext i j
  by_cases hz : A i j = 0
  · simp [maskM, hz]
  · simp only [maskM, Matrix.of_apply, if_pos (hA i j hz)]

lemma maskM_mul_right [Fintype m] (B : Matrix l m ℚ)
    {A : Matrix m n ℚ} (hA : IsGr e d A) :
    maskM c d (B * A) = maskM c e B * A := by
  ext i k
  -- the two sides agree summand by summand
  have entry (x : m) :
      (if c i = d k then B i x * A x k else 0) =
        (if c i = e x then B i x else 0) * A x k := by
    by_cases hz : A x k = 0
    · simp [hz]
    · rw [hA x k hz, ite_mul, zero_mul]
  calc
    maskM c d (B * A) i k = (if c i = d k then ∑ x, B i x * A x k else 0) := by
      simp only [maskM, Matrix.mul_apply, Matrix.of_apply]
    _ = ∑ x, (if c i = d k then B i x * A x k else 0) := by
      by_cases here : c i = d k <;> simp [here]
    _ = ∑ x, (if c i = e x then B i x else 0) * A x k :=
      Finset.sum_congr rfl fun x _ => entry x
    _ = (maskM c e B * A) i k := by
      simp only [maskM, Matrix.mul_apply, Matrix.of_apply]

lemma maskM_mul_left [Fintype m] {B : Matrix l m ℚ}
    (hB : IsGr c e B) (A : Matrix m n ℚ) :
    maskM c d (B * A) = B * maskM e d A := by
  ext i k
  have entry (x : m) :
      (if c i = d k then B i x * A x k else 0) =
        B i x * (if e x = d k then A x k else 0) := by
    by_cases hz : B i x = 0
    · simp [hz]
    · rw [hB i x hz, mul_ite, mul_zero]
  calc
    maskM c d (B * A) i k = (if c i = d k then ∑ x, B i x * A x k else 0) := by
      simp only [maskM, Matrix.mul_apply, Matrix.of_apply]
    _ = ∑ x, (if c i = d k then B i x * A x k else 0) := by
      by_cases here : c i = d k <;> simp [here]
    _ = ∑ x, B i x * (if e x = d k then A x k else 0) :=
      Finset.sum_congr rfl fun x _ => entry x
    _ = (B * maskM e d A) i k := by
      simp only [maskM, Matrix.mul_apply, Matrix.of_apply]

end Mask

/-- A morphism `U X ⟶ U Y`, as a linear map `ℚ^X → ℚ^Y`. -/
def lin {S T : GV} (p : U.obj S ⟶ U.obj T) :
    (S.ι → ℚ) →ₗ[ℚ] (T.ι → ℚ) :=
  p.hom

lemma lin_comp_map {R S T : GV}
    (p : U.obj R ⟶ U.obj S) (b : S ⟶ T) :
    lin (p ≫ U.map b) = Matrix.toLin' b.mat ∘ₗ lin p :=
  rfl

lemma lin_map_comp {R S T : GV}
    (a : R ⟶ S) (p : U.obj S ⟶ U.obj T) :
    lin (U.map a ≫ p) = lin p ∘ₗ Matrix.toLin' a.mat :=
  rfl

/-- The degree-preserving part of a linear map `ℚ^X → ℚ^Y`. -/
def mask {S T : GV} (p : U.obj S ⟶ U.obj T) :
    S ⟶ T :=
  ⟨maskM T.deg S.deg (LinearMap.toMatrix' (lin p)),
    isGr_maskM _⟩

lemma mask_map {S T : GV} (a : S ⟶ T) :
    mask (U.map a) = a := by
  refine hom_ext ?_
  calc
    (mask (U.map a)).mat =
        maskM T.deg S.deg (LinearMap.toMatrix' (Matrix.toLin' a.mat)) := rfl
    _ = maskM T.deg S.deg a.mat := by rw [LinearMap.toMatrix'_toLin']
    _ = a.mat := maskM_of_isGr a.graded

lemma mask_comp_map {R S T : GV}
    (p : U.obj R ⟶ U.obj S) (b : S ⟶ T) :
    mask (p ≫ U.map b) = mask p ≫ b := by
  refine hom_ext ?_
  calc
    (mask (p ≫ U.map b)).mat =
        maskM T.deg R.deg
          (LinearMap.toMatrix' (Matrix.toLin' b.mat ∘ₗ lin p)) := rfl
    _ = maskM T.deg R.deg (b.mat * LinearMap.toMatrix' (lin p)) := by
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
    _ = b.mat * maskM S.deg R.deg (LinearMap.toMatrix' (lin p)) :=
      maskM_mul_left b.graded _
    _ = (mask p ≫ b).mat := rfl

lemma mask_map_comp {R S T : GV}
    (a : R ⟶ S) (p : U.obj S ⟶ U.obj T) :
    mask (U.map a ≫ p) = a ≫ mask p := by
  refine hom_ext ?_
  calc
    (mask (U.map a ≫ p)).mat =
        maskM T.deg R.deg
          (LinearMap.toMatrix' (lin p ∘ₗ Matrix.toLin' a.mat)) := rfl
    _ = maskM T.deg R.deg (LinearMap.toMatrix' (lin p) * a.mat) := by
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
    _ = maskM T.deg S.deg (LinearMap.toMatrix' (lin p)) * a.mat :=
      maskM_mul_right _ a.graded
    _ = (a ≫ mask p).mat := rfl

/-- Every linear map of vector spaces has a pseudo-inverse. -/
lemma exists_pseudoInverse {M N : Q} (p : M ⟶ N) :
    ∃ r : N ⟶ M, p ≫ r ≫ p = p := by
  -- `sec` is a section of `M → im p`, and `ret` a retraction of `im p → N`
  obtain ⟨sec, hsec⟩ :=
    LinearMap.exists_rightInverse_of_surjective p.hom.rangeRestrict
      (LinearMap.range_rangeRestrict _)
  obtain ⟨ret, hret⟩ :=
    LinearMap.exists_leftInverse_of_injective (LinearMap.range p.hom).subtype
      (Submodule.ker_subtype _)
  refine ⟨ModuleCat.ofHom (sec ∘ₗ ret), ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  have onRange : ret (p.hom x) = p.hom.rangeRestrict x :=
    LinearMap.congr_fun hret (p.hom.rangeRestrict x)
  calc
    (p ≫ ModuleCat.ofHom (sec ∘ₗ ret) ≫ p).hom x =
        p.hom (sec (ret (p.hom x))) := rfl
    _ = p.hom (sec (p.hom.rangeRestrict x)) := by rw [onRange]
    _ = p.hom x :=
      congrArg Subtype.val (LinearMap.congr_fun hsec (p.hom.rangeRestrict x))

/-- Every degree-preserving map has a degree-preserving pseudo-inverse. -/
lemma exists_gr_pseudoInverse {S T : GV} (a : S ⟶ T) :
    ∃ b : T ⟶ S, a ≫ b ≫ a = a := by
  obtain ⟨r, hr⟩ := exists_pseudoInverse (U.map a)
  refine ⟨mask r, ?_⟩
  calc
    a ≫ mask r ≫ a = a ≫ mask (r ≫ U.map a) := by rw [mask_comp_map]
    _ = mask (U.map a ≫ r ≫ U.map a) := (mask_map_comp a (r ≫ U.map a)).symm
    _ = mask (U.map a) := by rw [hr]
    _ = a := mask_map a

section Split

variable {X : GV} (e : X ⟶ X)

/-- The projection onto the degree-`d` part. -/
def proj (S : GV) (k : ℤ) :
    (S.ι → ℚ) →ₗ[ℚ] (S.ι → ℚ) where
  toFun v i := if S.deg i = k then v i else 0
  map_add' v w := by
    ext i
    by_cases here : S.deg i = k <;> simp [here]
  map_smul' r v := by
    ext i
    by_cases here : S.deg i = k <;> simp [here]

lemma proj_apply (k : ℤ) (v : X.ι → ℚ) (i : X.ι) :
    proj X k v i =
      if X.deg i = k then v i else 0 :=
  rfl

/-- The degree-`d` part of the image of `e`. -/
abbrev Vd (k : ℤ) :
    Submodule ℚ (X.ι → ℚ) :=
  LinearMap.range (Matrix.toLin' e.mat ∘ₗ proj X k)

lemma deg_of_mem_Vd {k : ℤ} {w : X.ι → ℚ}
    (mem : w ∈ Vd e k) (i : X.ι) (nz : w i ≠ 0) :
    X.deg i = k := by
  obtain ⟨v, rfl⟩ := mem
  simp only [Matrix.toLin'_apply, LinearMap.comp_apply, Matrix.mulVec, dotProduct] at nz
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have inDeg : X.deg x = k := by
    by_contra off
    exact right_ne_zero_of_mul hx ((proj_apply k v x).trans (if_neg off))
  calc
    X.deg i = X.deg x := e.graded i x (left_ne_zero_of_mul hx)
    _ = k := inDeg

lemma proj_of_mem_Vd {k k' : ℤ} {w : X.ι → ℚ}
    (mem : w ∈ Vd e k') :
    proj X k w = if k = k' then w else 0 := by
  ext i
  rw [proj_apply]
  by_cases hz : w i = 0
  · split_ifs <;> simp [hz]
  · rw [deg_of_mem_Vd e mem i hz]
    rcases eq_or_ne k k' with rfl | off
    · simp
    · simp [off, off.symm]

/-- The degrees occurring in `X`. -/
def degs (S : GV) : Finset ℤ :=
  Finset.image S.deg Finset.univ

/-- A basis of the degree-`d` part of the image of `e`. -/
def bas (k : ℤ) :
    Module.Basis (Fin (Module.finrank ℚ (Vd e k))) ℚ (Vd e k) :=
  Module.finBasis ℚ _

/-- The image of `e`, with the homogeneous basis `bas`. -/
abbrev image : GV :=
  ⟨Σ k : degs X, Fin (Module.finrank ℚ (Vd e k)),
    fun x => (x.1 : ℤ)⟩

/-- The inclusion of the image of `e`. -/
def imageι : image e ⟶ X :=
  ⟨Matrix.of fun i x => ((bas e x.1 x.2 : Vd e x.1) : X.ι → ℚ) i,
    fun i x nz => deg_of_mem_Vd e (bas e x.1 x.2).2 i nz⟩

/-- The projection onto the image of `e`, as a linear map. -/
def imageLin :
    (X.ι → ℚ) →ₗ[ℚ] ((image e).ι → ℚ) :=
  LinearMap.pi fun x =>
    (bas e x.1).coord x.2 ∘ₗ
      (Matrix.toLin' e.mat ∘ₗ proj X x.1).rangeRestrict

lemma imageLin_apply
    (v : X.ι → ℚ) (x : (image e).ι) :
    imageLin e v x =
      (bas e x.1).coord x.2
        ((Matrix.toLin' e.mat ∘ₗ proj X x.1).rangeRestrict v) :=
  rfl

lemma proj_single_ne {k : ℤ} {i : X.ι}
    (off : X.deg i ≠ k) :
    proj X k (Pi.single i 1) = 0 := by
  ext x
  rw [proj_apply]
  by_cases here : x = i
  · simp [here, off]
  · simp [here]

/-- The projection onto the image of `e`. -/
def imageπ : X ⟶ image e :=
  ⟨LinearMap.toMatrix' (imageLin e),
    fun x i nz => by
      by_contra off
      have dead :
          (Matrix.toLin' e.mat ∘ₗ proj X x.1).rangeRestrict (Pi.single i 1) = 0 := by
        refine Subtype.ext ?_
        change Matrix.toLin' e.mat (proj X x.1 (Pi.single i 1)) = 0
        rw [proj_single_ne (fun same => off same.symm), map_zero]
      refine nz ?_
      rw [LinearMap.toMatrix'_apply, imageLin_apply, dead, LinearMap.map_zero]⟩

lemma imageι_mulVec
    (w : (image e).ι → ℚ) :
    Matrix.mulVec (imageι e).mat w =
      ∑ x, w x • ((bas e x.1 x.2 : Vd e x.1) : X.ι → ℚ) := by
  ext i
  simp [imageι, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]

lemma sum_proj (v : X.ι → ℚ) :
    ∑ k : degs X, proj X k v = v := by
  ext i
  have home : X.deg i ∈ degs X :=
    Finset.mem_image_of_mem X.deg (Finset.mem_univ i)
  rw [Finset.sum_apply,
    Finset.sum_eq_single_of_mem (⟨X.deg i, home⟩ : degs X) (Finset.mem_univ _)]
  · simp [proj_apply]
  · intro k _ off
    rw [proj_apply]
    exact if_neg fun same => off (Subtype.ext same.symm)

variable {e} (he : e ≫ e = e)
include he

lemma toLin'_of_mem_Vd {k : ℤ} {w : X.ι → ℚ}
    (mem : w ∈ Vd e k) :
    Matrix.toLin' e.mat w = w := by
  obtain ⟨v, rfl⟩ := mem
  have square : e.mat * e.mat = e.mat := congrArg GV.Hom.mat he
  simp only [Matrix.toLin'_apply, LinearMap.comp_apply, Matrix.mulVec_mulVec, square]

omit he in
lemma imageπ_imageι : imageπ e ≫ imageι e = e := by
  have factor :
      Matrix.toLin' (imageι e).mat ∘ₗ imageLin e =
        Matrix.toLin' e.mat := by
    refine LinearMap.ext fun v => ?_
    -- split `e v` into its homogeneous components
    have pieces :
        Matrix.toLin' e.mat v = ∑ k : degs X, Matrix.toLin' e.mat (proj X k v) :=
      (congrArg (Matrix.toLin' e.mat) (sum_proj v)).symm.trans
        (map_sum (Matrix.toLin' e.mat) _ _)
    rw [LinearMap.comp_apply, Matrix.toLin'_apply, imageι_mulVec, Fintype.sum_sigma, pieces]
    refine Finset.sum_congr rfl ?_
    intro k _
    -- each component is the combination of basis vectors given by its coordinates
    have combo := congrArg Subtype.val <|
      (bas e k).sum_repr <|
        (Matrix.toLin' e.mat ∘ₗ proj X k).rangeRestrict v
    simp only [Submodule.coe_sum, Submodule.coe_smul] at combo
    exact combo
  have asMatrix := congrArg LinearMap.toMatrix' factor
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin'] at asMatrix
  exact hom_ext asMatrix

lemma imageι_imageπ : imageι e ≫ imageπ e = 𝟙 (image e) := by
  -- The degree-`k` projection fixes the basis vectors of degree `k` ...
  have keep (k : degs X) (a : Fin (Module.finrank ℚ (Vd e k))) :
      (Matrix.toLin' e.mat ∘ₗ proj X k).rangeRestrict (bas e k a : X.ι → ℚ) = bas e k a := by
    have mem : (bas e k a : X.ι → ℚ) ∈ Vd e k := (bas e k a).2
    refine Subtype.ext ?_
    change Matrix.toLin' e.mat (proj X k (bas e k a : X.ι → ℚ)) = _
    rw [proj_of_mem_Vd e mem, if_pos rfl, toLin'_of_mem_Vd he mem]
  -- ... and kills those of every other degree.
  have kill (k k' : degs X) (off : ¬k = k') (a : Fin (Module.finrank ℚ (Vd e k'))) :
      (Matrix.toLin' e.mat ∘ₗ proj X k).rangeRestrict (bas e k' a : X.ι → ℚ) = 0 := by
    have mem : (bas e k' a : X.ι → ℚ) ∈ Vd e k' := (bas e k' a).2
    refine Subtype.ext ?_
    change Matrix.toLin' e.mat (proj X k (bas e k' a : X.ι → ℚ)) = 0
    rw [proj_of_mem_Vd e mem, if_neg fun same => off (Subtype.ext same), map_zero]
  have onCoords : imageLin e ∘ₗ Matrix.toLin' (imageι e).mat = LinearMap.id := by
    refine LinearMap.pi_ext' fun x => ?_
    refine LinearMap.ext_ring ?_
    simp only [LinearMap.id_apply, Matrix.toLin'_apply, LinearMap.coe_single,
      LinearMap.comp_apply]
    rw [imageι_mulVec]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.single_apply,
      ite_smul, one_smul, zero_smul]
    ext ⟨k, a⟩
    obtain ⟨k', a'⟩ := x
    rw [imageLin_apply]
    by_cases same : k = k'
    · subst same
      rw [keep k a', Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases here : a = a'
      · subst here
        simp
      · rw [if_neg (Ne.symm here)]
        simp [Pi.single_apply, here]
    · rw [kill k k' same a', LinearMap.map_zero]
      simp [Pi.single_apply, same]
  have asMatrix := congrArg LinearMap.toMatrix' onCoords
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at asMatrix
  exact hom_ext asMatrix

end Split

section ConeMatrix

open Matrix

variable {m n m' n' : Type}
  [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
  [DecidableEq m] [DecidableEq n] [DecidableEq m'] [DecidableEq n']

/-- The cone `coker F ⊕ ker F[1]` of `F`, from a pseudo-inverse `S` and splittings of
the idempotents `1 - F S` (`IY RY`) and `1 - S F` (`IX RX`), has exact long sequence. -/
lemma cone_exact
    (A : Matrix n m ℚ) (B : Matrix m n ℚ)
    (P : Matrix n' n ℚ) (J : Matrix n n' ℚ)
    (R : Matrix m' m ℚ) (K : Matrix m m' ℚ)
    (hA : A * B * A = A)
    (hPJ : P * J = 1) (hJP : J * P = 1 - A * B)
    (hRK : R * K = 1) (hKR : K * R = 1 - B * A) :
    Function.Exact A.mulVec (fromRows P (0 : Matrix m' n ℚ)).mulVec ∧
      Function.Exact
        (fromRows P (0 : Matrix m' n ℚ)).mulVec (fromCols (0 : Matrix m n' ℚ) K).mulVec ∧
      Function.Exact (fromCols (0 : Matrix m n' ℚ) K).mulVec A.mulVec := by
  have JPA : J * P * A = 0 := by
    rw [hJP, Matrix.sub_mul, Matrix.one_mul, hA, sub_self]
  have AKR : A * (K * R) = 0 := by
    rw [hKR, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hA, sub_self]
  have PA : P * A = 0 := calc
    P * A = P * J * (P * A) := by rw [hPJ, Matrix.one_mul]
    _ = P * (J * P * A) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [JPA, Matrix.mul_zero]
  have AK : A * K = 0 := calc
    A * K = A * K * (R * K) := by rw [hRK, Matrix.mul_one]
    _ = A * (K * R) * K := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [AKR, Matrix.zero_mul]
  -- the two block matrices, evaluated on vectors
  have onRows (y : n → ℚ) :
      fromRows P (0 : Matrix m' n ℚ) *ᵥ y =
        Sum.elim (P *ᵥ y) 0 := by rw [fromRows_mulVec, zero_mulVec]
  have onCols (w : n' ⊕ m' → ℚ) :
      fromCols (0 : Matrix m n' ℚ) K *ᵥ w =
        K *ᵥ (w ∘ Sum.inr) := by rw [fromCols_mulVec, zero_mulVec, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rw [onRows]
    refine ⟨fun dead => ⟨B *ᵥ y, ?_⟩, ?_⟩
    · have Py : P *ᵥ y = 0 := funext fun i => congrFun dead (Sum.inl i)
      have gap : (1 - A * B) *ᵥ y = 0 := by
        rw [← hJP, ← mulVec_mulVec, Py, mulVec_zero]
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec] at gap
      exact (sub_eq_zero.1 gap).symm
    · rintro ⟨x, rfl⟩
      have PAx : P *ᵥ (A *ᵥ x) = 0 := by
        rw [mulVec_mulVec, PA, zero_mulVec]
      rw [PAx]
      funext i
      rcases i with i | i <;> rfl
  · intro w
    rw [onCols]
    refine ⟨fun dead => ⟨J *ᵥ (w ∘ Sum.inl), ?_⟩, ?_⟩
    · have right0 : w ∘ Sum.inr = 0 := calc
        w ∘ Sum.inr = (R * K) *ᵥ (w ∘ Sum.inr) := by rw [hRK, one_mulVec]
        _ = R *ᵥ (K *ᵥ (w ∘ Sum.inr)) := by rw [mulVec_mulVec]
        _ = 0 := by rw [dead, mulVec_zero]
      have left1 : P *ᵥ (J *ᵥ (w ∘ Sum.inl)) = w ∘ Sum.inl := by
        rw [mulVec_mulVec, hPJ, one_mulVec]
      rw [onRows, left1]
      funext i
      rcases i with i | i
      · rfl
      · exact (congrFun right0 i).symm
    · rintro ⟨y, rfl⟩
      have vanish : (Sum.elim (P *ᵥ y) 0 : n' ⊕ m' → ℚ) ∘ Sum.inr = 0 := rfl
      rw [onRows, vanish, mulVec_zero]
  · intro x
    refine ⟨fun dead => ⟨Sum.elim 0 (R *ᵥ x), ?_⟩, ?_⟩
    · rw [onCols]
      change K *ᵥ (R *ᵥ x) = x
      calc
        K *ᵥ (R *ᵥ x) = (1 - B * A) *ᵥ x := by rw [mulVec_mulVec, hKR]
        _ = x - B *ᵥ (A *ᵥ x) := by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
        _ = x := by rw [dead, mulVec_zero, sub_zero]
    · rintro ⟨w, rfl⟩
      rw [onCols, mulVec_mulVec, AK, zero_mulVec]

end ConeMatrix

/-- The graded space `A ⊕ B⟦1⟧`. -/
def coneObj (S T : GV) : GV :=
  ⟨S.ι ⊕ T.ι, Sum.elim S.deg fun x => T.deg x - 1⟩

lemma idem_sub {S : GV} (e : S ⟶ S) (idem : e ≫ e = e) :
    (𝟙 S - e) ≫ (𝟙 S - e) = 𝟙 S - e := by
  rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id, idem,
    sub_self, sub_zero]

/-- `h : Z ⟶ X⟦1⟧` on underlying spaces, as a map `ℚ^Z → ℚ^X`. -/
def Uh {S T : GV} (b : S ⟶ T⟦(1 : ℤ)⟧) :
    U.obj S ⟶ U.obj T :=
  ModuleCat.ofHom (Matrix.toLin' b.mat)

lemma Uh_neg_shift {S T : GV} (a : S ⟶ T) :
    Uh (-(a⟦(1 : ℤ)⟧')) = -U.map a := by
  refine ModuleCat.hom_ext ?_
  exact map_neg Matrix.toLin' a.mat

lemma exists_cone {S T : GV} (a : S ⟶ T) :
    ∃ (C : GV) (i : T ⟶ C) (p : C ⟶ S⟦(1 : ℤ)⟧),
      ExTri (U.map a) (U.map i) (Uh p) := by
  obtain ⟨b, aba⟩ := exists_gr_pseudoInverse a
  have matABA : a.mat * b.mat * a.mat = a.mat := by
    have asMat := congrArg GV.Hom.mat aba
    simpa [Matrix.mul_assoc] using asMat
  -- idempotents projecting to a complement of the image, and to the kernel
  let eT := 𝟙 T - b ≫ a
  let eS := 𝟙 S - a ≫ b
  have idemT := idem_sub (b ≫ a) (by rw [Category.assoc, aba])
  have idemS := idem_sub (a ≫ b) (by rw [← Category.assoc, Category.assoc a b a, aba])
  have retT := congrArg GV.Hom.mat (imageι_imageπ idemT)
  have splitT := congrArg GV.Hom.mat (imageπ_imageι (e := eT))
  have retS := congrArg GV.Hom.mat (imageι_imageπ idemS)
  have splitS := congrArg GV.Hom.mat (imageπ_imageι (e := eS))
  simp only [id_mat, comp_mat] at retT splitT retS splitS
  let inc : T ⟶ coneObj (image eT) (image eS) :=
    ⟨Matrix.fromRows (imageπ eT).mat 0, fun x y nz => by
      rcases x with x | x
      · exact (imageπ eT).graded x y nz
      · exact (nz rfl).elim⟩
  let out : coneObj (image eT) (image eS) ⟶ S⟦(1 : ℤ)⟧ :=
    ⟨Matrix.fromCols 0 (imageι eS).mat, fun x y nz => by
      rcases y with y | y
      · exact (nz rfl).elim
      · change S.deg x - 1 = (image eS).deg y - 1
        rw [(imageι eS).graded x y nz]⟩
  refine ⟨_, inc, out, ?_⟩
  obtain ⟨atT, atC, atS⟩ := cone_exact a.mat b.mat _ _ _ _ matABA retT
    (by rw [splitT]; simp [eT]) retS (by rw [splitS]; simp [eS])
  exact ⟨atT, atC, atS⟩

instance :
    Pretriangulated GV where
  distinguishedTriangles :=
    {t | ExTri (U.map t.mor₁) (U.map t.mor₂) (Uh t.mor₃)}
  isomorphic_distinguished t mem t' φ := by
    have : IsIso φ.hom.hom₁ := inferInstanceAs (IsIso (Triangle.π₁.mapIso φ).hom)
    have : IsIso φ.hom.hom₂ := inferInstanceAs (IsIso (Triangle.π₂.mapIso φ).hom)
    have : IsIso φ.hom.hom₃ := inferInstanceAs (IsIso (Triangle.π₃.mapIso φ).hom)
    -- forgetting the grading preserves commutative squares
    have push {K L L' M : GV} {a : K ⟶ L} {b : L ⟶ M} {a' : K ⟶ L'} {b' : L' ⟶ M}
        (square : a ≫ b = a' ≫ b') : U.map a ≫ U.map b = U.map a' ≫ U.map b' := by
      rw [← U.map_comp, square, U.map_comp]
    have c₁ := push φ.hom.comm₁
    have c₂ := push φ.hom.comm₂
    have c₃ := push φ.hom.comm₃
    exact exTri_of_iso (U.map φ.hom.hom₁) (U.map φ.hom.hom₂) (U.map φ.hom.hom₃) c₁ c₂ c₃ mem
  contractible_distinguished S := by
    change ExTri (U.map (𝟙 S)) _ _
    rw [U.map_id]
    exact exTri_contractible _ _
      (U.map_isZero (isZero_zero GV)) _ _
  distinguished_cocone_triangle a := exists_cone a
  rotate_distinguished_triangle t := by
    refine (exTri_rotate_iff (U.map t.mor₁) (U.map t.mor₂) (Uh t.mor₃)).trans ?_
    rw [← Uh_neg_shift]
    exact Iff.rfl
  complete_distinguished_triangle_morphism t t' mem mem' a b square := by
    obtain ⟨x₁, x₂, x₃⟩ := mem
    obtain ⟨y₁, y₂, y₃⟩ := mem'
    have squareU : U.map t.mor₁ ≫ U.map b = U.map a ≫ U.map t'.mor₁ := by
      rw [← U.map_comp, ← U.map_comp, square]
    -- the ungraded filler, masked, is a graded one
    obtain ⟨r, hr, hr'⟩ :=
      fill (U.map a) (U.map b) (U.map a) (U.map b) x₁ x₂ x₃ y₁ y₂ y₃ squareU squareU
    have last : r ≫ U.map t'.mor₃ = U.map t.mor₃ ≫ U.map (a⟦(1 : ℤ)⟧') := hr'.symm
    refine ⟨mask r, ?_, ?_⟩
    · rw [← mask_map_comp, hr, ← U.map_comp, mask_map]
    · rw [← mask_comp_map, last, ← U.map_comp, mask_map]

/-- The permutation matrix of `σ : β ≃ α`. -/
def permM {I J : Type} [DecidableEq I] (s : J ≃ I) :
    Matrix I J ℚ :=
  Matrix.of fun x y => if x = s y then 1 else 0

section Perm

variable {I J K L : Type}
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype I] [Fintype J]

lemma permM_mul_permM (s : J ≃ I) (t : I ≃ K) :
    permM t * permM s = permM (s.trans t) := by
  ext x y
  simp only [Equiv.trans_apply, permM, Matrix.of_apply, Matrix.mul_apply,
    mul_ite, mul_zero, mul_one, Finset.mem_univ, Finset.sum_ite_eq', if_true]
  congr 1

lemma permM_refl :
    permM (Equiv.refl I) = 1 := by
  ext x y
  simp only [Matrix.one_apply, Equiv.refl_apply, Matrix.of_apply, permM]
  congr 1

lemma isGr_permM {d : I → ℤ} {d' : J → ℤ}
    (s : J ≃ I) (pres : ∀ y, d (s y) = d' y) :
    IsGr d d' (permM s) := fun x y nz => by
  have hit : x = s y := by
    by_contra miss
    exact nz (by simp [permM, miss])
  rw [hit, pres]

lemma kronecker_permM_one (s : J ≃ I) :
    Matrix.kronecker (permM s) (1 : Matrix K K ℚ) =
      permM (s.prodCongr (Equiv.refl K)) := by
  ext ⟨x, z⟩ ⟨y, z'⟩
  by_cases hit : x = s y <;> by_cases same : z = z' <;>
    simp [permM, Matrix.one_apply, hit, same]

lemma kronecker_one_permM (s : J ≃ I) :
    Matrix.kronecker (1 : Matrix K K ℚ) (permM s) =
      permM ((Equiv.refl K).prodCongr s) := by
  ext ⟨z, x⟩ ⟨z', y⟩
  by_cases hit : x = s y <;> by_cases same : z = z' <;>
    simp [permM, Matrix.one_apply, hit, same]

lemma mul_permM (A : Matrix L I ℚ) (s : J ≃ I) :
    A * permM s = A.submatrix id s := by
  ext z y
  simp [permM, Matrix.mul_apply]

lemma permM_mul (s : J ≃ I) (A : Matrix J L ℚ) :
    permM s * A = A.submatrix s.symm id := by
  ext x z
  simp only [Matrix.submatrix_apply, id, permM, Matrix.of_apply, Matrix.mul_apply,
    ite_mul, zero_mul, one_mul]
  refine (Finset.sum_eq_single (s.symm x) ?_ ?_).trans ?_
  · intro y _ off
    exact if_neg fun hit => off (by rw [hit, s.symm_apply_apply])
  · exact fun out => (out (Finset.mem_univ _)).elim
  · simp

end Perm

section CoherenceMatrix

open Matrix

variable {I₁ I₂ I₃ I₄ J₁ J₂ J₃ : Type}
  [Fintype I₁] [Fintype I₂] [Fintype I₃] [Fintype I₄]
  [Fintype J₁] [Fintype J₂] [Fintype J₃]
  [DecidableEq I₁] [DecidableEq I₂] [DecidableEq I₃] [DecidableEq I₄]
  [DecidableEq J₁] [DecidableEq J₂] [DecidableEq J₃]

lemma assoc_nat_mat
    (A₁ : Matrix J₁ I₁ ℚ) (A₂ : Matrix J₂ I₂ ℚ) (A₃ : Matrix J₃ I₃ ℚ) :
    permM (Equiv.prodAssoc J₁ J₂ J₃) * kronecker (kronecker A₁ A₂) A₃ =
      kronecker A₁ (kronecker A₂ A₃) * permM (Equiv.prodAssoc I₁ I₂ I₃) := by
  rw [mul_permM, permM_mul]
  ext ⟨x, y, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp [mul_assoc]

lemma lunit_nat_mat (A : Matrix J₁ I₁ ℚ) :
    permM (Equiv.punitProd J₁) * kronecker (1 : Matrix Unit Unit ℚ) A =
      A * permM (Equiv.punitProd I₁) := by
  rw [permM_mul, mul_permM]
  ext x ⟨_, y⟩
  simp

lemma runit_nat_mat (A : Matrix J₁ I₁ ℚ) :
    permM (Equiv.prodPUnit J₁) * kronecker A (1 : Matrix Unit Unit ℚ) =
      A * permM (Equiv.prodPUnit I₁) := by
  rw [permM_mul, mul_permM]
  ext x ⟨y, _⟩
  simp

lemma pentagon_mat :
    kronecker (1 : Matrix I₁ I₁ ℚ) (permM (Equiv.prodAssoc I₂ I₃ I₄)) *
        permM (Equiv.prodAssoc I₁ (I₂ × I₃) I₄) *
          kronecker (permM (Equiv.prodAssoc I₁ I₂ I₃)) (1 : Matrix I₄ I₄ ℚ) =
      permM (Equiv.prodAssoc I₁ I₂ (I₃ × I₄)) *
        permM (Equiv.prodAssoc (I₁ × I₂) I₃ I₄) := by
  rw [kronecker_permM_one, kronecker_one_permM, permM_mul_permM, permM_mul_permM,
    permM_mul_permM]
  rfl

lemma triangle_mat :
    kronecker (1 : Matrix I₁ I₁ ℚ) (permM (Equiv.punitProd I₂)) *
        permM (Equiv.prodAssoc I₁ Unit I₂) =
      kronecker (permM (Equiv.prodPUnit I₁)) (1 : Matrix I₂ I₂ ℚ) := by
  rw [kronecker_permM_one, kronecker_one_permM, permM_mul_permM]
  rfl

end CoherenceMatrix

/-- The permutation isomorphism of graded spaces along a degree-preserving bijection. -/
def permIso (S T : GV) (s : S.ι ≃ T.ι)
    (pres : ∀ x, T.deg (s x) = S.deg x) :
    S ≅ T where
  hom := ⟨permM s, isGr_permM s pres⟩
  inv := ⟨permM s.symm, isGr_permM s.symm fun y =>
    (pres (s.symm y)).symm.trans (congrArg T.deg (s.apply_symm_apply y))⟩
  hom_inv_id := hom_ext <| by
    simp [permM_refl, permM_mul_permM]
  inv_hom_id := hom_ext <| by
    simp [permM_refl, permM_mul_permM]

@[simp]
lemma permIso_hom_mat (S T : GV) (s : S.ι ≃ T.ι) (pres) :
    (permIso S T s pres).hom.mat = permM s :=
  rfl

@[simp]
lemma permIso_inv_mat (S T : GV) (s : S.ι ≃ T.ι) (pres) :
    (permIso S T s pres).inv.mat = permM s.symm :=
  rfl

/-- The tensor product of graded spaces, degrees added. -/
def tensorObj (S T : GV) : GV :=
  ⟨S.ι × T.ι, fun x => S.deg x.1 + T.deg x.2⟩

/-- The Kronecker product of degree-preserving maps. -/
def tensorHom {S₁ T₁ S₂ T₂ : GV}
    (a : S₁ ⟶ T₁) (b : S₂ ⟶ T₂) :
    tensorObj S₁ S₂ ⟶ tensorObj T₁ T₂ :=
  ⟨Matrix.kronecker a.mat b.mat, fun x y nz => by
    have degA := a.graded x.1 y.1 (left_ne_zero_of_mul nz)
    have degB := b.graded x.2 y.2 (right_ne_zero_of_mul nz)
    change T₁.deg x.1 + T₂.deg x.2 = S₁.deg y.1 + S₂.deg y.2
    rw [degA, degB]⟩

/-- The unit, `ℚ` in degree `0`. -/
def unitObj : GV :=
  ⟨Unit, fun _ => 0⟩

instance :
    MonoidalCategoryStruct GV where
  tensorObj := tensorObj
  whiskerLeft S _ _ b := tensorHom (𝟙 S) b
  whiskerRight a T := tensorHom a (𝟙 T)
  tensorHom := tensorHom
  tensorUnit := unitObj
  associator R S T :=
    permIso (tensorObj (tensorObj R S) T) (tensorObj R (tensorObj S T))
      (Equiv.prodAssoc _ _ _)
      fun _ => (add_assoc _ _ _).symm
  leftUnitor S :=
    permIso (tensorObj unitObj S) S (Equiv.punitProd _)
      fun _ => (zero_add _).symm
  rightUnitor S :=
    permIso (tensorObj S unitObj) S (Equiv.prodPUnit _)
      fun _ => (add_zero _).symm

@[simp]
lemma tensorHom_mat {S₁ T₁ S₂ T₂ : GV}
    (a : S₁ ⟶ T₁) (b : S₂ ⟶ T₂) :
    (a ⊗ₘ b).mat = Matrix.kronecker a.mat b.mat :=
  rfl

@[simp]
lemma whiskerLeft_mat (R : GV) {S T : GV} (b : S ⟶ T) :
    (R ◁ b).mat = Matrix.kronecker (1 : Matrix R.ι R.ι ℚ) b.mat :=
  rfl

@[simp]
lemma whiskerRight_mat {S T : GV} (a : S ⟶ T) (R : GV) :
    (a ▷ R).mat = Matrix.kronecker a.mat (1 : Matrix R.ι R.ι ℚ) :=
  rfl

@[simp]
lemma associator_hom_mat (R S T : GV) :
    (α_ R S T).hom.mat = permM (Equiv.prodAssoc R.ι S.ι T.ι) :=
  rfl

@[simp]
lemma associator_inv_mat (R S T : GV) :
    (α_ R S T).inv.mat = permM (Equiv.prodAssoc R.ι S.ι T.ι).symm :=
  rfl

@[simp]
lemma leftUnitor_hom_mat (S : GV) :
    (λ_ S).hom.mat = permM (Equiv.punitProd S.ι) :=
  rfl

@[simp]
lemma leftUnitor_inv_mat (S : GV) :
    (λ_ S).inv.mat = permM (Equiv.punitProd S.ι).symm :=
  rfl

@[simp]
lemma rightUnitor_hom_mat (S : GV) :
    (ρ_ S).hom.mat = permM (Equiv.prodPUnit S.ι) :=
  rfl

@[simp]
lemma rightUnitor_inv_mat (S : GV) :
    (ρ_ S).inv.mat = permM (Equiv.prodPUnit S.ι).symm :=
  rfl

instance :
    MonoidalCategory GV :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun S T =>
      hom_ext (Matrix.one_kronecker_one (α := ℚ) (m := S.ι) (n := T.ι)))
    (id_tensorHom := fun S _ _ b => Eq.refl (S ◁ b))
    (tensorHom_id := fun a T => Eq.refl (a ▷ T))
    (tensorHom_comp_tensorHom := fun _ _ _ _ =>
      hom_ext <| Eq.symm <| Matrix.mul_kronecker_mul _ _ _ _)
    (associator_naturality := fun a₁ a₂ a₃ =>
      hom_ext (assoc_nat_mat a₁.mat a₂.mat a₃.mat))
    (leftUnitor_naturality := fun b => hom_ext (lunit_nat_mat b.mat))
    (rightUnitor_naturality := fun b => hom_ext (runit_nat_mat b.mat))
    (pentagon := fun S₁ S₂ S₃ S₄ =>
      hom_ext (pentagon_mat (I₁ := S₁.ι) (I₂ := S₂.ι) (I₃ := S₃.ι) (I₄ := S₄.ι)))
    (triangle := fun S₁ S₂ =>
      hom_ext (triangle_mat (I₁ := S₁.ι) (I₂ := S₂.ι)))

instance :
    MonoidalPreadditive GV where
  whiskerLeft_add a b := hom_ext <| Matrix.kronecker_add _ a.mat b.mat
  add_whiskerRight a b := hom_ext <| Matrix.add_kronecker a.mat b.mat _
  whiskerLeft_zero := hom_ext <| Matrix.kronecker_zero _
  zero_whiskerRight := hom_ext <| Matrix.zero_kronecker _

/-- The dual graded space, degrees negated. -/
def dual (S : GV) : GV :=
  ⟨S.ι, fun x => -S.deg x⟩

/-- The identity pairing `ι × ι → ℚ` as a column. -/
def coevM (J : Type) [DecidableEq J] :
    Matrix (J × J) Unit ℚ :=
  Matrix.of fun x _ => if x.1 = x.2 then 1 else 0

/-- The identity pairing `ι × ι → ℚ` as a row. -/
def evM (J : Type) [DecidableEq J] :
    Matrix Unit (J × J) ℚ :=
  Matrix.of fun _ x => if x.1 = x.2 then 1 else 0

section Zigzag

variable {J : Type}
  [Fintype J] [DecidableEq J]

lemma zig_mat :
    Matrix.kronecker (evM J) (1 : Matrix J J ℚ) *
        permM (Equiv.prodAssoc J J J).symm *
          Matrix.kronecker (1 : Matrix J J ℚ) (coevM J) =
      permM (Equiv.punitProd J).symm * permM (Equiv.prodPUnit J) := by
  rw [permM_mul_permM, mul_permM]
  ext ⟨u, a⟩ ⟨b, u'⟩
  -- only the index `(b, (b, a))` contributes to the sum
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single (b, (b, a)) ?_ ?_).trans ?_
  · rintro ⟨x, y, z⟩ _ off
    simp only [evM, coevM, id, Equiv.prodAssoc_symm_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Matrix.one_apply, Matrix.kroneckerMap_apply]
    by_cases xy : x = y <;> by_cases az : a = z <;> by_cases xb : x = b <;>
      by_cases yz : y = z <;> simp_all
  · simp
  · by_cases same : a = b <;> simp [evM, coevM, permM, Matrix.one_apply, same, eq_comm]

lemma zag_mat :
    Matrix.kronecker (1 : Matrix J J ℚ) (evM J) *
        permM (Equiv.prodAssoc J J J) *
          Matrix.kronecker (coevM J) (1 : Matrix J J ℚ) =
      permM (Equiv.prodPUnit J).symm * permM (Equiv.punitProd J) := by
  rw [permM_mul_permM, mul_permM]
  ext ⟨a, u⟩ ⟨u', b⟩
  -- only the index `((a, a), b)` contributes to the sum
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single ((a, a), b) ?_ ?_).trans ?_
  · rintro ⟨⟨x, y⟩, z⟩ _ off
    simp only [evM, coevM, id, Equiv.prodAssoc_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Matrix.one_apply, Matrix.kroneckerMap_apply]
    by_cases xy : x = y <;> by_cases ax : a = x <;> by_cases yz : y = z <;>
      by_cases zb : z = b <;> simp_all
  · simp
  · by_cases same : a = b <;> simp [evM, coevM, permM, Matrix.one_apply, same, eq_comm]

end Zigzag

instance exactPairingDual (S : GV) :
    ExactPairing S (dual S) where
  coevaluation' := ⟨coevM S.ι, fun x _ nz => by
    have same : x.1 = x.2 := Classical.byContradiction fun off => nz (if_neg off)
    change S.deg x.1 + -S.deg x.2 = 0
    rw [same]
    exact add_neg_cancel _⟩
  evaluation' := ⟨evM S.ι, fun _ x nz => by
    have same : x.1 = x.2 := Classical.byContradiction fun off => nz (if_neg off)
    change 0 = -S.deg x.1 + S.deg x.2
    rw [same]
    exact (neg_add_cancel _).symm⟩
  coevaluation_evaluation' := hom_ext (zig_mat (J := S.ι))
  evaluation_coevaluation' := hom_ext (zag_mat (J := S.ι))

instance (S : GV) :
    HasRightDual S :=
  ⟨dual S⟩

section KronExact

open Matrix

variable {I J K L : Type}
  [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [DecidableEq L]

lemma kron_one_mulVec (A : Matrix J I ℚ) (v : I × L → ℚ) :
    kronecker A (1 : Matrix L L ℚ) *ᵥ v =
      fun x => (A *ᵥ fun i => v (i, x.2)) x.1 := by
  ext ⟨y, z⟩
  simp only [kronecker, kroneckerMap_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma ex_kron_one (A : Matrix J I ℚ) (B : Matrix K J ℚ)
    (ex : Function.Exact A.mulVec B.mulVec) :
    Function.Exact
      (kronecker A (1 : Matrix L L ℚ)).mulVec
      (kronecker B (1 : Matrix L L ℚ)).mulVec := by
  intro w
  rw [kron_one_mulVec]
  constructor
  · intro kill
    -- find a preimage of each slice `w (-, z)` separately
    have slice (z : L) : B *ᵥ (fun y => w (y, z)) = 0 :=
      funext fun x => congrFun kill (x, z)
    choose pre hit using fun z => (ex _).1 (slice z)
    refine ⟨fun x => pre x.2 x.1, ?_⟩
    rw [kron_one_mulVec]
    funext ⟨y, z⟩
    exact congrFun (hit z) y
  · rintro ⟨v, rfl⟩
    funext ⟨x, z⟩
    have dies := congrFun ((ex (A *ᵥ fun y => v (y, z))).2 ⟨_, rfl⟩) x
    rw [kron_one_mulVec]
    exact dies

end KronExact

lemma tensor_distinguished (t : Triangle GV)
    (mem : t ∈ distTriang GV) (S : GV) :
    ∃ d : t.obj₃ ⊗ S ⟶ (t.obj₁ ⊗ S)⟦(1 : ℤ)⟧,
      Triangle.mk (t.mor₁ ▷ S) (t.mor₂ ▷ S) d ∈ distTriang GV := by
  obtain ⟨x₁, x₂, x₃⟩ := mem
  refine ⟨⟨Matrix.kronecker t.mor₃.mat (1 : Matrix S.ι S.ι ℚ), fun x y nz => ?_⟩, ?_⟩
  · have same : x.2 = y.2 := Classical.byContradiction fun off =>
      right_ne_zero_of_mul nz (Matrix.one_apply_ne off)
    have degs := t.mor₃.graded x.1 y.1 (left_ne_zero_of_mul nz)
    change t.obj₁.deg x.1 - 1 = t.obj₃.deg y.1 at degs
    change t.obj₁.deg x.1 + S.deg x.2 - 1 = t.obj₃.deg y.1 + S.deg y.2
    rw [same]
    lia
  · exact ⟨ex_kron_one _ _ x₁, ex_kron_one _ _ x₂, ex_kron_one _ _ x₃⟩

lemma exists_ne_zero_of_iso {S T : GV}
    (φ : S ≅ T) (y : T.ι) :
    ∃ x, φ.hom.mat y x ≠ 0 := by
  by_contra none
  have row (x : S.ι) : φ.hom.mat y x = 0 :=
    Classical.byContradiction fun nz => none ⟨x, nz⟩
  have diag := congrArg (fun ψ : T ⟶ T => ψ.mat y y) φ.inv_hom_id
  simp only [comp_mat, id_mat, Matrix.one_apply_eq, Matrix.mul_apply] at diag
  have bad := diag.symm.trans (Finset.sum_eq_zero fun x _ => by rw [row x, zero_mul])
  exact one_ne_zero bad

/-- The split triangle `A^{≤ 0} → A → A^{≥ 1} → A^{≤ 0}[1]`: the degree `≤ 0` basis
vectors. -/
abbrev truncLE (S : GV) : GV :=
  ⟨{x // S.deg x ≤ 0}, fun x => S.deg x⟩

/-- The degree `≥ 1` basis vectors. -/
abbrev truncGE (S : GV) : GV :=
  ⟨{x // ¬ S.deg x ≤ 0}, fun x => S.deg x⟩

open Matrix in
lemma exists_triangle_zero_one (S : GV) :
    ∃ (a : truncLE S ⟶ S) (b : S ⟶ truncGE S)
      (d : truncGE S ⟶ (truncLE S)⟦(1 : ℤ)⟧),
      Triangle.mk a b d ∈ distTriang GV := by
  -- the inclusion of the low part and the projection to the high part
  let inc : truncLE S ⟶ S :=
    ⟨Matrix.of fun y (x : {x // S.deg x ≤ 0}) => if y = x.1 then 1 else 0,
      fun y x nz => by
        have hit : y = x.1 := Classical.byContradiction fun off =>
          nz (by simp only [Matrix.of_apply]; exact if_neg off)
        exact congrArg S.deg hit⟩
  let proj : S ⟶ truncGE S :=
    ⟨Matrix.of fun (x : {x // ¬ S.deg x ≤ 0}) y => if x.1 = y then 1 else 0,
      fun x y nz => by
        have hit : x.1 = y := Classical.byContradiction fun off =>
          nz (by simp only [Matrix.of_apply]; exact if_neg off)
        exact congrArg S.deg hit⟩
  have inc_apply (v : {x // S.deg x ≤ 0} → ℚ) (y : S.ι) :
      (inc.mat *ᵥ v) y = if low : S.deg y ≤ 0 then v ⟨y, low⟩ else 0 := by
    simp only [Matrix.mulVec, dotProduct, inc, Matrix.of_apply, one_mul, zero_mul, ite_mul]
    split_ifs with low
    · refine Eq.trans
        (Finset.sum_eq_single (⟨y, low⟩ : {x // S.deg x ≤ 0}) ?_ ?_) (if_pos rfl)
      · intro x _ off
        exact if_neg fun hit => off (Subtype.ext hit.symm)
      · exact fun out => (out (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero ?_
      rintro ⟨x, hx⟩ _
      exact if_neg fun hit => low ((congrArg S.deg hit).trans_le hx)
  have proj_apply (v : S.ι → ℚ) (x : {x // ¬ S.deg x ≤ 0}) :
      (proj.mat *ᵥ v) x = v x.1 := by
    simp only [Matrix.mulVec, dotProduct, proj, Matrix.of_apply, one_mul, zero_mul, ite_mul,
      Finset.mem_univ, Finset.sum_ite_eq, if_true]
  refine ⟨inc, proj, 0, ?_, ?_, ?_⟩
  · -- exactness at `S`
    intro v
    change proj.mat *ᵥ v = 0 ↔ v ∈ Set.range (inc.mat *ᵥ ·)
    constructor
    · intro kill
      refine ⟨fun x => v x.1, funext fun y => ?_⟩
      change (inc.mat *ᵥ fun x => v x.1) y = v y
      rw [inc_apply]
      split_ifs with low
      · rfl
      · exact ((proj_apply v ⟨y, low⟩).symm.trans (congrFun kill ⟨y, low⟩)).symm
    · rintro ⟨u, rfl⟩
      funext x
      change (proj.mat *ᵥ (inc.mat *ᵥ u)) x = 0
      rw [proj_apply, inc_apply, dif_neg x.2]
  · -- the projection is surjective
    intro w
    change (0 : Matrix _ _ ℚ) *ᵥ w = 0 ↔ w ∈ Set.range (proj.mat *ᵥ ·)
    constructor
    · intro _
      refine ⟨fun y => if low : S.deg y ≤ 0 then 0 else w ⟨y, low⟩, funext fun x => ?_⟩
      change (proj.mat *ᵥ fun y => if low : S.deg y ≤ 0 then 0 else w ⟨y, low⟩) x = w x
      rw [proj_apply, dif_neg x.2]
    · exact fun _ => Matrix.zero_mulVec _
  · -- the inclusion is injective
    intro v
    change inc.mat *ᵥ v = 0 ↔ v ∈ Set.range ((0 : Matrix _ _ ℚ) *ᵥ ·)
    constructor
    · intro kill
      refine ⟨0, funext fun x => ?_⟩
      have coord := (inc_apply v x.1).symm.trans (congrFun kill x.1)
      rw [dif_pos x.2] at coord
      change ((0 : Matrix (truncLE S).ι (truncGE S).ι ℚ) *ᵥ
        (0 : (truncGE S).ι → ℚ)) x = v x
      rw [Matrix.zero_mulVec]
      exact coord.symm
    · rintro ⟨u, rfl⟩
      change inc.mat *ᵥ ((0 : Matrix _ _ ℚ) *ᵥ u) = 0
      simp only [Matrix.zero_mulVec, Matrix.mulVec_zero]

/-- The standard t-structure of graded vector spaces (the derived category of `Vect_ℚ`):
`X ∈ D^{≤ n}` iff every basis vector has degree `≤ n`, `X ∈ D^{≥ n}` iff every basis vector
has degree `≥ n`. Its heart is `Vect_ℚ` in degree `0` (`unit_mem_heart`). -/
def stdT :
    Triangulated.TStructure GV where
  le n S := ∀ x, S.deg x ≤ n
  ge n S := ∀ x, n ≤ S.deg x
  le_isClosedUnderIsomorphisms _ :=
    ⟨fun φ low y => by
      obtain ⟨x, nz⟩ := exists_ne_zero_of_iso φ y
      exact (φ.hom.graded y x nz).trans_le (low x)⟩
  ge_isClosedUnderIsomorphisms _ :=
    ⟨fun φ high y => by
      obtain ⟨x, nz⟩ := exists_ne_zero_of_iso φ y
      exact (high x).trans_eq (φ.hom.graded y x nz).symm⟩
  le_shift n k m total S low x := by
    have lowx := low x
    change S.deg x - k ≤ m
    lia
  ge_shift n k m total S high x := by
    have highx := high x
    change m ≤ S.deg x - k
    lia
  zero' S T a low high := hom_ext <| Matrix.ext fun y x => by
    by_contra nz
    have degs := a.graded y x nz
    have lowx := low x
    have highy := high y
    lia
  le_zero_le S low x := (low x).trans zero_le_one
  ge_one_le S high x := zero_le_one.trans (high x)
  exists_triangle_zero_one S := by
    obtain ⟨a, b, d, mem⟩ := exists_triangle_zero_one S
    exact ⟨truncLE S, truncGE S, fun x => x.2,
      fun x => by change (1 : ℤ) ≤ S.deg x.1; have := x.2; lia, a, b, d, mem⟩

lemma unit_mem_heart :
    stdT.heart (𝟙_ GV) :=
  ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- `ℚ[2]`, one basis vector in degree `-2`. -/
def shiftTwo : GV :=
  ⟨Unit, fun _ => -2⟩

/-- `T*(X/Y)` on the walking arrow `pt → ΩA¹` (`false = pt`, `true = ΩA¹`):
`T*(pt/ΩA¹) = ℚ[2]`, zero otherwise. -/
def cot : Bool → Bool → GV
  | false, true => shiftTwo
  | _, _ => zeroObj

lemma isZero_cot_self (i : Bool) :
    IsZero (cot i i) := by
  have triv : IsZero zeroObj :=
    @isZero_of_isEmpty zeroObj (inferInstanceAs (IsEmpty Empty))
  cases i
  · exact triv
  · exact triv

/-- The first map of the transitivity triangle. -/
def tr₁ : (i j k : Bool) → cot j k ⟶ cot i k
  | false, false, true => 𝟙 _
  | _, _, _ => 0

/-- The second map of the transitivity triangle. -/
def tr₂ : (i j k : Bool) → cot i k ⟶ cot i j
  | false, true, true => 𝟙 _
  | _, _, _ => 0

lemma isZero_U_zeroObj :
    IsZero (U.obj zeroObj) := by
  refine U.map_isZero ?_
  exact isZero_cot_self false

lemma exTri_zero_id {V W : Q} (triv : IsZero V)
    (p : V ⟶ W) (r : W ⟶ V) :
    ExTri p (𝟙 W) r := by
  have single := ModuleCat.subsingleton_of_isZero triv
  refine ⟨fun w => ⟨fun kill => ⟨0, ?_⟩, fun ⟨v, hit⟩ => ?_⟩,
    fun w => ⟨fun _ => ⟨w, rfl⟩, fun _ => Subsingleton.elim _ _⟩,
    fun v => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩,
      fun _ => by rw [Subsingleton.elim v 0, map_zero]⟩⟩
  · rw [map_zero]
    exact kill.symm
  · rw [← hit, Subsingleton.elim v 0, map_zero]
    rfl

lemma transitivity_distinguished (i j k : Bool)
    (ij : i ≤ j) (jk : j ≤ k) :
    ExTri (U.map (tr₁ i j k)) (U.map (tr₂ i j k))
      (Uh (0 : cot i j ⟶ (cot j k)⟦(1 : ℤ)⟧)) := by
  have contract {V : Q} (q : V ⟶ U.obj zeroObj) (r : U.obj zeroObj ⟶ V) :
      ExTri (𝟙 V) q r :=
    exTri_contractible _ _ isZero_U_zeroObj _ _
  -- the three shapes of triangle that occur
  have allZero (q r : U.obj zeroObj ⟶ U.obj zeroObj) :
      ExTri (U.map (0 : zeroObj ⟶ zeroObj)) q r := by
    have idle : U.map (0 : zeroObj ⟶ zeroObj) = 𝟙 (U.obj zeroObj) :=
      isZero_U_zeroObj.eq_of_src _ _
    rw [idle]
    exact contract q r
  have idFirst (q : U.obj shiftTwo ⟶ U.obj zeroObj) (r : U.obj zeroObj ⟶ U.obj shiftTwo) :
      ExTri (U.map (𝟙 shiftTwo)) q r := by
    rw [U.map_id]
    exact contract q r
  have idSecond (p : U.obj zeroObj ⟶ U.obj shiftTwo) (r : U.obj shiftTwo ⟶ U.obj zeroObj) :
      ExTri p (U.map (𝟙 shiftTwo)) r := by
    rw [U.map_id]
    exact exTri_zero_id isZero_U_zeroObj p r
  cases i <;> cases j <;> cases k
  -- discard the triples that are not increasing
  all_goals try first
    | exact absurd ij (by decide)
    | exact absurd jk (by decide)
  -- `pt, pt, pt`
  · exact allZero _ _
  -- `pt, pt, ΩA¹`
  · exact idFirst _ _
  -- `pt, ΩA¹, ΩA¹`
  · exact idSecond _ _
  -- `ΩA¹, ΩA¹, ΩA¹`
  · exact allZero _ _

end GV

open GV in
/-- Non-degeneracy: `pt → ΩA¹` has perfect cotangent complex `ℚ[2]`, which is not of
Tor-amplitude `≥ -1`, so it is not quasi-smooth. -/
theorem not_isQuasiSmooth_ptOmega :
    ¬ (Nonempty (HasRightDual (cot false true)) ∧
      ∀ M : GV, stdT.heart M → stdT.ge (-1) (cot false true ⊗ M)) := by
  intro hq
  obtain ⟨_, hTor⟩ := hq
  have key := hTor (𝟙_ GV) GV.unit_mem_heart ((), ())
  change (-1 : ℤ) ≤ -2 + 0 at key
  exact absurd key (by norm_num)

open GV in
/-- The cotangent complex of `pt → ΩA¹` is perfect. -/
theorem hasRightDual_cotangent_ptOmega :
    Nonempty (HasRightDual (cot false true)) := by
  have d : HasRightDual GV.shiftTwo := inferInstance
  exact ⟨d⟩

/-- A cotangent-complex formalism on a category `C`: tensor triangulated categories `D X` with
t-structures and pullbacks, and relative cotangent complexes `T*(X/Y)` in `D X` with transitivity
triangles and base change. It is the common shape of the two models below. -/
structure CotangentComplexData.{v₁, u₁, v₂, u₂} (C : Type u₁) [Category.{v₁} C] where
  /-- The category of sheaves on `X`. -/
  D : C → Type u₂
  [category : ∀ X, Category.{v₂} (D X)]
  [preadditive : ∀ X, Preadditive (D X)]
  [hasZeroObject : ∀ X, HasZeroObject (D X)]
  [hasShift : ∀ X, HasShift (D X) ℤ]
  [shiftAdditive : ∀ X (n : ℤ), (shiftFunctor (D X) n).Additive]
  [pretriangulated : ∀ X, Pretriangulated (D X)]
  [monoidal : ∀ X, MonoidalCategory (D X)]
  [monoidalPreadditive : ∀ X, MonoidalPreadditive (D X)]
  /-- Tensoring preserves distinguished triangles. -/
  tensor_distinguished {X : C} (T : Triangle (D X)) (hT : T ∈ distTriang (D X)) (M : D X) :
    ∃ δ : T.obj₃ ⊗ M ⟶ (T.obj₁ ⊗ M)⟦(1 : ℤ)⟧,
      Triangle.mk (T.mor₁ ▷ M) (T.mor₂ ▷ M) δ ∈ distTriang (D X)
  /-- Perfect objects are closed under extensions. -/
  hasRightDual_ext {X : C} (T : Triangle (D X)) (hT : T ∈ distTriang (D X))
    (h₁ : Nonempty (HasRightDual T.obj₁)) (h₃ : Nonempty (HasRightDual T.obj₃)) :
    Nonempty (HasRightDual T.obj₂)
  /-- The t-structure on `D X`. -/
  t (X : C) : Triangulated.TStructure (D X)
  /-- The pullback functor `f^*`. -/
  pull {X Y : C} (f : X ⟶ Y) : D Y ⥤ D X
  /-- Pullback is monoidal. -/
  pullMonoidal {X Y : C} (f : X ⟶ Y) : (pull f).Monoidal
  /-- Pullback along a composite. -/
  pullComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) ≅ pull g ⋙ pull f
  /-- Pullback preserves lower bounds on the Tor-amplitude. -/
  torAmplitudeGE_pull {X Y : C} (f : X ⟶ Y) (n : ℤ) (E : D Y)
    (h : ∀ M : D Y, (t Y).heart M → (t Y).ge n (E ⊗ M)) :
    ∀ M : D X, (t X).heart M → (t X).ge n ((pull f).obj E ⊗ M)
  /-- The relative cotangent complex `T*(X/Y)`. -/
  cotangent {X Y : C} (f : X ⟶ Y) : D X
  /-- Identities have zero cotangent complex. -/
  isZero_cotangent_id (X : C) : IsZero (cotangent (𝟙 X))
  /-- The map `f^* T*(Y/Z) → T*(X/Z)`. -/
  transitivityMor₁ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pull f).obj (cotangent g) ⟶ cotangent (f ≫ g)
  /-- The map `T*(X/Z) → T*(X/Y)`. -/
  transitivityMor₂ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cotangent (f ≫ g) ⟶ cotangent f
  /-- The connecting map `T*(X/Y) → f^* T*(Y/Z)[1]`. -/
  transitivityMor₃ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cotangent f ⟶ ((pull f).obj (cotangent g))⟦(1 : ℤ)⟧
  /-- The transitivity triangle is distinguished. -/
  transitivity_distinguished {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Triangle.mk (transitivityMor₁ f g) (transitivityMor₂ f g) (transitivityMor₃ f g) ∈
      distTriang (D X)
  /-- The squares along which base change is available. -/
  IsCartesian {X Y X' Y' : C} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) : Prop
  /-- These squares commute. -/
  comm_of_isCartesian {X Y X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsCartesian g' f' f g) : g' ≫ f = f' ≫ g
  /-- Base change for the cotangent complex. -/
  baseChange {X Y X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsCartesian g' f' f g) : cotangent f' ≅ (pull g').obj (cotangent f)

attribute [instance] CotangentComplexData.category CotangentComplexData.preadditive
  CotangentComplexData.hasZeroObject CotangentComplexData.hasShift
  CotangentComplexData.shiftAdditive CotangentComplexData.pretriangulated
  CotangentComplexData.monoidal CotangentComplexData.monoidalPreadditive

/-- A morphism is quasi-smooth if its cotangent complex is perfect, of Tor-amplitude `≥ -1`. -/
def CotangentComplexData.IsQuasiSmooth.{v₁, u₁, v₂, u₂} {C : Type u₁} [Category.{v₁} C]
    (K : CotangentComplexData.{v₁, u₁, v₂, u₂} C) {X Y : C} (f : X ⟶ Y) : Prop :=
  Nonempty (HasRightDual (K.cotangent f)) ∧
    ∀ M : K.D X, (K.t X).heart M → (K.t X).ge (-1) (K.cotangent f ⊗ M)

/-- The cotangent-complex formalism of linear affine spaces over `ℚ`, read at the origin:
`C = Vect_ℚ` (`V` as `Spec Sym V^*`), `QCoh(V)` replaced by its fibre at `0` — vector spaces with
the `1`-periodic triangulated structure, `⊗_ℚ`, and the t-structure `(everything, 0)` (the only
one a `1`-periodic category has, so Tor-amplitude conditions are vacuous here) —, `f^* = id`,
`T*(V/W) = (coker f ⊕ ker f)^*`, the transitivity triangle the dual of the snake sequence of
`V → W → U`, and base change along transversal cartesian squares. Perfect objects are the
finite-dimensional spaces; `T*(pt/𝔸¹) = (ℚ^*)` (the conormal of the origin) is non-zero
(`not_isZero_cotangent_point`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §8.1.1 (maps between smooth schemes; `pt → 𝔸¹`). -/
def linearCotangentData : CotangentComplexData.{0, 1, 0, 1} Q where
  D _ := Q
  tensor_distinguished T hT M := ⟨T.mor₃ ▷ M, exTri_whiskerRight hT M⟩
  hasRightDual_ext T hT := fun ⟨d₁⟩ ⟨d₃⟩ => by
    have := finite_of_exactPairing T.obj₁ d₁.rightDual
    have := finite_of_exactPairing T.obj₃ d₃.rightDual
    exact ⟨hasRightDualOfFinite _ (finite_of_ex hT.1)⟩
  t _ := periodicT
  pull _ := 𝟭 Q
  pullMonoidal _ := (inferInstance : Functor.Monoidal (𝟭 Q))
  pullComp _ _ := (Functor.leftUnitor (𝟭 Q)).symm
  torAmplitudeGE_pull _ _ _ h := h
  cotangent f := cotangentQ f
  isZero_cotangent_id := isZero_cotangentQ_id
  transitivityMor₁ f g := dualHom (snake₂ f g)
  transitivityMor₂ f g := dualHom (snake₁ f g)
  transitivityMor₃ f g := dualHom (snake₃ f g)
  transitivity_distinguished f g :=
    ⟨ex_dualHom (ex_snake₁₂ f g), ex_dualHom (ex_snake₃₁ f g), ex_dualHom (ex_snake₂₃ f g)⟩
  IsCartesian g' f' f g := IsTransversalCartesian g' f' f g
  comm_of_isCartesian h := h.1
  baseChange h := cotangentBaseChange h

/-- The cotangent-complex formalism of the walking arrow `pt → ΩA¹ = pt ×^L_{A¹} pt`
(`C = Bool`, `false = pt`, `true = ΩA¹`), with `QCoh` replaced by its fibre at the point:
`ℤ`-graded finite-dimensional `ℚ`-vector spaces, the derived category of `Vect_ℚ`, with its
triangulated structure (triangles with exact long sequence), the tensor product (Kronecker
products, degrees added) and the standard t-structure (heart `Vect_ℚ` in degree `0`).
Every object is perfect (dualizable: the dual has negated degrees). `f^* = id`,
`T*(pt/ΩA¹) = ℚ[2]` (the shifted cotangent complex `T*(ΩA¹)[1] = ℚ[1][1]` of the derived
self-intersection of the origin of `A¹`), `T*` of identities zero; the transitivity triangles
are the contractible ones, and base change is along the (iso) squares with equal corners.
The map `pt → ΩA¹` has perfect `T*` but is not quasi-smooth (`not_isQuasiSmooth_ptOmega`):
`ℚ[2] ⊗ ℚ` sits in degree `-2 < -1`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §8.1.1 (the definition), §2.1.8 (quasi-smooth DG schemes, Tor-amplitude `[-1, 0]`). -/
def gradedCotangentData : CotangentComplexData.{0, 0, 0, 1} Bool where
  D _ := GV
  tensor_distinguished T hT M := GV.tensor_distinguished T hT M
  hasRightDual_ext _ _ _ _ := ⟨inferInstance⟩
  t _ := GV.stdT
  pull _ := 𝟭 GV
  pullMonoidal _ := (inferInstance : Functor.Monoidal (𝟭 GV))
  pullComp _ _ := (Functor.leftUnitor (𝟭 GV)).symm
  torAmplitudeGE_pull _ _ _ h := h
  cotangent {X Y} _ := GV.cot X Y
  isZero_cotangent_id := GV.isZero_cot_self
  transitivityMor₁ {X Y Z} _ _ := GV.tr₁ X Y Z
  transitivityMor₂ {X Y Z} _ _ := GV.tr₂ X Y Z
  transitivityMor₃ _ _ := 0
  transitivity_distinguished {X Y Z} f g :=
    GV.transitivity_distinguished X Y Z (leOfHom f) (leOfHom g)
  IsCartesian {X Y X' Y'} _ _ _ _ := X' = X ∧ Y' = Y
  comm_of_isCartesian _ := Subsingleton.elim _ _
  baseChange h := eqToIso (by obtain ⟨rfl, rfl⟩ := h; rfl)

/-- Non-degeneracy: the heart of the t-structure contains `𝟙 = ℚ` in degree `0`, so the
Tor-amplitude conditions are not vacuous. -/
theorem gradedCotangentData_unit_mem_heart (X : Bool) :
    (gradedCotangentData.t X).heart (𝟙_ (gradedCotangentData.D X)) :=
  GV.unit_mem_heart

/-- Identities (zero cotangent complex) are quasi-smooth in this formalism. -/
theorem isQuasiSmooth_id_bool (X : Bool) : gradedCotangentData.IsQuasiSmooth (𝟙 X) := by
  have noBasis : IsEmpty (GV.cot X X).ι := by
    cases X
    · exact (inferInstance : IsEmpty Empty)
    · exact (inferInstance : IsEmpty Empty)
  have key : Nonempty (HasRightDual (GV.cot X X)) ∧
      ∀ M : GV, GV.stdT.heart M → GV.stdT.ge (-1) (GV.cot X X ⊗ M) := by
    refine ⟨⟨inferInstance⟩, fun M _ x => ?_⟩
    have x' : (GV.cot X X).ι × M.ι := x
    exact (noBasis.false x'.1).elim
  exact key

end Convolution

end RT.Witnesses.AlgebraicGeometry.IndCoh
