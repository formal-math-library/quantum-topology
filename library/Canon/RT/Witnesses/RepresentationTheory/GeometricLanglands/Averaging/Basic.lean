import Canon.RepresentationTheory.GeometricLanglands.Averaging.Basic
import Canon.RepresentationTheory.GeometricLanglands.Averaging.Basic.Sanity
import Mathlib.Algebra.Group.Subgroup.Lattice

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open CategoryTheory.AveragingSanity (G₂ Pt)

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Averaging.Basic

attribute [local instance] AveragingSanity.ptLeft AveragingSanity.typeLeft

/-- The base point `t₀ = 𝒪_pt` of `𝒯`. -/
abbrev t₀ : Pt := ⟨PUnit.unit⟩

/-- The category `Set^{ℤ/2} = Type^{ℤ/2}` of weak invariants. -/
abbrev GSet := MonoidalCategory.WeakInvariants (Discrete G₂) Pt Type

/-- A `ℤ/2`-set `X` as a weak invariant: the functor `t₀ ↦ X`, with `μ_g = (g • -)`. -/
def ofMulAction (X : Type) [MulAction G₂ X] : GSet where
  functor := (Functor.const _).obj X
  linear :=
    { μₗ g _ := (TypeCat.ofHom fun x : X => g.as • x : X ⟶ X)
      δₗ g _ := (TypeCat.ofHom fun x : X => g.as⁻¹ • x : X ⟶ X)
      μₗ_naturality_left {c c'} f _ := by
        obtain ⟨c⟩ := c; obtain ⟨c'⟩ := c'; obtain rfl : c = c' := Discrete.eq_of_hom f; rfl
      μₗ_naturality_right _ _ _ _ := rfl
      μₗ_associativity g h _ := by ext x; exact mul_smul g.as h.as (show X from x)
      μₗ_unitality _ := by ext x; exact (one_smul G₂ (show X from x)).symm
      δₗ_naturality_left {c c'} f _ := by
        obtain ⟨c⟩ := c; obtain ⟨c'⟩ := c'; obtain rfl : c = c' := Discrete.eq_of_hom f; rfl
      δₗ_naturality_right _ _ _ _ := rfl
      δₗ_associativity g h _ := by
        ext x
        change (g.as * h.as)⁻¹ • (show X from x) = h.as⁻¹ • g.as⁻¹ • (show X from x)
        rw [mul_inv_rev, mul_smul]
      δₗ_unitality_inv _ := by
        ext x
        change (show X from x) = (1 : G₂)⁻¹ • (show X from x)
        rw [inv_one, one_smul]
      μₗ_comp_δₗ g _ := by ext x; exact inv_smul_smul g.as (show X from x)
      δₗ_comp_μₗ g _ := by ext x; exact smul_inv_smul g.as (show X from x) }

/-- The action `g • -` of a weak invariant on its underlying set. -/
def act (F : GSet) (g : G₂) (x : F.functor.obj t₀) : F.functor.obj t₀ :=
  (μₗ F.functor (⟨g⟩ : Discrete G₂) t₀ : F.functor.obj t₀ ⟶ F.functor.obj t₀) x

theorem act_mul (F : GSet) (g h : G₂) (x : F.functor.obj t₀) :
    act F (g * h) x = act F g (act F h x) := by
  have e := ConcreteCategory.congr_hom (μₗ_associativity F.functor (⟨g⟩ : Discrete G₂) ⟨h⟩ t₀) x
  rw [show F.functor.map (αₗ (⟨g⟩ : Discrete G₂) ⟨h⟩ t₀).hom = 𝟙 _ from F.functor.map_id _] at e
  exact e

theorem act_one (F : GSet) (x : F.functor.obj t₀) : act F 1 x = x := by
  have e := ConcreteCategory.congr_hom (μₗ_unitality F.functor (C := Discrete G₂) t₀) x
  rw [show F.functor.map (λₗ[Discrete G₂] t₀).hom = 𝟙 _ from F.functor.map_id _] at e
  exact e.symm

theorem hom_act {F F' : GSet} (φ : F ⟶ F') (g : G₂) (x : F.functor.obj t₀) :
    φ.τ.app t₀ (act F g x) = act F' g (φ.τ.app t₀ x) :=
  (ConcreteCategory.congr_hom (φ.comm (⟨g⟩ : Discrete G₂) t₀) x).symm

theorem functor_map_eq_id (F : GSet) {t t' : Pt} (f : t ⟶ t') :
    F.functor.map f = (𝟙 (F.functor.obj t₀) : F.functor.obj t ⟶ F.functor.obj t') := by
  obtain ⟨⟨⟩⟩ := t; obtain ⟨⟨⟩⟩ := t'
  exact (congrArg F.functor.map (Subsingleton.elim f (𝟙 _))).trans (F.functor.map_id _)

/-- An equivariant map of `ℤ/2`-sets as a morphism of weak invariants. -/
def homOfEquivariant {X Y : Type} [MulAction G₂ X] [MulAction G₂ Y] (f : X → Y)
    (hf : ∀ (g : G₂) (x : X), f (g • x) = g • f x) :
    WeakInvariants.Hom (ofMulAction X) (ofMulAction Y) where
  τ := (Functor.const _).map (TypeCat.ofHom f)
  comm g _ := by ext x; exact (hf g.as (show X from x)).symm

/-- The coinduced `ℤ/2`-set `ℤ/2 → X`, `(g • φ)(h) = φ (h * g)`. -/
def Coind (X : Type) : Type := G₂ → X

instance (X : Type) : MulAction G₂ (Coind X) where
  smul g φ := fun h => φ (h * g)
  one_smul φ := funext fun h => congrArg φ (mul_one h)
  mul_smul g g' φ := funext fun h => congrArg φ (mul_assoc h g g').symm

/-- The averaging functor `Av_* : Type → Set^{ℤ/2}`, coinduction `X ↦ (ℤ/2 → X)`. -/
def coind : Type ⥤ GSet where
  obj X := ofMulAction (Coind X)
  map {X Y} f :=
    { τ := (Functor.const _).map
        (TypeCat.ofHom fun φ : Coind X => (fun h => f (φ h) : Coind Y))
      comm _ _ := rfl }

/-- `oblv ⊣ Av_*`: `Hom(oblv F, X) ≃ Hom_{ℤ/2}(F, ℤ/2 → X)`, `f ↦ (y ↦ (h ↦ f (h • y)))`. -/
def adj : WeakInvariants.oblv t₀ ⊣ coind :=
  Adjunction.mkOfHomEquiv
    { homEquiv F X :=
        { toFun f :=
            { τ :=
                { app _ := TypeCat.ofHom fun y : F.functor.obj t₀ =>
                    (fun h => f (act F h y) : Coind X)
                  naturality _ _ u := by rw [functor_map_eq_id F u]; rfl }
              comm g _ := by
                ext y
                funext h
                exact congrArg f (act_mul F h g.as y) }
          invFun φ := TypeCat.ofHom fun y : F.functor.obj t₀ => (φ.τ.app t₀ y : G₂ → X) 1
          left_inv f := by
            ext y
            exact congrArg f (act_one F y)
          right_inv φ := by
            apply WeakInvariants.Hom.ext
            ext ⟨⟨⟩⟩ y
            funext h
            change (φ.τ.app t₀ (act F h y) : G₂ → X) 1 = (φ.τ.app t₀ y : G₂ → X) h
            rw [hom_act φ h y]
            exact congrArg (φ.τ.app t₀ y : G₂ → X) (one_mul h) }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- `(f, g) : (X, ⋆) ⟶ (Y, ⋆)` of `Type × Bℤ/2` acts on `Av_*` by `φ ↦ f ∘ φ (g⁻¹ * -)`. -/
def coindTranslate {X Y : Type} (f : X → Y) (g : G₂) (φ : Coind X) : Coind Y :=
  fun h => f (φ (g⁻¹ * h))

/-- (E.2) for `ℤ/2` acting trivially on `Type`: the functor `Type × Bℤ/2 → Set^{ℤ/2}`,
`X ↦ Av_* X`, the loop `g` acting by left translation. -/
def comparison : Type × SingleObj G₂ ⥤ GSet where
  obj x := ofMulAction (Coind x.1)
  map {x y} f := homOfEquivariant (coindTranslate f.1 (show G₂ from f.2)) fun g φ =>
    funext fun h => congrArg (fun k => f.1 (φ k)) (mul_assoc _ h g)
  map_id x := by
    apply WeakInvariants.Hom.ext
    ext ⟨⟨⟩⟩ φ
    funext h
    change φ ((1 : G₂)⁻¹ * h) = φ h
    rw [inv_one, one_mul]
  map_comp {x y z} f g := by
    apply WeakInvariants.Hom.ext
    ext ⟨⟨⟩⟩ φ
    funext h
    change g.1 (f.1 (φ (((show G₂ from g.2) * (show G₂ from f.2))⁻¹ * h))) =
      g.1 (f.1 (φ ((show G₂ from f.2)⁻¹ * ((show G₂ from g.2)⁻¹ * h))))
    rw [mul_inv_rev, mul_assoc]

/-- The regular `ℤ/2`-set, an object of `Set^{ℤ/2}` (the regular representation). -/
def regularWeakInvariants : WeakInvariants (Discrete G₂) Pt Type := ofMulAction G₂

/-- The automorphism `x ↦ x * σ` (`σ` the generator) of the regular `ℤ/2`-set: a morphism of
weak invariants that is not the identity. -/
def regularSwap : WeakInvariants.Hom regularWeakInvariants regularWeakInvariants :=
  homOfEquivariant (fun x : G₂ => x * Multiplicative.ofAdd 1) fun g x => mul_assoc g x _

/-- Non-degeneracy: `regularSwap` is not the identity of the regular `ℤ/2`-set. -/
theorem regularSwap_ne_id : regularSwap ≠ 𝟙 regularWeakInvariants := by
  intro h
  have e := congrArg (fun φ : regularWeakInvariants ⟶ regularWeakInvariants =>
    φ.τ.app t₀ (show regularWeakInvariants.functor.obj t₀ from (1 : G₂))) h
  change (1 : G₂) * Multiplicative.ofAdd 1 = 1 at e
  exact absurd e (by decide)

/-- Averaging for `ℤ/2` acting trivially on `Type` (trivial module `pt`, `t₀ = 𝒪_pt`):
`Av_* X = (ℤ/2 → X)` (coinduction), right adjoint to the forgetful functor `oblv` from
`ℤ/2`-sets. -/
def averagingG₂ : MonoidalCategory.Averaging (Discrete G₂) Pt Type t₀ where
  av := coind
  adj := adj

section Stabilized

/-- The `N`-fixed points `F ↦ F^N` of a `ℤ/2`-set, `N ≤ ℤ/2` a subgroup. -/
def fixedFunctor (N : Subgroup G₂) : GSet ⥤ Type where
  obj F := {x : F.functor.obj t₀ // ∀ g ∈ N, act F g x = x}
  map {F F'} φ := TypeCat.ofHom fun x : {x : F.functor.obj t₀ // ∀ g ∈ N, act F g x = x} =>
    (⟨φ.τ.app t₀ x.1, fun g hg => by rw [← hom_act, x.2 g hg]⟩ :
      {x : F'.functor.obj t₀ // ∀ g ∈ N, act F' g x = x})

/-- For `N ≤ N'`, the inclusion `F^{N'} → F^N`. -/
def fixedRestrict {N N' : Subgroup G₂} (h : N ≤ N') : fixedFunctor N' ⟶ fixedFunctor N where
  app F := TypeCat.ofHom fun x : {x : F.functor.obj t₀ // ∀ g ∈ N', act F g x = x} =>
    (⟨x.1, fun g hg => x.2 g (h hg)⟩ : {x : F.functor.obj t₀ // ∀ g ∈ N, act F g x = x})

/-- The directed system of subgroups `N^0 = 1 ⊂ N^α = ℤ/2` (`α ≥ 1`). -/
def chain (α : ℕ) : Subgroup G₂ := if α = 0 then ⊥ else ⊤

theorem chain_mono {α α' : ℕ} (h : α ≤ α') : chain α ≤ chain α' := by
  unfold chain
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

theorem chain_pos {α : ℕ} (h : 1 ≤ α) : chain α = ⊤ := by
  unfold chain
  rw [if_neg (by omega)]

/-- For `α ≥ 1`, `F^{ℤ/2} ≅ F^{N^α}` (the two subgroups agree). -/
def fixedTopIso (F : GSet) {α : ℕ} (h : 1 ≤ α) :
    (fixedFunctor ⊤).obj F ≅ (fixedFunctor (chain α)).obj F where
  hom := TypeCat.ofHom fun x => ⟨x.1, fun g _ => x.2 g (Subgroup.mem_top g)⟩
  inv := TypeCat.ofHom fun x => ⟨x.1, fun g _ => x.2 g (by rw [chain_pos h]; trivial)⟩

/-- The stabilized average of the `N^α`-invariants `Φ_α = (-)^{N^α} : Set^{ℤ/2} → Type` along
`N^0 = 1 ⊂ N^1 = N^2 = ⋯ = ℤ/2`: the transitions `F^{N^{α'}} → F^{N^α}` are bijective from
`α = 1` on, and `Φ^Av = (-)^{ℤ/2}` is the stable value (threshold `1`). -/
def stabilizedFixedG₂ : StabilizedAverage (I := ℕ) (E := Type) (𝟭 GSet) where
  av :=
    { obj α := fixedFunctor (chain α.unop)
      map f := fixedRestrict (chain_mono (leOfHom f.unop)) }
  stabilizes _ := ⟨1, fun α f => by
    have hα : chain α.unop = chain 1 := by
      rw [chain_pos le_rfl, chain_pos (leOfHom f.unop)]
    exact ⟨TypeCat.ofHom fun x => ⟨x.1, fun g hg => x.2 g (hα ▸ hg)⟩, rfl, rfl⟩⟩
  isLocalization := ⟨MorphismProperty.isomorphisms GSet, inferInstance⟩
  lift := fixedFunctor ⊤
  threshold _ := 1
  liftIso F _ h := fixedTopIso F h
  liftIso_natural := by intros; rfl
  liftIso_transition := by intros; rfl

/-- Non-degeneracy: the first transition `(ℤ/2)^{ℤ/2} = ∅ → ℤ/2 = (ℤ/2)^1` of the regular
`ℤ/2`-set is not invertible; only from `α = 1` on is the family stable. -/
theorem not_isIso_transition_regular :
    ¬ IsIso ((stabilizedFixedG₂.av.map (homOfLE (Nat.zero_le 1)).op).app
      regularWeakInvariants) := by
  intro h
  let one : regularWeakInvariants.functor.obj t₀ := (1 : G₂)
  have h1 : ∀ g ∈ chain 0, act regularWeakInvariants g one = one := fun g hg => by
    rw [Subgroup.mem_bot.mp hg]
    exact act_one regularWeakInvariants _
  obtain ⟨⟨x, hx⟩, -⟩ := ((isIso_iff_bijective _).mp h).2 ⟨one, h1⟩
  have e : Multiplicative.ofAdd (1 : ZMod 2) * (show G₂ from x) = x :=
    hx (Multiplicative.ofAdd 1) (by rw [chain_pos le_rfl]; exact Subgroup.mem_top _)
  exact absurd (mul_eq_right.mp e) (by decide)

end Stabilized

section CoCategory

/-- The stage `[0, n] = {k ≤ n}` of the exhaustion of `ℕ`, a full subcategory. -/
abbrev Stage (n : ℕ) : Type := {k : ℕ // k ≤ n}

/-- The inclusion `[0, n] ⊂ [0, n']`, fully faithful (as `(j_{U → U'})_*`). -/
def stagePush {n n' : ℕ} (h : n ≤ n') : Stage n ⥤ Stage n' :=
  Monotone.functor (f := fun k => ⟨k.1, k.2.trans h⟩) fun _ _ hk => hk


end CoCategory

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Averaging.Basic
