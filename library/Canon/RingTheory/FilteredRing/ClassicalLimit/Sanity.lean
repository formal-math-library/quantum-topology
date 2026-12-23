import Canon.RingTheory.FilteredRing.ClassicalLimit
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.IsConnected
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.RingTheory.Flat.TorsionFree

universe u v w u₁

open CategoryTheory Limits

namespace CategoryTheory.CategoryFiltration

variable {C : Type u} [Category.{v} C]

/-- The trivial filtration (`Fil C = C`, `O(1) = 𝟭`, `ℏ = 1`, `j^* = j_* = 𝟭`), the
filtration supported at the open point. -/
def trivial (C : Type u) [Category.{v} C] : CategoryFiltration.{u, v, u} C where
  Fil := C
  twist := Equivalence.refl
  hbar := 𝟙 (𝟭 C)
  hbar_twist _ := rfl
  restriction := 𝟭 C
  incl := 𝟭 C
  adj := Adjunction.id
  essImage_incl X := ⟨fun _ => (inferInstance : IsIso (𝟙 X)), fun _ => (𝟭 C).obj_mem_essImage X⟩

/-- Degenerate case: the trivial filtration (`Fil C = C`, `O(1) = 𝟭`, `ℏ = 1`, restriction the
identity, i.e. only the open point) is a filtration, so every category is filtered.
Catalogue: rt-def-filtered-category. -/
theorem nonempty_trivial : Nonempty (CategoryFiltration.{u, v, u} C) :=
  ⟨trivial C⟩

/-- Characterisation (`C ≅ Fil C ⊗ Vect`): every object `Y` of `C` has a filtration, `j_* Y`
(the counit `j^* j_* Y ⟶ Y` is invertible since `j_*` is fully faithful).
Catalogue: rt-def-filtered-category. -/
theorem nonempty_filtrationOn (𝓕 : CategoryFiltration.{u, v, u₁} C) (Y : C) :
    Nonempty (𝓕.FiltrationOn Y) :=
  ⟨⟨𝓕.incl.obj Y, asIso (𝓕.adj.counit.app Y)⟩⟩

/-- Characterisation: objects pushed forward from the open point are `ℏ`-local, `ℏ` acts
invertibly on `j_* Y`.
Catalogue: rt-def-filtered-category. -/
theorem isIso_hbar_app_incl (𝓕 : CategoryFiltration.{u, v, u₁} C) (Y : C) :
    IsIso (𝓕.hbar.app (𝓕.incl.obj Y)) :=
  (𝓕.essImage_incl _).1 (𝓕.incl.obj_mem_essImage Y)

/-- Precomposition with `ℏ_X : X ⟶ X(1)` is bijective on maps into an `ℏ`-local object
`Z` (surjective by naturality of `ℏ`, injective by `ℏ_{X(1)} = ℏ_X(1)`). -/
theorem bijective_hbar_comp (𝓕 : CategoryFiltration.{u, v, u₁} C) (X : 𝓕.Fil) {Z : 𝓕.Fil}
    [IsIso (𝓕.hbar.app Z)] :
    Function.Bijective (fun g : 𝓕.twist.functor.obj X ⟶ Z => 𝓕.hbar.app X ≫ g) := by
  constructor
  · intro g g' h
    have h' := congrArg 𝓕.twist.functor.map (h : 𝓕.hbar.app X ≫ g = 𝓕.hbar.app X ≫ g')
    rw [Functor.map_comp, Functor.map_comp, ← 𝓕.hbar_twist, ← Functor.id_map g,
      ← Functor.id_map g', ← 𝓕.hbar.naturality, ← 𝓕.hbar.naturality] at h'
    exact (cancel_mono _).1 h'
  · intro h
    refine ⟨𝓕.twist.functor.map h ≫ inv (𝓕.hbar.app Z), ?_⟩
    have n : h ≫ 𝓕.hbar.app Z = 𝓕.hbar.app X ≫ 𝓕.twist.functor.map h := 𝓕.hbar.naturality h
    dsimp only
    rw [← Category.assoc, ← n, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Characterisation (`C ≅ Fil C ⊗ QCoh((A¹_ℏ ∖ 0)/𝔾ₘ)`: `j^*` is restriction to the open point
`ℏ ≠ 0`): the restriction `j^*` inverts `ℏ`, `j^* X ≅ j^* (X ⊗ O(1))` via `j^* ℏ_X`.
Catalogue: rt-def-filtered-category. -/
theorem isIso_restriction_map_hbar (𝓕 : CategoryFiltration.{u, v, u₁} C) (X : 𝓕.Fil) :
    IsIso (𝓕.restriction.map (𝓕.hbar.app X)) := by
  refine isIso_of_coyoneda_map_bijective _ fun Y => ?_
  have := 𝓕.isIso_hbar_app_incl Y
  have e : (fun x : 𝓕.restriction.obj (𝓕.twist.functor.obj X) ⟶ Y =>
      𝓕.restriction.map (𝓕.hbar.app X) ≫ x) = (𝓕.adj.homEquiv _ _).symm ∘
        (fun g => 𝓕.hbar.app X ≫ g) ∘ 𝓕.adj.homEquiv _ _ := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, Adjunction.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply]
  rw [e]
  exact (Equiv.bijective _).comp ((bijective_hbar_comp 𝓕 X).comp (Equiv.bijective _))

/-- Degenerate witness: the trivial filtration (`Fil C = C`, `ℏ = 1`, restriction the identity)
of the one-object category; it shows the fields are jointly satisfiable and nothing else.
Catalogue: rt-def-filtered-category. -/
def trivialPUnit : CategoryFiltration.{0, 0, 0} (Discrete PUnit) := trivial _

section vect

variable (k : Type) [Field k]

/-- The shift `n ↦ n + 1` of the poset `ℤ`. -/
def succOrderIso : ℤ ≃o ℤ where
  toEquiv := Equiv.addRight 1
  map_rel_iff' := by simp

/-- The twist `V ↦ V(· + 1)` of `ℤ ⥤ ModuleCat k` (`− ⊗ O(1)`). -/
def vectTwist : (ℤ ⥤ ModuleCat.{0} k) ≌ (ℤ ⥤ ModuleCat.{0} k) :=
  succOrderIso.symm.equivalence.congrLeft

/-- `ℏ : V ⟶ V(· + 1)`, the structure maps `V_n ⟶ V_{n+1}`. -/
def vectHbar : 𝟭 (ℤ ⥤ ModuleCat.{0} k) ⟶ (vectTwist k).functor where
  app V :=
    { app n := V.map (homOfLE (show n ≤ n + 1 by omega))
      naturality m n f := by
        change V.map f ≫ V.map _ = V.map _ ≫ V.map _
        rw [← V.map_comp, ← V.map_comp]
        rfl }
  naturality V W α := NatTrans.ext (funext fun _ => (α.naturality _).symm)

/-- If every `V_n ⟶ V_{n+1}` is invertible, so is every `V_m ⟶ V_n`. -/
theorem isIso_map_of_succ {D : Type*} [Category* D] (V : ℤ ⥤ D)
    (h : ∀ n : ℤ, IsIso (V.map (homOfLE (show n ≤ n + 1 by omega)))) {m n : ℤ} (f : m ⟶ n) :
    IsIso (V.map f) := by
  obtain ⟨⟨hmn⟩⟩ := f
  induction n, hmn using Int.leInduction with
  | base => exact (show V.map (𝟙 m) = _ from rfl) ▸ (V.map_id m).symm ▸ inferInstance
  | succ n hmn ih =>
    have e : V.map (homOfLE (show m ≤ n + 1 by omega)) =
        V.map (homOfLE hmn) ≫ V.map (homOfLE (show n ≤ n + 1 by omega)) := by
      rw [← V.map_comp]; rfl
    have := ih
    have := h n
    exact e ▸ inferInstance

/-- A functor `ℤ ⥤ D` all of whose transition maps are invertible is constant. -/
noncomputable def isoConstOfIsIso {D : Type*} [Category* D] (V : ℤ ⥤ D)
    (h : ∀ n : ℤ, IsIso (V.map (homOfLE (show n ≤ n + 1 by omega)))) :
    V ≅ (Functor.const ℤ).obj (V.obj 0) :=
  haveI : ∀ {m n : ℤ} (f : m ⟶ n), IsIso (V.map f) := isIso_map_of_succ V h
  NatIso.ofComponents
    (fun n => asIso (V.map (homOfLE (le_max_left n 0))) ≪≫
      (asIso (V.map (homOfLE (le_max_right n 0)))).symm)
    (fun {m n} f => by
      have e : V.map (homOfLE (le_max_right n 0)) = V.map (homOfLE (le_max_right m 0)) ≫
          V.map (homOfLE (max_le_max (leOfHom f) le_rfl)) := by
        rw [← V.map_comp]; rfl
      simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Functor.const_obj_obj,
        Functor.const_obj_map, Category.comp_id, e, IsIso.inv_comp, ← Category.assoc]
      refine congrArg (· ≫ inv (V.map (homOfLE (le_max_right m 0)))) ?_
      rw [IsIso.comp_inv_eq, ← V.map_comp, ← V.map_comp]
      rfl)

/-- `ℤ` is connected (it is filtered). -/
instance isConnected_int : IsConnected ℤ := IsFiltered.isConnected ℤ

/-- Model: `Vect` is canonically filtered (Raskin, *W-algebras and Whittaker categories*,
Example A.3.3): `Fil Vect = ℤ ⥤ ModuleCat k` (sequences `V_n → V_{n+1}`),
twist the shift, `ℏ` the structure maps, restriction `colim` with right adjoint `const`, whose
essential image is the sequences with invertible structure maps.
Catalogue: rt-def-filtered-category. -/
noncomputable def vectFiltration : CategoryFiltration.{1, 0, 1} (ModuleCat.{0} k) where
  Fil := ℤ ⥤ ModuleCat.{0} k
  twist := vectTwist k
  hbar := vectHbar k
  hbar_twist _ := NatTrans.ext (funext fun _ => rfl)
  restriction := colim
  incl := Functor.const ℤ
  adj := colimConstAdj
  essImage_incl V := by
    constructor
    · rintro ⟨W, ⟨e⟩⟩
      rw [← NatTrans.isIso_app_iff_of_iso (vectHbar k) e]
      have : ∀ n : ℤ, IsIso (((vectHbar k).app ((Functor.const ℤ).obj W)).app n) := fun n =>
        (show IsIso (𝟙 W) from inferInstance)
      exact NatIso.isIso_of_isIso_app _
    · intro h
      exact ⟨V.obj 0, ⟨(isoConstOfIsIso V fun n =>
        (inferInstance : IsIso (((vectHbar k).app V).app n))).symm⟩⟩

/-- The functor `n ↦ F n` of a monotone `ℤ`-family of submodules, with inclusions. -/
noncomputable def ofSubmodules {M : Type} [AddCommGroup M] [Module k M] (F : ℤ → Submodule k M)
    (hF : Monotone F) : ℤ ⥤ ModuleCat.{0} k where
  obj n := ModuleCat.of k ↥(F n)
  map {a b} f := ModuleCat.ofHom (Submodule.inclusion (hF (leOfHom f)) : F a →ₗ[k] F b)

/-- The Rees object of the one-step filtration of `k` jumping at `1`. -/
noncomputable def reesStep : ℤ ⥤ ModuleCat.{0} k :=
  ofSubmodules k (M := k) (fun n => if 1 ≤ n then ⊤ else ⊥) fun a b hab => by
    dsimp only
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h1.trans hab) h2, bot_le, le_rfl]

/-- Nondegeneracy: `ℏ` is not invertible on the Rees object of the filtration of `k` jumping at
`1` (`V_0 = 0 ⟶ V_1 = k`).
Catalogue: rt-def-filtered-category. -/
theorem not_isIso_hbar : ¬ IsIso ((vectFiltration k).hbar.app (reesStep k)) := by
  intro h
  have h' : IsIso ((vectHbar k).app (reesStep k)) := h
  have h0 : IsIso ((reesStep k).map (homOfLE (show (0 : ℤ) ≤ 0 + 1 by omega))) :=
    NatIso.isIso_app_of_isIso ((vectHbar k).app (reesStep k)) 0
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso
    ((reesStep k).map (homOfLE (show (0 : ℤ) ≤ 0 + 1 by omega)))).2
    (⟨1, by simp⟩ : ↥(if (1 : ℤ) ≤ 0 + 1 then ⊤ else ⊥ : Submodule k k))
  have hx1 : x.1 = 1 := congrArg Subtype.val hx
  have hx0 : x.1 = 0 := by simpa using x.2
  exact one_ne_zero (hx1.symm.trans hx0)

end vect

end CategoryTheory.CategoryFiltration

namespace CategoryTheory.ObjectFiltration

variable {C : Type u} [Category.{v} C] {X : C}

/-- Characterisation (discrete index `Λ = ℤ`): `F_{<n} X = F_{n-1} X`.
Catalogue: rt-def-filtration-object-indexed-coweight-lattice. -/
theorem F_lt_int (𝓕 : ObjectFiltration ℤ X) (n : ℤ) : 𝓕.F_lt n = 𝓕.F (n - 1) :=
  le_antisymm (𝓕.F_lt_le _ n fun _ hi => 𝓕.mono (by omega)) (𝓕.le_F_lt (by omega))

/-- Degenerate case: a constant `ℤ`-filtration (`F_n X` independent of `n`, e.g. `0` or `X`) has
zero associated graded, `gr_n X = F_n X / F_{n-1} X = 0`.
Catalogue: rt-def-filtration-object-indexed-coweight-lattice. -/
theorem isZero_gr_of_const [Abelian C] (𝓕 : ObjectFiltration ℤ X) (h : ∀ i j, 𝓕.F i = 𝓕.F j)
    (n : ℤ) : IsZero (𝓕.gr n) := by
  have e : 𝓕.F_lt n = 𝓕.F n := by rw [F_lt_int, h]
  have : IsIso (Subobject.ofLE (𝓕.F_lt n) (𝓕.F n) (𝓕.F_lt_le _ n fun _ hi => 𝓕.mono hi.le)) :=
    ⟨⟨Subobject.ofLE _ _ e.ge, by simp, by simp⟩⟩
  exact isZero_cokernel_of_epi _

/-- The `ℤ`-filtration of a monotone family of subobjects, with `F_{<n} = F_{n-1}`. -/
def ofInt (F : ℤ → Subobject X) (hF : Monotone F) : ObjectFiltration ℤ X where
  F := F
  F_lt n := F (n - 1)
  mono := hF
  le_F_lt h := hF (by omega)
  F_lt_le _ j h := h (j - 1) (by omega)

/-- The flag `0 ⊂ ℚ e₀ ⊂ ℚ²`, indexed by `ℤ` with jumps at `0` and `1`. -/
def flagQ2 (n : ℤ) : Submodule ℚ (Fin 2 → ℚ) :=
  if n < 0 then ⊥ else if n = 0 then ℚ ∙ Pi.single 0 1 else ⊤

theorem flagQ2_mono : Monotone flagQ2 := by
  intro a b hab
  unfold flagQ2
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- Model: a `Λ`-filtration for `Λ = ℤ` (the coweight lattice of `𝔾ₘ`, its standard order) of
`ℚ²` in `ModuleCat ℚ`: the complete flag `F_n = 0` (`n < 0`), `ℚ e₀` (`n = 0`), `ℚ²` (`n ≥ 1`),
with `gr_0 = gr_1 = ℚ`.
Catalogue: rt-def-filtration-object-indexed-coweight-lattice. -/
noncomputable def flagModel : ObjectFiltration ℤ (ModuleCat.of ℚ (Fin 2 → ℚ)) :=
  ofInt (fun n => (ModuleCat.subobjectModule _).symm (flagQ2 n))
    fun _ _ h => (ModuleCat.subobjectModule _).symm.monotone (flagQ2_mono h)

end CategoryTheory.ObjectFiltration

namespace RealFilteredFDVect

variable {k : Type} [Field k]

/-- `ℚ` with the one-step filtration jumping at `c` (`F_a = ℚ` iff `c ≤ a`). -/
noncomputable abbrev step (c : ℝ) : RealFilteredFDVect.{0, 0} ℚ where
  carrier := ℚ
  F a := if c ≤ a then ⊤ else ⊥
  mono a b hab := by
    dsimp only
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h1.trans hab) h2, bot_le, le_rfl]
  exhaustive := ⟨c, if_pos le_rfl⟩
  separated := ⟨c - 1, if_neg (show ¬ c ≤ c - 1 by intro h; linarith)⟩

/-- `1 ∈ F_0` of the step at `0`. -/
theorem one_mem_step_zero : (1 : ℚ) ∈ (step 0).F 0 := by
  change (1 : ℚ) ∈ (if (0 : ℝ) ≤ 0 then ⊤ else ⊥ : Submodule ℚ ℚ)
  rw [if_pos le_rfl]
  exact Submodule.mem_top

/-- The identity of `ℚ`, from the step at `1` to the step at `0` (`F_a` of the step at `1`
lies in `F_a` of the step at `0`). -/
noncomputable def stepId : step 1 ⟶ step 0 where
  hom := LinearMap.id
  map_mem {a x} hx := by
    change x ∈ (if (1 : ℝ) ≤ a then ⊤ else ⊥ : Submodule ℚ ℚ) at hx
    change x ∈ (if (0 : ℝ) ≤ a then ⊤ else ⊥ : Submodule ℚ ℚ)
    split_ifs at hx ⊢ <;> first | trivial | exact hx | (exfalso; linarith)

/-- Characterisation (the category is quasi-abelian, not abelian; the source's ⸢abelian⸣ is
inexact): the identity of `ℚ` from the step at `1` to the step at `0` is a monomorphism and an
epimorphism but not an isomorphism.
Catalogue: rt-con-category-filtered-vector-spaces. -/
theorem mono_epi_not_isIso_stepId : Mono stepId ∧ Epi stepId ∧ ¬ IsIso stepId := by
  refine ⟨⟨fun g h e => Hom.ext ?_⟩, ⟨fun g h e => Hom.ext ?_⟩, fun hi => ?_⟩
  · have e' := congrArg Hom.hom e
    change LinearMap.id ∘ₗ g.hom = LinearMap.id ∘ₗ h.hom at e'
    simpa using e'
  · have e' := congrArg Hom.hom e
    change g.hom ∘ₗ LinearMap.id = h.hom ∘ₗ LinearMap.id at e'
    simpa using e'
  · obtain ⟨i, hi1, -⟩ := hi.out
    have e' := congrArg Hom.hom hi1
    change i.hom ∘ₗ LinearMap.id = LinearMap.id at e'
    have hi1' : i.hom (1 : ℚ) = (1 : ℚ) := LinearMap.congr_fun e' (1 : ℚ)
    have h1 := i.map_mem one_mem_step_zero
    change i.hom (1 : ℚ) ∈ (if (1 : ℝ) ≤ 0 then ⊤ else ⊥ : Submodule ℚ ℚ) at h1
    rw [if_neg (by norm_num)] at h1
    exact (one_ne_zero : (1 : ℚ) ≠ 0) (hi1'.symm.trans ((Submodule.mem_bot ℚ).1 h1))

/-- Non-instance (filtrations are increasing and morphisms preserve them): every morphism from the
step at `0` to the step at `1` has zero underlying map, since `1 ∈ F_0` of the source must land
in `F_0 = 0` of the target.
Catalogue: rt-con-category-filtered-vector-spaces. -/
theorem hom_step_zero_one (g : step 0 ⟶ step 1) : g.hom = 0 := by
  have h1 := g.map_mem one_mem_step_zero
  change g.hom (1 : ℚ) ∈ (if (1 : ℝ) ≤ 0 then ⊤ else ⊥ : Submodule ℚ ℚ) at h1
  rw [if_neg (by norm_num)] at h1
  exact LinearMap.ext_ring (R := ℚ)
    (((Submodule.mem_bot ℚ).1 h1).trans (LinearMap.zero_apply (1 : ℚ)).symm)

/-- Characterisation (increasing and exhaustive): `F_s V = V` for every `s` beyond some `r`.
Catalogue: rt-con-category-filtered-vector-spaces. -/
theorem exists_forall_ge_eq_top (V : RealFilteredFDVect.{0, v} k) :
    ∃ r, ∀ s, r ≤ s → V.F s = ⊤ := by
  obtain ⟨r, hr⟩ := V.exhaustive
  exact ⟨r, fun s hs => top_le_iff.1 (hr ▸ V.mono hs)⟩

/-- Characterisation (increasing and separated): `F_s V = 0` for every `s` below some `r`.
Catalogue: rt-con-category-filtered-vector-spaces. -/
theorem exists_forall_le_eq_bot (V : RealFilteredFDVect.{0, v} k) :
    ∃ r, ∀ s, s ≤ r → V.F s = ⊥ := by
  obtain ⟨r, hr⟩ := V.separated
  exact ⟨r, fun s hs => le_bot_iff.1 (hr ▸ V.mono hs)⟩

/-- A finite-dimensional space with the trivial filtration, jumping only at `0`
(`F_r V = 0` for `r < 0`, `F_r V = V` for `r ≥ 0`, so `gr_r V = 0` for `r ≠ 0`). -/
noncomputable abbrev trivialFiltration (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : RealFilteredFDVect.{0, 0} k where
  carrier := V
  F r := if 0 ≤ r then ⊤ else ⊥
  mono a b hab := by
    dsimp only
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h1.trans hab) h2, bot_le, le_rfl]
  exhaustive := ⟨0, if_pos le_rfl⟩
  separated := ⟨-1, if_neg (by norm_num)⟩

/-- Degenerate case (the trivial filtration jumping only at `0`, e.g. the unit `k`): between
trivially filtered spaces every linear map is a morphism, in exactly one way.
Catalogue: rt-con-category-filtered-vector-spaces. -/
theorem bijective_hom_trivial (V W : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] :
    Function.Bijective (fun f : trivialFiltration (k := k) V ⟶ trivialFiltration W => f.hom) := by
  refine ⟨fun f g h => Hom.ext h, fun f => ⟨⟨f, fun {r x} hx => ?_⟩, rfl⟩⟩
  change x ∈ (if 0 ≤ r then ⊤ else ⊥ : Submodule k V) at hx
  change f x ∈ (if 0 ≤ r then ⊤ else ⊥ : Submodule k W)
  split_ifs at hx ⊢
  · exact Submodule.mem_top
  · obtain rfl : x = 0 := (Submodule.mem_bot k).1 hx
    exact (Submodule.mem_bot k).2 (map_zero (f : V →ₗ[k] W))

/-- Degenerate witness: the unit `ℚ`, trivially filtered (jump at `0`).
Catalogue: rt-con-category-filtered-vector-spaces. -/
noncomputable def trivialRat : RealFilteredFDVect.{0, 0} ℚ := trivialFiltration ℚ

/-- Model: `ℚ²` with the two-step `ℝ`-filtration `F_a = 0` (`a < 0`), `ℚ e₀` (`0 ≤ a < 1`),
`ℚ²` (`1 ≤ a`), an object of `Fil_ℝ(Vect^fd)` with jumps at `0` and `1`.
Catalogue: rt-con-category-filtered-vector-spaces. -/
noncomputable def flag : RealFilteredFDVect.{0, 0} ℚ where
  carrier := Fin 2 → ℚ
  F a := if a < 0 then ⊥ else if a < 1 then ℚ ∙ Pi.single 0 1 else ⊤
  mono a b hab := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  exhaustive := ⟨1, by norm_num⟩
  separated := ⟨-1, by norm_num⟩

/-- Model: the inclusion of the filtered line `ℚ` (jump at `0`) onto the first flag
step `ℚ e₀ ⊆ ℚ²` of `flag`, `1 ↦ e₀`: a non-zero filtration-preserving linear map,
a morphism of `Fil_ℝ(Vect^fd)` (`F_a` of the line is `0` for `a < 0` and `ℚ` for
`a ≥ 0`; `e₀ ∈ F_a flag` for every `a ≥ 0`).
Catalogue: rt-con-category-filtered-vector-spaces. -/
noncomputable def flagInclusion : Hom (step 0) flag where
  hom := LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) (Pi.single 0 1)
  map_mem {a x} hx := by
    change x ∈ (if (0 : ℝ) ≤ a then ⊤ else ⊥ : Submodule ℚ ℚ) at hx
    change x • (Pi.single 0 1 : Fin 2 → ℚ) ∈
      (if a < 0 then ⊥ else if a < 1 then ℚ ∙ Pi.single 0 1 else ⊤ : Submodule ℚ (Fin 2 → ℚ))
    split_ifs at hx ⊢ <;>
      first
      | exact Submodule.mem_top
      | exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      | (exfalso; linarith)
      | (obtain rfl : x = 0 := (Submodule.mem_bot ℚ).1 hx
         rw [zero_smul]; exact Submodule.zero_mem _)

/-- `flagInclusion` is not the zero morphism (`1 ↦ e₀ ≠ 0`). -/
theorem flagInclusion_hom_ne_zero : flagInclusion.hom ≠ 0 := by
  intro h
  have h1 := congrFun (LinearMap.congr_fun h (1 : ℚ)) 0
  change (1 : ℚ) • (Pi.single 0 1 : Fin 2 → ℚ) 0 = 0 at h1
  simp at h1

end RealFilteredFDVect

namespace UniversalEnvelopingAlgebra

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] {M : Type w}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Characterisation: `M_0 = F_0 U(L) · v = R v` (for `V(g)`: `V(g)_0 = ℂ|0⟩`).
Catalogue: rt-con-pbw-filtration-2. -/
theorem cyclicFiltration_zero (v : M) : cyclicFiltration R L v 0 = R ∙ v := by
  rw [cyclicFiltration, standardFiltration, pow_zero, Submodule.one_eq_span, Submodule.map_span,
    Set.image_singleton]
  simp

/-- Characterisation: `x · v ∈ M_1` for `x ∈ L` (the PBW monomials of length `1`).
Catalogue: rt-con-pbw-filtration-2. -/
theorem lie_mem_cyclicFiltration_one (x : L) (v : M) : ⁅x, v⁆ ∈ cyclicFiltration R L v 1 := by
  refine ⟨ι R x, ?_, ?_⟩
  · rw [standardFiltration, pow_one]
    exact Submodule.mem_sup_right (LinearMap.mem_range_self _ x)
  · simp

end UniversalEnvelopingAlgebra

open Polynomial

namespace Module.End

/-- Agreement: the operators of order `0` are exactly the `A`-linear endomorphisms
`End_A(A) = Module.End.selfLinearSubalgebra R A` (multiplications by elements of `A`).
Catalogue: rt-def-order-filtration-differential-operators. -/
theorem orderFiltration_zero (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    orderFiltration R A 0 = Subalgebra.toSubmodule (selfLinearSubalgebra R A) := by
  ext T
  simp only [orderFiltration, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, sub_eq_zero, Subalgebra.mem_toSubmodule]
  constructor
  · intro h
    show ∀ a b : A, T (a * b) = a * T b
    intro a b
    simpa [Module.End.mul_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply'] using
      LinearMap.congr_fun (h a) b
  · intro h a
    refine LinearMap.ext fun b => ?_
    simpa [Module.End.mul_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply'] using h a b

variable (R : Type u) [CommRing R]

/-- `d/dX` is a differential operator of order `≤ 1` on `R[X]`.
Catalogue: rt-def-order-filtration-differential-operators. -/
theorem derivative_mem_orderFiltration_one :
    (derivative : R[X] →ₗ[R] R[X]) ∈ orderFiltration R R[X] 1 := by
  simp only [orderFiltration, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker]
  intro a b
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    Module.End.mul_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', derivative_mul,
    LinearMap.zero_apply]
  ring

/-- Non-instance: `d/dX` is not of order `0` on `R[X]` (`[d/dX, X] = 1 ≠ 0`).
Catalogue: rt-def-order-filtration-differential-operators. -/
theorem derivative_not_mem_orderFiltration_zero [Nontrivial R] :
    (derivative : R[X] →ₗ[R] R[X]) ∉ orderFiltration R R[X] 0 := by
  simp only [orderFiltration, Submodule.mem_iInf, LinearMap.mem_ker, not_forall]
  refine ⟨X, fun h => ?_⟩
  have := LinearMap.congr_fun h 1
  simp [Module.End.mul_apply, Algebra.coe_lmul_eq_mul] at this

end Module.End

namespace ClassicalLimit

variable {k : Type u} [Field k]

/-- Characterisation (formula (79), independence of lifts): for `A` flat over `k[ħ]`, if
`ab - ba = ħ c` then `{a mod ħ, b mod ħ} = c mod ħ`.
Catalogue: rt-con-poisson-bracket-classical-limit-deformation-quantization. -/
theorem poissonBracket_mk {A : Type v} [Ring A] [Algebra k[X] A] [Module.Flat k[X] A]
    (hcomm : ∀ a b : A, ∃ c : A, a * b - b * a = (X : k[X]) • c) (a b c : A)
    (h : a * b - b * a = (X : k[X]) • c) :
    poissonBracket k hcomm (RingCon.mk' _ a) (RingCon.mk' _ b) = RingCon.mk' _ c := by
  have hreg : IsSMulRegular A (X : k[X]) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors X_mem_nonzeroDivisors
  have key : ∀ x y : A, RingCon.mk' (hbarIdeal k A).ringCon x = RingCon.mk' _ y ↔
      ∃ z : A, x - y = (X : k[X]) • z := fun x y =>
    (RingCon.eq _).trans (by rw [TwoSidedIdeal.rel_iff, hbarIdeal, TwoSidedIdeal.mem_mk']; rfl)
  have main : ∀ a' b' c' : A, a' * b' - b' * a' = (X : k[X]) • c' →
      RingCon.mk' (hbarIdeal k A).ringCon a' = RingCon.mk' _ a →
      RingCon.mk' (hbarIdeal k A).ringCon b' = RingCon.mk' _ b →
      RingCon.mk' (hbarIdeal k A).ringCon c' = RingCon.mk' _ c := by
    intro a' b' c' hc ha hb
    obtain ⟨d, hd⟩ := (key a' a).1 ha
    obtain ⟨e, he⟩ := (key b' b).1 hb
    obtain ⟨p, hp⟩ := hcomm a e
    obtain ⟨q, hq⟩ := hcomm d b
    refine (key c' c).2 ⟨p + q + (d * e - e * d), hreg ?_⟩
    show (X : k[X]) • (c' - c) = (X : k[X]) • ((X : k[X]) • (p + q + (d * e - e * d)))
    rw [sub_eq_iff_eq_add] at hd he
    rw [smul_sub, ← hc, ← h, hd, he]
    simp only [smul_add]
    rw [← hp, ← hq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    abel
  exact main _ _ _ (hcomm _ _).choose_spec (RingCon.mk'_surjective _ (RingCon.mk' _ a)).choose_spec
    (RingCon.mk'_surjective _ (RingCon.mk' _ b)).choose_spec

/-- Degenerate case: for the commutative (classical) family `A = k[ħ]` over itself the bracket on
`A₀ = k` vanishes.
Catalogue: rt-con-poisson-bracket-classical-limit-deformation-quantization. -/
theorem poissonBracket_self_eq_zero
    (hcomm : ∀ a b : k[X], ∃ c : k[X], a * b - b * a = (X : k[X]) • c)
    (z₁ z₂ : ClassicalLimit k k[X]) : poissonBracket k hcomm z₁ z₂ = 0 := by
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := (hbarIdeal k k[X]).ringCon) z₁
  obtain ⟨b, rfl⟩ := RingCon.mk'_surjective (c := (hbarIdeal k k[X]).ringCon) z₂
  rw [poissonBracket_mk hcomm a b 0 (by rw [mul_comm, sub_self, smul_zero]), map_zero]

end ClassicalLimit

namespace GradedOmegaModule

variable {k : Type u} [Field k] {Ω : Type v} [Ring Ω] [Algebra k Ω] {𝒜 : ℤ → Submodule k Ω}
  [GradedAlgebra 𝒜] {L : Type w} [AddCommGroup L] [Module k L] {ℒ : ℤ → Submodule k L}
  [DirectSum.Decomposition ℒ] {bracket : L →ₗ[k] L →ₗ[k] L} {ρ : L →ₗ[k] Module.End k Ω}
  {M : Type u₁} [AddCommGroup M] [Module k M] {ℳ : ℤ → Submodule k M}
  [DirectSum.Decomposition ℳ]

/-- Characterisation (sign convention): an even element `x` (`Lie_α`, degree `0`) acts by the
commutator, `[x, a] = x a` on `M`, for `a` of any degree.
Catalogue: rt-def-graded-module. -/
theorem commutator_of_degree_zero (N : GradedOmegaModule k 𝒜 ℒ bracket ρ M ℳ) {j : ℤ} {x : L}
    {a : Ω} (hx : x ∈ ℒ 0) (ha : a ∈ 𝒜 j) :
    N.act x * N.smulΩ a - N.smulΩ a * N.act x = N.smulΩ (ρ x a) := by
  rw [N.act_smulΩ hx ha, zero_mul, Int.natAbs_zero, pow_zero, one_smul, add_sub_cancel_right]

/-- Characterisation (sign convention): an odd `x` (`i_α`, degree `-1`) and an odd `a` (degree `1`)
act by the anticommutator, `x a + a x = (x a)`.
Catalogue: rt-def-graded-module. -/
theorem anticommutator_of_odd (N : GradedOmegaModule k 𝒜 ℒ bracket ρ M ℳ) {x : L} {a : Ω}
    (hx : x ∈ ℒ (-1)) (ha : a ∈ 𝒜 1) :
    N.act x * N.smulΩ a + N.smulΩ a * N.act x = N.smulΩ (ρ x a) := by
  rw [N.act_smulΩ hx ha]
  simp

/-- Characterisation: two odd elements of `𝔤` (degree `-1`) bracket to their anticommutator.
Catalogue: rt-def-graded-module. -/
theorem act_bracket_of_odd (N : GradedOmegaModule k 𝒜 ℒ bracket ρ M ℳ) {x y : L}
    (hx : x ∈ ℒ (-1)) (hy : y ∈ ℒ (-1)) :
    N.act (bracket x y) = N.act x * N.act y + N.act y * N.act x := by
  rw [N.act_bracket hx hy]
  simp

/-- Characterisation (the source's `Ω_g` as a module over itself): `Ω` with left multiplication
is a graded `(Ω, 𝔤)`-module as soon as `ρ` is graded, respects the super bracket and acts by
super-derivations, `x (a b) = (x a) b + (-1)^{|x||a|} a (x b)`.
Catalogue: rt-def-graded-module. -/
theorem nonempty_self
    (hmem : ∀ {i j : ℤ} {x : L} {a : Ω}, x ∈ ℒ i → a ∈ 𝒜 j → ρ x a ∈ 𝒜 (i + j))
    (hbr : ∀ {i j : ℤ} {x y : L}, x ∈ ℒ i → y ∈ ℒ j →
      ρ (bracket x y) = ρ x * ρ y - (-1 : k) ^ (i * j).natAbs • (ρ y * ρ x))
    (hder : ∀ {i j : ℤ} {x : L} {a : Ω} (b : Ω), x ∈ ℒ i → a ∈ 𝒜 j →
      ρ x (a * b) = ρ x a * b + (-1 : k) ^ (i * j).natAbs • (a * ρ x b)) :
    Nonempty (GradedOmegaModule k 𝒜 ℒ bracket ρ Ω 𝒜) :=
  ⟨{ act := ρ
     smulΩ := Algebra.lmul k Ω
     act_mem := hmem
     smulΩ_mem := fun ha hm => SetLike.mul_mem_graded ha hm
     act_bracket := hbr
     act_smulΩ := fun hx ha => LinearMap.ext fun b => by simp [hder b hx ha] }⟩

/-- Degenerate case (`𝔤 = 0`): every graded action of `Ω` on `M` is a graded `(Ω, 0)`-module in
exactly one way (`𝔤` acts by `0`).
Catalogue: rt-def-graded-module. -/
theorem existsUnique_of_subsingleton [Subsingleton L] (s : Ω →ₐ[k] Module.End k M)
    (hs : ∀ {i j : ℤ} {a : Ω} {m : M}, a ∈ 𝒜 i → m ∈ ℳ j → s a m ∈ ℳ (i + j)) :
    ∃! N : GradedOmegaModule k 𝒜 ℒ bracket ρ M ℳ, N.smulΩ = s := by
  refine ⟨
    { smulΩ := s
      smulΩ_mem := hs
      act := 0
      act_mem := fun _ _ => by simp
      act_bracket := fun _ _ => by simp
      act_smulΩ := fun {_ _ x _} _ _ => by rw [Subsingleton.elim x 0]; simp }, rfl, ?_⟩
  rintro ⟨s', _, act', _, _, _⟩ rfl
  have : act' = 0 := LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  subst this
  rfl

end GradedOmegaModule

namespace GradedOmegaModule

/-- The zero space `𝔤 = 0` with its (zero) grading. -/
instance decompositionBotUnit (k : Type u) [Field k] :
    DirectSum.Decomposition (fun _ : ℤ => (⊥ : Submodule k Unit)) where
  decompose' _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Degenerate witness: `𝔤 = 0` (the zero space `Unit`, graded by `ℒ i = 0`, zero bracket,
`ρ = 0`) acting by zero on `M = Ω = ℚ[T, T⁻¹]` (graded by degree), `Ω` acting on itself by left
multiplication.
Catalogue: rt-def-graded-module. -/
noncomputable def zeroLie :
    GradedOmegaModule ℚ (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ))
      (fun _ => (⊥ : Submodule ℚ Unit)) 0 0 (AddMonoidAlgebra ℚ ℤ) (AddMonoidAlgebra.grade ℚ) where
  smulΩ := Algebra.lmul ℚ _
  smulΩ_mem ha hm := by
    simpa [Algebra.coe_lmul_eq_mul] using SetLike.GradedMul.mul_mem ha hm
  act := 0
  act_mem _ _ := by simp
  act_bracket _ _ := by simp
  act_smulΩ _ _ := by simp

end GradedOmegaModule
