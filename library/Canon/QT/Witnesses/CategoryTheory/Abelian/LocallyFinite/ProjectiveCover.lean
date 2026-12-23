import Canon.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.Injective
import Mathlib.Data.ZMod.Basic

noncomputable section

namespace QT.Witnesses.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover

open _root_.CategoryTheory

/-- Every element of `ℤ/4` is one of `0, 1, 2, 3`. -/
theorem zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

/-- The maximal ideal `(2) ⊂ ℤ/4`: the radical and the socle of the regular module. -/
abbrev rad : Submodule (ZMod 4) (ZMod 4) := Submodule.span (ZMod 4) {2}

theorem mem_rad_iff (x : ZMod 4) : x ∈ rad ↔ x = 0 ∨ x = 2 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases zmod4_cases a with rfl | rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- The regular module `ℤ/4`. -/
abbrev P4 : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 4)

/-- The simple `ℤ/4`-module `ℤ/2`, as the top `(ℤ/4)/(2)` of the regular module. -/
abbrev top2 : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 4 ⧸ rad)

/-- The simple `ℤ/4`-module `ℤ/2`, as the socle `(2) ⊂ ℤ/4` of the regular module. -/
abbrev soc2 : ModuleCat.{0} (ZMod 4) := ModuleCat.of (ZMod 4) rad

instance : Projective P4 := ModuleCat.projective_of_free (Module.Basis.singleton Unit (ZMod 4))

/-- `ℤ/4` is self-injective: Baer's criterion, checked on the ideals `0`, `(2)`, `ℤ/4`. -/
theorem baer_zmod_four : Module.Baer (ZMod 4) (ZMod 4) := by
  intro I g
  have h13 : (3 : ZMod 4) ∈ I → (1 : ZMod 4) ∈ I := fun h3 => by
    have := I.smul_mem (3 : ZMod 4) h3
    rwa [show (3 : ZMod 4) • (3 : ZMod 4) = 1 by decide] at this
  have g0 : ∀ h0 : (0 : ZMod 4) ∈ I, g ⟨0, h0⟩ = 0 := fun _ => map_zero g
  by_cases h1 : (1 : ZMod 4) ∈ I
  · refine ⟨g ⟨1, h1⟩ • LinearMap.id, fun x hx => ?_⟩
    have e : (⟨x, hx⟩ : I) = x • ⟨1, h1⟩ := Subtype.ext (by simp)
    rw [e, map_smul]
    simp [smul_eq_mul, mul_comm]
  · by_cases h2 : (2 : ZMod 4) ∈ I
    · obtain ⟨d, hd⟩ : ∃ d : ZMod 4, d * 2 = g ⟨2, h2⟩ := by
        have e : (2 : ZMod 4) • (⟨2, h2⟩ : I) = ⟨0, I.zero_mem⟩ :=
          Subtype.ext (show (2 : ZMod 4) • (2 : ZMod 4) = 0 by decide)
        have h0 : (2 : ZMod 4) • g ⟨2, h2⟩ = 0 := by rw [← map_smul, e, g0]
        rcases zmod4_cases (g ⟨2, h2⟩) with e | e | e | e <;> rw [e] at h0 ⊢
        · exact ⟨0, by decide⟩
        · exact absurd h0 (by decide)
        · exact ⟨1, by decide⟩
        · exact absurd h0 (by decide)
      refine ⟨d • LinearMap.id, fun x hx => ?_⟩
      rcases zmod4_cases x with rfl | rfl | rfl | rfl
      · simp [g0]
      · exact absurd hx h1
      · simpa [smul_eq_mul] using hd
      · exact absurd (h13 hx) h1
    · refine ⟨0, fun x hx => ?_⟩
      rcases zmod4_cases x with rfl | rfl | rfl | rfl
      · simp [g0]
      · exact absurd hx h1
      · exact absurd hx h2
      · exact absurd (h13 hx) h1

instance : Injective P4 :=
  have := baer_zmod_four.injective
  Module.injective_object_of_injective_module (ZMod 4) (ZMod 4)

/-- The quotient map `ℤ/4 ↠ (ℤ/4)/(2) ≅ ℤ/2` is a projective cover of the simple
`ℤ/4`-module `ℤ/2` (which is not projective): the regular module covers its top. See more:
Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Definition 1.6.6 (for the finite abelian
category of `ℤ/4`-modules). -/
theorem projCover_zmod4 :
    IsUniversalProjectiveCover (ModuleCat.ofHom rad.mkQ : P4 ⟶ top2) := by
  have hp : Epi (ModuleCat.ofHom rad.mkQ : P4 ⟶ top2) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  refine ⟨inferInstance, hp, fun {Q} g _ hg => ?_⟩
  have hfac := Projective.factorThru_comp g (ModuleCat.ofHom rad.mkQ : P4 ⟶ top2)
  refine ⟨Projective.factorThru g _, (ModuleCat.epi_iff_surjective _).mpr ?_, hfac⟩
  obtain ⟨q, hq⟩ := (ModuleCat.epi_iff_surjective g).mp hg (Submodule.Quotient.mk 1)
  set u := (Projective.factorThru g (ModuleCat.ofHom rad.mkQ : P4 ⟶ top2)).hom q with hu
  have h1 : rad.mkQ u = rad.mkQ 1 := by
    have := congrArg (fun k => k.hom q) hfac
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply] at this
    rw [hu, this, hq]; rfl
  have huu : u * u = 1 := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_rad_iff] at h1
    rcases zmod4_cases u with e | e | e | e <;> rw [e] at h1 ⊢ <;> revert h1 <;> decide
  intro y
  refine ⟨(y * u) • q, ?_⟩
  rw [map_smul, ← hu, smul_eq_mul, mul_assoc, huu, mul_one]

/-- The inclusion of the socle `ℤ/2 ≅ (2) ↪ ℤ/4` is an injective hull of the simple
`ℤ/4`-module `ℤ/2` (which is not injective): `ℤ/4` is self-injective and `(2) ⊂ ℤ/4` is an
essential submodule. See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*,
Definition 1.6.7; Webb, *A course in finite group representation theory*, §8.5. -/
theorem injHull_zmod4 :
    IsInjectiveHull (ModuleCat.ofHom rad.subtype : soc2 ⟶ P4) := by
  have hi : Mono (ModuleCat.ofHom rad.subtype : soc2 ⟶ P4) :=
    (ModuleCat.mono_iff_injective _).mpr rad.injective_subtype
  refine ⟨inferInstance, hi, fun {J} g _ hg => ?_⟩
  have hfac := Injective.comp_factorThru g (ModuleCat.ofHom rad.subtype : soc2 ⟶ P4)
  refine ⟨Injective.factorThru g _, (ModuleCat.mono_iff_injective _).mpr ?_, hfac⟩
  have hg' := (ModuleCat.mono_iff_injective g).mp hg
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a : ZMod 4, a * x = 2 := by
    rcases zmod4_cases x with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have h2 : (2 : ZMod 4) ∈ rad := (mem_rad_iff 2).mpr (Or.inr rfl)
  have e1 := congrArg (fun k => k.hom ⟨2, h2⟩) hfac
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, Submodule.coe_subtype] at e1
  have e2 : (Injective.factorThru g (ModuleCat.ofHom rad.subtype : soc2 ⟶ P4)).hom 2 = 0 := by
    rw [← ha, ← smul_eq_mul, map_smul]
    erw [hx]
    rw [smul_zero]
  rw [e2] at e1
  have : (⟨2, h2⟩ : rad) = 0 := hg' (by rw [← e1, map_zero])
  exact (show (2 : ZMod 4) ≠ 0 by decide) (congrArg Subtype.val this)

/-- Restriction of scalars along `ℤ/4 ↠ ℤ/2`, from `ℤ/2`-modules to `ℤ/4`-modules. -/
abbrev restrictZModTwo : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} (ZMod 4) :=
  ModuleCat.restrictScalars (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

/-- In a simple `ℤ/4`-module, `2` acts by zero. -/
theorem two_smul_eq_zero_of_isSimpleModule (Y : Type) [AddCommGroup Y] [Module (ZMod 4) Y]
    [IsSimpleModule (ZMod 4) Y] (y : Y) : (2 : ZMod 4) • y = 0 := by
  let t : Y →ₗ[ZMod 4] Y := (2 : ZMod 4) • LinearMap.id
  show t y = 0
  rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker t) with h | h
  · refine LinearMap.ker_eq_bot.mp h ?_
    simp only [t, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, smul_zero]
    rw [show (2 : ZMod 4) * 2 = 0 by decide, zero_smul]
  · exact (h ▸ Submodule.mem_top : y ∈ LinearMap.ker t)

/-- The `ℤ/4`-linear map from the restricted `ℤ/2` to a simple `ℤ/4`-module sending `1` to `y`. -/
def pointMap (Y : ModuleCat.{0} (ZMod 4)) [IsSimpleModule (ZMod 4) Y] (y : Y) :
    restrictZModTwo.obj (ModuleCat.of (ZMod 2) (ZMod 2)) ⟶ Y :=
  ModuleCat.ofHom (X := restrictZModTwo.obj (ModuleCat.of (ZMod 2) (ZMod 2))) (Y := Y)
    { toFun := fun (z : ZMod 2) => if z = 0 then 0 else y
      map_add' := fun (z₁ z₂ : ZMod 2) => by
        have h2 := two_smul_eq_zero_of_isSimpleModule Y y
        rw [two_smul] at h2
        change (if z₁ + z₂ = 0 then (0 : Y) else y) =
          (if z₁ = 0 then 0 else y) + (if z₂ = 0 then 0 else y)
        have c : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases c z₁ with rfl | rfl <;> rcases c z₂ with rfl | rfl
        · rw [if_pos (by decide), if_pos rfl, add_zero]
        · rw [if_neg (by decide), if_pos rfl, if_neg (by decide), zero_add]
        · rw [if_neg (by decide), if_pos rfl, if_neg (by decide), add_zero]
        · rw [if_pos (by decide), if_neg (by decide), h2]
      map_smul' := fun r (z : ZMod 2) => by
        have h2 := two_smul_eq_zero_of_isSimpleModule Y y
        change ZMod 2 at z
        change (if (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) r) * z = 0 then 0 else y) =
          r • (if z = 0 then (0 : Y) else y)
        have c : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases c z with rfl | rfl
        · simp
        · rcases zmod4_cases r with rfl | rfl | rfl | rfl
          · simp
          · simp
          · rw [if_pos (by decide), if_neg (by decide), h2]
          · rw [if_neg (by decide), if_neg (by decide),
              show (3 : ZMod 4) = 1 + 2 by decide, add_smul, h2, one_smul, add_zero] }

/-- Restriction of scalars along `ℤ/4 ↠ ℤ/2` is surjective in EGNO's sense: the unique simple
`ℤ/4`-module is a quotient of the restricted `ℤ/2`. It is not essentially surjective (the
regular module `ℤ/4` is not killed by `2`), the phenomenon EGNO's remark after
Definition 1.8.3 points to. See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*,
Definition 1.8.3. -/
theorem subquotSurj_zmod4 : restrictZModTwo.IsSubquotientSurjective where
  exists_subquotient Y hY := by
    have hs : IsSimpleModule (ZMod 4) Y := (simple_iff_isSimpleModule' Y).mp hY
    have := IsSimpleModule.nontrivial (ZMod 4) Y
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    refine ⟨ModuleCat.of (ZMod 2) (ZMod 2), _, 𝟙 _, pointMap Y y, inferInstance, ?_⟩
    refine epi_of_nonzero_to_simple fun h0 => hy ?_
    have := congrArg (fun k => k.hom (1 : ZMod 2)) h0
    change (if (1 : ZMod 2) = 0 then (0 : Y) else y) = 0 at this
    rwa [if_neg (by decide)] at this

end QT.Witnesses.CategoryTheory.Abelian.LocallyFinite.ProjectiveCover
