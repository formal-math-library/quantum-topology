import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Group.End
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.CategoryTheory.Groupoid

noncomputable section

universe u v w
open CategoryTheory Limits

namespace AlgebraicGeometry.Laumon

/-- `M` is locally free with rank function `r`: near each `y`, `M|_V ≅ O_V^{r y}`.
See more: fgkv-geometric-whittaker, §3.3, prose.
Catalogue: rt-con-stack-torsion-sheaves-curve. -/
def IsLocallyFreeWithRank {Y : Scheme.{u}} (r : Y → ℕ) (M : Y.Modules) : Prop :=
  ∀ y, ∃ (V : Scheme.{u}) (ι : V ⟶ Y) (_ : IsOpenImmersion ι), y ∈ Set.range ι ∧
    Nonempty (M.restrict ι ≅ SheafOfModules.free (ULift.{u} (Fin (r y))))

variable {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S)

/-- The family `X_T = X ×_S T` over the test scheme `T`.
See more: fgkv-geometric-whittaker, §3.3, prose.
Catalogue: rt-con-stack-torsion-sheaves-curve. -/
abbrev family : Scheme.{u} := pullback p T.hom

/-- `F ⊠ O_T`, the pullback of `F` along `X_T → X`.
See more: fgkv-geometric-whittaker, §3.2, prose.
Catalogue: rt-con-laumon-s-stack-q. -/
abbrev family.const (F : X.Modules) : (family p T).Modules :=
  (Scheme.Modules.pullback (pullback.fst p T.hom)).obj F

/-- `M ∈ Coh(T)` of length `len`: f.p., on a closed `Z` finite over `T`, `pr_{T*} M` of rank `len`.
See more: fgkv-geometric-whittaker, §3.3, prose.
Catalogue: rt-con-stack-torsion-sheaves-curve. -/
def IsTorsionFamily (len : T.left → ℕ) (M : (family p T).Modules) : Prop :=
  SheafOfModules.IsFinitePresentation M ∧
    (∃ (Z : Scheme.{u}) (i : Z ⟶ family p T) (N : Z.Modules), IsClosedImmersion i ∧
      IsFinite (i ≫ pullback.snd p T.hom) ∧ Nonempty ((Scheme.Modules.pushforward i).obj N ≅ M)) ∧
    IsLocallyFreeWithRank len ((Scheme.Modules.pushforward (pullback.snd p T.hom)).obj M)

/-- `Coh(T)`: torsion sheaves of finite length on `X_T`, finite and flat over `T`.
See more: fgkv-geometric-whittaker, §3.3, prose.
Catalogue: rt-con-stack-torsion-sheaves-curve. -/
abbrev TorsionSheaves : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun M : (family p T).Modules ↦ ∃ len, IsTorsionFamily p T len M

/-- A flag `0 = F_0 ⊂ F_1 ⊂ ⋯ ⊂ F_n = F_{n+1} = ⋯` of subsheaves on `X_T`.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
structure Flag (n : ℕ) : Type (u + 1) where
  /-- `F_j`. -/ step : ℕ → (family p T).Modules
  /-- `F_j ⊂ F_{j+1}`. -/ incl : ∀ j, step j ⟶ step (j + 1)
  mono : ∀ j, Mono (incl j)
  bot : IsZero (step 0)
  stable : ∀ j, n ≤ j → IsIso (incl j)

section

variable {p T}

/-- An isomorphism of flags: `F_j ≅ G_j` commuting with the inclusions.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
@[ext]
structure Flag.Hom {n : ℕ} (F G : Flag p T n) where
  /-- `F_j ≅ G_j`. -/ iso : ∀ j, F.step j ≅ G.step j
  comm : ∀ j, F.incl j ≫ (iso (j + 1)).hom = (iso j).hom ≫ G.incl j

/-- Flags on `X_T` and their isomorphisms.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
instance Flag.instGroupoid {n : ℕ} : Groupoid (Flag p T n) where
  Hom := Flag.Hom
  id _ := Flag.Hom.mk (fun _ ↦ Iso.refl _) fun _ ↦ by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  comp φ ψ := Flag.Hom.mk (fun j ↦ φ.iso j ≪≫ ψ.iso j) fun j ↦ by
    simp only [Iso.trans_hom]
    rw [reassoc_of% φ.comm j, ψ.comm j, Category.assoc]
  inv φ := Flag.Hom.mk (fun j ↦ (φ.iso j).symm) fun j ↦ by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      φ.comm]
  id_comp _ := Flag.Hom.ext (funext fun _ ↦ Iso.refl_trans _)
  comp_id _ := Flag.Hom.ext (funext fun _ ↦ Iso.trans_refl _)
  assoc _ _ _ := Flag.Hom.ext (funext fun _ ↦ Iso.trans_assoc _ _ _)
  inv_comp _ := Flag.Hom.ext (funext fun _ ↦ Iso.symm_self_id _)
  comp_inv _ := Flag.Hom.ext (funext fun _ ↦ Iso.self_symm_id _)

/-- The map `F_{j+1}/F_j ⟶ G_{j+1}/G_j` induced by an isomorphism of flags.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
def Flag.grMap {n : ℕ} {F G : Flag p T n} (φ : F ⟶ G) (j : ℕ) :
    cokernel (F.incl j) ⟶ cokernel (G.incl j) :=
  cokernel.map _ _ (Flag.Hom.iso φ j).hom (Flag.Hom.iso φ (j + 1)).hom (Flag.Hom.comm φ j)

end

section FlagPlumbing

variable {p T}

/-- The components of the identity and of composites and inverses of flag isomorphisms.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
@[simp]
lemma Flag.iso_id {n : ℕ} (F : Flag p T n) (j : ℕ) : Flag.Hom.iso (𝟙 F) j = Iso.refl _ := rfl

@[inherit_doc Flag.iso_id, simp]
lemma Flag.iso_comp {n : ℕ} {F G H : Flag p T n} (φ : F ⟶ G) (ψ : G ⟶ H) (j : ℕ) :
    Flag.Hom.iso (φ ≫ ψ) j = Flag.Hom.iso φ j ≪≫ Flag.Hom.iso ψ j := rfl

@[inherit_doc Flag.iso_id, simp]
lemma Flag.iso_inv {n : ℕ} {F G : Flag p T n} (φ : F ⟶ G) (j : ℕ) :
    Flag.Hom.iso (Groupoid.inv φ) j = (Flag.Hom.iso φ j).symm := rfl

/-- `grMap` of the identity.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
@[simp]
lemma Flag.grMap_id {n : ℕ} (F : Flag p T n) (j : ℕ) : Flag.grMap (𝟙 F) j = 𝟙 _ := by
  apply coequalizer.hom_ext
  simp only [coequalizer_as_cokernel, Flag.grMap, Flag.iso_id, Iso.refl_hom, cokernel.map_id,
    Category.comp_id]

/-- `grMap` of a composite.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
@[simp]
lemma Flag.grMap_comp {n : ℕ} {F G H : Flag p T n} (φ : F ⟶ G) (ψ : G ⟶ H) (j : ℕ) :
    Flag.grMap (φ ≫ ψ) j = Flag.grMap φ j ≫ Flag.grMap ψ j := by
  apply coequalizer.hom_ext
  simp only [coequalizer_as_cokernel, Flag.grMap, Flag.iso_comp, Iso.trans_hom, cokernel.π_desc,
    Category.assoc, cokernel.π_desc_assoc]

end FlagPlumbing

/-- A full flag with `Ω^{n-1-j} ⊠ O_T ≅ F_{j+1}/F_j` (FGKV's `s_{n-1-j}`, FGV's `s̃_{j+1}`).
See more: fgkv-geometric-whittaker, §3.2, prose.
See more: fgv-whittaker-patterns, §3.1, formula (3.1).
Catalogue: rt-con-laumon-s-stack-q. -/
structure OmegaFlag (Ω : ℕ → X.Modules) (n : ℕ) : Type (u + 1) extends Flag p T n where
  /-- The graded pieces. -/
  gr : ∀ j (_ : j < n), family.const p T (Ω (n - 1 - j)) ≅ cokernel (incl j)

/-- Naive `Q(T)`: `L = F_n`, line bundles `F_{j+1}/F_j ↩ Ω^{n-1-j} ⊠ O_T` with cokernels in `Coh`.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
structure NaiveQ (Ω : ℕ → X.Modules) (n : ℕ) : Type (u + 1) where
  /-- The flag of `L`. -/ flag : Flag p T n
  top_rank : IsLocallyFreeWithRank (fun _ ↦ n) (flag.step n)
  gr_rank : ∀ j < n, IsLocallyFreeWithRank (fun _ ↦ 1) (cokernel (flag.incl j))
  /-- The sections `s`. -/ sec : ∀ j, family.const p T (Ω (n - 1 - j)) ⟶ cokernel (flag.incl j)
  sec_mono : ∀ j < n, Mono (sec j)
  sec_quot : ∀ j < n, ∃ len, IsTorsionFamily p T len (cokernel (sec j))

/-- FGV's `Q̃(T)`: `M` f.p., `M^0 = F_n` of rank `n` with an `Ω`-flag, `β : M^0 ↪ M`, `M/M^0 ∈ Coh`.
See more: fgv-whittaker-patterns, §3.1, formula (3.1).
Catalogue: rt-con-flagged-modification-stack-q. -/
structure FlaggedModification (Ω : ℕ → X.Modules) (n : ℕ) : Type (u + 1) where
  /-- `M`. -/ sheaf : (family p T).Modules
  sheaf_fp : SheafOfModules.IsFinitePresentation (R := (family p T).ringCatSheaf) sheaf
  /-- The flag of `M^0`. -/ flag : OmegaFlag p T Ω n
  bundle_rank : IsLocallyFreeWithRank (fun _ ↦ n) (flag.step n)
  /-- `β : M^0 ↪ M`. -/ emb : flag.step n ⟶ sheaf
  emb_mono : Mono emb
  quot : ∃ len, IsTorsionFamily p T len (cokernel emb)

/-- Laumon's `Q̃(T)` (FGKV): the locus of FGV's `Q̃` where `L = M` is a rank-`n` bundle.
See more: fgkv-geometric-whittaker, §3.2, prose.
Catalogue: rt-con-laumon-s-stack-q. -/
structure LaumonQ (Ω : ℕ → X.Modules) (n : ℕ) : Type (u + 1)
    extends FlaggedModification p T Ω n where
  sheaf_rank : IsLocallyFreeWithRank (fun _ ↦ n) sheaf

variable {p T} {Ω : ℕ → X.Modules} {n : ℕ}

/-- An isomorphism of `Ω`-flags: a flag isomorphism compatible with the graded pieces.
See more: fgkv-geometric-whittaker, §3.2, prose.
See more: fgv-whittaker-patterns, §3.1, formula (3.1).
Catalogue: rt-con-laumon-s-stack-q. -/
@[ext]
structure OmegaFlag.Hom (F G : OmegaFlag p T Ω n) where
  /-- The isomorphism of the underlying flags. -/ flag : F.toFlag ⟶ G.toFlag
  gr_comm : ∀ j (h : j < n), (F.gr j h).hom ≫ Flag.grMap flag j = (G.gr j h).hom

/-- `Ω`-flags on `X_T` and their isomorphisms.
See more: fgkv-geometric-whittaker, §3.2, prose.
Catalogue: rt-con-laumon-s-stack-q. -/
instance OmegaFlag.instGroupoid : Groupoid (OmegaFlag p T Ω n) where
  Hom := OmegaFlag.Hom
  id F := OmegaFlag.Hom.mk (𝟙 F.toFlag) fun _ _ ↦ by
    simp only [Flag.grMap_id, Category.comp_id]
  comp φ ψ := OmegaFlag.Hom.mk (φ.flag ≫ ψ.flag) fun j h ↦ by
    rw [Flag.grMap_comp, reassoc_of% φ.gr_comm j h, ψ.gr_comm j h]
  inv φ := OmegaFlag.Hom.mk (Groupoid.inv φ.flag) fun j h ↦ by
    rw [← φ.gr_comm j h, Category.assoc, ← Flag.grMap_comp, Groupoid.comp_inv, Flag.grMap_id,
      Category.comp_id]
  id_comp φ := OmegaFlag.Hom.ext (Category.id_comp (OmegaFlag.Hom.flag φ))
  comp_id φ := OmegaFlag.Hom.ext (Category.comp_id (OmegaFlag.Hom.flag φ))
  assoc φ ψ χ := OmegaFlag.Hom.ext (Category.assoc (OmegaFlag.Hom.flag φ)
    (OmegaFlag.Hom.flag ψ) (OmegaFlag.Hom.flag χ))
  inv_comp φ := OmegaFlag.Hom.ext (Groupoid.inv_comp (OmegaFlag.Hom.flag φ))
  comp_inv φ := OmegaFlag.Hom.ext (Groupoid.comp_inv (OmegaFlag.Hom.flag φ))

section OmegaFlagPlumbing

/-- The flag part of the identity and of composites and inverses of `Ω`-flag isomorphisms.
See more: fgkv-geometric-whittaker, §3.2, prose.
Catalogue: rt-con-laumon-s-stack-q. -/
@[simp]
lemma OmegaFlag.flag_id (F : OmegaFlag p T Ω n) : OmegaFlag.Hom.flag (𝟙 F) = 𝟙 F.toFlag := rfl

@[inherit_doc OmegaFlag.flag_id, simp]
lemma OmegaFlag.flag_comp {F G H : OmegaFlag p T Ω n} (φ : F ⟶ G) (ψ : G ⟶ H) :
    OmegaFlag.Hom.flag (φ ≫ ψ) = OmegaFlag.Hom.flag φ ≫ OmegaFlag.Hom.flag ψ := rfl

@[inherit_doc OmegaFlag.flag_id, simp]
lemma OmegaFlag.flag_inv {F G : OmegaFlag p T Ω n} (φ : F ⟶ G) :
    OmegaFlag.Hom.flag (Groupoid.inv φ) = Groupoid.inv (OmegaFlag.Hom.flag φ) := rfl

end OmegaFlagPlumbing

/-- An isomorphism of points of naive `Q`: a flag isomorphism carrying `s` to `s`.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
@[ext]
structure NaiveQ.Hom (q q' : NaiveQ p T Ω n) where
  /-- The isomorphism of flags. -/ flag : q.flag ⟶ q'.flag
  sec_comm : ∀ j, q.sec j ≫ Flag.grMap flag j = q'.sec j

/-- Naive `Q(T)` is a groupoid.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
instance NaiveQ.instGroupoid : Groupoid (NaiveQ p T Ω n) where
  Hom := NaiveQ.Hom
  id q := NaiveQ.Hom.mk (𝟙 q.flag) fun _ ↦ by simp only [Flag.grMap_id, Category.comp_id]
  comp φ ψ := NaiveQ.Hom.mk (φ.flag ≫ ψ.flag) fun j ↦ by
    rw [Flag.grMap_comp, reassoc_of% φ.sec_comm j, ψ.sec_comm j]
  inv φ := NaiveQ.Hom.mk (Groupoid.inv φ.flag) fun j ↦ by
    rw [← φ.sec_comm j, Category.assoc, ← Flag.grMap_comp, Groupoid.comp_inv, Flag.grMap_id,
      Category.comp_id]
  id_comp φ := NaiveQ.Hom.ext (Category.id_comp (NaiveQ.Hom.flag φ))
  comp_id φ := NaiveQ.Hom.ext (Category.comp_id (NaiveQ.Hom.flag φ))
  assoc φ ψ χ := NaiveQ.Hom.ext (Category.assoc (NaiveQ.Hom.flag φ)
    (NaiveQ.Hom.flag ψ) (NaiveQ.Hom.flag χ))
  inv_comp φ := NaiveQ.Hom.ext (Groupoid.inv_comp (NaiveQ.Hom.flag φ))
  comp_inv φ := NaiveQ.Hom.ext (Groupoid.comp_inv (NaiveQ.Hom.flag φ))

/-- An isomorphism of points of FGV's `Q̃`: `M ≅ M'` and an `Ω`-flag isomorphism, commuting
with `β`. See more: fgv-whittaker-patterns, §3.1, formula (3.1).
Catalogue: rt-con-flagged-modification-stack-q. -/
@[ext]
structure FlaggedModification.Hom (q q' : FlaggedModification p T Ω n) where
  /-- The isomorphism of `Ω`-flags. -/ flag : q.flag ⟶ q'.flag
  /-- `M ≅ M'`. -/ sheaf : q.sheaf ≅ q'.sheaf
  emb_comm : q.emb ≫ sheaf.hom = (Flag.Hom.iso (OmegaFlag.Hom.flag flag) n).hom ≫ q'.emb

/-- FGV's `Q̃(T)` is a groupoid.
See more: fgv-whittaker-patterns, §3.1, formula (3.1).
Catalogue: rt-con-flagged-modification-stack-q. -/
instance FlaggedModification.instGroupoid : Groupoid (FlaggedModification p T Ω n) where
  Hom := FlaggedModification.Hom
  id q := FlaggedModification.Hom.mk (𝟙 q.flag) (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.comp_id, OmegaFlag.flag_id, Flag.iso_id, Category.id_comp])
  comp φ ψ := FlaggedModification.Hom.mk (φ.flag ≫ ψ.flag) (φ.sheaf ≪≫ ψ.sheaf) (by
    simp only [Iso.trans_hom, OmegaFlag.flag_comp, Flag.iso_comp]
    rw [reassoc_of% φ.emb_comm, ψ.emb_comm, Category.assoc])
  inv φ := FlaggedModification.Hom.mk (Groupoid.inv φ.flag) φ.sheaf.symm (by
    simp only [Iso.symm_hom, OmegaFlag.flag_inv, Flag.iso_inv]
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, φ.emb_comm])
  id_comp φ := FlaggedModification.Hom.ext (Category.id_comp (FlaggedModification.Hom.flag φ))
    (Iso.refl_trans _)
  comp_id φ := FlaggedModification.Hom.ext (Category.comp_id (FlaggedModification.Hom.flag φ))
    (Iso.trans_refl _)
  assoc φ ψ χ := FlaggedModification.Hom.ext (Category.assoc (FlaggedModification.Hom.flag φ)
    (FlaggedModification.Hom.flag ψ) (FlaggedModification.Hom.flag χ)) (Iso.trans_assoc _ _ _)
  inv_comp φ := FlaggedModification.Hom.ext
    (Groupoid.inv_comp (FlaggedModification.Hom.flag φ)) (Iso.symm_self_id _)
  comp_inv φ := FlaggedModification.Hom.ext
    (Groupoid.comp_inv (FlaggedModification.Hom.flag φ)) (Iso.self_symm_id _)

/-- FGKV's `Q̃(T)` is the full subgroupoid of FGV's `Q̃(T)` where `L` is a rank-`n` bundle.
See more: fgkv-geometric-whittaker, §3.2, prose.
Catalogue: rt-con-laumon-s-stack-q. -/
instance LaumonQ.instGroupoid : Groupoid (LaumonQ p T Ω n) where
  Hom q q' := q.toFlaggedModification ⟶ q'.toFlaggedModification
  id q := 𝟙 q.toFlaggedModification
  comp φ ψ := CategoryStruct.comp (obj := FlaggedModification p T Ω n) φ ψ
  inv φ := Groupoid.inv (obj := FlaggedModification p T Ω n) φ
  id_comp φ := Category.id_comp (obj := FlaggedModification p T Ω n) φ
  comp_id φ := Category.comp_id (obj := FlaggedModification p T Ω n) φ
  assoc φ ψ χ := Category.assoc (obj := FlaggedModification p T Ω n) φ ψ χ
  inv_comp φ := Groupoid.inv_comp (obj := FlaggedModification p T Ω n) φ
  comp_inv φ := Groupoid.comp_inv (obj := FlaggedModification p T Ω n) φ

/-- `α : Q̃ → Coh_0`, `(M, β, …) ↦ M / Im β`; on FGKV's `Q̃` (`q.alpha`), `L / Im s`.
See more: fgv-whittaker-patterns, §3.1, formula (3.1).
See more: fgkv-geometric-whittaker, §3.4, unnumbered (p. 12).
Catalogue: rt-con-flagged-modification-stack-q.
Catalogue: rt-con-morphism-q-coh-n. -/
def FlaggedModification.alpha (q : FlaggedModification p T Ω n) : (family p T).Modules :=
  cokernel q.emb

/-- The `j`-th extension `Ω^{n-1-j} ≅ F_{j+1}/F_j ↪ F_{j+2}/F_j ↠ F_{j+2}/F_{j+1} ≅ Ω^{n-2-j}`.
See more: fgkv-geometric-whittaker, §3.4, unnumbered (p. 12).
Catalogue: rt-con-morphism-q-g-f-q. -/
def OmegaFlag.succExtension (F : OmegaFlag p T Ω n) (j : ℕ) (h : j + 1 < n) :
    (family.const p T (Ω (n - 1 - j)) ⟶ cokernel (F.incl j ≫ F.incl (j + 1))) ×
      (cokernel (F.incl j ≫ F.incl (j + 1)) ⟶ family.const p T (Ω (n - 1 - (j + 1)))) :=
  ((F.gr j (by omega)).hom ≫
      cokernel.map (F.incl j) (F.incl j ≫ F.incl (j + 1)) (𝟙 _) (F.incl (j + 1))
        (by simp only [Category.id_comp]),
    cokernel.map (F.incl j ≫ F.incl (j + 1)) (F.incl (j + 1)) (F.incl j) (𝟙 _)
        (by simp only [Category.comp_id]) ≫
      (F.gr (j + 1) h).inv)

/-- Multiplication by a global section `r ∈ Γ(Y, O_Y)`, as an endomorphism of an `O_Y`-module.
See more: fgkv-geometric-whittaker, §3.4, unnumbered (p. 12).
Catalogue: rt-con-morphism-q-g-f-q. -/
def smulTop {Y : Scheme.{u}} (r : Γ(Y, ⊤)) (M : Y.Modules) : M ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app U := M.smul (Y.presheaf.map (homOfLE le_top).op r)
      naturality U V i := by
        have := Scheme.Modules.map_comp_smul (M := M) i.unop
          (Y.presheaf.map (homOfLE le_top).op r)
        rw [← CommRingCat.comp_apply, ← Functor.map_comp] at this
        exact this.symm }
    fun U s m ↦ by
      let r' : Γ(Y, U.unop) := Y.presheaf.map (homOfLE le_top).op r
      let s' : Γ(Y, U.unop) := s
      let m' : Γ(M, U.unop) := m
      change r' • (s' • m') = s' • (r' • m')
      rw [smul_smul, smul_smul, mul_comm]⟩

variable (p T) in
/-- `HL^d_n(T)`: `M' ↪ M` with `M' ∈ Coh_n(T)` (the input `coh`) and `M/M' ∈ Coh^d_0(T)`.
See more: fgv-whittaker-patterns, diagram (8.1), formula (8.2).
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
structure HeckeLaumon (coh : (family p T).Modules → Prop) (d : ℕ) : Type (u + 1) where
  /-- `M'`. -/ sub : (family p T).Modules
  sub_mem : coh sub
  /-- `M`; `h← : HL^d_n → Coh_n` is this projection. -/ sheaf : (family p T).Modules
  /-- `M' ↪ M`. -/ emb : sub ⟶ sheaf
  emb_mono : Mono emb
  quot : IsTorsionFamily p T (fun _ ↦ d) (cokernel emb)

variable {coh : (family p T).Modules → Prop} {d : ℕ}

/-- An isomorphism of points of `HL^d_n`: `M' ≅ M'` and `M ≅ M` commuting with the embeddings.
See more: fgv-whittaker-patterns, diagram (8.1), formula (8.2).
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
@[ext]
structure HeckeLaumon.Hom (h h' : HeckeLaumon p T coh d) where
  /-- `M' ≅ M'`. -/ sub : h.sub ≅ h'.sub
  /-- `M ≅ M`. -/ sheaf : h.sheaf ≅ h'.sheaf
  emb_comm : h.emb ≫ sheaf.hom = sub.hom ≫ h'.emb

/-- `HL^d_n(T)` (hence `Coh~_{k,≤ℓ}(T)`) is a groupoid.
See more: fgv-whittaker-patterns, diagram (8.1), formula (8.2).
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
instance HeckeLaumon.instGroupoid : Groupoid (HeckeLaumon p T coh d) where
  Hom := HeckeLaumon.Hom
  id _ := HeckeLaumon.Hom.mk (Iso.refl _) (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
  comp φ ψ := HeckeLaumon.Hom.mk (φ.sub ≪≫ ψ.sub) (φ.sheaf ≪≫ ψ.sheaf) (by
    simp only [Iso.trans_hom]
    rw [reassoc_of% φ.emb_comm, ψ.emb_comm, Category.assoc])
  inv φ := HeckeLaumon.Hom.mk φ.sub.symm φ.sheaf.symm (by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      φ.emb_comm])
  id_comp _ := HeckeLaumon.Hom.ext (Iso.refl_trans _) (Iso.refl_trans _)
  comp_id _ := HeckeLaumon.Hom.ext (Iso.trans_refl _) (Iso.trans_refl _)
  assoc _ _ _ := HeckeLaumon.Hom.ext (Iso.trans_assoc _ _ _) (Iso.trans_assoc _ _ _)
  inv_comp _ := HeckeLaumon.Hom.ext (Iso.symm_self_id _) (Iso.symm_self_id _)
  comp_inv _ := HeckeLaumon.Hom.ext (Iso.self_symm_id _) (Iso.self_symm_id _)

section HeckeLaumonPlumbing

/-- The `M'`-part of the identity and of composites and inverses in `HL^d_n(T)`.
See more: fgv-whittaker-patterns, diagram (8.1), formula (8.2).
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
@[simp]
lemma HeckeLaumon.sub_id (h : HeckeLaumon p T coh d) : HeckeLaumon.Hom.sub (𝟙 h) = Iso.refl _ :=
  rfl

@[inherit_doc HeckeLaumon.sub_id, simp]
lemma HeckeLaumon.sub_comp {h h' h'' : HeckeLaumon p T coh d} (φ : h ⟶ h') (ψ : h' ⟶ h'') :
    HeckeLaumon.Hom.sub (φ ≫ ψ) = HeckeLaumon.Hom.sub φ ≪≫ HeckeLaumon.Hom.sub ψ := rfl

@[inherit_doc HeckeLaumon.sub_id, simp]
lemma HeckeLaumon.sub_inv {h h' : HeckeLaumon p T coh d} (φ : h ⟶ h') :
    HeckeLaumon.Hom.sub (Groupoid.inv φ) = (HeckeLaumon.Hom.sub φ).symm := rfl

end HeckeLaumonPlumbing

/-- `h→ : HL^d_n → Coh^d_0 × Coh_n`, `(M' ⊂ M) ↦ (M/M', M')`.
See more: fgv-whittaker-patterns, diagram (8.1), formula (8.2).
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
def HeckeLaumon.hRight (h : HeckeLaumon p T coh d) :
    ObjectProperty.FullSubcategory (IsTorsionFamily p T fun _ ↦ d) ×
      ObjectProperty.FullSubcategory coh := (⟨cokernel h.emb, h.quot⟩, ⟨h.sub, h.sub_mem⟩)

/-- The shift in `HL^d_n K = h→_! h←^* K ⊗ Q_ℓ(d(n+1)/2)[d(n+1)]`: `d(n+1)`; `0` if `n = 0`.
See more: fgv-whittaker-patterns, diagram (8.1), formula (8.2).
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
def HeckeLaumon.shift (d n : ℕ) : ℕ := if n = 0 then 0 else d * (n + 1)

variable (p T) in
/-- `Coh~_{k,≤ℓ}(T)`: `M_0 ↪ M`, `M_0` of rank `k`, `M/M_0 ∈ Coh^ℓ_0(T)`.
See more: fgv-whittaker-patterns, §5, unnumbered (just before Lemma 5.3).
Catalogue: rt-con-resolution-stack-coh-k-coh-k-morphism-r. -/
abbrev CohResolution (k ℓ : ℕ) : Type (u + 1) :=
  HeckeLaumon p T (IsLocallyFreeWithRank fun _ ↦ k) ℓ

/-- `r : Coh~_{k,≤ℓ} → Coh_{k,≤ℓ}`, `(M_0 ⊂ M) ↦ M`.
See more: fgv-whittaker-patterns, §5, unnumbered (just before Lemma 5.3).
Catalogue: rt-con-resolution-stack-coh-k-coh-k-morphism-r. -/
def CohResolution.r {k ℓ : ℕ} (q : CohResolution p T k ℓ) : (family p T).Modules := q.sheaf

/-- `(HL^d_n)' = HL^d_n ×_{Coh^d_0 × Coh_n} (Coh^d_0 × E0n)`, along `id × ϱ_n`: the 2-fibre
product, with `E0n(T)` a groupoid and `ϱ_n : E0n(T) ⥤ Coh_n(T)` a functor.
See more: fgv-whittaker-patterns, §8.2.
Catalogue: rt-con-restricted-hecke-laumon-stack-e0n. -/
structure RestrictedHeckeLaumon {E : Type v} [Groupoid.{w} E]
    (ρ : E ⥤ ObjectProperty.FullSubcategory coh) extends HeckeLaumon p T coh d where
  /-- The point of `E0n`. -/ pt : E
  /-- `ϱ_n(e) ≅ M'`. -/ iso : (ρ.obj pt).obj ≅ sub

/-- An isomorphism of points of `(HL^d_n)'`: one of `HL^d_n` and one `e ⟶ e'` of `E0n`, compatible
with `ϱ_n(e) ≅ M'` through `ϱ_n(e ⟶ e')`.
See more: fgv-whittaker-patterns, §8.2.
Catalogue: rt-con-restricted-hecke-laumon-stack-e0n. -/
@[ext]
structure RestrictedHeckeLaumon.Hom {E : Type v} [Groupoid.{w} E]
    {ρ : E ⥤ ObjectProperty.FullSubcategory coh} (h h' : RestrictedHeckeLaumon (d := d) ρ) where
  /-- The isomorphism of the points of `HL^d_n`. -/ hl : h.toHeckeLaumon ⟶ h'.toHeckeLaumon
  /-- The isomorphism of the points of `E0n`. -/ pt : h.pt ⟶ h'.pt
  iso_comm : h.iso.hom ≫ (HeckeLaumon.Hom.sub hl).hom = (ρ.map pt).hom ≫ h'.iso.hom

/-- `(HL^d_n)'(T)` is a groupoid.
See more: fgv-whittaker-patterns, §8.2.
Catalogue: rt-con-restricted-hecke-laumon-stack-e0n. -/
instance RestrictedHeckeLaumon.instGroupoid {E : Type v} [Groupoid.{w} E]
    {ρ : E ⥤ ObjectProperty.FullSubcategory coh} :
    Groupoid (RestrictedHeckeLaumon (d := d) ρ) where
  Hom := RestrictedHeckeLaumon.Hom
  id h := RestrictedHeckeLaumon.Hom.mk (𝟙 h.toHeckeLaumon) (𝟙 h.pt) (by
    simp only [HeckeLaumon.sub_id, Iso.refl_hom, Category.comp_id, CategoryTheory.Functor.map_id,
      ObjectProperty.FullSubcategory.id_hom, Category.id_comp])
  comp φ ψ := RestrictedHeckeLaumon.Hom.mk (φ.hl ≫ ψ.hl) (φ.pt ≫ ψ.pt) (by
    rw [HeckeLaumon.sub_comp, Iso.trans_hom, reassoc_of% φ.iso_comm, ψ.iso_comm,
      CategoryTheory.Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom_assoc])
  inv φ := RestrictedHeckeLaumon.Hom.mk (Groupoid.inv φ.hl) (Groupoid.inv φ.pt) (by
    rw [HeckeLaumon.sub_inv, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, φ.iso_comm,
      ← ObjectProperty.FullSubcategory.comp_hom_assoc, ← CategoryTheory.Functor.map_comp,
      Groupoid.inv_comp, CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom,
      Category.id_comp])
  id_comp φ := RestrictedHeckeLaumon.Hom.ext (Category.id_comp (RestrictedHeckeLaumon.Hom.hl φ))
    (Category.id_comp (RestrictedHeckeLaumon.Hom.pt φ))
  comp_id φ := RestrictedHeckeLaumon.Hom.ext (Category.comp_id (RestrictedHeckeLaumon.Hom.hl φ))
    (Category.comp_id (RestrictedHeckeLaumon.Hom.pt φ))
  assoc φ ψ χ := RestrictedHeckeLaumon.Hom.ext (Category.assoc (RestrictedHeckeLaumon.Hom.hl φ)
    (RestrictedHeckeLaumon.Hom.hl ψ) (RestrictedHeckeLaumon.Hom.hl χ))
    (Category.assoc (RestrictedHeckeLaumon.Hom.pt φ) (RestrictedHeckeLaumon.Hom.pt ψ)
      (RestrictedHeckeLaumon.Hom.pt χ))
  inv_comp φ := RestrictedHeckeLaumon.Hom.ext
    (Groupoid.inv_comp (RestrictedHeckeLaumon.Hom.hl φ))
    (Groupoid.inv_comp (RestrictedHeckeLaumon.Hom.pt φ))
  comp_inv φ := RestrictedHeckeLaumon.Hom.ext
    (Groupoid.comp_inv (RestrictedHeckeLaumon.Hom.hl φ))
    (Groupoid.comp_inv (RestrictedHeckeLaumon.Hom.pt φ))

variable (p T) in
/-- `IntMod^d_n(T) = Mod^d_n(T) ×_{X^(d)(T)} X^d(T)`, `X^d(T)` the `d`-tuples of `T → X` over `S`:
`Mod^d_n(T)` a groupoid, `supp` invariant under its isomorphisms, `X^(d)(T)` and `X^d(T)` sets.
See more: gaitsgory-vanishing-conjecture, §1.7, prose (within proof of Proposition 1.8).
Catalogue: rt-def-intermediate-stack-intmod-d-n-d-action. -/
structure IntMod {Mod Sym : Type v} [Groupoid.{w} Mod] (d : ℕ) (supp : Mod → Sym)
    (_ : ∀ {m m' : Mod}, (m ⟶ m') → supp m = supp m')
    (sym : (Fin d → (T ⟶ Over.mk p)) → Sym)
    (_ : ∀ (σ : Equiv.Perm (Fin d)) x, sym (x ∘ σ) = sym x) where
  /-- The point of `Mod^d_n`. -/ mod : Mod
  /-- The point of `X^d`. -/ pts : Fin d → (T ⟶ Over.mk p)
  eq : supp mod = sym pts

section IntMod

variable {Mod Sym : Type v} [Groupoid.{w} Mod] {supp : Mod → Sym}
  {hsupp : ∀ {m m' : Mod}, (m ⟶ m') → supp m = supp m'}
  {sym : (Fin d → (T ⟶ Over.mk p)) → Sym}
  {hsym : ∀ (σ : Equiv.Perm (Fin d)) x, sym (x ∘ σ) = sym x}

/-- An isomorphism of points of `IntMod^d_n`: one of `Mod^d_n`, with the same point of `X^d`.
See more: gaitsgory-vanishing-conjecture, §1.7, prose (within proof of Proposition 1.8).
Catalogue: rt-def-intermediate-stack-intmod-d-n-d-action. -/
@[ext]
structure IntMod.Hom (y y' : IntMod p T d supp hsupp sym hsym) where
  /-- The isomorphism of the points of `Mod^d_n`. -/ mod : y.mod ⟶ y'.mod
  pts_eq : y.pts = y'.pts

/-- `IntMod^d_n(T)` is a groupoid.
See more: gaitsgory-vanishing-conjecture, §1.7, prose (within proof of Proposition 1.8).
Catalogue: rt-def-intermediate-stack-intmod-d-n-d-action. -/
instance IntMod.instGroupoid : Groupoid (IntMod p T d supp hsupp sym hsym) where
  Hom := IntMod.Hom
  id y := IntMod.Hom.mk (𝟙 y.mod) rfl
  comp φ ψ := IntMod.Hom.mk (φ.mod ≫ ψ.mod) (φ.pts_eq.trans ψ.pts_eq)
  inv φ := IntMod.Hom.mk (Groupoid.inv φ.mod) φ.pts_eq.symm
  id_comp φ := IntMod.Hom.ext (Category.id_comp (IntMod.Hom.mod φ))
  comp_id φ := IntMod.Hom.ext (Category.comp_id (IntMod.Hom.mod φ))
  assoc φ ψ χ := IntMod.Hom.ext (Category.assoc (IntMod.Hom.mod φ) (IntMod.Hom.mod ψ)
    (IntMod.Hom.mod χ))
  inv_comp φ := IntMod.Hom.ext (Groupoid.inv_comp (IntMod.Hom.mod φ))
  comp_inv φ := IntMod.Hom.ext (Groupoid.comp_inv (IntMod.Hom.mod φ))

/-- The `Σ_d`-action on `IntMod^d_n` through `X^d`: `σ • (m, x) = (m, x ∘ σ⁻¹)`.
See more: gaitsgory-vanishing-conjecture, §1.7, prose (within proof of Proposition 1.8).
Catalogue: rt-def-intermediate-stack-intmod-d-n-d-action. -/
instance : MulAction (Equiv.Perm (Fin d)) (IntMod p T d supp hsupp sym hsym) where
  smul σ y := ⟨y.mod, y.pts ∘ σ.symm, y.eq.trans (hsym σ.symm y.pts).symm⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `σ ∈ Σ_d` acts on `IntMod^d_n(T)` by a functor, `σ • -` on objects and the identity on the
`Mod^d_n`-parts of morphisms.
See more: gaitsgory-vanishing-conjecture, §1.7, prose (within proof of Proposition 1.8).
Catalogue: rt-def-intermediate-stack-intmod-d-n-d-action. -/
def IntMod.permFunctor (σ : Equiv.Perm (Fin d)) :
    IntMod p T d supp hsupp sym hsym ⥤ IntMod p T d supp hsupp sym hsym where
  obj y := σ • y
  map {y y'} φ :=
    let φ' : IntMod.Hom y y' := φ
    IntMod.Hom.mk φ'.mod (congrArg (· ∘ σ.symm) φ'.pts_eq)
  map_id _ := rfl
  map_comp _ _ := rfl

end IntMod

end AlgebraicGeometry.Laumon
