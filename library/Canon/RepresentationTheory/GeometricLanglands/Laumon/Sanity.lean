import Canon.RepresentationTheory.GeometricLanglands.Laumon
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Groupoid.Discrete

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon ZeroObject

namespace LaumonSanity

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {Ω : ℕ → X.Modules} {n : ℕ}

/-- `Coh(T)` is replete: a sheaf isomorphic to a torsion family of length `len` is one.
Catalogue: rt-con-stack-torsion-sheaves-curve. -/
theorem isTorsionFamily_of_iso {len : T.left → ℕ} {M M' : (family p T).Modules}
    (h : IsTorsionFamily p T len M) (e : M ≅ M') : IsTorsionFamily p T len M' := by
  obtain ⟨hfp, ⟨Z, i, N, hi, hf, ⟨e'⟩⟩, hlf⟩ := h
  have hfp' : SheafOfModules.IsFinitePresentation (R := (family p T).ringCatSheaf) M' :=
    (SheafOfModules.isFinitePresentation (family p T).ringCatSheaf).prop_of_iso e hfp
  refine ⟨hfp',
    ⟨Z, i, N, hi, hf, ⟨e' ≪≫ e⟩⟩, fun y ↦ ?_⟩
  obtain ⟨V, ι, hι, hy, ⟨e''⟩⟩ := hlf y
  have := hι
  exact ⟨V, ι, hι, hy, ⟨(Scheme.Modules.restrictFunctor ι).mapIso
    ((Scheme.Modules.pushforward (pullback.snd p T.hom)).mapIso e.symm) ≪≫ e''⟩⟩

/-- `IsLocallyFreeWithRank r` is invariant under isomorphism. -/
theorem isLocallyFreeWithRank_of_iso {Y : Scheme.{u}} {r : Y → ℕ} {M M' : Y.Modules}
    (e : M ≅ M') (h : IsLocallyFreeWithRank r M) : IsLocallyFreeWithRank r M' := fun y ↦ by
  obtain ⟨V, ι, hι, hy, ⟨e'⟩⟩ := h y
  exact ⟨V, ι, hι, hy, ⟨(Scheme.Modules.restrictFunctor ι).mapIso e.symm ≪≫ e'⟩⟩

/-- A free sheaf of finite rank is finitely presented. -/
theorem isFinitePresentation_free {Y : Scheme.{u}} (I : Type u) [Finite I] :
    SheafOfModules.IsFinitePresentation.{u, u, u} (R := Y.ringCatSheaf)
      (SheafOfModules.free I) := by
  let P : (SheafOfModules.free (R := Y.ringCatSheaf) I).Presentation :=
    SheafOfModules.presentationOfIsCokernelFree (ι := PEmpty) 0 (𝟙 _)
      (by simp only [Category.comp_id]) (CokernelCofork.IsColimit.ofId _ rfl)
  constructor
  refine ⟨P.quasicoherentData, ?_⟩
  constructor
  intro i
  constructor
  · constructor
    exact inferInstanceAs (Finite I)
  · constructor
    exact inferInstanceAs (Finite PEmpty)

/-- The free sheaf of modules on the empty type is zero. -/
theorem isZero_free_empty {Y : Scheme.{u}} :
    IsZero (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 0))) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun i ↦ i.down.elim0

/-- Degenerate case: the zero sheaf is in `Coh^0(T)`, with length `0`.
Catalogue: rt-con-stack-torsion-sheaves-curve. -/
theorem isTorsionFamily_of_isZero {M : (family p T).Modules} (hM : IsZero M) :
    IsTorsionFamily p T (fun _ ↦ 0) M := by
  refine ⟨(SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso
    ((isZero_free_empty (Y := family p T)).iso hM) (isFinitePresentation_free _),
    ⟨∅, Scheme.emptyTo _, 0, inferInstance, inferInstance,
    ⟨(Functor.map_isZero _ (isZero_zero _)).iso hM⟩⟩, fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩,
    ⟨IsZero.iso ?_ isZero_free_empty⟩⟩⟩
  exact Functor.map_isZero _ (Functor.map_isZero _ hM)

/-- Exclusion: the zero sheaf has length `0` wherever `T` has a point; it is in no `Coh^ℓ`,
`ℓ ≥ 1`. Catalogue: rt-con-stack-torsion-sheaves-curve. -/
theorem not_isTorsionFamily_of_isZero {len : T.left → ℕ} {M : (family p T).Modules}
    (hM : IsZero M) (t : T.left) (ht : len t ≠ 0) : ¬ IsTorsionFamily p T len M := by
  rintro ⟨-, -, h⟩
  obtain ⟨V, ι, hι, ⟨v, -⟩, ⟨e⟩⟩ := h t
  have hz : IsZero (SheafOfModules.free (R := V.ringCatSheaf) (ULift.{u} (Fin (len t)))) :=
    (Functor.map_isZero (Scheme.Modules.restrictFunctor ι)
      (Functor.map_isZero _ hM)).of_iso e.symm
  have hu : IsZero (SheafOfModules.unit V.ringCatSheaf) := by
    let i : ULift.{u} (Fin (len t)) := ULift.up ⟨0, Nat.pos_of_ne_zero ht⟩
    have : IsSplitMono (SheafOfModules.ιFree (R := V.ringCatSheaf) i) :=
      ⟨⟨⟨Sigma.desc fun _ ↦ 𝟙 _, Sigma.ι_desc _ _⟩⟩⟩
    exact hz.of_mono (SheafOfModules.ιFree i)
  have : Nonempty (⊤ : V.Opens) := ⟨⟨v, trivial⟩⟩
  have h1 := congr(Scheme.Modules.Hom.app $(hu.eq_of_src
    (𝟙 (SheafOfModules.unit V.ringCatSheaf : V.Modules)) 0) ⊤ (1 : Γ(V, ⊤)))
  erw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h1
  exact one_ne_zero (α := Γ(V, ⊤)) h1

/-- A torsion family is finite over `T`: the pushforward of a sheaf on a closed `Z` finite over `T`.
Catalogue: rt-con-stack-torsion-sheaves-curve. -/
theorem isTorsionFamily_finite_support {len : T.left → ℕ} {M : (family p T).Modules}
    (h : IsTorsionFamily p T len M) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ family p T) (N : Z.Modules), IsClosedImmersion i ∧
      IsFinite (i ≫ pullback.snd p T.hom) ∧ Nonempty ((Scheme.Modules.pushforward i).obj N ≅ M) :=
  h.2.1

/-- Every torsion family, of any length (not only length `0`), is an object of `Coh(T)`.
Catalogue: rt-con-stack-torsion-sheaves-curve. -/
theorem torsionSheaves_mk {len : T.left → ℕ} {M : (family p T).Modules}
    (h : IsTorsionFamily p T len M) : ∃ c : TorsionSheaves p T, c.obj = M :=
  ⟨⟨M, len, h⟩, rfl⟩

/-- `F_1 ≅ F_1 / F_0`, since `F_0 = 0`. -/
def stepOneIso (F : Flag p T n) : cokernel (F.incl 0) ≅ F.step 1 :=
  cokernelIsoOfEq (F.bot.eq_of_src _ 0) ≪≫ cokernelZeroIsoTarget

/-- A flag stops at `n`: `F_n ≅ F_{n+1}`.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
theorem flag_stable (F : Flag p T n) : Nonempty (F.step n ≅ F.step (n + 1)) :=
  ⟨@asIso _ _ _ _ (F.incl n) (F.stable n le_rfl)⟩

/-- For `n = 2`, naive `Q`: `Ω^1 ⊠ O_T` embeds in the line subbundle `F_1` (FGKV's `F_{n-1}`).
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
theorem naiveQ_two_sub (q : NaiveQ p T Ω 2) :
    ∃ s : family.const p T (Ω 1) ⟶ q.flag.step 1, Mono s := by
  have := q.sec_mono 0 (by norm_num)
  exact ⟨q.sec 0 ≫ (stepOneIso q.flag).hom, inferInstance⟩

/-- For `n = 1`, a point of naive `Q` gives `s : O ⊠ Ω^0 ↪ L`, torsion cokernel (`ν` to `M''_1`).
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
theorem naiveQ_one (q : NaiveQ p T Ω 1) : ∃ s : family.const p T (Ω 0) ⟶ q.flag.step 1,
    Mono s ∧ ∃ len, IsTorsionFamily p T len (cokernel s) := by
  have := q.sec_mono 0 (by norm_num)
  obtain ⟨len, h⟩ := q.sec_quot 0 (by norm_num)
  exact ⟨q.sec 0 ≫ (stepOneIso q.flag).hom, inferInstance, len,
    isTorsionFamily_of_iso h (cokernelCompIsIso _ _).symm⟩

/-- For `n = 2`, FGV's `Q̃`: the line subbundle is `M^0_1 ≅ Ω^{n-1} = Ω^1`.
Catalogue: rt-con-flagged-modification-stack-q. -/
theorem flaggedModification_two_sub (q : FlaggedModification p T Ω 2) :
    Nonempty (family.const p T (Ω 1) ≅ q.flag.step 1) :=
  ⟨q.flag.gr 0 (by norm_num) ≪≫ stepOneIso q.flag.toFlag⟩

/-- The flag of `M^0` is full of length exactly `n`: `M^0 = F_n ≅ F_{n+1}`.
Catalogue: rt-con-flagged-modification-stack-q. -/
theorem flaggedModification_flag_stable (q : FlaggedModification p T Ω n) :
    Nonempty (q.flag.step n ≅ q.flag.step (n + 1)) :=
  flag_stable q.flag.toFlag

/-- `α(q) = 0` exactly when `β : M^0 → M` is an isomorphism.
Catalogue: rt-con-flagged-modification-stack-q. -/
theorem isZero_alpha_iff (q : FlaggedModification p T Ω n) : IsZero q.alpha ↔ IsIso q.emb := by
  have := q.emb_mono
  refine ⟨fun h ↦ ?_, fun _ ↦ isZero_cokernel_of_epi q.emb⟩
  have := Preadditive.epi_of_isZero_cokernel q.emb h
  exact isIso_of_mono_of_epi q.emb

/-- `α` lands in `Coh(T)`: `M / Im β` is a torsion family.
Catalogue: rt-con-morphism-q-coh-n. -/
theorem alpha_mem (q : FlaggedModification p T Ω n) :
    ∃ c : TorsionSheaves p T, c.obj = q.alpha :=
  ⟨⟨q.alpha, q.quot⟩, rfl⟩

/-- On FGKV's `Q̃`, `α(q) = L / Im s` vanishes exactly when `s : J → L` is an isomorphism.
Catalogue: rt-con-morphism-q-coh-n. -/
theorem laumonQ_isZero_alpha_iff (q : LaumonQ p T Ω n) :
    IsZero q.alpha ↔ IsIso q.emb :=
  isZero_alpha_iff q.toFlaggedModification

/-- For `n = 2`, FGKV's `Q̃`: `J_1 ≅ Ω^1` and `J_0 / J_1 ≅ Ω^0` (ascending: `F_1`, `F_2/F_1`).
Catalogue: rt-con-laumon-s-stack-q. -/
theorem laumonQ_two (q : LaumonQ p T Ω 2) : Nonempty (family.const p T (Ω 1) ≅ q.flag.step 1) ∧
    Nonempty (family.const p T (Ω 0) ≅ cokernel (q.flag.incl 1)) :=
  ⟨flaggedModification_two_sub q.toFlaggedModification, ⟨q.flag.gr 1 (by norm_num)⟩⟩

/-- On FGKV's `Q̃` both `L` and `J` are rank-`n` bundles.
Catalogue: rt-con-laumon-s-stack-q. -/
theorem laumonQ_ranks (q : LaumonQ p T Ω n) : IsLocallyFreeWithRank (fun _ ↦ n) q.sheaf ∧
    IsLocallyFreeWithRank (fun _ ↦ n) (q.flag.step n) :=
  ⟨q.sheaf_rank, q.bundle_rank⟩

/-- `α` is functorial on the groupoid of FGV's `Q̃`: an isomorphism `q ≅ q'` gives `α(q) ≅ α(q')`.
Catalogue: rt-con-morphism-q-coh-n. -/
theorem alpha_iso_of_hom {q q' : FlaggedModification p T Ω n} (φ : q ⟶ q') :
    Nonempty (q.alpha ≅ q'.alpha) :=
  ⟨cokernel.mapIso q.emb q'.emb
    (Flag.Hom.iso (OmegaFlag.Hom.flag (FlaggedModification.Hom.flag φ)) n)
    (FlaggedModification.Hom.sheaf φ) (FlaggedModification.Hom.emb_comm φ)⟩

/-- The zero flag of length `0`. -/
def zeroFlag : Flag p T 0 where
  step _ := 0
  incl _ := 0
  mono _ := mono_of_source_iso_zero _ (Iso.refl _)
  bot := isZero_zero _
  stable _ _ := ⟨0, (isZero_zero _).eq_of_src _ _, (isZero_zero _).eq_of_src _ _⟩

/-- The zero sheaf is locally free of rank `0`. -/
theorem isLocallyFreeWithRank_zero : IsLocallyFreeWithRank (fun _ ↦ 0)
    (0 : (family p T).Modules) := fun y ↦
  ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩,
    ⟨IsZero.iso (Functor.map_isZero _ (isZero_zero _)) isZero_free_empty⟩⟩

/-- Degenerate case: the point of FGKV's `Q̃` (hence of FGV's) at `n = 0`, for any `p`, `T`, `Ω`:
zero flag, `L = J = 0`, `s = 0`.
Catalogue: rt-con-laumon-s-stack-q.
Catalogue: rt-con-flagged-modification-stack-q. -/
def laumonQZero : LaumonQ p T Ω 0 where
  sheaf := 0
  sheaf_fp := (isTorsionFamily_of_isZero (p := p) (T := T) (isZero_zero _)).1
  flag := { zeroFlag with gr := fun _ h ↦ absurd h (Nat.not_lt_zero _) }
  bundle_rank := isLocallyFreeWithRank_zero
  emb := 0
  emb_mono := mono_of_source_iso_zero _ (Iso.refl _)
  quot := ⟨_, isTorsionFamily_of_isZero (isZero_cokernel_of_epi _)⟩
  sheaf_rank := isLocallyFreeWithRank_zero

/-- Degenerate case: the point of naive `Q` at `n = 0`, for any `p`, `T`, `Ω`: zero flag, `L = 0`,
no sections.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
def naiveQZero : NaiveQ p T Ω 0 where
  flag := zeroFlag
  top_rank := isLocallyFreeWithRank_zero
  gr_rank _ h := absurd h (Nat.not_lt_zero _)
  sec _ := 0
  sec_mono _ h := absurd h (Nat.not_lt_zero _)
  sec_quot _ h := absurd h (Nat.not_lt_zero _)

/-- The sub of the `j`-th extension is induced by `F_{j+1} ⊂ F_{j+2}`.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem omegaFlag_ext_fst (F : OmegaFlag p T Ω n) (j : ℕ) (h : j + 1 < n) :
    cokernel.π (F.incl j) ≫ (F.gr j (by omega)).inv ≫ (F.succExtension j h).1 =
      F.incl (j + 1) ≫ cokernel.π (F.incl j ≫ F.incl (j + 1)) := by
  simp only [OmegaFlag.succExtension, cokernel.map, Category.id_comp, Iso.inv_hom_id_assoc,
      cokernel.π_desc]

/-- The `j`-th extension is a complex: `Ω^{n-1-j} → F_{j+2}/F_j → Ω^{n-2-j}` composes to `0`. -/
theorem omegaFlag_ext_comp (F : OmegaFlag p T Ω n) (j : ℕ) (h : j + 1 < n) :
    (F.succExtension j h).1 ≫ (F.succExtension j h).2 = 0 := by
  rw [← cancel_epi (F.gr j (by omega)).inv, comp_zero]
  apply coequalizer.hom_ext
  simp only [coequalizer_as_cokernel, OmegaFlag.succExtension, Category.assoc, Iso.inv_hom_id_assoc,
      cokernel.π_desc_assoc, Category.id_comp, cokernel.condition_assoc, zero_comp, comp_zero]

/-- The first extension `Ω^{n-1} ↪ F_2 ↠ Ω^{n-2}` is short exact (here `F_0 = 0`). -/
theorem omegaFlag_ext_zero_shortExact (F : OmegaFlag p T Ω n) (h : 0 + 1 < n) :
    (ShortComplex.mk _ _ (omegaFlag_ext_comp F 0 h)).ShortExact := by
  have := F.mono 1
  have h₀ : IsIso (cokernel.π (F.incl 0)) := by
    rw [F.bot.eq_of_src (F.incl 0) 0]; infer_instance
  have h₂ : IsIso (cokernel.π (F.incl 0 ≫ F.incl 1)) := by
    rw [F.bot.eq_of_src (F.incl 0 ≫ F.incl 1) 0]; infer_instance
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (F.gr 0 (by omega) ≪≫ (asIso (cokernel.π (F.incl 0))).symm)
    (asIso (cokernel.π (F.incl 0 ≫ F.incl 1))).symm (F.gr 1 h) ?_ ?_).symm
    (ShortComplex.ShortExact.mk' (S := ShortComplex.mk _ _ (cokernel.condition (F.incl 1)))
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance
      inferInstance)
  · simp only [OmegaFlag.succExtension, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
    congr 1
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    simp only [Nat.reduceAdd, cokernel.map, cokernel.π_desc]
  · simp only [OmegaFlag.succExtension, Iso.symm_hom, asIso_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [IsIso.inv_comp_eq]
    simp only [Nat.reduceAdd, cokernel.map, Category.id_comp, cokernel.π_desc]

/-- The shift of `HL^d_0` is `0` (Laumon's convention), e.g. for `d = 3`.
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
theorem shift_three_zero : HeckeLaumon.shift 3 0 = 0 := by simp only [HeckeLaumon.shift, ↓reduceIte]

/-- The shift of `HL^1_1` is `d(n+1) = 2`, and of `HL^2_3` it is `8`.
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
theorem shift_values : HeckeLaumon.shift 1 1 = 2 ∧ HeckeLaumon.shift 2 3 = 8 := by
  simp only [HeckeLaumon.shift, one_ne_zero, ↓reduceIte, Nat.reduceAdd, one_mul,
      OfNat.ofNat_ne_zero, Nat.reduceMul, and_self]

variable {coh : (family p T).Modules → Prop} {d : ℕ}

/-- `h→(M' ⊂ M)` has zero torsion part exactly when `M' = M`.
Catalogue: rt-con-hecke-laumon-stack-hl-d-n-hecke-laumon-functor. -/
theorem isZero_hRight_fst_iff (h : HeckeLaumon p T coh d) :
    IsZero h.hRight.1.obj ↔ IsIso h.emb := by
  have := h.emb_mono
  refine ⟨fun hz ↦ ?_, fun _ ↦ isZero_cokernel_of_epi h.emb⟩
  have := Preadditive.epi_of_isZero_cokernel h.emb hz
  exact isIso_of_mono_of_epi h.emb

/-- The `M_0` of a point of `Coh~_{k,≤ℓ}` is a rank-`k` bundle.
Catalogue: rt-con-resolution-stack-coh-k-coh-k-morphism-r. -/
theorem cohResolution_sub_rank {k ℓ : ℕ} (q : CohResolution p T k ℓ) :
    IsLocallyFreeWithRank (fun _ ↦ k) q.sub :=
  q.sub_mem

/-- `r(q)` contains a rank-`k` bundle with quotient in `Coh^ℓ_0(T)`.
Catalogue: rt-con-resolution-stack-coh-k-coh-k-morphism-r. -/
theorem r_resolution {k ℓ : ℕ} (q : CohResolution p T k ℓ) :
    ∃ e : q.sub ⟶ q.r, Mono e ∧ IsTorsionFamily p T (fun _ ↦ ℓ) (cokernel e) :=
  ⟨q.emb, q.emb_mono, q.quot⟩

/-- For `ℓ ≥ 1` and `T` nonempty, `M_0 → r(q)` is never an isomorphism: `r(q) ≠ M_0`.
Catalogue: rt-con-resolution-stack-coh-k-coh-k-morphism-r. -/
theorem cohResolution_emb_not_isIso {k ℓ : ℕ} (q : CohResolution p T k ℓ) (hℓ : ℓ ≠ 0)
    (t : T.left) : ¬ IsIso (q.emb : q.sub ⟶ q.r) := fun _ ↦
  not_isTorsionFamily_of_isZero (isZero_cokernel_of_epi q.emb) t hℓ q.quot

/-- The square of `(HL^d_n)'` commutes: `ϱ_n` of the `E0n`-point is `M'`, the `Coh_n`-part of `h→`.
Catalogue: rt-con-restricted-hecke-laumon-stack-e0n. -/
theorem restricted_compat {E : Type} [Groupoid.{0} E]
    {ρ : E ⥤ ObjectProperty.FullSubcategory coh} (h : RestrictedHeckeLaumon (d := d) ρ) :
    Nonempty ((ρ.obj h.pt).obj ≅ h.hRight.2.obj) :=
  ⟨h.iso⟩

/-- The lift of a point of `HL^d_n` along `ϱ = 𝟭 : Coh_n → Coh_n`, with `Coh_n(T)` the groupoid
`Core` of `Coh_n`-sheaves and `ϱ` its inclusion. -/
def liftId (h : HeckeLaumon p T coh d) :
    RestrictedHeckeLaumon (d := d) (Core.inclusion (ObjectProperty.FullSubcategory coh)) :=
  { h with pt := ⟨⟨h.sub, h.sub_mem⟩⟩, iso := Iso.refl _ }

/-- Base change along `id : Coh_n → Coh_n` loses nothing: every point of `HL^d_n` lifts.
Catalogue: rt-con-restricted-hecke-laumon-stack-e0n. -/
theorem restricted_id_surj (h : HeckeLaumon p T coh d) :
    ∃ h' : RestrictedHeckeLaumon (d := d) (Core.inclusion (ObjectProperty.FullSubcategory coh)),
      h'.toHeckeLaumon = h :=
  ⟨liftId h, rfl⟩

/-- `-𝟙 : M ≅ M`. -/
def negIso {C : Type*} [Category C] [Preadditive C] (M : C) : M ≅ M where
  hom := -𝟙 M
  inv := -𝟙 M
  hom_inv_id := by simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, Category.id_comp]
  inv_hom_id := by simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, Category.id_comp]

/-- The automorphism `(-1, -1)` of a point `M' ⊂ M` of `HL^d_n`. -/
def heckeNegAut (h : HeckeLaumon p T coh d) : h ⟶ h :=
  HeckeLaumon.Hom.mk (negIso _) (negIso _) (by
    simp only [negIso, Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id,
      Category.id_comp])

/-- Along `ϱ = 𝟭`, the automorphism `(-1, -1)` of a point of `HL^d_n` lifts to `(HL^d_n)'`, with
`-1` on the point of `E0n = Coh_n`: `(HL^d_n)'` keeps the automorphisms of `HL^d_n`.
Catalogue: rt-con-restricted-hecke-laumon-stack-e0n. -/
theorem restricted_id_neg_lifts (h : HeckeLaumon p T coh d) :
    ∃ φ : liftId h ⟶ liftId h, RestrictedHeckeLaumon.Hom.hl φ = heckeNegAut h :=
  ⟨RestrictedHeckeLaumon.Hom.mk (heckeNegAut h) ⟨ObjectProperty.isoMk _ (negIso h.sub)⟩
    ((Category.id_comp _).trans (Category.comp_id _).symm), rfl⟩

/-- `IntMod` is a fibre product, not a product: empty when `supp` and `sym` have disjoint images.
Catalogue: rt-def-intermediate-stack-intmod-d-n-d-action. -/
theorem intMod_isEmpty : IsEmpty (IntMod p T 0 (fun _ : Discrete PUnit.{1} ↦ true) (fun _ ↦ rfl)
    (fun _ ↦ false) (fun _ _ ↦ rfl)) :=
  ⟨fun y ↦ Bool.noConfusion y.eq⟩

/-- The transposition of `Σ_2` swaps the two points of `X^2`.
Catalogue: rt-def-intermediate-stack-intmod-d-n-d-action. -/
theorem intMod_swap {Mod Sym : Type} [Groupoid.{0} Mod] {supp : Mod → Sym}
    {hsupp : ∀ {m m' : Mod}, (m ⟶ m') → supp m = supp m'}
    {sym : (Fin 2 → (T ⟶ Over.mk p)) → Sym}
    {hsym : ∀ (σ : Equiv.Perm (Fin 2)) x, sym (x ∘ σ) = sym x}
    (y : IntMod p T 2 supp hsupp sym hsym) : (Equiv.swap (0 : Fin 2) 1 • y).pts 0 = y.pts 1 := by
  change y.pts ((Equiv.swap (0 : Fin 2) 1).symm 0) = y.pts 1
  simp only [Fin.isValue, Equiv.symm_swap, Equiv.swap_apply_left]

/-- The projection `IntMod^d_n → Mod^d_n` is faithful: a morphism is its `Mod^d_n`-part.
Catalogue: rt-def-intermediate-stack-intmod-d-n-d-action. -/
theorem intMod_hom_ext {Mod Sym : Type} [Groupoid.{0} Mod] {supp : Mod → Sym}
    {hsupp : ∀ {m m' : Mod}, (m ⟶ m') → supp m = supp m'}
    {sym : (Fin d → (T ⟶ Over.mk p)) → Sym}
    {hsym : ∀ (σ : Equiv.Perm (Fin d)) x, sym (x ∘ σ) = sym x}
    {y y' : IntMod p T d supp hsupp sym hsym} (φ ψ : y ⟶ y')
    (h : IntMod.Hom.mod φ = IntMod.Hom.mod ψ) : φ = ψ :=
  IntMod.Hom.ext h

/-- The functors `IntMod.permFunctor` form an action: `1` acts by `𝟭`, `σ τ` by `τ ⋙ σ`.
See more: gaitsgory-vanishing-conjecture, §1.7, prose (within proof of Proposition 1.8).
Catalogue: rt-def-intermediate-stack-intmod-d-n-d-action. -/
theorem intMod_permFunctor_one {Mod Sym : Type v} [Groupoid.{w} Mod] {supp : Mod → Sym}
    {hsupp : ∀ {m m' : Mod}, (m ⟶ m') → supp m = supp m'}
    {sym : (Fin d → (T ⟶ Over.mk p)) → Sym}
    {hsym : ∀ (σ : Equiv.Perm (Fin d)) x, sym (x ∘ σ) = sym x} :
    IntMod.permFunctor (supp := supp) (hsupp := hsupp) (hsym := hsym) 1 = 𝟭 _ := rfl

@[inherit_doc intMod_permFunctor_one]
theorem intMod_permFunctor_mul {Mod Sym : Type v} [Groupoid.{w} Mod] {supp : Mod → Sym}
    {hsupp : ∀ {m m' : Mod}, (m ⟶ m') → supp m = supp m'}
    {sym : (Fin d → (T ⟶ Over.mk p)) → Sym}
    {hsym : ∀ (σ : Equiv.Perm (Fin d)) x, sym (x ∘ σ) = sym x} (σ τ : Equiv.Perm (Fin d)) :
    IntMod.permFunctor (supp := supp) (hsupp := hsupp) (hsym := hsym) (σ * τ) =
      IntMod.permFunctor τ ⋙ IntMod.permFunctor σ := rfl

end LaumonSanity

namespace LaumonSanity

open Polynomial

/-- The affine line `𝔸¹_ℚ = Spec ℚ[t] → Spec ℚ`. -/
abbrev lineStructure : Spec (CommRingCat.of ℚ[X]) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- The test scheme `T = Spec ℚ` over itself. -/
abbrev basePoint : Over (Spec (CommRingCat.of ℚ)) := Over.mk (𝟙 _)

/-- The test scheme `Spec ℚ` is affine, so `β` is defined at its points. -/
instance : IsAffine basePoint.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℚ)))

/-- The rational point `t = a` of `𝔸¹_ℚ`, as a `T`-point of `X` over `S`. -/
def linePoint (a : ℚ) : basePoint ⟶ Over.mk lineStructure :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id ℚ) a))) <| by
    simp only [Over.mk_hom, basePoint]
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp only [algebraMap_eq, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, eval₂RingHom_comp_C,
        eq_ratCast, Rat.cast_eq_id, id_eq, CommRingCat.hom_id]

/-- `Mod^2_1(ℚ)` on `𝔸¹_ℚ`: the monic quadratics `f`, i.e. the modifications `(f) ⊂ O`, as a
discrete groupoid. -/
abbrev ModTwo : Type := Discrete {f : ℚ[X] // f.Monic ∧ f.natDegree = 2}

/-- The support `Mod^2_1 → X^(2)`: the multiset of rational roots of `f`, as points of `𝔸¹`. -/
def modSupp (f : ModTwo) : Multiset (basePoint ⟶ Over.mk lineStructure) :=
  f.as.1.roots.map linePoint

/-- The support of a point of `Mod^2_1` is invariant under its isomorphisms. -/
theorem modSupp_hom {f f' : ModTwo} (φ : f ⟶ f') : modSupp f = modSupp f' :=
  congrArg modSupp (Discrete.ext (Discrete.eq_of_hom φ))

/-- `X^2(T) → X^(2)(T)`: the unordered pair of points. -/
def symPair (x : Fin 2 → (basePoint ⟶ Over.mk lineStructure)) :
    Multiset (basePoint ⟶ Over.mk lineStructure) :=
  ∑ i, {x i}

/-- The unordered pair `X^2(T) → X^(2)(T)` is invariant under `Σ_2`. -/
theorem symPair_perm (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → (basePoint ⟶ Over.mk lineStructure)) :
    symPair (x ∘ σ) = symPair x :=
  Equiv.sum_comp σ fun i ↦ ({x i} : Multiset _)

/-- The modification `(t(t - 1)) ⊂ O` of `𝔸¹_ℚ`, of length 2 at `0` and `1`. -/
def modZeroOne : ModTwo :=
  ⟨⟨X * (X - C 1), by
    refine ⟨monic_X.mul (monic_X_sub_C 1), ?_⟩
    rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]⟩⟩

/-- A point of `IntMod^2_1` on `𝔸¹_ℚ`: the modification at `{0, 1}` with the ordering `(0, 1)`. -/
def intModZeroOne :
    IntMod lineStructure basePoint 2 modSupp modSupp_hom symPair symPair_perm where
  mod := modZeroOne
  pts := ![linePoint 0, linePoint 1]
  eq := by
    simp only [modSupp, modZeroOne, symPair, Fin.sum_univ_two]
    rw [roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)), roots_X, roots_X_sub_C]
    simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.map_singleton, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The swapped point `(1, 0)` differs from `(0, 1)`: the `Σ_2`-action on this point is free. -/
theorem intModZeroOne_swap_pts :
    (Equiv.swap (0 : Fin 2) 1 • intModZeroOne).pts 0 = linePoint 1 := by
  change ![linePoint 0, linePoint 1] ((Equiv.swap (0 : Fin 2) 1).symm 0) = linePoint 1
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Equiv.symm_swap,
      Equiv.swap_apply_left, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Evaluation at `t = 0`. -/
abbrev evZero : CommRingCat.of ℚ[X] ⟶ CommRingCat.of ℚ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- The origin `Spec ℚ → 𝔸¹_ℚ`. -/
abbrev origin : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of ℚ[X]) := Spec.map evZero

/-- `O_{Spec ℚ}`. -/
abbrev unitPt : (Spec (CommRingCat.of ℚ)).Modules :=
  SheafOfModules.unit (Spec (CommRingCat.of ℚ)).ringCatSheaf

/-- The skyscraper `k(0)` on `𝔸¹_ℚ`. -/
abbrev skyLine : (Spec (CommRingCat.of ℚ[X])).Modules :=
  (Scheme.Modules.pushforward origin).obj unitPt

/-- `Γ(𝔸¹, k(0))` as a `ℚ[t]`-module. -/
abbrev skyΓ : ModuleCat (CommRingCat.of ℚ[X]) :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℚ[X])).obj skyLine

/-- A section of `k(0)` is a section of `O_{Spec ℚ}`. -/
def toSec (m : skyΓ) : Γ(Spec (CommRingCat.of ℚ), ⊤) := m

/-- A section of `O_{Spec ℚ}` is a section of `k(0)`. -/
def ofSec (m : Γ(Spec (CommRingCat.of ℚ), ⊤)) : skyΓ := m

/-- `toSec` is injective. -/
theorem toSec_injective : Function.Injective toSec := fun _ _ h ↦ h

/-- `ℚ[t]` acts on `k(0)` through `t ↦ 0`. -/
theorem toSec_smul (r : ℚ[X]) (m : skyΓ) :
    toSec (r • m) = (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv (r.eval 0) * toSec m := by
  rw [show r • m = _ from Scheme.Modules.smul_Spec_def (M := skyLine) r m]
  have := Scheme.ΓSpecIso_inv_naturality evZero
  exact congr($this r * toSec m).symm

/-- The generator `1` of `k(0)`. -/
abbrev skyGens : Set skyΓ := {ofSec 1}

/-- The relation `t · 1 = 0`. -/
abbrev skyRels : Set (skyGens →₀ ℚ[X]) := {Finsupp.single ⟨ofSec 1, rfl⟩ X}

/-- `r ∈ ℚ[t]` kills the generator `1` of `k(0)` exactly when `r(0) = 0`. -/
theorem smul_one_eq_zero_iff (r : ℚ[X]) : r • ofSec 1 = 0 ↔ r.eval 0 = 0 := by
  rw [← toSec_injective.eq_iff, toSec_smul]
  change _ * 1 = (0 : Γ(Spec (CommRingCat.of ℚ), ⊤)) ↔ _
  rw [mul_one]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1

/-- `Γ(k(0))` is generated by `1` as a `ℚ[t]`-module. -/
theorem span_skyGens : Submodule.span ℚ[X] skyGens = ⊤ := by
  refine eq_top_iff.mpr fun m _ ↦ Submodule.mem_span_singleton.mpr
    ⟨C ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom (toSec m)), toSec_injective ?_⟩
  rw [toSec_smul, eval_C]
  change (Scheme.ΓSpecIso _).inv ((Scheme.ΓSpecIso _).hom (toSec m)) * 1 = _
  rw [mul_one, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]

/-- `Γ(k(0)) = ℚ[t] / (t)`: the relations are generated by `t · 1`. -/
theorem span_skyRels : Submodule.span ℚ[X] skyRels =
    LinearMap.ker (Finsupp.linearCombination ℚ[X] ((↑) : skyGens → skyΓ)) := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
      Finsupp.linearCombination_single, smul_one_eq_zero_iff, eval_X]
  · intro f hf
    rw [LinearMap.mem_ker, Finsupp.linearCombination_unique] at hf
    have h0 : (f default).eval 0 = 0 := (smul_one_eq_zero_iff _).1 hf
    obtain ⟨q, hq⟩ := (X_dvd_iff (f := f default)).mpr (by rwa [coeff_zero_eq_eval_zero])
    rw [Finsupp.unique_single f, hq, mul_comm, ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- The presentation `O --t--> O → k(0)^~ → 0` on `𝔸¹_ℚ`. -/
def skyPres : (tilde (R := CommRingCat.of ℚ[X]) skyΓ).Presentation :=
  presentationTilde _ skyGens span_skyGens skyRels span_skyRels

/-- `k(0)` on `𝔸¹_ℚ` is quasi-coherent: `Γ(k(0))^~ → k(0)` is an isomorphism. -/
theorem skyLine_isIso : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℚ[X]) skyLine) :=
  have : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℚ) unitPt) :=
    isIso_fromTildeΓ_iff.mpr ⟨_, ⟨tildeSelf⟩⟩
  isIso_fromTildeΓ_pushforward evZero _

/-- `k(0) ≅ Γ(k(0))^~`. -/
def skyTildeIso : tilde (R := CommRingCat.of ℚ[X]) skyΓ ≅ skyLine :=
  @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℚ[X]) skyLine) skyLine_isIso

/-- `X_T = 𝔸¹_ℚ ×_ℚ Spec ℚ`. -/
abbrev lineFamily : Scheme := family lineStructure basePoint

/-- `X_T ≅ 𝔸¹_ℚ`. -/
abbrev lineFst : lineFamily ⟶ Spec (CommRingCat.of ℚ[X]) :=
  pullback.fst lineStructure basePoint.hom

/-- `X_T → 𝔸¹_ℚ` is an isomorphism, since `T → S` is the identity. -/
instance : IsIso lineFst := by dsimp [lineFst]; infer_instance

/-- The presentation of `k(0)^~` restricted to `X_T`. -/
def skyPresF : ((tilde (R := CommRingCat.of ℚ[X]) skyΓ).restrict lineFst).Presentation :=
  Scheme.Modules.presentationRestrict lineFst skyPres

/-- `(ℚ[t] / (t))^~` restricted to `X_T` is finitely presented. -/
theorem skyRestrict_fp : SheafOfModules.IsFinitePresentation
    ((tilde (R := CommRingCat.of ℚ[X]) skyΓ).restrict lineFst) :=
  ⟨skyPresF.quasicoherentData, ⟨fun _ ↦ ⟨⟨inferInstanceAs (Finite skyGens)⟩,
    ⟨inferInstanceAs (Finite skyRels)⟩⟩⟩⟩

/-- The origin of `X_T`. -/
abbrev originF : Spec (CommRingCat.of ℚ) ⟶ lineFamily := origin ≫ inv lineFst

/-- The skyscraper `k(0) = i_* O_{Spec ℚ}` on `X_T`. -/
abbrev skyF : lineFamily.Modules := (Scheme.Modules.pushforward originF).obj unitPt

/-- `k(0)` on `𝔸¹`, restricted to `X_T`, is `k(0)` on `X_T`. -/
def skyIso : skyLine.restrict lineFst ≅ skyF :=
  (Scheme.Modules.restrictFunctor lineFst).mapIso
    ((Scheme.Modules.pushforwardCongr (by simp only [originF, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id])).app unitPt ≪≫
      ((Scheme.Modules.pushforwardComp originF lineFst).app unitPt).symm) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso lineFst).app skyF

/-- The skyscraper `k(0)` on `X_T` is finitely presented. -/
theorem skyF_fp : SheafOfModules.IsFinitePresentation (R := lineFamily.ringCatSheaf) skyF :=
  (SheafOfModules.isFinitePresentation lineFamily.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctor lineFst).mapIso skyTildeIso ≪≫ skyIso) skyRestrict_fp

/-- The origin is a section of `X_T → T`. -/
theorem originF_snd : originF ≫ pullback.snd lineStructure basePoint.hom = 𝟙 _ := by
  have h : pullback.snd lineStructure basePoint.hom = lineFst ≫ lineStructure := by
    have := pullback.condition (f := lineStructure) (g := basePoint.hom)
    simp only [basePoint, Over.mk_hom] at this
    exact this.symm
  rw [h, Category.assoc, IsIso.inv_hom_id_assoc, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp only [algebraMap_eq, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, eq_ratCast,
      Rat.cast_eq_id, id_eq, CommRingCat.hom_id]

/-- The origin `Spec ℚ → X_T` is a closed immersion. -/
instance : IsClosedImmersion originF := by
  have : IsClosedImmersion origin :=
    IsClosedImmersion.spec_of_surjective _ fun a ↦ ⟨C a, by simp only [ConcreteCategory.hom_ofHom,
        coe_evalRingHom, eval_C]⟩
  dsimp [originF]
  infer_instance

/-- `O ≅ O^1`. -/
def unitIsoFree (Y : Scheme.{0}) :
    (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≅ SheafOfModules.free (ULift.{0} (Fin 1)) where
  hom := (coproductUniqueIso fun _ : ULift.{0} (Fin 1) ↦ SheafOfModules.unit Y.ringCatSheaf).inv
  inv := (coproductUniqueIso fun _ : ULift.{0} (Fin 1) ↦ SheafOfModules.unit Y.ringCatSheaf).hom
  hom_inv_id := (coproductUniqueIso _).inv_hom_id
  inv_hom_id := (coproductUniqueIso _).hom_inv_id

/-- `k(0)` has length `1` over `T = Spec ℚ`. -/
theorem skyF_torsion : IsTorsionFamily lineStructure basePoint (fun _ ↦ 1) skyF := by
  refine ⟨skyF_fp, ⟨_, originF, unitPt, inferInstance, ?_, ⟨Iso.refl _⟩⟩,
    fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩, ⟨?_⟩⟩⟩
  · rw [originF_snd]; infer_instance
  · exact (Scheme.Modules.restrictFunctor (𝟙 _)).mapIso
      ((Scheme.Modules.pushforwardComp originF _).app unitPt ≪≫
        (Scheme.Modules.pushforwardCongr originF_snd).app unitPt ≪≫
        (Scheme.Modules.pushforwardId _).app unitPt) ≪≫
      Scheme.Modules.restrictUnitIso (𝟙 _) ≪≫ unitIsoFree _

/-- `O_{X_T}`. -/
abbrev unitF : lineFamily.Modules := SheafOfModules.unit lineFamily.ringCatSheaf

/-- `O_{X_T}` is a line bundle. -/
theorem unitF_rank : IsLocallyFreeWithRank (fun _ ↦ 1) unitF :=
  fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩, ⟨Scheme.Modules.restrictUnitIso _ ≪≫ unitIsoFree _⟩⟩

/-- `ϱ_1 : E^0_1 = pt → Coh_1`, `pt ↦ Ω^0 = O_{X_T}`. -/
def rhoOne : Discrete PUnit.{1} ⥤ ObjectProperty.FullSubcategory
    (IsLocallyFreeWithRank (Y := lineFamily) fun _ ↦ 1) :=
  (Functor.const _).obj ⟨unitF, unitF_rank⟩

/-- The point `(O ⊂ O ⊕ k(0), pt)` of `(HL^1_1)'` on `𝔸¹_ℚ`. -/
def restrictedHeckeLaumonOne : RestrictedHeckeLaumon (d := 1) rhoOne where
  sub := unitF
  sub_mem := unitF_rank
  sheaf := unitF ⊞ skyF
  emb := biprod.inl
  emb_mono := inferInstance
  quot := isTorsionFamily_of_iso skyF_torsion (cokernelBiprodInlIso).symm
  pt := ⟨PUnit.unit⟩
  iso := Iso.refl _

/-- The torsion part `h→` of this point is `k(0)`, nonzero: the modification is not trivial. -/
theorem restrictedHeckeLaumonOne_hRight :
    Nonempty (restrictedHeckeLaumonOne.hRight.1.obj ≅ skyF) :=
  ⟨cokernelBiprodInlIso⟩

/-- `O_{𝔸¹_ℚ}`, the input `Ω^i` for every `i`. -/
abbrev unitLine : (Spec (CommRingCat.of ℚ[X])).Modules :=
  SheafOfModules.unit (Spec (CommRingCat.of ℚ[X])).ringCatSheaf

/-- `O ⊠ O_T ≅ O_{X_T}`. -/
def constUnitIso : family.const lineStructure basePoint unitLine ≅ unitF :=
  ((Scheme.Modules.restrictFunctorIsoPullback lineFst).app unitLine).symm ≪≫
    Scheme.Modules.restrictUnitIso lineFst

/-- `O_{X_T}` is finitely presented. -/
theorem unitF_fp : SheafOfModules.IsFinitePresentation (R := lineFamily.ringCatSheaf) unitF :=
  (SheafOfModules.isFinitePresentation lineFamily.ringCatSheaf).prop_of_iso
    (unitIsoFree _).symm (isFinitePresentation_free _)

/-- The flag `0 ⊂ O = O = ⋯` of length `1` on `X_T`. -/
def unitFlag : Flag lineStructure basePoint 1 where
  step := fun | 0 => 0 | _ + 1 => unitF
  incl := fun | 0 => 0 | _ + 1 => 𝟙 _
  mono := fun | 0 => mono_of_source_iso_zero _ (Iso.refl _) | _ + 1 => inferInstance
  bot := isZero_zero _
  stable := fun | 0, h => absurd h (by norm_num) | _ + 1, _ => inferInstance

/-- `Ω^0 ⊠ O_T = O ≅ F_1 / F_0`. -/
def unitGrIso : family.const lineStructure basePoint unitLine ≅ cokernel (unitFlag.incl 0) :=
  constUnitIso ≪≫ (stepOneIso unitFlag).symm

/-- The `Ω`-flag `0 ⊂ O`, with `Ω^0 = O ≅ F_1`. -/
def unitOmegaFlag : OmegaFlag lineStructure basePoint (fun _ ↦ unitLine) 1 where
  toFlag := unitFlag
  gr j h := by
    obtain rfl : j = 0 := by omega
    exact unitGrIso

/-- The rank-1 point `L = O`, `s_0 = 1 : O → O` of naive `Q` on `𝔸¹_ℚ`.
Catalogue: rt-con-naive-stack-q-classifying-flagged-bundles. -/
def naiveQOne : NaiveQ lineStructure basePoint (fun _ ↦ unitLine) 1 where
  flag := unitFlag
  top_rank := unitF_rank
  gr_rank j h := by
    obtain rfl : j = 0 := by omega
    exact isLocallyFreeWithRank_of_iso (stepOneIso unitFlag).symm unitF_rank
  sec := fun | 0 => unitGrIso.hom | _ + 1 => 0
  sec_mono j h := by
    obtain rfl : j = 0 := by omega
    exact (inferInstance : Mono unitGrIso.hom)
  sec_quot j h := by
    obtain rfl : j = 0 := by omega
    exact ⟨_, isTorsionFamily_of_isZero (isZero_cokernel_of_epi unitGrIso.hom)⟩

/-- The rank-1 point `L = J = O`, `s = 𝟙` of FGKV's `Q̃` on `𝔸¹_ℚ`.
Catalogue: rt-con-laumon-s-stack-q. -/
def laumonQOne : LaumonQ lineStructure basePoint (fun _ ↦ unitLine) 1 where
  sheaf := unitF
  sheaf_fp := unitF_fp
  flag := unitOmegaFlag
  bundle_rank := unitF_rank
  emb := 𝟙 unitF
  emb_mono := ⟨fun g h w ↦ (Category.comp_id g).symm.trans (w.trans (Category.comp_id h))⟩
  quot := ⟨_, isTorsionFamily_of_isZero (isZero_cokernel_of_epi (𝟙 unitF))⟩
  sheaf_rank := unitF_rank

/-- At `laumonQOne`, `α = L / Im s = 0`.
Catalogue: rt-con-laumon-s-stack-q. -/
theorem laumonQOne_alpha : IsZero laumonQOne.alpha :=
  isZero_cokernel_of_epi (𝟙 unitF)

/-- At the point of FGV's `Q̃` underlying `laumonQOne`, `β : M^0 → M` is an isomorphism, so
`α = M / Im β` vanishes. Catalogue: rt-con-flagged-modification-stack-q. -/
theorem flaggedModificationOne_alpha : IsIso laumonQOne.toFlaggedModification.emb ∧
    IsZero laumonQOne.toFlaggedModification.alpha :=
  have : IsIso laumonQOne.toFlaggedModification.emb := inferInstanceAs (IsIso (𝟙 unitF))
  ⟨this, (isZero_alpha_iff _).2 this⟩

/-- The point `0 ⊂ k(0)` of FGV's `Q̃` at `n = 0` on `𝔸¹_ℚ`: zero flag, `M = k(0)`, `β = 0`. -/
def skyModification : FlaggedModification lineStructure basePoint (fun _ ↦ unitLine) 0 where
  sheaf := skyF
  sheaf_fp := skyF_fp
  flag := { zeroFlag with gr := fun _ h ↦ absurd h (Nat.not_lt_zero _) }
  bundle_rank := isLocallyFreeWithRank_zero
  emb := 0
  emb_mono := mono_of_source_iso_zero _ (Iso.refl _)
  quot := ⟨_, isTorsionFamily_of_iso skyF_torsion cokernelZeroIsoTarget.symm⟩

/-- `k(0)` is not locally free of rank `0`: near the origin its sections are `Γ(Spec ℚ, O) ≠ 0`. -/
theorem skyF_not_isLocallyFreeWithRank_zero : ¬ IsLocallyFreeWithRank (fun _ ↦ 0) skyF := by
  intro h
  let o : Spec (CommRingCat.of ℚ) := Classical.arbitrary _
  obtain ⟨V, ι, hι, ⟨v, hv⟩, ⟨e⟩⟩ := h (originF o)
  have hz : IsZero (skyF.restrict ι) := isZero_free_empty.of_iso e
  have : Nonempty (originF ⁻¹ᵁ (ι ''ᵁ ⊤)) := ⟨⟨o, ⟨v, trivial, hv⟩⟩⟩
  have h1 := congr(Scheme.Modules.Hom.app $(hz.eq_of_src (𝟙 _) 0) ⊤
    ((1 : Γ(Spec (CommRingCat.of ℚ), originF ⁻¹ᵁ (ι ''ᵁ ⊤))) : Γ(skyF.restrict ι, ⊤)))
  erw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h1
  exact one_ne_zero (α := Γ(Spec (CommRingCat.of ℚ), originF ⁻¹ᵁ (ι ''ᵁ ⊤))) h1

/-- Exclusion: FGKV's `Q̃` is a proper part of FGV's. At `n = 0` on `𝔸¹_ℚ`, `0 ⊂ k(0)` is a point
of FGV's `Q̃` whose `M = k(0)` is not locally free of rank `0`, so it is not a point of `LaumonQ`.
Catalogue: rt-con-laumon-s-stack-q. -/
theorem exists_flaggedModification_not_laumonQ :
    ∃ q : FlaggedModification lineStructure basePoint (fun _ ↦ unitLine) 0,
      ¬ IsLocallyFreeWithRank (fun _ ↦ 0) q.sheaf :=
  ⟨skyModification, skyF_not_isLocallyFreeWithRank_zero⟩

/-- The point `O ⊂ O ⊕ k(0)` of `Coh~_{1,≤1}` on `𝔸¹_ℚ`. -/
def cohResolutionOne : CohResolution lineStructure basePoint 1 1 :=
  restrictedHeckeLaumonOne.toHeckeLaumon

/-- At `cohResolutionOne`, `r = O ⊕ k(0)`, and `O → O ⊕ k(0)` is not an isomorphism.
Catalogue: rt-con-resolution-stack-coh-k-coh-k-morphism-r. -/
theorem cohResolutionOne_r :
    Nonempty (cohResolutionOne.r ≅ unitF ⊞ skyF) ∧ ¬ IsIso cohResolutionOne.emb :=
  ⟨⟨Iso.refl _⟩, cohResolution_emb_not_isIso _ one_ne_zero
    (Classical.arbitrary (Spec (CommRingCat.of ℚ)))⟩

end LaumonSanity
