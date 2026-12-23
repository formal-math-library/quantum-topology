import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Modification
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Polynomial.Div

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon ZeroObject

namespace ModificationSanity

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {n d : ℕ}

/-- A torsion family of length `len` is one up to isomorphism. -/
theorem isTorsionFamily_of_iso {len : T.left → ℕ} {M M' : (family p T).Modules}
    (h : IsTorsionFamily p T len M) (e : M ≅ M') : IsTorsionFamily p T len M' := by
  obtain ⟨hfp, ⟨Z, i, N, hi, hf, ⟨e'⟩⟩, hlf⟩ := h
  refine ⟨(SheafOfModules.isFinitePresentation (family p T).ringCatSheaf).prop_of_iso e hfp,
    ⟨Z, i, N, hi, hf, ⟨e' ≪≫ e⟩⟩, fun y ↦ ?_⟩
  obtain ⟨V, ι, hι, hy, ⟨e''⟩⟩ := hlf y
  exact ⟨V, ι, hι, hy, ⟨(Scheme.Modules.restrictFunctor ι).mapIso
    ((Scheme.Modules.pushforward (pullback.snd p T.hom)).mapIso e.symm) ≪≫ e''⟩⟩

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

/-- A locally free sheaf of rank `0` is zero. -/
theorem isZero_of_isLocallyFreeWithRank_zero {Y : Scheme.{u}} {M : Y.Modules}
    (h : IsLocallyFreeWithRank (fun _ ↦ 0) M) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  refine TopCat.Presheaf.section_ext ⟨M.presheaf, by exact M.isSheaf⟩ U _ _ fun y hy ↦ ?_
  obtain ⟨V, ι, hι, ⟨v, rfl⟩, ⟨e⟩⟩ := h y
  have hz : IsZero (M.restrict ι) := isZero_free_empty.of_iso e
  have h0 : ∀ x : Γ(M.restrict ι, ι ⁻¹ᵁ U), x = 0 := fun x ↦ by
    have h1 := congr(Scheme.Modules.Hom.app $(hz.eq_of_src (𝟙 _) 0) (ι ⁻¹ᵁ U) x)
    erw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h1
    exact h1
  have hv : ι v ∈ ι ''ᵁ ι ⁻¹ᵁ U := ⟨v, hy, rfl⟩
  rw [← M.presheaf.germ_res (homOfLE (ι.image_preimage_le U)) _ hv]
  simp only [ConcreteCategory.comp_apply]
  exact congrArg _ ((h0 _).trans (h0 _).symm)

/-- Pulling back the zero sheaf gives the zero sheaf. -/
theorem isZero_pullback {Y Z : Scheme.{u}} (f : Y ⟶ Z) {M : Z.Modules} (h : IsZero M) :
    IsZero ((Scheme.Modules.pullback f).obj M) :=
  Functor.map_isZero _ h

/-- The zero sheaf is a torsion family of length `0`. -/
theorem isTorsionFamily_of_isZero {M : (family p T).Modules} (hM : IsZero M) :
    IsTorsionFamily p T (fun _ ↦ 0) M := by
  refine ⟨(SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso
    ((isZero_free_empty (Y := family p T)).iso hM) (isFinitePresentation_free _),
    ⟨∅, Scheme.emptyTo _, 0, inferInstance, inferInstance,
    ⟨(Functor.map_isZero _ (isZero_zero _)).iso hM⟩⟩, fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩,
    ⟨IsZero.iso ?_ isZero_free_empty⟩⟩⟩
  exact Functor.map_isZero _ (Functor.map_isZero _ hM)

/-- The zero sheaf is a torsion family of no length `ℓ ≥ 1` at a point of `T`. -/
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

/-- Precomposing a form with the identity does nothing. -/
theorem precomp_id {Y : Scheme.{u}} {E N : Y.Modules} {i : ℕ} (κ : E.AlternatingHom N i) :
    κ.precomp (𝟙 E) = κ := by
  obtain ⟨app, nat⟩ := κ
  simp only [Scheme.Modules.AlternatingHom.precomp, Scheme.Modules.AlternatingHom.mk.injEq]
  funext U
  ext v
  rfl

/-- `β` is an embedding `h^←(m) ↪ h^→(m)` whose cokernel has length `d`.
Catalogue: rt-con-hecke-correspondence-stack-mod-n-d. -/
theorem exists_embedding_hLeft_hRight (m : LowerModification p T n d) :
    ∃ f : (LowerModification.hLeft.obj m).of.obj ⟶ (LowerModification.hRight.obj m).of.obj,
      Mono f ∧ IsTorsionFamily p T (fun _ ↦ d) (cokernel f) :=
  ⟨m.emb, m.emb_mono, m.quot⟩

/-- Over a nonempty `T`, `h^→(m)` is never zero when `d ≥ 1`.
Catalogue: rt-con-hecke-correspondence-stack-mod-n-d. -/
theorem not_isZero_hRight (t : T.left) (hd : d ≠ 0) (m : LowerModification p T n d) :
    ¬ IsZero (LowerModification.hRight.obj m).of.obj :=
  fun h ↦ not_isTorsionFamily_of_isZero (IsZero.of_epi (cokernel.π m.emb) h) t hd m.quot

/-- Over a nonempty `T`, no point of `Coh^d_0`, `d ≥ 1`, is the zero sheaf.
Catalogue: rt-def-stack-torsion-sheaves-coh-d-0-map-s-mod-d-n-coh-d-0. -/
theorem not_isZero_ofLength (t : T.left) (hd : d ≠ 0) (M : TorsionSheaves.OfLength p T d) :
    ¬ IsZero M.obj.obj :=
  fun h ↦ not_isTorsionFamily_of_isZero h t hd M.property

/-- `s` is `h^→` modulo `h^←`: the quotient maps `M'' → M''/M` commute with `s` of isomorphisms.
Catalogue: rt-def-stack-torsion-sheaves-coh-d-0-map-s-mod-d-n-coh-d-0. -/
theorem π_comp_quotient_map {m m' : LowerModification p T n d} (φ : m ⟶ m') :
    cokernel.π m.emb ≫ (LowerModification.quotient.map φ).hom.hom =
      (HeckeLaumon.Hom.sheaf φ).hom ≫ cokernel.π m'.emb :=
  cokernel.π_desc _ _ _

/-- Over a nonempty `T`, the last step `M_1 ⊂ M_2` of a point of `ItMod^2_n` is never an
isomorphism: every step has length `1`.
Catalogue: rt-def-stack-iterated-modifications-itmod-d-n. -/
theorem not_isIso_last_step (t : T.left) (y : IteratedModification p T n 2) :
    ¬ IsIso (y.flag.map' 1 2) := by
  intro h
  exact not_isTorsionFamily_of_isZero (isZero_cokernel_of_epi _) t one_ne_zero (y.step 1)

/-- For `d = 0`, `r(y)` is an isomorphism `M_0 = M_0`.
Catalogue: rt-def-stack-iterated-modifications-itmod-d-n. -/
theorem isIso_r_emb_zero (y : IteratedModification p T n 0) :
    IsIso (IteratedModification.r.obj y).emb := by
  change IsIso (y.flag.map' 0 0)
  rw [y.flag.map'_self 0]
  infer_instance

/-- For `d = 1`, `M''/M` of `r(y)` is a line bundle on the graph of `s̃(y)`.
Catalogue: rt-def-stack-iterated-modifications-itmod-d-n. -/
theorem exists_graph_cokernel_r_one (y : IteratedModification p T n 1) :
    ∃ L : T.left.Modules, IsLocallyFreeWithRank (fun _ ↦ 1) L ∧
      Nonempty ((Scheme.Modules.pushforward (Drinfeld.graph p T (y.supp 0))).obj L ≅
        cokernel (IteratedModification.r.obj y).emb) :=
  y.supp_spec 0

variable {L : ℕ → (family p T).Modules} {k : ℕ}

/-- The trivial modification `E = E`, of length `0`. -/
def trivialModification (q : Drinfeld.PluckerData p T L n k) : LowerModification p T n 0 :=
  ⟨⟨q.dual, q.dual_rank, q.dual, 𝟙 _, inferInstance,
    isTorsionFamily_of_isZero (isZero_cokernel_of_epi _)⟩, q.dual_rank⟩

/-- The trivial modification of a point `q` of `Q^0`, as a point of `Z^0`. -/
def trivialPoint {hn : 0 < n} (q : Drinfeld.PluckerData p T L n n)
    (hq : Drinfeld.PluckerData.IsDegreeZero L hn q) : HeckeZ p T n 0 L hn :=
  ⟨⟨q, hq⟩, trivialModification q, 𝟙 _⟩

/-- At the trivial modification of a point of `Q^0`, the forms `κ_i^* ∘ Λ^i β^*` are `κ` unchanged.
Catalogue: rt-con-morphism-q-hecke-modification-fiber-product-z-d-h-h. -/
theorem kappaRight_trivial {hn : 0 < n} (q : Drinfeld.PluckerData p T L n n)
    (hq : Drinfeld.PluckerData.IsDegreeZero L hn q) (i : ℕ) (hi : 0 < i) (hk : i ≤ n) :
    HeckeZ.kappaRight (trivialPoint q hq) i hi hk = q.kappa i hi hk := by
  have h1 : (trivialModification q).emb ≫
      (CoreHom.iso (𝟙 (Drinfeld.PluckerData.bundle.obj q))).inv.hom = 𝟙 q.dual :=
    Category.comp_id _
  exact (congrArg (q.kappa i hi hk).precomp h1).trans (precomp_id _)

/-- A point of `Z^d` gives `E'' ↪ E` (the dual of `M ↪ M''`) with cokernel of length `d`, and `E`
carries a point of `Q^0`.
Catalogue: rt-con-morphism-q-hecke-modification-fiber-product-z-d-h-h. -/
theorem exists_embedding_heckeZ {hn : 0 < n} (z : HeckeZ p T n d L hn) :
    Drinfeld.PluckerData.IsDegreeZero L hn z.left.obj ∧
      ∃ f : z.right.sub ⟶ z.left.obj.dual, Mono f ∧
        IsTorsionFamily p T (fun _ ↦ d) (cokernel f) := by
  let e : z.right.sheaf ≅ z.left.obj.dual :=
    (ObjectProperty.ι _).mapIso (CoreHom.iso z.hom).symm
  have := z.right.emb_mono
  exact ⟨z.left.property, z.right.emb ≫ e.hom, inferInstance,
    isTorsionFamily_of_iso z.right.quot (cokernel.mapIso _ _ (Iso.refl _) e (by simp))⟩

/-- `Q^0` contains every point whose `κ_n^*` is onto on sections over every open.
Catalogue: rt-con-morphism-q-hecke-modification-fiber-product-z-d-h-h. -/
theorem isDegreeZero_of_surjective {hn : 0 < n} (q : Drinfeld.PluckerData p T L n n)
    (h : ∀ V, Function.Surjective ((q.kappa n hn le_rfl).app V)) :
    Drinfeld.PluckerData.IsDegreeZero L hn q := fun _ ↦
  ⟨⊤, trivial, fun V _ _ ↦ by rw [Set.range_eq_univ.mpr (h V), Submodule.span_univ]⟩

/-- The cut excludes a point whose `κ_n^*` vanishes near a point `y` of `X_T` where `L_n` has
nonzero sections (`s_n` has a zero at `y`, so `deg M > 0`).
Catalogue: rt-con-morphism-q-hecke-modification-fiber-product-z-d-h-h. -/
theorem not_isDegreeZero_of_kappa_eq_zero {hn : 0 < n} (q : Drinfeld.PluckerData p T L n n)
    (y : family p T) (hL : ∀ V : (family p T).Opens, y ∈ V → Nontrivial Γ(L n, V))
    (h0 : ∀ V : (family p T).Opens, y ∈ V → (q.kappa n hn le_rfl).app V = 0) :
    ¬ Drinfeld.PluckerData.IsDegreeZero L hn q := fun hq ↦ by
  obtain ⟨U, hyU, hU⟩ := hq y
  obtain ⟨V, hV, hyV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (family p T).isBasis_affineOpens hyU
  have hspan := hU V hVU hV
  have := hL V hyV
  rw [h0 V hyV] at hspan
  refine top_ne_bot (eq_bot_iff.mpr (hspan.symm.le.trans (Submodule.span_le.mpr ?_)))
  rintro _ ⟨v, rfl⟩
  exact (Submodule.mem_bot _).mpr rfl

/-- A point of `Z` gives `M_k ↪ M'_k` with cokernel of length `a`, from the quotient `M_k` of `M`
to the subbundle `M'_k` of `M'`.
Catalogue: rt-con-stack-z-flagged-length-modifications-k-0-stratum-kpc. -/
theorem exists_embedding_kpcStratum {a : ℕ} (z : KpcStratum p T n k a) :
    ∃ f : z.left.left.of.obj.X₃ ⟶ z.right.of.obj.X₁,
      Mono f ∧ IsTorsionFamily p T (fun _ ↦ a) (cokernel f) := by
  let e₁ : z.left.left.of.obj.X₃ ≅ z.left.right.sub :=
    (ObjectProperty.ι _).mapIso (CoreHom.iso z.left.hom)
  let e₂ : z.left.right.sheaf ≅ z.right.of.obj.X₁ := (ObjectProperty.ι _).mapIso (CoreHom.iso z.hom)
  have := z.left.right.emb_mono
  exact ⟨e₁.hom ≫ z.left.right.emb ≫ e₂.hom, inferInstance,
    isTorsionFamily_of_iso z.left.right.quot (cokernel.mapIso _ _ e₁.symm e₂ (by simp))⟩

/-- In a point of `Z`, `M_{n-k} → M` is a monomorphism (`0 → M_{n-k} → M → M_k → 0` is exact).
Catalogue: rt-con-stack-z-flagged-length-modifications-k-0-stratum-kpc. -/
theorem mono_kpcStratum_f {a : ℕ} (z : KpcStratum p T n k a) : Mono z.left.left.of.obj.f :=
  z.left.left.of.property.1.mono_f

/-- Over a nonempty `T`, Kpc's `Z` at `k = 0` is empty for `a ≥ 1`: `Mod^a_0` would be a length-`a`
quotient of the rank-`0` bundle `M'_0 = 0`.
Catalogue: rt-con-stack-z-flagged-length-modifications-k-0-stratum-kpc. -/
theorem isEmpty_kpcStratum_zero (t : T.left) {n₁ a : ℕ} (ha : a ≠ 0) :
    IsEmpty (KpcStratum p T n₁ 0 a) :=
  ⟨fun z ↦ not_isTorsionFamily_of_isZero (IsZero.of_epi (cokernel.π z.left.right.emb)
    (isZero_of_isLocallyFreeWithRank_zero z.left.right.sheaf_rank)) t ha z.left.right.quot⟩

variable {coh : (family p T).Modules → Prop} {ω : X.Modules}

/-- A point `(M, s)` of `Coh'_n` with `M = 0` forces `Ω^{n-1} ⊠ O_T = 0` on every fibre `X_t`:
`s` is injective on each fibre.
Catalogue: rt-con-stack-coh-n-coherent-sheaves-pl-cker-type-section. -/
theorem isZero_of_isZero_forget (x : SectionedSheaves p T coh ω)
    (h : IsZero (SectionedSheaves.forget.obj x).of.obj) (t : T.left) :
    IsZero ((Scheme.Modules.pullback (family.fibreι p T t)).obj (family.const p T ω)) := by
  have := x.of.property t
  exact IsZero.of_mono ((Scheme.Modules.pullback (family.fibreι p T t)).map x.of.obj.hom)
    (isZero_pullback _ h)

/-- A section `s` vanishing on a fibre `X_t` where `Ω^{n-1} ⊠ O_T` does not is not a point of
`Coh'_n`, even when `s` is injective on `X_T` (e.g. `s = t · s_0` over `T = 𝔸¹`, at `t = 0`).
Catalogue: rt-con-stack-coh-n-coherent-sheaves-pl-cker-type-section. -/
theorem isZero_of_pullback_map_eq_zero (x : SectionedSheaves p T coh ω) (t : T.left)
    (h : (Scheme.Modules.pullback (family.fibreι p T t)).map x.of.obj.hom = 0) :
    IsZero ((Scheme.Modules.pullback (family.fibreι p T t)).obj (family.const p T ω)) := by
  have := x.of.property t
  rw [IsZero.iff_id_eq_zero, ← cancel_mono
    ((Scheme.Modules.pullback (family.fibreι p T t)).map x.of.obj.hom), h]
  simp

/-- `(Ω^{n-1} ⊠ O_T, id)` is a point of `Coh'_n` when `Ω^{n-1} ⊠ O_T ∈ Coh_n`, over it by `ϱ_n`.
Catalogue: rt-con-stack-coh-n-coherent-sheaves-pl-cker-type-section. -/
theorem exists_forget_eq (h : coh (family.const p T ω)) :
    ∃ x : SectionedSheaves p T coh ω,
      (SectionedSheaves.forget.obj x).of.obj = family.const p T ω := by
  let Y : ObjectProperty.FullSubcategory coh := ⟨family.const p T ω, h⟩
  let a : StructuredArrow (family.const p T ω) (ObjectProperty.ι coh) :=
    StructuredArrow.mk (Y := Y) (𝟙 (family.const p T ω))
  exact ⟨⟨⟨a, fun t ↦ (inferInstance : Mono
    ((Scheme.Modules.pullback (family.fibreι p T t)).map (𝟙 (family.const p T ω))))⟩⟩, rfl⟩

/-- The zero sheaf is torsion-free.
Catalogue: rt-con-stack-q-d-morphism-ev. -/
theorem isTorsionFree_zero : IsTorsionFree p T (0 : (family p T).Modules) :=
  fun _ f hf _ ↦ by exact IsZero.of_mono f (isZero_zero _)

/-- A nonzero torsion family is not torsion-free.
Catalogue: rt-con-stack-q-d-morphism-ev. -/
theorem not_isTorsionFree_of_isTorsionFamily {len : T.left → ℕ} {M : (family p T).Modules}
    (h : IsTorsionFamily p T len M) (hM : ¬ IsZero M) : ¬ IsTorsionFree p T M :=
  fun hf ↦ hM (hf M (𝟙 M) inferInstance ⟨len, h⟩)

variable {Ω : ℕ → X.Modules}

/-- Over a nonempty `T`, a point of `Q̂^d` with `M^0 = M` has `d = 0`.
Catalogue: rt-con-stack-q-d-morphism-ev. -/
theorem eq_zero_of_isHat_of_isIso (t : T.left) {q : FlaggedModification p T Ω n}
    (h : FlaggedModification.IsHat d q) [IsIso q.emb] : d = 0 := by
  by_contra hd
  exact not_isTorsionFamily_of_isZero (isZero_cokernel_of_epi q.emb) t hd h.1

/-- A point of `Q̂^d` has no nonzero torsion subfamily on any fibre `X_t` (over `T_t = Spec κ(t)`).
Catalogue: rt-con-stack-q-d-morphism-ev. -/
theorem isZero_of_isHat_of_mono {q : FlaggedModification p T Ω n}
    (h : FlaggedModification.IsHat d q) (t : T.left)
    {N : (family p (relativeModules.point t)).Modules}
    (f : N ⟶ (Scheme.Modules.pullback (family.fibreι p T t)).obj q.sheaf) [Mono f]
    {len : (relativeModules.point t).left → ℕ}
    (hN : IsTorsionFamily p (relativeModules.point t) len N) :
    IsZero N :=
  h.2.1 t N f inferInstance ⟨len, hN⟩

section Ev

variable {F : Type u} [Field F] {C B : Over (Spec (CommRingCat.of F))}
  [IsSmoothProjectiveCurve C.hom] [IsAffine B.left]

/-- On Laumon's `Q̃` (`M` a bundle), `ev` is FGKV's `β`.
Catalogue: rt-con-stack-q-d-morphism-ev. -/
theorem beta_eq_ev (q : LaumonQ C.hom B (ComplementaryLemmas.canonicalPower C) n) :
    q.beta = q.toFlaggedModification.ev :=
  rfl

/-- For `n = 1` the flag has no extensions and `ev = 0`.
Catalogue: rt-con-stack-q-d-morphism-ev. -/
theorem ev_eq_zero_one (q : FlaggedModification C.hom B (ComplementaryLemmas.canonicalPower C) 1) :
    q.ev = 0 := by
  rw [FlaggedModification.ev, OmegaFlag.sumClasses]
  exact Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)

end Ev

end ModificationSanity

namespace ModificationSanity.AffineLine

open Polynomial

/-- The base ring `ℚ`. -/
abbrev RA : CommRingCat.{0} := .of ℚ

/-- The coordinate ring `ℚ[t]` of `𝔸¹_ℚ`. -/
abbrev RB : CommRingCat.{0} := .of ℚ[X]

/-- The structure map `𝔸¹_ℚ → Spec ℚ`. -/
def pr : Spec RB ⟶ Spec RA := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- Evaluation at `t = 0`. -/
def ev0 : RB ⟶ RA := CommRingCat.ofHom Polynomial.constantCoeff

/-- The zero section `Spec ℚ → 𝔸¹_ℚ`. -/
def zeroSec : Spec RA ⟶ Spec RB := Spec.map ev0

theorem zeroSec_pr : zeroSec ≫ pr = 𝟙 _ := by
  rw [zeroSec, pr, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  simp [ev0]

/-- The test scheme `T = S`. -/
abbrev T0 : Over (Spec RA) := Over.mk (𝟙 _)

/-- The `T`-point `t = 0` of `X`. -/
def x0 : T0 ⟶ Over.mk pr := Over.homMk zeroSec (by simpa using zeroSec_pr)

/-- `X_T → X`, an isomorphism since `T = S`. -/
abbrev φ : family pr T0 ⟶ Spec RB := pullback.fst pr T0.hom

instance : IsIso T0.hom := inferInstanceAs (IsIso (𝟙 (Spec RA)))

instance : IsIso φ := inferInstance

theorem graph_fst : Drinfeld.graph pr T0 x0 ≫ φ = zeroSec :=
  pullback.lift_fst _ _ _

theorem graph_snd : Drinfeld.graph pr T0 x0 ≫ pullback.snd pr T0.hom = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- A morphism of modules injective on all sections is a monomorphism. -/
theorem mono_of_app_injective {Y : Scheme.{0}} {M N : Y.Modules} (f : M ⟶ N)
    (h : ∀ U, Function.Injective (f.app U)) : Mono f := by
  have : ∀ U, Mono (((Scheme.Modules.toPresheaf Y).map f).app U) := fun U ↦
    (AddCommGrpCat.mono_iff_injective _).2 (h U.unop)
  have : Mono ((Scheme.Modules.toPresheaf Y).map f) := NatTrans.mono_of_mono_app _
  exact (Scheme.Modules.toPresheaf Y).mono_of_mono_map this

/-- `ULift (Fin 1)`-indexed free module is the unit. -/
def unitIsoFree {Y : Scheme.{0}} : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≅
    (SheafOfModules.free (ULift.{0} (Fin 1)) : Y.Modules) :=
  (coproductUniqueIso (fun _ : ULift.{0} (Fin 1) ↦ SheafOfModules.unit Y.ringCatSheaf)).symm

theorem isLocallyFreeWithRank_unit {Y : Scheme.{0}} :
    IsLocallyFreeWithRank (fun _ ↦ 1) (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  fun y ↦ ⟨Y, 𝟙 Y, inferInstance, ⟨y, rfl⟩,
    ⟨(Scheme.Modules.restrictFunctorId.app _) ≪≫ unitIsoFree⟩⟩

theorem isLocallyFreeWithRank_of_iso {Y : Scheme.{0}} {r : Y → ℕ} {M M' : Y.Modules}
    (h : IsLocallyFreeWithRank r M) (e : M ≅ M') : IsLocallyFreeWithRank r M' := fun y ↦ by
  obtain ⟨V, ι, hι, hy, ⟨e'⟩⟩ := h y
  exact ⟨V, ι, hι, hy, ⟨(Scheme.Modules.restrictFunctor ι).mapIso e.symm ≪≫ e'⟩⟩

/-- Multiplication by `t` on `ℚ[t]`. -/
def tm : ModuleCat.of RB RB ⟶ ModuleCat.of RB RB :=
  ModuleCat.ofHom (LinearMap.mulLeft RB (X : ℚ[X]))

/-- `ℚ` as a `ℚ[t]`-module via `t ↦ 0`. -/
abbrev Mj : ModuleCat.{0} RB := (ModuleCat.restrictScalars ev0.hom).obj (ModuleCat.of RA RA)

/-- `b ↦ b(0)`, as a `ℚ[t]`-linear map. -/
def evl : RB →ₗ[RB] Mj := LinearMap.toSpanSingleton RB Mj (1 : ℚ)

theorem evl_eq_zero_iff (b : ℚ[X]) : evl b = 0 ↔ b.coeff 0 = 0 := by
  change ev0 b * (1 : ℚ) = (0 : ℚ) ↔ _
  simp [ev0]

theorem evl_surjective : Function.Surjective evl := fun a ↦
  ⟨C a, show ev0 (C a) * (1 : ℚ) = a from (mul_one _).trans coeff_C_zero⟩

theorem range_tm : LinearMap.range tm.hom = LinearMap.ker evl := by
  ext b
  simp only [LinearMap.mem_range, LinearMap.mem_ker, tm, ModuleCat.hom_ofHom,
    LinearMap.mulLeft_apply]
  rw [evl_eq_zero_iff, ← X_dvd_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- `coker(t) ≅ ℚ[t]/t ≅ ℚ`. -/
def cokTmIso : cokernel tm ≅ Mj :=
  ModuleCat.cokernelIsoRangeQuotient tm ≪≫ LinearEquiv.toModuleIso
    ((Submodule.quotEquivOfEq _ _ range_tm).trans
      (LinearMap.quotKerEquivOfSurjective evl evl_surjective))

theorem comapFun_id_injective {R : CommRingCat.{0}} {M N : ModuleCat R} (f : M ⟶ N)
    (hf : Function.Injective f) (y : PrimeSpectrum.Top R)
    (z w : StructureSheaf.Localizations M (y.comap (RingHom.id R)))
    (h : StructureSheaf.Localizations.comapFun f.hom y z =
      StructureSheaf.Localizations.comapFun f.hom y w) : z = w := by
  induction z using LocalizedModule.induction_on with
  | h a s =>
  induction w using LocalizedModule.induction_on with
  | h b t =>
  rw [StructureSheaf.Localizations.comapFun_mk, StructureSheaf.Localizations.comapFun_mk,
    LocalizedModule.mk_eq] at h
  rw [LocalizedModule.mk_eq]
  obtain ⟨u, hu⟩ := h
  refine ⟨⟨u.1, u.2⟩, hf ?_⟩
  change f.hom ((u : R) • (t : R) • a) = f.hom ((u : R) • (s : R) • b)
  simpa only [map_smul, Submonoid.smul_def, RingHom.id_apply] using hu

/-- `tilde` of an injective map is injective on sections. -/
theorem tilde_map_app_injective {R : CommRingCat.{0}} {M N : ModuleCat R} (f : M ⟶ N)
    (hf : Function.Injective f) (U) : Function.Injective ((tilde.map f).app U) := by
  intro a b h
  apply Subtype.ext
  funext y
  exact comapFun_id_injective f hf y.1 _ _ (congrFun (congrArg Subtype.val h) y)

/-- `Γ((Spec φ)_* S^~) ≅ S`, as an `R`-module. -/
def gammaPush {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj
      (tilde (ModuleCat.of S S))) ≅ (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S) :=
  ((TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤)).mapIso
    ((pushforwardCompModulesSpecToSheafIso φ).app (tilde (ModuleCat.of S S)))) ≪≫
  (ModuleCat.restrictScalars φ.hom).mapIso
    ((tilde.toTildeΓNatIso (R := S)).app (ModuleCat.of S S)).symm

/-- If `coker(f) ≅ S` as `R`-modules, then `coker(f^~) ≅ (Spec φ)_* O_{Spec S}`. -/
def cokTildeIso {R S : CommRingCat.{0}} (φ : R ⟶ S) {M N : ModuleCat R} (f : M ⟶ N)
    (e : cokernel f ≅ (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S)) :
    cokernel (tilde.map f) ≅
      (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde (ModuleCat.of S S)) :=
  (PreservesCokernel.iso (tilde.functor R) f).symm ≪≫ (tilde.functor R).mapIso e ≪≫
    (tilde.functor R).mapIso (gammaPush φ).symm ≪≫
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ _)
      (isIso_fromTildeΓ_pushforward φ (tilde (ModuleCat.of S S)))

/-- `t : O → O` on `𝔸¹_ℚ`, as `tilde` of `tm`. -/
abbrev tg : tilde (ModuleCat.of RB RB) ⟶ tilde (ModuleCat.of RB RB) := tilde.map tm

theorem tm_injective : Function.Injective tm := fun _ _ h ↦
  mul_right_injective₀ (X_ne_zero (R := ℚ)) h

/-- `L = O_T` on `T = Spec ℚ`. -/
abbrev LA : (Spec RA).Modules := tilde (ModuleCat.of RA RA)

/-- `coker(t : O → O) ≅ (t = 0)_* O_T` on `𝔸¹_ℚ`. -/
def cokTgIso : cokernel tg ≅ (Scheme.Modules.pushforward zeroSec).obj LA :=
  cokTildeIso ev0 tm cokTmIso

/-- `O_{X_T}`. -/
abbrev OF : (family pr T0).Modules := SheafOfModules.unit _

/-- `O_{X_T} ≅ φ^* O_X`. -/
def eF : OF ≅ (tilde (ModuleCat.of RB RB)).restrict φ :=
  (Scheme.Modules.restrictUnitIso φ).symm ≪≫
    (Scheme.Modules.restrictFunctor φ).mapIso (tildeSelf (R := RB)).symm

/-- Multiplication by `t` on `O_{X_T}`: the step `M_0 = t·O ⊂ O = M_1`. -/
def fl : OF ⟶ OF := eF.hom ≫ (Scheme.Modules.restrictFunctor φ).map tg ≫ eF.inv

instance : Mono fl := by
  have : Mono ((Scheme.Modules.restrictFunctor φ).map tg) :=
    mono_of_app_injective _ fun U ↦ tilde_map_app_injective tm tm_injective _
  dsimp only [fl]
  infer_instance

/-- `(t = 0)_* L ≅ φ_* (graph x_0)_* L`. -/
def pushIso : (Scheme.Modules.pushforward zeroSec).obj LA ≅
    (Scheme.Modules.pushforward φ).obj
      ((Scheme.Modules.pushforward (Drinfeld.graph pr T0 x0)).obj LA) :=
  (Scheme.Modules.pushforwardCongr graph_fst.symm).app LA ≪≫
    (Scheme.Modules.pushforwardComp (Drinfeld.graph pr T0 x0) φ).app LA

theorem fl_comp_eF : fl ≫ eF.hom = eF.hom ≫ (Scheme.Modules.restrictFunctor φ).map tg := by
  simp only [fl, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `coker(t) ≅ (graph x_0)_* O_T` on `X_T`. -/
def cokFlIso : cokernel fl ≅ (Scheme.Modules.pushforward (Drinfeld.graph pr T0 x0)).obj LA :=
  cokernel.mapIso fl ((Scheme.Modules.restrictFunctor φ).map tg) eF eF fl_comp_eF ≪≫
    (PreservesCokernel.iso (Scheme.Modules.restrictFunctor φ) tg).symm ≪≫
    (Scheme.Modules.restrictFunctor φ).mapIso (cokTgIso ≪≫ pushIso) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso φ).app
      ((Scheme.Modules.pushforward (Drinfeld.graph pr T0 x0)).obj LA)

theorem isClosedImmersion_graph : IsClosedImmersion (Drinfeld.graph pr T0 x0) := by
  have h : Drinfeld.graph pr T0 x0 = zeroSec ≫ inv φ := by rw [← graph_fst]; simp
  have : IsClosedImmersion zeroSec := IsClosedImmersion.spec_of_surjective ev0
    fun a ↦ ⟨C a, by simp [ev0]⟩
  rw [h]
  infer_instance

/-- `fl` between free modules of rank `1`. -/
def flFree : (SheafOfModules.free (ULift.{0} (Fin 1)) : (family pr T0).Modules) ⟶
    (SheafOfModules.free (ULift.{0} (Fin 1)) : (family pr T0).Modules) :=
  unitIsoFree.inv ≫ fl ≫ unitIsoFree.hom

theorem flFree_comp : flFree ≫ unitIsoFree.inv = unitIsoFree.inv ≫ fl := by
  unfold flFree
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem isFinitePresentation_cok : SheafOfModules.IsFinitePresentation (cokernel fl) := by
  let P : (cokernel flFree).Presentation :=
    SheafOfModules.presentationOfIsCokernelFree flFree (cokernel.π _) (cokernel.condition _)
      (cokernelIsCokernel _)
  have h : SheafOfModules.IsFinitePresentation (cokernel flFree) := by
    constructor
    refine ⟨P.quasicoherentData, ?_⟩
    constructor
    intro i
    constructor
    · constructor
      exact inferInstanceAs (Finite (ULift.{0} (Fin 1)))
    · constructor
      exact inferInstanceAs (Finite (ULift.{0} (Fin 1)))
  exact (SheafOfModules.isFinitePresentation.{0, 0, 0} _).prop_of_iso
    (cokernel.mapIso flFree fl unitIsoFree.symm unitIsoFree.symm flFree_comp) h

/-- `pr_{T*}(coker t) ≅ O_T`. -/
def prCokIso : (SheafOfModules.unit (Spec RA).ringCatSheaf : (Spec RA).Modules) ≅
    (Scheme.Modules.pushforward (pullback.snd pr T0.hom)).obj (cokernel fl) :=
  (tildeSelf (R := RA)).symm ≪≫ ((Scheme.Modules.pushforwardId (Spec RA)).app LA).symm ≪≫
    ((Scheme.Modules.pushforwardCongr graph_snd).app LA).symm ≪≫
    (Scheme.Modules.pushforwardComp (Drinfeld.graph pr T0 x0) (pullback.snd pr T0.hom)).app LA ≪≫
    (Scheme.Modules.pushforward (pullback.snd pr T0.hom)).mapIso cokFlIso.symm

theorem isTorsionFamily_cok : IsTorsionFamily pr T0 (fun _ ↦ 1) (cokernel fl) := by
  refine ⟨isFinitePresentation_cok, ⟨Spec RA, Drinfeld.graph pr T0 x0, LA,
    isClosedImmersion_graph, ?_, ⟨cokFlIso.symm⟩⟩,
    isLocallyFreeWithRank_of_iso isLocallyFreeWithRank_unit prCokIso⟩
  rw [graph_snd]
  exact (inferInstance : IsFinite (𝟙 (Spec RA)))

/-- The elementary modification `M_0 = t·O ⊂ O = M_1` on `X = 𝔸¹_ℚ` over `S = T = Spec ℚ`
(`n = d = 1`): `M_1/M_0 = O/t` is the skyscraper `(graph x_0)_* O_T` at the `T`-point `x_0 : t = 0`,
of length `1` over `T`; `s̃ = x_0`.
See more: gaitsgory-vanishing-conjecture, §1.7, prose (within proof of Proposition 1.8).
Catalogue: rt-def-stack-iterated-modifications-itmod-d-n. -/
def itMod : IteratedModification pr T0 1 1 where
  flag := ComposableArrows.mk₁ fl
  mono i j h := by
    fin_cases i <;> fin_cases j
    · rw [show homOfLE h = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      infer_instance
    · exact (inferInstance : Mono fl)
    · exact absurd h (by decide)
    · rw [show homOfLE h = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      infer_instance
  step i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact isTorsionFamily_cok
  quot := isTorsionFamily_cok
  left_rank := isLocallyFreeWithRank_unit
  right_rank := isLocallyFreeWithRank_unit
  supp _ := x0
  supp_spec i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨LA, isLocallyFreeWithRank_of_iso isLocallyFreeWithRank_unit (tildeSelf (R := RA)).symm,
      ⟨cokFlIso.symm⟩⟩

/-- The step `M_0 ⊂ M_1` of `itMod` is not an isomorphism (its cokernel has length `1`). -/
theorem not_isIso_itMod_flag_hom : ¬ IsIso itMod.flag.hom := fun _ ↦
  not_isTorsionFamily_of_isZero (isZero_cokernel_of_epi _)
    (⊥ : PrimeSpectrum ℚ) one_ne_zero itMod.quot

end ModificationSanity.AffineLine

