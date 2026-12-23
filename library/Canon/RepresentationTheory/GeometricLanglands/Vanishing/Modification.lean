import Canon.AlgebraicGeometry.Stack.BunG.Coherent
import Canon.RepresentationTheory.GeometricLanglands.DrinfeldCompactification
import Canon.RepresentationTheory.GeometricLanglands.Laumon.ExtClass
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Laumon
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Core

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- `κ ∘ Λ^i f : Λ^i E' → N` for `κ : Λ^i E → N` and `f : E' → E` (FGV's `s_i'' = Λ^i β ∘ s_i`).
See more: fgv-whittaker-patterns, p. 16, unnumbered.
Catalogue: rt-con-morphism-q-hecke-modification-fiber-product-z-d-h-h. -/
def Scheme.Modules.AlternatingHom.precomp {Y : Scheme.{u}} {E E' N : Y.Modules} {i : ℕ}
    (κ : E.AlternatingHom N i) (f : E' ⟶ E) : E'.AlternatingHom N i where
  app U := (κ.app U).compLinearMap
    { toFun := f.app U, map_add' := map_add _, map_smul' := Scheme.Modules.Hom.app_smul f }
  naturality {U V} h v := by
    have hn : ∀ x, f.app V (E'.presheaf.map (homOfLE h).op x) =
        E.presheaf.map (homOfLE h).op (f.app U x) := fun x ↦
      congrArg (fun g ↦ g x) (f.mapPresheaf.naturality (homOfLE h).op)
    change κ.app V (fun j ↦ f.app V (E'.presheaf.map (homOfLE h).op (v j))) = _
    simp only [hn]
    exact κ.naturality h _

namespace Laumon

variable {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S)

/-- `Bun_n(T)`: rank-`n` vector bundles on `X_T` and their isomorphisms.
See more: gaitsgory-recent-progress-bourbaki, §2.4.1.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-con-hecke-correspondence-stack-mod-n-d. -/
abbrev BundlePoints (n : ℕ) : Type (u + 1) :=
  Core (ObjectProperty.FullSubcategory (IsLocallyFreeWithRank (Y := family p T) fun _ ↦ n))

/-- `Coh^d_0(T)`: the length-`d` torsion families, cut out of `Coh_0(T)` (`TorsionSheaves`).
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-def-stack-torsion-sheaves-coh-d-0-map-s-mod-d-n-coh-d-0. -/
abbrev TorsionSheaves.OfLength (d : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun M : TorsionSheaves p T ↦ IsTorsionFamily p T (fun _ ↦ d) M.obj

/-- `ItMod^d_n(T)`: `M = M_0 ⊂ ⋯ ⊂ M_d = M''` with `M, M''` rank-`n` bundles and each `M_i/M_{i-1}`
of length `1`, supported on the graph of `s̃_i = supp i` (`M_i/M_{i-1} ≅ (graph x_i)_* L_i`, `L_i` a
line bundle on `T`);
See more: gaitsgory-vanishing-conjecture, §1.7, prose (within proof of Proposition 1.8).
Catalogue: rt-def-stack-iterated-modifications-itmod-d-n. -/
structure IteratedModification (n d : ℕ) : Type (u + 1) where
  /-- The flag `M_0 ⊂ ⋯ ⊂ M_d`. -/ flag : ComposableArrows (family p T).Modules d
  mono (i j : Fin (d + 1)) (h : i ≤ j) : Mono (flag.map (homOfLE h))
  step (i : Fin d) :
    IsTorsionFamily p T (fun _ ↦ 1) (cokernel (flag.map' i (i + 1) (Nat.le_succ _) i.2))
  quot : IsTorsionFamily p T (fun _ ↦ d) (cokernel flag.hom)
  left_rank : IsLocallyFreeWithRank (fun _ ↦ n) flag.left
  right_rank : IsLocallyFreeWithRank (fun _ ↦ n) flag.right
  /-- `s̃ : ItMod^d_n → X^d`. -/ supp : Fin d → (T ⟶ Over.mk p)
  supp_spec (i : Fin d) : ∃ L : T.left.Modules, IsLocallyFreeWithRank (fun _ ↦ 1) L ∧
    Nonempty ((Scheme.Modules.pushforward (Drinfeld.graph p T (supp i))).obj L ≅
      cokernel (flag.map' i (i + 1) (Nat.le_succ _) i.2))

/-- `Fl^{n₁,n₂}_n(T)`, `n = n₁ + n₂`: `0 → M₁ → M → M₂ → 0` exact on `X_T`, `M₁`, `M₂`, `M` of
ranks `n₁`, `n₂`, `n₁ + n₂` (the middle rank imposed, as the source's subscript `n`).
See more: gaitsgory-vanishing-conjecture, §A.7, unnumbered.
Catalogue: rt-con-stack-z-flagged-length-modifications-k-0-stratum-kpc. -/
abbrev ExtensionPoints (n₁ n₂ : ℕ) : Type (u + 1) :=
  Core (ObjectProperty.FullSubcategory fun E : ShortComplex (family p T).Modules ↦ E.ShortExact ∧
    IsLocallyFreeWithRank (fun _ ↦ n₁) E.X₁ ∧ IsLocallyFreeWithRank (fun _ ↦ n₂) E.X₃ ∧
    IsLocallyFreeWithRank (fun _ ↦ n₁ + n₂) E.X₂)

/-- `X_t → X_T`: the fibre of `X_T → T` over `t`, the base change of `Spec κ(t) → T`
(`T_t = Spec κ(t)` is `relativeModules.point t`).
See more: fgv-whittaker-patterns, §3, unnumbered (opening paragraph).
Catalogue: rt-con-stack-coh-n-coherent-sheaves-pl-cker-type-section. -/
def family.fibreι (t : T.left) : family p (relativeModules.point t) ⟶ family p T :=
  pullback.map _ _ _ _ (𝟙 X) (T.left.fromSpecResidueField t) (𝟙 S)
    (by simp only [Category.comp_id, Category.id_comp])
    (by simp only [Over.mk_left, Over.mk_hom, Category.comp_id])

/-- `Coh'_n(T)` (`coh` = `Coh_n(T)`, `Ω = Ω^{n-1}`): `(M, s : Ω^{n-1} ⊠ O_T → M)` with `s`
injective on every fibre `X_t` (its pullback along `X_t → X_T` a monomorphism); its core is the
groupoid of `T`-points. `Bun'_n` is `bundlePart`.
See more: fgv-whittaker-patterns, §3, unnumbered (opening paragraph).
Catalogue: rt-con-stack-coh-n-coherent-sheaves-pl-cker-type-section. -/
abbrev SectionedSheaves (coh : (family p T).Modules → Prop) (Ω : X.Modules) : Type (u + 1) :=
  Core (ObjectProperty.FullSubcategory fun x : StructuredArrow (family.const p T Ω)
    (ObjectProperty.ι coh) ↦
      ∀ t, Mono ((Scheme.Modules.pullback (family.fibreι p T t)).map x.hom))

/-- `M` is torsion-free: no nonzero subsheaf is a torsion family.
See more: fgv-whittaker-patterns, §4.3, unnumbered.
Catalogue: rt-con-stack-q-d-morphism-ev. -/
def IsTorsionFree (M : (family p T).Modules) : Prop :=
  ∀ (N : (family p T).Modules) (f : N ⟶ M), Mono f → (∃ len, IsTorsionFamily p T len N) → IsZero N

/-- `M` is torsion-free on every fibre: its pullback to each `X_t` is `IsTorsionFree` over `T_t`.
See more: fgv-whittaker-patterns, §4.3, unnumbered.
Catalogue: rt-con-stack-q-d-morphism-ev. -/
def IsFibrewiseTorsionFree (M : (family p T).Modules) : Prop :=
  ∀ t : T.left,
    IsTorsionFree p (relativeModules.point t)
      ((Scheme.Modules.pullback (family.fibreι p T t)).obj M)

variable {p T} {n d : ℕ}

/-- `h^←, h^→ : Mod^d_n → Bun_n`, `(M, M'', β) ↦ M` (`hLeft`), `M''` (`hRight`).
See more: gaitsgory-recent-progress-bourbaki, §2.4.1.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-con-hecke-correspondence-stack-mod-n-d. -/
def LowerModification.hLeft : LowerModification p T n d ⥤ BundlePoints p T n :=
  Core.functorToCore
    { obj m := ⟨m.sub, m.sub_mem⟩
      map φ := ObjectProperty.homMk (HeckeLaumon.Hom.sub φ).hom
      map_id _ := rfl
      map_comp _ _ := rfl }

@[inherit_doc LowerModification.hLeft]
def LowerModification.hRight : LowerModification p T n d ⥤ BundlePoints p T n :=
  Core.functorToCore
    { obj m := ⟨m.sheaf, m.sheaf_rank⟩
      map φ := ObjectProperty.homMk (HeckeLaumon.Hom.sheaf φ).hom
      map_id _ := rfl
      map_comp _ _ := rfl }

/-- `(M, M'', β) ↦ M''/M`, functorially in isomorphisms of `Mod^d_n(T)`.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-def-stack-torsion-sheaves-coh-d-0-map-s-mod-d-n-coh-d-0. -/
def LowerModification.cokernelFunctor : LowerModification p T n d ⥤ (family p T).Modules where
  obj m := cokernel m.emb
  map φ := cokernel.map _ _ _ _ (HeckeLaumon.Hom.emb_comm φ)
  map_id m := cokernel.map_id _ _ _
  map_comp φ ψ := by
    apply coequalizer.hom_ext
    have : (HeckeLaumon.Hom.sheaf (φ ≫ ψ)).hom =
      (HeckeLaumon.Hom.sheaf φ).hom ≫ (HeckeLaumon.Hom.sheaf ψ).hom := rfl
    simp only [coequalizer_as_cokernel, cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc,
      this]

/-- `s : Mod^d_n → Coh^d_0`, `(M, M'', β) ↦ M''/M`.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-def-stack-torsion-sheaves-coh-d-0-map-s-mod-d-n-coh-d-0. -/
def LowerModification.quotient : LowerModification p T n d ⥤ TorsionSheaves.OfLength p T d :=
  ObjectProperty.lift _ (ObjectProperty.lift _ cokernelFunctor fun m ↦ ⟨_, m.quot⟩) fun m ↦ m.quot

/-- Isomorphisms of `ItMod^d_n(T)`: isomorphisms of flags; the supports `s̃` are equal.
See more: gaitsgory-vanishing-conjecture, §1.7, prose (within proof of Proposition 1.8).
Catalogue: rt-def-stack-iterated-modifications-itmod-d-n. -/
instance IteratedModification.instGroupoid : Groupoid (IteratedModification p T n d) :=
  InducedCategory.groupoid (Core (ComposableArrows (family p T).Modules d × Discrete _))
    fun y : IteratedModification p T n d ↦ ⟨(y.flag, ⟨y.supp⟩)⟩

/-- `r : ItMod^d_n → Mod^d_n`, `(M_0 ⊂ ⋯ ⊂ M_d) ↦ (M_0 ↪ M_d)`; `h̃^← = r ⋙ h^←`, `h̃^→ = r ⋙ h^→`.
See more: gaitsgory-vanishing-conjecture, §1.7, prose (within proof of Proposition 1.8).
Catalogue: rt-def-stack-iterated-modifications-itmod-d-n. -/
def IteratedModification.r : IteratedModification p T n d ⥤ LowerModification p T n d where
  obj y := ⟨⟨y.flag.left, y.left_rank, y.flag.right, y.flag.hom,
    y.mono ⟨0, d.succ_pos⟩ ⟨d, d.lt_succ_self⟩ (Nat.zero_le d), y.quot⟩, y.right_rank⟩
  map φ :=
    let e := (CategoryTheory.Prod.fst _ _).mapIso (CoreHom.iso (InducedCategory.Hom.hom φ))
    HeckeLaumon.Hom.mk (e.app _) (e.app _) (e.hom.naturality _)
  map_id _ := HeckeLaumon.Hom.ext (Iso.ext rfl) (Iso.ext rfl)
  map_comp _ _ := HeckeLaumon.Hom.ext (Iso.ext rfl) (Iso.ext rfl)

variable {L : ℕ → (family p T).Modules} {k : ℕ}

/-- `q : Q → Bun_n`, `(E, κ) ↦ E` (`E = M^*`: FGV's `(M, (s_i)) ↦ M` in dual form).
See more: fgv-whittaker-patterns, p. 16, unnumbered.
Catalogue: rt-con-morphism-q-hecke-modification-fiber-product-z-d-h-h. -/
def _root_.AlgebraicGeometry.Drinfeld.PluckerData.bundle :
    Drinfeld.PluckerData p T L n k ⥤ BundlePoints p T n :=
  Core.functorToCore
    { obj q := ⟨q.dual, q.dual_rank⟩
      map φ := ObjectProperty.homMk (Drinfeld.PluckerData.Hom.iso φ).hom
      map_id _ := rfl
      map_comp _ _ := rfl }

variable (L) in
/-- FGV's `Q^0 ⊂ Q` (height `k = n`, `0 < n`): `s_n : Ω^{n(n-1)/2} → Λ^n M` has no zeros, dually
`κ_n^* : Λ^n E → L_n` is onto near every point of `X_T` (its values span `Γ(L_n, V)` on every affine
`V` in a neighbourhood). No degree of bundles is used (`deg M` is that of the zeros of `s_n`).
See more: fgv-whittaker-patterns, p. 16, unnumbered.
Catalogue: rt-con-morphism-q-hecke-modification-fiber-product-z-d-h-h. -/
def _root_.AlgebraicGeometry.Drinfeld.PluckerData.IsDegreeZero (hn : 0 < n) :
    ObjectProperty (Drinfeld.PluckerData p T L n n) := fun q ↦
  ∀ y : family p T, ∃ U : (family p T).Opens, y ∈ U ∧ ∀ V ≤ U, IsAffineOpen V →
    Submodule.span Γ(family p T, V) (Set.range ((q.kappa n hn le_rfl).app V)) = ⊤

variable (p T n d L) in
/-- `Z^d(T) = Q^0 ×_{Bun_n} Mod^d_n` (`0 < n`): `(E, κ)` in `Q^0` (`IsDegreeZero`),
`β^* : E'' ↪ E'` of length `d` and `E ≅ E'`.
See more: fgv-whittaker-patterns, p. 16, unnumbered.
Catalogue: rt-con-morphism-q-hecke-modification-fiber-product-z-d-h-h. -/
abbrev HeckeZ (hn : 0 < n) : Type (u + 1) :=
  Comma ((Drinfeld.PluckerData.IsDegreeZero L hn).ι ⋙ Drinfeld.PluckerData.bundle)
    (LowerModification.hRight : LowerModification p T n d ⥤ _)

/-- The forms `κ_i^* ∘ Λ^i β^* : Λ^i E'' → L_i` of a point `(E, κ, β^* : E'' ↪ E)` of `Z^d` (FGV's
`s_i'' = Λ^i β ∘ s_i` in dual form).
See more: fgv-whittaker-patterns, p. 16, unnumbered.
Catalogue: rt-con-morphism-q-hecke-modification-fiber-product-z-d-h-h. -/
def HeckeZ.kappaRight {hn : 0 < n} (z : HeckeZ p T n d L hn) (i : ℕ) (hi : 0 < i)
    (hk : i ≤ n) :
    z.right.sub.AlternatingHom (L i) i :=
  (z.left.obj.kappa i hi hk).precomp (z.right.emb ≫ (CoreHom.iso z.hom).inv.hom)

variable {n₁ n₂ : ℕ}

/-- `M₁` and `M₂` of a point `0 → M₁ → M → M₂ → 0` of `Fl^{n₁,n₂}`.
See more: gaitsgory-vanishing-conjecture, §A.7, unnumbered.
Catalogue: rt-con-stack-z-flagged-length-modifications-k-0-stratum-kpc. -/
def ExtensionPoints.sub : ExtensionPoints p T n₁ n₂ ⥤ BundlePoints p T n₁ :=
  (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ShortComplex.π₁) fun E ↦ E.property.2.1).core

@[inherit_doc ExtensionPoints.sub]
def ExtensionPoints.quot : ExtensionPoints p T n₁ n₂ ⥤ BundlePoints p T n₂ :=
  (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ShortComplex.π₃) fun E ↦ E.property.2.2.1).core

/-- `M` of a point `0 → M₁ → M → M₂ → 0` of `Fl^{n₁,n₂}_n`, `n = n₁ + n₂`, in `Bun_n`.
See more: gaitsgory-vanishing-conjecture, §A.7, unnumbered.
Catalogue: rt-con-stack-z-flagged-length-modifications-k-0-stratum-kpc. -/
def ExtensionPoints.middle {n : ℕ} (h : n₁ + n₂ = n) :
    ExtensionPoints p T n₁ n₂ ⥤ BundlePoints p T n :=
  (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ShortComplex.π₂) fun E ↦ by
    subst h; exact E.property.2.2.2).core

variable (p T) in
/-- `Z = Fl^{n₁,k}_n ×_{Bun_k} Mod^a_k ×_{Bun_k} Fl^{k,n₁}_n`, `n = n₁ + k` (the source's
`n - k = n₁`, untruncated): `M ↠ M_k`, `M_k ↪ M'_k` of length `a`, `M'_k ↪ M'`.
See more: gaitsgory-vanishing-conjecture, §A.7, unnumbered.
Catalogue: rt-con-stack-z-flagged-length-modifications-k-0-stratum-kpc. -/
abbrev KpcStratum (n₁ k a : ℕ) : Type (u + 1) :=
  Comma (Comma.snd (ExtensionPoints.quot : ExtensionPoints p T n₁ k ⥤ _)
      (LowerModification.hLeft : LowerModification p T k a ⥤ _) ⋙ LowerModification.hRight)
    (ExtensionPoints.sub : ExtensionPoints p T k n₁ ⥤ _)

/-- `Z → Bun_n × Bun_n`, `(M, M')`, `n = n₁ + k`.
See more: gaitsgory-vanishing-conjecture, §A.7, unnumbered.
Catalogue: rt-con-stack-z-flagged-length-modifications-k-0-stratum-kpc. -/
def KpcStratum.toPair {a : ℕ} :
    KpcStratum p T n₁ k a ⥤ BundlePoints p T (n₁ + k) × BundlePoints p T (n₁ + k) :=
  (Comma.fst _ _ ⋙ Comma.fst _ _ ⋙ ExtensionPoints.middle rfl).prod'
    (Comma.snd _ _ ⋙ ExtensionPoints.middle (Nat.add_comm k n₁))

variable {coh : (family p T).Modules → Prop} {ω : X.Modules}

/-- `ϱ_n : Coh'_n → Coh_n`, `(M, s) ↦ M`; `Bun'_n = ϱ_n⁻¹(Bun_n)` is `bundlePart n`.
See more: fgv-whittaker-patterns, §3, unnumbered (opening paragraph).
Catalogue: rt-con-stack-coh-n-coherent-sheaves-pl-cker-type-section. -/
def SectionedSheaves.forget :
    SectionedSheaves p T coh ω ⥤ Core (ObjectProperty.FullSubcategory coh) :=
  (ObjectProperty.ι _ ⋙ StructuredArrow.proj _ _).core

@[inherit_doc SectionedSheaves.forget]
def SectionedSheaves.bundlePart (n : ℕ) : ObjectProperty (SectionedSheaves p T coh ω) :=
  fun x ↦ IsLocallyFreeWithRank (fun _ ↦ n) (forget.obj x).of.obj

variable {Ω : ℕ → X.Modules}

/-- `M^0_j ↪ M`: `F_j ⊂ ⋯ ⊂ F_n = M^0 ↪ M`, for `j + k = n`.
See more: fgv-whittaker-patterns, §4.3, unnumbered.
Catalogue: rt-con-stack-q-d-morphism-ev. -/
def FlaggedModification.toSheaf (q : FlaggedModification p T Ω n) :
    ∀ k j : ℕ, j + k = n → (q.flag.step j ⟶ q.sheaf)
  | 0, j, h => eqToHom (congrArg q.flag.step (by omega)) ≫ q.emb
  | k + 1, j, h => q.flag.incl j ≫ q.toSheaf k (j + 1) (by omega)

/-- `Q̂^d(T)` in FGV's `Q̃(T)`: `M/M^0` of length `d`, and on every fibre `X_t`: `M` torsion-free
and each `M^0_j ↪ M`, `j < n`, maximal (`M/M^0_j` torsion-free).
See more: fgv-whittaker-patterns, §4.3, unnumbered.
Catalogue: rt-con-stack-q-d-morphism-ev. -/
def FlaggedModification.IsHat (d : ℕ) : ObjectProperty (FlaggedModification p T Ω n) := fun q ↦
  IsTorsionFamily p T (fun _ ↦ d) (cokernel q.emb) ∧ IsFibrewiseTorsionFree p T q.sheaf ∧
    ∀ j (h : j < n), IsFibrewiseTorsionFree p T (cokernel (q.toSheaf (n - j) j (by omega)))

/-- `ev : Q̂ → G_a` on affine `T`: the sum over `j` of the classes of `M^0_{j+2}/M^0_j`.
See more: fgv-whittaker-patterns, §4.3, unnumbered.
Catalogue: rt-con-stack-q-d-morphism-ev. -/
def FlaggedModification.ev {k : Type u} [Field k] {C T : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve C.hom] [IsAffine T.left]
    (q : FlaggedModification C.hom T (ComplementaryLemmas.canonicalPower C) n) : Γ(T.left, ⊤) :=
  q.flag.sumClasses

end Laumon

end AlgebraicGeometry
