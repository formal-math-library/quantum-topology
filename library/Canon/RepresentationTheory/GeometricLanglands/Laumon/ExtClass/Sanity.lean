import Canon.Lemmas.ComplementaryLemmas.CurveExtensions.ExtClass
import Canon.RepresentationTheory.GeometricLanglands.Laumon.ExtClass
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# The classes of extensions and the morphism `β`: tests
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon ComplementaryLemmas
open AlgebraicGeometry.Scheme.Modules (localHoms pullbackSec sectionRes)
open scoped ZeroObject

namespace LaumonExtClassSanity

/-- The restriction of a map of modules to an open. -/
def restrictHom {Y : Scheme.{u}} {M N : Y.Modules} (f : M ⟶ N) (U : Y.Opens) : localHoms M N U :=
  ⟨fun V ↦
    { toFun := f.app V.1
      map_add' := map_add _
      map_smul' := Scheme.Modules.Hom.app_smul f },
    fun _ _ _ h m ↦ (congrArg (fun φ ↦ φ m) (f.mapPresheaf.naturality (homOfLE h).op)).symm⟩

/-- The composite of a map over an open with a map of modules. -/
def postcomp {Y : Scheme.{u}} {M N P : Y.Modules} {U : Y.Opens} (s : localHoms M N U) (f : N ⟶ P) :
    localHoms M P U :=
  ⟨fun V ↦ (restrictHom f U).1 V ∘ₗ s.1 V, fun V W hV h m ↦ by
    simp only [LinearMap.comp_apply, ← s.2 V W hV h m]
    exact (restrictHom f U).2 V W hV h _⟩

/-- The multiplication by `1` is the identity. -/
theorem smulTop_one {Y : Scheme.{u}} (M : Y.Modules) : smulTop 1 M = 𝟙 M :=
  Scheme.Modules.hom_ext _ _ fun U ↦ AddCommGrpCat.ext fun m ↦ by
    change Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op 1 • m = m
    rw [map_one, one_smul]

section Flag

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {Ω : ℕ → X.Modules} {n : ℕ}

/-- The two maps of a successive extension of an `Ω`-flag compose to zero. -/
theorem succExtension_comp (F : OmegaFlag p T Ω n) (j : ℕ) (h : j + 1 < n) :
    (F.succExtension j h).1 ≫ (F.succExtension j h).2 = 0 := by
  rw [← cancel_epi (F.gr j (by omega)).inv, comp_zero]
  apply coequalizer.hom_ext
  simp only [coequalizer_as_cokernel, OmegaFlag.succExtension, Category.assoc, Iso.inv_hom_id_assoc,
    cokernel.π_desc_assoc, Category.id_comp, cokernel.condition_assoc, zero_comp, comp_zero]

/-- The successive extensions of an `Ω`-flag are short exact sequences. -/
theorem succExtension_shortExact (F : OmegaFlag p T Ω n) (j : ℕ) (h : j + 1 < n) :
    (ShortComplex.mk _ _ (succExtension_comp F j h)).ShortExact := by
  have := F.mono (j + 1)
  let D := kernelCokernelCompSequence.snakeInput (F.incl j) (F.incl (j + 1))
  have : Epi D.L₂.g := inferInstanceAs (Epi (biprod.snd : F.step (j + 1) ⊞ F.step (j + 1 + 1) ⟶ _))
  have hD : D.L₃.ShortExact :=
    { exact := D.L₃_exact
      mono_f := D.L₂'_exact.mono_g ((isZero_kernel_of_mono (F.incl (j + 1))).eq_of_src _ _)
      epi_g := D.epi_L₃_g }
  refine ShortComplex.shortExact_of_iso (S₁ := D.L₃) (ShortComplex.isoMk (S₁ := D.L₃)
    (F.gr j (by omega)).symm (Iso.refl _) (F.gr (j + 1) h).symm ?_ ?_) hD
  · exact (Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm
  · exact Category.id_comp _

end Flag

variable {k : Type u} [Field k] {C T : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {a b : ℕ} (h : a = b + 1) {E E' : (family C.hom T).Modules}
  {ι : family.const C.hom T (canonicalPower C a) ⟶ E}
  {π : E ⟶ family.const C.hom T (canonicalPower C b)}
  {ι' : family.const C.hom T (canonicalPower C a) ⟶ E'}
  {π' : E' ⟶ family.const C.hom T (canonicalPower C b)}

/-- A map of extensions that is multiplication by `f ∈ Γ(T, O)` on the submodules multiplies the
class by `f`. -/
theorem hasExtClass_map {r : Γ(T.left, ⊤)} (hr : HasExtClass h ι π r) (φ : E ⟶ E')
    (f : Γ(T.left, ⊤)) (hι : ι ≫ φ = smulTop ((pullback.snd C.hom T.hom).appTop f) _ ≫ ι')
    (hπ : φ ≫ π' = π) : HasExtClass h ι' π' (f * r) := by
  obtain ⟨x, U, V, c, s, s', hx, hd, hs, hs', e⟩ := hr
  have hφ {U : (family C.hom T).Opens}
      {s : localHoms (family.const C.hom T (canonicalPower C b)) E U}
      (hs : IsSectionOver π s) : IsSectionOver π' (postcomp s φ) := fun V m ↦
    (congrArg (fun f : E ⟶ family.const C.hom T _ ↦ f.app V.1 (s.1 V m)) hπ).trans (hs V m)
  refine ⟨x, U, V, c, postcomp s φ, postcomp s' φ, hx, hd, hφ hs, hφ hs', fun W hU hV m ↦ ?_⟩
  have e' := congrArg (φ.app _) (e W hU hV m)
  rw [map_nsmul, map_sub, Scheme.Modules.Hom.app_smul] at e'
  refine e'.trans ?_
  rw [map_mul, mul_comm, mul_smul]
  refine congrArg _ ((congrArg (fun f : family.const C.hom T _ ⟶ E' ↦ f.app _ _) hι).trans ?_)
  exact Scheme.Modules.Hom.app_smul ι' _ _

variable [IsAffine T.left]

/-- For `n = 1` there is no extension and `β = 0`.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem beta_one (q : LaumonQ C.hom T (canonicalPower C) 1) : q.beta = 0 := by
  rw [LaumonQ.beta, OmegaFlag.sumClasses]
  exact Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)

/-- For `n = 2`, `β` is the class of the single extension `Ω ↪ J_0 ↠ O`.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem beta_two (q : LaumonQ C.hom T (canonicalPower C) 2) :
    q.beta = extClass rfl (q.flag.succExtension 0 (by norm_num)).1
      (q.flag.succExtension 0 (by norm_num)).2 := by
  rw [LaumonQ.beta, OmegaFlag.sumClasses, Finset.sum_eq_single (⟨0, by norm_num⟩ : Fin (2 - 1))
    (fun b _ hb ↦ absurd (Fin.ext (by have := b.isLt; omega)) hb)
    (fun h ↦ absurd (Finset.mem_univ _) h)]

/-- For `n = 3`, `β` is the sum of the classes of the two successive extensions.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem beta_three (q : LaumonQ C.hom T (canonicalPower C) 3) :
    q.beta = extClass rfl (q.flag.succExtension 0 (by norm_num)).1
        (q.flag.succExtension 0 (by norm_num)).2 +
      extClass rfl (q.flag.succExtension 1 (by norm_num)).1
        (q.flag.succExtension 1 (by norm_num)).2 := by
  rw [LaumonQ.beta, OmegaFlag.sumClasses]
  exact Fin.sum_univ_two _

variable [IsAlgClosed k] [CharZero k] {w : ι ≫ π = 0} {w' : ι' ≫ π' = 0}

/-- Every extension has exactly one class, so nothing depends on the choice.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem hasExtClass_iff (hE : (ShortComplex.mk ι π w).ShortExact) (r : Γ(T.left, ⊤)) :
    HasExtClass h ι π r ↔ r = extClass h ι π :=
  (CurveExtensions.extClass_eq_iff h hE).symm.trans eq_comm

/-- The pushout of an extension along the multiplication by `f ∈ Γ(T, O)` has `f` times its class.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem extClass_eq_mul (hE : (ShortComplex.mk ι π w).ShortExact)
    (hE' : (ShortComplex.mk ι' π' w').ShortExact) (φ : E ⟶ E') (f : Γ(T.left, ⊤))
    (hι : ι ≫ φ = smulTop ((pullback.snd C.hom T.hom).appTop f) _ ≫ ι') (hπ : φ ≫ π' = π) :
    extClass h ι' π' = f * extClass h ι π :=
  ((hasExtClass_iff h hE' _).1
    (hasExtClass_map h ((hasExtClass_iff h hE _).2 rfl) φ f hι hπ)).symm

/-- Isomorphic extensions have the same class.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem extClass_eq_of_hom (hE : (ShortComplex.mk ι π w).ShortExact)
    (hE' : (ShortComplex.mk ι' π' w').ShortExact) (φ : E ⟶ E') (hι : ι ≫ φ = ι')
    (hπ : φ ≫ π' = π) : extClass h ι' π' = extClass h ι π := by
  have := extClass_eq_mul h hE hE' φ 1 (by rw [map_one, smulTop_one, Category.id_comp, hι]) hπ
  rwa [one_mul] at this

/-- An extension has the class zero if and only if it splits.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem extClass_eq_zero_iff (hE : (ShortComplex.mk ι π w).ShortExact) :
    extClass h ι π = 0 ↔ ∃ σ : family.const C.hom T (canonicalPower C b) ⟶ E, σ ≫ π = 𝟙 _ := by
  subst h
  exact (CurveExtensions.extClass_eq_iff rfl hE).trans CurveExtensions.hasExtClass_zero_iff

/-- Every function on `T` is the class of an extension of `Ω^b` by `Ω^{b+1}`.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem exists_extClass_eq (b : ℕ) (r : Γ(T.left, ⊤)) :
    ∃ (E : (family C.hom T).Modules) (ι : family.const C.hom T (canonicalPower C (b + 1)) ⟶ E)
      (π : E ⟶ family.const C.hom T (canonicalPower C b)) (w : ι ≫ π = 0),
      (ShortComplex.mk ι π w).ShortExact ∧ extClass rfl ι π = r :=
  have ⟨E, ι, π, w, hE, hr⟩ := CurveExtensions.exists_hasExtClass b r
  ⟨E, ι, π, w, hE, (CurveExtensions.extClass_eq_iff rfl hE).2 hr⟩

/-- If every successive extension of the flag splits, `β = 0`.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem beta_eq_zero_of_split {n : ℕ} (q : LaumonQ C.hom T (canonicalPower C) n)
    (h : ∀ j (hj : j + 1 < n), ∃ σ, σ ≫ (q.flag.succExtension j hj).2 = 𝟙 _) : q.beta = 0 := by
  rw [LaumonQ.beta, OmegaFlag.sumClasses]
  exact Finset.sum_eq_zero fun j _ ↦ (extClass_eq_zero_iff _
    (succExtension_shortExact q.flag j (by have := j.isLt; omega))).2
      (h j (by have := j.isLt; omega))

/-- The flag `0 ⊂ Ω ⊠ O_T ⊂ E` of an extension of `O` by `Ω ⊠ O_T`. -/
def extensionFlag {ι : family.const C.hom T (canonicalPower C 1) ⟶ E}
    {π : E ⟶ family.const C.hom T (canonicalPower C 0)} {w : ι ≫ π = 0}
    (hE : (ShortComplex.mk ι π w).ShortExact) : OmegaFlag C.hom T (canonicalPower C) 2 where
  step
    | 0 => 0
    | 1 => family.const C.hom T (canonicalPower C 1)
    | _ + 2 => E
  incl
    | 0 => 0
    | 1 => ι
    | _ + 2 => 𝟙 E
  mono
    | 0 => inferInstance
    | 1 => hE.mono_f
    | _ + 2 => inferInstance
  bot := isZero_zero _
  stable
    | _ + 2, _ => inferInstance
  gr
    | 0, _ => cokernelZeroIsoTarget.symm
    | 1, _ => show family.const C.hom T (canonicalPower C 0) ≅ cokernel ι from
        hE.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)

/-- The flag of an extension has the class of the extension.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem sumClasses_extensionFlag {ι : family.const C.hom T (canonicalPower C 1) ⟶ E}
    {π : E ⟶ family.const C.hom T (canonicalPower C 0)} {w : ι ≫ π = 0}
    (hE : (ShortComplex.mk ι π w).ShortExact) :
    (extensionFlag hE).sumClasses = extClass rfl ι π := by
  have := hE.epi_g
  rw [OmegaFlag.sumClasses]
  refine (Fin.sum_univ_one _).trans ?_
  let F := extensionFlag hE
  refine extClass_eq_of_hom rfl hE (succExtension_shortExact F 0 (by norm_num))
    (cokernel.π (F.incl 0 ≫ F.incl 1)) ?_ ?_
  · exact (cokernel.π_desc _ _ _).symm.trans
      (congrArg (· ≫ cokernel.map _ _ _ _ _) cokernelZeroIsoTarget_inv.symm)
  · refine (cokernel.π_desc_assoc _ _ _ _).trans ?_
    refine (Category.assoc _ _ _).trans ((Category.id_comp _).trans ?_)
    exact hE.gIsCokernel.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _)
      WalkingParallelPair.one

/-- Every function on `T` is the value at a flag with graded pieces `Ω` and `O`.
Catalogue: rt-con-morphism-q-g-f-q. -/
theorem exists_sumClasses_eq (r : Γ(T.left, ⊤)) :
    ∃ F : OmegaFlag C.hom T (canonicalPower C) 2, F.sumClasses = r :=
  have ⟨_, _, _, _, hE, hr⟩ := exists_extClass_eq 0 r
  ⟨extensionFlag hE, (sumClasses_extensionFlag hE).trans hr⟩

end LaumonExtClassSanity

end
