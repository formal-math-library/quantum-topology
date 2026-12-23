import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Laumon
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon ZeroObject
  MonoidalCategory CartesianMonoidalCategory

namespace VanishingLaumonSanity

section Schemes

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {n d : ℕ}

/-- `IsLocallyFreeWithRank r` is invariant under isomorphism. -/
theorem isLocallyFreeWithRank_of_iso {Y : Scheme.{u}} {r : Y → ℕ} {M M' : Y.Modules}
    (e : M ≅ M') (h : IsLocallyFreeWithRank r M) : IsLocallyFreeWithRank r M' := fun y ↦ by
  obtain ⟨V, ι, hι, hy, ⟨e'⟩⟩ := h y
  exact ⟨V, ι, hι, hy, ⟨(Scheme.Modules.restrictFunctor ι).mapIso e.symm ≪≫ e'⟩⟩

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

/-- The zero sheaf is locally free of rank `0`. -/
theorem isLocallyFreeWithRank_zero : IsLocallyFreeWithRank (fun _ ↦ 0)
    (0 : (family p T).Modules) := fun y ↦
  ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩,
    ⟨IsZero.iso (Functor.map_isZero _ (isZero_zero _)) isZero_free_empty⟩⟩

/-- `Coh^{rss,d}_0` is a substack: a sheaf isomorphic to a regular semisimple one is one.
Catalogue: rt-con-laumon-s-sheaf. -/
theorem isRegularSemisimple_of_iso {M M' : (family p T).Modules}
    (h : IsRegularSemisimple p T d M) (e : M ≅ M') : IsRegularSemisimple p T d M' := by
  obtain ⟨ht, D, hD, N, hN, ⟨e'⟩⟩ := h
  exact ⟨isTorsionFamily_of_iso ht e, D, hD, N, hN, ⟨e' ≪≫ e⟩⟩

/-- `Coh^{rss,d}_0 ⊂ Coh^d_0`: over a nonempty `T` the zero sheaf is in no `Coh^{rss,d}_0`, `d ≥ 1`.
Catalogue: rt-con-laumon-s-sheaf. -/
theorem not_isRegularSemisimple_of_isZero {M : (family p T).Modules} (hM : IsZero M)
    (t : T.left) (hd : d ≠ 0) : ¬ IsRegularSemisimple p T d M :=
  fun h ↦ not_isTorsionFamily_of_isZero hM t hd h.1

/-- A point of `X°^d` is unramified over `T`: `X°^d` is not all of `X^(d)`.
Catalogue: rt-def-x-d-mod-d-n-smooth-map-s-open-embedding-j. -/
theorem formallyUnramified_of_mem_etaleDivisors {D : (family p T).IdealSheafData}
    (hD : D ∈ etaleDivisors p T d) :
    FormallyUnramified (D.subschemeι ≫ pullback.snd p T.hom) := by
  have := hD.2.1
  infer_instance

/-- The pushforward of the structure sheaf of an empty scheme is zero. -/
theorem isZero_pushforward_unit {Y Z : Scheme.{u}} [IsEmpty Y] (f : Y ⟶ Z) :
    IsZero ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)) := by
  rw [IsZero.iff_id_eq_zero]
  ext U x
  exact (inferInstance : Subsingleton Γ(Y, f ⁻¹ᵁ U)).elim _ _

/-- Degenerate case `X°^0 = pt`: the empty subscheme (the ideal `⊤`) lies in `X°^0(T)`.
Catalogue: rt-def-x-d-mod-d-n-smooth-map-s-open-embedding-j. -/
theorem top_mem_etaleDivisors_zero : (⊤ : (family p T).IdealSheafData) ∈ etaleDivisors p T 0 :=
  ⟨inferInstance, inferInstance, fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩,
    ⟨IsZero.iso (Functor.map_isZero _ (isZero_pushforward_unit _)) isZero_free_empty⟩⟩⟩

/-- Degenerate case `Coh^{rss,0}_0 = Coh^0_0`: the zero sheaf is regular semisimple of degree `0`
(`i_* 0` on the empty subscheme).
Catalogue: rt-con-laumon-s-sheaf. -/
theorem isRegularSemisimple_zero {M : (family p T).Modules} (hM : IsZero M) :
    IsRegularSemisimple p T 0 M :=
  ⟨isTorsionFamily_of_isZero hM, ⊤, top_mem_etaleDivisors_zero, 0, fun y ↦ isEmptyElim y,
    ⟨(Functor.map_isZero _ (isZero_zero _)).iso hM⟩⟩

/-- `j : Mod°^d_n ↪ Mod^d_n` is the inclusion of a substack: its image is closed under
isomorphisms of `Mod^d_n(T)` (isomorphic modifications have isomorphic quotients `M'/M`).
Catalogue: rt-def-x-d-mod-d-n-smooth-map-s-open-embedding-j. -/
theorem exists_ι_obj_eq_of_iso (x : OpenLowerModification p T n d)
    {m : LowerModification p T n d} (e : OpenLowerModification.ι.obj x ≅ m) :
    ∃ y : OpenLowerModification p T n d, OpenLowerModification.ι.obj y = m :=
  ⟨⟨m, isRegularSemisimple_of_iso x.property
    (cokernel.mapIso _ _ e.hom.sub e.hom.sheaf e.hom.emb_comm)⟩, rfl⟩

/-- Degenerate case: `Mod^0_0(T)` has a point, `0 ↪ 0`, for every `T`.
Catalogue: rt-con-stack-lower-modifications-length-i. -/
theorem nonempty_lowerModification_zero : Nonempty (LowerModification p T 0 0) :=
  ⟨{ sub := 0
     sub_mem := isLocallyFreeWithRank_zero
     sheaf := 0
     emb := 0
     emb_mono := mono_of_source_iso_zero _ (Iso.refl _)
     quot := isTorsionFamily_of_isZero (isZero_cokernel_of_epi _)
     sheaf_rank := isLocallyFreeWithRank_zero }⟩

/-- Degenerate case: the zero modification `0 ↪ 0` lies in `Mod°^0_0(T)`, for every `T`.
Catalogue: rt-def-x-d-mod-d-n-smooth-map-s-open-embedding-j. -/
theorem nonempty_openLowerModification_zero : Nonempty (OpenLowerModification p T 0 0) :=
  ⟨⟨{ sub := 0
      sub_mem := isLocallyFreeWithRank_zero
      sheaf := 0
      emb := 0
      emb_mono := mono_of_source_iso_zero _ (Iso.refl _)
      quot := isTorsionFamily_of_isZero (isZero_cokernel_of_epi _)
      sheaf_rank := isLocallyFreeWithRank_zero },
    isRegularSemisimple_zero (isZero_cokernel_of_epi _)⟩⟩

/-- A modification of length `d ≥ 1` is not an isomorphism: over a point of `T`, `M ↪ M'` is not
onto.
Catalogue: rt-con-stack-lower-modifications-length-i. -/
theorem not_isIso_emb (m : LowerModification p T n d) (t : T.left) (hd : d ≠ 0) :
    ¬ IsIso m.emb := fun _ ↦
  not_isTorsionFamily_of_isZero (isZero_cokernel_of_epi m.emb) t hd m.quot

/-- `H^{d,+}_n` is a substack: it is closed under isomorphisms of `Mod^d_n(T)`.
Catalogue: rt-con-stack-lower-modifications-length-i. -/
theorem isClosedUnderIsomorphisms_overDiagonal {Sym : Type v}
    (supp : LowerModification p T n d → Sym)
    (hsupp : ∀ {m m' : LowerModification p T n d}, (m ⟶ m') → supp m = supp m')
    (sym : (Fin d → (T ⟶ Over.mk p)) → Sym)
    (hsym : ∀ (σ : Equiv.Perm (Fin d)) x, sym (x ∘ σ) = sym x) :
    (LowerModification.overDiagonal supp hsupp sym hsym).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨x, hx⟩ ↦ ⟨x, (hsupp e.inv).trans hx⟩⟩

/-- `H^{1,+}_n = Mod^{-1}_n`: for `d = 1` (`X^(1) = X`, `sym` onto) every point is over the
diagonal. Catalogue: rt-con-stack-lower-modifications-length-i. -/
theorem overDiagonal_one {Sym : Type v} (supp : LowerModification p T n 1 → Sym)
    (hsupp : ∀ {m m' : LowerModification p T n 1}, (m ⟶ m') → supp m = supp m')
    (sym : (Fin 1 → (T ⟶ Over.mk p)) → Sym)
    (hsym : ∀ (σ : Equiv.Perm (Fin 1)) x, sym (x ∘ σ) = sym x) (hsurj : Function.Surjective sym)
    (m : LowerModification p T n 1) : LowerModification.overDiagonal supp hsupp sym hsym m := by
  obtain ⟨y, hy⟩ := hsurj (supp m)
  exact ⟨y 0, hy.symm.trans (congrArg sym (funext fun j ↦ by rw [Subsingleton.elim j 0]))⟩

/-- Over the diagonal, `supp` is `d` times one point: if `sym` identifies exactly the
`Σ_d`-orbits (`X^(d) = X^d / Σ_d`) and `supp m = sym y` for `m ∈ H^{d,+}_n`, then `y` is
constant.
Catalogue: rt-con-stack-lower-modifications-length-i. -/
theorem overDiagonal_const {Sym : Type v} {supp : LowerModification p T n d → Sym}
    {hsupp : ∀ {m m' : LowerModification p T n d}, (m ⟶ m') → supp m = supp m'}
    {sym : (Fin d → (T ⟶ Over.mk p)) → Sym}
    {hsym : ∀ (σ : Equiv.Perm (Fin d)) x, sym (x ∘ σ) = sym x}
    (horb : ∀ y y', sym y = sym y' → ∃ σ : Equiv.Perm (Fin d), y' = y ∘ σ)
    {m : LowerModification p T n d} (hm : LowerModification.overDiagonal supp hsupp sym hsym m)
    {y : Fin d → (T ⟶ Over.mk p)} (hy : supp m = sym y) (j j' : Fin d) : y j = y j' := by
  obtain ⟨x, hx⟩ := hm
  obtain ⟨σ, hσ⟩ := horb _ _ (hy.symm.trans hx)
  have h : ∀ i, y i = x := fun i ↦ by
    have hi := congrFun hσ (σ.symm i)
    rw [Function.comp_apply, Equiv.apply_symm_apply] at hi
    exact hi.symm
  exact (h j).trans (h j').symm

end Schemes

section Symmetric

/-- `Σ_2` acting on `Fin 2` tautologically. -/
def tautological : SingleObj (Equiv.Perm (Fin 2)) ⥤ Type where
  obj _ := Fin 2
  map σ := TypeCat.ofHom ⇑(show Equiv.Perm (Fin 2) from σ)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `E^(2)` takes invariants: the tautological `Σ_2`-set `Fin 2` has none (its coinvariants
and underlying set are nonempty).
Catalogue: rt-con-laumon-s-sheaf. -/
theorem isEmpty_symmetricPower_tautological : IsEmpty (symmetricPower 2 tautological) :=
  ⟨fun x ↦ by
    let s := Types.limitEquivSections tautological x
    have h : Equiv.swap (0 : Fin 2) 1 (s.1 (SingleObj.star _)) = s.1 (SingleObj.star _) :=
      s.2 (show SingleObj.star _ ⟶ SingleObj.star _ from Equiv.swap (0 : Fin 2) 1)
    have key : ∀ y : Fin 2, Equiv.swap (0 : Fin 2) 1 y ≠ y := by decide
    exact key _ h⟩

/-- `Σ_2` acting on `Bool × Bool = Fin 2 → Bool` by swapping the factors. -/
def swapPairs : SingleObj (Equiv.Perm (Fin 2)) ⥤ Type where
  obj _ := Fin 2 → Bool
  map σ := TypeCat.ofHom fun x : Fin 2 → Bool ↦ x ∘ (show Equiv.Perm (Fin 2) from σ).symm
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `E^(2)` takes invariants: `Σ_2` swapping `Bool × Bool` has the two diagonal pairs as
invariants (not the four pairs, not the three coinvariant classes).
Catalogue: rt-con-laumon-s-sheaf. -/
theorem card_symmetricPower_swapPairs : Nat.card (symmetricPower 2 swapPairs) = 2 := by
  let e : swapPairs.sections ≃ Bool :=
    { toFun := fun u ↦ (u.1 (SingleObj.star _) : Fin 2 → Bool) 0
      invFun := fun b ↦ ⟨fun _ ↦ (fun _ ↦ b : Fin 2 → Bool), fun _ ↦ rfl⟩
      left_inv := fun u ↦ by
        refine Subtype.ext (funext fun j ↦ funext fun i ↦ ?_)
        obtain rfl : j = SingleObj.star _ := rfl
        have h := congrFun
          (u.2 (j := SingleObj.star _) (j' := SingleObj.star _) (Equiv.swap 0 1)) 0
        change (u.1 _ : Fin 2 → Bool) ((Equiv.swap 0 1).symm 0) =
          (u.1 (SingleObj.star _) : Fin 2 → Bool) 0 at h
        fin_cases i
        · rfl
        · exact h.symm
      right_inv := fun _ ↦ rfl }
  change Nat.card (limit swapPairs) = 2
  rw [Nat.card_congr ((Types.limitEquivSections swapPairs).trans e), Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- Laumon's sheaf descends the invariants: with all functors the identity of `Type` and
`sym_!(E^⊠2)` the tautological `Σ_2`-set, the local system `L` is empty.
Catalogue: rt-con-laumon-s-sheaf. -/
theorem laumonSheaf_tautological_loc
    (L : LaumonSheaf (𝟭 Type) (𝟭 Type) (𝟭 Type) tautological (𝟭 Type)) : IsEmpty L.loc :=
  ⟨fun x ↦ isEmpty_symmetricPower_tautological.false (L.descent.hom x)⟩

end Symmetric

section Arrow

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]

omit [HasZeroMorphisms C] [HasZeroObject C] in
/-- An arrow with both ends zero is zero. -/
theorem arrow_isZero {A : Arrow C} (hl : IsZero A.left) (hr : IsZero A.right) : IsZero A :=
  ⟨fun Y ↦ ⟨⟨⟨Arrow.homMk (hl.to_ Y.left) (hr.to_ Y.right) (hl.eq_of_src _ _)⟩,
    fun _ ↦ Arrow.hom_ext _ _ (hl.eq_of_src _ _) (hr.eq_of_src _ _)⟩⟩,
   fun Y ↦ ⟨⟨⟨Arrow.homMk (hl.from_ Y.left) (hr.from_ Y.right) (hr.eq_of_tgt _ _)⟩,
    fun _ ↦ Arrow.hom_ext _ _ (hl.eq_of_tgt _ _) (hr.eq_of_tgt _ _)⟩⟩⟩

omit [HasZeroObject C] in
/-- Both ends of a zero arrow are zero. -/
theorem arrow_isZero_ends {A : Arrow C} (h : IsZero A) : IsZero A.left ∧ IsZero A.right := by
  have e := h.eq_of_src (𝟙 A) (Arrow.homMk (0 : A.left ⟶ A.left) (0 : A.right ⟶ A.right)
    (by simp only [zero_comp, comp_zero]))
  exact ⟨(IsZero.iff_id_eq_zero _).2 (congrArg CommaMorphism.left e),
    (IsZero.iff_id_eq_zero _).2 (congrArg CommaMorphism.right e)⟩

/-- No nonzero subobject off the open: extending along `Arrow.leftFunc`, the `Z`-part is zero.
Catalogue: rt-con-laumon-s-sheaf. -/
theorem intermediateExtension_leftFunc {L : C}
    (E : IntermediateExtension (Arrow.leftFunc (C := C)) L) : IsZero E.obj.right := by
  let f : Arrow.mk (0 : (0 : C) ⟶ E.obj.right) ⟶ E.obj :=
    Arrow.homMk (0 : (0 : C) ⟶ E.obj.left) (𝟙 E.obj.right) (by simp)
  have : Mono f := ⟨fun g h w ↦ Arrow.hom_ext _ _ ((isZero_zero C).eq_of_tgt _ _)
    (by simpa [f] using congrArg CommaMorphism.right w)⟩
  exact (arrow_isZero_ends (E.isZero_of_mono f (isZero_zero C))).2

/-- No nonzero quotient off the open: extending along `Arrow.rightFunc`, the other part is zero.
Catalogue: rt-con-laumon-s-sheaf. -/
theorem intermediateExtension_rightFunc {L : C}
    (E : IntermediateExtension (Arrow.rightFunc (C := C)) L) : IsZero E.obj.left := by
  let g : E.obj ⟶ Arrow.mk (0 : E.obj.left ⟶ (0 : C)) :=
    Arrow.homMk (𝟙 E.obj.left) (0 : E.obj.right ⟶ 0) (by simp)
  have : Epi g := ⟨fun u v w ↦ Arrow.hom_ext _ _ (by simpa [g] using congrArg CommaMorphism.left w)
    ((isZero_zero C).eq_of_src _ _)⟩
  exact (arrow_isZero_ends (E.isZero_of_epi g (isZero_zero C))).1

/-- Existence: `0 → L` is the intermediate extension of `L` along `Arrow.rightFunc`.
Catalogue: rt-con-laumon-s-sheaf. -/
theorem nonempty_intermediateExtension_rightFunc (L : C) :
    Nonempty (IntermediateExtension (Arrow.rightFunc (C := C)) L) :=
  ⟨{ obj := Arrow.mk (0 : (0 : C) ⟶ L)
     iso := Iso.refl _
     isZero_of_mono := fun f _ h ↦ arrow_isZero (IsZero.of_mono f.left (isZero_zero C)) h
     isZero_of_epi := fun {B} g _ h ↦ by
       refine arrow_isZero ?_ h
       let u : B ⟶ Arrow.mk (0 : B.left ⟶ (0 : C)) := Arrow.homMk (𝟙 _) 0 (by simp)
       let v : B ⟶ Arrow.mk (0 : B.left ⟶ (0 : C)) := Arrow.homMk 0 0 (by simp)
       have huv : u = v := (cancel_epi g).1
         (Arrow.hom_ext _ _ ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_tgt _ _))
       exact (IsZero.iff_id_eq_zero _).2 (congrArg CommaMorphism.left huv) }⟩

end Arrow

section Kernel

/-- `f^*` in the support model, `φ ↦ φ ∘ f`, as a monoid map. -/
def supportPull {X Y : Type} (f : X ⟶ Y) : (Y → Bool) →* (X → Bool) :=
  MonoidHom.pi fun x ↦ Pi.evalMonoidHom (fun _ : Y ↦ Bool) (f x)

/-- The trivial shift of the support model. -/
def supportShift (X : Type) : ShiftMkCore (Discrete (X → Bool)) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

open Classical in
/-- Supports of sheaves on types: `D(X) = X → Bool` (discrete), `⊗` pointwise
`&&`, `f^*` precomposition, `f_!` image. -/
def supportModel : ShriekSheafFormalism.{0} Type where
  D X := Discrete (X → Bool)
  monoidal X := Discrete.monoidal (X → Bool)
  hasShift X := hasShiftMk _ _ (supportShift X)
  pull f := Discrete.monoidalFunctor (supportPull f)
  pullMonoidal f := Discrete.monoidalFunctorMonoidal (supportPull f)
  pushShriek f := Discrete.functor fun φ ↦ ⟨fun y ↦ decide (∃ x, f x = y ∧ φ x = true)⟩
  pullId _ := Discrete.natIso fun _ ↦ Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ ↦ Iso.refl _
  pushShriekId _ := Discrete.natIso fun φ ↦ eqToIso (Discrete.ext (funext fun y ↦
    Bool.eq_iff_iff.2 (by
      change decide (∃ x, x = y ∧ φ.as x = true) = true ↔ φ.as y = true
      simp only [decide_eq_true_eq, exists_eq_left])))

/-- One modification `false ↪ true` over a point, `s = 𝟙` (a helper term). -/
def toyKernel (L : PUnit.{1} → Bool) : Bool ⊗ Bool → Bool :=
  (heckeKernel supportModel (TypeCat.ofHom fun _ : PUnit.{1} ↦ false)
    (TypeCat.ofHom fun _ : PUnit.{1} ↦ true) (𝟙 _) (Discrete.mk L)).as

/-- `K^d_E` is supported on `(h^←, h^→)` of the modifications: `(false, true)` is in the support.
Catalogue: rt-con-kernel-object-k-d-e-bun-n-bun-n. -/
theorem toyKernel_mem : toyKernel (fun _ ↦ true) (show Bool ⊗ Bool from (false, true)) = true :=
  @decide_eq_true _ (Classical.propDecidable _) ⟨PUnit.unit, rfl, rfl⟩

/-- `K^d_E` is not symmetric: `(h^→, h^←) = (true, false)` is not in the support.
Catalogue: rt-con-kernel-object-k-d-e-bun-n-bun-n. -/
theorem toyKernel_not_mem :
    toyKernel (fun _ ↦ true) (show Bool ⊗ Bool from (true, false)) = false :=
  @decide_eq_false _ (Classical.propDecidable _) fun ⟨_, hx, _⟩ ↦
    Bool.false_ne_true (congrArg Prod.fst hx)

/-- `K^d_E` depends on `L`: for `L = 0` (empty support) the kernel vanishes.
Catalogue: rt-con-kernel-object-k-d-e-bun-n-bun-n. -/
theorem toyKernel_empty (x : Bool ⊗ Bool) : toyKernel (fun _ ↦ false) x = false :=
  @decide_eq_false _ (Classical.propDecidable _) fun ⟨_, _, h⟩ ↦ Bool.false_ne_true h

end Kernel

section RankTwo

namespace RankTwo

/-- `V ⊗ V` for `V = ℚ²`, as `2 × 2` matrices. -/
abbrev M : Type := Fin 2 → Fin 2 → ℚ

/-- The flip `τ : V ⊗ V → V ⊗ V`, `v ⊗ w ↦ w ⊗ v` (transposition). -/
def τ : M ≃ₗ[ℚ] M where
  toFun m i j := m j i
  invFun m i j := m j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem τ_apply (m : M) (i j : Fin 2) : τ m i j = m j i := rfl

@[simp] theorem τ_τ (m : M) : τ (τ m) = m := rfl

/-- Local systems on the punctured disc: a `ℚ`-vector space with its monodromy. -/
structure LocSys where
  /-- The fibre. -/ W : Type
  [addCommGroup : AddCommGroup W]
  [module : Module ℚ W]
  /-- The monodromy. -/ T : W ≃ₗ[ℚ] W

attribute [instance] LocSys.addCommGroup LocSys.module

namespace LocSys

/-- Morphisms of local systems: linear maps commuting with the monodromy. -/
@[ext] structure Hom (A B : LocSys) where
  /-- The underlying linear map. -/ f : A.W →ₗ[ℚ] B.W
  comm : ∀ x, f (A.T x) = B.T (f x)

instance : Category LocSys where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.f ∘ₗ f.f, fun x ↦ by simp [f.comm, g.comm]⟩

@[ext] theorem hom_ext {A B : LocSys} {f g : A ⟶ B} (h : f.f = g.f) : f = g := Hom.ext h

/-- The zero morphism. -/
def zeroHom (A B : LocSys) : A ⟶ B := ⟨0, fun _ ↦ by simp⟩

theorem subsingleton_of_isZero {A : LocSys} (h : IsZero A) : Subsingleton A.W := by
  have e := h.eq_of_src (𝟙 A) (zeroHom A A)
  refine ⟨fun x y ↦ ?_⟩
  have hx : x = 0 := congrArg (fun g : A ⟶ A ↦ g.f x) e
  have hy : y = 0 := congrArg (fun g : A ⟶ A ↦ g.f y) e
  rw [hx, hy]

end LocSys

/-- Perverse sheaves on a disc stratified by its centre: nearby cycles `Ψ`, vanishing cycles `Φ`,
`can : Ψ → Φ`, `var : Φ → Ψ`, the monodromy `T = 1 + var ∘ can` invertible. -/
structure Perv where
  /-- Nearby cycles. -/ Ψ : Type
  [addCommGroupΨ : AddCommGroup Ψ]
  [moduleΨ : Module ℚ Ψ]
  /-- Vanishing cycles. -/ Φ : Type
  [addCommGroupΦ : AddCommGroup Φ]
  [moduleΦ : Module ℚ Φ]
  /-- `can : Ψ → Φ`. -/ can : Ψ →ₗ[ℚ] Φ
  /-- `var : Φ → Ψ`. -/ var : Φ →ₗ[ℚ] Ψ
  /-- The monodromy, invertible. -/ T : Ψ ≃ₗ[ℚ] Ψ
  T_eq : ∀ x, T x = x + var (can x)

attribute [instance] Perv.addCommGroupΨ Perv.moduleΨ Perv.addCommGroupΦ Perv.moduleΦ

namespace Perv

/-- Morphisms of perverse sheaves: maps on `Ψ` and `Φ` commuting with `can` and `var`. -/
@[ext] structure Hom (A B : Perv) where
  /-- On nearby cycles. -/ ψ : A.Ψ →ₗ[ℚ] B.Ψ
  /-- On vanishing cycles. -/ φ : A.Φ →ₗ[ℚ] B.Φ
  can_comm : ∀ x, φ (A.can x) = B.can (ψ x)
  var_comm : ∀ a, ψ (A.var a) = B.var (φ a)

instance : Category Perv where
  Hom := Hom
  id _ := ⟨LinearMap.id, LinearMap.id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g := ⟨g.ψ ∘ₗ f.ψ, g.φ ∘ₗ f.φ, fun x ↦ by simp [f.can_comm, g.can_comm],
    fun a ↦ by simp [f.var_comm, g.var_comm]⟩

@[ext] theorem hom_ext {A B : Perv} {f g : A ⟶ B} (hψ : f.ψ = g.ψ) (hφ : f.φ = g.φ) :
    f = g := Hom.ext hψ hφ

@[simp] theorem id_ψ (A : Perv) : (𝟙 A : A ⟶ A).ψ = LinearMap.id := rfl
@[simp] theorem id_φ (A : Perv) : (𝟙 A : A ⟶ A).φ = LinearMap.id := rfl
@[simp] theorem comp_ψ {A B C : Perv} (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).ψ = g.ψ ∘ₗ f.ψ := rfl
@[simp] theorem comp_φ {A B C : Perv} (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).φ = g.φ ∘ₗ f.φ := rfl

/-- The zero morphism. -/
def zeroHom (A B : Perv) : A ⟶ B := ⟨0, 0, fun _ ↦ by simp, fun _ ↦ by simp⟩

theorem comp_zeroHom {A B C : Perv} (f : A ⟶ B) : f ≫ zeroHom B C = zeroHom A C :=
  hom_ext (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)

theorem zeroHom_comp {A B C : Perv} (g : B ⟶ C) : zeroHom A B ≫ g = zeroHom A C :=
  hom_ext (LinearMap.ext fun _ ↦ map_zero g.ψ) (LinearMap.ext fun _ ↦ map_zero g.φ)

/-- A perverse sheaf with `Ψ = Φ = 0` is zero. -/
theorem isZero_of_subsingleton (A : Perv) [Subsingleton A.Ψ] [Subsingleton A.Φ] : IsZero A where
  unique_to B := ⟨⟨zeroHom A B⟩, fun f ↦ by
    ext x
    · rw [Subsingleton.elim x 0]; simp [zeroHom]
    · rw [Subsingleton.elim x 0]; simp [zeroHom]⟩
  unique_from B := ⟨⟨zeroHom B A⟩, fun f ↦ by
    ext x
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _⟩

/-- If `𝟙 A = 0` then `A` is zero. -/
theorem isZero_of_id_eq (A : Perv) (h : 𝟙 A = zeroHom A A) : IsZero A := by
  have hΨ : Subsingleton A.Ψ := ⟨fun x y ↦ by
    rw [show x = 0 from congrArg (fun g : A ⟶ A ↦ g.ψ x) h,
      show y = 0 from congrArg (fun g : A ⟶ A ↦ g.ψ y) h]⟩
  have hΦ : Subsingleton A.Φ := ⟨fun x y ↦ by
    rw [show x = 0 from congrArg (fun g : A ⟶ A ↦ g.φ x) h,
      show y = 0 from congrArg (fun g : A ⟶ A ↦ g.φ y) h]⟩
  exact isZero_of_subsingleton A

end Perv

/-- Nearby cycles `j^* : Perv ⥤ LocSys`, restriction to the punctured disc. -/
def nearby : Perv ⥤ LocSys where
  obj A := ⟨A.Ψ, A.T⟩
  map {A B} f := ⟨f.ψ, fun x ↦ by rw [A.T_eq, B.T_eq, map_add, f.var_comm, f.can_comm]⟩

/-- `sym_!(E ⊠ E)` on the slice, modelled as the pushforward of `V ⊗ V` along the double
cover `z ↦ z²`: `Ψ = (V ⊗ V)²`, `T` swaps the sheets, `Φ = V ⊗ V`, `can (x, y) = y - x`,
`var a = (a, -a)`. -/
abbrev symPush : Perv where
  Ψ := M × M
  Φ := M
  can := LinearMap.snd ℚ M M - LinearMap.fst ℚ M M
  var := LinearMap.id.prod (-LinearMap.id)
  T := LinearEquiv.prodComm ℚ M M
  T_eq x := Prod.ext (by simp) (by simp)

/-- The transposition in `Σ_2` on `sym_!(E ⊠ E)`: swap the sheets and the tensor factors. -/
def swapHom : symPush ⟶ symPush where
  ψ := ((τ : M →ₗ[ℚ] M) ∘ₗ LinearMap.snd ℚ M M).prod ((τ : M →ₗ[ℚ] M) ∘ₗ LinearMap.fst ℚ M M)
  φ := -(τ : M →ₗ[ℚ] M)
  can_comm := fun (x : M × M) ↦ by
    change -τ (x.2 - x.1) = τ x.1 - τ x.2
    rw [map_sub, neg_sub]
  var_comm := fun (a : M) ↦ by
    change (τ (-a), τ a) = (-τ a, -(-τ a))
    rw [map_neg, neg_neg]

theorem swapHom_swapHom : swapHom ≫ swapHom = 𝟙 symPush := by
  refine Perv.hom_ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · exact Prod.ext rfl rfl
  · change -τ (-τ (x : M)) = (x : M)
    rw [map_neg, neg_neg, τ_τ]

theorem perm_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

/-- `E = sym_!(E ⊠ E)` with its `Σ_2`-equivariant structure. -/
def symE : SingleObj (Equiv.Perm (Fin 2)) ⥤ Perv where
  obj _ := symPush
  map σ := if (show Equiv.Perm (Fin 2) from σ) = 1 then 𝟙 symPush else swapHom
  map_id _ := if_pos rfl
  map_comp σ σ' := by
    rw [SingleObj.comp_as_mul]
    rcases perm_two σ with rfl | rfl <;> rcases perm_two σ' with rfl | rfl
    · simp
    · simp
    · simp
    · have h : (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) ≠ 1 := by decide
      have h2 : (Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = 1 := by decide
      simp [h, h2, swapHom_swapHom]

/-- `Λ²V ⊂ V ⊗ V`: the antisymmetric matrices, `τ a = -a`. -/
def antisym : Submodule ℚ M := LinearMap.ker ((τ : M →ₗ[ℚ] M) + LinearMap.id)

theorem mem_antisym {a : M} : a ∈ antisym ↔ τ a = -a := by
  simp [antisym, add_eq_zero_iff_eq_neg]

/-- `E^(2) = (sym_!(E ⊠ E))^{Σ_2}`: `Ψ = V ⊗ V` with monodromy `τ`, `Φ = Λ²V`, `can = τ - 1`,
`var` the inclusion; this is `j_{!*}(V ⊗ V, τ)`. -/
abbrev symInv : Perv where
  Ψ := M
  Φ := antisym
  can := LinearMap.codRestrict antisym ((τ : M →ₗ[ℚ] M) - (LinearMap.id : M →ₗ[ℚ] M))
    fun x ↦ by
    rw [mem_antisym]; simp
  var := antisym.subtype
  T := τ
  T_eq := fun (x : M) ↦ by simp

/-- The invariants embed: `x ↦ (x, τ x)` on `Ψ`, the inclusion `Λ²V ⊂ V ⊗ V` on `Φ`. -/
def symInvι : symInv ⟶ symPush where
  ψ := LinearMap.id.prod (τ : M →ₗ[ℚ] M)
  φ := antisym.subtype
  can_comm := fun (_ : M) ↦ rfl
  var_comm a := Prod.ext rfl (mem_antisym.1 a.2)

theorem symInvι_swapHom : symInvι ≫ swapHom = symInvι := by
  refine Perv.hom_ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · exact Prod.ext rfl rfl
  · change -τ x.1 = x.1
    rw [mem_antisym.1 x.2, neg_neg]

/-- The invariants cone over `symE`. -/
def symCone : Cone symE where
  pt := symInv
  π :=
    { app _ := symInvι
      naturality _ _ σ := by
        change 𝟙 symInv ≫ symInvι = symInvι ≫ symE.map σ
        rw [Category.id_comp]
        rcases perm_two σ with rfl | rfl
        · change symInvι = symInvι ≫ (if (1 : Equiv.Perm (Fin 2)) = 1 then 𝟙 _ else swapHom)
          rw [if_pos rfl, Category.comp_id]
        · have h : (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) ≠ 1 := by decide
          change symInvι = symInvι ≫ (if Equiv.swap (0 : Fin 2) 1 = 1 then 𝟙 _ else swapHom)
          rw [if_neg h, symInvι_swapHom] }

/-- The invariants are the limit. -/
theorem symE_map_swap :
    symE.map (show SingleObj.star _ ⟶ SingleObj.star _ from Equiv.swap (0 : Fin 2) 1) =
      swapHom :=
  show (if (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) = 1 then 𝟙 symPush else swapHom) =
    swapHom from if_neg (by decide)

section Lift

variable {A : Perv} (π : A ⟶ symPush) (hπ : π ≫ swapHom = π)

include hπ in
theorem inv_ψ_snd (y : A.Ψ) : (π.ψ y).2 = τ (π.ψ y).1 :=
  (congrArg (fun g : A ⟶ symPush ↦ (g.ψ y).2) hπ).symm

include hπ in
theorem inv_φ_mem (a : A.Φ) : π.φ a ∈ antisym := by
  have h : -τ (π.φ a) = π.φ a := congrArg (fun g : A ⟶ symPush ↦ g.φ a) hπ
  exact mem_antisym.2 (by rw [← neg_neg (τ (π.φ a)), h])

/-- The factorisation of a `Σ_2`-invariant map through the invariants. -/
def liftInv : A ⟶ symInv where
  ψ := LinearMap.fst ℚ M M ∘ₗ π.ψ
  φ := LinearMap.codRestrict antisym π.φ (inv_φ_mem π hπ)
  can_comm x := Subtype.ext <| by
    change π.φ (A.can x) = τ (π.ψ x).1 - (π.ψ x).1
    rw [π.can_comm, ← inv_ψ_snd π hπ]
    rfl
  var_comm a := by
    change (π.ψ (A.var a)).1 = π.φ a
    rw [π.var_comm]
    rfl

theorem liftInv_comp : liftInv π hπ ≫ symInvι = π := by
  refine Perv.hom_ext (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun y ↦ ?_)
  · exact Prod.ext rfl (inv_ψ_snd π hπ y).symm
  · rfl

theorem liftInv_uniq (m : A ⟶ symInv) (hm : m ≫ symInvι = π) : m = liftInv π hπ := by
  subst hm
  refine Perv.hom_ext (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun y ↦ ?_)
  · rfl
  · rfl

end Lift

/-- A cone over `symE` is `Σ_2`-invariant. -/
theorem cone_swap (s : Cone symE) :
    s.π.app (SingleObj.star _) ≫ swapHom = s.π.app (SingleObj.star _) := by
  rw [← symE_map_swap]
  exact s.w _

/-- The invariants are the limit. -/
def symConeIsLimit : IsLimit symCone where
  lift s := liftInv (s.π.app (SingleObj.star _)) (cone_swap s)
  fac _ _ := liftInv_comp _ _
  uniq _ m hm := liftInv_uniq _ _ m (hm (SingleObj.star _))

instance : HasLimit symE := ⟨⟨⟨symCone, symConeIsLimit⟩⟩⟩

/-- `can : Ψ → Φ` of `E^(2)` is onto: `a = (τ - 1)(-a/2)` for `a ∈ Λ²V`. -/
theorem symInv_can_surjective : Function.Surjective symInv.can := fun a ↦ by
  refine ⟨-((1 / 2 : ℚ) • (a : M)), Subtype.ext ?_⟩
  change τ (-((1 / 2 : ℚ) • (a : M))) - -((1 / 2 : ℚ) • (a : M)) = a
  rw [map_neg, map_smul, mem_antisym.1 a.2]
  module

/-- `var : Φ → Ψ` of `E^(2)` is injective. -/
theorem symInv_var_injective : Function.Injective symInv.var := Subtype.val_injective

/-- The local system `(V ⊗ V, τ)` on `X°^2` (transversally): `E^(2)|_{X°^2}`, descended. -/
def locSys : LocSys := ⟨M, τ⟩

/-- `E^(2) = j_{!*}(V ⊗ V, τ)`: no nonzero subobject (`var` injective) or quotient (`can` onto)
supported at the centre. -/
def icExt : IntermediateExtension nearby ((𝟭 LocSys).obj locSys) where
  obj := symInv
  iso := Iso.refl _
  isZero_of_mono {A} f _ h := by
    have : Subsingleton A.Ψ := LocSys.subsingleton_of_isZero h
    have hf : f = Perv.zeroHom A symInv := by
      refine Perv.hom_ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun a ↦ ?_)
      · rw [Subsingleton.elim x 0, map_zero]; rfl
      · refine symInv_var_injective ?_
        rw [← f.var_comm, Subsingleton.elim (A.var a) 0, map_zero]
        exact (map_zero _).symm
    refine Perv.isZero_of_id_eq A ((cancel_mono f).1 ?_)
    rw [Category.id_comp, Perv.zeroHom_comp, hf]
  isZero_of_epi {B} g _ h := by
    have : Subsingleton B.Ψ := LocSys.subsingleton_of_isZero h
    have hg : g = Perv.zeroHom symInv B := by
      refine Perv.hom_ext (LinearMap.ext fun x ↦ Subsingleton.elim _ _)
        (LinearMap.ext fun a ↦ ?_)
      obtain ⟨x, rfl⟩ := symInv_can_surjective a
      rw [g.can_comm, Subsingleton.elim (g.ψ x) 0, map_zero]; rfl
    refine Perv.isZero_of_id_eq B ((cancel_epi g).1 ?_)
    rw [Category.comp_id, Perv.comp_zeroHom, hg]

end RankTwo

open RankTwo

/-- Laumon's sheaf `L^2_E` for `E = ℚ²` trivial, transversally to the diagonal: the local system
`(V ⊗ V, τ)` on `Coh^{rss,2}_0`, the descent `π^*(V ⊗ V, τ) ≅ E^(2)|_{X°^2}`, and
`L^2_E = j_{!*}(V ⊗ V, τ)` with vanishing cycles `Λ²V`. -/
def laumonSheafRankTwo : LaumonSheaf nearby (𝟭 LocSys) (𝟭 LocSys) symE nearby where
  loc := locSys
  descent := (nearby.mapIso (limit.isoLimitCone ⟨symCone, symConeIsLimit⟩)).symm
  ext := icExt

/-- Catalogue: rt-con-laumon-s-sheaf. -/
theorem nonempty_laumonSheaf :
    Nonempty (LaumonSheaf nearby (𝟭 LocSys) (𝟭 LocSys) symE nearby) :=
  ⟨laumonSheafRankTwo⟩

/-- Non-degeneracy: `L^2_E` has nonzero vanishing cycles `Λ²V` at the diagonal.
Catalogue: rt-con-laumon-s-sheaf. -/
theorem laumonSheafRankTwo_Φ_ne_zero : ∃ a : laumonSheafRankTwo.ext.obj.Φ, a ≠ 0 :=
  ⟨⟨![![0, 1], ![-1, 0]], mem_antisym.2 (funext fun i ↦ funext fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp)⟩, fun h ↦ by
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    change (1 : ℚ) = 0 at this
    exact one_ne_zero this⟩

/-- Non-degeneracy: the local system `L` has nontrivial monodromy `τ ≠ 1`.
Catalogue: rt-con-laumon-s-sheaf. -/
theorem laumonSheafRankTwo_monodromy_ne_one : ∃ x : laumonSheafRankTwo.loc.W,
    laumonSheafRankTwo.loc.T x ≠ x :=
  ⟨(fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 : M), fun h ↦ by
    have := congrFun (congrFun h 0) 1
    change (if (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then (1 : ℚ) else 0) = 1 at this
    simp at this⟩

end RankTwo

end VanishingLaumonSanity
