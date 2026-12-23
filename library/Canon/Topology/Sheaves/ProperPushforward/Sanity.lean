import Canon.Topology.Sheaves.ProperPushforward
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Topology.Maps.Proper.Basic

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat.Presheaf

variable {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M)

/-- The support is closed in `V`, so `supp(s) ∩ L` is compact when it lies in a compact
`C ⊆ L ⊆ V`. -/
lemma isCompact_support_inter {V : Opens M} (s : ToType (F.obj (op V))) {C L : Set M}
    (hC : IsCompact C) (hLV : L ⊆ V) (hCL : C ⊆ L) (h : F.support s ∩ L ⊆ C) :
    IsCompact (F.support s ∩ L) := by
  have hZ : IsOpen {x | ∃ hx : x ∈ V, F.germ V x hx s = 0} := by
    refine isOpen_iff_forall_mem_open.2 fun x ⟨hx, h0⟩ ↦ ?_
    obtain ⟨W, hxW, iU, iV, e⟩ :=
      F.germ_eq x hx hx s 0 (h0.trans ((F.germ V x hx).hom.map_zero).symm)
    refine ⟨W, fun y hy ↦ ⟨iU.le hy, ?_⟩, W.isOpen, hxW⟩
    rw [← F.germ_res_apply iU y hy, e, map_zero, map_zero]
  convert hC.diff hZ using 1
  ext x
  refine ⟨fun hx ↦ ⟨h hx, fun ⟨_, h0⟩ ↦ hx.1.2 h0⟩, fun ⟨hxC, hx⟩ ↦ ⟨⟨hLV (hCL hxC), fun h0 ↦
    hx ⟨_, h0⟩⟩, hCL hxC⟩⟩

end TopCat.Presheaf

namespace TopCat.Sheaf

variable {M N : TopCat.{u}} (f : M ⟶ N) (F : TopCat.Sheaf AddCommGrpCat.{u} M)

/-- If `f` is proper, every section of `F` over `f⁻¹(U)` has support proper over `U`, so `f_!`
and `f_*` have the same sections. -/
theorem mem_properSupportSections_of_isProperMap (hf : IsProperMap f) (U : Opens N)
    (s : ToType (F.presheaf.obj (op ((Opens.map f).obj U)))) :
    s ∈ properSupportSections f F U := fun _ hK hKU ↦
  F.presheaf.isCompact_support_inter s (hf.isCompact_preimage hK) (fun _ hx ↦ hKU hx) subset_rfl
    Set.inter_subset_right

/-- For a map to a one-point space, the sections of `f_! F` over the point are the sections of
`F` with compact support: `f_! F = Γ_c(M, F)`. -/
theorem mem_properSupportSections_top_iff [Subsingleton N]
    (s : ToType (F.presheaf.obj (op ((Opens.map f).obj ⊤)))) :
    s ∈ properSupportSections f F ⊤ ↔ IsCompact (F.presheaf.support s) := by
  refine ⟨fun h ↦ ?_, fun h K hK _ ↦ ?_⟩
  · have := h Set.univ isCompact_univ (Set.subset_univ _)
    rwa [Set.preimage_univ, Set.inter_univ] at this
  rcases K.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [Set.preimage_empty, Set.inter_empty]
    exact isCompact_empty
  · obtain rfl : K = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim y z ▸ hy
    rwa [Set.preimage_univ, Set.inter_univ]

/-- On the empty space `f_! F = 0`: every group of sections over `f⁻¹(U) = ∅` is zero. -/
theorem isZero_properPushforward_obj_of_isEmpty [IsEmpty M] :
    IsZero ((properPushforward f).obj F) := by
  refine Functor.map_isZero (presheafToSheaf _ _) (Functor.isZero _ fun U ↦ ?_)
  have hU : (Opens.map f).obj U.unop = ⊥ := Opens.ext (Set.eq_empty_of_isEmpty _)
  have : Subsingleton (ToType (F.presheaf.obj (op ((Opens.map f).obj U.unop)))) := by
    rw [hU]
    exact ((Types.isTerminalEquivUnique _).toFun
      ((TopCat.Sheaf.isTerminalOfEmpty F).isTerminalObj
        (CategoryTheory.forget AddCommGrpCat))).instSubsingleton
  have : Subsingleton (properSupportSections f F U.unop) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (properSupportSections f F U.unop))

/-- For proper `f`, the proper-support presheaf of `F` is the whole pushforward presheaf
`f_* F`, naturally in `F`. -/
noncomputable def properPushforwardPresheafFunctorIsoOfIsProperMap (hf : IsProperMap f) :
    properPushforwardPresheafFunctor f ≅ pushforward AddCommGrpCat.{u} f ⋙ sheafToPresheaf _ _ :=
  NatIso.ofComponents (fun F ↦ NatIso.ofComponents (fun U ↦
    { hom := AddCommGrpCat.ofHom (properSupportSections f F U.unop).subtype
      inv := AddCommGrpCat.ofHom ((AddMonoidHom.id _).codRestrict _
        (mem_properSupportSections_of_isProperMap f F hf U.unop))
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl }) (fun _ ↦ by ext; rfl)) (fun _ ↦ by ext; rfl)

/-- For proper `f`, `f_! ≅ f_*` on sheaves of abelian groups. -/
theorem nonempty_properPushforward_iso_pushforward (hf : IsProperMap f) :
    Nonempty (properPushforward f ≅ pushforward AddCommGrpCat.{u} f) :=
  ⟨Functor.isoWhiskerRight (properPushforwardPresheafFunctorIsoOfIsProperMap f hf) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (sheafificationNatIso _ _).symm ≪≫
    Functor.rightUnitor _⟩

end TopCat.Sheaf

namespace Canon.Sanity.ProperPushforward

variable {M N : TopCat.{u}}

/-- The zero section has empty support. Catches a `support` that contains points where the germ
vanishes or points outside `V` (germ condition inverted or dropped, or `∃ hx` read as `∀ hx`).
Catalogue: rt-def-direct-image-proper-support. -/
theorem support_zero (F : TopCat.Presheaf AddCommGrpCat.{u} M) (V : Opens M) :
    F.support (0 : ToType (F.obj (op V))) = ∅ :=
  Set.eq_empty_of_forall_notMem fun x ⟨hx, h⟩ ↦ h (F.germ V x hx).hom.map_zero

/-- A point of `V` at which the germ of `s` is nonzero lies in the support of `s`. Catches a
`support` whose germ condition is inverted or dropped.
Catalogue: rt-def-direct-image-proper-support. -/
theorem mem_support_of_germ_ne_zero (F : TopCat.Presheaf AddCommGrpCat.{u} M) {V : Opens M}
    (s : ToType (F.obj (op V))) {x : M} (hx : x ∈ V) (h : F.germ V x hx s ≠ 0) :
    x ∈ F.support s :=
  ⟨hx, h⟩

/-- The support of a section over `V` lies in `V`. Catches a `support` that reads `∃ hx : x ∈ V`
as `∀ hx : x ∈ V` and so contains every point outside `V`.
Catalogue: rt-def-direct-image-proper-support. -/
theorem support_subset (F : TopCat.Presheaf AddCommGrpCat.{u} M) {V : Opens M}
    (s : ToType (F.obj (op V))) : F.support s ⊆ V :=
  fun _ ⟨hx, _⟩ ↦ hx

/-- For compact `N`, a section of `F` over `f⁻¹(N)` with support proper over `N` has compact
support. Catches a `properSupportSections` that admits every section (`f_!` read as `f_*`).
Catalogue: rt-def-direct-image-proper-support. -/
theorem isCompact_support_of_mem_properSupportSections_top [CompactSpace N] (f : M ⟶ N)
    (F : TopCat.Sheaf AddCommGrpCat.{u} M) {s : ToType (F.presheaf.obj (op ((Opens.map f).obj ⊤)))}
    (hs : s ∈ TopCat.Sheaf.properSupportSections f F ⊤) : IsCompact (F.presheaf.support s) := by
  have := hs Set.univ isCompact_univ (Set.subset_univ _)
  rwa [Set.preimage_univ, Set.inter_univ] at this

/-- For Hausdorff `N`, a section with compact support has support proper over `U`. Catches a
`properSupportSections` that also tests `supp(s) ∩ f⁻¹(K)` for NON-compact `K ⊆ U`.
Catalogue: rt-def-direct-image-proper-support. -/
theorem mem_properSupportSections_of_isCompact_support [T2Space N] (f : M ⟶ N)
    (F : TopCat.Sheaf AddCommGrpCat.{u} M) {U : Opens N}
    {s : ToType (F.presheaf.obj (op ((Opens.map f).obj U)))}
    (hs : IsCompact (F.presheaf.support s)) : s ∈ TopCat.Sheaf.properSupportSections f F U :=
  fun _ hK _ ↦ hs.inter_right (hK.isClosed.preimage f.hom.continuous)

end Canon.Sanity.ProperPushforward
