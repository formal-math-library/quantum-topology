import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Topology.Sheaves.Abelian

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat.Presheaf
variable {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M)

/-- The support of a section `s` of `F` over `V`: the `x ∈ V` where the germ of `s` is nonzero.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, (4.2.1).
Catalogue: rt-def-direct-image-proper-support. -/
def support {V : Opens M} (s : ToType (F.obj (op V))) : Set M :=
  {x | ∃ hx : x ∈ V, F.germ V x hx s ≠ 0}
end TopCat.Presheaf

namespace TopCat.Sheaf
variable {M N : TopCat.{u}} (f : M ⟶ N) (F : TopCat.Sheaf AddCommGrpCat.{u} M)

/-- The sections of `F` over `f⁻¹(U)` whose support is proper over `U`, as a subgroup of
`Γ(f⁻¹U; F)`: for every compact `K ⊆ U`, `supp(s) ∩ f⁻¹(K)` is compact. For `N` locally compact
Hausdorff (the source's manifolds) this says that `f : supp(s) → U` is a proper map
(`IsProperMap`). Not claimed: on other spaces the condition follows from `IsProperMap` of
`f : supp(s) → U` and need not imply it; the compact-preimage condition is the definition.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, (4.2.1).
Catalogue: rt-def-direct-image-proper-support. -/
def properSupportSections (U : Opens N) :
    AddSubgroup (ToType (F.presheaf.obj (op ((Opens.map f).obj U)))) where
  carrier := {s | ∀ K : Set N, IsCompact K → K ⊆ U → IsCompact (F.presheaf.support s ∩ f ⁻¹' K)}
  zero_mem' K _ _ := by
    convert isCompact_empty
    exact Set.eq_empty_of_forall_notMem fun x ⟨⟨hx, h⟩, _⟩ ↦ h (F.presheaf.germ _ x hx).hom.map_zero
  add_mem' {s t} hs ht K hK hKU := by
    have hZ : IsOpen {x | ∃ hx : x ∈ (Opens.map f).obj U, F.presheaf.germ _ x hx (s + t) = 0} := by
      refine isOpen_iff_forall_mem_open.2 fun x ⟨hx, h0⟩ ↦ ?_
      obtain ⟨W, hxW, iU, iV, e⟩ := F.presheaf.germ_eq x hx hx (s + t) 0
        (h0.trans ((F.presheaf.germ _ x hx).hom.map_zero).symm)
      refine ⟨W, fun y hy ↦ ⟨iU.le hy, ?_⟩, W.isOpen, hxW⟩
      rw [← F.presheaf.germ_res_apply iU y hy, e, map_zero, map_zero]
    have hC := ((hs K hK hKU).union (ht K hK hKU)).diff hZ
    convert hC using 1
    ext x
    refine ⟨fun ⟨⟨hx, h⟩, hxK⟩ ↦ ⟨?_, fun ⟨_, h0⟩ ↦ h h0⟩, fun ⟨hxC, hx⟩ ↦ ?_⟩
    · by_cases hs0 : F.presheaf.germ _ x hx s = 0
      · exact .inr ⟨⟨hx, fun h0 ↦ h (((F.presheaf.germ _ x hx).hom.map_add s t).trans
          ((congrArg₂ (· + ·) hs0 h0).trans (add_zero 0)))⟩, hxK⟩
      · exact .inl ⟨⟨hx, hs0⟩, hxK⟩
    · obtain ⟨⟨hxU, _⟩, hxK⟩ | ⟨⟨hxU, _⟩, hxK⟩ := hxC <;>
        exact ⟨⟨hxU, fun h0 ↦ hx ⟨hxU, h0⟩⟩, hxK⟩
  neg_mem' {s} hs K hK hKU := by
    have : F.presheaf.support (-s) = F.presheaf.support s :=
      Set.ext fun x ↦ exists_congr fun hx ↦ by
      rw [show F.presheaf.germ _ x hx (-s) = -F.presheaf.germ _ x hx s from
        (F.presheaf.germ _ x hx).hom.map_neg s, neg_ne_zero]
    rw [this]
    exact hs K hK hKU

/-- The presheaf `U ↦ properSupportSections f F U` on `N`: the sections of `F` over `f⁻¹(U)`
with support proper over `U`, with the restriction maps of `F`; a subpresheaf of the direct
image `f_* F`, and the right-hand side of (4.2.1). This presheaf is a sheaf
when `N` is Hausdorff (any `M`): a compact `K ⊆ ⋃ Uᵢ` is a finite union of compacts
`Kⱼ ⊆ U_{iⱼ}`; for non-Hausdorff `N` this is neither claimed nor refuted. `properPushforward` is its sheafification.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, (4.2.1).
Catalogue: rt-def-direct-image-proper-support. -/
noncomputable def properPushforwardPresheaf : TopCat.Presheaf AddCommGrpCat.{u} N :=
  ({ obj U := AddCommGrpCat.of (properSupportSections f F U.unop)
     map {U V} i := AddCommGrpCat.ofHom ((F.presheaf.map ((Opens.map f).op.map i)).hom.comp
      (properSupportSections f F U.unop).subtype |>.codRestrict _ fun s K hK hKV ↦ by
        set t := F.presheaf.map ((Opens.map f).op.map i) s.1
        have hZ : IsOpen {x | ∃ hx : x ∈ (Opens.map f).obj V.unop,
            F.presheaf.germ _ x hx t = 0} := by
          refine isOpen_iff_forall_mem_open.2 fun x ⟨hx, h0⟩ ↦ ?_
          obtain ⟨W, hxW, iU, iV, e⟩ := F.presheaf.germ_eq x hx hx t 0
            (h0.trans ((F.presheaf.germ _ x hx).hom.map_zero).symm)
          refine ⟨W, fun y hy ↦ ⟨iU.le hy, ?_⟩, W.isOpen, hxW⟩
          rw [← F.presheaf.germ_res_apply iU y hy, e, map_zero, map_zero]
        convert (s.2 K hK (hKV.trans i.unop.le)).diff hZ using 1
        ext x
        refine ⟨fun ⟨⟨hx, h⟩, hxK⟩ ↦ ⟨⟨⟨_, fun h0 ↦
          h ((F.presheaf.germ_res_apply' _ x hx s.1).trans h0)⟩, hxK⟩, fun ⟨_, h0⟩ ↦ h h0⟩,
          fun ⟨hxC, hx⟩ ↦ ⟨⟨hKV hxC.2, fun h0 ↦ hx ⟨_, h0⟩⟩, hxC.2⟩⟩)
     map_id U := by
       ext s
       exact ConcreteCategory.congr_hom (F.presheaf.map_id _) s.1
     map_comp i j := by
       ext s
       exact ConcreteCategory.congr_hom (F.presheaf.map_comp _ _) s.1 } :
    (Opens N)ᵒᵖ ⥤ AddCommGrpCat.{u})

/-- `F ↦ properPushforwardPresheaf f F`, functorial in the sheaf `F`.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, (4.2.1).
Catalogue: rt-def-direct-image-proper-support. -/
noncomputable def properPushforwardPresheafFunctor :
    TopCat.Sheaf AddCommGrpCat.{u} M ⥤ (Opens N)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj F := properPushforwardPresheaf f F
  map {F G} φ := ({
    app U := AddCommGrpCat.ofHom ((((TopCat.Sheaf.forget AddCommGrpCat M).map φ).app _).hom.comp
      (properSupportSections f F U.unop).subtype |>.codRestrict _ fun s K hK hKU ↦ by
        set t : ToType (G.presheaf.obj (op ((Opens.map f).obj U.unop))) :=
          (((TopCat.Sheaf.forget AddCommGrpCat M).map φ).app _).hom s.1
        have hZ : IsOpen {x | ∃ hx : x ∈ (Opens.map f).obj U.unop,
            G.presheaf.germ _ x hx t = 0} := by
          refine isOpen_iff_forall_mem_open.2 fun x ⟨hx, h0⟩ ↦ ?_
          obtain ⟨W, hxW, iU, iV, e⟩ := G.presheaf.germ_eq x hx hx t 0
            (h0.trans ((G.presheaf.germ _ x hx).hom.map_zero).symm)
          refine ⟨W, fun y hy ↦ ⟨iU.le hy, ?_⟩, W.isOpen, hxW⟩
          rw [← G.presheaf.germ_res_apply iU y hy, e, map_zero, map_zero]
        convert (s.2 K hK hKU).diff hZ using 1
        ext x
        refine ⟨fun ⟨⟨hx, h⟩, hxK⟩ ↦ ⟨⟨⟨hx, fun h0 ↦ h
            ((TopCat.Presheaf.stalkFunctor_map_germ_apply _ x hx _ s.1).symm.trans
              ((congrArg _ h0).trans ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
                ((TopCat.Sheaf.forget AddCommGrpCat M).map φ)).hom.map_zero))⟩, hxK⟩,
            fun ⟨_, h0⟩ ↦ h h0⟩,
          fun ⟨hxC, hx⟩ ↦ ⟨⟨hKU hxC.2, fun h0 ↦ hx ⟨_, h0⟩⟩, hxC.2⟩⟩)
    naturality U V i := by
      ext s
      exact Subtype.ext <| ConcreteCategory.congr_hom
        (((TopCat.Sheaf.forget AddCommGrpCat M).map φ).naturality ((Opens.map f).op.map i)) s.1 } :
      NatTrans (properPushforwardPresheaf f F) (properPushforwardPresheaf f G))
  map_id F := by ext; rfl
  map_comp φ ψ := by ext; rfl

/-- The direct image with proper supports `f_! : Sh(M) ⥤ Sh(N)` of sheaves of abelian groups:
the sheafification of `properPushforwardPresheaf f F`, the presheaf
`U ↦ {s ∈ Γ(f⁻¹U; F) | supp(s) proper over U}`. That presheaf is a sheaf when `N` is
Hausdorff (any `M`): a compact `K ⊆ ⋃ Uᵢ` is a finite union of compacts `Kⱼ ⊆ U_{iⱼ}`; for
non-Hausdorff `N` this is neither claimed nor refuted. For Hausdorff `N`, sheafifying would then
change nothing up to canonical isomorphism. Not claimed here: for `N` Hausdorff
(`[T2Space N]`), the sheaf property and the isomorphism
`Γ(U; f_! F) ≅ properSupportSections f F U` are not proved; (4.2.1) as printed
is the definition of `properSupportSections`, and `Γ(U; f_! F)` is the sheafified group.
The source's `f` is a real analytic map of paracompact real analytic manifolds; here `f` is any
continuous map of topological spaces and `F` any sheaf of abelian groups, all in one universe.
A module structure on `F` (the source's sheaves are sheaves of `ℂ`-vector spaces) is not carried
to `f_! F`; for sheaves of `R`-modules see `TopCat.Sheaf.properPushforwardModule`.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, (4.2.1).
Catalogue: rt-def-direct-image-proper-support. -/
noncomputable def properPushforward :
    TopCat.Sheaf AddCommGrpCat.{u} M ⥤ TopCat.Sheaf AddCommGrpCat.{u} N :=
  properPushforwardPresheafFunctor f ⋙ presheafToSheaf _ _

/-- `F ↦ properPushforwardPresheaf f F` is additive: a morphism of sheaves acts on the sections
with proper support by its components. Not stated in the source.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, (4.2.1).
Catalogue: rt-def-direct-image-proper-support. -/
instance : (properPushforwardPresheafFunctor f).Additive where
  map_add {F G φ ψ} := by ext U s; rfl

/-- `f_!` is an additive functor, as the composite of `properPushforwardPresheafFunctor f` and
sheafification; this is what lets its right derived functors be formed. Not stated in the
source.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, (4.2.1).
Catalogue: rt-def-direct-image-proper-support. -/
instance : (properPushforward f).Additive :=
  inferInstanceAs
    (properPushforwardPresheafFunctor f ⋙ presheafToSheaf _ AddCommGrpCat.{u}).Additive
end TopCat.Sheaf
