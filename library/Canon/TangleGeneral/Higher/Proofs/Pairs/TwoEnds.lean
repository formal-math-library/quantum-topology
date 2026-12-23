import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachEnds
import Canon.TangleGeneral.Higher.Proofs.Pairs.Ends

/-!
# Attaching moving cells with two ends

Let cells move in a larger class, meeting the smaller one over their boundary and at their two
ends, the last of them older than the first.  At each index let a part of the larger class cover
it with the smaller one, let its older families include in it by a weak equivalence and let the
first positions of the cells map by one onto its other families in the smaller class.  Then the
moving cells attach the larger class; nothing is asked of the last positions.

## Main results

* `TangleGeneral.Higher.isAttached_of_twoEnds`: **attaching from the two legs.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open TangleGeneral.Local (Diagram IsLocal Sub isLocal_of_levelwise)
open TangleGeneral.Generation (IsAttached relBoundary pathEnds IsOnBoundary)

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ} {F : Diagram N} {U W : Sub F}

/-- **Attaching by two disjoint ends.**  At each index the larger class is the smaller one and a
part which meets it in two disjoint parts: one includes in it by a weak equivalence, as its
preimage does, and the preimage of the other maps onto it by one. -/
theorem isAttached_of_parts_twoEnds {P : Diagram N} (φ : P ⟶ F) (A₀ : Sub P)
    (hA₀ : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (P.obj K).obj l),
      U.Mem ((φ.app K).app l z) ↔ A₀.Mem z)
    (hφ : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (P.obj K).obj l),
      W.Mem ((φ.app K).app l z))
    (hUW : U ≤ W) (A E Z : ∀ K, (F.obj K).Subcomplex) (hAE : ∀ K, A K ⊓ E K = ⊥)
    (hmeet : ∀ K, A K ⊔ E K = Z K ⊓ U.set K) (hcov : ∀ K, Z K ⊔ U.set K = W.set K)
    (hA : ∀ K, Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show A K ≤ Z K from (le_sup_left.trans (hmeet K).le).trans inf_le_left)))
    (h₀ : ∀ K, Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show (A K).preimage (φ.app K) ≤ (Z K).preimage (φ.app K) from
        fun _ _ hx ↦ (((hmeet K).le _ (Or.inl hx) : _)).1)))
    (h₁ : ∀ K, Canon.IsWeakEquivalence
      (CategoryTheory.Subfunctor.fromPreimage (E K) (φ.app K))) :
    IsAttached A₀.ι (Sub.lift (A₀.ι ≫ φ) U fun z ↦ (hA₀ z.1).2 z.2) (Sub.lift φ W hφ)
      (Sub.homOfLE hUW) := by
  obtain rfl : A₀ = Sub.preimage φ U := Sub.ext fun z ↦ (hA₀ z).symm
  refine ⟨rfl, isLocal_of_levelwise fun K ↦ ?_⟩
  have hle : A K ⊔ E K ≤ Z K := (hmeet K).le.trans inf_le_left
  let a := Sub.lift ((Sub.preimage φ U).ι ≫ φ) U fun z ↦ z.2
  let b := (Sub.preimage φ U).ι
  let f := φ.app K
  let i : ((A K ⊔ E K).preimage f : SSet.{0}) ⟶ ((Z K).preimage f : SSet.{0}) :=
    SSet.Subcomplex.homOfLE fun _ _ hx ↦ hle _ hx
  have hcover : (Z K).preimage f ⊔ (Sub.preimage φ U).set K = ⊤ := top_le_iff.1 fun l z _ ↦
    (show f.app l z ∈ (Z K ⊔ U.set K).obj l from (hcov K).symm ▸ hφ z :)
  have sqP : IsPushout i
      (SSet.Subcomplex.homOfLE (show (A K ⊔ E K).preimage f ≤ (Sub.preimage φ U).set K from
        fun _ _ hx ↦ ((hmeet K).le _ hx).2))
      ((Z K).preimage f).ι (b.app K) := by
    have hinf : (Z K).preimage f ⊓ (Sub.preimage φ U).set K = (A K ⊔ E K).preimage f := by
      rw [hmeet K]; rfl
    exact (SSet.Subcomplex.BicartSq.isPushout ⟨hcover, hinf⟩).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (SSet.Subcomplex.topIso _) rfl rfl rfl rfl
  have sqQ := sqP.paste_vert ((IsPushout.of_hasPushout a b).map ((evaluation _ _).obj K)).flip
  let fAE : ((A K ⊔ E K).preimage f : SSet.{0}) ⟶
      ((A K ⊔ E K : (F.obj K).Subcomplex) : SSet.{0}) :=
    CategoryTheory.Subfunctor.fromPreimage (A K ⊔ E K) f
  let k : ((A K ⊔ E K : (F.obj K).Subcomplex) : SSet.{0}) ⟶ (U.set K : SSet.{0}) :=
    SSet.Subcomplex.homOfLE ((hmeet K).le.trans inf_le_right)
  have hk : SSet.Subcomplex.homOfLE (show (A K ⊔ E K).preimage f ≤ (Sub.preimage φ U).set K from
      fun _ _ hx ↦ ((hmeet K).le _ hx).2) ≫ a.app K = fAE ≫ k := rfl
  let il : (U.set K : SSet.{0}) ⟶ (pushout a b).obj K := (pushout.inl a b).app K
  let ir : ((Z K).preimage f : SSet.{0}) ⟶ (pushout a b).obj K :=
    ((Z K).preimage f).ι ≫ (pushout.inr a b).app K
  have hw : fAE ≫ k ≫ il = i ≫ ir :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ il) hk.symm)).trans sqQ.w.symm
  have sqN : IsPushout k (pushout.inl fAE i) il (pushout.desc (k ≫ il) ir hw) := by
    refine IsPushout.of_left (?_ : IsPushout (fAE ≫ k) i _ _) (pushout.inl_desc _ _ _).symm
      (IsPushout.of_hasPushout fAE i)
    rw [show pushout.inr fAE i ≫ pushout.desc (k ≫ il) ir hw = ir from pushout.inr_desc _ _ _]
    exact hk ▸ sqQ.flip
  have sqW : IsPushout k (SSet.Subcomplex.homOfLE hle) ((Sub.homOfLE hUW).app K)
      (SSet.Subcomplex.homOfLE (show Z K ≤ W.set K from hcov K ▸ le_sup_left)) :=
    (SSet.Subcomplex.BicartSq.isPushout ⟨hcov K, (hmeet K).symm⟩).flip
  have : Mono k := inferInstanceAs (Mono (SSet.Subcomplex.homOfLE
    ((hmeet K).le.trans inf_le_right : A K ⊔ E K ≤ U.set K)))
  have hl : il ≫ (pushout.desc (Sub.homOfLE hUW) (Sub.lift φ W hφ) rfl :
      pushout a b ⟶ W.toDiagram).app K = (Sub.homOfLE hUW).app K :=
    congrArg (fun t ↦ NatTrans.app t K) (pushout.inl_desc (Sub.homOfLE hUW) _ _)
  have hr : (pushout.inr a b).app K ≫ (pushout.desc (Sub.homOfLE hUW) (Sub.lift φ W hφ) rfl :
      pushout a b ⟶ W.toDiagram).app K = (Sub.lift φ W hφ).app K :=
    congrArg (fun t ↦ NatTrans.app t K) (pushout.inr_desc (Sub.homOfLE hUW) _ _)
  refine Canon.IsWeakEquivalence.of_isPushout_map sqN sqW (a := 𝟙 _) (b := 𝟙 _)
    (c := Canon.IsWeakEquivalence.twoEndsDesc f hle)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((pushout.inl_desc _ _ _).trans (Category.id_comp _).symm) (hl.trans (Category.id_comp _).symm)
    (pushout.hom_ext ?_ ?_) (.of_isIso (𝟙 _)) (.of_isIso (𝟙 _))
    (Canon.IsWeakEquivalence.desc_twoEnds (f := f) (hAE K) hle (hA K) (h₀ K) (h₁ K))
  · refine ((pushout.inl_desc_assoc _ _ _ _).trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg (k ≫ ·) hl).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) (show
      pushout.inl fAE i ≫ Canon.IsWeakEquivalence.twoEndsDesc f hle =
      SSet.Subcomplex.homOfLE hle from pushout.inl_desc _ _ _)).trans rfl
  · refine ((pushout.inr_desc_assoc _ _ _ _).trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg (((Z K).preimage f).ι ≫ ·) hr).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) (show
      pushout.inr fAE i ≫ Canon.IsWeakEquivalence.twoEndsDesc f hle =
      CategoryTheory.Subfunctor.fromPreimage (Z K) f from pushout.inr_desc _ _ _)).trans rfl

variable {a : Fin N → SimplexCategory} {S : SSet.{0}} {V : Sub F}
  (H : representable.{0} a ⋙ tensorRight (S ⊗ Δ[1]) ⟶ F)

/-- The cells off the boundary at an index. -/
def offBoundary (a : Fin N → SimplexCategory) (S : SSet.{0})
    (K : (Fin N → SimplexCategory)ᵒᵖ) :
    ((representable.{0} a ⋙ tensorRight S).obj K).Subcomplex where
  obj _ := {z | ¬ IsOnBoundary a z.1.down}
  map _ _ hz := hz

/-- **Off the boundary the moving cells are a cylinder**: their last positions include in them by
a weak equivalence. -/
theorem isWeakEquivalence_offBoundary_lastEnd (a : Fin N → SimplexCategory) (S : SSet.{0})
    (K : (Fin N → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show offBoundary a (S ⊗ Δ[1]) K ⊓ (relBoundary a (lastEnd S)).set K ≤
        offBoundary a (S ⊗ Δ[1]) K from inf_le_left)) := by
  let O := offBoundary a S K
  let Off := offBoundary a (S ⊗ Δ[1]) K
  let Off₁ := Off ⊓ (relBoundary a (lastEnd S)).set K
  let e₁ : (O : SSet.{0}) ⟶ (Off₁ : SSet.{0}) :=
    SSet.Subcomplex.lift (O.ι ≫ (cellPathEnd a SSet.ι₁).app K) (by
      rintro l _ ⟨t, rfl⟩
      exact ⟨t.2, Or.inr ⟨t.1.2, rfl⟩⟩)
  let e : (O : SSet.{0}) ⊗ Δ[1] ⟶ (Off : SSet.{0}) :=
    SSet.Subcomplex.lift (O.ι ▷ Δ[1] ≫ (α_ ((representable.{0} a).obj K) S Δ[1]).hom) (by
      rintro l _ ⟨z, rfl⟩
      exact z.1.2)
  have : IsIso e₁ := (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) h :)
        (congrArg (fun z ↦ z.1.2.1) h :)), fun z ↦ by
      by_cases h : IsOnBoundary a z.1.1.down
      · exact absurd h z.2.1
      · obtain ⟨y, hy⟩ := z.2.2.resolve_left h
        exact ⟨⟨(z.1.1, y), h⟩, Subtype.ext (Prod.ext rfl hy)⟩⟩
  have : IsIso e := (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ Prod.ext (Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) h :)
        (congrArg (fun z ↦ z.1.2.1) h :))) (congrArg (fun z ↦ z.1.2.2) h :),
      fun z ↦ ⟨(⟨(z.1.1, z.1.2.1), z.2⟩, z.1.2.2), rfl⟩⟩
  refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso e₁)).1 ?_
  rw [show e₁ ≫ SSet.Subcomplex.homOfLE (show Off₁ ≤ Off from inf_le_left) = SSet.ι₁ ≫ e from
    rfl]
  exact (Canon.isWeakEquivalence_ι _).2.comp (.of_isIso e)

/-- **Attaching from the two legs.**  The moving cells have old boundary and old last position
and meet the smaller class only over the boundary and at the ends; at each index a part covers
the larger class with the smaller one and contains the cells off the boundary, its old families
include in it by a weak equivalence and the first positions map by one onto its other families
in the smaller class. -/
theorem isAttached_of_twoEnds (hVU : V ≤ U) (hUW : U ≤ W)
    (hW : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((representable.{0} a ⋙ tensorRight (S ⊗ Δ[1])).obj K).obj l),
      W.Mem ((H.app K).app l z))
    (hold : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((representable.{0} a ⋙ tensorRight (S ⊗ Δ[1])).obj K).obj l),
      (relBoundary a (lastEnd S)).Mem z → V.Mem ((H.app K).app l z))
    (hU : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((representable.{0} a ⋙ tensorRight (S ⊗ Δ[1])).obj K).obj l),
      U.Mem ((H.app K).app l z) → (relBoundary a (pathEnds S)).Mem z)
    (hends : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((representable.{0} a ⋙ tensorRight (S ⊗ Δ[1])).obj K).obj l),
      (relBoundary a (pathEnds S)).Mem z → U.Mem ((H.app K).app l z))
    (hnew : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (t : ((representable.{0} a ⋙ tensorRight S).obj K).obj l),
      V.Mem (((cellPathEnd a SSet.ι₀ ≫ H).app K).app l t) → IsOnBoundary a t.1.down)
    (Z E : ∀ K, (F.obj K).Subcomplex) (hcov : ∀ K, Z K ⊔ U.set K = W.set K)
    (hEmem : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ} (z : (F.obj K).obj l),
      z ∈ (E K).obj l ↔ z ∈ (Z K).obj l ∧ U.Mem z ∧ ¬ V.Mem z)
    (hcell : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
      (z : ((representable.{0} a ⋙ tensorRight (S ⊗ Δ[1])).obj K).obj l),
      ¬ IsOnBoundary a z.1.down → (H.app K).app l z ∈ (Z K).obj l)
    (hA : ∀ K, Canon.IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (show Z K ⊓ V.set K ≤ Z K from inf_le_left)))
    (hE : ∀ K, Canon.IsWeakEquivalence
      (CategoryTheory.Subfunctor.fromPreimage (E K) ((cellPathEnd a SSet.ι₀ ≫ H).app K))) :
    IsAttached (relBoundary a (pathEnds S)).ι
      (Sub.lift ((relBoundary a (pathEnds S)).ι ≫ H) U fun z ↦ hends z.1 z.2)
      (Sub.lift H W hW) (Sub.homOfLE hUW) := by
  refine isAttached_of_parts_twoEnds H _ (fun z ↦ ⟨hU z, hends z⟩) hW hUW
    (fun K ↦ Z K ⊓ V.set K) E Z
    (fun K ↦ le_antisymm (fun _ z hz ↦ (((hEmem K z).1 hz.2).2.2 hz.1.2).elim) bot_le)
    (fun K ↦ le_antisymm (sup_le (inf_le_inf_left _ fun _ z hz ↦ hVU z hz)
      fun _ z hz ↦ ⟨((hEmem K z).1 hz).1, ((hEmem K z).1 hz).2.1⟩)
      fun _ z hz ↦ (em (V.Mem z)).imp (⟨hz.1, ·⟩) fun h ↦ (hEmem K z).2 ⟨hz.1, hz.2, h⟩)
    hcov hA (fun K ↦ ?_) fun K ↦ ?_
  · -- off the boundary the part is a cylinder
    let f := H.app K
    let Off := offBoundary a (S ⊗ Δ[1]) K
    let Off₁ := Off ⊓ (relBoundary a (lastEnd S)).set K
    have hmem : ∀ {l : SimplexCategoryᵒᵖ}
        (z : ((representable.{0} a ⋙ tensorRight (S ⊗ Δ[1])).obj K).obj l),
        f.app l z ∈ (Z K ⊓ V.set K).obj l ↔
          f.app l z ∈ (Z K).obj l ∧ (relBoundary a (lastEnd S)).Mem z := by
      refine fun z ↦ and_congr_right fun _ ↦ ⟨fun hz ↦ ?_, hold z⟩
      obtain ⟨v, x⟩ := z
      rcases hU _ (hVU _ hz) with h | ⟨y, rfl⟩ | h
      · exact Or.inl h
      · exact Or.inl (hnew ((v, y) : _ × _) hz)
      · exact Or.inr h
    have hinf : (Z K ⊓ V.set K).preimage f ⊓ Off = Off₁ := Subfunctor.ext (funext fun l ↦
      Set.ext fun z ↦ ⟨fun h ↦ ⟨h.2, ((hmem z).1 h.1).2⟩,
        fun h ↦ ⟨(hmem z).2 ⟨hcell K z h.1, h.2⟩, h.1⟩⟩)
    have hsup : (Z K ⊓ V.set K).preimage f ⊔ Off = (Z K).preimage f := by
      refine le_antisymm (sup_le (fun _ z h ↦ h.1) fun _ z h ↦ hcell K z h) fun l z h ↦ ?_
      exact (em (IsOnBoundary a z.1.down)).imp (fun hz ↦ (hmem z).2 ⟨h, Or.inl hz⟩) id
    have sqA : IsPushout (SSet.Subcomplex.homOfLE (show Off₁ ≤ (Z K ⊓ V.set K).preimage f from
          hinf ▸ inf_le_left))
        (SSet.Subcomplex.homOfLE (show Off₁ ≤ Off from inf_le_left))
        (SSet.Subcomplex.homOfLE (show (Z K ⊓ V.set K).preimage f ≤ (Z K).preimage f from
          fun _ z h ↦ h.1))
        (SSet.Subcomplex.homOfLE (show Off ≤ (Z K).preimage f from hsup ▸ le_sup_right)) :=
      SSet.Subcomplex.BicartSq.isPushout ⟨hsup, hinf⟩
    exact Canon.IsWeakEquivalence.of_isPushout sqA
      (isWeakEquivalence_offBoundary_lastEnd a S K)
  · -- the new families of the smaller class are the first positions
    let f := H.app K
    let e₀ : ((E K).preimage ((cellPathEnd a SSet.ι₀ ≫ H).app K) : SSet.{0}) ⟶
        ((E K).preimage f : SSet.{0}) :=
      SSet.Subcomplex.lift (((E K).preimage ((cellPathEnd a SSet.ι₀ ≫ H).app K)).ι ≫
        (cellPathEnd a SSet.ι₀).app K) (by
        rintro l _ ⟨t, rfl⟩
        exact t.2)
    have : IsIso e₀ := (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
      ⟨fun x y h ↦ Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) h :)
          (congrArg (fun z ↦ z.1.2.1) h :)), fun z ↦ by
        rcases hU z.1 ((hEmem K _).1 z.2).2.1 with h | ⟨y, hy⟩ | h
        · exact absurd (hold z.1 (Or.inl h)) ((hEmem K _).1 z.2).2.2
        · have e : ((z.1.1, (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app l y) :
              ((representable.{0} a ⋙ tensorRight (S ⊗ Δ[1])).obj K).obj l) = z.1 :=
            Prod.ext rfl hy
          exact ⟨⟨(z.1.1, y), (congrArg (fun x ↦ f.app l x ∈ (E K).obj l) e).mpr z.2⟩,
            Subtype.ext e⟩
        · exact absurd (hold z.1 (Or.inr h)) ((hEmem K _).1 z.2).2.2⟩
    exact (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso e₀)).1 (hE K)

end TangleGeneral.Higher
