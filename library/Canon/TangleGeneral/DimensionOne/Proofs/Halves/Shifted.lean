import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Source
import Canon.TangleGeneral.Local.Proofs.AttachMono
import Canon.TangleGeneral.Local.Proofs.PointedTensor

/-!
# The source of the halves with a shift

The shift of a half is a parameter on the edge: the source times the edge, with the source itself
at the start.  If a part with a cell attached includes locally in the source and contains the
faces, then the faces times the edge with this part at the start, with the cell attached at the
start, include locally in the source times the edge.

## Main definitions

* `TangleGeneral.DimensionOne.shiftStart F`: a diagram at the start of its product with the edge.
* `TangleGeneral.DimensionOne.shiftedPart V u`: a part times the edge and a map at the start.
* `TangleGeneral.DimensionOne.shiftedHalves u`: this for the faces of the source of the halves.

## Main results

* `TangleGeneral.DimensionOne.mono_shifted`, `isLocal_shifted`: the attachment moved to the start.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (lift fst)
open TangleGeneral.Local (Diagram Sub IsLocal insertAt tensorFst isLocal_of_levelwise)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {N : ℕ} {F : Diagram N}

variable (F) in
/-- **A diagram at the start of its product with the edge.** -/
abbrev shiftStart : F ⟶ F ⋙ tensorRight (Δ[1] : SSet.{0}) :=
  insertAt F (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- The start is a weak equivalence at each index. -/
theorem isWeakEquivalence_shiftStart_app (d : (Fin N → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((shiftStart F).app d) :=
  (Canon.isWeakEquivalence_ι (F.obj d)).1

instance mono_shiftStart : Mono (shiftStart F) :=
  mono_of_mono_fac (show shiftStart F ≫ tensorFst F _ = 𝟙 F by
    ext d : 2
    simp [shiftStart, insertAt, tensorFst])

variable (V : Sub F) {P₀ : Diagram N} (u : P₀ ⟶ F)

/-- **A part times the edge and a map at the start.** -/
def shiftedPart : Sub (F ⋙ tensorRight (Δ[1] : SSet.{0})) :=
  Sub.union (Sub.preimage (tensorFst F _) V) (Sub.range (u ≫ shiftStart F))

/-- The map at the start, as a map into this part. -/
def toShiftedPart : P₀ ⟶ (shiftedPart V u).toDiagram :=
  Sub.lift (u ≫ shiftStart F) _ fun z ↦ Or.inr ⟨z, rfl⟩

variable {V u}

/-- When the image of a monomorphism contains the part, the start includes in it locally. -/
theorem isLocal_toShiftedPart [Mono u]
    (hV : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      V.Mem z → ∃ p, (u.app d).app l p = z) :
    IsLocal (toShiftedPart V u) := by
  have hinj : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ},
      Function.Injective ((u.app d).app l) := fun {d l} ↦
    (mono_iff_injective _).1 inferInstance
  let E := Sub.preimage (tensorFst F (Δ[1] : SSet.{0})) V
  let φ := u ≫ shiftStart F
  have hVW : E ≤ shiftedPart V u := Sub.le_union_left _ _
  have sq := Sub.isPushout_attach φ hVW (fun z ↦ Or.inr ⟨z, rfl⟩) (fun z hz ↦ hz)
    fun y y' _ _ e ↦ hinj (congrArg Prod.fst e :)
  let e := Sub.lift ((Sub.preimage φ E).ι ≫ u) V fun z ↦ by exact z.2
  have : IsIso e := Sub.isIso_lift _ _ (fun z ↦ by exact z.2)
    (fun h ↦ Subtype.ext (hinj h)) fun z hz ↦ by
      obtain ⟨p, rfl⟩ := hV z hz
      exact ⟨⟨p, hz⟩, rfl⟩
  let f := Sub.lift ((Sub.preimage φ E).ι ≫ φ) E fun z ↦ by exact z.2
  let g := Sub.lift (Functor.whiskerRight V.ι (tensorRight (Δ[1] : SSet.{0}))) E
    fun z ↦ by exact z.1.2
  have : IsIso g := Sub.isIso_lift _ _ (fun z ↦ by exact z.1.2)
    (fun h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
    fun z hz ↦ ⟨(⟨z.1, hz⟩, z.2), rfl⟩
  have hf : f = e ≫ shiftStart V.toDiagram ≫ g := by
    refine (cancel_mono E.ι).1 (Eq.trans rfl (Eq.trans ?_ rfl :
      (Sub.preimage φ E).ι ≫ φ = (e ≫ shiftStart V.toDiagram ≫ g) ≫ E.ι))
    ext d l z
    rfl
  have : Mono f := hf ▸ inferInstance
  have h : IsLocal f := hf ▸ (Local.isLocal_of_isIso e).comp
    ((isLocal_of_levelwise isWeakEquivalence_shiftStart_app).comp (Local.isLocal_of_isIso g))
  exact h.of_isPushout sq.flip

variable {A B : Diagram N} {a : A ⟶ P₀} {i : A ⟶ B} [Mono i] {κ : B ⟶ F}
  (w : a ≫ u = i ≫ κ)

include w in
omit [Mono i] in
/-- The cell at the start agrees with the map at the start. -/
theorem shifted_comm :
    (a ≫ toShiftedPart V u) ≫ (shiftedPart V u).ι = i ≫ κ ≫ shiftStart F := by
  refine (Category.assoc _ _ _).trans ?_
  change a ≫ u ≫ shiftStart F = _
  rw [reassoc_of% w]

include w in
/-- A part attached to along a monomorphism includes in the attachment. -/
theorem mono_of_mono_desc [Mono (pushout.desc u κ w)] : Mono u := by
  have : Mono (pushout.inl a i) := (NatTrans.mono_iff_mono_app _).2 fun d ↦
    (NatTrans.mono_iff_mono_app _).2 fun n ↦
      have h := (IsPushout.of_hasPushout a i).map
        ((evaluation (Fin N → SimplexCategory)ᵒᵖ SSet.{0}).obj d ⋙
          (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n)
      have : Mono ((i.app d).app n) := inferInstance
      Types.pushoutCocone_inr_mono_of_isColimit h.flip.isColimit
  rw [← pushout.inl_desc u κ w]
  infer_instance

omit [Mono i] in
open Classical in
/-- Off the boundary the cell is not identified with anything in the attachment. -/
theorem eq_and_ne_of_notMem_range {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : A ⟶ P₀) (q : (B.obj d).obj l) (hq : q ∉ Set.range ((i.app d).app l)) :
    (∀ q', q' ∉ Set.range ((i.app d).app l) → ((pushout.inr a i).app d).app l q =
      ((pushout.inr a i).app d).app l q' → q = q') ∧
    ∀ p, ((pushout.inl a i).app d).app l p ≠ ((pushout.inr a i).app d).app l q := by
  have h := (IsPushout.of_hasPushout a i).map
    ((evaluation (Fin N → SimplexCategory)ᵒᵖ SSet.{0}).obj d ⋙
      (evaluation SimplexCategoryᵒᵖ (Type 0)).obj l)
  let χ : (B.obj d).obj l → Option ((B.obj d).obj l) :=
    fun b ↦ if b ∈ Set.range ((i.app d).app l) then none else some b
  let D := h.desc (↾fun _ ↦ none) (↾χ) (by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (if_pos (Set.mem_range_self x)).symm)
  have hl : ∀ p, D (((pushout.inl a i).app d).app l p) = none := fun p ↦
    ConcreteCategory.congr_hom (h.inl_desc _ _ _) p
  have hr : ∀ b, D (((pushout.inr a i).app d).app l b) = χ b := fun b ↦
    ConcreteCategory.congr_hom (h.inr_desc _ _ _) b
  refine ⟨fun q' hq' e ↦ ?_, fun p e ↦ ?_⟩
  · have := (hr q).symm.trans ((congrArg D e).trans (hr q'))
    simp only [χ, if_neg hq, if_neg hq'] at this
    exact Option.some.inj this
  · have := (hl p).symm.trans ((congrArg D e).trans (hr q))
    simp only [χ, if_neg hq] at this
    exact Option.some_ne_none q this.symm

section

variable [Mono (pushout.desc u κ w)]
  (hV : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
    V.Mem z → ∃ p, (u.app d).app l p = z)

omit [Mono i] in
include hV in
/-- **The attachment at the start is a part.** -/
theorem mono_shifted :
    Mono (pushout.desc (shiftedPart V u).ι (κ ≫ shiftStart F) (shifted_comm (V := V) w)) := by
  have hd : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ},
      Function.Injective (((pushout.desc u κ w).app d).app l) := fun {d l} ↦
    (mono_iff_injective _).1 inferInstance
  have hl : ∀ {d l} (p : (P₀.obj d).obj l), ((pushout.desc u κ w).app d).app l
      (((pushout.inl a i).app d).app l p) = (u.app d).app l p := fun {d l} p ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pushout.inl_desc u κ w) d) l) p
  have hr : ∀ {d l} (b : (B.obj d).obj l), ((pushout.desc u κ w).app d).app l
      (((pushout.inr a i).app d).app l b) = (κ.app d).app l b := fun {d l} b ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pushout.inr_desc u κ w) d) l) b
  refine Local.mono_pushout_desc _ (fun {d l} q q' hq hq' e ↦ ?_) fun {d l} q z hq e ↦ ?_
  · have h := hd ((hr q).trans ((congrArg Prod.fst e :).trans (hr q').symm))
    exact (eq_and_ne_of_notMem_range a q hq).1 q' hq' h
  · have hp : ∃ p, (u.app d).app l p = (κ.app d).app l q := by
      rcases z.2 with hz | ⟨p, hp⟩
      · exact hV _ (cast (congrArg V.Mem (congrArg Prod.fst e :)).symm hz)
      · exact ⟨p, (congrArg Prod.fst hp :).trans (congrArg Prod.fst e :).symm⟩
    obtain ⟨p, hp⟩ := hp
    exact (eq_and_ne_of_notMem_range a q hq).2 p (hd ((hl p).trans (hp.trans (hr q).symm)))

include hV in
/-- **The attachment at the start includes locally.** -/
theorem isLocal_shifted (h : IsLocal (pushout.desc u κ w)) :
    IsLocal (pushout.desc (shiftedPart V u).ι (κ ≫ shiftStart F) (shifted_comm (V := V) w)) := by
  have := mono_of_mono_desc w
  let s := pushout.map a i (a ≫ toShiftedPart V u) i (toShiftedPart V u) (𝟙 B) (𝟙 A)
    (Category.id_comp _).symm (by simp)
  have hs : IsLocal s := IsLocal.pushout_map (IsPushout.of_hasPushout a i)
    (IsPushout.of_hasPushout (a ≫ toShiftedPart V u) i) (p := 𝟙 A) (q := toShiftedPart V u)
    (r := 𝟙 B) (Category.id_comp _).symm (by simp) (pushout.inl_desc _ _ _)
    (pushout.inr_desc _ _ _) (Local.isLocal_of_isIso _) (isLocal_toShiftedPart hV)
    (Local.isLocal_of_isIso _)
  refine hs.of_comp_left ?_
  convert h.comp (isLocal_of_levelwise isWeakEquivalence_shiftStart_app) using 1
  apply pushout.hom_ext
  · rw [← Category.assoc, pushout.inl_desc, Category.assoc, pushout.inl_desc,
      ← Category.assoc, pushout.inl_desc]
    rfl
  · rw [← Category.assoc, pushout.inr_desc, Category.assoc, pushout.inr_desc, Category.id_comp,
      ← Category.assoc, pushout.inr_desc]

end

/-- **The faces of the source of the halves times the edge, and a map at the start.** -/
abbrev shiftedHalves {k : ℕ} {P₀ : Diagram (k + (0 + 1))} (u : P₀ ⟶ halfSource k) :
    Sub (halfSource k ⋙ tensorRight (Δ[1] : SSet.{0})) :=
  shiftedPart (halfFaces k) u

end TangleGeneral.DimensionOne
