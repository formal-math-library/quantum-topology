/-
Tests for mapping cylinders of simplicial sets.
-/
import Canon.Published3.SimplicialSet.MappingCylinder
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Tests for `Published3.SimplicialMappingCylinder`

* Maps out of the mapping cylinder; the two ends are disjoint copies of `A` and `B`.
* The map `f` is the inclusion of `A` followed by the retraction to `B`, to which the deformation
  leads.
* The mapping cylinder of the identity is the cylinder, for a point an edge.
-/

namespace Published3

namespace SimplicialMappingCylinderSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open SimplicialMappingCylinder

variable {A B : SSet.{u}} (f : A ⟶ B)

/-- The end `A × {1}` of the cylinder is glued to `B` along `f`. -/
theorem ι₁_body : SSet.ι₁ ≫ body f = f ≫ top f :=
  pushout.condition

/-- A map out of the mapping cylinder is a map of the cylinder and a map of `B` which agree along
`f`. -/
theorem existsUnique_desc {X : SSet.{u}} (g : A ⊗ Δ[1] ⟶ X) (h : B ⟶ X)
    (w : SSet.ι₁ ≫ g = f ≫ h) :
    ∃! k : SimplicialMappingCylinder f ⟶ X, body f ≫ k = g ∧ top f ≫ k = h :=
  ⟨pushout.desc g h w, ⟨pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩, fun _ hk =>
    pushout.hom_ext (hk.1.trans (pushout.inl_desc _ _ _).symm)
      (hk.2.trans (pushout.inr_desc _ _ _).symm)⟩

/-- The map `f` is the inclusion of `A` followed by the retraction. -/
theorem start_retraction : start f ≫ retraction f = f :=
  congrArg (SSet.ι₀ ≫ ·) (pushout.inl_desc (fst A Δ[1] ≫ f) (𝟙 B) (by simp))

/-- The retraction is the identity on `B`. -/
theorem top_retraction : top f ≫ retraction f = 𝟙 B :=
  pushout.inr_desc _ _ _

/-- `B` is a part of the mapping cylinder. -/
theorem mono_top : Mono (top f) := by
  have := top_retraction f
  exact mono_of_mono_fac this

/-- `A` is a part of the mapping cylinder, also when `f` is not injective. -/
theorem mono_start : Mono (start f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  induction n using Opposite.rec with | _ n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  rw [mono_iff_injective]
  intro a b h
  have hp := (IsPushout.of_hasPushout (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) f).map
    ((evaluation _ _).obj (op ⦋n⦌))
  have hι : Mono ((SSet.ι₁ : A ⟶ A ⊗ Δ[1]).app (op ⦋n⦌)) := by
    rw [mono_iff_injective]
    exact fun x y hxy => congrArg Prod.fst hxy
  let e := hp.isColimit.coconePointUniqueUpToIso
    (Types.Pushout.isColimitCocone ((SSet.ι₁ : A ⟶ A ⊗ Δ[1]).app (op ⦋n⦌)) (f.app (op ⦋n⦌)))
  have he : ∀ x : (A ⊗ Δ[1]).obj (op ⦋n⦌),
      e.hom ((body f).app (op ⦋n⦌) x) = Quot.mk _ (Sum.inl x) := fun x =>
    ConcreteCategory.congr_hom (hp.isColimit.comp_coconePointUniqueUpToIso_hom
      (Types.Pushout.isColimitCocone _ _) WalkingSpan.left) x
  have h' : e.hom ((body f).app (op ⦋n⦌) ((SSet.ι₀ : A ⟶ A ⊗ Δ[1]).app (op ⦋n⦌) a)) =
      e.hom ((body f).app (op ⦋n⦌) ((SSet.ι₀ : A ⟶ A ⊗ Δ[1]).app (op ⦋n⦌) b)) :=
    congrArg e.hom h
  rw [he, he] at h'
  rcases (Types.Pushout.inl_rel'_inl_iff _ _ _ _).1
    ((Types.Pushout.quot_mk_eq_iff _ _ _ _).1 h') with h' | ⟨x, -, -, hx, -⟩
  · exact congrArg Prod.fst h'
  · have h2 := congrArg (fun z : (A ⊗ Δ[1]).obj (op ⦋n⦌) => (z.2 : Δ[1].obj (op ⦋n⦌)) 0) hx
    simp at h2

/-- The ends `A` and `B` of the mapping cylinder have no simplex in common. -/
theorem start_ne_top {n : ℕ} (a : A _⦋n⦌) (b : B _⦋n⦌) :
    (start f).app (op ⦋n⦌) a ≠ (top f).app (op ⦋n⦌) b := by
  intro h
  let k : SimplicialMappingCylinder f ⟶ Δ[1] := pushout.desc (snd A Δ[1])
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (by simp [SSet.comp_const])
  have h₀ : start f ≫ k = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    congrArg (SSet.ι₀ ≫ ·) (pushout.inl_desc _ _ _)
  have h₁ : top f ≫ k = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := pushout.inr_desc _ _ _
  have h2 := (ConcreteCategory.congr_hom (congr_app h₀ (op ⦋n⦌)) a).symm.trans
    ((congrArg (k.app (op ⦋n⦌)) h).trans (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋n⦌)) b))
  have h3 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ => z 0) h2
  exact absurd h3 (show ¬ (0 : Fin 2) = 1 by decide)

/-- During the deformation the free end `A` runs through the whole cylinder. -/
theorem start_push : start f ▷ Δ[1] ≫ (push f).h = body f := by
  have h : SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ (α_ A Δ[1] Δ[1]).hom ≫ A ◁ HigherCat.intervalMax =
      𝟙 _ := by
    ext : 1
    · simp
    · have h' : SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ (α_ A Δ[1] Δ[1]).hom ≫ snd _ _ =
          snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
        ext : 1 <;> simp [SSet.comp_const]
      simp only [Category.assoc, whiskerLeft_snd]
      rw [reassoc_of% h', HigherCat.lift_const_zero_id_intervalMax, Category.comp_id,
        Category.id_comp]
  rw [start, comp_whiskerRight, Category.assoc]
  refine (congrArg (SSet.ι₀ ▷ Δ[1] ≫ ·) ((isPushout_whiskerRight f).inl_desc _ _ _)).trans ?_
  exact (reassoc_of% h) (body f)

/-- The deformation leaves `B` where it is. -/
theorem top_push : top f ▷ Δ[1] ≫ (push f).h = fst _ _ ≫ top f :=
  (isPushout_whiskerRight f).inr_desc _ _ _

/-- The mapping cylinder of the identity is the cylinder. -/
theorem isIso_body_id (A : SSet.{u}) : IsIso (body (𝟙 A)) :=
  inferInstanceAs (IsIso (pushout.inl _ _))

/-- The mapping cylinder of the identity of a point is an edge, and its free end is the vertex `0`,
where the edge starts. -/
theorem exists_iso_point : ∃ e : SimplicialMappingCylinder (𝟙 (Δ[0] : SSet.{u})) ≅ Δ[1],
    start (𝟙 (Δ[0] : SSet.{u})) ≫ e.hom = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  have h : IsIso (snd Δ[0] (Δ[1] : SSet.{u})) :=
    ⟨lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      CartesianMonoidalCategory.hom_ext _ _ SSet.stdSimplex.ext₀ rfl, rfl⟩
  have := isIso_body_id (Δ[0] : SSet.{u})
  exact ⟨(asIso (body (𝟙 (Δ[0] : SSet.{u})))).symm ≪≫ asIso (snd Δ[0] Δ[1]),
    (Category.assoc _ _ _).trans ((congrArg (SSet.ι₀ ≫ ·) (IsIso.hom_inv_id_assoc _ _)).trans rfl)⟩

/-- The cylinder over the interval is not a part of the mapping cylinder of the map of the
interval to the point, whose end has only one vertex. -/
theorem not_mono_body (f : (Δ[1] : SSet.{u}) ⟶ Δ[0]) : ¬ Mono (body f) := by
  intro h
  have h₁ : Mono (f ≫ top f) := by
    rw [← ι₁_body]
    have : Mono (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :=
      mono_of_mono_fac (SSet.ι₁_fst Δ[1])
    exact mono_comp _ _
  have h₂ : Mono f := mono_of_mono f (top f)
  have h₃ := (cancel_mono f).1 (SSet.stdSimplex.isTerminalObj₀.hom_ext
    (SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ f)
    (SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ f))
  have h₄ := ConcreteCategory.congr_hom (congr_app h₃ (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)
  exact absurd (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => z 0) h₄)
    (show ¬ (0 : Fin 2) = 1 by decide)

end SimplicialMappingCylinderSanity

end Published3
