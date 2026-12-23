import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.TangleGeneral.Glued.Proofs.SingularOverTranspose
import Canon.TangleGeneral.Glued.Proofs.SingularOverTrivial

/-!
# Transposition of maps out of members over a value is a trivial fibration

When the images of smaller members and of their part include locally in the members and the part,
meeting the faces only in their own, the maps out of the members with a given value at the part are
weakly equivalent to the transposed maps out of the smaller members with the transposed value:
restriction is a trivial fibration and transposition is a bijection.

## Main results

* `TangleGeneral.Glued.RelativeOver.rlp_restrictFibre`: restriction over a value.
* `TangleGeneral.Glued.RelativeOver.rlp_fibreTranspose`: transposition is a trivial fibration.
* `TangleGeneral.Glued.RelativeOver.isWeakEquivalence_fibreTranspose`: the weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open TangleGeneral.Local (Diagram sing singMap IsTarget)

noncomputable section

namespace TangleGeneral.Glued.RelativeOver

variable {N : ℕ} {T K : SSet.{0}} {G G₂ : SimplexCategory ⥤ Diagram N}
  {P₂ P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N}
  {α₂ : elementDegree T ⋙ G₂ ⟶ P₂} {α : elementDegree T ⋙ G ⟶ P} {γ : G₂ ⟶ G} {φ : P₂ ⟶ P}

/-- Restriction over a value at the part. -/
abbrev restrictFibre (h : RelativeOver α₂ α γ φ) (Z : Diagram N) (c : K ⟶ sing G Z) :
    pullback (singOverValue Z α) c ⟶ pullback (singOverValue Z α₂) (c ≫ singMap γ Z) :=
  pullback.map _ _ _ _ (singOverRestrict φ Z) (𝟙 K) (singMap γ Z) (h.restrict_value Z).symm
    (Category.id_comp _).symm

/-- **Restriction over a value at the part is a trivial fibration.** -/
theorem rlp_restrictFibre (h : RelativeOver α₂ α γ φ) (h' : MeetsOver α) {Z : Diagram N}
    (hZ : IsTarget Z) (c : K ⟶ sing G Z) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (h.restrictFibre Z c) := by
  intro A B i hi
  have := h.rlp_restriction h' hZ i hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  let v₀ : B ⟶ pullback (singOverValue Z α₂) (singMap γ Z) :=
    pullback.lift (v ≫ pullback.fst _ _) (v ≫ pullback.snd _ _ ≫ c) (by
      simp only [Category.assoc, pullback.condition])
  have hu₁ : u ≫ pullback.fst _ _ ≫ singOverRestrict φ Z = i ≫ v ≫ pullback.fst _ _ := by
    have e := sq.w =≫ pullback.fst _ _
    simp only [restrictFibre, pullback.map, Category.assoc, pullback.lift_fst] at e
    exact e
  have hu₂ : u ≫ pullback.snd _ _ = i ≫ v ≫ pullback.snd _ _ := by
    have e := sq.w =≫ pullback.snd _ _
    simp only [restrictFibre, pullback.map, Category.assoc, pullback.lift_snd,
      Category.comp_id] at e
    exact e
  have sq₀ : CommSq (u ≫ pullback.fst _ _) i (h.restriction Z) v₀ := ⟨pullback.hom_ext
    (by
      simp only [restriction, v₀, Category.assoc, pullback.lift_fst]
      exact hu₁)
    (by
      simp only [restriction, v₀, Category.assoc, pullback.lift_snd, pullback.condition]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) hu₂).trans
        (by simp only [Category.assoc])))⟩
  have hd : sq₀.lift ≫ singOverValue Z α = (v ≫ pullback.snd _ _) ≫ c := by
    have e : (sq₀.lift ≫ h.restriction Z) ≫ pullback.snd _ _ = v₀ ≫ pullback.snd _ _ :=
      congrArg (· ≫ pullback.snd _ _) sq₀.fac_right
    simp only [restriction, v₀, Category.assoc, pullback.lift_snd] at e
    exact e.trans (Category.assoc _ _ _).symm
  have hd₁ : sq₀.lift ≫ singOverRestrict φ Z = v ≫ pullback.fst _ _ := by
    have e : (sq₀.lift ≫ h.restriction Z) ≫ pullback.fst _ _ = v₀ ≫ pullback.fst _ _ :=
      congrArg (· ≫ pullback.fst _ _) sq₀.fac_right
    simp only [restriction, v₀, Category.assoc, pullback.lift_fst] at e
    exact e
  refine CommSq.HasLift.mk' ⟨pullback.lift sq₀.lift (v ≫ pullback.snd _ _) hd, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, sq₀.fac_left]
    · rw [Category.assoc, pullback.lift_snd, hu₂]
  · refine pullback.hom_ext ?_ ?_
    · simp only [restrictFibre, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      exact hd₁
    · simp only [restrictFibre, pullback.map, Category.assoc, pullback.lift_snd,
        Category.comp_id]

section Transpose

variable {M : ℕ} {L : Diagram M ⥤ Diagram N} {R : Diagram N ⥤ Diagram M} (adj : L ⊣ R)
  {P' : (Functor.Elements T)ᵒᵖ ⥤ Diagram M} {G' : SimplexCategory ⥤ Diagram M}

/-- Transposition is a bijection on the maps out of members. -/
theorem isIso_singOverTranspose (Z : Diagram N) :
    IsIso (singOverTranspose adj (𝟙 (P' ⋙ L)) Z) := by
  have : ∀ l, IsIso ((singOverTranspose adj (𝟙 (P' ⋙ L)) Z).app l) := fun l ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun x y e ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨s, f⟩ := x
      obtain ⟨s', f'⟩ := y
      have e' := OverSimplex.mk.inj (e :)
      obtain rfl : s = s' := e'.1
      refine congrArg (OverSimplex.mk s) ?_
      simpa using eq_of_heq e'.2
    · exact ⟨⟨y.base, (adj.homEquiv _ _).symm y.map⟩,
        congrArg (OverSimplex.mk y.base) (by simp)⟩
  exact NatIso.isIso_of_isIso_app _

/-- Transposition is a bijection on the maps out of the degrees. -/
theorem isIso_singTranspose (Z : Diagram N) : IsIso (singTranspose adj (𝟙 (G' ⋙ L)) Z) := by
  have : ∀ l, IsIso ((singTranspose adj (𝟙 (G' ⋙ L)) Z).app l) := fun l ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun x y e ↦ ?_, fun y ↦ ?_⟩
    · exact (Category.id_comp _).symm.trans
        (((adj.homEquiv _ _).injective (e :)).trans (Category.id_comp _))
    · exact ⟨(adj.homEquiv _ _).symm y, (congrArg (adj.homEquiv _ _) (Category.id_comp _)).trans
        (Equiv.apply_symm_apply _ _)⟩
  exact NatIso.isIso_of_isIso_app _

/-- Transposition carries values at the image of a part to transposed values. -/
theorem singOverTranspose_id_value (Z : Diagram N) (α' : elementDegree T ⋙ G' ⟶ P') :
    singOverTranspose adj (𝟙 (P' ⋙ L)) Z ≫ singOverValue (R.obj Z) α' =
      singOverValue (G := G' ⋙ L) Z (Functor.whiskerRight α' L) ≫
        singTranspose adj (𝟙 (G' ⋙ L)) Z := by
  ext l x
  exact (adj.homEquiv_naturality_left (α'.app (element x.base)) _).symm.trans
    (congrArg (adj.homEquiv _ _) (show L.map (α'.app (element x.base)) ≫ 𝟙 _ ≫ x.map =
      𝟙 _ ≫ L.map (α'.app (element x.base)) ≫ x.map by
        rw [Category.id_comp, Category.id_comp]))

/-- **Transposition over a value is a trivial fibration.** -/
theorem rlp_fibreTranspose {α' : elementDegree T ⋙ G' ⟶ P'} {φ : P' ⋙ L ⟶ P}
    {ψ₀ : G' ⋙ L ⟶ G} (h : RelativeOver (Functor.whiskerRight α' L) α ψ₀ φ) (h' : MeetsOver α)
    {Z : Diagram N} (hZ : IsTarget Z) (c : K ⟶ sing G Z) (c' : K ⟶ sing G' (R.obj Z))
    (hc : c ≫ singTranspose adj ψ₀ Z = c') :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (fibreTranspose adj Z α α' h.comp c c' hc) := by
  have := isIso_singOverTranspose (P' := P') adj Z
  have := isIso_singTranspose (G' := G') adj Z
  let iso := pullback.map (singOverValue (G := G' ⋙ L) Z (Functor.whiskerRight α' L))
    (c ≫ singMap ψ₀ Z)
    (singOverValue (R.obj Z) α') c' (singOverTranspose adj (𝟙 (P' ⋙ L)) Z) (𝟙 K)
    (singTranspose adj (𝟙 (G' ⋙ L)) Z)
    (singOverTranspose_id_value adj Z α').symm
    (by
      rw [Category.id_comp, ← hc, Category.assoc]
      refine congrArg (c ≫ ·) ?_
      ext l f
      exact congrArg (adj.homEquiv _ _) (Category.id_comp _))
  have e : fibreTranspose adj Z α α' h.comp c c' hc = h.restrictFibre Z c ≫ iso := by
    refine pullback.hom_ext ?_ ?_
    · simp only [iso, fibreTranspose, restrictFibre, pullback.map, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc]
      refine congrArg (pullback.fst _ _ ≫ ·) ?_
      ext l x
      exact congrArg (OverSimplex.mk x.base) (congrArg (adj.homEquiv _ _) (Category.id_comp _).symm)
    · simp only [iso, fibreTranspose, restrictFibre, pullback.map, Category.assoc,
        pullback.lift_snd, Category.comp_id]
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (h.rlp_restrictFibre h' hZ c)
    (MorphismProperty.of_isIso _ iso)

/-- **Transposition over a value is a weak equivalence.** -/
theorem isWeakEquivalence_fibreTranspose {α' : elementDegree T ⋙ G' ⟶ P'} {φ : P' ⋙ L ⟶ P}
    {ψ₀ : G' ⋙ L ⟶ G} (h : RelativeOver (Functor.whiskerRight α' L) α ψ₀ φ) (h' : MeetsOver α)
    {Z : Diagram N} (hZ : IsTarget Z) (c : K ⟶ sing G Z) (c' : K ⟶ sing G' (R.obj Z))
    (hc : c ≫ singTranspose adj ψ₀ Z = c') :
    Canon.IsWeakEquivalence (fibreTranspose adj Z α α' h.comp c c' hc) :=
  Canon.IsWeakEquivalence.of_rlp (h.rlp_fibreTranspose adj h' hZ c c' hc)

end Transpose

end TangleGeneral.Glued.RelativeOver
