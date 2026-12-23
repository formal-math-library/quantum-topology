/-
Tests for the standard presentation of a surface group.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Published2.SurfacePresentation
import Canon.Surface.StandardGenerators.Sanity

/-!
# Tests for the standard presentation of a surface group

Values on the generators and uniqueness; the closed orientable surfaces of every genus and their
standard systems of generators; the two coordinate circles of the torus as an example, and loops on
the torus that satisfy the relation and do not present its group.
-/

namespace Published2.SurfacePresentation.Sanity

open scoped commutatorElement

variable {π : Type*} [Group π] {g : ℕ} (a b : Fin g → π)

section Values

variable (h : (FreeGroup.lift (Sum.elim a b)).IsPresentation {SurfaceGroup.relator g})

/-- Value. The letter `A i` goes to `a i`. -/
theorem presentation_inl (i : Fin g) : presentation a b h (PresentedGroup.of (Sum.inl i)) = a i :=
  FreeGroup.lift_apply_of

/-- Value. The letter `B i` goes to `b i`. -/
theorem presentation_inr (i : Fin g) : presentation a b h (PresentedGroup.of (Sum.inr i)) = b i :=
  FreeGroup.lift_apply_of

/-- Property. The presentation is determined by its values on the generators. -/
theorem presentation_unique (φ : SurfaceGroup g →* π)
    (ha : ∀ i, φ (PresentedGroup.of (Sum.inl i)) = a i)
    (hb : ∀ i, φ (PresentedGroup.of (Sum.inr i)) = b i) : φ = presentation a b h :=
  PresentedGroup.ext fun x => by
    rcases x with i | i
    exacts [(ha i).trans (presentation_inl a b h i).symm,
      (hb i).trans (presentation_inr a b h i).symm]

end Values

/-- Property. Every isomorphism from the surface group is the standard presentation by the images of
the generators. -/
theorem exists_eq_presentation (e : SurfaceGroup g ≃* π) :
    ∃ h, e = presentation (fun i => e (PresentedGroup.of (Sum.inl i)))
      (fun i => e (PresentedGroup.of (Sum.inr i))) h := by
  have hl : e.toMonoidHom.comp (PresentedGroup.mk {SurfaceGroup.relator g}) =
      FreeGroup.lift (Sum.elim (fun i => e (PresentedGroup.of (Sum.inl i)))
        fun i => e (PresentedGroup.of (Sum.inr i))) := FreeGroup.ext_hom _ _ fun x => by
    rw [FreeGroup.lift_apply_of]
    rcases x with i | i <;> rfl
  have h : (FreeGroup.lift (Sum.elim (fun i => e (PresentedGroup.of (Sum.inl i)))
      fun i => e (PresentedGroup.of (Sum.inr i)))).IsPresentation {SurfaceGroup.relator g} := by
    rw [← hl]
    refine ⟨e.surjective.comp (PresentedGroup.mk_surjective _), ?_⟩
    rw [← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 e.injective, MonoidHom.comap_bot]
    exact QuotientGroup.ker_mk' _
  exact ⟨h, MulEquiv.toMonoidHom_injective
    (presentation_unique _ _ h e.toMonoidHom (fun _ => rfl) fun _ => rfl)⟩

/-- Link. Elements have a standard presentation exactly when they present the group in the sense of
`Surface.IsPresentedBySurfaceRelation`, without boundary loops; so the loops of a standard system of
generators of a closed surface have one. -/
theorem isPresentation_iff :
    (FreeGroup.lift (Sum.elim a b)).IsPresentation {SurfaceGroup.relator g} ↔
      Surface.IsPresentedBySurfaceRelation a b (fun j : Fin 0 => j.elim0) := by
  have hr : SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j => FreeGroup.of (Sum.inr j)) g = SurfaceGroup.relator g := by
    simp [SU2Rep.commutatorProd, SurfaceGroup.relator, commutatorElement_def,
      List.take_of_length_le]
  rw [Surface.StandardGeneratorsSanity.isPresentedBySurfaceRelation_iff,
    SU2Rep.IsStandardGenerators, hr]
  rfl

/-- Example. The fundamental group of a closed orientable surface of genus `g`, its products running
through the first loop first, has a standard presentation at every point. -/
theorem exists_isPresentation {S : Type} [TopologicalSpace S] (hS : Surface.IsOfType S g 0 0)
    (x : S) : ∃ a b : Fin g → FundamentalGroup.Concat S x,
      (FreeGroup.lift (Sum.elim a b)).IsPresentation {SurfaceGroup.relator g} := by
  obtain ⟨e⟩ := Goldman.nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  exact ⟨_, _, (exists_eq_presentation e.symm).choose⟩

section Torus

open FundamentalGroup

/-- The class of the loop on the torus `Circle × Circle` that winds `p` times around the first
factor and `q` times around the second. -/
noncomputable def slope (p q : ℤ) : Concat (Circle × Circle) (Circle.exp 0, Circle.exp 0) :=
  Concat.mk (torusLoop 0 0 p q)

/-- The fundamental group of the torus, written by the two winding numbers. -/
noncomputable def winding :
    Concat (Circle × Circle) (Circle.exp 0, Circle.exp 0) ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (MulEquiv.op (torusEquiv _ _)).trans MulOpposite.opMulEquiv.symm

theorem winding_slope (p q : ℤ) :
    winding (slope p q) = (Multiplicative.ofAdd p, Multiplicative.ofAdd q) :=
  torusEquiv_torusLoop 0 0 p q

/-- Example. The two coordinate circles of the torus give the standard presentation of its
fundamental group. -/
theorem isPresentation_torus :
    (FreeGroup.lift (Sum.elim (fun _ : Fin 1 => slope 1 0) fun _ : Fin 1 => slope 0 1)).IsPresentation
      {SurfaceGroup.relator 1} := by
  rw [isPresentation_iff]
  convert Surface.StandardGeneratorsSanity.isPresentedBySurfaceRelation_int_prod winding using 2
  · exact (winding.symm_apply_eq.2 (winding_slope 1 0).symm).symm
  · exact (winding.symm_apply_eq.2 (winding_slope 0 1).symm).symm

/-- Non-example. Two loops that only wind around the first factor commute, so they satisfy the
relation, but they do not present the fundamental group of the torus. -/
theorem not_isPresentation_torus (p r : ℤ) : ⁅slope p 0, slope r 0⁆ = 1 ∧
    ¬ (FreeGroup.lift (Sum.elim (fun _ : Fin 1 => slope p 0) fun _ : Fin 1 => slope r 0)).IsPresentation
      {SurfaceGroup.relator 1} := by
  refine ⟨commutatorElement_eq_one_iff_mul_comm.2
    (winding.injective (by rw [map_mul, map_mul, mul_comm])), fun h => ?_⟩
  obtain ⟨w, hw⟩ := h.1 (slope 0 1)
  have h1 : ((MonoidHom.snd _ _).comp winding.toMonoidHom).comp (FreeGroup.lift
      (Sum.elim (fun _ : Fin 1 => slope p 0) fun _ : Fin 1 => slope r 0)) = 1 :=
    FreeGroup.ext_hom _ _ fun x => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      rcases x with i | i
      exacts [congrArg Prod.snd (winding_slope p 0), congrArg Prod.snd (winding_slope r 0)]
  have h2 := DFunLike.congr_fun h1 w
  rw [MonoidHom.comp_apply, hw] at h2
  have h3 : Multiplicative.ofAdd (1 : ℤ) = 1 :=
    (congrArg Prod.snd (winding_slope 0 1)).symm.trans h2
  exact absurd h3 (by decide)

end Torus

end Published2.SurfacePresentation.Sanity
