import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Canon.TangleGeneral.Continuous.Proofs.Marked.Model
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Conditions which are open and closed along families

In a model of families let a condition on members hold on an open and closed set of parameters of
every continuous family and be kept by shrinking.  It is then constant along smoothings, so the
families whose members satisfy it form a model too, and restricting the smooth ones to topological
simplices is a weak equivalence.  Hence a subdiagram of smooth families cut out by the condition
includes locally in a larger one when the continuous families with the condition do so in all.

## Main definitions

* `TangleGeneral.Continuous.IsClopenCondition F Q`: the hypothesis on the condition.
* `TangleGeneral.Continuous.restrictSub F S T h`: restriction between classes of families.
* `TangleGeneral.Continuous.smoothPointwiseSub F Q`: the smooth families with the condition.

## Main results

* `TangleGeneral.Continuous.isWeakEquivalence_restrictPointwise_of_smoothing`: the comparison for
  a condition which smoothing keeps, `isWeakEquivalence_restrictPointwise` for a clopen one.
* `TangleGeneral.Continuous.isWeakEquivalence_restrictSub_sup`: for two conditions.
* `TangleGeneral.Continuous.isLocal_homOfLE_of_restrict`, `isLocal_homOfLE_of_clopen`: the
  transfer of locality.
-/

open CategoryTheory Simplicial Opposite HigherBord

noncomputable section

namespace TangleGeneral.Continuous

/-- A condition on members holds on an open and closed set of parameters of every family. -/
def IsClopenCondition (F : FamilyModel) (Q : F.Member → Prop) : Prop :=
  ∀ {P : Type} [TopologicalSpace P] {v : P → F.Member}, F.IsFamily v → IsClopen {s | Q (v s)}

variable {F : FamilyModel} {Q : F.Member → Prop}

/-- Along a connected family the condition is constant. -/
theorem IsClopenCondition.apply_iff (h : IsClopenCondition F Q) {P : Type} [TopologicalSpace P]
    [PreconnectedSpace P] {v : P → F.Member} (hv : F.IsFamily v) (s t : P) :
    Q (v s) ↔ Q (v t) := by
  rcases isClopen_iff.1 (h hv) with e | e
  · exact iff_of_false (fun hs ↦ (e.subset hs).elim) fun ht ↦ (e.subset ht).elim
  · exact iff_of_true (e.superset trivial) (e.superset trivial)

/-- Along a smoothing the condition stays. -/
theorem IsClopenCondition.exists_smoothing (h : IsClopenCondition F Q) {l : ℕ}
    {v : ExtSimplex l → F.Member} (S : Finset (Fin (l + 1))) (hv : F.IsFamily v)
    (hQ : ∀ s, Q (v s)) (hr : F.IsRoomy v)
    (hS : ∀ j ∈ S, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ Set.range f →
      F.IsSmooth (v ∘ ExtSimplex.map f)) :
    ∃ W : ExtSimplex l × unitInterval → F.Member, F.IsFamily W ∧ (∀ q, Q (W q)) ∧
      (∀ s, W (s, 0) = v s) ∧ F.IsSmooth (fun s ↦ W (s, 1)) ∧
      F.IsRoomy (fun s ↦ W (s, 1)) ∧
      ∀ j ∈ S, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨W, hW, h0, hs, hr1, hSW⟩ := F.exists_smoothing S hv hr hS
  refine ⟨W, hW, fun q ↦ ?_, h0, hs, hr1, hSW⟩
  refine (h.apply_iff (F.isFamily_comp hW
    ⟨fun t : unitInterval ↦ (q.1, t), continuous_const.prodMk continuous_id⟩) q.2 0).2 ?_
  change Q (W (q.1, 0))
  rw [h0]
  exact hQ q.1

variable (F Q) in
/-- The smooth families all whose members satisfy the condition. -/
def smoothPointwiseSub : F.smooth.Subcomplex where
  obj _ := {v | ∀ s, Q (v.1 s)}
  map f _ hv s := hv (ExtSimplex.map f.unop.toOrderHom s)

/-- Restriction to topological simplices on a class of smooth families, into a class of continuous
ones. -/
def restrictSub (F : FamilyModel) (S : F.smooth.Subcomplex) (T : F.cont.Subcomplex)
    (h : ∀ L, ∀ v ∈ S.obj L, F.restrict.app L v ∈ T.obj L) :
    (S : SSet.{0}) ⟶ (T : SSet.{0}) :=
  SSet.Subcomplex.lift (S.ι ≫ F.restrict) (by
    rintro L _ ⟨v, rfl⟩
    exact h L v.1 v.2)

variable (F Q) in
/-- Restriction to topological simplices on the families with the condition. -/
def restrictPointwise : (smoothPointwiseSub F Q : SSet.{0}) ⟶ (pointwiseSub F Q : SSet.{0}) :=
  restrictSub F _ _ fun _ _ hv s ↦ hv (stdToExt s)

/-- **Smooth families with a condition which smoothing keeps model the continuous ones.** -/
theorem isWeakEquivalence_restrictPointwise_of_smoothing
    (hshrink : ∀ θ a, Q a → Q (F.shrink θ a))
    (hsm : ∀ {l : ℕ} {v : ExtSimplex l → F.Member} (S : Finset (Fin (l + 1))),
      F.IsFamily v → (∀ s, Q (v s)) → F.IsRoomy v →
      (∀ j ∈ S, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ Set.range f →
        F.IsSmooth (v ∘ ExtSimplex.map f)) →
      ∃ W : ExtSimplex l × unitInterval → F.Member, F.IsFamily W ∧ (∀ q, Q (W q)) ∧
        (∀ s, W (s, 0) = v s) ∧ F.IsSmooth (fun s ↦ W (s, 1)) ∧
        F.IsRoomy (fun s ↦ W (s, 1)) ∧
        ∀ j ∈ S, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W (s, t) = v s) :
    Canon.IsWeakEquivalence (restrictPointwise F Q) := by
  let R := subModel F Q hshrink hsm
  let a : (smoothPointwiseSub F Q : SSet.{0}) ≅ R.smooth :=
    { hom :=
        { app := fun _ ↦ ↾fun v ↦ ⟨v.1.1, v.1.2, v.2⟩
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun _ ↦ ↾fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
          naturality := fun _ _ _ ↦ rfl } }
  have : IsIso a.hom := Iso.isIso_hom a
  have e : a.hom ≫ R.restrict ≫ subModelCont F Q hshrink hsm = restrictPointwise F Q := rfl
  exact e ▸ (Canon.IsWeakEquivalence.of_isIso a.hom).comp
    (R.isWeakEquivalence_restrict.comp (isWeakEquivalence_subModelCont F Q hshrink _))

/-- **Smooth families with the condition model the continuous ones.** -/
theorem isWeakEquivalence_restrictPointwise (h : IsClopenCondition F Q)
    (hshrink : ∀ θ a, Q a → Q (F.shrink θ a)) :
    Canon.IsWeakEquivalence (restrictPointwise F Q) :=
  isWeakEquivalence_restrictPointwise_of_smoothing hshrink h.exists_smoothing

/-- **Two conditions.** The smooth families all with one of two conditions or all with the other
model the continuous ones when this holds for each condition and for both at once. -/
theorem isWeakEquivalence_restrictSub_sup {Q' : F.Member → Prop}
    (hQ : Canon.IsWeakEquivalence (restrictPointwise F Q))
    (hQ' : Canon.IsWeakEquivalence (restrictPointwise F Q'))
    (hboth : Canon.IsWeakEquivalence (restrictPointwise F fun a ↦ Q a ∧ Q' a)) :
    Canon.IsWeakEquivalence (restrictSub F (smoothPointwiseSub F Q ⊔ smoothPointwiseSub F Q')
      (pointwiseSub F Q ⊔ pointwiseSub F Q')
      fun _ _ hv ↦ hv.imp (fun h s ↦ h (stdToExt s)) fun h s ↦ h (stdToExt s)) := by
  have e : smoothPointwiseSub F (fun a ↦ Q a ∧ Q' a) =
      smoothPointwiseSub F Q ⊓ smoothPointwiseSub F Q' :=
    Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ forall_and)
  have e' : pointwiseSub F (fun a ↦ Q a ∧ Q' a) = pointwiseSub F Q ⊓ pointwiseSub F Q' :=
    Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ forall_and)
  exact Canon.IsWeakEquivalence.of_isPushout_map
    (SSet.Subcomplex.BicartSq.isPushout (A₁ := smoothPointwiseSub F fun a ↦ Q a ∧ Q' a)
      (A₂ := smoothPointwiseSub F Q) (A₃ := smoothPointwiseSub F Q')
      (A₄ := smoothPointwiseSub F Q ⊔ smoothPointwiseSub F Q') ⟨rfl, e.symm⟩)
    (SSet.Subcomplex.BicartSq.isPushout (A₁ := pointwiseSub F fun a ↦ Q a ∧ Q' a)
      (A₂ := pointwiseSub F Q) (A₃ := pointwiseSub F Q')
      (A₄ := pointwiseSub F Q ⊔ pointwiseSub F Q') ⟨rfl, e'.symm⟩)
    rfl rfl rfl rfl hboth hQ hQ'

open TangleGeneral.Local (Diagram Sub IsLocal)

/-- **Transfer of locality.** Let a subdiagram `B` be read at each index as the smooth families
of a model and `A` inside it as those in a class `S`.  When these restrict by weak equivalences to
continuous families in a class `T` which includes locally in all, `A` includes locally in `B`. -/
theorem isLocal_homOfLE_of_restrict {N : ℕ} {X D : Diagram N} {A B : Sub X} (hAB : A ≤ B)
    {Y : Sub D} (F : (Fin N → SimplexCategory)ᵒᵖ → FamilyModel)
    (S : ∀ K, (F K).smooth.Subcomplex) (T : ∀ K, (F K).cont.Subcomplex)
    (hST : ∀ K L (v : (F K).smooth.obj L), v ∈ (S K).obj L → (F K).restrict.app L v ∈ (T K).obj L)
    (hWE : ∀ K, Canon.IsWeakEquivalence (restrictSub (F K) (S K) (T K) (hST K)))
    (Φ : B.toDiagram ⟶ D) (e : ∀ K, B.toDiagram.obj K ≅ (F K).smooth)
    (c : ∀ K, (F K).cont ≅ D.obj K)
    (hΦ : ∀ K, Φ.app K = (e K).hom ≫ (F K).restrict ≫ (c K).hom)
    (hA : ∀ K {L : SimplexCategoryᵒᵖ} (σ : (B.toDiagram.obj K).obj L),
      A.Mem σ.1 ↔ (e K).hom.app L σ ∈ (S K).obj L)
    (hY : ∀ K {L : SimplexCategoryᵒᵖ} (v : (F K).cont.obj L),
      Y.Mem ((c K).hom.app L v) ↔ v ∈ (T K).obj L)
    (hloc : IsLocal Y.ι) : IsLocal (Sub.homOfLE hAB) := by
  have hB : IsLocal Φ := Local.isLocal_of_levelwise fun K ↦ by
    rw [hΦ]
    exact (Canon.IsWeakEquivalence.of_isIso _).comp
      ((F K).isWeakEquivalence_restrict.comp (Canon.IsWeakEquivalence.of_isIso _))
  have hmem : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (z : (A.toDiagram.obj K).obj L), Y.Mem (((Sub.homOfLE hAB ≫ Φ).app K).app L z) := by
    intro K L z
    change Y.Mem ((Φ.app K).app L ⟨z.1, hAB z.1 z.2⟩)
    rw [hΦ]
    exact (hY K _).2 (hST K _ _ ((hA K ⟨z.1, hAB z.1 z.2⟩).1 z.2))
  let Ψ := Sub.lift (Sub.homOfLE hAB ≫ Φ) Y hmem
  have hΨ : IsLocal Ψ := Local.isLocal_of_levelwise fun K ↦ by
    let a : A.toDiagram.obj K ⟶ (S K : SSet.{0}) :=
      { app := fun L ↦ ↾fun z ↦ ⟨(e K).hom.app L ⟨z.1, hAB z.1 z.2⟩, (hA K _).1 z.2⟩
        naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦
          Subtype.ext (NatTrans.naturality_apply (e K).hom f ⟨z.1, hAB z.1 z.2⟩) }
    let b : (T K : SSet.{0}) ⟶ Y.toDiagram.obj K :=
      { app := fun L ↦ ↾fun v ↦ ⟨(c K).hom.app L v.1, (hY K v.1).2 v.2⟩
        naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun v ↦
          Subtype.ext (NatTrans.naturality_apply (c K).hom f v.1) }
    have : ∀ L, IsIso (a.app L) := fun L ↦ (isIso_iff_bijective _).2
      ⟨fun z z' h ↦ by
        have := ((isIso_iff_bijective ((e K).hom.app L)).1 inferInstance).1
          (congrArg Subtype.val h)
        exact Subtype.ext (Subtype.ext_iff.1 this :),
      fun w ↦ by
        obtain ⟨σ, hσ⟩ := ((isIso_iff_bijective ((e K).hom.app L)).1 inferInstance).2 w.1
        exact ⟨⟨σ.1, (hA K σ).2 (hσ ▸ w.2)⟩, Subtype.ext hσ⟩⟩
    have : IsIso a := NatIso.isIso_of_isIso_app _
    have : ∀ L, IsIso (b.app L) := fun L ↦ (isIso_iff_bijective _).2
      ⟨fun z z' h ↦ Subtype.ext (((isIso_iff_bijective ((c K).hom.app L)).1 inferInstance).1
        (congrArg Subtype.val h)),
      fun w ↦ by
        obtain ⟨v, hv⟩ := ((isIso_iff_bijective ((c K).hom.app L)).1 inferInstance).2 w.1
        exact ⟨⟨v, (hY K v).1 (hv ▸ w.2)⟩, Subtype.ext hv⟩⟩
    have : IsIso b := NatIso.isIso_of_isIso_app _
    have he : Ψ.app K = a ≫ restrictSub (F K) (S K) (T K) (hST K) ≫ b := by
      ext L z
      refine Subtype.ext ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hΦ K) L)
        (⟨z.1, hAB z.1 z.2⟩ : (B.toDiagram.obj K).obj L)
    rw [he]
    exact (Canon.IsWeakEquivalence.of_isIso a).comp
      ((hWE K).comp (Canon.IsWeakEquivalence.of_isIso b))
  exact hB.of_comp_right (Sub.lift_ι _ Y hmem ▸ hΨ.comp hloc)

/-- **Transfer of locality for a condition.** Let a subdiagram `B` be read at each index as the
smooth families of a model and `A` inside it as those with a condition open and closed along
families.  When the continuous families with the condition include locally in all of them, `A`
includes locally in `B`. -/
theorem isLocal_homOfLE_of_clopen {N : ℕ} {X D : Diagram N} {A B : Sub X} (hAB : A ≤ B)
    {Y : Sub D} (F : (Fin N → SimplexCategory)ᵒᵖ → FamilyModel) (Q : ∀ K, (F K).Member → Prop)
    (hQ : ∀ K, IsClopenCondition (F K) (Q K))
    (hshrink : ∀ K θ a, Q K a → Q K ((F K).shrink θ a)) (Φ : B.toDiagram ⟶ D)
    (e : ∀ K, B.toDiagram.obj K ≅ (F K).smooth) (c : ∀ K, (F K).cont ≅ D.obj K)
    (hΦ : ∀ K, Φ.app K = (e K).hom ≫ (F K).restrict ≫ (c K).hom)
    (hA : ∀ K {L : SimplexCategoryᵒᵖ} (σ : (B.toDiagram.obj K).obj L),
      A.Mem σ.1 ↔ ∀ s, Q K (((e K).hom.app L σ).1 s))
    (hY : ∀ K {L : SimplexCategoryᵒᵖ} (v : (F K).cont.obj L),
      Y.Mem ((c K).hom.app L v) ↔ ∀ s, Q K (v.1 s))
    (hloc : IsLocal Y.ι) : IsLocal (Sub.homOfLE hAB) :=
  isLocal_homOfLE_of_restrict hAB F (fun K ↦ smoothPointwiseSub (F K) (Q K))
    (fun K ↦ pointwiseSub (F K) (Q K)) (fun _ _ _ h s ↦ h (stdToExt s))
    (fun K ↦ isWeakEquivalence_restrictPointwise (hQ K) (hshrink K)) Φ e c hΦ hA hY hloc

end TangleGeneral.Continuous
