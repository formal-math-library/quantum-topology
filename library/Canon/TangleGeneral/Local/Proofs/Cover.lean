import Canon.TangleGeneral.Local.Proofs.PairStep
import Canon.TangleGeneral.Local.Proofs.PointedSequence
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Extensions glue along covers by subdiagrams

Let maps out of a subdiagram `p` in chosen components extend to two subdiagrams and to their
common part.  They then extend to their union, and to whatever sees that union as an
equivalence.  They also extend to the union of an increasing sequence when they extend to each
term.  So for a step covered by countably many classes, unions of two being seen as joins, it is
enough to extend to each finite meet of them.

## Main results

* `TangleGeneral.Local.Sub.extendsOver_union`: gluing along two subdiagrams.
* `TangleGeneral.Local.Sub.extendsOver_iUnion`: gluing along an increasing sequence.
* `TangleGeneral.Local.Sub.extendsOver_join`: gluing along finitely many classes.
* `TangleGeneral.Local.Sub.extendsOver_of_cover`: gluing along a countable one.
-/

open CategoryTheory Simplicial Opposite Limits
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {F Z : Diagram N}

/-- A monomorphism along which all maps extend is seen as an equivalence. -/
theorem ExtendsOver.isWeakEquivalence_precomp {J : Type} [SmallCategory J]
    {Z X Y : J ⥤ SSet.{0}} (hZ : IsInjectivelyFibrant Z) {α : X ⟶ Y} [Mono α]
    (h : ExtendsOver Z Set.univ α) : Canon.IsWeakEquivalence (mapSpace.precomp α Z) := by
  have := isIso_componentsSubcomplex_ι (K := mapSpace X Z) fun y ↦ Set.mem_univ (SSet.π₀.mk y)
  have h' := h.isWeakEquivalence_eval_of_forall hZ (fun y ↦ Set.mem_univ _)
    (ev := 𝟙 _) (by rw [Category.comp_id]; exact .of_isIso _)
  rwa [Category.comp_id] at h'

namespace Sub

variable {p : Sub F} {T : Set (SSet.π₀ (mapSpace p.toDiagram Z))}

/-- **Gluing along two subdiagrams.** Maps out of `p` which extend to `s`, to `t` and to their
common part `r` extend to every `w` that sees their union as an equivalence. -/
theorem extendsOver_union (hZ : IsInjectivelyFibrant Z) {r s t w : Sub F} (hpr : p ≤ r)
    (hrs : r ≤ s) (hrt : r ≤ t)
    (hst : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      s.Mem z → t.Mem z → r.Mem z)
    (hu : union s t ≤ w) (hw : Canon.IsWeakEquivalence (mapSpace.precomp (homOfLE hu) Z))
    (hr : ExtendsOver Z T (homOfLE hpr)) (hs : ExtendsOver Z T (homOfLE (hpr.trans hrs)))
    (ht : ExtendsOver Z T (homOfLE (hpr.trans hrt))) :
    ExtendsOver Z T (homOfLE ((hpr.trans hrs).trans ((le_union_left s t).trans hu))) := by
  have h₁ : ExtendsOver Z (classesOver Z (homOfLE hpr) T) (homOfLE hrt) :=
    hr.of_comp hZ (by rwa [homOfLE_comp])
  have hT : classesOver Z (homOfLE (hpr.trans hrs)) T ⊆
      classesOver Z (homOfLE hrs) (classesOver Z (homOfLE hpr) T) := by
    rw [← classesOver_comp, homOfLE_comp]
  have h₂ : ExtendsOver Z T
      (homOfLE (hpr.trans hrs) ≫ homOfLE (le_union_left s t)) :=
    hs.comp (h₁.of_isPushout (isPushout_union hrs hrt hst) hT)
  have h₃ : ExtendsOver Z T
      ((homOfLE (hpr.trans hrs) ≫ homOfLE (le_union_left s t)) ≫ homOfLE hu) :=
    h₂.comp_precomp hZ hw
  rwa [homOfLE_comp, homOfLE_comp] at h₃

/-- Compatible families of maps out of the terms of an increasing sequence come from a family
of maps out of the union. -/
theorem exists_precomp_iUnion {s : ℕ → Sub F} (hs : Monotone s) {B : SSet.{0}}
    (w : ∀ n, B ⟶ mapSpace (s n).toDiagram Z)
    (hw : ∀ m n (hmn : m ≤ n), w n ≫ mapSpace.precomp (homOfLE (hs hmn)) Z = w m) :
    ∃ W : B ⟶ mapSpace (iUnion s).toDiagram Z,
      ∀ n, W ≫ mapSpace.precomp (homOfLE (show s n ≤ iUnion s from fun _ _ _ hz ↦ ⟨n, hz⟩)) Z =
        w n := by
  let c : Cocone (chainFunctor hs) :=
    { pt := Z ⋙ ihom B
      ι :=
        { app := fun n ↦ Canon.mapSpace.cotensorEquiv B (w n)
          naturality := fun m n f ↦ by
            change homOfLE (hs (leOfHom f)) ≫ _ = _ ≫ 𝟙 _
            exact (Canon.mapSpace.cotensorEquiv_precomp _ _).symm.trans
              ((congrArg _ (hw m n (leOfHom f))).trans (Category.comp_id _).symm) } }
  refine ⟨(Canon.mapSpace.cotensorEquiv B).symm ((isColimitChainCocone hs).desc c), fun n ↦
    (Canon.mapSpace.cotensorEquiv B).injective ?_⟩
  rw [Canon.mapSpace.cotensorEquiv_precomp]
  exact (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _)).trans
    ((isColimitChainCocone hs).fac c n)

/-- Families of maps out of the union of an increasing sequence agree when their restrictions to
all terms agree. -/
theorem hom_ext_iUnion {s : ℕ → Sub F} (hs : Monotone s) {B : SSet.{0}}
    {W W' : B ⟶ mapSpace (iUnion s).toDiagram Z}
    (h : ∀ n, W ≫ mapSpace.precomp (homOfLE (show s n ≤ iUnion s from fun _ _ _ hz ↦ ⟨n, hz⟩)) Z =
      W' ≫ mapSpace.precomp (homOfLE (show s n ≤ iUnion s from fun _ _ _ hz ↦ ⟨n, hz⟩)) Z) :
    W = W' :=
  (Canon.mapSpace.cotensorEquiv B).injective ((isColimitChainCocone hs).hom_ext fun n ↦
    (Canon.mapSpace.cotensorEquiv_precomp _ _).symm.trans
      ((congrArg _ (h n)).trans (Canon.mapSpace.cotensorEquiv_precomp _ _)))

/-- **Gluing along an increasing sequence.** Maps out of `p` which extend to each term extend to
the union. -/
theorem extendsOver_iUnion (hZ : IsInjectivelyFibrant Z) {s : ℕ → Sub F} (hs : Monotone s)
    (hp : ∀ n, p ≤ s n) (h : ∀ n, ExtendsOver Z T (homOfLE (hp n))) :
    ExtendsOver Z T
      (homOfLE ((hp 0).trans (show s 0 ≤ iUnion s from fun _ _ _ hz ↦ ⟨0, hz⟩))) := by
  intro A B i _ u v e hv
  let j (n : ℕ) : (s n).toDiagram ⟶ (iUnion s).toDiagram :=
    homOfLE fun _ _ _ hz ↦ ⟨n, hz⟩
  let P (n : ℕ) (w : B ⟶ mapSpace (s n).toDiagram Z) : Prop :=
    i ≫ w = u ≫ mapSpace.precomp (j n) Z ∧ w ≫ mapSpace.precomp (homOfLE (hp n)) Z = v
  have h₀ : ∃ w, P 0 w := h 0 i _ v (by
    rw [Category.assoc, ← Canon.mapSpace.precomp_comp]
    exact e) hv
  have hstep : ∀ n w, P n w →
      ∃ w', P (n + 1) w' ∧ w' ≫ mapSpace.precomp (homOfLE (hs n.le_succ)) Z = w := by
    rintro n w ⟨hw, hw'⟩
    have := ((h n).of_comp hZ (β := homOfLE (hs n.le_succ)) (h (n + 1))) i
      (u ≫ mapSpace.precomp (j (n + 1)) Z) w
      (by rw [Category.assoc, ← Canon.mapSpace.precomp_comp]; exact hw.symm)
      fun b ↦ mk_mem_classesOver.2 (by
        rw [← NatTrans.comp_app_apply, hw']
        exact hv b)
    obtain ⟨w', h₁, h₂⟩ := this
    refine ⟨w', ⟨h₁, ?_⟩, h₂⟩
    calc w' ≫ mapSpace.precomp (homOfLE (hp (n + 1))) Z
        = w' ≫ mapSpace.precomp (homOfLE (hp n) ≫ homOfLE (hs n.le_succ)) Z := rfl
      _ = v := by rw [Canon.mapSpace.precomp_comp, ← Category.assoc, h₂, hw']
  choose next hnext₁ hnext₂ using hstep
  obtain ⟨w₀, hw₀⟩ := h₀
  let w : ∀ n, {w // P n w} :=
    fun n ↦ Nat.rec ⟨w₀, hw₀⟩ (fun n w ↦ ⟨next n w.1 w.2, hnext₁ n w.1 w.2⟩) n
  have hcompat : ∀ m n (hmn : m ≤ n),
      (w n).1 ≫ mapSpace.precomp (homOfLE (hs hmn)) Z = (w m).1 := by
    intro m n hmn
    induction hmn with
    | refl =>
      rw [show homOfLE (hs (le_refl m)) = 𝟙 _ from rfl, Canon.mapSpace.precomp_id, Category.comp_id]
    | @step n hmn ih =>
      rw [show homOfLE (hs (Nat.le_trans hmn n.le_succ)) = homOfLE (hs hmn) ≫ homOfLE (hs n.le_succ)
        from rfl, Canon.mapSpace.precomp_comp, ← Category.assoc]
      exact (congrArg (· ≫ _) (hnext₂ n (w n).1 (w n).2)).trans ih
  obtain ⟨W, hW⟩ := exists_precomp_iUnion hs (fun n ↦ (w n).1) hcompat
  refine ⟨W, hom_ext_iUnion hs fun n ↦ ?_, ?_⟩
  · rw [Category.assoc, hW, (w n).2.1]
  · calc W ≫ mapSpace.precomp (homOfLE (_ : p ≤ iUnion s)) Z
        = W ≫ mapSpace.precomp (homOfLE (hp 0) ≫ j 0) Z := rfl
      _ = v := by rw [Canon.mapSpace.precomp_comp, ← Category.assoc, hW, (w 0).2.2]

section Classes

variable {S : Finset (Finset ℕ) → Sub F} (hp : ∀ D, p ≤ S D)
  (hinter : ∀ u D, D.Nonempty → ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (F.obj d).obj l), (S (D.image (u ∪ ·))).Mem z ↔ (S {u}).Mem z ∧ (S D).Mem z)
  (hunion : ∀ u D, D.Nonempty → ∃ h : union (S {u}) (S D) ≤ S (insert u D),
    Canon.IsWeakEquivalence (mapSpace.precomp (homOfLE h) Z))

include hinter hunion

/-- **Gluing along finitely many classes.** Let `S D` belong to the join over `u ∈ D` of the meets
of the classes indexed by `u`.  If the union of the subdiagrams of two such classes is seen as
that of their join and maps extend to those of single meets, they extend to those of all joins. -/
theorem extendsOver_join (hZ : IsInjectivelyFibrant Z)
    (h : ∀ u : Finset ℕ, u.Nonempty → ExtendsOver Z T (homOfLE (hp {u}))) (m : ℕ) :
    ∀ D : Finset (Finset ℕ), D.card = m + 1 → (∀ u ∈ D, u.Nonempty) →
      ExtendsOver Z T (homOfLE (hp D)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hD hne
    obtain ⟨u, D, hu, rfl, hDm⟩ := Finset.card_eq_succ.1 hD
    rcases D.eq_empty_or_nonempty with rfl | hD'
    · exact h u (hne u (Finset.mem_insert_self u ∅))
    have hm : ∀ E : Finset (Finset ℕ), E.card ≤ m → E.Nonempty → (∀ v ∈ E, v.Nonempty) →
        ExtendsOver Z T (homOfLE (hp E)) := fun E hE hEne hv ↦
      ih (E.card - 1) (by have := hEne.card_pos; omega) E
        (by have := hEne.card_pos; omega) hv
    obtain ⟨hle, hw⟩ := hunion u D hD'
    exact extendsOver_union hZ (hp _) (fun _ _ z hz ↦ ((hinter u D hD' z).1 hz).1)
      (fun _ _ z hz ↦ ((hinter u D hD' z).1 hz).2)
      (fun z hs ht ↦ (hinter u D hD' z).2 ⟨hs, ht⟩) hle hw
      (hm _ (Finset.card_image_le.trans_eq hDm) (hD'.image _) fun v hv ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hv
        exact (hne u (Finset.mem_insert_self u D)).mono Finset.subset_union_left)
      (h u (hne u (Finset.mem_insert_self u D)))
      (hm D hDm.le hD' fun v hv ↦ hne v (Finset.mem_insert_of_mem hv))

/-- **Gluing along a countable cover by classes.** If moreover the subdiagrams of the finite
joins increase and `w` sees their union as an equivalence, maps which extend to every finite meet
extend to `w`. -/
theorem extendsOver_of_cover (hZ : IsInjectivelyFibrant Z)
    (h : ∀ u : Finset ℕ, u.Nonempty → ExtendsOver Z T (homOfLE (hp {u})))
    (hmono : Monotone fun n ↦ S ((Finset.range (n + 1)).image fun i ↦ {i})) {w : Sub F}
    (hpw : p ≤ w) (hu : iUnion (fun n ↦ S ((Finset.range (n + 1)).image fun i ↦ {i})) ≤ w)
    (hw : Canon.IsWeakEquivalence (mapSpace.precomp (homOfLE hu) Z)) :
    ExtendsOver Z T (homOfLE hpw) := by
  have h₁ := extendsOver_iUnion hZ hmono (fun n ↦ hp _) fun n ↦
    extendsOver_join hp hinter hunion hZ h n _
      ((Finset.card_image_of_injective _ Finset.singleton_injective).trans (Finset.card_range _))
      fun u hu ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
        exact Finset.singleton_nonempty i
  have h₂ := h₁.comp_precomp hZ hw
  rwa [homOfLE_comp] at h₂

end Classes

end Sub

end TangleGeneral.Local
