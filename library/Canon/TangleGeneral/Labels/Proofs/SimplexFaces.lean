import Canon.Lemmas.InfinityCat.SingularKan
import Canon.TangleGeneral.Descent.Proofs.Family
import Canon.TangleGeneral.Local.Proofs.Box
import Canon.TangleGeneral.Local.Proofs.Closure

/-!
# Tangles labelled over the faces of a simplex of labels

For labels over the product of a simplex and a space, the faces of the simplex act on the labelled
tangles by local monomorphisms, as a simplex retracts to each of its faces along straight lines.
Two faces meet in their common face, and only empty tangles have empty images.

## Main definitions

* `TangleGeneral.Labels.simplexFace B i`: a face of the simplex, times the space `B`.

## Main results

* `TangleGeneral.Labels.mono_simplexFace`, `isLocal_simplexFace`: faces are local monomorphisms.
* `TangleGeneral.Labels.exists_map_pathMap_of_square`: tangles over two parts come from the meet.
* `TangleGeneral.Labels.exists_simplexFace`: two faces meet in their common face.
* `TangleGeneral.Labels.emptyLabelled_eq_of_map`: only empty tangles have empty images.
-/

open CategoryTheory Simplicial Opposite SimplexCategory HigherBord HigherTangle

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {r e n : ℕ}

section Maps

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {a : C(P, Descent.Planes r e n)} {a' : C(P', Descent.Planes r e n)}

/-- Equal labelled tangles have equal labels. -/
theorem LabelledSimplex.label_eq {k : Fin (e + n) → ℕ} {l : ℕ} {σ τ : LabelledSimplex a k l}
    (h : σ = τ) (q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l)
    (hq : q.1 ∈ fibre σ.M q.2) (hq' : q.1 ∈ fibre τ.M q.2) :
    σ.label ⟨q, hq⟩ = τ.label ⟨q, hq'⟩ := by
  subst h
  rfl

/-- An injective map of labels acts by a monomorphism. -/
theorem mono_map_of_injective (f : C(P, P')) (hf : ∀ z, a' (f z) = a z)
    (h : Function.Injective f) : Mono (Labelled.map f hf) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (NatTrans.mono_iff_mono_app _).2 fun _ ↦
    (mono_iff_injective _).2 fun _ _ e ↦
      LabelledSimplex.ext_label (congrArg LabelledSimplex.toPBordSimplex e :) fun q hq hq' ↦
        h (LabelledSimplex.label_eq e q hq hq')

/-- Commuting maps of labels act by commuting maps. -/
theorem map_app_map_app_eq {Q Q' : Type} [TopologicalSpace Q] [TopologicalSpace Q']
    {b : C(Q, Descent.Planes r e n)} {b' : C(Q', Descent.Planes r e n)} (f : C(P, P'))
    (hf : ∀ z, a' (f z) = a z) (g : C(P', Q')) (hg : ∀ z, b' (g z) = a' z) (f' : C(P, Q))
    (hf' : ∀ z, b (f' z) = a z) (g' : C(Q, Q')) (hg' : ∀ z, b' (g' z) = b z)
    (h : ∀ z, g (f z) = g' (f' z)) {K : (Fin (e + n) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (σ : ((Labelled a).obj K).obj L) :
    ((Labelled.map g hg).app K).app L (((Labelled.map f hf).app K).app L σ) =
      ((Labelled.map g' hg').app K).app L (((Labelled.map f' hf').app K).app L σ) :=
  LabelledSimplex.ext_label rfl fun _ _ _ ↦ h _

/-- A labelled tangle with empty image is empty. -/
theorem emptyLabelled_eq_of_map (f : C(P, P')) (hf : ∀ z, a' (f z) = a z)
    {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : ((Labelled a).obj K).obj L) (I : ((IntN (e + n)).obj K).obj L)
    (h : ((Labelled.map f hf).app K).app L σ = ((emptyLabelled a').app K).app L I) :
    ((emptyLabelled a).app K).app L I = σ :=
  ((LabelledSimplex.eq_empty σ (congrArg (fun τ ↦ τ.M) h :)).trans
    (congrArg (LabelledSimplex.empty a) (congrArg (fun τ ↦ τ.I) h :))).symm

end Maps

section Paths

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {π : C(X, Descent.Planes r e n)} {π' : C(Y, Descent.Planes r e n)}

/-- An injective map of spaces moves paths injectively. -/
theorem injective_pathMap (f : C(Y, X)) (hf : ∀ y, π (f y) = π' y) (h : Function.Injective f) :
    Function.Injective (pathMap f hf) := fun _ _ e ↦
  Subtype.ext (Prod.ext (h (congrArg (fun z ↦ z.1.1) e :)) (congrArg (fun z ↦ z.1.2) e :))

/-- A tangle whose labels are fixed by the composite of `p` and `f` comes along `f`. -/
theorem exists_map_pathMap_eq (f : C(Y, X)) (hf : ∀ y, π (f y) = π' y) (p : C(X, Y))
    {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : ((Labelled (pathStart π)).obj K).obj L)
    (h : ∀ q, f (p (σ.label q).1.1) = (σ.label q).1.1) :
    ∃ z, ((Labelled.map (a := pathStart π') (a' := pathStart π) (pathMap f hf)
      fun _ ↦ rfl).app K).app L z = σ :=
  ⟨{ toPBordSimplex := σ.toPBordSimplex
     isSubmanifold := σ.isSubmanifold
     label := ⟨fun q ↦ ⟨(p (σ.label q).1.1, (σ.label q).1.2),
        (σ.label q).2.trans ((congrArg π (h q).symm).trans (hf _))⟩,
      ((p.continuous.comp (continuous_fst.comp
        (continuous_subtype_val.comp σ.label.continuous))).prodMk (continuous_snd.comp
          (continuous_subtype_val.comp σ.label.continuous))).subtype_mk _⟩
     toSubmodule_label := σ.toSubmodule_label },
    LabelledSimplex.ext_label rfl fun q hq _ ↦ Subtype.ext (Prod.ext (h ⟨q, hq⟩) rfl)⟩

end Paths

section Square

variable {X Y Y' W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace W] {π : C(X, Descent.Planes r e n)} {πY : C(Y, Descent.Planes r e n)}
  {πY' : C(Y', Descent.Planes r e n)} {πW : C(W, Descent.Planes r e n)}

/-- Tangles labelled over two parts with equal images come from the part where the two meet, if
the second part is embedded and the first retracts to the meet over the second. -/
theorem exists_map_pathMap_of_square (f : C(Y, X)) (hf : ∀ y, π (f y) = πY y) (f' : C(Y', X))
    (hf' : ∀ y, π (f' y) = πY' y) (hinj : Function.Injective f') (g : C(W, Y))
    (hg : ∀ w, πY (g w) = πW w) (g' : C(W, Y')) (hg' : ∀ w, πY' (g' w) = πW w)
    (hcomm : ∀ w, f (g w) = f' (g' w)) (p : C(Y, W))
    (hmeet : ∀ y y', f y = f' y' → g (p y) = y) {K : (Fin (e + n) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (σ : ((Labelled (pathStart πY)).obj K).obj L)
    (σ' : ((Labelled (pathStart πY')).obj K).obj L)
    (h : ((Labelled.map (a := pathStart πY) (a' := pathStart π) (pathMap f hf)
        fun _ ↦ rfl).app K).app L σ =
      ((Labelled.map (a := pathStart πY') (a' := pathStart π) (pathMap f' hf')
        fun _ ↦ rfl).app K).app L σ') :
    ∃ z, ((Labelled.map (a := pathStart πW) (a' := pathStart πY) (pathMap g hg)
        fun _ ↦ rfl).app K).app L z = σ ∧
      ((Labelled.map (a := pathStart πW) (a' := pathStart πY') (pathMap g' hg')
        fun _ ↦ rfl).app K).app L z = σ' := by
  obtain ⟨z, hz⟩ := exists_map_pathMap_eq g hg p σ fun q ↦ by
    have hM := (congrArg LabelledSimplex.toPBordSimplex h :)
    have hq : q.1.1 ∈ fibre σ'.M q.1.2 := hM ▸ q.2
    exact hmeet _ (σ'.label ⟨q.1, hq⟩).1.1
      (congrArg (fun z ↦ z.1.1) (LabelledSimplex.label_eq h q.1 q.2 hq) :)
  refine ⟨z, hz, ?_⟩
  have := mono_map_of_injective (a := pathStart πY') (a' := pathStart π) _ (fun _ ↦ rfl)
    (injective_pathMap f' hf' hinj)
  refine Local.injective_app_of_mono (Labelled.map (a := pathStart πY') (a' := pathStart π)
    (pathMap f' hf') fun _ ↦ rfl) K L (Eq.trans ?_ h)
  exact (map_app_map_app_eq (a := pathStart πW) (a' := pathStart πY') (b := pathStart πY)
    (b' := pathStart π) (pathMap g' hg') (fun _ ↦ rfl) (pathMap f' hf') (fun _ ↦ rfl)
    (pathMap g hg) (fun _ ↦ rfl) (pathMap f hf) (fun _ ↦ rfl)
    (fun w ↦ Subtype.ext (Prod.ext (hcomm w.1.1).symm rfl)) z).trans (congrArg _ hz)

end Square

section Faces

variable (B : Type) [TopologicalSpace B] {k : ℕ}

/-- A face of the standard simplex, times a space. -/
abbrev simplexFace (i : Fin (k + 2)) :
    C(stdSimplex ℝ (Fin (k + 1)) × B, stdSimplex ℝ (Fin (k + 2)) × B) :=
  (Descent.affineMap (δ i)).prodMap (ContinuousMap.id B)

/-- A left inverse of a face, by a map of vertices. -/
def faceRetraction (i : Fin (k + 2)) :
    C(stdSimplex ℝ (Fin (k + 2)) × B, stdSimplex ℝ (Fin (k + 1)) × B) :=
  (ContinuousMap.mk (stdSimplex.map (Function.invFun i.succAbove))
    (stdSimplex.continuous_map _)).prodMap (ContinuousMap.id B)

variable {B}

/-- The retraction is a left inverse of the face. -/
theorem faceRetraction_simplexFace (i : Fin (k + 2)) (x : stdSimplex ℝ (Fin (k + 1)) × B) :
    faceRetraction B i (simplexFace B i x) = x := by
  refine Prod.ext ?_ rfl
  change stdSimplex.map (Function.invFun i.succAbove) (stdSimplex.map i.succAbove x.1) = x.1
  rw [stdSimplex.map_comp_apply, Function.invFun_comp Fin.succAbove_right_injective,
    stdSimplex.map_id_apply]

/-- The face is the part where one coordinate vanishes. -/
theorem simplexFace_faceRetraction (i : Fin (k + 2)) {x : stdSimplex ℝ (Fin (k + 2)) × B}
    (h : x.1 i = 0) : simplexFace B i (faceRetraction B i x) = x := by
  have e : simplexFace B i (SingularKan.faceProj i x.1 h, x.2) = x :=
    Prod.ext (SingularKan.map_faceProj i x.1 h) rfl
  exact (congrArg (fun y ↦ simplexFace B i (faceRetraction B i y)) e.symm).trans
    ((congrArg _ (faceRetraction_simplexFace i _)).trans e)

/-- Faces are injective. -/
theorem injective_simplexFace (i : Fin (k + 2)) : Function.Injective (simplexFace B i) :=
  fun x y h ↦ (faceRetraction_simplexFace i x).symm.trans
    ((congrArg _ h).trans (faceRetraction_simplexFace i y))

/-- The simplicial identity of faces. -/
theorem simplexFace_comm {i j : Fin (k + 2)} (h : i ≤ j) (x : stdSimplex ℝ (Fin (k + 1)) × B) :
    simplexFace B j.succ (simplexFace B i x) = simplexFace B i.castSucc (simplexFace B j x) := by
  refine Prod.ext ?_ rfl
  change stdSimplex.map j.succ.succAbove (stdSimplex.map i.succAbove x.1) =
    stdSimplex.map i.castSucc.succAbove (stdSimplex.map j.succAbove x.1)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  exact congrArg (fun f : Fin (k + 1) → Fin (k + 3) ↦ stdSimplex.map f x.1)
    (congrArg (fun f : ⦋k⦌ ⟶ ⦋k + 2⦌ ↦ ⇑f.toOrderHom) (δ_comp_δ h) :)

variable {π : C(stdSimplex ℝ (Fin (k + 2)) × B, Descent.Planes r e n)}
  {π' : C(stdSimplex ℝ (Fin (k + 1)) × B, Descent.Planes r e n)}

/-- **A face of the labels is a monomorphism of labelled tangles.** -/
theorem mono_simplexFace (i : Fin (k + 2)) (hf : ∀ x, π (simplexFace B i x) = π' x) :
    Mono (Labelled.map (a := pathStart π') (a' := pathStart π) (pathMap (simplexFace B i) hf)
      fun _ ↦ rfl) :=
  mono_map_of_injective _ _ (injective_pathMap _ hf (injective_simplexFace i))

/-- A face of the labels is a weak equivalence of labelled tangles on every level. -/
theorem isWeakEquivalence_simplexFace (i : Fin (k + 2))
    (hf : ∀ x, π (simplexFace B i x) = π' x) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Labelled.map (a := pathStart π') (a' := pathStart π)
      (pathMap (simplexFace B i) hf) fun _ ↦ rfl).app K) := by
  let q : C(stdSimplex ℝ (Fin (k + 2)) × B, stdSimplex ℝ (Fin (k + 2)) × B) :=
    (simplexFace B i).comp (faceRetraction B i)
  let c : C(unitInterval × (stdSimplex ℝ (Fin (k + 2)) × B), stdSimplex ℝ (Fin (k + 2)) × B) :=
    ⟨fun w ↦ (⟨(1 - (w.1 : ℝ)) • (w.2.1 : Fin (k + 2) → ℝ) + (w.1 : ℝ) • ((q w.2).1 : _ → ℝ),
      convex_stdSimplex ℝ _ w.2.1.2 (q w.2).1.2 (sub_nonneg.2 w.1.2.2) w.1.2.1
        (sub_add_cancel _ _)⟩, w.2.2), by fun_prop⟩
  refine isWeakEquivalence_pathMap_of_retraction (simplexFace B i) hf (faceRetraction B i)
    (faceRetraction_simplexFace i) c (fun x ↦ Prod.ext (Subtype.ext ?_) rfl)
    (fun x ↦ Prod.ext (Subtype.ext ?_) rfl) (fun u y ↦ Prod.ext (Subtype.ext ?_) rfl) K
  · simp [c]
    rfl
  · simp [c, q]
    rfl
  · change (1 - (u : ℝ)) • ((simplexFace B i y).1 : _ → ℝ) +
      (u : ℝ) • ((simplexFace B i (faceRetraction B i (simplexFace B i y))).1 : _ → ℝ) = _
    rw [faceRetraction_simplexFace, ← add_smul, sub_add_cancel, one_smul]
    rfl

/-- **A face of the labels is local.** -/
theorem isLocal_simplexFace (i : Fin (k + 2)) (hf : ∀ x, π (simplexFace B i x) = π' x) :
    Local.IsLocal (Labelled.map (a := pathStart π') (a' := pathStart π)
      (pathMap (simplexFace B i) hf) fun _ ↦ rfl) :=
  Local.isLocal_of_levelwise fun K ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_simplexFace i hf K)

/-- **Two faces of the labels meet in their common face.** -/
theorem exists_simplexFace {i j : Fin (k + 2)} (hij : i ≤ j)
    {π₂ : C(stdSimplex ℝ (Fin (k + 3)) × B, Descent.Planes r e n)}
    {πi πj : C(stdSimplex ℝ (Fin (k + 2)) × B, Descent.Planes r e n)}
    (hi : ∀ x, π₂ (simplexFace B i.castSucc x) = πi x)
    (hj : ∀ x, π₂ (simplexFace B j.succ x) = πj x)
    (hj' : ∀ x, πi (simplexFace B j x) = π' x) (hi' : ∀ x, πj (simplexFace B i x) = π' x)
    {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : ((Labelled (pathStart πi)).obj K).obj L) (σ' : ((Labelled (pathStart πj)).obj K).obj L)
    (h : ((Labelled.map (a := pathStart πi) (a' := pathStart π₂)
      (pathMap (simplexFace B i.castSucc) hi)
        fun _ ↦ rfl).app K).app L σ =
      ((Labelled.map (a := pathStart πj) (a' := pathStart π₂)
        (pathMap (simplexFace B j.succ) hj)
        fun _ ↦ rfl).app K).app L σ') :
    ∃ z, ((Labelled.map (a := pathStart π') (a' := pathStart πi) (pathMap (simplexFace B j) hj')
        fun _ ↦ rfl).app K).app L z = σ ∧
      ((Labelled.map (a := pathStart π') (a' := pathStart πj) (pathMap (simplexFace B i) hi')
        fun _ ↦ rfl).app K).app L z = σ' := by
  refine exists_map_pathMap_of_square _ hi _ hj (injective_simplexFace _) _ hj' _ hi'
    (fun w ↦ (simplexFace_comm hij w).symm) (faceRetraction B j)
    (fun y y' e' ↦ simplexFace_faceRetraction j ?_) σ σ' h
  have h1 : stdSimplex.map i.castSucc.succAbove y.1 = stdSimplex.map j.succ.succAbove y'.1 :=
    congrArg Prod.fst e'
  have h2 := congrArg (fun s : stdSimplex ℝ (Fin (k + 3)) ↦ s j.succ) h1
  simp only [SingularKan.map_succAbove_apply_self] at h2
  rwa [← Fin.succAbove_castSucc_of_le _ _ hij,
    SingularKan.map_succAbove_apply_succAbove] at h2

end Faces

end TangleGeneral.Labels
