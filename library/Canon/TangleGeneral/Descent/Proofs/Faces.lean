import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PrismSimplex
import Canon.TangleGeneral.Descent.Proofs.Family
import Canon.TangleGeneral.Labels.Proofs.LabelSub
import Canon.TangleGeneral.Local.Proofs.Box
import Canon.TangleGeneral.Local.Proofs.Closure
import Canon.TangleGeneral.Local.Proofs.Faces

/-!
# The parts of labelled tangles over the faces of a simplex

The tangles labelled over a simplex of planes contain, for each set of its vertices, those with
all labels and the parameter in that face, and the empty ones.  Each of these parts with a given
vertex is local in the larger ones, and they meet as the faces do; so the union of finitely many
of them containing a vertex is local in the whole.

## Main definitions

* `TangleGeneral.Descent.piece s a`: the part of a face, with the empty tangles.

## Main results

* `TangleGeneral.Descent.exists_act_eq`: the tangles of a face come from the face.
* `TangleGeneral.Descent.isLocal_unionFaces_piece`: unions of parts through a vertex are local.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HigherTangle TangleGeneral.Labels TangleGeneral.Local

noncomputable section

namespace TangleGeneral.Descent

/-- The map of standard simplices of an injection of vertices is injective. -/
theorem injective_stdSimplexMap {p q : ℕ} {f : Fin p → Fin q} (hf : Function.Injective f) :
    Function.Injective (stdSimplex.map (S := ℝ) f) := by
  classical
  intro x y h
  refine stdSimplex.ext (funext fun i ↦ ?_)
  have key : ∀ z : stdSimplex ℝ (Fin p), stdSimplex.map f z (f i) = z i := fun z ↦ by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single i (fun k hk hki ↦ absurd (hf (Finset.mem_filter.1 hk).2) hki) (by simp)]
  rw [← key x, ← key y, h]

/-- A point supported on the image of an injection of vertices comes from its source. -/
theorem exists_stdSimplexMap_eq {p q : ℕ} {f : Fin p → Fin q} (hf : Function.Injective f)
    (x : stdSimplex ℝ (Fin q)) (hx : ∀ j ∉ Set.range f, x j = 0) :
    ∃ y, stdSimplex.map f y = x := by
  classical
  refine ⟨⟨fun i ↦ x (f i), fun i ↦ x.2.1 (f i), ?_⟩, stdSimplex.ext (funext fun j ↦ ?_)⟩
  · rw [← stdSimplex.sum_eq_one x]
    exact Finset.sum_of_injOn f hf.injOn (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))
      (fun j _ hj ↦ hx j fun ⟨i, hi⟩ ↦ hj ⟨i, Finset.mem_univ _, hi⟩) fun _ _ ↦ rfl
  · rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      exact (Finset.sum_eq_single i (fun k hk hki ↦ absurd (hf (Finset.mem_filter.1 hk).2) hki)
        (by simp)).trans rfl
    · rw [hx j fun ⟨i, hi⟩ ↦ hj ⟨i, hi⟩]
      exact Finset.sum_eq_zero fun k hk ↦ absurd ⟨k, (Finset.mem_filter.1 hk).2⟩ hj

/-- Points of the image of a map of vertices vanish outside it. -/
theorem stdSimplexMap_apply_eq_zero {p q : ℕ} (f : Fin p → Fin q) (y : stdSimplex ℝ (Fin p))
    {j : Fin q} (hj : j ∉ Set.range f) : stdSimplex.map f y j = 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun k hk ↦ absurd ⟨k, (Finset.mem_filter.1 hk).2⟩ hj

/-- The vertex inclusions of standard simplices are weak equivalences. -/
theorem isWeakEquivalence_vertex {m : ℕ} (v : ⦋0⦌ ⟶ ⦋m⦌) :
    HigherCat.IsWeakEquivalence (SSet.stdSimplex.map v : (Δ[0] : SSet.{0}) ⟶ Δ[m]) := by
  let t : (Δ[m] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have ht : HigherCat.IsWeakEquivalence t :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.isWeakEquivalence_from_stdSimplex m)
  refine ht.of_comp_right ?_
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.map v ≫ t) (𝟙 _)]
  exact HigherCat.isWeakEquivalence_id _

variable {r e n : ℕ}

/-- Equal operators act equally. -/
theorem act_congr {L L' : SimplexCategoryᵒᵖ} {θ θ' : L ⟶ L'} (he : θ = θ')
    {s : (planeSimplices r e n).obj L} {s' : (planeSimplices r e n).obj L'}
    (h : (planeSimplices r e n).map θ s = s') (h' : (planeSimplices r e n).map θ' s = s') :
    act θ h = act θ' h' := by
  subst he
  rfl

/-- The operator of a vertex is a levelwise weak equivalence. -/
theorem isWeakEquivalence_act_vertex {m : ℕ} (v : ⦋0⦌ ⟶ ⦋m⦌)
    {s : (planeSimplices r e n) _⦋m⦌} {s' : (planeSimplices r e n) _⦋0⦌}
    (h : (planeSimplices r e n).map v.op s = s') (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((act v.op h).app K) := by
  let P := stdSimplex ℝ (Fin (m + 1))
  let p₀ : stdSimplex ℝ (Fin 1) := stdSimplex.vertex 0
  let z : P := affineMap v p₀
  have hconv : ∀ (u : unitInterval) (x : P), ((1 - (u : ℝ)) • x.1 + (u : ℝ) • z.1) ∈
      stdSimplex ℝ (Fin (m + 1)) := fun u x ↦
    (convex_stdSimplex ℝ _) x.2 z.2 (by linarith [u.2.2]) u.2.1 (by ring)
  let c : C(unitInterval × P, P) :=
    ⟨fun w ↦ ⟨_, hconv w.1 w.2⟩, (((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _⟩
  have hpt : ∀ y : stdSimplex ℝ (Fin 1), y = p₀ := fun y ↦ Subsingleton.elim _ _
  have hw := isWeakEquivalence_pathMap_of_retraction (π := planesAlong s)
    (π' := planesAlong s') (affineMap v) (planesAlong_of_map v.op h) (ContinuousMap.const P p₀)
    (fun y ↦ (hpt y).symm) c (fun x ↦ Subtype.ext (by simp [c]))
    (fun x ↦ Subtype.ext (by
      change (1 - ((1 : unitInterval) : ℝ)) • x.1 + ((1 : unitInterval) : ℝ) • z.1 = z.1
      simp))
    (fun u y ↦ Subtype.ext (by
      rw [hpt y]
      change (1 - (u : ℝ)) • z.1 + (u : ℝ) • z.1 = z.1
      rw [← add_smul, sub_add_cancel, one_smul])) K
  exact (hw.tensor_right _).comp ((isWeakEquivalence_vertex v).tensor_left _)

/-- Every operator is a levelwise weak equivalence. -/
theorem isWeakEquivalence_act {m q : ℕ} (φ : ⦋q⦌ ⟶ ⦋m⦌)
    {s : (planeSimplices r e n) _⦋m⦌} {s' : (planeSimplices r e n) _⦋q⦌}
    (h : (planeSimplices r e n).map φ.op s = s') (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((act φ.op h).app K) := by
  let v : ⦋0⦌ ⟶ ⦋q⦌ := SimplexCategory.const _ _ 0
  have h₁ := isWeakEquivalence_act_vertex v (s := s') rfl K
  have h₂ : HigherCat.IsWeakEquivalence ((act v.op rfl ≫ act φ.op h).app K) := by
    rw [act_comp φ.op v.op h rfl (by simp [← h])]
    exact isWeakEquivalence_act_vertex (v ≫ φ) _ K
  exact h₁.of_comp_left h₂

variable {m : ℕ} (s : (planeSimplices r e n) _⦋m⦌)

/-- The tangles over a face of a simplex of planes, with the empty tangles. -/
def piece (a : Finset (Fin (m + 1))) : Sub (simplexLabels s) :=
  Sub.ofMem (fun {K l} z ↦
      (z.1 : LabelledSimplex (pathStart (planesAlong s)) (fun i ↦ (K.unop i).len) l.unop.len).M
          = ∅ ∨
      ((∀ q, ∀ j ∉ a, ((LabelledSimplex.label (a := pathStart (planesAlong s))
          (k := fun i ↦ (K.unop i).len) (l := l.unop.len) z.1 q).1.1) j = 0) ∧
        ∀ i, (SSet.stdSimplex.objEquiv z.2).toOrderHom i ∈ a))
    (fun f z hz ↦ hz.imp (fun h ↦ by
        refine Set.eq_empty_of_forall_notMem fun w hw ↦ ?_
        exact Set.eq_empty_iff_forall_notMem.1 h _ hw) fun h ↦ ⟨fun q ↦ h.1 _, fun i ↦ h.2 _⟩)
    fun g l z hz ↦ hz.imp (fun h ↦ by
        refine Set.eq_empty_of_forall_notMem fun w hw ↦ ?_
        exact Set.eq_empty_iff_forall_notMem.1 h _ hw.1) fun h ↦ ⟨fun q ↦ h.1 _, h.2⟩

/-- The inclusion of a face. -/
abbrev faceHom {m : ℕ} (a : Finset (Fin (m + 1))) (ha : a.Nonempty) : ⦋a.card - 1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk (a.orderEmbOfFin (Nat.sub_add_cancel ha.card_pos).symm).toOrderHom

/-- The vertices of a face are its elements. -/
theorem range_faceHom {m : ℕ} (a : Finset (Fin (m + 1))) (ha : a.Nonempty) :
    Set.range (faceHom a ha).toOrderHom = ↑a :=
  Finset.range_orderEmbOfFin a (Nat.sub_add_cancel ha.card_pos).symm

/-- The inclusion of a face is injective. -/
theorem injective_faceHom {m : ℕ} (a : Finset (Fin (m + 1))) (ha : a.Nonempty) :
    Function.Injective (faceHom a ha).toOrderHom :=
  (a.orderEmbOfFin (Nat.sub_add_cancel ha.card_pos).symm).injective

/-- An operator with values in a face factors through its inclusion. -/
theorem exists_comp_faceHom {a : Finset (Fin (m + 1))} (ha : a.Nonempty)
    {q : SimplexCategory} (σ : q ⟶ ⦋m⦌) (hσ : ∀ i, σ.toOrderHom i ∈ a) :
    ∃ τ : q ⟶ ⦋a.card - 1⦌, τ ≫ faceHom a ha = σ := by
  have e' : a.card = a.card - 1 + 1 := (Nat.sub_add_cancel ha.card_pos).symm
  refine ⟨SimplexCategory.Hom.mk ⟨fun i ↦ (a.orderIsoOfFin e').symm ⟨_, hσ i⟩, fun i j hij ↦
    (a.orderIsoOfFin e').symm.monotone (σ.toOrderHom.monotone hij)⟩, ?_⟩
  ext i : 3
  exact (Finset.coe_orderIsoOfFin_apply a e' _).symm.trans
    (congrArg Subtype.val (OrderIso.apply_symm_apply _ _))

variable {s} {a : Finset (Fin (m + 1))} (ha : a.Nonempty)
  {s' : (planeSimplices r e n) _⦋a.card - 1⦌}
  (h : (planeSimplices r e n).map (faceHom a ha).op s = s')

/-- Moving labels into a face is an embedding. -/
theorem isEmbedding_pathMap_faceHom :
    Topology.IsEmbedding (pathMap (π := planesAlong s') (π' := planesAlong s)
      (affineMap (faceHom a ha)) (planesAlong_of_map (faceHom a ha).op h)) :=
  .of_comp (ContinuousMap.continuous _) continuous_subtype_val
    ((((affineMap (faceHom a ha)).continuous.isClosedEmbedding
      (injective_stdSimplexMap (injective_faceHom a ha))).isEmbedding.prodMap
        Topology.IsEmbedding.id).comp Topology.IsEmbedding.subtypeVal)

/-- The tangles of a face lie in its part. -/
theorem mem_piece_act {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : ((simplexLabels s').obj K).obj l) :
    (piece s a).Mem (((act (faceHom a ha).op h).app K).app l y) :=
  Or.inr ⟨fun _ _ hj ↦ stdSimplexMap_apply_eq_zero _ _
      fun hr ↦ hj (Finset.mem_coe.1 (range_faceHom a ha ▸ hr :)),
    fun _ ↦ Finset.orderEmbOfFin_mem a (Nat.sub_add_cancel ha.card_pos).symm _⟩

/-- **The tangles of a face come from the face**, unless they are empty. -/
theorem exists_act_eq {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((simplexLabels s).obj K).obj l)
    (hlab : ∀ q, ∀ j ∉ a, ((LabelledSimplex.label (a := pathStart (planesAlong s))
          (k := fun i ↦ (K.unop i).len) (l := l.unop.len) z.1 q).1.1) j = 0)
    (ht : ∀ i, (SSet.stdSimplex.objEquiv z.2).toOrderHom i ∈ a) :
    ∃ y, ((act (faceHom a ha).op h).app K).app l y = z := by
  let f := pathMap (π := planesAlong s') (π' := planesAlong s) (affineMap (faceHom a ha))
    (planesAlong_of_map (faceHom a ha).op h)
  have := isIso_mapLabelSub (pathStart (planesAlong s)) f (a' := pathStart (planesAlong s'))
    (fun _ ↦ rfl) (S := Set.range f) Set.mem_range_self (isEmbedding_pathMap_faceHom ha h)
    subset_rfl
  let φ := mapLabelSub (pathStart (planesAlong s)) f (a' := pathStart (planesAlong s'))
    (fun _ ↦ rfl) (S := Set.range f) Set.mem_range_self
  have hmem : (labelSub (pathStart (planesAlong s)) (Set.range f)).Mem z.1 := fun q ↦ by
    obtain ⟨y, hy⟩ := exists_stdSimplexMap_eq (injective_faceHom a ha)
      ((LabelledSimplex.label (a := pathStart (planesAlong s)) (k := fun i ↦ (K.unop i).len)
        (l := l.unop.len) z.1 q).1.1) fun j hj ↦ hlab q j
          fun hj' ↦ hj ((range_faceHom a ha).symm ▸ Finset.mem_coe.2 hj' :)
    set w := LabelledSimplex.label (a := pathStart (planesAlong s)) (k := fun i ↦ (K.unop i).len)
        (l := l.unop.len) z.1 q
    refine ⟨⟨(y, w.1.2), ?_⟩, Subtype.ext (Prod.ext hy rfl)⟩
    exact w.2.trans ((congrArg (planesAlong s) hy.symm).trans
      (planesAlong_of_map (faceHom a ha).op h y))
  obtain ⟨t, ht'⟩ : ∃ t : (SSet.stdSimplex.obj ⦋a.card - 1⦌ : SSet.{0}).obj l,
      (SSet.stdSimplex.map (faceHom a ha)).app l t = z.2 := by
    obtain ⟨τ, hτ⟩ := exists_comp_faceHom ha (SSet.stdSimplex.objEquiv z.2) ht
    exact ⟨SSet.stdSimplex.objEquiv.symm τ, SSet.stdSimplex.objEquiv.injective hτ⟩
  refine ⟨(((inv φ).app K).app l ⟨z.1, hmem⟩, t), Prod.ext ?_ ht'⟩
  exact congrArg Subtype.val (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (IsIso.inv_hom_id φ) K) l) ⟨z.1, hmem⟩)

/-- The map of a face is injective. -/
theorem injective_act_faceHom {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {y y' : ((simplexLabels s').obj K).obj l}
    (he : ((act (faceHom a ha).op h).app K).app l y = ((act (faceHom a ha).op h).app K).app l y') :
    y = y' := by
  let f := pathMap (π := planesAlong s') (π' := planesAlong s) (affineMap (faceHom a ha))
    (planesAlong_of_map (faceHom a ha).op h)
  have := isIso_mapLabelSub (pathStart (planesAlong s)) f (a' := pathStart (planesAlong s'))
    (fun _ ↦ rfl) (S := Set.range f) Set.mem_range_self (isEmbedding_pathMap_faceHom ha h)
    subset_rfl
  let φ := mapLabelSub (pathStart (planesAlong s)) f (a' := pathStart (planesAlong s'))
    (fun _ ↦ rfl) (S := Set.range f) Set.mem_range_self
  refine Prod.ext (injective_app_of_mono φ K l (Subtype.ext (congrArg Prod.fst he :))) ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i ↦ injective_faceHom a ha ?_)))
  exact congrArg (fun w ↦ (SSet.stdSimplex.objEquiv w).toOrderHom i) (congrArg Prod.snd he :)

/-- The empty tangles with parameter in a face are local in all empty tangles. -/
theorem isLocal_ι_preimage_emptyAlong :
    IsLocal (Sub.preimage (emptyAlong r e n s) (Sub.range (act (faceHom a ha).op h))).ι := by
  let δ := Functor.whiskerLeft (HigherBord.IntN (e + n))
    ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map (faceHom a ha)))
  have hε : emptyAlong r e n s' ≫ act (faceHom a ha).op h = δ ≫ emptyAlong r e n s :=
    emptyAlong_act (faceHom a ha).op h
  let W := Sub.preimage (emptyAlong r e n s) (Sub.range (act (faceHom a ha).op h))
  have hδmem : ∀ {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (p : ((HigherBord.IntN (e + n) ⋙
        tensorRight (SSet.stdSimplex.obj ⦋a.card - 1⦌ : SSet.{0})).obj K).obj l),
      W.Mem ((δ.app K).app l p) := fun {K l} p ↦
    ⟨((emptyAlong r e n s').app K).app l p,
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hε K) l) p⟩
  have : IsIso (Sub.lift δ W hδmem) := by
    refine Sub.isIso_lift _ _ _ (fun {_ _} p p' hp ↦ Prod.ext (congrArg Prod.fst hp :) ?_)
      fun p hp ↦ ?_
    · refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ injective_faceHom a ha ?_)))
      exact congrArg (fun w ↦ (SSet.stdSimplex.objEquiv w).toOrderHom i) (congrArg Prod.snd hp :)
    · obtain ⟨y, hy⟩ := hp
      exact ⟨(p.1, y.2), Prod.ext rfl (congrArg Prod.snd hy :)⟩
  refine (isLocal_of_isIso (Sub.lift δ W hδmem)).of_comp_left ?_
  have hδ : IsLocal δ :=
    isLocal_of_levelwise fun K ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (HigherCat.IsWeakEquivalence.tensor_left _ ((isWeakEquivalence_vertex
        (SimplexCategory.const ⦋0⦌ ⦋a.card - 1⦌ 0)).of_comp_left (by
          rw [← SSet.stdSimplex.map_comp]
          exact isWeakEquivalence_vertex _)))
  rw [Sub.lift_ι]
  exact hδ

/-- The tangles of a face come from its image, unless they are empty. -/
theorem isLocal_range_le_piece (hV : Sub.range (act (faceHom a ha).op h) ≤ piece s a) :
    IsLocal (Sub.homOfLE hV) := by
  refine Sub.isLocal_of_attach (emptyAlong r e n s) hV (fun p ↦ Or.inl rfl) (fun z hz ↦ ?_)
    (fun p p' _ _ hp ↦ Prod.ext ?_ (congrArg Prod.snd hp :)) (isLocal_ι_preimage_emptyAlong ha h)
  · rcases hz with hz | hz
    · exact Or.inr ⟨((LabelledSimplex.toPBordSimplex (a := pathStart (planesAlong s)) z.1).I, z.2),
        Prod.ext (LabelledSimplex.eq_empty _ hz).symm rfl⟩
    · exact Or.inl (exists_act_eq ha h z hz.1 hz.2)
  · exact congrArg (fun w ↦ (LabelledSimplex.toPBordSimplex (a := pathStart (planesAlong s)) w).I)
      (congrArg Prod.fst hp :)

/-- The tangles of a face are local in its part with the empty tangles. -/
theorem isLocal_lift_act_faceHom :
    IsLocal (Sub.lift (act (faceHom a ha).op h) (piece s a) (mem_piece_act ha h)) := by
  let φ := act (faceHom a ha).op h
  have hV : Sub.range φ ≤ piece s a := fun _ _ z hz ↦ by
    obtain ⟨y, rfl⟩ := hz
    exact mem_piece_act ha h y
  have hinj : ∀ {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ},
      Function.Injective ((φ.app K).app l) := fun {K l} y y' hy ↦ injective_act_faceHom ha h hy
  have : IsIso (Sub.lift φ (Sub.range φ) fun y ↦ ⟨y, rfl⟩) :=
    Sub.isIso_lift _ _ _ (fun {_ _} _ _ hy ↦ hinj hy) fun _ hz ↦ hz
  have e : Sub.lift φ (Sub.range φ) (fun y ↦ ⟨y, rfl⟩) ≫ Sub.homOfLE hV =
      Sub.lift φ (piece s a) (mem_piece_act ha h) :=
    (cancel_mono (piece s a).ι).1 rfl
  rw [← e]
  exact (isLocal_of_isIso _).comp (isLocal_range_le_piece ha h hV)

/-- The parts of faces grow with the faces. -/
theorem piece_mono {b : Finset (Fin (m + 1))} (hab : a ⊆ b) : piece s a ≤ piece s b :=
  fun _ _ _ hz ↦ hz.imp id fun hz ↦ ⟨fun q j hj ↦ hz.1 q j fun hj' ↦ hj (hab hj'),
    fun i ↦ hab (hz.2 i)⟩

/-- The parts of two faces meet in that of their common face. -/
theorem inter_piece_le (a b : Finset (Fin (m + 1))) :
    Sub.inter (piece s a) (piece s b) ≤ piece s (a ∩ b) := fun _ _ z hz ↦ by
  obtain ⟨hza, hzb⟩ := hz
  rcases hza with h | h
  · exact Or.inl h
  rcases hzb with h' | h'
  · exact Or.inl h'
  exact Or.inr ⟨fun q j hj ↦ (Decidable.not_and_iff_or_not.1
      fun hj' ↦ hj (Finset.mem_inter.2 hj')).elim (h.1 q j) (h'.1 q j),
    fun i ↦ Finset.mem_inter.2 ⟨h.2 i, h'.2 i⟩⟩

/-- The part of a vertex is local in the part of every face with this vertex. -/
theorem isLocal_piece_vertex (i : Fin (m + 1)) {b : Finset (Fin (m + 1))} (hb : i ∈ b) :
    IsLocal (Sub.homOfLE (piece_mono (s := s) (Finset.singleton_subset_iff.2 hb))) := by
  let hv : ({i} : Finset (Fin (m + 1))).Nonempty := Finset.singleton_nonempty i
  let hb' : b.Nonempty := ⟨i, hb⟩
  let ι₁ := faceHom {i} hv
  let ι₂ := faceHom b hb'
  obtain ⟨τ, hτ⟩ : ∃ τ, τ ≫ ι₂ = ι₁ := by
    have e' : b.card = b.card - 1 + 1 := (Nat.sub_add_cancel hb'.card_pos).symm
    refine ⟨SimplexCategory.const _ _ ((b.orderIsoOfFin e').symm ⟨i, hb⟩), ?_⟩
    ext j : 3
    refine (Finset.coe_orderIsoOfFin_apply b e' _).symm.trans ((congrArg Subtype.val
      (OrderIso.apply_symm_apply _ _)).trans ?_)
    exact (Finset.mem_singleton.1
      (Finset.orderEmbOfFin_mem {i} (Nat.sub_add_cancel hv.card_pos).symm j)).symm
  have hc : (planeSimplices r e n).map τ.op ((planeSimplices r e n).map ι₂.op s) =
      (planeSimplices r e n).map ι₁.op s := by
    rw [← hτ]
    simp
  refine (isLocal_lift_act_faceHom hv
    (s' := (planeSimplices r e n).map ι₁.op s) rfl).of_comp_left ?_
  have e₁ : Sub.lift (act ι₁.op rfl) (piece s {i}) (mem_piece_act hv rfl) ≫
      Sub.homOfLE (piece_mono (Finset.singleton_subset_iff.2 hb)) =
        act τ.op hc ≫ Sub.lift (act ι₂.op rfl) (piece s b) (mem_piece_act hb' rfl) := by
    refine (cancel_mono (piece s b).ι).1 ?_
    rw [Category.assoc, Category.assoc, Sub.homOfLE_ι, Sub.lift_ι, Sub.lift_ι]
    have h₃ : (planeSimplices r e n).map (ι₂.op ≫ τ.op) s = (planeSimplices r e n).map ι₁.op s := by
      rw [← op_comp, hτ]
    exact (act_congr (by rw [← op_comp, hτ]) rfl h₃).trans
      (act_comp ι₂.op τ.op rfl hc h₃).symm
  rw [e₁]
  exact (isLocal_of_levelwise fun K ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_act τ hc K)).comp (isLocal_lift_act_faceHom hb' rfl)

/-- **Faces through a vertex are local in the simplex.** -/
theorem isLocal_unionFaces_piece (i : Fin (m + 1)) (S : Finset (Finset (Fin (m + 1))))
    (hS : ∀ b ∈ S, i ∈ b) :
    IsLocal (Sub.union (piece s {i}) (Sub.unionFaces (piece s) S)).ι := by
  classical
  let : SemilatticeInf {b : Finset (Fin (m + 1)) // i ∈ b} :=
    Subtype.semilatticeInf fun _ _ hx hy ↦ Finset.mem_inter.2 ⟨hx, hy⟩
  have hall := Sub.isLocal_ι_unionFaces
    (G := fun b : {b : Finset (Fin (m + 1)) // i ∈ b} ↦ piece s b.1)
    (fun _ _ hbc ↦ piece_mono hbc) (fun b c ↦ inter_piece_le b.1 c.1)
    ⟨{i}, Finset.mem_singleton_self i⟩ (fun b ↦ Finset.singleton_subset_iff.2 b.2)
    (fun b ↦ isLocal_piece_vertex i b.2) ⟨Finset.univ, Finset.mem_univ i⟩
    (fun _ ↦ Or.inr ⟨fun _ j hj ↦ absurd (Finset.mem_univ j) hj, fun _ ↦ Finset.mem_univ _⟩)
    (S.subtype fun b ↦ i ∈ b) fun c _ ↦ Finset.subset_univ c.1
  have e : Sub.union (piece s {i}) (Sub.unionFaces
      (fun b : {b : Finset (Fin (m + 1)) // i ∈ b} ↦ piece s b.1) (S.subtype fun b ↦ i ∈ b)) =
        Sub.union (piece s {i}) (Sub.unionFaces (piece s) S) := by
    refine Sub.ext fun z ↦ ⟨fun hz ↦ hz.imp id fun hz ↦ ?_, fun hz ↦ hz.imp id fun hz ↦ ?_⟩
    · obtain ⟨c, hc, hz⟩ := Sub.mem_unionFaces.1 hz
      exact Sub.mem_unionFaces.2 ⟨c.1, Finset.mem_subtype.1 hc, hz⟩
    · obtain ⟨c, hc, hz⟩ := Sub.mem_unionFaces.1 hz
      exact Sub.mem_unionFaces.2 ⟨⟨c, hS c hc⟩, Finset.mem_subtype.2 hc, hz⟩
  exact e ▸ hall

end TangleGeneral.Descent
