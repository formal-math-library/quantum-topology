import Canon.Other.Proofs.Skein.Stack

/-!
# Stacking up to isotopy

Stacking of framed links in a thickening respects isotopy in both factors, is associative up to
isotopy, and has the empty link as a two-sided unit up to isotopy.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Canon.FramedLink

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

open Skein

omit [IsManifold I ∞ F] in
lemma tangentMap_vmap_vmap (J K : Subinterval) (v : TangentBundle (I.prod 𝓘(ℝ))
    (F × openUnitInterval)) :
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (J.vmap F) (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
        (K.vmap F) v) = tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ((J.comp K).vmap F) v := by
  rw [Subinterval.vmap_comp]
  exact (tangentMap_comp_at v (((Subinterval.contMDiff_vmap I J).mdifferentiable (by simp)) _)
    (((Subinterval.contMDiff_vmap I K).mdifferentiable (by simp)) _)).symm

lemma sumCongrFin_castAdd {a a' b b' : ℕ} (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b') (i : Fin a) :
    ((finSumFinEquiv.symm.trans (e.sumCongr f)).trans finSumFinEquiv) (Fin.castAdd b i) =
      Fin.castAdd b' (e i) := by
  simp

lemma sumCongrFin_natAdd {a a' b b' : ℕ} (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b') (i : Fin b) :
    ((finSumFinEquiv.symm.trans (e.sumCongr f)).trans finSumFinEquiv) (Fin.natAdd a i) =
      Fin.natAdd a' (f i) := by
  simp

lemma stack_band_left (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (i : Fin L.numComponents) :
    (L.stack K).band (Fin.castAdd K.numComponents i) = fun t => tangentMap (I.prod 𝓘(ℝ))
        (I.prod 𝓘(ℝ)) raise (L.band i t) :=
  Fin.append_left ..

lemma stack_band_right (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (i : Fin K.numComponents) :
    (L.stack K).band (Fin.natAdd L.numComponents i) = fun t => tangentMap (I.prod 𝓘(ℝ))
        (I.prod 𝓘(ℝ)) lower (K.band i t) :=
  Fin.append_right ..

lemma IsotopyStep.stack_left {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (h : L.IsotopyStep L') (K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    (L.stack K).IsotopyStep (L'.stack K) := by
  obtain ⟨e, r, Φ, hs, hb, h₀, h₁⟩ := h
  have hA : IsSmoothFamily fun i p => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) raise (Φ i p) :=
    ⟨fun i => ((contMDiff_raise (I := I) (F := F)).contMDiff_tangentMap (by simp)).comp (hs i),
      fun s => (hb s).map contMDiff_raise raise_injective injective_mfderiv_raise⟩
  have hB : IsSmoothFamily fun i (p : ℝ × ℝ) => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) lower
      (K.band i p.2) :=
    isSmoothFamily_const (K.map contMDiff_lower lower_injective injective_mfderiv_lower)
  have hAB := hA.append hB fun s => by
    refine (disjoint_range_raise_lower (F := F)).mono ?_ ?_ <;>
      (rintro x hx; obtain ⟨i, t, rfl⟩ := mem_image.1 hx; exact Set.mem_range_self _)
  refine ⟨(finSumFinEquiv.symm.trans (e.sumCongr (Equiv.refl _))).trans finSumFinEquiv,
    Fin.append r (fun _ => false), _, hAB.1, hAB.2, ?_, ?_⟩
  · refine Fin.addCases (m := L.numComponents) (n := K.numComponents) (fun i t => ?_) fun i t => ?_
    · exact (congrFun (Fin.append_left ..) _).trans
        ((congrArg _ (h₀ i t)).trans (congrFun (stack_band_left L K i) t).symm)
    · exact (congrFun (Fin.append_right ..) _).trans (congrFun (stack_band_right L K i) t).symm
  · refine Fin.addCases (m := L.numComponents) (n := K.numComponents) (fun i t => ?_) fun i t => ?_
    · refine (congrFun (Fin.append_left ..) _).trans ((congrArg _ (h₁ i t)).trans ?_)
      refine (congrFun (stack_band_left L' K (e i)) _).symm.trans (congr (congrArg _ ?_) ?_)
      · exact (sumCongrFin_castAdd _ _ _).symm
      · exact congrArg (fun b : Bool => if b then -t else t) (Fin.append_left r (fun _ =>
          false) i).symm
    · refine (congrFun (Fin.append_right ..) _).trans ?_
      refine (congrFun (stack_band_right L' K i) _).symm.trans (congr (congrArg _ ?_) ?_)
      · exact (sumCongrFin_natAdd e (Equiv.refl _) i).symm
      · exact (congrArg (fun b : Bool => if b then -t else t) (Fin.append_right r (fun _ =>
          false) i)).symm

lemma IsotopyStep.stack_right {K K' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (h : K.IsotopyStep K') :
    (L.stack K).IsotopyStep (L.stack K') := by
  obtain ⟨e, r, Φ, hs, hb, h₀, h₁⟩ := h
  have hA : IsSmoothFamily fun i (p : ℝ × ℝ) => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) raise
      (L.band i p.2) :=
    isSmoothFamily_const (L.map contMDiff_raise raise_injective injective_mfderiv_raise)
  have hB : IsSmoothFamily fun i p => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) lower (Φ i p) :=
    ⟨fun i => ((contMDiff_lower (I := I) (F := F)).contMDiff_tangentMap (by simp)).comp (hs i),
      fun s => (hb s).map contMDiff_lower lower_injective injective_mfderiv_lower⟩
  have hAB := hA.append hB fun s => by
    refine (disjoint_range_raise_lower (F := F)).mono ?_ ?_ <;>
      (rintro x hx; obtain ⟨i, t, rfl⟩ := mem_image.1 hx; exact Set.mem_range_self _)
  refine ⟨(finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr e)).trans finSumFinEquiv,
    Fin.append (fun _ => false) r, _, hAB.1, hAB.2, ?_, ?_⟩
  · refine Fin.addCases (m := L.numComponents) (n := K.numComponents) (fun i t => ?_) fun i t => ?_
    · exact (congrFun (Fin.append_left ..) _).trans (congrFun (stack_band_left L K i) t).symm
    · exact (congrFun (Fin.append_right ..) _).trans
        ((congrArg _ (h₀ i t)).trans (congrFun (stack_band_right L K i) t).symm)
  · refine Fin.addCases (m := L.numComponents) (n := K.numComponents) (fun i t => ?_) fun i t => ?_
    · refine (congrFun (Fin.append_left ..) _).trans ?_
      refine (congrFun (stack_band_left L K' i) _).symm.trans (congr (congrArg _ ?_) ?_)
      · exact (sumCongrFin_castAdd (Equiv.refl _) e i).symm
      · exact (congrArg (fun b : Bool => if b then -t else t) (Fin.append_left (fun _ =>
          false) r i)).symm
    · refine (congrFun (Fin.append_right ..) _).trans ((congrArg _ (h₁ i t)).trans ?_)
      refine (congrFun (stack_band_right L K' (e i)) _).symm.trans (congr (congrArg _ ?_) ?_)
      · exact (sumCongrFin_natAdd _ _ _).symm
      · exact congrArg (fun b : Bool => if b then -t else t) (Fin.append_right (fun _ =>
          false) r i).symm

/-- Stacking respects isotopy of both factors. -/
theorem IsIsotopic.stack {L L' K K' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL : L.IsIsotopic L') (hK : K.IsIsotopic K') :
    (L.stack K).IsIsotopic (L'.stack K') := by
  refine Relation.EqvGen.trans _ (L'.stack K) _ ?_ ?_
  · induction hL with
    | rel x y h => exact .rel _ _ (h.stack_left K)
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · induction hK with
    | rel x y h => exact .rel _ _ (h.stack_right L')
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma isSmoothFamily_slide (J K : Subinterval)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    IsSmoothFamily fun i (p : ℝ × ℝ) => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
        ((J.slide K p.1).vmap F) (L.band i p.2) :=
  isSmoothFamily_map L (g := fun s => (J.slide K s).vmap F) (Subinterval.contMDiff_slide I J K)
    (fun _ => Subinterval.vmap_injective _) (fun _ => Subinterval.injective_mfderiv_vmap I _)

lemma image_slide_subset (J K : Subinterval)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (s : ℝ) :
    ((isSmoothFamily_slide J K L).member s).image ⊆ Set.range ((J.slide K s).vmap F) := by
  rintro x hx
  obtain ⟨i, t, rfl⟩ := mem_image.1 hx
  exact Set.mem_range_self _

/-- Pushing a link affinely into a subinterval of heights gives an isotopic link. -/
theorem isIsotopic_map_vmap (J : Subinterval)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    (L.map (Subinterval.contMDiff_vmap I J) J.vmap_injective
      (Subinterval.injective_mfderiv_vmap I J)).IsIsotopic L := by
  have h := isSmoothFamily_slide (I := I) (F := F) J Subinterval.full L
  refine Relation.EqvGen.trans _ (h.member 0) _ (isIsotopic_of_band_eq (Equiv.refl _) fun i => ?_)
    (Relation.EqvGen.trans _ (h.member 1) _ h.isIsotopic
      (isIsotopic_of_band_eq (Equiv.refl _) fun i => ?_))
  · funext t
    show tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ((J.slide _ 0).vmap F) (L.band i t) = tangentMap
        (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (J.vmap F) (L.band i t)
    rw [Subinterval.slide_of_nonpos J _ le_rfl]
  · funext t
    show L.band i t = tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ((J.slide _ 1).vmap F) (L.band i t)
    rw [Subinterval.slide_of_one_le J _ le_rfl, Subinterval.vmap_full, tangentMap_id]
    rfl

/-- The empty link is a left unit for stacking up to isotopy. -/
theorem empty_stack (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    ((FramedLink.emptyLink _ _).stack L).IsIsotopic L := by
  refine Relation.EqvGen.trans _ (L.map (Subinterval.contMDiff_vmap I lowerHalf)
    lowerHalf.vmap_injective (Subinterval.injective_mfderiv_vmap I _)) _
    (isIsotopic_of_band_eq (finCongr (Nat.zero_add _)) ?_) (isIsotopic_map_vmap lowerHalf L)
  refine Fin.addCases (m := 0) (n := L.numComponents) (fun i => i.elim0) fun i => ?_
  refine Eq.trans ?_ (stack_band_right _ L i).symm
  funext t
  exact (congr (congrArg (fun g => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g) lower_eq_vmap.symm)
    (congrFun (congrArg L.band (Fin.ext (Nat.zero_add _))) t))

/-- The empty link is a right unit for stacking up to isotopy. -/
theorem stack_empty (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    (L.stack (FramedLink.emptyLink _ _)).IsIsotopic L := by
  refine Relation.EqvGen.trans _ (L.map (Subinterval.contMDiff_vmap I upperHalf)
    upperHalf.vmap_injective (Subinterval.injective_mfderiv_vmap I _)) _
    (isIsotopic_of_band_eq (finCongr (Nat.add_zero _)) ?_) (isIsotopic_map_vmap upperHalf L)
  refine Fin.addCases (m := L.numComponents) (n := 0) (fun i => ?_) fun i => i.elim0
  refine Eq.trans ?_ (stack_band_left L _ i).symm
  funext t
  exact congrArg (fun g => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g (L.band i t)) raise_eq_vmap.symm

/-- Stacking is associative up to isotopy. -/
theorem stack_assoc (A B C : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    ((A.stack B).stack C).IsIsotopic (A.stack (B.stack C)) := by
  let a₀ := upperHalf.comp upperHalf
  let b₀ := upperHalf.comp lowerHalf
  let b₁ := lowerHalf.comp upperHalf
  let c₁ := lowerHalf.comp lowerHalf
  have ha := isSmoothFamily_slide a₀ upperHalf A
  have hb := isSmoothFamily_slide b₀ b₁ B
  have hc := isSmoothFamily_slide lowerHalf c₁ C
  have hd : ∀ {J K J' K' : Subinterval}, J.hi ≤ J'.lo → K.hi ≤ K'.lo → ∀ s,
      Disjoint (Set.range ((J'.slide K' s).vmap F)) (Set.range ((J.slide K s).vmap F)) :=
    fun h h' s => (Subinterval.disjoint_range _ _ (Subinterval.lerp_mono h h' _ _)).symm
  have hab := ha.append hb fun s => (hd (by norm_num [a₀, b₀, Subinterval.comp, upperHalf,
    lowerHalf]) (by norm_num [b₁, Subinterval.comp, upperHalf, lowerHalf]) s).mono
    (image_slide_subset a₀ upperHalf A s) (image_slide_subset b₀ b₁ B s)
  have habc := hab.append hc fun s => by
    refine Disjoint.mono_left (b := Set.range ((a₀.slide upperHalf s).vmap F) ∪
      Set.range ((b₀.slide b₁ s).vmap F)) ?_ (Disjoint.union_left ?_ ?_)
    · rintro x hx
      obtain ⟨i, t, rfl⟩ := mem_image.1 hx
      induction i using Fin.addCases with
      | left i => exact .inl (by simp [IsSmoothFamily.member, tangentMap])
      | right i => exact .inr (by simp [IsSmoothFamily.member, tangentMap])
    · exact (hd (by norm_num [a₀, Subinterval.comp, upperHalf, lowerHalf])
        (by norm_num [c₁, Subinterval.comp, upperHalf, lowerHalf]) s).mono_right
        (image_slide_subset lowerHalf c₁ C s)
    · exact (hd (by norm_num [b₀, Subinterval.comp, upperHalf, lowerHalf])
        (by norm_num [b₁, c₁, Subinterval.comp, upperHalf, lowerHalf]) s).mono_right
        (image_slide_subset lowerHalf c₁ C s)
  let ΦA := fun (i : Fin A.numComponents) (p : ℝ × ℝ) =>
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ((a₀.slide upperHalf p.1).vmap F) (A.band i p.2)
  let ΦB := fun (i : Fin B.numComponents) (p : ℝ × ℝ) =>
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ((b₀.slide b₁ p.1).vmap F) (B.band i p.2)
  let ΦC := fun (i : Fin C.numComponents) (p : ℝ × ℝ) =>
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ((lowerHalf.slide c₁ p.1).vmap F) (C.band i p.2)
  have eA : ∀ s i t, (habc.member s).band (Fin.castAdd C.numComponents (Fin.castAdd
      B.numComponents i)) t = ΦA i (s, t) := fun s i t => by
    show Fin.append (Fin.append ΦA ΦB) ΦC _ (s, t) = _
    simp
  have eB : ∀ s i t, (habc.member s).band (Fin.castAdd C.numComponents (Fin.natAdd
      A.numComponents i)) t = ΦB i (s, t) := fun s i t => by
    show Fin.append (Fin.append ΦA ΦB) ΦC _ (s, t) = _
    simp
  have eC : ∀ s i t, (habc.member s).band (Fin.natAdd (A.numComponents + B.numComponents) i) t =
      ΦC i (s, t) := fun s i t => by
    show Fin.append (Fin.append ΦA ΦB) ΦC _ (s, t) = _
    simp
  have hup : ∀ v : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval), tangentMap (I.prod 𝓘(ℝ))
      (I.prod 𝓘(ℝ)) raise v = tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (upperHalf.vmap F) v :=
          fun v => by rw [raise_eq_vmap]
  have hlo : ∀ v : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval), tangentMap (I.prod 𝓘(ℝ))
      (I.prod 𝓘(ℝ)) lower v = tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (lowerHalf.vmap F) v :=
          fun v => by rw [lower_eq_vmap]
  refine Relation.EqvGen.trans _ (habc.member 0) _ (isIsotopic_of_band_eq (Equiv.refl _) ?_)
    (Relation.EqvGen.trans _ (habc.member 1) _ habc.isIsotopic (isIsotopic_of_band_eq
      (finCongr (Nat.add_assoc A.numComponents B.numComponents C.numComponents)) ?_))
  · refine Fin.addCases (m := A.numComponents + B.numComponents) (n := C.numComponents)
      (Fin.addCases (fun i => ?a) fun i => ?b) fun i => ?c
    case a =>
      funext t
      refine (eA 0 i t).trans (Eq.symm ((congrFun (stack_band_left (A.stack B) C
        (Fin.castAdd B.numComponents i)) t).trans
          ((congrArg _ (congrFun (stack_band_left A B i) t)).trans ?_)))
      simp [ΦA, hup, tangentMap_vmap_vmap, Subinterval.slide_of_nonpos, a₀]
    case b =>
      funext t
      refine (eB 0 i t).trans (Eq.symm ((congrFun (stack_band_left (A.stack B) C
        (Fin.natAdd A.numComponents i)) t).trans
          ((congrArg _ (congrFun (stack_band_right A B i) t)).trans ?_)))
      simp [ΦB, hup, hlo, tangentMap_vmap_vmap, Subinterval.slide_of_nonpos, b₀]
    case c =>
      funext t
      refine (eC 0 i t).trans (Eq.symm ((congrFun (stack_band_right (A.stack B) C i) t).trans ?_))
      simp [ΦC, hlo, Subinterval.slide_of_nonpos]
  · refine Fin.addCases (m := A.numComponents + B.numComponents) (n := C.numComponents)
      (Fin.addCases (fun i => ?a) fun i => ?b) fun i => ?c
    case a =>
      funext t
      refine Eq.trans ?_ (eA 1 i t).symm
      refine (congrFun (congrArg (A.stack (B.stack C)).band ?_) t).trans
        ((congrFun (stack_band_left A (B.stack C) i) t).trans ?_)
      · exact Fin.ext rfl
      · simp [ΦA, hup, Subinterval.slide_of_one_le]
    case b =>
      funext t
      refine Eq.trans ?_ (eB 1 i t).symm
      refine (congrFun (congrArg (A.stack (B.stack C)).band ?_) t).trans
        ((congrFun (stack_band_right A (B.stack C) (Fin.castAdd C.numComponents i)) t).trans
          ((congrArg _ (congrFun (stack_band_left B C i) t)).trans ?_))
      · exact Fin.ext rfl
      · simp [ΦB, hup, hlo, tangentMap_vmap_vmap, Subinterval.slide_of_one_le, b₁]
    case c =>
      funext t
      refine Eq.trans ?_ (eC 1 i t).symm
      refine (congrFun (congrArg (A.stack (B.stack C)).band ?_) t).trans
        ((congrFun (stack_band_right A (B.stack C) (Fin.natAdd B.numComponents i)) t).trans
          ((congrArg _ (congrFun (stack_band_right B C i) t)).trans ?_))
      · exact Fin.ext (Nat.add_assoc _ _ _)
      · simp [ΦC, hlo, tangentMap_vmap_vmap, Subinterval.slide_of_one_le, c₁]

end Canon.FramedLink
