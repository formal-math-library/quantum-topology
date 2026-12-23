import Canon.Lemmas.FactorizationHomology.CompactPart
import Canon.Lemmas.FurtherTheory.OpenParts
import Canon.Published3.FactorizationHomology.FramedDiscs

/-!
# Tests of the framed discs in a framed manifold

Framed embeddings of `k` discs are tuples of framed discs with disjoint images. There are such
tuples in `ℝⁿ` for `n ≥ 1`, but no two discs fit in a point. The framed discs that lie in an open
subset are those of this subset.
-/

namespace Published3.FramedDiscsSanity

open CategoryTheory FactorizationHomology Simplicial Topology

variable {n k : ℕ} {M : FramedManifold n}

/-- The points of the disc are the vectors of length less than one. -/
theorem mem_support_openDisc_iff {y : Inf n} :
    y ∈ (openDisc n).support ↔ y.1 = 0 ∧ ‖WithLp.toLp 2 y.2‖ < 1 :=
  ((FramedManifold.lin 1).mem_support_restrict_iff _ y).trans
    (and_congr_left' FrGraph.mem_support_lin_iff)

/-- A framed disc in `M`. -/
abbrev Disc (M : FramedManifold n) : Type :=
  Emb1 (Sum.inr (openDisc n) : Piece n) (Sum.inr M)

/-- The framed embedding given by framed discs with disjoint images. -/
noncomputable def ofDiscs (e : Fin k → Disc M)
    (he : Pairwise fun i j => Disjoint (Set.range (e i).map) (Set.range (e j).map)) :
    FramedEmbeddings (discFamily.{0} n k) (FrFam.single (Sum.inr M)) :=
  ⟨⟨fun i => Sum.inr ⟨0, e i⟩, fun i i' j f f' hii' h h' => by
    obtain rfl : e i = f := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
    obtain rfl : e i' = f' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2
    exact he hii'⟩, fun _ => Option.some_ne_none _⟩

/-- Every framed embedding of `k` discs is given by framed discs with disjoint images. -/
theorem exists_eq_ofDiscs (f : FramedEmbeddings (discFamily.{0} n k) (FrFam.single (Sum.inr M))) :
    ∃ e he, f = ofDiscs e he := by
  have h (i : Fin k) : ∃ e : Disc M, f.1.1 i = Sum.inr ⟨0, e⟩ := by
    have hi := f.2 i
    change (f.1.1 i).index ≠ none at hi
    rcases hf : f.1.1 i with u | ⟨j, e⟩
    · rw [hf] at hi
      exact absurd rfl hi
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨e, rfl⟩
  choose e he using h
  exact ⟨e, fun i j hij => f.1.2 i j 0 _ _ hij (he i) (he j), Subtype.ext (Subtype.ext (funext he))⟩

/-- The space of framed embeddings of `k` discs has the topology of the tuples of framed discs. -/
theorem isHomeomorph_ofDiscs : IsHomeomorph fun e : {e : Fin k → Disc M //
    Pairwise fun i j => Disjoint (Set.range (e i).map) (Set.range (e j).map)} =>
      ofDiscs e.1 e.2 := by
  have h1 : IsEmbedding (Pi.map fun (i : Fin k) (c : Disc M) => (Sum.inr ⟨0, c⟩ :
      FrFam.Slot (Sum.inr (openDisc n)) (FrFam.single.{0} (Sum.inr M)))) :=
    IsEmbedding.piMap fun _ => IsEmbedding.inr.comp IsOpenEmbedding.sigmaMk.isEmbedding
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨IsEmbedding.of_comp ?_
    (continuous_subtype_val.comp continuous_subtype_val) (h1.comp IsEmbedding.subtypeVal), ?_⟩
  · exact continuous_induced_rng.2 (continuous_induced_rng.2
      (h1.continuous.comp continuous_subtype_val))
  · intro f
    obtain ⟨e, he, rfl⟩ := exists_eq_ofDiscs f
    exact ⟨⟨e, he⟩, rfl⟩

/-- The unit disc with the centre `b` in `ℝⁿ`. -/
noncomputable def discAt (b : Fin n → ℝ) : Disc (FramedManifold.lin (1 : GLn n)) :=
  (Emb1.translate b).comp (Emb1.incl _ _ (fun _ h => h.1)
    (FurtherTheory.OpenParts.isOpenEmbedding_whole _))

/-- For `n ≥ 1` any number of discs fit in `ℝⁿ`. -/
theorem nonempty_framedEmbeddings (n k : ℕ) : Nonempty (FramedEmbeddings
    (discFamily.{0} (n + 1) k) (FrFam.single (Sum.inr (FramedManifold.lin 1)))) := by
  refine ⟨ofDiscs (fun i => discAt (Pi.single 0 (2 * i))) fun i j hij => ?_⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h (p : (openDisc (n + 1)).support) : |p.1.2 0| < 1 :=
    (PiLp.norm_apply_le (WithLp.toLp 2 p.1.2) 0).trans_lt (mem_support_openDisc_iff.1 p.2).2
  have h1 : q.1.2 + Pi.single 0 (2 * j : ℝ) = p.1.2 + Pi.single 0 (2 * i : ℝ) :=
    congrArg (fun y : (FramedManifold.lin (1 : GLn (n + 1))).support => y.1.2) hq
  have h2 := congrFun h1 0
  simp only [Pi.add_apply, Pi.single_eq_same] at h2
  have h3 := abs_lt.1 (h p)
  have h4 := abs_lt.1 (h q)
  have h5 : (i : ℝ) < (j : ℕ) + 1 := by linarith
  have h6 : (j : ℝ) < (i : ℕ) + 1 := by linarith
  norm_cast at h5 h6
  exact hij (Fin.ext (by omega))

/-- Two discs do not fit in a point. -/
theorem isEmpty_framedEmbeddings (k : ℕ) : IsEmpty (FramedEmbeddings (discFamily.{0} 0 (k + 2))
    (FrFam.single (Sum.inr (FramedManifold.lin 1)))) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨e, he, -⟩ := exists_eq_ofDiscs f
  have h0 : (0 : Inf 0) ∈ (openDisc 0).support := mem_support_openDisc_iff.2 ⟨rfl, by
    rw [Subsingleton.elim (WithLp.toLp 2 _) 0, norm_zero]
    exact one_pos⟩
  refine Set.disjoint_left.1 (he zero_ne_one) ⟨⟨0, h0⟩, rfl⟩ ⟨⟨0, h0⟩, Subtype.ext ?_⟩
  exact Prod.ext ((FrGraph.mem_support_lin_iff.1 (Subtype.prop _)).trans
    (FrGraph.mem_support_lin_iff.1 (Subtype.prop _)).symm) (Subsingleton.elim _ _)

/-- The inclusion of an open part of `M`. -/
noncomputable def inclusion (M : FramedManifold n) {U : Set (Inf n)} (hU : IsOpen U) :
    Emb1 (Sum.inr (M.restrict U hU) : Piece n) (Sum.inr M) :=
  Emb1.incl _ _ (fun _ h => h.1) (FurtherTheory.OpenParts.isOpenEmbedding_whole hU)

/-- The inclusion of an open part of `M`, on framed embeddings of discs. -/
noncomputable def toWhole (M : FramedManifold n) (k : ℕ) {U : Set (Inf n)} (hU : IsOpen U) :
    C(FramedEmbeddings (discFamily.{0} n k) (FrFam.single (Sum.inr (M.restrict U hU))),
      FramedEmbeddings (discFamily.{0} n k) (FrFam.single (Sum.inr M))) :=
  (FramedEmbeddings.comp _ _ _).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _
    ⟨⟨fun _ => Sum.inr ⟨0, inclusion M hU⟩,
      fun _ _ _ _ _ h => absurd (Subsingleton.elim _ _) h⟩, fun _ => Option.some_ne_none _⟩))

/-- The framed discs in an open part of `M` have the topology of a subspace. -/
theorem isEmbedding_toWhole {U : Set (Inf n)} (hU : IsOpen U) : IsEmbedding (toWhole M k hU) := by
  have h0 : IsEmbedding fun e : Disc (M.restrict U hU) => (inclusion M hU).comp e := by
    let g (N : FramedManifold n) (e : Disc N) := (e.map, e.path)
    have hg (N : FramedManifold n) : IsEmbedding (g N) := IsEmbedding.subtypeVal
    have h : (g M ∘ fun e : Disc (M.restrict U hU) => (inclusion M hU).comp e) =
        Prod.map (ContinuousMap.comp (inclusion M hU).map) id ∘ g _ :=
      funext fun e => Prod.ext rfl (one_mul e.path)
    refine IsEmbedding.of_comp ((Emb1.continuous_comp _ _ _).comp
      (continuous_const.prodMk continuous_id)) (hg M).continuous ?_
    rw [h]
    exact ((ContinuousMap.isEmbedding_postcomp _ (inclusion M hU).isOpenEmbedding_map.1).prodMap
      .id).comp (hg _)
  have h1 : IsEmbedding (Pi.map fun (i : Fin k) (c : Disc (M.restrict U hU)) =>
      (Sum.inr ⟨0, (inclusion M hU).comp c⟩ :
        FrFam.Slot (Sum.inr (openDisc n)) (FrFam.single.{0} (Sum.inr M)))) :=
    IsEmbedding.piMap fun _ => IsEmbedding.inr.comp (IsOpenEmbedding.sigmaMk.isEmbedding.comp h0)
  let H := (isHomeomorph_ofDiscs (M := M.restrict U hU) (k := k)).homeomorph
  have h2 : IsEmbedding (toWhole M k hU ∘ H) := IsEmbedding.of_comp
    ((toWhole M k hU).continuous.comp H.continuous)
    (continuous_subtype_val.comp continuous_subtype_val) (h1.comp IsEmbedding.subtypeVal)
  have h3 := h2.comp H.symm.isEmbedding
  rwa [Function.comp_assoc, H.self_comp_symm, Function.comp_id] at h3

/-- The framed discs with images in an open subset are those of this subset. -/
theorem range_toWhole {U : Set (Inf n)} (hU : IsOpen U) : Set.range (toWhole M k hU) =
    {f | ∀ i j e, f.1.1 i = Sum.inr ⟨j, e⟩ → ∀ p, (e.map p).1 ∈ U} := by
  ext f
  constructor
  · rintro ⟨f, rfl⟩ i j e h p
    obtain ⟨d, hd, rfl⟩ := exists_eq_ofDiscs f
    obtain rfl : (inclusion M hU).comp (d i) = e := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
    exact ((M.mem_support_restrict_iff hU _).1 ((d i).map p).2).2
  · intro h
    obtain ⟨d, hd, rfl⟩ := exists_eq_ofDiscs f
    refine ⟨ofDiscs (fun i => (d i).corestrict hU (h i 0 (d i) rfl)) fun i j hij => ?_,
      Subtype.ext (Subtype.ext (funext fun i => ?_))⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact Set.disjoint_left.1 (hd hij) ⟨p, rfl⟩ ⟨q, Subtype.ext
        (congrArg (fun y : (M.restrict U hU).support => y.1) hq)⟩
    · exact congrArg (fun e : Disc M => (Sum.inr ⟨0, e⟩ :
        FrFam.Slot (Sum.inr (openDisc n)) (FrFam.single.{0} (Sum.inr M))))
          (Emb1.ext rfl (one_mul (d i).path))

/-- The part of the space of framed discs with images in an open subset is the space of framed discs
of this subset. -/
theorem range_eq_framedDiscsIn {U : Set (Inf n)} (hU : IsOpen U) :
    SSet.Subcomplex.range (TopCat.toSSet.map (TopCat.ofHom (toWhole M k hU))) =
      framedDiscsIn M k (Subtype.val ⁻¹' U) := by
  ext d s
  have h (f) : f ∈ Set.range (toWhole M k hU) ↔ _ := Set.ext_iff.1 (range_toWhole hU) f
  constructor
  · rintro ⟨s, rfl⟩ t
    exact (h _).1 ⟨TopCat.toSSetObjEquiv _ d s t, rfl⟩
  · intro hs
    choose c hc using fun t => (h _).2 (hs t)
    have hcont : Continuous c := (isEmbedding_toWhole hU).continuous_iff.2 (by
      rw [show toWhole M k hU ∘ c = TopCat.toSSetObjEquiv _ d s from funext hc]
      exact ContinuousMap.continuous _)
    refine ⟨(TopCat.toSSetObjEquiv _ d).symm ⟨c, hcont⟩, ?_⟩
    refine (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun t => ?_)
    exact hc t

/-- All framed discs lie in `M`. -/
theorem framedDiscsIn_univ : framedDiscsIn M k Set.univ = ⊤ := by
  ext d s
  exact ⟨fun _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

/-- A framed disc of positive dimension does not lie in a point. -/
theorem framedDiscsIn_singleton (M : FramedManifold (n + 1)) (k : ℕ) (y : M.support) :
    framedDiscsIn M (k + 1) {y} = ⊥ := by
  refine le_bot_iff.1 fun d s hs => ?_
  obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin (d.unop.len + 1))) := inferInstance
  obtain ⟨e, _, he⟩ := exists_eq_ofDiscs (TopCat.toSSetObjEquiv _ d s t)
  have h (p) : (e 0).map p = y := hs t 0 0 (e 0) (by rw [he]; rfl) p
  have h0 : (0 : Inf (n + 1)) ∈ (openDisc (n + 1)).support := mem_support_openDisc_iff.2 ⟨rfl, by
    change ‖WithLp.toLp 2 (0 : Fin (n + 1) → ℝ)‖ < 1
    rw [WithLp.toLp_zero, norm_zero]
    exact one_pos⟩
  have h1 : ((0, Pi.single 0 (1 / 2)) : Inf (n + 1)) ∈ (openDisc (n + 1)).support :=
    mem_support_openDisc_iff.2 ⟨rfl, by
      change ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 / 2 : ℝ)‖ < 1
      rw [PiLp.norm_single]
      norm_num⟩
  have h2 := (e 0).injective_map ((h ⟨_, h0⟩).trans (h ⟨_, h1⟩).symm)
  have h3 := congrFun (congrArg (fun y : (openDisc (n + 1)).support => y.1.2) h2) 0
  simp at h3

end Published3.FramedDiscsSanity
