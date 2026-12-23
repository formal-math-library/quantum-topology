import Canon.Published2.EmbeddingCategory.LittleDiscs
import Canon.Published2.EmbeddingCategory.Sanity
import Canon.Published2.LittleDiscs.Sanity

/-!
# Tests of the inclusion of the little discs in the embeddings of discs
-/

namespace Published2.EmbeddingCategorySanity

universe u

open CategoryTheory InfinityCat LittleDiscs Metric EmbeddingCategory Topology

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]
  {ρ : G →* (E ≃ₗᵢ[ℝ] E)} {l m n : FinPtd.{u}}

/-- The point `v` of a disc goes to the point `a (g v) + b`. -/
theorem ofLittleDiscs_apply (c : Operation E G (Fin m.card) (Fin n.card)) {i j x}
    (h : c.slot i = some (j, x)) (hi : (ofLittleDiscs ρ c).1 i = some j) (v : ball (0 : E) 1) :
    (((ofLittleDiscs ρ c).2 j).1 (⟨i, hi⟩, v)).1 = x.1.radius • ρ x.2 v + x.1.centre :=
  congrArg (fun y => y.2.1) (LittleDiscsSanity.embedding_apply ρ c h _ v)

/-- The inclusion respects the composition. -/
theorem ofLittleDiscs_comp [LocallyCompactSpace (ball (0 : E) 1)]
    (c' : Operation E G (Fin m.card) (Fin n.card)) (c : Operation E G (Fin l.card) (Fin m.card)) :
    ofLittleDiscs ρ (c'.comp ρ c) =
      comp (ofLittleDiscs ρ c, ofLittleDiscs (m := m) (n := n) ρ c') := by
  refine hom_ext (funext fun i => ?_) fun i k hf hg v => Subtype.ext ?_
  · show ((c.slot i).bind _).map Prod.fst = ((c.slot i).map Prod.fst).bind _
    rcases c.slot i with _ | x
    · rfl
    · exact Option.map_map _ _ _
  · obtain ⟨⟨_, z⟩, hz, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨x, hx, hz'⟩ := Option.bind_eq_some_iff.1 hz
    obtain ⟨y, hy, hyz⟩ := Option.map_eq_some_iff.1 hz'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyz
    have hi : (ofLittleDiscs ρ c).1 i = some x.1 := congrArg (Option.map Prod.fst) hx
    have hj : (ofLittleDiscs (m := m) (n := n) ρ c').1 x.1 = some y.1 :=
      congrArg (Option.map Prod.fst) hy
    rw [ofLittleDiscs_apply _ hz hf, comp_apply _ _ hi hj hg, ofLittleDiscs_apply _ hy hj,
      ofLittleDiscs_apply _ hx hi]
    simp [compDisc, moveCentre, Operad.LittleDisk.comp, smul_smul, add_assoc]

/-- The inclusion sends the operation of a bijection to the canonical morphism. -/
theorem ofLittleDiscs_ofEquiv (e : Fin m.card ≃ Fin n.card)
    (he : OperadicNerve.IsInert (m := m) (n := n) fun i => some (e i)) :
    ofLittleDiscs ρ (.ofEquiv e) = inert _ he := by
  refine hom_ext rfl fun i j hf hg v => Subtype.ext ?_
  obtain rfl : e i = j := Option.some.inj hf
  refine (ofLittleDiscs_apply _ rfl hf v).trans ?_
  show (1 : ℝ) • ρ 1 v.1 + 0 = v.1
  simp

/-- **Reflections.**  The frames can be all the isometries of the space. A unit disc that is turned
in its place by an isometry `φ`, for instance by a reflection, is sent to the embedding `φ`. -/
theorem ofLittleDiscs_turn (φ : E ≃ₗᵢ[ℝ] E) (c : Operation E (E ≃ₗᵢ[ℝ] E) (Fin 1) (Fin 1))
    (hc : c.slot 0 = some (0, ⟨1, 0, one_pos, by simp, fun _ => rfl⟩, φ))
    (h : (ofLittleDiscs (m := .of.{u} 1) (n := .of 1) (.id _) c).1 0 = some 0)
    (v : ball (0 : E) 1) :
    (((ofLittleDiscs (m := .of.{u} 1) (n := .of 1) (.id _) c).2 0).1 (⟨0, h⟩, v)).1 = φ v := by
  refine (ofLittleDiscs_apply _ hc h v).trans ?_
  show (1 : ℝ) • φ v + 0 = φ v
  simp

/-- Different operations are sent to different morphisms. -/
theorem ofLittleDiscs_injective (h : Function.Injective ρ) :
    Function.Injective (ofLittleDiscs (m := m) (n := n) ρ) := by
  intro c c' hc
  refine Operation.ext (funext fun i => ?_)
  have hi : (c.slot i).map Prod.fst = (c'.slot i).map Prod.fst := congrFun (congrArg Sigma.fst hc) i
  rcases hx : c.slot i with _ | ⟨j, x⟩
  · rw [hx] at hi
    exact (Option.map_eq_none_iff.1 hi.symm).symm
  · rw [hx] at hi
    obtain ⟨⟨_, y⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 hi.symm
    have hv (v : ball (0 : E) 1) :
        x.1.radius • ρ x.2 v + x.1.centre = y.1.radius • ρ y.2 v + y.1.centre :=
      (ofLittleDiscs_apply c hx (congrArg (Option.map Prod.fst) hx) v).symm.trans <|
        (congrArg Subtype.val (congr_apply hc _ (congrArg (Option.map Prod.fst) hy) v)).trans
          (ofLittleDiscs_apply c' hy _ v)
    have hb : x.1.centre = y.1.centre := by simpa using hv ⟨0, mem_ball_self one_pos⟩
    have hw (w) : x.1.radius • ρ x.2 w = y.1.radius • ρ y.2 w := by
      have ht : 0 < (‖w‖ + 1)⁻¹ := inv_pos.2 (by positivity)
      have := hv ⟨(‖w‖ + 1)⁻¹ • w, ?_⟩
      · rw [hb, add_left_inj, map_smul, map_smul, smul_comm _ (‖w‖ + 1)⁻¹,
          smul_comm _ (‖w‖ + 1)⁻¹] at this
        exact smul_right_injective _ ht.ne' this
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
        exact (inv_mul_lt_one₀ (by positivity)).2 (lt_add_one _)
    have ha : x.1.radius = y.1.radius := by
      cases subsingleton_or_nontrivial E with
      | inl h => rw [x.1.radius_eq_one h, y.1.radius_eq_one h]
      | inr h =>
        obtain ⟨w, hw0⟩ := exists_ne (0 : E)
        have := congrArg norm (hw w)
        rwa [norm_smul, norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
          Real.norm_of_nonneg x.1.radius_pos.le, Real.norm_of_nonneg y.1.radius_pos.le,
          mul_left_inj' (norm_ne_zero_iff.2 hw0)] at this
    have hg : x.2 = y.2 := h <| LinearIsometryEquiv.ext fun w =>
      smul_right_injective _ x.1.radius_pos.ne' ((hw w).trans (by rw [ha]))
    rw [hy]
    exact congrArg (fun z => some (_, z)) (Prod.ext (Operad.LittleDisk.ext ha hb) hg)

/-- The inclusion is continuous when the group of frames acts continuously. -/
theorem continuous_ofLittleDiscs [TopologicalSpace G] (h : Continuous fun p : G × E => ρ p.1 p.2) :
    Continuous (ofLittleDiscs (m := m) (n := n) ρ) := by
  refine continuous_iff_continuousAt.2 fun c₀ => ?_
  let f := ofLittleDiscs (m := m) (n := n) ρ
  let U : Set (Operation E G (Fin m.card) (Fin n.card)) := {c | (f c).1 = (f c₀).1}
  let φ (c : Operation E G (Fin m.card) (Fin n.card)) (i : Fin m.card) :
      Unit ⊕ Σ _ : Fin n.card, Operad.LittleDisk E × G :=
    (c.slot i).elim (Sum.inl ()) fun x => Sum.inr ⟨x.1, x.2⟩
  have hφ (i : Fin m.card) : Continuous fun c => φ c i :=
    (continuous_apply i).comp (continuous_induced_dom (f := φ))
  have hU : IsOpen U := by
    have : U = ⋂ i, (fun c => φ c i) ⁻¹'
        {x | Sum.elim (fun _ => none) (fun y => some y.1) x = (f c₀).1 i} := by
      ext c
      refine (funext_iff.trans (forall_congr' fun i => ?_)).trans Set.mem_iInter.symm
      show (c.slot i).map Prod.fst = _ ↔ Sum.elim _ _ ((c.slot i).elim _ _) = _
      cases c.slot i <;> rfl
    rw [this]
    refine isOpen_iInter_of_finite fun i => IsOpen.preimage (hφ i) ?_
    refine isOpen_sum_iff.2 ⟨isOpen_discrete _, isOpen_sigma_iff.2 fun j => ?_⟩
    exact isOpen_const (X := Operad.LittleDisk E × G) (p := some j = (f c₀).1 i)
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hU.mem_nhds rfl)
  refine continuous_of_fst (fun c => c.2) fun i j hi => ?_
  have hs (c : U) : (c.1.slot i).map Prod.fst = some j := (congrFun c.2 i).trans hi
  let D (c : U) := ((c.1.slot i).get (by simpa using Option.isSome_of_eq_some (hs c))).2
  have hD : Continuous D := by
    have he : IsEmbedding fun D : Operad.LittleDisk E × G =>
        (Sum.inr ⟨j, D⟩ : Unit ⊕ Σ _ : Fin n.card, _) := IsEmbedding.inr.comp .sigmaMk
    refine he.continuous_iff.2 (((hφ i).comp continuous_subtype_val).congr fun c => ?_)
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (hs c)
    simp [φ, D, hx]
  have hd : Continuous fun D : Operad.LittleDisk E => (D.radius, D.centre) := continuous_induced_dom
  have h1 : Continuous fun p : U × ball (0 : E) 1 => D p.1 := hD.comp continuous_fst
  have h2 := hd.comp (continuous_fst.comp h1)
  have h3 := h.comp ((continuous_snd.comp h1).prodMk (continuous_subtype_val.comp continuous_snd))
  exact (((continuous_fst.comp h2).smul h3).add (continuous_snd.comp h2)).subtype_mk _

end Published2.EmbeddingCategorySanity
