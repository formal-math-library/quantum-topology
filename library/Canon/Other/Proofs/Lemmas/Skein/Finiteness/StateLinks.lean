import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StatePieces
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PieceVariation

/-!
# The framed links of the drawings of a diagram

Directing each strand once, the straight pieces and the arcs of a diagram form a family of cyclic
pieces over the scale of the pillow, without double points. So a diagram drawn on either side of
the pillow gives a framed link, isotopic to the flat one.
-/

noncomputable section

open Set Real Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink (Space framed contMDiff_framed linearIndependent_framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o) {a : Γ.Edge → ℕ} {c ν r : ℝ}

/-- Straight pieces meet only if they are one piece or opposite ones. -/
theorem eq_or_otherEnd_of_strand_proj_eq (hc : Γ.IsNarrow c) (hν : |ν| ≤ 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (x y : Γ.StrandEnd a) {σ τ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : (Γ.strandPiece c ν r x σ).proj = (Γ.strandPiece c ν r y τ).proj) :
    x = y ∧ σ = τ ∨ y = Γ.otherEnd x := by
  obtain ⟨hp, -⟩ := Γ.strandPoint_spec hc hν hr x hσ
  obtain ⟨hq, -⟩ := Γ.strandPoint_spec hc hν hr y hτ
  have he : x.1.1 = y.1.1 := by
    by_contra hne
    exact (Γ.disjoint_tube _ _ hne).le_bot ⟨⟨_, hp, rfl⟩, _, hq, h.symm⟩
  have h' : Γ.strandPoint c ν r x σ = Γ.strandPoint c ν r y τ := by
    refine (Γ.isPositiveEmbedding_tube x.1.1).1.injective (h.trans ?_)
    rw [he]
    rfl
  obtain ⟨⟨e, s⟩, k⟩ := x
  obtain ⟨⟨e', s'⟩, k'⟩ := y
  dsimp only at he
  subst he
  have h1 := congrArg (fun p : Space => p 1) h'
  have h0 := congrArg (fun p : Space => p 0) h'
  simp [strandPoint, div_eq_div_iff Γ.width_pos.ne' Γ.width_pos.ne', Γ.width_pos.ne'] at h0 h1
  by_cases hs : s = s'
  · subst hs
    have hes : endSign s ≠ 0 := fun h => by simpa [h] using (endSign_sq s).2
    obtain rfl : k = k' :=
      (strandOffset_strictMono hc.pos s).injective (by simpa [hes] using h1)
    exact .inl ⟨rfl, slabProgress_spec.1.injective (by simpa [hes] using h0)⟩
  · refine .inr ?_
    obtain rfl : s' = !s := by cases s <;> cases s' <;> simp_all
    show _ = (⟨(e, !s), k.rev⟩ : Γ.StrandEnd a)
    congr 1
    refine (strandOffset_strictMono hc.pos (!s)).injective ?_
    rw [strandOffset_rev]
    cases s <;> simp [endSign] at h1 ⊢ <;> linarith

/-- Arcs meet only if they are one arc or reversed. -/
theorem eq_or_matchEnd_of_arc_proj_eq (hc : Γ.IsNarrow c) (hν : |ν| ≤ 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (D : Γ.Diagram a) (x y : Γ.StrandEnd a) {σ τ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : (Γ.arcPiece c ν r D (Γ.rowPlace x) σ).proj =
      (Γ.arcPiece c ν r D (Γ.rowPlace y) τ).proj) :
    x = y ∧ σ = τ ∨ y = Γ.matchEnd D x := by
  have key : ∀ p q : Σ v, Fin (∑ j, Γ.portSizes a v j),
      (Γ.arcPiece c ν r D p σ).proj = (Γ.arcPiece c ν r D q τ).proj →
      p = q ∧ σ = τ ∨ q = ⟨p.1, (D p.1).rowMap p.2⟩ := by
    rintro ⟨v, i⟩ ⟨v', k⟩ h
    have hn : ∀ (v : Γ.Vertex) (i j : Fin (∑ l, Γ.portSizes a v l)) {t : ℝ},
        t ∈ Icc (0 : ℝ) 1 → ‖pillowArc c ν r (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v j))
          (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) t‖ ≤ 3 := fun v i j t ht =>
      (Γ.pillowArc_row_spec hc hν hr v i j ht rfl rfl).2.2.2.2.2.2
    obtain rfl : v = v' := by
      by_contra hne
      exact (Γ.disjoint_ball _ _ hne).le_bot
        ⟨⟨_, mem_closedBall_zero_iff.2 (hn v i _ hσ), rfl⟩,
          _, mem_closedBall_zero_iff.2 (hn v' k _ hτ), h.symm⟩
    have hq := (Γ.isPositiveEmbedding_ball v).1.injective h
    obtain ⟨-, a0, a1, a2, -⟩ := Γ.pillowArc_row_spec hc hν hr v i ((D v).rowMap i) hσ rfl rfl
    obtain ⟨-, b0, b1, b2, -⟩ := Γ.pillowArc_row_spec hc hν hr v k ((D v).rowMap k) hτ rfl rfl
    have hsh : fanArc (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v ((D v).rowMap i)))
        (rowDepth i ((D v).rowMap i)) (rowGap (∑ l, Γ.portSizes a v l)) σ =
      fanArc (Γ.endLeg c (Γ.endAt v k)) (Γ.endLeg c (Γ.endAt v ((D v).rowMap k)))
        (rowDepth k ((D v).rowMap k)) (rowGap (∑ l, Γ.portSizes a v l)) τ := by
      ext l
      fin_cases l
      · exact a0.symm.trans ((congrArg (fun p : Space => p 0) hq).trans b0)
      · exact a1.symm.trans ((congrArg (fun p : Space => p 1) hq).trans b1)
      · exact a2.trans b2.symm
    have hk := Γ.isShadowAt_fanArc (c := c) v k ((D v).rowMap k) hτ.1 hτ.2
    rw [← hsh] at hk
    obtain ⟨hθ, hρ⟩ :=
      Γ.eq_of_isShadowAt hc (Γ.isShadowAt_fanArc v i ((D v).rowMap i) hσ.1 hσ.2) hk
    rcases eq_or_reversed_of_coord_eq (D v)
      (θ := fun l => legAngle (Γ.endLeg c (Γ.endAt v l)))
      (fun l m hlm => (Γ.legAngle_endAt hc v hlm).1) hσ hτ hθ hρ with ⟨rfl, hst⟩ | ⟨rfl, -⟩
    · exact .inl ⟨rfl, hst⟩
    · exact .inr rfl
  rcases key _ _ h with ⟨hxy, hst⟩ | hxy
  · exact .inl ⟨(Equiv.ofBijective _ (Γ.bijective_endAt a)).symm.injective hxy, hst⟩
  · refine .inr ?_
    rw [matchEnd, ← Γ.endAt_rowPlace y, hxy]

/-- The pieces of the drawings of a diagram over the scales of the pillow, each strand directed
once, are a family of pieces through exactly the framed points of the drawings. -/
theorem exists_pieceFamily (hc : Γ.IsNarrow c) (hν : |ν| = 1) {r : ℝ → ℝ}
    (hrs : ContDiff ℝ ∞ r) (hr : ∀ s, r s ∈ Icc (0 : ℝ) 1) (D : Γ.Diagram a) :
    ∃ (succ : Equiv.Perm (Γ.StrandEnd a)) (P : Γ.StrandEnd a → ℝ × ℝ → TangentBundle I M),
      IsPieceFamily succ P ∧
      (∀ s, ⋃ x, (fun τ => P x (s, τ)) '' Icc 0 1 = Γ.diagramSupport c ν (r s) D) ∧
      ∀ x, (∀ z, P x z = Γ.strandPiece c ν (r z.1) x z.2) ∨
        ∀ z, P x z = Γ.arcPiece c ν (r z.1) D (Γ.rowPlace x) z.2 := by
  classical
  have hν0 : ν ≠ 0 := fun h => by simp [h] at hν
  obtain ⟨S, hSa, hSb⟩ := InvolutionPair.exists_transversal (Γ.otherEnd_involutive (a := a))
    (Γ.matchEnd_involutive D) Γ.otherEnd_ne (Γ.matchEnd_ne D)
  set P : Γ.StrandEnd a → ℝ × ℝ → TangentBundle I M := fun x z =>
    if x ∈ S then Γ.strandPiece c ν (r z.1) x z.2
    else Γ.arcPiece c ν (r z.1) D (Γ.rowPlace x) z.2
  have hT : ∀ {x}, x ∈ S → P x = fun z => Γ.strandPiece c ν (r z.1) x z.2 := fun hx => by
    funext z; simp [P, hx]
  have hA : ∀ {x}, x ∉ S → P x = fun z => Γ.arcPiece c ν (r z.1) D (Γ.rowPlace x) z.2 :=
    fun hx => by
    funext z; simp [P, hx]
  let succ : Equiv.Perm (Γ.StrandEnd a) :=
    { toFun := fun x => if x ∈ S then Γ.otherEnd x else Γ.matchEnd D x
      invFun := fun x => if x ∈ S then Γ.matchEnd D x else Γ.otherEnd x
      left_inv := fun x => by
        by_cases hx : x ∈ S <;>
          simp [hx, hSa, hSb, Γ.otherEnd_involutive x, Γ.matchEnd_involutive D x]
      right_inv := fun x => by
        by_cases hx : x ∈ S <;>
          simp [hx, hSa, hSb, Γ.otherEnd_involutive x, Γ.matchEnd_involutive D x] }
  refine ⟨succ, P, ⟨fun x => ?_, fun x s τ hτ => ?_, fun x s τ hτ => ?_,
    fun s x y σ hσ τ hτ h => ?_⟩, fun s => subset_antisymm ?_ ?_, fun x => ?_⟩
  · -- smoothness
    by_cases hx : x ∈ S
    · rw [hT hx]
      have h : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
          (Γ.strandPoint c ν (r z.1) x z.2, (!₂[0, 1 / Γ.width, 0] : Space)) := by
        refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) contDiff_const
        fin_cases i <;> simp [strandPoint, pillowHeight, slabProgress] <;> fun_prop
      exact ((contMDiff_framed (Γ.isPositiveEmbedding_tube x.1.1).2.1).comp
        h.contMDiff).contMDiffOn
    · rw [hA hx]
      set v := (Γ.rowPlace x).1
      set i := (Γ.rowPlace x).2
      set j := (D v).rowMap i
      set P₀ := Γ.endLeg c (Γ.endAt v i)
      set Q₀ := Γ.endLeg c (Γ.endAt v j)
      have hD := isArcInterval_row i j
      have hin : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ Ioo (-(1 / 3) : ℝ) (4 / 3))
          (Ioo (-(1 / 2) : ℝ) (3 / 2)) := fun z hz =>
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have hP := contDiffOn_pillowArc (c := c) (ν := ν) (r := 0) (P := P₀) (Q := Q₀) hD hc.pos
        (Γ.endLeg_spec hc _).1 (Γ.endLeg_spec hc _).1
      have hP1 := contDiffOn_pillowArc (c := c) (ν := ν) (r := 1) (P := P₀) (Q := Q₀) hD hc.pos
        (Γ.endLeg_spec hc _).1 (Γ.endLeg_spec hc _).1
      have hs : ∀ {G : ℝ → Space}, ContDiffOn ℝ ∞ G (Ioo (-(1 / 2)) (3 / 2)) →
          ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => G z.2) (univ ×ˢ Ioo (-(1 / 3)) (4 / 3)) :=
        fun hG => hG.comp contDiff_snd.contDiffOn hin
      have h : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ =>
          (pillowArc c ν 0 P₀ Q₀ (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) z.2 +
            r z.1 • (pillowArc c ν 1 P₀ Q₀ (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) z.2 -
              pillowArc c ν 0 P₀ Q₀ (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) z.2),
            pillowArcFraming ν P₀ Q₀ (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) z.2))
          (univ ×ˢ Ioo (-(1 / 3)) (4 / 3)) :=
        ((hs hP.1).add (((hrs.comp contDiff_fst).contDiffOn).smul
          ((hs hP1.1).sub (hs hP.1)))).prodMk (hs hP.2)
      refine ((contMDiff_framed (Γ.isPositiveEmbedding_ball v).2.1).comp_contMDiffOn
        h.contMDiffOn).congr fun z _ => ?_
      refine congrArg (fun p => framed I (Γ.ball v) (p, _)) ?_
      simp only [pillowArc, pillowHeight]
      module
  · -- joins
    by_cases hx : x ∈ S
    · have hy : Γ.otherEnd x ∉ S := fun hy => (hSa x).1 hy hx
      rw [show succ x = Γ.otherEnd x from if_pos hx, hT hx, hA hy]
      exact Γ.strandPiece_join hc hν.le (hr s) D x hτ
    · have hy : Γ.matchEnd D x ∈ S := (hSb x).2 hx
      rw [show succ x = Γ.matchEnd D x from if_neg hx, hA hx, hT hy]
      obtain ⟨τ0, τ1⟩ := abs_lt.1 hτ
      have h2 := Γ.arcPiece_reverse c ν (r s) D x (t := 1 + τ) (by linarith) (by linarith)
      have h3 := Γ.strandPiece_join hc hν.le (hr s) D (Γ.otherEnd (Γ.matchEnd D x)) (τ := -τ)
        (by rwa [abs_neg])
      rw [Γ.otherEnd_involutive] at h3
      have h4 := Γ.strandPiece_reverse c ν (r s) (Γ.matchEnd D x) τ
      rw [show (1 : ℝ) - (1 + τ) = -τ by ring] at h2
      beta_reduce
      rw [← h2, ← h3, show (1 : ℝ) + -τ = 1 - τ by ring, h4]
  · -- independence
    by_cases hx : x ∈ S
    · rw [hT hx]
      have hd : HasDerivAt (fun u => Γ.strandPoint c ν (r s) x u)
          (deriv (fun u => Γ.strandPoint c ν (r s) x u) τ) τ := by
        refine (DifferentiableAt.hasDerivAt ?_)
        refine (differentiableAt_euclidean.2 fun i => ?_)
        fin_cases i <;> simp [strandPoint, slabProgress]
        all_goals fun_prop
      refine linearIndependent_framed (Γ.isPositiveEmbedding_tube x.1.1).2.1
        (fun p => ((Γ.isPositiveEmbedding_tube x.1.1).bijective_mfderiv p).1) hd ?_
      refine linearIndependent_of_functional
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap ?_ (by simp) fun h => ?_
      · have hd0 : HasDerivAt (fun u => Γ.strandPoint c ν (r s) x u 0)
            (deriv (fun u => Γ.strandPoint c ν (r s) x u) τ 0) τ :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ hd
        have hst : HasDerivAt smoothTransition (deriv smoothTransition (3 * τ - 1)) (3 * τ - 1) :=
          ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
        have hp : HasDerivAt slabProgress
            (1 / 2 + 5 / 2 * (deriv smoothTransition (3 * τ - 1) * (3 * 1))) τ :=
          (((hasDerivAt_id' τ).div_const 2).const_add _).add
            ((hst.comp τ (((hasDerivAt_id' τ).const_mul 3).sub_const 1)).const_mul _)
        have e : HasDerivAt (fun u => Γ.strandPoint c ν (r s) x u 0)
            (-(endSign x.1.2 *
              (1 / 2 + 5 / 2 * (deriv smoothTransition (3 * τ - 1) * (3 * 1))))) τ := by
          simpa [strandPoint] using (hp.const_mul (endSign x.1.2)).fun_neg
        show deriv (fun u => Γ.strandPoint c ν (r s) x u) τ 0 ≠ 0
        rw [hd0.unique e, neg_ne_zero]
        refine mul_ne_zero (fun h => by simpa [h] using (endSign_sq x.1.2).2) (ne_of_gt ?_)
        linarith [smoothTransition.monotone.deriv_nonneg (x := 3 * τ - 1)]
      · simpa [Γ.width_pos.ne'] using congrArg (fun p : Space => p 1) h
    · rw [hA hx]
      set v := (Γ.rowPlace x).1
      set i := (Γ.rowPlace x).2
      set j := (D v).rowMap i
      have hD := isArcInterval_row i j
      have hij : i ≠ j := ((D v).rowMap_ne i).symm
      have hne : legAngle (Γ.endLeg c (Γ.endAt v i)) ≠ legAngle (Γ.endLeg c (Γ.endAt v j)) := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact (Γ.legAngle_endAt hc v h).1.ne
        · exact (Γ.legAngle_endAt hc v h).1.ne'
      have hd : HasDerivAt (pillowArc c ν (r s) (Γ.endLeg c (Γ.endAt v i))
          (Γ.endLeg c (Γ.endAt v j)) (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l))) _ τ :=
        (((contDiffOn_pillowArc hD hc.pos (Γ.endLeg_spec hc _).1
          (Γ.endLeg_spec hc _).1).1.contDiffAt (Ioo_mem_nhds (by linarith [hτ.1])
            (by linarith [hτ.2]))).differentiableAt (by simp)).hasDerivAt
      exact linearIndependent_framed (Γ.isPositiveEmbedding_ball v).2.1
        (fun p => ((Γ.isPositiveEmbedding_ball v).bijective_mfderiv p).1) hd
        (linearIndependent_pillowArc hD hc.pos (Γ.endLeg_spec hc _).1 (Γ.endLeg_spec hc _).1
          (Γ.endLeg_spec hc _).2.1 (Γ.endLeg_spec hc _).2.1 hν0 hne (by linarith [hτ.1])
          (by linarith [hτ.2]))
  · -- no double points
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · rw [hT hx, hT hy] at h
      exact (Γ.eq_or_otherEnd_of_strand_proj_eq hc hν.le (hr s) x y (Ico_subset_Icc_self hσ)
        (Ico_subset_Icc_self hτ) h).resolve_right fun e => (hSa x).1 (e ▸ hy) hx
    · rw [hT hx, hA hy] at h
      exact absurd (Γ.eq_of_strand_proj_eq_arc hc hν.le (hr s) D x y hσ hτ h ▸ hx) hy
    · rw [hA hx, hT hy] at h
      exact absurd (Γ.eq_of_strand_proj_eq_arc hc hν.le (hr s) D y x hτ hσ h.symm ▸ hy) hx
    · rw [hA hx, hA hy] at h
      exact (Γ.eq_or_matchEnd_of_arc_proj_eq hc hν.le (hr s) D x y (Ico_subset_Icc_self hσ)
        (Ico_subset_Icc_self hτ) h).resolve_right fun e => hy (e ▸ (hSb x).2 hx)
  · refine iUnion_subset fun x => ?_
    by_cases hx : x ∈ S
    · rw [hT hx]; exact fun q hq => .inl (mem_iUnion.2 ⟨x, hq⟩)
    · rw [hA hx]
      exact (subset_iUnion (fun p => Γ.arcPiece c ν (r s) D p '' Icc 0 1) _).trans
        subset_union_right
  · have hrev : ∀ {f g : ℝ → TangentBundle I M}, (∀ t ∈ Icc (0 : ℝ) 1, g (1 - t) = f t) →
        f '' Icc 0 1 ⊆ g '' Icc 0 1 := by
      rintro f g h _ ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, h t ht⟩
    refine union_subset (iUnion_subset fun x => ?_) (iUnion_subset fun p => ?_)
    · by_cases hx : x ∈ S
      · refine subset_trans ?_ (subset_iUnion _ x)
        rw [hT hx]
      · refine subset_trans ?_ (subset_iUnion _ (Γ.otherEnd x))
        rw [hT ((hSa x).2 hx)]
        exact hrev fun t _ => Γ.strandPiece_reverse c ν (r s) x t
    · obtain ⟨x, rfl⟩ : ∃ x, Γ.rowPlace x = p := ⟨_, Γ.rowPlace_endAt p.1 p.2⟩
      by_cases hx : x ∈ S
      · refine subset_trans ?_ (subset_iUnion _ (Γ.matchEnd D x))
        rw [hA fun hm => (hSb x).1 hm hx]
        exact hrev fun t ht => Γ.arcPiece_reverse c ν (r s) D x (by linarith [ht.1])
          (by linarith [ht.2])
      · refine subset_trans ?_ (subset_iUnion _ x)
        rw [hA hx]
  · by_cases hx : x ∈ S
    · exact .inl fun z => congrFun (hT hx) z
    · exact .inr fun z => congrFun (hA hx) z

end GraphModel

end Canon.Skein
