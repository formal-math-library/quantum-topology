import Canon.Skein.Stated.MarkedSurfaceSum


noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

namespace EmbeddingEdgeMapWidening

abbrev Sq : Type := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

abbrev sqModel := (𝓡∂ 1).prod (𝓡∂ 1)

instance fact_finrank_sqModel :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

def lo : Icc (-1 : ℝ) 1 := ⟨-1, le_rfl, by norm_num⟩

theorem bottom_mem_boundary (x : Icc (-1 : ℝ) 1) : ((x, lo) : Sq) ∈ sqModel.boundary Sq := by
  rw [ModelWithCorners.boundary_prod]
  refine Or.inl ⟨trivial, ?_⟩
  rw [boundary_Icc]
  exact Or.inl rfl

def bottomEdge : C(I, Sq) :=
  ⟨fun t => (⟨2 * t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩, lo),
    (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const⟩

def bottomSquare : ArcMarkedSurface sqModel Sq where
  Edge := Unit
  edge _ := bottomEdge
  injective := by
    rintro ⟨⟨⟩, t⟩ ⟨⟨⟩, t'⟩ h
    have h1 := congrArg (fun p : Sq => (p.1 : ℝ)) h
    simp only [bottomEdge, ContinuousMap.coe_mk] at h1
    exact Prod.ext rfl (Subtype.ext (by linarith))
  edge_mem _ t := bottom_mem_boundary _
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

def warpReal (s x : ℝ) : ℝ := x + s * ((x ^ 3 - x) / 2)

theorem warpReal_mem {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    -1 ≤ warpReal s x ∧ warpReal s x ≤ 1 := by
  have e1 : warpReal s x + 1 = (1 - s) * (x + 1) + s * ((x + 1) * (x ^ 2 - x + 2)) / 2 := by
    unfold warpReal; ring
  have e2 : 1 - warpReal s x = (1 - s) * (1 - x) + s * ((1 - x) * (x ^ 2 + x + 2)) / 2 := by
    unfold warpReal; ring
  have q1 : 0 ≤ x ^ 2 - x + 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have q2 : 0 ≤ x ^ 2 + x + 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have p1 : 0 ≤ (1 - s) * (x + 1) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (1 - s) * (1 - x) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ s * ((x + 1) * (x ^ 2 - x + 2)) := mul_nonneg hs0 (mul_nonneg (by linarith) q1)
  have p4 : 0 ≤ s * ((1 - x) * (x ^ 2 + x + 2)) := mul_nonneg hs0 (mul_nonneg (by linarith) q2)
  constructor <;> linarith

theorem warpReal_strictMono {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : StrictMono (warpReal s) := by
  intro a b hab
  have e : warpReal s b - warpReal s a =
      (b - a) * ((1 - s / 2) + s * (a ^ 2 + a * b + b ^ 2) / 2) := by
    unfold warpReal; ring
  have hq : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have hp : 0 < (1 - s / 2) + s * (a ^ 2 + a * b + b ^ 2) / 2 := by
    have := mul_nonneg hs0 hq
    linarith
  have := mul_pos (sub_pos.2 hab) hp
  linarith

def warpIsotopy : C(I × Sq, Sq) :=
  ⟨fun q => (⟨warpReal q.1 q.2.1, (warpReal_mem q.1.2.1 q.1.2.2 q.2.1.2.1 q.2.1.2.2).1,
      (warpReal_mem q.1.2.1 q.1.2.2 q.2.1.2.1 q.2.1.2.2).2⟩, q.2.2),
    by unfold warpReal; fun_prop⟩

theorem warpIsotopy_injective (s : I) : Function.Injective (warpIsotopy.curry s) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h1 := congrArg (fun p : Sq => (p.1 : ℝ)) h
  have h2 := congrArg Prod.snd h
  simp only [warpIsotopy, ContinuousMap.curry_apply, ContinuousMap.coe_mk] at h1 h2
  exact Prod.ext (Subtype.ext ((warpReal_strictMono s.2.1 s.2.2).injective h1)) h2

theorem warpIsotopy_zero (p : Sq) : warpIsotopy (0, p) = p := by
  ext <;> simp [warpIsotopy, warpReal]

def warpEmbedding (o : ManifoldOrientation (sqModel.prod (𝓡∂ 1)) (Sq × Icc (-1 : ℝ) 1)) :
    bottomSquare.Embedding bottomSquare o o where
  toFun := warpIsotopy.curry 1
  isEmbedding := ((warpIsotopy.curry 1).continuous.isClosedEmbedding
    (warpIsotopy_injective 1)).isEmbedding
  orientation β hβ := by
    have hT := SkeinCube.isTameBall_of_mem_orientedCharts o hβ
    obtain ⟨T, hT, rfl⟩ := hT
    refine ⟨T.comp SkeinCube.halfBall, hβ,
      ⟨⟨fun q => (warpIsotopy (q.1, (T (SkeinCube.halfBall q.2)).1),
        (T (SkeinCube.halfBall q.2)).2), by fun_prop⟩, fun s =>
          ⟨((warpIsotopy.curry s).prodMap (ContinuousMap.id _)).comp T,
            ((((warpIsotopy.curry s).prodMap (ContinuousMap.id _)).continuous.isClosedEmbedding
              ((warpIsotopy_injective s).prodMap Function.injective_id)).isEmbedding.comp hT),
            rfl⟩, fun x => ?_, fun x => rfl⟩⟩
    show (warpIsotopy (0, (T (SkeinCube.halfBall x)).1), (T (SkeinCube.halfBall x)).2) = _
    rw [warpIsotopy_zero]
    rfl
  target _ := ()
  edge_map _ := ⟨fun t => ⟨(warpReal 1 (2 * t - 1) + 1) / 2,
      by linarith [(warpReal_mem zero_le_one le_rfl (by linarith [t.2.1] : (-1 : ℝ) ≤ 2 * t - 1)
        (by linarith [t.2.2] : 2 * (t : ℝ) - 1 ≤ 1)).1],
      by linarith [(warpReal_mem zero_le_one le_rfl (by linarith [t.2.1] : (-1 : ℝ) ≤ 2 * t - 1)
        (by linarith [t.2.2] : 2 * (t : ℝ) - 1 ≤ 1)).2]⟩,
    fun a b hab => by
      have h : (2 * (a : ℝ) - 1) < 2 * b - 1 := by
        have : (a : ℝ) < b := hab
        linarith
      have := warpReal_strictMono zero_le_one le_rfl h
      show (warpReal 1 (2 * a - 1) + 1) / 2 < (warpReal 1 (2 * b - 1) + 1) / 2
      linarith,
    fun t => by
      refine Prod.ext (Subtype.ext ?_) rfl
      show warpReal 1 (2 * t - 1) = 2 * ((warpReal 1 (2 * t - 1) + 1) / 2) - 1
      ring⟩
  lt _ _ := False
  lt_irrefl _ h := h
  lt_trans _ _ _ h := h.elim
  lt_total _ _ _ := Or.inl rfl
  target_eq_of_lt _ _ h := h.elim

def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

theorem warpEmbedding_edge_quarter
    (o : ManifoldOrientation (sqModel.prod (𝓡∂ 1)) (Sq × Icc (-1 : ℝ) 1)) :
    (warpEmbedding o).toFun (bottomSquare.edge () quarter) =
      bottomSquare.edge () ⟨11 / 32, by norm_num, by norm_num⟩ := by
  refine Prod.ext (Subtype.ext ?_) rfl
  show warpReal 1 (2 * (1 / 4) - 1) = 2 * (11 / 32) - 1
  norm_num [warpReal]

theorem warpEmbedding_not_affine
    (o : ManifoldOrientation (sqModel.prod (𝓡∂ 1)) (Sq × Icc (-1 : ℝ) 1)) :
    ¬ ∃ ψ : I → I, (∃ c d : ℝ, ∀ t, (ψ t : ℝ) = c + (d - c) * t) ∧
      ∀ t, (warpEmbedding o).toFun (bottomSquare.edge () t) =
        bottomSquare.edge ((warpEmbedding o).target ()) (ψ t) := by
  rintro ⟨ψ, ⟨c, d, hcd⟩, h⟩
  have key : ∀ t : I, warpReal 1 (2 * t - 1) = 2 * (ψ t : ℝ) - 1 := fun t =>
    congrArg (fun p : Sq => (p.1 : ℝ)) (h t)
  have k0 := key 0
  have k1 := key 1
  have kq := key quarter
  rw [hcd] at k0 k1 kq
  simp only [Icc.coe_zero, Icc.coe_one, quarter] at k0 k1 kq
  norm_num [warpReal] at k0 k1 kq
  linarith

theorem id_edge_affine (o : ManifoldOrientation (sqModel.prod (𝓡∂ 1)) (Sq × Icc (-1 : ℝ) 1)) :
    ∃ ψ : I → I, (∃ c d : ℝ, ∀ t, (ψ t : ℝ) = c + (d - c) * t) ∧
      ∀ t, (ArcMarkedSurface.Embedding.id bottomSquare o).toFun (bottomSquare.edge () t) =
        bottomSquare.edge ((ArcMarkedSurface.Embedding.id bottomSquare o).target ()) (ψ t) :=
  ⟨id, ⟨0, 1, fun t => by simp⟩, fun _ => rfl⟩

end EmbeddingEdgeMapWidening
