/-
The slabs of the cup and of the cap in the picture of the S-move.
-/
import Canon.Lemmas.RibbonGraph.MovingHomotopy
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Levels

/-!
# The slabs of the cup and of the cap

On the heights `[1/8, 1/4]` and `[1/2, 3/4]` the picture has two upright ribbons in the left half
of the square, one in the right quarter and a piece with one coupon in the quarter between.  The
diagram of such a slab has the value of the level of the cup, resp. of the cap.

## Main results

* `BordismPresentation.ModularFunctor.exists_centredRow`, `map_ptObj_of_range`: centred rows.
* `BordismPresentation.ModularFunctor.exists_uprightPart`: ribbons in the plane running up.
* `BordismPresentation.ModularFunctor.exists_cupSlab`, `exists_capSlab`: the two slabs.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter TensorCat
open LatticeConjectures.Skein
open LatticeConjectures.Skein.LabelledLanes (rowComparison)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u}

/-- The affine maps of space that squeeze the second coordinate. -/
def sideMap (a b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, a + b * p.2.1, p.2.2)

theorem differentiable_sideMap (a b : ℝ) : Differentiable ℝ (sideMap a b) :=
  differentiable_fst.prodMk ((differentiable_snd.fst.const_mul b).const_add a |>.prodMk
    differentiable_snd.snd)

/-- A boundary whose points are framed towards the viewer on the middle line is centred. -/
theorem isCentred_of_range {n : ℕ} {A : Boundary C} {y : Fin n → ℝ} {col : Fin n → C}
    (h : A.pts = range fun i => ((1 / 2, y i), ((1 : ℝ), (0 : ℝ)), col i, true)) :
    A.IsCentred := fun a ha => by
  rw [h] at ha
  obtain ⟨i, rfl⟩ := ha
  exact ⟨rfl, rfl⟩

/-- There is a centred row at given increasing places. -/
theorem exists_centredRow {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1)
    (hinj : Function.Injective y) (col : Fin n → C) : ∃ A : Boundary C, A.IsCentred ∧
      A.pts = range fun i => ((1 / 2, y i), ((1 : ℝ), (0 : ℝ)), col i, true) := by
  let A : Boundary C :=
    { pts := range fun i => ((1 / 2, y i), ((1 : ℝ), (0 : ℝ)), col i, true)
      finite := finite_range _
      mem_openSquare := by
        rintro _ ⟨i, rfl⟩
        exact ⟨by norm_num, hy i⟩
      framing_ne_zero := by
        rintro _ ⟨i, rfl⟩ h
        exact one_ne_zero (congrArg Prod.fst h)
      position_injective := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
        rw [hinj (congrArg Prod.snd h)] }
  exact ⟨A, isCentred_of_range rfl, rfl⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A graph over the heights moved to a side. -/
theorem curveFigureOn_map_sideMap (a b : ℝ) {I : Set ℝ} {z : ℝ → ℝ}
    (hz : ∀ t ∈ I, DifferentiableAt ℝ z t) {ν : ℝ → ℝ × ℝ} {y : ℝ → ℝ} {μ : ℝ → ℝ × ℝ}
    (hy : ∀ t, a + b * z t = y t) (hμ : ∀ t, (ν t).1 = (μ t).1 ∧ b * (ν t).2 = (μ t).2)
    (σ : ℝ) (X : C) :
    (curveFigureOn I (fun t => ((1 / 2 : ℝ), z t, t)) (fun t => ((ν t).1, (ν t).2, 0)) σ X).map
        (sideMap a b) =
      curveFigureOn I (fun t => ((1 / 2 : ℝ), y t, t))
        (fun t => ((μ t).1, (μ t).2, 0)) σ X := by
  have hd : ∀ p v, fderiv ℝ (sideMap a b) p v = (v.1, b * v.2.1, v.2.2) := fun p v => by
    have h : HasFDerivAt (sideMap a b)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
      (hasFDerivAt_fst).prodMk ((((hasFDerivAt_fst).comp p hasFDerivAt_snd).const_mul b
        |>.const_add a).prodMk ((hasFDerivAt_snd).comp p hasFDerivAt_snd))
    rw [h.fderiv]
    rfl
  have hγ : ∀ t ∈ I, DifferentiableAt ℝ (fun t => ((1 / 2 : ℝ), z t, t)) t := fun t ht =>
    (differentiableAt_const _).prodMk ((hz t ht).prodMk differentiableAt_id)
  rw [curveFigureOn_map_of_differentiableAt (fun t _ => differentiable_sideMap a b _) hγ]
  simp only [hd, ← hy, ← fun t => (hμ t).1, ← fun t => (hμ t).2]
  rfl

/-- The colours of a row at increasing places. -/
theorem map_ptObj_of_range {n : ℕ} {A : Boundary C} {y : Fin n → ℝ} {col : Fin n → C}
    (hy : StrictMono y)
    (h : A.pts = range fun i => ((1 / 2, y i), ((1 : ℝ), (0 : ℝ)), col i, true)) :
    A.pointList.map Boundary.ptObj = List.ofFn col := by
  rw [← Boundary.eq_pointList A (l := List.ofFn fun i =>
      ((1 / 2, y i), ((1 : ℝ), (0 : ℝ)), col i, true))]
  · rw [List.map_ofFn]
    rfl
  · rw [List.pairwise_ofFn]
    exact fun i j hij => Or.inl (hy hij)
  · simp [h, List.mem_ofFn]

/-- The figure of a juxtaposition of three, moved to other heights. -/
theorem figure_tensor_tensor {A B A' B' M N : Boundary C} {F : Diagram A B} {K : Diagram M N}
    {G : Diagram A' B'} {J : Diagram (M.tensor A') (N.tensor B')}
    {H : Diagram (A.tensor (M.tensor A')) (B.tensor (N.tensor B'))} (hJ : K.IsTensor G J)
    (hH : F.IsTensor J H) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    H.figure.map (heightMap c) = (F.figure.map (heightMap c)).map (sideMap 0 (1 / 2)) ⊔
      ((K.figure.map (heightMap c)).map (sideMap (1 / 2) (1 / 4)) ⊔
        (G.figure.map (heightMap c)).map (sideMap (3 / 4) (1 / 4))) := by
  have hl : Block.tube (fun _ => Block.lHalf) = sideMap 0 (1 / 2) := by
    funext p
    simp [Block.tube, Block.lHalf, Block.app_rect, sideMap]
  have hr : Block.tube (fun _ => Block.rHalf) = sideMap (1 / 2) (1 / 2) := by
    funext p
    simp [Block.tube, Block.rHalf, Block.app_rect, sideMap]
  have h₁ : heightMap c ∘ sideMap 0 (1 / 2) = sideMap 0 (1 / 2) ∘ heightMap c := rfl
  have h₂ : heightMap c ∘ sideMap (1 / 2) (1 / 2) ∘ sideMap 0 (1 / 2) =
      sideMap (1 / 2) (1 / 4) ∘ heightMap c := by
    funext p
    simp [heightMap, sideMap]
    ring
  have h₃ : heightMap c ∘ sideMap (1 / 2) (1 / 2) ∘ sideMap (1 / 2) (1 / 2) =
      sideMap (3 / 4) (1 / 4) ∘ heightMap c := by
    funext p
    simp [heightMap, sideMap]
    ring
  have hm : Differentiable ℝ (heightMap c) := (contDiff_heightMap hc).differentiable (by simp)
  have hs := differentiable_sideMap
  rw [hH, hJ, hl, hr]
  simp only [Figure.map_sup, Figure.map_map (hs _ _) hm, Figure.map_map hm (hs _ _),
    Figure.map_map (hs _ _) (hs _ _), Figure.map_map ((hs _ _).comp (hs _ _)) hm,
    h₁, h₂, h₃]

/-- **Ribbons in the plane that run up** keeping their order make an upright diagram. -/
theorem exists_uprightPart {n : ℕ} {l₀ l₁ η : ℝ} (hl : l₀ < l₁) (hη : 0 < η)
    (hη' : 2 * η < l₁ - l₀) (z : Fin n → ℝ → ℝ) (μ : Fin n → ℝ → ℝ × ℝ) (col : Fin n → C)
    (hz : ∀ i, ContDiffOn ℝ ∞ (z i) (Ioo (l₀ - η) (l₁ + η)))
    (hμ : ∀ i, ContDiffOn ℝ ∞ (μ i) (Ioo (l₀ - η) (l₁ + η)))
    (hmem : ∀ i, ∀ t ∈ Icc l₀ l₁, z i t ∈ Ioo (0 : ℝ) 1)
    (hinj : ∀ t ∈ Icc l₀ l₁, Function.Injective fun i => z i t)
    (hfront : ∀ i, ∀ t ∈ Icc l₀ l₁, 0 < (μ i t).1)
    (hlow : ∀ i, ∀ t ∈ Ioo (l₀ - η) (l₀ + η), z i t = z i l₀ ∧ μ i t = μ i l₀)
    (hhigh : ∀ i, ∀ t ∈ Ioo (l₁ - η) (l₁ + η), z i t = z i l₁ ∧ μ i t = μ i l₁)
    (hend : ∀ i, μ i l₀ = (1, 0) ∧ μ i l₁ = (1, 0)) {A B : Boundary C}
    (hA : A.pts = range fun i => ((1 / 2, z i l₀), ((1 : ℝ), (0 : ℝ)), col i, true))
    (hB : B.pts = range fun i => ((1 / 2, z i l₁), ((1 : ℝ), (0 : ℝ)), col i, true)) :
    ∃ F : Diagram A B, F.graph.coupons = 0 ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (F.strand r s).1 = 1 / 2 ∧ 0 < (F.framing r s).1 ∧
        (deriv (F.strand r) s).2.2 ≠ 0) ∧
      F.figure.map (heightMap fun t => l₀ + (l₁ - l₀) * t) = ⨆ i, curveFigureOn (Icc l₀ l₁)
        (fun t => ((1 / 2 : ℝ), z i t, t)) (fun t => ((μ i t).1, (μ i t).2, 0)) 1 (col i) := by
  obtain ⟨W, hcol, hdir, hat, -, hfig⟩ := exists_movingPoints_between hl hη hη'
    (fun i t => ((1 / 2 : ℝ), z i t)) μ col (fun _ => true)
    (fun i => contDiffOn_const.prodMk (hz i)) hμ (fun i t ht => ⟨by norm_num, hmem i t ht⟩)
    (fun i t ht h => (hfront i t ht).ne' (congrArg Prod.fst h))
    (fun i j t ht h => hinj t ht (congrArg Prod.snd h))
    (fun i t ht => ⟨by rw [(hlow i t ht).1], (hlow i t ht).2⟩)
    (fun i t ht => ⟨by rw [(hhigh i t ht).1], (hhigh i t ht).2⟩)
  have h0 : ∀ i, W.pos i 0 = (1 / 2, z i l₀) ∧ W.frame i 0 = (1, 0) := fun i => by
    have h := hat i 0 (by norm_num)
    simp only [mul_zero, add_zero] at h
    exact ⟨h.1, h.2.trans (hend i).1⟩
  have h1 : ∀ i, W.pos i 1 = (1 / 2, z i l₁) ∧ W.frame i 1 = (1, 0) := fun i => by
    have h := hat i 1 (by norm_num)
    simp only [mul_one, add_sub_cancel] at h
    exact ⟨h.1, h.2.trans (hend i).2⟩
  obtain rfl : A = W.boundary 0 := Boundary.eq_of_pts_eq (hA.trans (congrArg range (funext fun i =>
    by rw [(h0 i).1, (h0 i).2, hcol, hdir])))
  obtain rfl : B = W.boundary 1 := Boundary.eq_of_pts_eq (hB.trans (congrArg range (funext fun i =>
    by rw [(h1 i).1, (h1 i).2, hcol, hdir])))
  refine ⟨W.diagram, rfl, fun r s hs => ⟨?_, ?_, ?_⟩, ?_⟩
  · show (W.pos r s).1 = _
    rw [(hat r s hs).1]
  · show 0 < (W.frame r s).1
    rw [(hat r s hs).2]
    exact hfront r _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  · show (deriv (W.curve r) s).2.2 ≠ 0
    have hd : HasDerivAt (W.curve r) ((deriv (W.pos r) s).1, (deriv (W.pos r) s).2, 1) s := by
      have h := ((W.pos_contDiff r).differentiable (by simp) s).hasDerivAt
      exact h.fst.prodMk (h.snd.prodMk (hasDerivAt_id s))
    rw [hd.deriv]
    exact one_ne_zero
  · rw [W.figure_diagram, hfig]
    simp [outward]

/-- The split of a slab: two upright ribbons in the left half, one in the right quarter and a
piece in between. -/
theorem exists_splitSlab {l₀ l₁ η : ℝ} (hl : l₀ < l₁) (hη : 0 < η) (hη' : 2 * η < l₁ - l₀)
    (y : Fin 3 → ℝ → ℝ) (ν : Fin 3 → ℝ → ℝ × ℝ) (col : Fin 3 → C)
    (hy : ∀ i, ContDiffOn ℝ ∞ (y i) (Ioo (l₀ - η) (l₁ + η)))
    (hν : ∀ i, ContDiffOn ℝ ∞ (ν i) (Ioo (l₀ - η) (l₁ + η)))
    (hplace : ∀ t ∈ Icc l₀ l₁, 0 < y 0 t ∧ y 0 t < y 1 t ∧ y 1 t < 1 / 2 ∧ 3 / 4 < y 2 t ∧
      y 2 t < 1)
    (hfront : ∀ i, ∀ t ∈ Icc l₀ l₁, 0 < (ν i t).1)
    (hlow : ∀ i, ∀ t ∈ Ioo (l₀ - η) (l₀ + η), y i t = y i l₀ ∧ ν i t = ν i l₀)
    (hhigh : ∀ i, ∀ t ∈ Ioo (l₁ - η) (l₁ + η), y i t = y i l₁ ∧ ν i t = ν i l₁)
    (hend : ∀ i, ν i l₀ = (1, 0) ∧ ν i l₁ = (1, 0)) {M N : Boundary C} (K : Diagram M N) :
    ∃ (P P' Q Q' : Boundary C) (_ : P.IsCentred) (_ : P'.IsCentred) (_ : Q.IsCentred)
      (_ : Q'.IsCentred),
      (P.pointList.map Boundary.ptObj = [col 0, col 1] ∧
        P'.pointList.map Boundary.ptObj = [col 0, col 1] ∧
        Q.pointList.map Boundary.ptObj = [col 2] ∧ Q'.pointList.map Boundary.ptObj = [col 2]) ∧
      (∀ top : Bool,
        (bif top then P'.tensor (N.tensor Q') else P.tensor (M.tensor Q)).pts =
          (range fun i : Fin 3 => ((1 / 2, y i (bif top then l₁ else l₀)),
            ((1 : ℝ), (0 : ℝ)), col i, true)) ∪
          (fun a => ((a.1.1, 1 / 2 + a.1.2 / 4), (a.2.1.1, a.2.1.2 / 4), a.2.2)) ''
            (bif top then N else M).pts) ∧
      ∃ (F : Diagram P P') (G : Diagram Q Q') (J : Diagram (M.tensor Q) (N.tensor Q'))
        (H : Diagram (P.tensor (M.tensor Q)) (P'.tensor (N.tensor Q'))),
        F.graph.coupons = 0 ∧
        (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (F.strand r s).1 = 1 / 2 ∧ 0 < (F.framing r s).1 ∧
          (deriv (F.strand r) s).2.2 ≠ 0) ∧
        G.graph.coupons = 0 ∧
        (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (G.strand r s).1 = 1 / 2 ∧ 0 < (G.framing r s).1 ∧
          (deriv (G.strand r) s).2.2 ≠ 0) ∧
        K.IsTensor G J ∧ F.IsTensor J H ∧
        H.figure.map (heightMap fun t => l₀ + (l₁ - l₀) * t) =
          (⨆ i, curveFigureOn (Icc l₀ l₁) (fun t => ((1 / 2 : ℝ), y i t, t))
            (fun t => ((ν i t).1, (ν i t).2, 0)) 1 (col i)) ⊔
          (K.figure.map (heightMap fun t => l₀ + (l₁ - l₀) * t)).map
            (sideMap (1 / 2) (1 / 4)) := by
  -- the two halves in their own coordinates
  let zP : Fin 2 → ℝ → ℝ := fun i t => 2 * y (Fin.castSucc i) t
  let μP : Fin 2 → ℝ → ℝ × ℝ := fun i t => ((ν (Fin.castSucc i) t).1, 2 * (ν (Fin.castSucc i) t).2)
  let zQ : Fin 1 → ℝ → ℝ := fun _ t => 4 * y 2 t - 3
  let μQ : Fin 1 → ℝ → ℝ × ℝ := fun _ t => ((ν 2 t).1, 4 * (ν 2 t).2)
  let cP : Fin 2 → C := fun i => col (Fin.castSucc i)
  let cQ : Fin 1 → C := fun _ => col 2
  have hmemP : ∀ i, ∀ t ∈ Icc l₀ l₁, zP i t ∈ Ioo (0 : ℝ) 1 := fun i t ht => by
    obtain ⟨h₁, h₂, h₃, -, -⟩ := hplace t ht
    fin_cases i <;> simp [zP] <;> constructor <;> linarith
  have hmonoP : ∀ t ∈ Icc l₀ l₁, StrictMono fun i => zP i t := fun t ht => by
    obtain ⟨h₁, h₂, -, -, -⟩ := hplace t ht
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp [zP]
    linarith
  have hmemQ : ∀ i, ∀ t ∈ Icc l₀ l₁, zQ i t ∈ Ioo (0 : ℝ) 1 := fun i t ht => by
    obtain ⟨-, -, -, h₄, h₅⟩ := hplace t ht
    simp only [zQ, mem_Ioo]
    constructor <;> linarith
  have hL : l₀ ∈ Icc l₀ l₁ := left_mem_Icc.2 hl.le
  have hR : l₁ ∈ Icc l₀ l₁ := right_mem_Icc.2 hl.le
  obtain ⟨P, hP, pP⟩ := exists_centredRow (fun i => hmemP i l₀ hL) (hmonoP l₀ hL).injective cP
  obtain ⟨P', hP', pP'⟩ := exists_centredRow (fun i => hmemP i l₁ hR) (hmonoP l₁ hR).injective cP
  obtain ⟨Q, hQ, pQ⟩ := exists_centredRow (fun i => hmemQ i l₀ hL)
    (fun i j _ => Subsingleton.elim i j) cQ
  obtain ⟨Q', hQ', pQ'⟩ := exists_centredRow (fun i => hmemQ i l₁ hR)
    (fun i j _ => Subsingleton.elim i j) cQ
  obtain ⟨F, hFc, hF, fF⟩ := exists_uprightPart hl hη hη' zP μP cP
    (fun i => contDiffOn_const.mul (hy _))
    (fun i => (hν _).fst.prodMk (contDiffOn_const.mul (hν _).snd)) hmemP
    (fun t ht => (hmonoP t ht).injective) (fun i t ht => hfront _ t ht)
    (fun i t ht => ⟨by simp [zP, (hlow _ t ht).1], by simp [μP, (hlow _ t ht).2]⟩)
    (fun i t ht => ⟨by simp [zP, (hhigh _ t ht).1], by simp [μP, (hhigh _ t ht).2]⟩)
    (fun i => ⟨by simp [μP, (hend _).1], by simp [μP, (hend _).2]⟩) pP pP'
  obtain ⟨G, hGc, hG, fG⟩ := exists_uprightPart hl hη hη' zQ μQ cQ
    (fun i => (contDiffOn_const.mul (hy 2)).sub contDiffOn_const)
    (fun i => (hν 2).fst.prodMk (contDiffOn_const.mul (hν 2).snd)) hmemQ
    (fun t _ i j _ => Subsingleton.elim i j) (fun i t ht => hfront _ t ht)
    (fun i t ht => ⟨by simp [zQ, (hlow 2 t ht).1], by simp [μQ, (hlow 2 t ht).2]⟩)
    (fun i t ht => ⟨by simp [zQ, (hhigh 2 t ht).1], by simp [μQ, (hhigh 2 t ht).2]⟩)
    (fun i => ⟨by simp [μQ, (hend 2).1], by simp [μQ, (hend 2).2]⟩) pQ pQ'
  obtain ⟨J, hJ⟩ := K.exists_isTensor G
  obtain ⟨H, hH⟩ := F.exists_isTensor J
  refine ⟨P, P', Q, Q', hP, hP', hQ, hQ', ⟨?_, ?_, ?_, ?_⟩, ?_, F, G, J, H, hFc, hF, hGc, hG, hJ,
    hH, ?_⟩
  · simpa [cP] using map_ptObj_of_range (hmonoP l₀ hL) pP
  · simpa [cP] using map_ptObj_of_range (hmonoP l₁ hR) pP'
  · simpa [cQ] using map_ptObj_of_range (Subsingleton.strictMono _) pQ
  · simpa [cQ] using map_ptObj_of_range (Subsingleton.strictMono _) pQ'
  · have key : ∀ (P Q M : Boundary C) (l : ℝ),
        P.pts = range (fun i => ((1 / 2, zP i l), ((1 : ℝ), (0 : ℝ)), cP i, true)) →
        Q.pts = range (fun i => ((1 / 2, zQ i l), ((1 : ℝ), (0 : ℝ)), cQ i, true)) →
        (P.tensor (M.tensor Q)).pts =
          (range fun i : Fin 3 => ((1 / 2, y i l), ((1 : ℝ), (0 : ℝ)), col i, true)) ∪
            (fun a => ((a.1.1, 1 / 2 + a.1.2 / 4), (a.2.1.1, a.2.1.2 / 4), a.2.2)) '' M.pts := by
      intro P Q M l hp hq
      have hb : ∀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool,
          Boundary.movePt Block.rHalf (Boundary.movePt Block.lHalf a) =
            ((a.1.1, 1 / 2 + a.1.2 / 4), (a.2.1.1, a.2.1.2 / 4), a.2.2) := fun a => by
        simp [Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect]
        constructor <;> ring
      show _ '' P.pts ∪ _ '' (_ '' M.pts ∪ _ '' Q.pts) = _
      rw [hp, hq, image_union, image_image, image_image, funext hb]
      simp only [← range_comp]
      have h3 : (range fun i : Fin 3 => ((1 / 2, y i l), ((1 : ℝ), (0 : ℝ)), col i, true)) =
          range (Boundary.movePt Block.lHalf ∘
            fun i => ((1 / 2, zP i l), ((1 : ℝ), (0 : ℝ)), cP i, true)) ∪
          range (fun i => Boundary.movePt Block.rHalf (Boundary.movePt Block.rHalf
            ((1 / 2, zQ i l), ((1 : ℝ), (0 : ℝ)), cQ i, true))) := by
        rw [← Sum.elim_range]
        refine ((Equiv.surjective (finSumFinEquiv (m := 2) (n := 1))).range_comp _).symm.trans
          (congrArg range (funext fun i => ?_))
        rcases i with i | i <;> fin_cases i <;>
          simp [zP, zQ, cP, cQ, Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect,
            Block.lin_rect, finSumFinEquiv] <;> ring
      rw [h3]
      ac_rfl
    intro top
    cases top
    · exact key P Q M l₀ pP pQ
    · exact key P' Q' N l₁ pP' pQ'
  · have hdy : ∀ i, ∀ t ∈ Icc l₀ l₁, DifferentiableAt ℝ (y i) t := fun i t ht =>
      ((hy i).contDiffAt (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))).differentiableAt
        (by simp)
    have e3 : ∀ f : Fin 3 → Figure C, (⨆ i, f i) = f 0 ⊔ f 1 ⊔ f 2 := fun f => le_antisymm
      (iSup_le fun i => by fin_cases i <;> simp [le_sup_of_le_left])
      (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2))
    have e2 : ∀ f : Fin 2 → Figure C, (⨆ i, f i) = f 0 ⊔ f 1 := fun f => le_antisymm
      (iSup_le fun i => by fin_cases i <;> simp)
      (sup_le (le_iSup f 0) (le_iSup f 1))
    rw [figure_tensor_tensor hJ hH (by fun_prop), fF, fG, e3, e2, iSup_unique, Figure.map_sup,
      curveFigureOn_map_sideMap 0 (1 / 2) (fun t ht => (hdy _ t ht).const_mul 2)
        (y := y 0) (μ := ν 0) (fun t => by simp) (fun t => by simp [μP]),
      curveFigureOn_map_sideMap 0 (1 / 2) (fun t ht => (hdy _ t ht).const_mul 2)
        (y := y 1) (μ := ν 1) (fun t => by simp) (fun t => by simp [μP]),
      curveFigureOn_map_sideMap (3 / 4) (1 / 4)
        (fun t ht => ((hdy 2 t ht).const_mul 4).sub_const 3)
        (y := y 2) (μ := ν 2) (fun t => by ring) (fun t => by simp [μQ])]
    simp only [cP, cQ, Fin.castSucc_zero, Fin.castSucc_one]
    ac_rfl

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The slab of the cup.**  Over `[1/8, 1/4]`: `V` and `X` in the left half, `X'` in the right
quarter and the piece `K` of the cup with the coupon `g` in the quarter between. -/
theorem exists_cupSlab {V X X' Y Y' : C} {g : Yᘁ ⟶ Y'} {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 16)
    (y : Fin 3 → ℝ → ℝ) (ν : Fin 3 → ℝ → ℝ × ℝ)
    (hy : ∀ i, ContDiffOn ℝ ∞ (y i) (Ioo (1 / 8 - η) (1 / 4 + η)))
    (hν : ∀ i, ContDiffOn ℝ ∞ (ν i) (Ioo (1 / 8 - η) (1 / 4 + η)))
    (hplace : ∀ t ∈ Icc (1 / 8 : ℝ) (1 / 4), 0 < y 0 t ∧ y 0 t < y 1 t ∧ y 1 t < 1 / 2 ∧
      3 / 4 < y 2 t ∧ y 2 t < 1)
    (hfront : ∀ i, ∀ t ∈ Icc (1 / 8 : ℝ) (1 / 4), 0 < (ν i t).1)
    (hlow : ∀ i, ∀ t ∈ Ioo (1 / 8 - η) (1 / 8 + η), y i t = y i (1 / 8) ∧ ν i t = ν i (1 / 8))
    (hhigh : ∀ i, ∀ t ∈ Ioo (1 / 4 - η) (1 / 4 + η), y i t = y i (1 / 4) ∧ ν i t = ν i (1 / 4))
    (hend : ∀ i, ν i (1 / 8) = (1, 0) ∧ ν i (1 / 4) = (1, 0)) {M : Boundary C} (hM : M.IsCentred)
    {a b : ℝ}
    (hMp : M.pts = range fun i => ((1 / 2, ![a, b] i), ((1 : ℝ), (0 : ℝ)), ![Y, Y'] i, true))
    (eM : M.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      ((FreeMonoidalCategory.of (Y, true)).tensor (.of (Y', true))))
    (K : Diagram Boundary.empty M)
    (hK : K.presentedVal hθ Boundary.isCentred_empty hM =
      (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫ (η_ Y Yᘁ ≫ Y ◁ g) ≫
        (rowComparison M _ eM).inv)
    {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    (hAp : A.pts = range fun i => ((1 / 2, y i (1 / 8)), ((1 : ℝ), (0 : ℝ)), ![V, X, X'] i, true))
    (hBp : B.pts = range fun i => ((1 / 2,
      ![y 0 (1 / 4), y 1 (1 / 4), 1 / 2 + a / 4, 1 / 2 + b / 4, y 2 (1 / 4)] i),
      ((1 : ℝ), (0 : ℝ)), ![V, X, Y, Y', X'] i, true))
    (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (tripleRow V X X'))
    (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') lowMiddle)) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = (rowComparison A _ eA).hom ≫
        cupLevel V X X' g ≫ (rowComparison B _ eB).inv ∧
      D.figure.map (heightMap (cutHeight 1)) =
        (⨆ i, curveFigureOn (Icc (1 / 8) (1 / 4)) (fun t => ((1 / 2 : ℝ), y i t, t))
          (fun t => ((ν i t).1, (ν i t).2, 0)) 1 (![V, X, X'] i)) ⊔
        (K.figure.map (heightMap (cutHeight 1))).map (sideMap (1 / 2) (1 / 4)) := by
  obtain ⟨P, P', Q, Q', hP, hP', hQ, hQ', ⟨eP, eP', eQ, eQ'⟩, hpts, F, G, J, H, hFc, hF, hGc, hG,
    hJ, hH, hfig⟩ := exists_splitSlab (show (1 / 8 : ℝ) < 1 / 4 by norm_num) hη (by linarith) y ν
      ![V, X, X'] hy hν hplace hfront hlow hhigh hend K
  obtain rfl : A = P.tensor (Boundary.empty.tensor Q) := Boundary.eq_of_pts_eq <| by
    rw [hAp]
    have h := hpts false
    simp only [cond_false, Boundary.empty, image_empty, union_empty] at h
    exact h.symm
  obtain rfl : B = P'.tensor (M.tensor Q') := Boundary.eq_of_pts_eq <| by
    rw [hBp]
    have h := hpts true
    simp only [cond_true] at h
    rw [h, hMp]
    ext p
    simp [Fin.exists_fin_succ, Matrix.cons_val_succ, or_assoc]
    tauto
  refine ⟨H, presentedVal_cupSlab hθ hP hP' hQ hQ' hM hFc hF hGc hG eP eP' eQ eQ' eM hK hJ hH
    hA hB eA eB, ?_⟩
  have hc : cutHeight 1 = fun t => (1 / 8 : ℝ) + (1 / 4 - 1 / 8) * t := funext fun t => by
    simp [cutHeight]
    norm_num
  rw [hc, hfig]

/-- **The slab of the cap.**  Over `[1/2, 3/4]`: `V` and `Y` in the left half, `Y'` in the right
quarter and the piece `K` of the cap with the coupon `f` in the quarter between. -/
theorem exists_capSlab {V X X' Y Y' : C} {f : X' ⟶ Xᘁ} {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 8)
    (y : Fin 3 → ℝ → ℝ) (ν : Fin 3 → ℝ → ℝ × ℝ)
    (hy : ∀ i, ContDiffOn ℝ ∞ (y i) (Ioo (1 / 2 - η) (3 / 4 + η)))
    (hν : ∀ i, ContDiffOn ℝ ∞ (ν i) (Ioo (1 / 2 - η) (3 / 4 + η)))
    (hplace : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), 0 < y 0 t ∧ y 0 t < y 1 t ∧ y 1 t < 1 / 2 ∧
      3 / 4 < y 2 t ∧ y 2 t < 1)
    (hfront : ∀ i, ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4), 0 < (ν i t).1)
    (hlow : ∀ i, ∀ t ∈ Ioo (1 / 2 - η) (1 / 2 + η), y i t = y i (1 / 2) ∧ ν i t = ν i (1 / 2))
    (hhigh : ∀ i, ∀ t ∈ Ioo (3 / 4 - η) (3 / 4 + η), y i t = y i (3 / 4) ∧ ν i t = ν i (3 / 4))
    (hend : ∀ i, ν i (1 / 2) = (1, 0) ∧ ν i (3 / 4) = (1, 0)) {M : Boundary C} (hM : M.IsCentred)
    {a b : ℝ}
    (hMp : M.pts = range fun i => ((1 / 2, ![a, b] i), ((1 : ℝ), (0 : ℝ)), ![X, X'] i, true))
    (eM : M.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      ((FreeMonoidalCategory.of (X, true)).tensor (.of (X', true))))
    (K : Diagram M Boundary.empty)
    (hK : K.presentedVal hθ hM Boundary.isCentred_empty =
      (rowComparison M _ eM).hom ≫ (X ◁ f ≫ rightEval θ X) ≫
        (rowComparison Boundary.empty .unit map_ptObj_empty).inv)
    {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    (hAp : A.pts = range fun i => ((1 / 2,
      ![y 0 (1 / 2), y 1 (1 / 2), 1 / 2 + a / 4, 1 / 2 + b / 4, y 2 (1 / 2)] i),
      ((1 : ℝ), (0 : ℝ)), ![V, Y, X, X', Y'] i, true))
    (hBp : B.pts = range fun i => ((1 / 2, y i (3 / 4)), ((1 : ℝ), (0 : ℝ)), ![V, Y, Y'] i, true))
    (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') highMiddle))
    (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (tripleRow V Y Y')) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = (rowComparison A _ eA).hom ≫
        capLevel θ V Y Y' f ≫ (rowComparison B _ eB).inv ∧
      D.figure.map (heightMap (cutHeight 3)) =
        (⨆ i, curveFigureOn (Icc (1 / 2) (3 / 4)) (fun t => ((1 / 2 : ℝ), y i t, t))
          (fun t => ((ν i t).1, (ν i t).2, 0)) 1 (![V, Y, Y'] i)) ⊔
        (K.figure.map (heightMap (cutHeight 3))).map (sideMap (1 / 2) (1 / 4)) := by
  obtain ⟨P, P', Q, Q', hP, hP', hQ, hQ', ⟨eP, eP', eQ, eQ'⟩, hpts, F, G, J, H, hFc, hF, hGc, hG,
    hJ, hH, hfig⟩ := exists_splitSlab (show (1 / 2 : ℝ) < 3 / 4 by norm_num) hη (by linarith) y ν
      ![V, Y, Y'] hy hν hplace hfront hlow hhigh hend K
  obtain rfl : B = P'.tensor (Boundary.empty.tensor Q') := Boundary.eq_of_pts_eq <| by
    rw [hBp]
    have h := hpts true
    simp only [cond_true, Boundary.empty, image_empty, union_empty] at h
    exact h.symm
  obtain rfl : A = P.tensor (M.tensor Q) := Boundary.eq_of_pts_eq <| by
    rw [hAp]
    have h := hpts false
    simp only [cond_false] at h
    rw [h, hMp]
    ext p
    simp [Fin.exists_fin_succ, Matrix.cons_val_succ, or_assoc]
    tauto
  refine ⟨H, presentedVal_capSlab hθ hP hP' hQ hQ' hM hFc hF hGc hG eP eP' eQ eQ' eM hK hJ hH
    hA hB eA eB, ?_⟩
  have hc : cutHeight 3 = fun t => (1 / 2 : ℝ) + (3 / 4 - 1 / 2) * t := funext fun t => by
    simp [cutHeight]
    norm_num
  rw [hc, hfig]

end BordismPresentation.ModularFunctor

end
