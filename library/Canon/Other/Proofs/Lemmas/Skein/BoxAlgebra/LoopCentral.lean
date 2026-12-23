import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.CapKill
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ChordIdem
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.CapLevel
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.LoopThreading
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.NarrowRealisation

/-!
# A loop round strands that pass a clasp

A loop round a narrow flat row slides past a cup down to the row of two strands fewer, where it is
again a loop round the row. So beside whatever lies below, a loop round strands that come from a
clasp of `m` strands is the eigenvalue of a loop round `m` strands.

## Main definitions

* `Canon.Skein.BoxAlgebra.IsLoopElement`

## Main results

* `Canon.Skein.BoxAlgebra.IsFlatRow.exists_capLoop`
* `Canon.Skein.BoxAlgebra.IsFlatRow.val_comp_clasp_comp_loop`
-/

noncomputable section

open Set Function Bundle Module CategoryTheory
open scoped Manifold ContDiff

namespace Canon.PlanarMatching

/-- A diagram to fewer points has an arc between two of the points it starts from. -/
theorem exists_partner_eq_inl_of_lt {n m : ℕ} (D : PlanarMatching n m) (h : m < n) :
    ∃ a b, D.partner (Sum.inl a) = Sum.inl b := by
  by_contra hno
  simp only [not_exists] at hno
  have hr : ∀ i, ∃ j, D.partner (Sum.inl i) = Sum.inr j := fun i =>
    match hp : D.partner (Sum.inl i) with
    | Sum.inl i' => absurd hp (hno i i')
    | Sum.inr j => ⟨j, rfl⟩
  choose f hf using hr
  refine h.not_ge ?_
  simpa using Fintype.card_le_of_injective f fun a b e => Sum.inl_injective
    (D.partner_involutive.injective ((hf a).trans ((congrArg Sum.inr e).trans (hf b).symm)))

end Canon.PlanarMatching

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling TL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {W : FibreWindow I o p}
  {C : Set (TangentBundle J M)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Every matching is realised at a narrow row by a link that stays narrow over the window. -/
theorem IsFlatRow.exists_realises_thin (hp : IsLineFibred I J p) {n : ℕ} {x : Fin n → ℝ}
    (h : IsFlatRow W C x) (hxs : ∀ i, |x i| < 1 / 16) (D : PlanarMatching n n) :
    ∃ (c : ℕ) (L : FramedLink J M) (S : Set (ℝ × ℝ)),
      Realises W C x D c L ∧ IsFlatOver W L S ∧ ∀ z ∈ S, |z.1| ≤ 5 / 8 := by
  have hN : 0 + n + 0 = n := by omega
  obtain ⟨f, y, hf, hf', hrange, hy, hfy⟩ := exists_squeeze
      (show (-(1 / 8) : ℝ) < 1 / 8 by norm_num)
    one_pos x fun i => by
      obtain ⟨h1, h2⟩ := _root_.abs_lt.1 (hxs i)
      exact ⟨by linarith, by linarith⟩
  have hy' : StrictMono y := fun a b hab => (strictMono_of_deriv_pos hf').lt_iff_lt.1 (by
    rw [hfy, hfy]; exact h.strictMono hab)
  obtain ⟨W', C', hrow, -, hglue, hbeside⟩ := (h.cast hN).exists_beside hp hf hf' hy hy'
    (fun j => (hfy j).trans (congrArg x (Fin.ext (by simp))))
    (fun t => ⟨_root_.abs_lt.2 ⟨by linarith [(hrange t).1], by linarith [(hrange t).2]⟩,
      fun j => j.elim0, fun j => j.elim0⟩)
  obtain ⟨c, L, hL⟩ := hrow.exists_realises hp D
  obtain ⟨T, -, -, hflat, hout⟩ := hL.exists_isFlatOver hp hrow
  refine ⟨c, L, _, ?_, hglue L _ hflat hout, ?_⟩
  · have h1 := (hbeside D c L hL).cast hN
    rwa [PlanarMatching.id_zero_tensor, cast_tensor_cast, PlanarMatching.tensor_id_zero] at h1
  · rintro z (⟨⟨i, hi⟩, -⟩ | ⟨v, -, rfl⟩)
    · exact hi ▸ (hxs _).le.trans (by norm_num)
    · obtain ⟨h1, h2⟩ := hrange v.1
      exact abs_le.2 ⟨by linarith [show (Prod.map f id v).1 = f v.1 from rfl],
        by linarith [show (Prod.map f id v).1 = f v.1 from rfl]⟩

variable {K : Type*} [Field K] (A : Kˣ) {δ : K}

variable (I o p) in
/-- The element is the value of one loop round every flat row at the positions, and its
coefficient of the identity is the eigenvalue of the loop. -/
def IsLoopElement {n : ℕ} (x : Fin n → ℝ) (ℓ : TemperleyLieb δ n) : Prop :=
  idCoeff ℓ = loopEigen A n ∧
    ∀ (W : FibreWindow I o p) (C : Set (TangentBundle J M)), IsFlatRow W C x →
      ∀ val : TemperleyLieb δ n →ₗ[K] SkeinModule o K A, IsRowValue W C x val →
        ∀ X, HoldsInBox W.space C (loopedRow x {0}) X → SkeinModule.mk o K A X = val ℓ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A narrow row has a loop element. -/
theorem exists_isLoopElement (hp : IsLineFibred I J p) {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) : ∃ ℓ : TemperleyLieb δ n, IsLoopElement I o p A x ℓ :=
  let ⟨ℓ, hℓ, H⟩ := exists_loopElement A hp hx hxs (o := o) (δ := δ)
  ⟨ℓ, hℓ, fun W C h val hval X hX => by simpa using H W C h val hval {0} (by simp) X hX⟩

variable {A}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link straight in the box has beside it a loop, whose value is that of the loop element. -/
theorem IsLoopElement.exists_mk_eq {n : ℕ} {x : Fin n → ℝ} {ℓ : TemperleyLieb δ n}
    (hℓ : IsLoopElement I o p A x ℓ) (h : IsFlatRow W C x) (hxs : ∀ i, |x i| < 1 / 16)
    {val : TemperleyLieb δ n →ₗ[K] SkeinModule o K A} (hval : IsRowValue W C x val)
    {L : FramedLink J M} (hL : HoldsInBox W.space C (planarLift (rowLines x)) L) :
    ∃ X : FramedLink J M, X.support = L.support ∪ framed J W.space '' meridianAt 0 ∧
      SkeinModule.mk o K A X = val ℓ := by
  obtain ⟨-, X, -, hX, -⟩ := hL.exists_loops A W.isPositiveEmbedding
    (fun i => (hxs i).trans (by norm_num)) (T := {0}) (by simp) (o := o) (R := K)
  refine ⟨X, ?_, hℓ.2 W C h val hval X hX⟩
  rw [HoldsInBox.support_loopedRow (by simp) hX hL, Finset.set_biUnion_singleton]

variable [T2Space F] [SecondCountableTopology M] {s : F → M}
  (hE : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
  (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)

include hE hps hδA hδ

/-- Above a tangle the value of a row is that of the stack. -/
theorem IsFlatRow.exists_stack_value {n : ℕ} {x : Fin n → ℝ} {W₂ : FibreWindow I o p}
    {C₂ : Set (TangentBundle J M)} (h₂ : IsFlatRow W₂ C₂ x)
    {val : TemperleyLieb δ n →ₗ[K] SkeinModule o K A} (hval : IsRowValue W C x val)
    {D₁ : PlanarMatching n n} {c₁ : ℕ}
    (H : ∀ D₂ c₂ L₂, Realises W₂ C₂ x D₂ c₂ L₂ →
      Realises W C x (D₁.comp D₂) (c₁ + c₂ + PlanarMatching.loopCount D₁ D₂) L₂) :
    ∃ val₂ : TemperleyLieb δ n →ₗ[K] SkeinModule o K A, IsRowValue W₂ C₂ x val₂ ∧
      val₂ = δ ^ c₁ • val ∘ₗ Linear.leftComp K _ (diagram δ D₁) := by
  obtain ⟨val₂, hval₂⟩ := h₂.exists_isRowValue (A := A) hE hps hδA hδ
  refine ⟨val₂, hval₂, (basis δ n n).ext fun G => ?_⟩
  obtain ⟨c₂, L₂, hr₂⟩ := h₂.exists_realises hps.isLineFibred G
  have h1 := (hval₂ G c₂ L₂ hr₂).symm.trans (hval _ _ L₂ (H G c₂ L₂ hr₂))
  rw [basis_apply]
  refine smul_right_injective _ (pow_ne_zero c₂ hδ) ?_
  show δ ^ c₂ • val₂ (diagram δ G) = δ ^ c₂ • δ ^ c₁ • val (diagram δ D₁ ≫ diagram δ G)
  rw [h1, diagram_comp, map_smul, smul_smul, smul_smul]
  congr 1
  ring

variable {n : ℕ} {x : Fin (n + 2) → ℝ}

/-- **A loop slides past a cup.** For a cap under a cup at a place of a narrow row there is a
narrow row of two strands fewer between them whose value is, up to a scalar, that of what is put
between the cap and the cup, also with the loop round the row above the cup and round the smaller
row inside. -/
theorem IsFlatRow.exists_capLoop (h : IsFlatRow W C x) (hxs : ∀ i, |x i| < 1 / 16)
    {val : TemperleyLieb δ (n + 2) →ₗ[K] SkeinModule o K A} (hval : IsRowValue W C x val)
    {ℓ : TemperleyLieb δ (n + 2)} (hℓ : IsLoopElement I o p A x ℓ) (i : Fin (n + 1)) :
    ∃ (W' : FibreWindow I o p) (C' : Set (TangentBundle J M)) (y : Fin n → ℝ)
      (val' : TemperleyLieb δ n →ₗ[K] SkeinModule o K A) (ℓ' : TemperleyLieb δ n) (s : K),
      IsFlatRow W' C' y ∧ (∀ j, |y j| < 1 / 16) ∧ IsRowValue W' C' y val' ∧
      IsLoopElement I o p A y ℓ' ∧ ∀ G : TLCat.of δ n ⟶ TLCat.of δ n,
        val (diagram δ (PlanarMatching.capAt i) ≫ G ≫ diagram δ (PlanarMatching.cupAt i)) =
            s • val' G ∧
        val (diagram δ (PlanarMatching.capAt i) ≫ G ≫ diagram δ (PlanarMatching.cupAt i) ≫
          ℓ.asHom) = s • val' (G ≫ ℓ'.asHom) := by
  have hp := hps.isLineFibred
  obtain ⟨W₁, C₁, -, hW₁, h₁, -, -, H⟩ := h.exists_stack_halves_flat hp
  obtain ⟨T, LN, hTlo, hTup, hreg, hN, hNout⟩ := h₁.exists_capLevel hp hxs i
  set l := T.level
  set w := T.width
  have hw : 0 < w := T.width_pos
  obtain ⟨hl₁, hl₂⟩ : -(1 / 2) < l - w ∧ l + w < 1 / 2 :=
    ⟨by linarith [T.abs_level_lt, neg_abs_le l], by linarith [T.abs_level_lt, le_abs_self l]⟩
  -- the window of the straight part
  obtain ⟨g, hgd, hg', hgr⟩ : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
      ∀ t, g t ∈ Ioo (l - w) (l + w) := by
    obtain ⟨f, -, hf, hf', hr, -, -⟩ := exists_squeeze (show l - w < l + w by linarith) one_pos
      (Fin.elim0 : Fin 0 → ℝ) fun j => j.elim0
    exact ⟨f, hf, hf', hr⟩
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  obtain ⟨W', hW'⟩ := exists_isSubWindow W₁ (f := id) (g := g) contDiff_id hgd
      (fun t => by simp) hg'
  have hy := T.middle_strictMono
  set y := T.middle
  have hys : ∀ j, |y j| < 1 / 16 := T.abs_middle_lt
  have hy1 : ∀ j, |y j| < 1 := fun j => (hys j).trans (by norm_num)
  set SN := T.lower ∪ T.straight ∪ T.upper ∪ rowTails x
  have hSN : ∀ z : ℝ × ℝ, z.2 ∈ Ioo (l - w) (l + w) → (z ∈ SN ↔ ∃ j, z.1 = y j) := by
    intro z hz
    constructor
    · rintro (((hm | hm) | hm) | hm)
      · linarith [(T.isPlanarTangle_lower.level_mem hm).2, hz.1]
      · exact hm.2
      · linarith [(T.isPlanarTangle_upper.level_mem hm).1, hz.2]
      · linarith [hm.1, _root_.abs_lt.2 (show -1 < z.2 ∧ z.2 < 1 from
          ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
    · exact fun hj => .inl (.inl (.inr ⟨abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩, hj⟩))
  have hsub := hN.sub hW'
  rw [show Prod.map id g ⁻¹' SN = rowLines y from
    Set.ext fun z => hSN (Prod.map id g z) (hgr z.2)] at hsub
  have hrow' := hsub.isFlatRow hreg hy1 hy
  set C' := outsideBox W' LN
  obtain ⟨val', hval'⟩ := hrow'.exists_isRowValue (A := A) hE hps hδA hδ
  obtain ⟨ℓ', hℓ'⟩ := exists_isLoopElement A hp hy hys (o := o) (δ := δ)
  set N := T.lowerCircles + T.upperCircles
  refine ⟨W', C', y, val', ℓ', (δ ^ N)⁻¹, hrow', hys, hval', hℓ', ?_⟩
  set capD := diagram δ (PlanarMatching.capAt i)
  set cupD := diagram δ (PlanarMatching.cupAt i)
  suffices key : ∀ M : PlanarMatching n n,
      δ ^ N • val (capD ≫ diagram δ M ≫ cupD) = val' (diagram δ M) ∧
      δ ^ N • val (capD ≫ diagram δ M ≫ cupD ≫ ℓ.asHom) = val' (diagram δ M ≫ ℓ'.asHom) by
    intro G
    rw [eq_inv_smul_iff₀ (pow_ne_zero N hδ), eq_inv_smul_iff₀ (pow_ne_zero N hδ)]
    induction G using hom_induction with
    | h0 => simp
    | hadd f g hf hg =>
      simp only [Preadditive.comp_add, Preadditive.add_comp, map_add, smul_add]
      exact ⟨congrArg₂ (· + ·) hf.1 hg.1, congrArg₂ (· + ·) hf.2 hg.2⟩
    | hsingle M a =>
      simp only [Linear.smul_comp, Linear.comp_smul, map_smul, smul_comm (δ ^ N) a]
      exact ⟨congrArg (a • ·) (key M).1, congrArg (a • ·) (key M).2⟩
  intro M
  -- the tangle between the cap and the cup
  obtain ⟨W'₁, C'₁, -, -, h'₁, -, -, H'⟩ := hrow'.exists_stack_halves_flat hp
  obtain ⟨cM, LM, SM, hLM, hSM, hSMb⟩ := h'₁.exists_realises_thin hp hys M
  obtain ⟨W'₂, C'₂, hW'₂, h'₂, hLM₂, -, hglue', H'₂⟩ := H' M cM LM hLM
  have hS' := hglue' SM hSM
  set S' := rowLines y \ Prod.map id lowerLevel '' square ∪
    Prod.map id lowerLevel '' (SM ∩ square)
  have hS'b : ∀ z ∈ S', |z.1| ≤ 5 / 8 := by
    rintro z (⟨⟨j, hj⟩, -⟩ | ⟨v, ⟨hv, -⟩, rfl⟩)
    exacts [hj ▸ (hys j).le.trans (by norm_num), hSMb v hv]
  obtain ⟨val'₂, hval'₂, e'₂⟩ := h'₂.exists_stack_value hE hps hδA hδ hval' H'₂
  have hid' : Realises W' C' y M cM LM := by
    have hid : Realises W'₂ C'₂ y (PlanarMatching.id n) 0 LM := by
      refine ⟨_, isPlanarTangle_segments hy.injective (by norm_num : (-1 : ℝ) < 1), fun z hz => ?_,
        hLM₂.congr (inBox_planarLift_congr fun z _ hz =>
          ⟨fun hm => mem_segments.2 ⟨abs_le.1 hz.le, hm⟩, fun hm => (mem_segments.1 hm).2⟩)⟩
      obtain ⟨-, j, hj⟩ := mem_segments.1 hz
      exact hj ▸ hy1 j
    simpa using H'₂ _ _ _ hid
  obtain ⟨TM, hTM, hTMw, hflatM, houtM⟩ := hid'.exists_isFlatOver hp hrow'
  have eS' : S' = TM ∪ rowTails y := hS'.unique hflatM
  have hS₁ := hN.glue hW' hflatM houtM
  set S₁ := SN \ Prod.map id g '' square ∪ Prod.map id g '' ((TM ∪ rowTails y) ∩ square)
  have hP : Prod.map id g '' square ⊆ square := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hv.1, _root_.abs_lt.2
        ⟨by linarith [(hgr v.2).1, show (Prod.map id g v).2 = g v.2 from rfl],
      by linarith [(hgr v.2).2, show (Prod.map id g v).2 = g v.2 from rfl]⟩⟩
  have hout₁ : outsideBox W₁ LM = C₁ := (outsideBox_eq_of_sub hW' hP houtM).trans hNout
  have hSNb : ∀ z ∈ SN, |z.1| ≤ 5 / 8 := by
    rintro z (((hm | ⟨-, j, hj⟩) | hm) | ⟨-, j, hj⟩)
    exacts [T.abs_fst_le z (.inl hm), hj ▸ (hys j).le.trans (by norm_num),
      T.abs_fst_le z (.inr hm), hj ▸ (hxs j).le.trans (by norm_num)]
  have hS₁b : ∀ z ∈ S₁, |z.1| ≤ 5 / 8 := by
    rintro z (⟨hm, -⟩ | ⟨v, ⟨hv, -⟩, rfl⟩)
    exacts [hSNb z hm, hS'b v (eS' ▸ hv)]
  -- the cap, the tangle and the cup
  have hg1 : g (-1) < g 1 := hgm (by norm_num)
  obtain ⟨ha, hb⟩ : l - w < g (-1) ∧ g 1 < l + w := ⟨(hgr _).1, (hgr _).2⟩
  have hall := ((((T.isPlanarTangle_lower.stack (by linarith) ha hy.injective
    (isPlanarTangle_segments hy.injective ha)).stack (by linarith) hg1 hy.injective
      (hTM.image (continuous_id.prodMap hgd.continuous) (injective_id.prodMap hgm.injective)
        (fun _ => rfl) (fun _ => rfl) fun z hz =>
          ⟨⟨hgm.monotone hz.1, hgm.monotone hz.2⟩, fun e => hgm.injective e,
            fun e => hgm.injective e⟩)).stack (by linarith) hb hy.injective
      (isPlanarTangle_segments hy.injective hb)).stack (by linarith) (by linarith) hy.injective
        T.isPlanarTangle_upper)
  rw [PlanarMatching.comp_id, PlanarMatching.loopCount_id_right, PlanarMatching.comp_id,
    PlanarMatching.loopCount_id_right, hTlo, hTup] at hall
  simp only [add_zero] at hall
  set capM := PlanarMatching.capAt i
  set cupM := PlanarMatching.cupAt i
  set D' := (capM.comp M).comp cupM
  set c' := T.lowerCircles + cM + PlanarMatching.loopCount capM M + T.upperCircles +
    PlanarMatching.loopCount (capM.comp M) cupM
  have hreal₁ : Realises W₁ C₁ x D' c' LM := by
    refine hS₁.realises hall ?_ (fun z hz => ?_) hout₁
    · rintro z ((((hm | hm) | ⟨v, hv, rfl⟩) | hm) | hm)
      · exact (T.abs_fst_le z (.inl hm)).trans_lt (by norm_num)
      · obtain ⟨-, j, hj⟩ := mem_segments.1 hm
        exact hj ▸ hy1 j
      · exact hTMw v hv
      · obtain ⟨-, j, hj⟩ := mem_segments.1 hm
        exact hj ▸ hy1 j
      · exact (T.abs_fst_le z (.inr hm)).trans_lt (by norm_num)
    obtain ⟨hz0, hz1⟩ := hz
    have hout : ∀ {z : ℝ × ℝ}, z.2 ≤ g (-1) ∨ g 1 ≤ z.2 → z ∉ Prod.map id g '' square := by
      rintro z hz ⟨v, hv, rfl⟩
      obtain ⟨a1, a2⟩ := _root_.abs_lt.1 hv.2
      rcases hz with hz | hz
      exacts [hz.not_gt (hgm a1), hz.not_gt (hgm a2)]
    constructor
    · rintro (⟨((hm | ⟨hm, hj⟩) | hm) | hm, hn⟩ | ⟨v, ⟨hv, hvs⟩, rfl⟩)
      · exact .inl (.inl (.inl (.inl hm)))
      · obtain ⟨b1, b2⟩ := abs_le.1 hm
        rcases le_or_gt z.2 (g (-1)) with hlo | hlo
        · exact .inl (.inl (.inl (.inr (mem_segments.2 ⟨⟨by linarith, hlo⟩, hj⟩))))
        rcases le_or_gt (g 1) z.2 with hhi | hhi
        · exact .inl (.inr (mem_segments.2 ⟨⟨hhi, by linarith⟩, hj⟩))
        · refine absurd ?_ hn
          obtain ⟨t, ht, e⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num)
            hgd.continuous.continuousOn (show z.2 ∈ Ioo (g (-1)) (g 1) from ⟨hlo, hhi⟩)
          exact ⟨(z.1, t), ⟨hz0, _root_.abs_lt.2 ⟨ht.1, ht.2⟩⟩, Prod.ext rfl e⟩
      · exact .inr hm
      · exact absurd hm.1 (not_le.2 hz1)
      · exact .inl (.inl (.inr ⟨v, hv.resolve_right fun ht => hvs.2.not_ge ht.1, rfl⟩))
    · rintro ((((hm | hm) | ⟨v, hv, rfl⟩) | hm) | hm)
      · refine .inl ⟨.inl (.inl (.inl hm)), hout (.inl ?_)⟩
        linarith [(T.isPlanarTangle_lower.level_mem hm).2]
      · obtain ⟨⟨s0, s1⟩, hj⟩ := mem_segments.1 hm
        exact .inl ⟨.inl (.inl (.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, hj⟩)), hout (.inl s1)⟩
      · obtain ⟨l0, l1⟩ := hTM.level_mem hv
        have hstraight : ∀ {t : ℝ} (j : Fin n), (y j, g t) ∈ SN := fun {t} j =>
          .inl (.inl (.inr ⟨abs_le.2 ⟨by linarith [(hgr t).1], by linarith [(hgr t).2]⟩, j, rfl⟩))
        rcases l0.lt_or_eq with l0 | l0
        · rcases l1.lt_or_eq with l1 | l1
          · exact .inr ⟨v, ⟨.inl hv, hTMw v hv, _root_.abs_lt.2 ⟨l0, l1⟩⟩, rfl⟩
          · obtain ⟨j, rfl⟩ := hTM.eq_high (by norm_num) hv l1
            exact .inl ⟨hstraight j, hout (.inr le_rfl)⟩
        · obtain ⟨j, rfl⟩ := hTM.eq_low (by norm_num) hv l0.symm
          exact .inl ⟨hstraight j, hout (.inl le_rfl)⟩
      · obtain ⟨⟨s0, s1⟩, hj⟩ := mem_segments.1 hm
        exact .inl ⟨.inl (.inl (.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, hj⟩)), hout (.inr s0)⟩
      · refine .inl ⟨.inl (.inr hm), hout (.inr ?_)⟩
        linarith [(T.isPlanarTangle_upper.level_mem hm).1]
  have hdiag : capD ≫ diagram δ M ≫ cupD =
      δ ^ (PlanarMatching.loopCount capM M + PlanarMatching.loopCount (capM.comp M) cupM) •
        diagram δ D' := by
    rw [← Category.assoc, diagram_comp, Linear.smul_comp, diagram_comp, smul_smul, ← pow_add]
  -- the two loops
  obtain ⟨W₂, C₂, hW₂, h₂, hLM', houtW, hglueW, H₂⟩ := H D' c' LM hreal₁
  obtain ⟨val₂, hval₂, e₂⟩ := h₂.exists_stack_value hE hps hδA hδ hval H₂
  have hplain : δ ^ c' • val (diagram δ D') = δ ^ cM • val' (diagram δ M) := by
    have hid : Realises W₂ C₂ x (PlanarMatching.id _) 0 LM := by
      refine ⟨_, isPlanarTangle_segments h.strictMono.injective (by norm_num : (-1 : ℝ) < 1),
        fun z hz => ?_, hLM'.congr (inBox_planarLift_congr fun z _ hz =>
          ⟨fun hm => mem_segments.2 ⟨abs_le.1 hz.le, hm⟩, fun hm => (mem_segments.1 hm).2⟩)⟩
      obtain ⟨-, j, hj⟩ := mem_segments.1 hz
      exact hj ▸ h.abs_lt j
    have h1 := hval₂ _ _ _ hid
    rw [pow_zero, one_smul, e₂, diagram_id] at h1
    have h2 := h1.symm.trans (hval' M cM LM hid')
    change δ ^ c' • val (diagram δ D' ≫ 𝟙 _) = _ at h2
    rwa [Category.comp_id] at h2
  obtain ⟨Xi, hXi, eXi⟩ := hℓ'.exists_mk_eq h'₂ hys hval'₂ hLM₂
  obtain ⟨Xo, hXo, eXo⟩ := hℓ.exists_mk_eq h₂ hxs hval₂ hLM'
  have hsubW := (hW₁.trans hW').trans hW'₂
  have hcomp : Prod.map id lowerLevel ∘ Prod.map id g ∘ Prod.map id upperLevel =
      Prod.map (id : ℝ → ℝ) (lowerLevel ∘ g ∘ upperLevel) := rfl
  rw [comp_assoc, hcomp] at hsubW
  rw [hsubW.image_framed_meridianAt (contDiff_lowerLevel.comp (hgd.comp contDiff_upperLevel))]
    at hXi
  rw [hW₂.image_framed_meridianAt contDiff_upperLevel] at hXo
  set l₁ : ℝ := (lowerLevel ∘ g ∘ upperLevel) 0
  set u₀ : ℝ := upperLevel 0
  have hlev : ∀ t : ℝ, -(1 / 2) < t → |lowerLevel t| < 3 / 4 := fun t ht => by
    rw [abs_of_neg (lowerLevel_neg t), lowerLevel, neg_neg]
    calc Real.exp (-t - 1) ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by linarith)
      _ < 3 / 4 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
  have hl₁' : |l₁| < 3 / 4 := hlev _ (hl₁.trans (hgr _).1)
  have hu₀ : |u₀| < 3 / 4 := by
    rw [abs_of_pos (upperLevel_pos 0), show upperLevel 0 = Real.exp (-1) by simp [upperLevel]]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hSW := hglueW S₁ hS₁
  set SW := rowLines x \ Prod.map id lowerLevel '' square ∪
    Prod.map id lowerLevel '' (S₁ ∩ square)
  have hbox : HoldsInBox W.space C (planarLift SW) LM := houtW ▸ hSW.holdsInBox
  have hmer : ∀ {τ : ℝ}, |τ| < 3 / 4 → ∀ q ∈ meridianAt τ, q.1 ∈ modelBox := fun hτ q hq =>
    mem_modelBox_of_mem_meridianAt (hτ.trans (by norm_num)) hq
  have hXbox : HoldsInBox W.space C (planarLift SW ∪ meridianAt l₁) Xi := by
    have := hbox.add (D := ∅) (by simp) (hmer hl₁') (X := Xi) (by rw [hXi, union_empty])
    rwa [union_empty] at this
  obtain ⟨X', hiso, hX'⟩ := HoldsInBox.exists_meridiansAt W.isPositiveEmbedding (T := {l₁})
    (T' := {u₀}) (hXbox.congr (by rw [Finset.set_biUnion_singleton]))
    (fun q hq => by
      obtain ⟨z, hz, rfl⟩ := mem_planarLift_iff.1 hq
      have hb : |z.1| ≤ 5 / 8 := by
        rcases hz with ⟨⟨j, hj⟩, -⟩ | ⟨v, ⟨hv, -⟩, rfl⟩
        exacts [hj ▸ (hxs j).le.trans (by norm_num), hS₁b v hv]
      obtain ⟨b1, b2⟩ := abs_le.1 hb
      simp [axisRadiusSq, flatPt, graphPt]
      nlinarith)
    (by simp) (by simpa using hl₁') (by simpa using hu₀)
  have hsupp : X'.support = Xo.support := by
    rw [hX'.2, hXo, hbox.2, Finset.set_biUnion_singleton, inBox_union,
      show inBox (meridianAt u₀) = meridianAt u₀ from sep_eq_self_iff_mem_true.2 (hmer hu₀),
      image_union, union_assoc]
  have hmk : SkeinModule.mk o K A Xi = SkeinModule.mk o K A Xo :=
    (SkeinModule.mk_eq_mk_of_isIsotopic hiso).trans
      (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq hsupp))
  have hloop : δ ^ c' • val (diagram δ D' ≫ ℓ.asHom) =
      δ ^ cM • val' (diagram δ M ≫ ℓ'.asHom) := by
    rw [eXi, eXo, e'₂, e₂] at hmk
    exact hmk.symm
  have hc : ∀ v : SkeinModule o K A, δ ^ N • δ ^ (PlanarMatching.loopCount capM M +
      PlanarMatching.loopCount (capM.comp M) cupM) • v = (δ ^ cM)⁻¹ • δ ^ c' • v := fun v => by
    rw [eq_inv_smul_iff₀ (pow_ne_zero cM hδ), smul_smul, smul_smul, ← pow_add, ← pow_add]
    congr 2
    simp only [N, c']
    omega
  constructor
  · rw [hdiag, map_smul, hc, hplain, inv_smul_smul₀ (pow_ne_zero cM hδ)]
  · rw [← Category.assoc capD, ← Category.assoc (capD ≫ diagram δ M), Category.assoc capD,
      hdiag, Linear.smul_comp, map_smul, hc, hloop, inv_smul_smul₀ (pow_ne_zero cM hδ)]

omit x in
/-- **A loop round strands from a clasp.** Beside anything below, a loop round a narrow row whose
strands come through a clasp of `m` strands is the eigenvalue of a loop round `m` strands. -/
theorem IsFlatRow.val_comp_clasp_comp_loop {m : ℕ} {P : TemperleyLieb δ m}
    (hP : IsInternalClasp P) :
    ∀ {N : ℕ} {W : FibreWindow I o p} {C : Set (TangentBundle J M)} {x : Fin N → ℝ},
      IsFlatRow W C x → (∀ i, |x i| < 1 / 16) →
      ∀ {val : TemperleyLieb δ N →ₗ[K] SkeinModule o K A}, IsRowValue W C x val →
      ∀ {ℓ : TemperleyLieb δ N}, IsLoopElement I o p A x ℓ →
      ∀ (G : TLCat.of δ N ⟶ TLCat.of δ m) (g : TLCat.of δ m ⟶ TLCat.of δ N),
        val (G ≫ P.asHom ≫ g ≫ ℓ.asHom) = loopEigen A m • val (G ≫ P.asHom ≫ g) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro W C x h hxs val hval ℓ hℓ G g
    rcases eq_or_ne N m with rfl | hNm
    · obtain ⟨-, h1⟩ := comp_clasp_and_clasp_comp hP g
      obtain ⟨-, h2⟩ := comp_clasp_and_clasp_comp hP ℓ.asHom
      rw [← Category.assoc P.asHom, h1, Linear.smul_comp, h2, hℓ.1]
      simp only [Linear.comp_smul, map_smul, smul_comm (loopEigen A N)]
    induction g using hom_induction with
    | h0 => simp
    | hadd f g hf hg =>
      simp only [Preadditive.comp_add, Preadditive.add_comp, map_add, smul_add, hf, hg]
    | hsingle D a =>
      simp only [Linear.smul_comp, Linear.comp_smul, map_smul, smul_comm (loopEigen A m) a]
      refine congrArg (a • ·) ?_
      by_cases hlow : ∃ a b, D.partner (Sum.inl a) = Sum.inl b
      · obtain ⟨a, b, hab⟩ := hlow
        have h0 : P.asHom ≫ diagram δ D = 0 :=
          comp_diagram_eq_zero (fun i => (comp_clasp_and_clasp_comp hP (e δ i)).2.trans (by
            show idCoeff (e δ i) • _ = 0; rw [idCoeff_e, zero_smul])) D hab
        simp [← Category.assoc P.asHom, h0]
      have hlt : m < N := by
        refine lt_of_le_of_ne (not_lt.1 fun hlt => hlow ?_) (Ne.symm hNm)
        exact D.exists_partner_eq_inl_of_lt hlt
      obtain ⟨a, b, hab⟩ := D.reflect.exists_partner_eq_inl_of_lt hlt
      have hne : a ≠ b := fun e => D.reflect.partner_ne (Sum.inl a) (hab.trans (by rw [e]))
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
        have := Fin.val_injective.ne hne
        exact ⟨N - 2, by omega⟩
      obtain ⟨i, D', hD⟩ := exists_diagram_eq_comp_cupAt (δ := δ) D (a := a) (b := b) (by
        simpa using congrArg Sum.swap hab)
      induction G using hom_induction with
      | h0 => simp
      | hadd f g hf hg => simp only [Preadditive.add_comp, map_add, smul_add, hf, hg]
      | hsingle G a =>
        simp only [Linear.smul_comp, map_smul, smul_comm (loopEigen A m) a]
        refine congrArg (a • ·) ?_
        obtain ⟨a', b', hab'⟩ := G.exists_partner_eq_inl_of_lt hlt
        obtain ⟨k, G', hG⟩ := exists_diagram_eq_capAt_comp (δ := δ) G hab'
        obtain ⟨W₁, C₁, hrow₁, hstack⟩ := h.exists_stack_above hps.isLineFibred
        obtain ⟨c₁, L₁, hL₁⟩ := hrow₁.exists_realises hps.isLineFibred
          ((PlanarMatching.capAt k).comp (PlanarMatching.cupAt i))
        obtain ⟨W₂, C₂, h₂, H₂⟩ := hstack _ c₁ L₁ hL₁
        obtain ⟨val₂, hval₂, e₂⟩ := h₂.exists_stack_value hE hps hδA hδ hval H₂
        obtain ⟨W', C', y, val', ℓ', s, h', hys, hval', hℓ', hs⟩ :=
          h₂.exists_capLoop hE hps hδA hδ hxs hval₂ hℓ i
        obtain ⟨hs₁, hs₂⟩ := hs (diagram δ G' ≫ P.asHom ≫ diagram δ D')
        have hrec := ih n (by omega) h' hys hval' hℓ' (diagram δ G') (diagram δ D')
        simp only [Category.assoc] at hs₁ hs₂
        rw [hrec, smul_comm, ← hs₁] at hs₂
        have hkey : ∀ (g : TLCat.of δ n ⟶ TLCat.of δ n) (r : TLCat.of δ (n + 2) ⟶ _),
            val₂ (diagram δ (PlanarMatching.capAt i) ≫ g ≫
              diagram δ (PlanarMatching.cupAt i) ≫ r) =
            δ ^ (c₁ + 1 - PlanarMatching.loopCount (PlanarMatching.capAt k)
              (PlanarMatching.cupAt i)) •
              val (diagram δ (PlanarMatching.capAt k) ≫ g ≫
                diagram δ (PlanarMatching.cupAt i) ≫ r) := fun g r => by
          have hl : PlanarMatching.loopCount (PlanarMatching.capAt k) (PlanarMatching.cupAt i) = 0
              :=
            (PlanarMatching.capAt_comp k _).2
          rw [e₂, LinearMap.smul_apply, LinearMap.comp_apply, Linear.leftComp_apply,
            ← diagram_comp_of_eq rfl hl, Category.assoc,
            ← Category.assoc (diagram δ (PlanarMatching.cupAt i)), cupAt_capAt_self,
            Linear.smul_comp, Category.id_comp, Linear.comp_smul, map_smul, smul_smul, hl,
            Nat.sub_zero, pow_succ]
        have e₁ := hkey (diagram δ G' ≫ P.asHom ≫ diagram δ D') ℓ.asHom
        have e₀ := hkey (diagram δ G' ≫ P.asHom ≫ diagram δ D') (𝟙 _)
        simp only [Category.assoc, Category.comp_id] at e₁ e₀
        rw [hs₂, e₀, smul_comm] at e₁
        rw [hG, hD]
        simp only [Category.assoc]
        exact (smul_right_injective _ (pow_ne_zero _ hδ) e₁).symm

end Canon.Skein.BoxAlgebra
