/-
Seifert fibred manifolds have Turaev–Viro growth rate at most zero.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.PlanarType
import Canon.TuraevViro.GromovNorm.Proofs.Gluing.CutTorus
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Coned
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Cuts
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.DiscChart
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.FoldPiece
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.PlanarProduct
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.SurfaceCut

/-!
# Seifert fibred manifolds do not grow

The space of fibres, with its boundary circles coned off, is a closed surface. Circles cut it
into discs round the cone points and the irregular fibres, Möbius bands and one planar piece,
and the tori over the circles, with two more over each Möbius band, cut the manifold into planar
pieces times the circle.

## Main results

* `Manifold3.SeifertFibration.exists_planar_pieces`
* `TuraevViro.seifertBound`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold unitInterval

/-- A map from a compact space has a continuous inverse where its fibres are points. -/
private theorem continuousOn_invFun_of_unique {B X : Type*} [TopologicalSpace B] [Nonempty B]
    [CompactSpace B] [TopologicalSpace X] [T2Space X] {π : B → X} (hπ : Continuous π)
    (hs : Surjective π) {U : Set X} (hU : ∀ b b', π b = π b' → π b ∈ U → b = b') :
    ContinuousOn (invFun π) U := by
  rw [continuousOn_iff_isClosed]
  refine fun t ht => ⟨π '' t, (ht.isCompact.image hπ).isClosed, ?_⟩
  ext x
  refine and_congr_left fun hx => ⟨fun h => ⟨_, h, invFun_eq (hs x)⟩, ?_⟩
  rintro ⟨b, hb, rfl⟩
  show invFun π (π b) ∈ t
  rwa [hU _ _ (invFun_eq (hs (π b))) (by rwa [invFun_eq (hs (π b))])]

/-- Where a map has a continuous inverse, open embeddings lift. -/
private theorem isOpenEmbedding_invFun_comp {B X Y : Type*} [TopologicalSpace B] [Nonempty B]
    [CompactSpace B] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {π : B → X}
    (hπ : Continuous π) (hs : Surjective π) {U : Set X}
    (hU : ∀ b b', π b = π b' → π b ∈ U → b = b') {f : Y → X} (hf : IsOpenEmbedding f)
    (hfU : ∀ y, f y ∈ U) : IsOpenEmbedding (invFun π ∘ f) := by
  refine .of_continuous_injective_isOpenMap
    ((continuousOn_invFun_of_unique hπ hs hU).comp_continuous hf.continuous hfU)
    ((rightInverse_invFun hs).injective.comp hf.injective) fun O hO => ?_
  have : invFun π ∘ f '' O = π ⁻¹' (f '' O) := by
    ext b
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (invFun_eq (hs (f y))).symm⟩
    · rintro ⟨y, hy, hyb⟩
      exact ⟨y, hy, hU _ _ ((invFun_eq (hs (f y))).trans hyb)
        (by rw [comp_apply, invFun_eq (hs (f y))]; exact hfU y)⟩
  exact this ▸ (hf.isOpenMap O hO).preimage hπ

/-- The plane squeezed into the closed disc. -/
private def squeeze (z : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨(((1 + ‖z‖)⁻¹ : ℝ) : ℂ) * z, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith⟩

private theorem norm_squeeze (z : ℂ) : ‖(squeeze z : ℂ)‖ = ‖z‖ / (1 + ‖z‖) := by
  rw [squeeze, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_eq_inv_mul]

private theorem continuous_squeeze : Continuous squeeze :=
  ((Complex.continuous_ofReal.comp ((continuous_const.add continuous_norm).inv₀
    fun z : ℂ => (show 0 < 1 + ‖z‖ by positivity).ne')).mul continuous_id).subtype_mk _

private theorem injective_squeeze : Injective squeeze := fun z z' h => by
  have h' := congrArg (fun w : closedBall (0 : ℂ) 1 => ‖(w : ℂ)‖) h
  simp only [norm_squeeze] at h'
  rw [div_eq_div_iff (by positivity) (by positivity)] at h'
  have hz : ‖z‖ = ‖z'‖ := by linarith
  have h'' : (((1 + ‖z‖)⁻¹ : ℝ) : ℂ) * z = (((1 + ‖z'‖)⁻¹ : ℝ) : ℂ) * z' := congrArg Subtype.val h
  rw [hz] at h''
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) h''

private theorem image_squeeze_closedBall {s : ℝ} (hs : 0 < s) :
    squeeze '' closedBall 0 s = {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ ≤ s / (1 + s)} := by
  ext w
  simp only [mem_image, mem_closedBall_zero_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [norm_squeeze, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · intro hw
    have hlt : s / (1 + s) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    set r := ‖(w : ℂ)‖
    have hr : 0 < 1 - r := by linarith
    refine ⟨(((1 - r)⁻¹ : ℝ) : ℂ) * (w : ℂ), ?_, Subtype.ext ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hr]
      rw [le_div_iff₀ (by positivity)] at hw
      linarith
    · show (((1 + ‖_‖)⁻¹ : ℝ) : ℂ) * ((((1 - r)⁻¹ : ℝ) : ℂ) * (w : ℂ)) = (w : ℂ)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
        ← Complex.ofReal_mul, show (1 + (1 - r)⁻¹ * r)⁻¹ * (1 - r)⁻¹ = 1 by field_simp; ring,
        Complex.ofReal_one, one_mul]

namespace Manifold3

variable {M : Type} [TopologicalSpace M] (S : SeifertFibration M)

/-- A subset which is a planar surface with boundary times the circle. -/
private def IsPlanarProduct (Q : Set M) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (k : ℕ),
    Surface.IsOfType Z 0 (k + 1) 0 ∧ Nonempty (↥Q ≃ₜ Z × Circle)

/-- The space of fibres with its boundary circles coned off and marked discs round the cone
points and the irregular fibres. -/
private theorem SeifertFibration.exists_marked_surface [CompactSpace M] [ConnectedSpace M] :
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ CompactSpace X ∧ ConnectedSpace X ∧
      Nonempty (ChartedSpace ℂ X) ∧ ∃ (π : Quotient S.fibres → X) (m : ℕ) (ψ : Fin m → ℂ → X),
        Continuous π ∧ Surjective π ∧ 0 < m ∧ (∀ i, IsOpenEmbedding (ψ i)) ∧
        (Injective fun i => ψ i 0) ∧
        (∀ b b', π b = π b' → (∀ i, π b ≠ ψ i 0) → b = b') ∧
        (∀ b, (∀ i, π b ≠ ψ i 0) →
          (∃ A ∈ 𝓝 b, ∃ (Φ : M × Quotient S.fibres → Circle)
            (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ) ∧
          ∀ x, S.fibreMk x = b → x ∉ TopManifold.boundary 3 M) ∧
        ∀ (i : Fin m) (s : ℝ), 0 < s → (∀ j, j ≠ i → ψ j 0 ∉ ψ i '' closedBall 0 s) →
          IsPlanarProduct (S.fibreMk ⁻¹' (π ⁻¹' (ψ i '' closedBall 0 s))) := by
  classical
  have := S.t2Space_fibreSpace
  have := S.isOrientableManifold.t2Space
  have : CompactSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.compactSpace S.continuous_fibreMk
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  obtain ⟨r, κ, hκ, hκ0, hκt, hκo⟩ := S.exists_fibreSpace_collar
  have hBd : ∀ b, b ∈ range (fun a => κ (a, 0)) ↔ b ∈ S.fibreMk '' TopManifold.boundary 3 M :=
    fun b => by rw [hκ0]
  have hplane : ∀ b, b ∉ range (fun a => κ (a, 0)) →
      ∃ (O : Set (Quotient S.fibres)) (χ : O → ℂ), b ∈ O ∧ IsOpen O ∧ IsOpenEmbedding χ := by
    intro b hb
    obtain ⟨O, χ, hbO, hO, hχ, hχb⟩ := S.exists_fibreSpace_chart b
    set O' := O ∩ (range fun a => κ (a, 0))ᶜ
    have hO' : IsOpen O' := hO.inter (isCompact_range
      (hκ.continuous.comp (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
    have hi : IsOpenEmbedding fun z : O' => χ ⟨z.1, z.2.1⟩ :=
      hχ.comp (IsOpenEmbedding.inclusion inter_subset_left (hO'.preimage continuous_subtype_val))
    have hlt : ∀ z : O', ‖(χ ⟨z.1, z.2.1⟩ : ℂ)‖ < 1 := fun z => by
      refine (mem_closedBall_zero_iff.1 (χ ⟨z.1, z.2.1⟩).2).lt_of_ne fun h => ?_
      obtain ⟨x, hx⟩ := S.fibreMk_surjective z.1
      refine z.2.2 ((hBd _).2 ⟨x, (hχb x (hx ▸ z.2.1)).2 ?_, hx⟩)
      have hxz : ∀ h' : S.fibreMk x ∈ O, χ ⟨_, h'⟩ = χ ⟨z.1, z.2.1⟩ := fun h' =>
        congrArg χ (Subtype.ext hx)
      rw [hxz]
      exact h
    refine ⟨O', fun z => χ ⟨z.1, z.2.1⟩, ⟨hbO, hb⟩, hO',
      .of_continuous_injective_isOpenMap (continuous_subtype_val.comp hi.continuous)
        (Subtype.val_injective.comp hi.injective) fun V hV => ?_⟩
    obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 (hi.isOpenMap V hV)
    convert hW.inter (isOpen_ball (x := (0 : ℂ)) (ε := 1)) using 1
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨show χ ⟨z.1, z.2.1⟩ ∈ Subtype.val ⁻¹' W from hWV.symm ▸ mem_image_of_mem _ hz,
        mem_ball_zero_iff.2 (hlt z)⟩
    · rintro ⟨hw, hwb⟩
      obtain ⟨z, hz, hzw⟩ : (⟨w, ball_subset_closedBall hwb⟩ : closedBall (0 : ℂ) 1) ∈
          (fun z : O' => χ ⟨z.1, z.2.1⟩) '' V := hWV ▸ hw
      exact ⟨z, hz, congrArg Subtype.val hzw⟩
  obtain ⟨X, _, hT2, hcomp, hcharts, π, φ, hπ, hπs, hπeq, hφ, -, hπκ⟩ :=
    Surface.exists_coned hκ hκo hplane
  obtain ⟨cX⟩ := id hcharts
  have hX : ∀ x : X, Surface.IsPlanarAt x := fun x => Surface.isPlanarAt_of_chartedSpace_complex x
  let o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hsq0 : squeeze 0 = o := Subtype.ext (by simp [squeeze, o])
  have hπ0 : ∀ i u, π (κ ((i, u), 0)) = φ i o := fun i u => hπκ i u 0 o (by simp [o])
  have hκi : ∀ {i i' u u' t t'}, κ ((i, u), t) = κ ((i', u'), t') →
      i = i' ∧ u = u' ∧ t = t' := fun {i i' u u' t t'} h => by
    simpa [Prod.ext_iff, and_assoc] using hκ.injective h
  have huniq : ∀ {b b'}, π b = π b' → b ∉ range (fun a => κ (a, 0)) → b = b' := by
    intro b b' h hb
    refine ((hπeq b b').1 h).resolve_right ?_
    rintro ⟨i, u, u', rfl, -⟩
    exact hb ⟨(i, u), rfl⟩
  -- the marked points
  obtain ⟨F, hF, hFtriv, hFint⟩ := S.exists_finite_irregular
  obtain ⟨b₀, hb₀⟩ : ∃ b, b ∉ range (fun a => κ (a, 0)) := by
    by_contra! h
    obtain ⟨a, -⟩ := h (Classical.arbitrary _)
    exact one_ne_zero (hκt a 1 ((hBd _).1 (h _)))
  set G : Set (Quotient S.fibres) := insert b₀ F
  have hG : ∀ b ∈ G, b ∉ range (fun a => κ (a, 0)) := by
    rintro b (rfl | hb) h
    · exact hb₀ h
    · obtain ⟨x, hx, rfl⟩ := (hBd b).1 h
      exact hFint x hb hx
  have : Finite ↥G := hF.insert b₀
  obtain ⟨g₀, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥G
  choose D hD hD0 hDb hDp using fun g : ↥G => S.exists_disc_chart g.1 fun x hx hxb =>
    hG _ g.2 ((hBd _).2 ⟨x, hxb, hx⟩)
  have hDbd : ∀ g z, D g z ∉ range (fun a => κ (a, 0)) := fun g z h => by
    obtain ⟨x, hx, hxz⟩ := (hBd _).1 h
    exact hDb g z x hxz hx
  let ψ₀ : Fin r ⊕ Fin g₀ → ℂ → X :=
    Sum.elim (fun i z => φ i (squeeze z)) fun l z => π (D (e.symm l) z)
  have hψ₀ : ∀ i, IsOpenEmbedding (ψ₀ i) := by
    rintro (i | l)
    · exact Surface.isOpenEmbedding_of_injective_of_isPlanarAt hX
        ((hφ i).continuous.comp continuous_squeeze) ((hφ i).injective.comp injective_squeeze)
    · exact Surface.isOpenEmbedding_of_injective_of_isPlanarAt hX
        (hπ.comp (hD _).continuous) fun z z' h => (hD _).injective (huniq h (hDbd _ z))
  have hinj₀ : Injective fun i => ψ₀ i 0 := by
    rintro (i | l) (i' | l') h <;> simp only [ψ₀, Sum.elim_inl, Sum.elim_inr, hsq0, hD0] at h
    · rw [← hπ0 i 1, ← hπ0 i' 1] at h
      rcases (hπeq _ _).1 h with h | ⟨j, u, u', h1, h2⟩
      · rw [(hκi h).1]
      · rw [(hκi h1).1, (hκi h2).1]
    · rw [← hπ0 i 1] at h
      exact absurd ⟨(i, 1), (huniq h.symm (hG _ (e.symm l').2)).symm⟩ (hG _ (e.symm l').2)
    · rw [← hπ0 i' 1] at h
      exact absurd ⟨(i', 1), (huniq h (hG _ (e.symm l).2)).symm⟩ (hG _ (e.symm l).2)
    · rw [e.symm.injective (Subtype.ext (huniq h (hG _ (e.symm l).2)))]
  have hmark : ∀ b ∈ G, ∃ l, ψ₀ (Sum.inr l) 0 = π b := fun b hb =>
    ⟨e ⟨b, hb⟩, by simp [ψ₀, hD0]⟩
  let eF : Fin r ⊕ Fin g₀ ≃ Fin (r + g₀) := finSumFinEquiv
  refine ⟨X, _, hT2, hcomp, hπs.connectedSpace hπ, hcharts, π, r + g₀, fun i => ψ₀ (eF.symm i),
    hπ, hπs, ?_, fun i => hψ₀ _, hinj₀.comp eF.symm.injective, ?_, ?_, ?_⟩
  · have := (e ⟨b₀, mem_insert _ _⟩).2
    omega
  · intro b b' h hc
    refine huniq h ?_
    rintro ⟨⟨i, u⟩, rfl⟩
    exact hc (eF (Sum.inl i)) (by simp [ψ₀, hsq0, hπ0])
  · intro b hc
    refine ⟨hFtriv b fun hb => ?_, fun x hx hxb => ?_⟩
    · obtain ⟨l, hl⟩ := hmark b (mem_insert_of_mem _ hb)
      exact hc (eF (Sum.inr l)) (by simp [hl])
    · obtain ⟨⟨i, u⟩, rfl⟩ := (hBd b).2 ⟨x, hxb, hx⟩
      exact hc (eF (Sum.inl i)) (by simp [ψ₀, hsq0, hπ0])
  · intro i₀ s hs hoff
    obtain ⟨i, rfl⟩ := eF.surjective i₀
    simp only [Equiv.symm_apply_apply]
    rcases i with i | l
    · -- round a cone point
      set ε : ℝ := s / (1 + s)
      have hε : 0 < ε := by positivity
      have hε1 : ε < 1 := (div_lt_one (by positivity)).2 (by linarith)
      have hball : ψ₀ (Sum.inl i) '' closedBall 0 s = φ i '' {w | ‖(w : ℂ)‖ ≤ ε} := by
        rw [← image_squeeze_closedBall hs, ← image_comp]
        rfl
      let τ : ℝ → I := fun t => ⟨ε * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ),
        mul_nonneg hε.le (projIcc (0 : ℝ) 1 zero_le_one t).2.1,
        mul_le_one₀ hε1.le (projIcc (0 : ℝ) 1 zero_le_one t).2.1
          (projIcc (0 : ℝ) 1 zero_le_one t).2.2⟩
      let w : Circle × ℝ → Quotient S.fibres := fun z => κ ((i, z.1), τ z.2)
      have hτc : Continuous τ :=
        (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
      have hwc : Continuous w :=
        hκ.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk
          (hτc.comp continuous_snd))
      have hτ : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → (τ c : ℝ) = ε * c := fun {c} hc => by
        simp only [τ, projIcc_of_mem _ hc]
      have hwin : ∀ z, π (w z) ∈ ψ₀ (Sum.inl i) '' closedBall 0 s := fun z => by
        have hn : ‖((τ z.2 : ℝ) : ℂ) * (z.1 : ℂ)‖ = τ z.2 := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (τ z.2).2.1]
        refine hball.symm ▸ ⟨⟨_, mem_closedBall_zero_iff.2 (hn.trans_le (τ z.2).2.2)⟩, ?_,
          (hπκ i z.1 (τ z.2) _ rfl).symm⟩
        show ‖((τ z.2 : ℝ) : ℂ) * (z.1 : ℂ)‖ ≤ ε
        rw [hn]
        exact mul_le_of_le_one_right hε.le (projIcc (0 : ℝ) 1 zero_le_one z.2).2.2
      have hreg : ∀ z, w z ∉ F := fun z hz => by
        obtain ⟨l, hl⟩ := hmark _ (mem_insert_of_mem _ hz)
        refine hoff (eF (Sum.inr l)) (eF.injective.ne Sum.inr_ne_inl) ?_
        simpa [hl] using hwin z
      have hwI : InjOn w (univ ×ˢ Ioo 0 1) := by
        rintro ⟨u, t⟩ ⟨-, ht⟩ ⟨u', t'⟩ ⟨-, ht'⟩ h
        obtain ⟨-, rfl, h3⟩ := hκi h
        have h4 := congrArg Subtype.val h3
        simp only [τ, projIcc_of_mem _ (Ioo_subset_Icc_self ht),
          projIcc_of_mem _ (Ioo_subset_Icc_self ht')] at h4
        rw [mul_left_cancel₀ hε.ne' h4]
      obtain ⟨P, hPc, hPp, hPi, hPs⟩ := S.exists_annulus_param hwc
        (fun z => hFtriv _ (hreg z)) zero_lt_one hwI (by
          rintro x ⟨⟨u, t⟩, ⟨-, ht⟩, hx⟩ hxb
          have h0 := congrArg Subtype.val
            (hκt (i, u) (τ t) ⟨x, hxb, hx.symm⟩)
          simp only [τ, projIcc_of_mem _ (Ioo_subset_Icc_self ht), Icc.coe_zero] at h0
          exact (mul_pos hε ht.1).ne' h0)
      have hrange : range (fun a : Circle × I => w (a.1, (a.2 : ℝ))) =
          π ⁻¹' (ψ₀ (Sum.inl i) '' closedBall 0 s) := by
        refine subset_antisymm (range_subset_iff.2 fun a => hwin _) fun b hb => ?_
        rw [mem_preimage, hball] at hb
        obtain ⟨v, hv, hvb⟩ := hb
        obtain ⟨u, t, htu⟩ := Surface.exists_real_mul_circle_eq v
        have ht : (t : ℝ) ≤ ε := by
          have := congrArg (fun w : ℂ => ‖w‖) htu
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg t.2.1] at this
          exact this.trans_le hv
        rcases (hπeq b (κ ((i, u), t))).1 (hvb.symm.trans (hπκ i u t v htu).symm) with h | h
        · refine ⟨(u, ⟨(t : ℝ) / ε, div_nonneg t.2.1 hε.le, (div_le_one hε).2 ht⟩), h ▸ ?_⟩
          show κ ((i, u), τ ((t : ℝ) / ε)) = _
          congr 2
          refine Subtype.ext ?_
          rw [hτ ⟨div_nonneg t.2.1 hε.le, (div_le_one hε).2 ht⟩, mul_div_cancel₀ _ hε.ne']
        · obtain ⟨j, u₁, u₂, hb, h2⟩ := h
          refine ⟨(u₁, 0), hb ▸ ?_⟩
          show κ ((i, u₁), τ 0) = _
          rw [(hκi h2).1]
          congr 2
          exact Subtype.ext (by rw [hτ (left_mem_Icc.2 zero_le_one)]; simp)
      refine ⟨Circle × I, _, 1, Surface.isOfType_cylinder, ?_⟩
      rw [← hrange]
      obtain ⟨h⟩ := nonempty_homeomorph_preimage_of_param
        (f := fun a : Circle × I => w (a.1, (a.2 : ℝ))) (p := S.fibreMk)
        (P := fun a : (Circle × I) × Circle => P ((a.1.1, (a.1.2 : ℝ)), a.2))
        (fun a a' h => by
          obtain ⟨-, h1, h2⟩ := hκi h
          refine Prod.ext h1 (Subtype.ext (mul_left_cancel₀ hε.ne' ?_))
          rw [← hτ a.2.2, ← hτ a'.2.2, h2])
        (hPc.comp (((continuous_fst.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          continuous_snd))
        (fun a => hPp _) (fun a => hPi (a.1, (a.2 : ℝ))) fun a x hx => hPs (a.1, (a.2 : ℝ)) x hx
      exact ⟨h.symm⟩
    · -- round a marked point
      refine ⟨closedBall (0 : ℂ) 1, _, 0, Surface.isOfType_closedBall_complex, ?_⟩
      have : π ⁻¹' (ψ₀ (Sum.inr l) '' closedBall 0 s) = D (e.symm l) '' closedBall 0 s := by
        ext b
        refine ⟨?_, ?_⟩
        · rintro ⟨z, hz, h⟩
          exact ⟨z, hz, huniq h (hDbd _ z)⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, rfl⟩
      rw [this]
      obtain ⟨h⟩ := hDp (e.symm l) s hs
      exact ⟨h.symm⟩

/-- **Cutting a Seifert fibred manifold.** A compact connected Seifert fibred manifold is cut by
finitely many tori into planar surfaces with boundary times the circle. -/
theorem SeifertFibration.exists_planar_pieces (S : SeifertFibration M) [CompactSpace M]
    [ConnectedSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ (n : ℕ) (c : (Fin n × (Circle × Circle)) × ℝ → M) (m : ℕ) (P : Fin m → Set M),
      IsOpenEmbedding c ∧ (∀ i, IsClosed (P i)) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      ⋃ i, P i = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∧
      ∀ i, ∃ (Z : Type) (_ : TopologicalSpace Z) (k : ℕ),
        Surface.IsOfType Z 0 (k + 1) 0 ∧ Nonempty (↥(P i) ≃ₜ Z × Circle) := by
  classical
  have := hM.t2Space
  obtain ⟨X, _, _, _, _, ⟨_⟩, π, m, ψ, hπ, hπs, hm, hψ, hinj, huniq, hreg, hdisc⟩ :=
    S.exists_marked_surface
  have : CompactSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.compactSpace S.continuous_fibreMk
  have : Nonempty (Quotient S.fibres) := (inferInstance : Nonempty M).map S.fibreMk
  obtain ⟨N, a, n, w, s, μ, g, K, k, hw, hwψ, hs, hμ, hgc, hgi, hgψ, hK, hKt, hdisj, hu⟩ :=
    Surface.exists_surface_cut hm hψ hinj
  set E : Fin m ⊕ Fin a ⊕ Unit → Set X := Sum.elim (fun i => ψ i '' closedBall 0 (s i))
    (Sum.elim (fun j => μ j '' {z | |z.2| ≤ 1}) fun _ : Unit => g '' K)
  let U : Set X := {x | ∀ i, x ≠ ψ i 0}
  have hU : ∀ b b', π b = π b' → π b ∈ U → b = b' := huniq
  have hπj : ∀ x, π (invFun π x) = x := fun x => invFun_eq (hπs x)
  have hjc : ContinuousOn (invFun π) U := continuousOn_invFun_of_unique hπ hπs hU
  have hlift : ∀ {b x}, x ∈ U → π b = x → b = invFun π x := fun {b x} hx h =>
    hU _ _ (h.trans (hπj x).symm) (h.symm ▸ hx)
  have htriv : ∀ {x}, x ∈ U → ∃ A ∈ 𝓝 (invFun π x), ∃ (Φ : M × Quotient S.fibres → Circle)
      (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ := fun {x} hx =>
    (hreg _ fun i => by rw [hπj]; exact hx i).1
  have hint : ∀ {y}, π (S.fibreMk y) ∈ U → y ∉ TopManifold.boundary 3 M := fun {y} hy =>
    (hreg _ hy).2 y rfl
  -- tori over the circles
  have hwi : ∀ i, IsOpenEmbedding fun z : Circle × ℝ => invFun π (w ((i, z.1), z.2)) := fun i => by
    have hi : IsOpenEmbedding fun u : Circle => (i, u) :=
      .of_continuous_injective_isOpenMap (continuous_const.prodMk continuous_id)
        (fun u v h => congrArg Prod.snd h) fun O hO => by
          rw [← singleton_prod]
          exact (isOpen_discrete _).prod hO
    exact isOpenEmbedding_invFun_comp hπ hπs hU (hw.comp (hi.prodMap IsOpenEmbedding.id))
      fun z => hwψ _
  choose cw hcw hcwp hcwI using fun i => S.exists_torus_collar (hwi i)
    (fun z => htriv (hwψ _)) (by
      rintro x ⟨z, hz⟩
      exact hint (show π (S.fibreMk x) ∈ U by rw [← hz, hπj]; exact hwψ _))
  have hwπ : ∀ i q, π (S.fibreMk (cw i q)) = w ((i, q.1.1), q.2) := fun i q => by
    rw [hcwp, hπj]
  -- the Möbius bands
  choose cf V hcf hcfp hVc hVd hVu hVt using fun j => S.exists_fold_cut
    (μ := fun z => invFun π (μ j z))
    (hjc.comp_continuous (hμ j).1 (hμ j).2.2.2.1)
    (fun u t => congrArg (invFun π) ((hμ j).2.1 u t))
    (fun z => htriv ((hμ j).2.2.2.1 z))
    (fun z z' hz hz' h => (hμ j).2.2.1 z z' hz hz' ((rightInverse_invFun hπs).injective h))
    (fun x z _ hx => hint (show π (S.fibreMk x) ∈ U by rw [hx, hπj]; exact (hμ j).2.2.2.1 z))
    hM
  have hcfπ : ∀ j q, ∃ z : Circle × ℝ, |z.2| < 3 / 4 ∧ π (S.fibreMk (cf j q)) = μ j z :=
    fun j q => by
      obtain ⟨z, hz, h⟩ := hcfp j q
      exact ⟨z, hz, by rw [h, hπj]⟩
  have hcfE : ∀ j q, π (S.fibreMk (cf j q)) ∈ E (Sum.inr (Sum.inl j)) := fun j q => by
    obtain ⟨z, hz, h⟩ := hcfπ j q
    exact ⟨z, show |z.2| ≤ 1 by linarith, h.symm⟩
  -- all the tori
  let I₁ := Fin N ⊕ Fin a × Fin 2
  let eI := Fintype.equivFin I₁
  let C : I₁ → (Circle × Circle) × ℝ → M :=
    Sum.elim cw fun p q => cf p.1 ((p.2, q.1), q.2)
  have hCc : ∀ l, Continuous (C l) := by
    rintro (i | p)
    · exact (hcw i).continuous
    · exact (hcf p.1).continuous.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hCinj : ∀ l l' q q', C l q = C l' q' → l = l' ∧ q = q' := by
    rintro (i | ⟨j, l⟩) (i' | ⟨j', l'⟩) q q' h <;> simp only [C, Sum.elim_inl, Sum.elim_inr] at h
    · have h' := hwπ i q
      rw [h, hwπ] at h'
      obtain rfl : i' = i := congrArg (fun p => p.1.1) (hw.injective h')
      exact ⟨rfl, (hcw i').injective h⟩
    · obtain ⟨z, hz, hzz⟩ := hcfπ j' ((l', q'.1), q'.2)
      rw [← h, hwπ] at hzz
      exact absurd hzz ((hμ j').2.2.2.2 _ z hz)
    · obtain ⟨z, hz, hzz⟩ := hcfπ j ((l, q.1), q.2)
      rw [h, hwπ] at hzz
      exact absurd hzz ((hμ j).2.2.2.2 _ z hz)
    · obtain rfl : j = j' := by_contra fun hne => disjoint_left.1
        (hdisj (show (Sum.inr (Sum.inl j) : Fin m ⊕ Fin a ⊕ Unit) ≠ Sum.inr (Sum.inl j') by
          simpa using hne)) (hcfE j _) (h ▸ hcfE j' _)
      have h' := (hcf j).injective h
      simp only [Prod.mk.injEq] at h'
      exact ⟨by rw [h'.1.1], Prod.ext h'.1.2 h'.2⟩
  let c : (Fin (Fintype.card I₁) × (Circle × Circle)) × ℝ → M :=
    fun p => C (eI.symm p.1.1) (p.1.2, p.2)
  have hc : IsOpenEmbedding c := by
    refine isOpenEmbedding_of_torusCylinders hM ?_ ?_ fun p => ?_
    · rw [((Homeomorph.prodAssoc _ _ _).symm.isQuotientMap).continuous_iff]
      refine continuous_prod_of_discrete_left.2 fun l => ?_
      show Continuous fun z => C (eI.symm l) z
      exact hCc _
    · rintro ⟨⟨l, x⟩, t⟩ ⟨⟨l', x'⟩, t'⟩ h
      obtain ⟨h1, h2⟩ := hCinj _ _ _ _ h
      simp only [Prod.mk.injEq] at h2
      exact Prod.ext (Prod.ext (eI.symm.injective h1) h2.1) h2.2
    · refine hint ?_
      show π (S.fibreMk (C (eI.symm p.1.1) (p.1.2, p.2))) ∈ U
      rcases eI.symm p.1.1 with i | ⟨j, l⟩
      · exact (hwπ i _).symm ▸ hwψ _
      · obtain ⟨z, -, hz⟩ := hcfπ j ((l, p.1.2), p.2)
        exact hz.symm ▸ (hμ j).2.2.2.1 z
  -- the pieces
  let J₁ := Fin m ⊕ (Fin a × Fin 3) ⊕ Unit
  let eP := Fintype.equivFin J₁
  let θ : J₁ → Fin m ⊕ Fin a ⊕ Unit :=
    Sum.elim Sum.inl (Sum.elim (fun p => Sum.inr (Sum.inl p.1)) fun u => Sum.inr (Sum.inr u))
  let Q : J₁ → Set M := Sum.elim (fun i => S.fibreMk ⁻¹' (π ⁻¹' E (Sum.inl i)))
    (Sum.elim (fun p => V p.1 p.2) fun u => S.fibreMk ⁻¹' (π ⁻¹' E (Sum.inr (Sum.inr u))))
  have hcont : Continuous fun x => π (S.fibreMk x) := hπ.comp S.continuous_fibreMk
  have hEμ : ∀ j x, S.fibreMk x ∈ (fun z => invFun π (μ j z)) '' {z | |z.2| ≤ 1} ↔
      π (S.fibreMk x) ∈ E (Sum.inr (Sum.inl j)) := fun j x => by
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, by rw [← h, hπj]⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, (hlift ((hμ j).2.2.2.1 z) h.symm).symm⟩
  have hQθ : ∀ l x, x ∈ Q l → π (S.fibreMk x) ∈ E (θ l) := by
    rintro (i | ⟨j, l⟩ | u) x hx
    · exact hx
    · exact (hEμ j x).1 ((hVu j).subset (mem_iUnion.2 ⟨l, hx⟩)).1
    · exact hx
  have hQd : ∀ l l', l ≠ l' → Disjoint (Q l) (Q l') := by
    intro l l' hne
    by_cases hθ : θ l = θ l'
    · rcases l with i | ⟨j, k₁⟩ | u <;> rcases l' with i' | ⟨j', k₁'⟩ | u' <;>
        simp only [θ, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
          at hθ
      · exact absurd (congrArg _ hθ) hne
      · subst hθ
        exact hVd j fun h => hne (congrArg (fun k => Sum.inr (Sum.inl (j, k))) h)
      · exact absurd (congrArg (fun v => Sum.inr (Sum.inr v)) (Subsingleton.elim u u')) hne
    · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 (hdisj hθ) (hQθ l x hx) (hQθ l' x hx')
  refine ⟨_, c, _, fun i => Q (eP.symm i), hc, fun i => ?_,
    fun i i' hne => hQd _ _ (eP.symm.injective.ne hne), ?_, fun i => ?_⟩
  · show IsClosed (Q (eP.symm i))
    rcases eP.symm i with i | ⟨j, l⟩ | u
    · exact ((isCompact_closedBall _ _).image (hψ i).continuous).isClosed.preimage hcont
    · exact hVc j l
    · exact (hK.image hgc).isClosed.preimage hcont
  · rw [eP.symm.surjective.iUnion_comp Q]
    apply subset_antisymm
    · rintro x hx ⟨⟨⟨l', q⟩, t⟩, ht, rfl⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hx
      have hE := hQθ l _ hl
      change C (eI.symm l') (q, t) ∈ Q l at hl
      change π (S.fibreMk (C (eI.symm l') (q, t))) ∈ E (θ l) at hE
      generalize eI.symm l' = L at hl hE
      rcases L with i | ⟨j, k'⟩
      · simp only [C, Sum.elim_inl, hwπ] at hE
        exact (hu.subset (mem_iUnion.2 ⟨_, hE⟩)) ⟨_, ht, rfl⟩
      · have hθ : θ l = Sum.inr (Sum.inl j) := by_contra fun hne =>
          disjoint_left.1 (hdisj hne) hE (hcfE j _)
        rcases l with i | ⟨j', k''⟩ | u <;> simp only [θ, Sum.elim_inl, Sum.elim_inr,
          Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at hθ
        subst hθ
        exact ((hVu j').subset (mem_iUnion.2 ⟨k'', hl⟩)).2 ⟨((k', q), t), ht, rfl⟩
    · intro x hx
      by_cases hb : π (S.fibreMk x) ∈ w '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
      · obtain ⟨⟨⟨i, u⟩, t⟩, ht, htx⟩ := hb
        obtain ⟨q, hq, hqx⟩ := (hcwI i (Ioo (-1 : ℝ) 1)).ge
          ⟨(u, t), ht, (hlift (hwψ _) htx.symm).symm⟩
        exact absurd ⟨((eI (Sum.inl i), q.1), q.2), hq, by simp [c, C, hqx]⟩ hx
      · obtain ⟨l, hl⟩ := mem_iUnion.1 (hu.ge hb)
        rcases l with i | j | u
        · exact mem_iUnion.2 ⟨Sum.inl i, hl⟩
        · obtain ⟨k₁, hk⟩ := mem_iUnion.1 ((hVu j).ge ⟨(hEμ j x).2 hl, fun h => by
            obtain ⟨⟨⟨k', q⟩, t⟩, ht, rfl⟩ := h
            exact hx ⟨((eI (Sum.inr (j, k')), q), t), ht, by simp [c, C]⟩⟩)
          exact mem_iUnion.2 ⟨Sum.inr (Sum.inl (j, k₁)), hk⟩
        · exact mem_iUnion.2 ⟨Sum.inr (Sum.inr u), hl⟩
  · show ∃ (Z : Type) (_ : TopologicalSpace Z) (k : ℕ),
      Surface.IsOfType Z 0 (k + 1) 0 ∧ Nonempty (↥(Q (eP.symm i)) ≃ₜ Z × Circle)
    rcases eP.symm i with i | ⟨j, l⟩ | u
    · refine hdisc i _ (hs i) fun i' hne h => ?_
      exact disjoint_left.1 (hdisj (Sum.inl_injective.ne hne))
        (mem_image_of_mem _ (mem_closedBall_self (hs i').le)) h
    · obtain ⟨Z, k', hZ, hV⟩ := hVt j l
      exact ⟨↥Z, _, k', hZ, hV⟩
    · obtain ⟨P, hPc, hPp, hPi, hPs⟩ := S.exists_planar_param
        (hjc.comp_continuous hgc hgψ) ((rightInverse_invFun hπs).injective.comp hgi)
        (fun z => htriv (hgψ z)) (by
          rintro x ⟨z, hz⟩
          exact hint (show π (S.fibreMk x) ∈ U by
            rw [← hz]; exact (hπj (g z)).symm ▸ hgψ z))
      have : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
      obtain ⟨h⟩ := nonempty_homeomorph_preimage_of_param
        (f := fun z : ↥K => invFun π (g z)) (p := S.fibreMk)
        (P := fun q : ↥K × Circle => P (q.1.1, q.2))
        (fun z z' h => Subtype.ext (hgi ((rightInverse_invFun hπs).injective h)))
        (hPc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
        (fun q => hPp _) (fun z => hPi z.1) fun z x hx => hPs z.1 x hx
      have hr : range (fun z : ↥K => invFun π (g z)) = π ⁻¹' E (Sum.inr (Sum.inr u)) := by
        ext b
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨z, z.2, (hπj _).symm⟩
        · rintro ⟨z, hz, hb⟩
          exact ⟨⟨z, hz⟩, (hlift (hgψ z) hb.symm).symm⟩
      rw [hr] at h
      exact ⟨↥K, _, k, hKt, ⟨h.symm⟩⟩

end Manifold3

namespace TuraevViro

/-- **Seifert fibred manifolds do not grow.** -/
theorem seifertBound : Assembly.SeifertBound := by
  intro M _ hM _ S T
  have := hM.compactSpace
  obtain ⟨n, c, m, P, hc, hPc, hP, hu, hZ⟩ := S.exists_planar_pieces hM.manifold
  refine upperGrowthRate_le_zero_of_cutTori cutTorusBound hM c hc P hPc hP hu (fun i => ?_) T
  obtain ⟨Z, _, k, hk, ⟨e⟩⟩ := hZ i
  exact upperGrowthRate_le_zero_of_isOfType_prod_circle hk e

end TuraevViro

end
