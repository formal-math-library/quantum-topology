/-
The fibres of a Seifert fibred manifold off the singular ones: local products up to the boundary.
-/
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.SeifertBoundary
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.Manifold3.SeifertVolume.Tubes
import Canon.Lemmas.Topology.TrivialPullback

/-!
# Local products of a Seifert fibration with boundary

The interior of a space with a Seifert fibration is an oriented smooth manifold without boundary.
In a local model every fibre off the core, on the boundary or not, has a neighbourhood which is a
product.  So in a compact space all but finitely many points of the space of fibres have one, and
the others are cores of models in the interior.

## Main results

* `Manifold3.exists_oriented_interior`: the interior, oriented.
* `Manifold3.SeifertFibration.exists_isTrivialPullback_of_fst_ne_zero`: products off the cores.
* `Manifold3.SeifertFibration.exists_finite_irregular`: all but finitely many points.
-/

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold

namespace Manifold3

variable {M : Type} [TopologicalSpace M]

/-- The interior of an orientable 3-manifold, as an oriented manifold without boundary. -/
theorem exists_oriented_interior (hM : IsOrientableManifold M) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) 1 N) (_ : T2Space N) (_ : Manifold.Orientation (𝓡 3) N) (ι : N → M),
      IsOpenEmbedding ι ∧ range ι = (TopManifold.boundary 3 M)ᶜ := by
  obtain ⟨ht2, hsc, cs, hman, ⟨o⟩⟩ := hM
  let U : Opens M := ⟨((𝓡∂ 3).boundary M)ᶜ,
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (n := 1) one_ne_zero).isOpen_compl⟩
  have : BoundarylessManifold (𝓡∂ 3) U := ⟨fun {x} =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)⟩
  obtain ⟨o'⟩ := (Manifold.OverEuclidean.isOrientable_iff 3 U).2 ⟨o.restrictOpens U⟩
  refine ⟨Manifold.OverEuclidean 3 U, inferInstance, inferInstance, inferInstance, inferInstance,
    o', fun x : U => (x : M), U.isOpen.isOpenEmbedding_subtypeVal, ?_⟩
  rw [TopManifold.boundary_eq_modelBoundary]
  exact Subtype.range_coe_subtype

/-- An open embedding of a product onto the preimage of an open piece of the base trivialises a
map over that piece. -/
theorem exists_isTrivialPullback_of_isOpenEmbedding {E B V F : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace V] [TopologicalSpace F] [Nonempty F] [Nonempty V]
    {p : E → B} {h : V × F → E} (hh : IsOpenEmbedding h) {g : V → B} (hg : IsOpenEmbedding g)
    (hp : ∀ a, p (h a) = g a.1) (hsat : p ⁻¹' range g ⊆ range h) :
    ∃ (Φ : E × B → F) (Ψ : B × F → E), IsTrivialPullback p id (range g) Φ Ψ := by
  have hinvh : ContinuousOn (invFun h) (range h) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hh.isEmbedding.toHomeomorph.symm.continuous).congr fun x => ?_
    obtain ⟨x, z, rfl⟩ := x
    rw [Set.domRestrict_apply, leftInverse_invFun hh.injective z]
    exact hh.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl
  have hinvg : ContinuousOn (invFun g) (range g) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hg.isEmbedding.toHomeomorph.symm.continuous).congr fun x => ?_
    obtain ⟨x, z, rfl⟩ := x
    rw [Set.domRestrict_apply, leftInverse_invFun hg.injective z]
    exact hg.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl
  refine ⟨fun x => (invFun h x.1).2, fun q => h (invFun g q.1, q.2), ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_snd.comp_continuousOn (hinvh.comp continuous_fst.continuousOn ?_)
    rintro ⟨x, b⟩ ⟨hb, hx⟩
    exact hsat (show p x ∈ range g from (hx : p x = id b) ▸ hb)
  · exact hh.continuous.comp_continuousOn
      ((hinvg.comp continuous_fst.continuousOn fun q hq => hq.1).prodMk continuous_snd.continuousOn)
  · rintro _ ⟨z, rfl⟩ v
    simp [hp, leftInverse_invFun hg.injective z]
  · rintro _ ⟨z, rfl⟩ v
    simp [leftInverse_invFun hh.injective (z, v), leftInverse_invFun hg.injective z]
  · rintro x _ ⟨z, rfl⟩ hx
    obtain ⟨a, rfl⟩ := hsat (show p x ∈ range g from ⟨z, hx.symm⟩)
    have : z = a.1 := hg.injective ((hp a).symm.trans hx).symm
    subst this
    simp [leftInverse_invFun hh.injective a, leftInverse_invFun hg.injective a.1]

/-- Near a point off the core the orbits of the model meet a small piece of the disc only
once. -/
theorem exists_slice_injective {p : ℤ} {q : ℕ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (w₀ : Circle) :
    ∃ ε > 0, ∀ z z' : closedBall (0 : ℂ) 1, ‖(z : ℂ) - z₀‖ < ε → ‖(z' : ℂ) - z₀‖ < ε →
      ∀ η η' : Circle, solidTorusAct p q η (z, w₀) = solidTorusAct p q η' (z', w₀) →
        z = z' ∧ η = η' := by
  obtain ⟨δ, hδ, hδinj⟩ := exists_dist_lt_zpow_eq_one (Int.natCast_ne_zero.mpr hq)
  have hr : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  refine ⟨min (‖z₀‖ / 2) (δ * ‖z₀‖ / 8), by positivity, fun z z' hz hz' η η' h => ?_⟩
  have h₁ : ((η ^ p : Circle) : ℂ) * (z : ℂ) = ((η' ^ p : Circle) : ℂ) * (z' : ℂ) :=
    congrArg (fun y : closedBall (0 : ℂ) 1 × Circle => (y.1 : ℂ)) h
  have h₃ : η ^ (q : ℤ) = η' ^ (q : ℤ) := mul_right_cancel (congrArg Prod.snd h :)
  have h₄ : (η' / η) ^ (q : ℤ) = 1 := by rw [div_zpow, h₃, div_self']
  have h₅ : (z : ℂ) = (((η' / η) ^ p : Circle) : ℂ) * (z' : ℂ) := by
    rw [div_zpow, Circle.coe_div, div_mul_eq_mul_div, ← h₁,
      mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]
  have h₆ : ((η' / η) ^ p) ^ (q : ℤ) = 1 := by
    rw [← zpow_mul, mul_comm, zpow_mul, h₄, one_zpow]
  have h₇ : (η' / η) ^ p = 1 := by
    by_contra hne
    have hd : δ ≤ ‖(((η' / η) ^ p : Circle) : ℂ) - 1‖ := by
      by_contra hlt
      refine hne (hδinj _ ?_ h₆)
      rw [show dist ((η' / η) ^ p) (1 : Circle) =
          dist (((η' / η) ^ p : Circle) : ℂ) ((1 : Circle) : ℂ) from rfl, dist_eq_norm,
        Circle.coe_one]
      exact not_le.mp hlt
    have hm := lt_min_iff.1 hz
    have hm' := lt_min_iff.1 hz'
    have hz'n : ‖z₀‖ / 2 ≤ ‖(z' : ℂ)‖ := by
      have := norm_sub_norm_le z₀ (z' : ℂ)
      rw [norm_sub_rev] at this
      linarith [hm'.1]
    have hge : δ * (‖z₀‖ / 2) ≤ ‖(z : ℂ) - z'‖ := by
      rw [h₅, ← sub_one_mul, norm_mul]
      exact mul_le_mul hd hz'n (by positivity) (norm_nonneg _)
    have hle := norm_sub_le_norm_sub_add_norm_sub (z : ℂ) z₀ z'
    rw [norm_sub_rev z₀ (z' : ℂ)] at hle
    linarith [hm.2, hm'.2, mul_pos hδ hr]
  refine ⟨Subtype.ext ?_, (div_eq_one.mp (eq_one_of_zpow_eq_one hpq h₇ h₄)).symm⟩
  rw [h₅, h₇, Circle.coe_one, one_mul]

variable (S : SeifertFibration M)

/-- Off the core of a local model the projection has a product structure near the fibre, on the
boundary as well as inside. -/
theorem SeifertFibration.exists_isTrivialPullback_of_fst_ne_zero {N U : Set M} {p : ℤ} {q : ℕ}
    {e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle} (hpq : IsCoprime p q) (hq : q ≠ 0)
    (hsat : ∀ a ∈ N, ∀ b, S.fibres.r a b → b ∈ N)
    (he : ∀ a b : N, S.fibres.r a b ↔ ∃ θ, e b = solidTorusAct p q θ (e a))
    (hU : IsOpen U) (hUN : U ⊆ N) {x : N} (hxU : ∀ y, S.fibres.r x y → y ∈ U)
    (hx : ((e x).1 : ℂ) ≠ 0) :
    ∃ A ∈ 𝓝 (S.fibreMk x), ∃ (Φ : M × Quotient S.fibres → Circle)
      (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ := by
  set w₀ := (e x).2
  obtain ⟨ε, hε, hinj⟩ := exists_slice_injective hpq hq hx w₀
  let act : closedBall (0 : ℂ) 1 × Circle → M :=
    fun a => (e.symm (solidTorusAct p q a.2 (a.1, w₀)) : M)
  have hactc : Continuous act := continuous_subtype_val.comp (e.symm.continuous.comp
    ((continuous_solidTorusAct p q).comp
      (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))))
  have hfib : ∀ z η, S.fibreMk (act (z, η)) = S.fibreMk (act (z, 1)) := fun z η =>
    (S.fibreMk_eq_iff.2 ((he _ _).2 ⟨η, by simp [solidTorusAct_one]⟩)).symm
  have hx1 : act ((e x).1, 1) = x := by simp [act, w₀, solidTorusAct_one]
  have hnear : ∀ᶠ z in 𝓝 (e x).1, ∀ η ∈ (univ : Set Circle), act (z, η) ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun η _ =>
      hactc.continuousAt.preimage_mem_nhds (hU.mem_nhds (hxU _ (S.fibreMk_eq_iff.1
        ((congrArg S.fibreMk hx1).symm.trans (hfib _ η).symm))))
  obtain ⟨W, hWU, hW, hxW⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem hnear
    ((continuous_subtype_val.tendsto (e x).1) (ball_mem_nhds ((e x).1 : ℂ) hε)))
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  let h : W × Circle → M := fun a => act (a.1, a.2)
  have hhc : Continuous h :=
    hactc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hhU : ∀ a, h a ∈ U := fun a => (hWU a.1.2).1 a.2 trivial
  have hhi : Injective h := fun a b hab => by
    obtain ⟨h1, h2⟩ := hinj a.1 b.1 (mem_ball_iff_norm.1 (hWU a.1.2).2)
      (mem_ball_iff_norm.1 (hWU b.1.2).2) a.2 b.2 (e.symm.injective (Subtype.ext hab))
    exact Prod.ext (Subtype.ext h1) h2
  have hh : IsOpenEmbedding h := by
    refine .of_continuous_injective_isOpenMap hhc hhi fun V hV => ?_
    obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp
      ((((isOpenMap_solidTorusAct_slice p (Int.natCast_ne_zero.mpr hq) w₀).comp
        (hW.isOpenMap_subtype_val.prodMap IsOpenMap.id)) V hV).preimage e.continuous)
    have himg : h '' V = U ∩ O := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨hhU a, ?_⟩
        change e.symm (solidTorusAct p q a.2 (a.1.1, w₀)) ∈ Subtype.val ⁻¹' O
        rw [hOV]
        exact ⟨a, ha, by simp⟩
      · rintro ⟨hyU, hyO⟩
        have hy : (⟨y, hUN hyU⟩ : N) ∈ Subtype.val ⁻¹' O := hyO
        rw [hOV] at hy
        obtain ⟨a, ha, hay⟩ := hy
        refine ⟨a, ha, ?_⟩
        show ((e.symm (solidTorusAct p q a.2 (a.1.1, w₀)) : N) : M) = y
        simp only [comp_apply, Prod.map, id_eq] at hay
        rw [hay, e.symm_apply_apply]
    rw [himg]
    exact hU.inter hO
  let g : W → Quotient S.fibres := fun z => S.fibreMk (h (z, 1))
  have hg : IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap
      (S.continuous_fibreMk.comp (hhc.comp (by fun_prop))) (fun z z' hz => ?_) fun V hV => ?_
    · obtain ⟨θ, hθ⟩ := (he _ _).1 (S.fibreMk_eq_iff.1 hz)
      simp only [e.apply_symm_apply, solidTorusAct_one] at hθ
      refine Subtype.ext (hinj z.1 z'.1 (mem_ball_iff_norm.1 (hWU z.2).2)
        (mem_ball_iff_norm.1 (hWU z'.2).2) θ 1 ?_).1
      rw [solidTorusAct_one, hθ]
    · have himg : g '' V = S.fibreMk '' (h '' (V ×ˢ univ)) := by
        ext b
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨_, ⟨(z, 1), ⟨hz, trivial⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨⟨z, η⟩, ⟨hz, -⟩, rfl⟩, rfl⟩
          exact ⟨z, hz, (hfib _ η).symm⟩
      rw [himg]
      exact S.isOpenMap_fibreMk _ (hh.isOpenMap _ (hV.prod isOpen_univ))
  obtain ⟨Φ, Ψ, hΦΨ⟩ := exists_isTrivialPullback_of_isOpenEmbedding (p := S.fibreMk) hh hg
    (fun a => hfib _ a.2) fun y hy => by
      obtain ⟨z, hz⟩ := hy
      have hrel := S.fibreMk_eq_iff.1 hz
      obtain ⟨θ, hθ⟩ := (he (e.symm (solidTorusAct p q 1 (z.1, w₀)))
        ⟨y, hsat _ (e.symm _).2 y hrel⟩).1 hrel
      refine ⟨(z, θ), ?_⟩
      simp only [e.apply_symm_apply, solidTorusAct_one] at hθ
      simp [h, act, ← hθ]
  exact ⟨range g, hg.isOpen_range.mem_nhds ⟨⟨_, hxW⟩, congrArg S.fibreMk hx1⟩, Φ, Ψ, hΦΨ⟩

/-- In a compact space the projection is a product near all but finitely many fibres, and these
are cores of local models in the interior. -/
theorem SeifertFibration.exists_finite_irregular [CompactSpace M] :
    ∃ F : Set (Quotient S.fibres), F.Finite ∧
      (∀ b ∉ F, ∃ A ∈ 𝓝 b, ∃ (Φ : M × Quotient S.fibres → Circle)
        (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ) ∧
      ∀ x, S.fibreMk x ∈ F → x ∉ TopManifold.boundary 3 M := by
  have := S.t2Space_fibreSpace
  have : CompactSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.compactSpace S.continuous_fibreMk
  let F : Set (Quotient S.fibres) := {b | ¬ ∃ A ∈ 𝓝 b, ∃ (Φ : M × Quotient S.fibres → Circle)
    (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ}
  have key : ∀ b : Quotient S.fibres, ∃ (O : Set (Quotient S.fibres)) (c : Quotient S.fibres),
      b ∈ O ∧ IsOpen O ∧
      ∀ x, S.fibreMk x ∈ O → S.fibreMk x ∈ F →
        S.fibreMk x = c ∧ x ∉ TopManifold.boundary 3 M := by
    intro b
    obtain ⟨x₀, rfl⟩ := S.fibreMk_surjective b
    obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds_nat x₀
    obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
    refine ⟨(S.fibreMk '' Uᶜ)ᶜ, S.fibreMk (e.symm (⟨0, mem_closedBall_self zero_le_one⟩, 1) : M),
      ?_, (hU.isClosed_compl.isCompact.image S.continuous_fibreMk).isClosed.isOpen_compl,
      fun x hx hxF => ?_⟩
    · rintro ⟨y, hy, hyx⟩
      exact hy (hcU (S.fibreMk_eq_iff.1 hyx))
    · have hxfib : ∀ y, S.fibres.r x y → y ∈ U := fun y hxy => by
        by_contra hy
        exact hx ⟨y, hy, S.fibreMk_eq_iff.2 (S.fibres.symm hxy)⟩
      have hxU := hxfib x (S.fibres.refl x)
      have h0 : ((e ⟨x, hUN hxU⟩).1 : ℂ) = 0 := by
        by_contra h
        exact hxF (S.exists_isTrivialPullback_of_fst_ne_zero hpq hq hsat he hU hUN
          (x := ⟨x, hUN hxU⟩) hxfib h)
      refine ⟨?_, fun hb => ?_⟩
      · obtain ⟨θ, hθ⟩ := fibredSolidTorus_rel_iff.1 ((fibredSolidTorus_rel_core (p := p)
          (Int.natCast_ne_zero.mpr hq) (1 : Circle) (e ⟨x, hUN hxU⟩)).2 h0)
        refine S.fibreMk_eq_iff.2 (S.fibres.symm ((he _ ⟨x, hUN hxU⟩).2 ⟨θ, ?_⟩))
        rw [e.apply_symm_apply, ← hθ]
      · have := (mem_boundary_iff_norm_fst (e := e) hU hUN (y := ⟨x, hUN hxU⟩) hxU).1 hb
        rw [h0, norm_zero] at this
        exact zero_ne_one this
  choose O c hbO hO hOc using key
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO fun b _ => mem_iUnion.2 ⟨b, hbO b⟩
  refine ⟨F, (t.finite_toSet.image c).subset fun b hb => ?_, fun b hb => not_not.1 hb,
    fun x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ (S.fibreMk x)))
    exact ⟨i, hi, (hOc i x hxi hb).1.symm⟩
  · exact (hOc _ x (hbO _) hx).2

end Manifold3

end
