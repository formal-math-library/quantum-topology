import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.MeetingLoops
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.SmoothingClasses
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SelfCrossing
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# The product relation

For two elements of the fundamental group of an oriented three-manifold some link with these
classes is, at `A = -1`, minus the sum of a knot with the class of their product and one with that
of the quotient.
-/

noncomputable section

open Set Module Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [PathConnectedSpace M] {x₀ : M}

/-- **The product relation.** For classes `g` and `h` a link with these classes is at `A = -1`
minus the sum of two knots, one with the class `g * h` and one with the class `g * h⁻¹`, up to
direction. -/
theorem exists_crossing_relation (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    (R : Type*) [CommRing R] (g h : FundamentalGroup M x₀) :
    ∃ (L LA LB : FramedLink I M) (e : Fin 2 ≃ Fin L.numComponents),
      LoopRepresents (L.curve (e 0)) g ∧ LoopRepresents (L.curve (e 1)) h ∧
      LA.numComponents = 1 ∧ LB.numComponents = 1 ∧
      (∀ i, LoopRepresents (LA.curve i) (g * h) ∨ LoopRepresents (LA.curve i) (g * h)⁻¹) ∧
      (∀ i, LoopRepresents (LB.curve i) (g * h⁻¹) ∨ LoopRepresents (LB.curve i) (g * h⁻¹)⁻¹) ∧
      SkeinModule.mk o R (-1) L = -SkeinModule.mk o R (-1) LA - SkeinModule.mk o R (-1) LB := by
  obtain ⟨Φ, w, ε, r, hΦ, hper, hε, hr, himm, hhit, hstatic, hreg, honly, hT⟩ :=
    exists_meeting_loops (I := I) hE ![g⁻¹, h⁻¹]
  obtain ⟨φ, C, δ, c, b, -, -, -, hb, -, -, -, LA, LB, hφ, hC, -, hCA, hCB, hδ, hδ1, -, -, hbΦ,
      -, -, -, -, -, hbox₁, hbox₂, -⟩ :=
    exists_self_crossing hE o hΦ hper (i₀ := 0) (j₀ := 1) (s₀ := 0) (t₀ := 0) (u₀ := 0) hε hr himm
      hhit (fun s u _ hu => hstatic s u (by simpa using hu)) hreg
      (fun e => absurd e Fin.zero_ne_one) fun i j s t u hs e => by
        refine (honly i j s t u (by simpa using hs) e).imp_right fun ⟨hs0, hne, hk, hm⟩ => ?_
        simp only [zero_add]
        refine ⟨hs0, ?_⟩
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hne
          | exact .inl ⟨rfl, hk, rfl, hm⟩
          | exact .inr ⟨rfl, hk, rfl, hm⟩
  set ι := MonoidHom.id (FundamentalGroup M x₀)
  let F : Fin 2 → C(ℝ × ℝ, M) := fun i =>
    ⟨fun p => (Φ i p).proj, (FiberBundle.continuous_proj E _).comp (hΦ i).continuous⟩
  have hFper : ∀ i s t, F i (s, t + 1) = F i (s, t) := fun i s t =>
    congrArg TotalSpace.proj (hper i s t)
  let c₀ : Fin 2 → C(ℝ, M) := fun i => (F i).comp ⟨fun t => (0, t), by fun_prop⟩
  have hc₀ : ∀ i, transport ι (F i) (0, 0) (0, 1) = w⁻¹ * ![g⁻¹, h⁻¹] i * w := fun i => by
    rw [← hT i (c₀ i) fun t => rfl, transport_comp]
    rfl
  let L : FramedLink I M := ⟨2, b, hb⟩
  have hcurve : ∀ (i : Fin 2) t,
      L.curve i t = F i (0 + (if i = 0 then c * crossingBump δ 0 t else 0), t) := hbΦ
  -- the components
  have hrep : ∀ i : Fin 2, LoopRepresents (L.curve i) (![g, h] i) := fun i => by
    let K : C(ℝ × ℝ, M) := (F i).comp
      ⟨fun p => (0 + p.1 * (if i = 0 then c * crossingBump δ 0 p.2 else 0), p.2), by
        have := (contDiff_crossingBump hδ hδ1 0).continuous
        split_ifs <;> fun_prop⟩
    have h0 : LoopRepresents (fun t => K (0, t)) (transport ι (c₀ i) 0 1)⁻¹ := by
      rw [show (fun t => K (0, t)) = ⇑(c₀ i) from funext fun t => by simp [K, c₀]]
      exact loopRepresents_transport_inv (c₀ i) fun t => hFper i 0 t
    have h1 := LoopRepresents.of_homotopy (H := K) (fun s t => by
      show F i (_, t + 1) = F i (_, t)
      rw [periodic_crossingBump δ 0 t, hFper]) h0
    rw [show L.curve i = fun t => K (1, t) from funext fun t => by simp [K, hcurve]]
    refine h1.of_isConj (isConj_iff.2 ⟨w, ?_⟩)
    rw [transport_comp]
    show w * (transport ι (F i) (0, 0) (0, 1))⁻¹ * w⁻¹ = _
    rw [hc₀]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      group
  -- the loops based at the middle of the under arc
  set φ' : C(EuclideanSpace ℝ (Fin 3), M) := ⟨φ, hφ.1.continuous⟩
  have hmid : crossingBump δ 0 0 = bend 0 := by
    simpa using crossingBump_add δ 0 (b := 0) (by norm_num) 0
  have htop : modelPoint 0 0 (bend 0) ∈ modelBox := modelPoint_mem_modelBox.2
    ⟨by norm_num, by norm_num, by rw [abs_of_nonneg (bend_nonneg 0)]; linarith [bend_le 0]⟩
  have h₁ : L.curve (0 : Fin 2) 0 = φ (modelPoint 0 0 (bend 0)) := by
    rw [hbox₁ _ htop rfl, hcurve]
    simp [F, hmid]
  have h0box : (0 : EuclideanSpace ℝ (Fin 3)) ∈ modelBox := fun i => by simp
  have h₂ : L.curve (1 : Fin 2) 0 = φ 0 := by
    rw [hbox₂ 0 h0box rfl rfl, hcurve]
    simp [F]
  obtain ⟨nA, nB, hAB⟩ := smoothing_classes (x₀ := x₀) hφ (L := L) hC hCA hCB
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) Fin.zero_ne_one
    (fun k => Fin.eq_zero_or_eq_succ k |>.imp id fun ⟨l, hl⟩ => hl.trans (by fin_cases l; rfl))
    h₁ h₂
  let seg : C(ℝ, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun l => modelPoint 0 0 (l * bend 0), continuous_modelPoint (by fun_prop) (by fun_prop)
      (by fun_prop)⟩
  have hside : transport ι φ' 0 (modelPoint 0 0 (bend 0)) =
      transport ι (F 0) (0, 0) (c * bend 0, 0) := by
    have e := transport_eq_of_eqOn (ρ := ι) (F 0) (φ'.comp seg)
      ⟨fun l => (c * (l * bend 0), 0), by fun_prop⟩ fun l hl => by
        have hl' : |l * bend 0| < 1 := by
          rw [abs_mul, abs_of_nonneg hl.1, abs_of_nonneg (bend_nonneg 0)]
          nlinarith [hl.1, hl.2, bend_nonneg 0, bend_le 0]
        simpa [φ', seg, F] using hbox₁ (modelPoint 0 0 (l * bend 0))
          (modelPoint_mem_modelBox.2 ⟨by norm_num, by norm_num, hl'⟩) rfl
    have hz : modelPoint 0 0 0 = 0 := ((eq_modelPoint_iff (p := 0)).2 ⟨rfl, rfl, rfl⟩).symm
    simpa [transport_comp, seg, hz] using e
  have hsc₀ : transport ι φ' 0 (modelPoint 0 0 (bend 0)) *
      transport ι (curveMap L (0 : Fin 2)) 0 (0 + 1) *
      transport ι φ' (modelPoint 0 0 (bend 0)) 0 = w⁻¹ * g⁻¹ * w := by
    have hb0 : crossingBump δ 0 1 = bend 0 := by
      simpa [hmid] using periodic_crossingBump δ 0 0
    let θ : C(ℝ, ℝ × ℝ) := ⟨fun t => (c * crossingBump δ 0 t, t), by
      have := (contDiff_crossingBump hδ hδ1 0).continuous
      fun_prop⟩
    rw [show curveMap L (0 : Fin 2) = (F 0).comp θ from
        ContinuousMap.ext fun t => (hcurve 0 t).trans (by simp [θ]),
      transport_comp, ← transport_inv φ' 0 (modelPoint 0 0 (bend 0)), hside, transport_inv]
    simp only [θ, ContinuousMap.coe_mk, zero_add, hmid, hb0]
    have hshift : transport ι (F 0) (c * bend 0, 0) (0, 0) =
        transport ι (F 0) (c * bend 0, 1) (0, 1) := by
      have hs : (F 0).comp ⟨fun p => (p.1, p.2 + 1), by fun_prop⟩ = F 0 :=
        ContinuousMap.ext fun p => hFper 0 p.1 p.2
      conv_lhs => rw [← hs, transport_comp]
      simp
    rw [hshift, transport_mul, transport_mul, hc₀]
    rfl
  have hsc₁ : transport ι (curveMap L (1 : Fin 2)) 0 (0 + 1) = w⁻¹ * h⁻¹ * w := by
    rw [show curveMap L (1 : Fin 2) = (F 1).comp ⟨fun t => (0, t), by fun_prop⟩ from
        ContinuousMap.ext fun t => (hcurve 1 t).trans (by simp), transport_comp]
    simp only [ContinuousMap.coe_mk, zero_add]
    exact hc₀ 1
  simp only [φ'] at hsc₀
  rw [hsc₀, hsc₁] at hAB
  have conv₁ : ∀ (K : FramedLink I M), (∀ k,
      LoopRepresents (K.curve k) (w⁻¹ * g⁻¹ * w * (w⁻¹ * h⁻¹ * w)) ∨
        LoopRepresents (K.curve k) (w⁻¹ * g⁻¹ * w * (w⁻¹ * h⁻¹ * w))⁻¹) →
      ∀ k, LoopRepresents (K.curve k) (g * h) ∨ LoopRepresents (K.curve k) (g * h)⁻¹ :=
    fun K hK k => (hK k).symm.imp (fun h => h.of_isConj (isConj_iff.2 ⟨g * w, by group⟩))
      fun h => h.of_isConj (isConj_iff.2 ⟨g * w, by group⟩)
  have conv₂ : ∀ (K : FramedLink I M), (∀ k,
      LoopRepresents (K.curve k) (w⁻¹ * g⁻¹ * w * (w⁻¹ * h⁻¹ * w)⁻¹) ∨
        LoopRepresents (K.curve k) (w⁻¹ * g⁻¹ * w * (w⁻¹ * h⁻¹ * w)⁻¹)⁻¹) →
      ∀ k, LoopRepresents (K.curve k) (g * h⁻¹) ∨ LoopRepresents (K.curve k) (g * h⁻¹)⁻¹ :=
    fun K hK k => (hK k).symm.imp (fun h => h.of_isConj (isConj_iff.2 ⟨g * w, by group⟩))
      fun h => h.of_isConj (isConj_iff.2 ⟨g * w, by group⟩)
  have hmk : SkeinModule.mk o R (-1) L =
      -SkeinModule.mk o R (-1) LA - SkeinModule.mk o R (-1) LB := by
    rw [SkeinModule.mk_kauffmanTriple ⟨φ, C, hφ, hC, hCA, hCB⟩]
    simp [sub_eq_add_neg]
  rcases hAB with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact ⟨L, LA, LB, Equiv.refl _, hrep 0, hrep 1, nA, nB, conv₁ LA hA, conv₂ LB hB, hmk⟩
  · exact ⟨L, LB, LA, Equiv.refl _, hrep 0, hrep 1, nB, nA, conv₁ LB hB, conv₂ LA hA,
      hmk.trans (by abel)⟩

end Canon.Skein
