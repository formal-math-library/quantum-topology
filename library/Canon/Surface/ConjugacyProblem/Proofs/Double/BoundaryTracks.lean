/-
A homeomorphism of a bordered surface homotopic to the identity is isotopic to it.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryFix
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SurfaceIsotopy
import Canon.Surface.ConjugacyProblem.Proofs.Double.Essential

/-!
# Homotopic to the identity, isotopic to the identity

Let a homeomorphism of a bordered surface, whose double has genus at least two, be homotopic to
the identity.  It keeps each boundary circle and shifts it; as what commutes with a boundary loop
is a power of it, a lift of the shift has the classes of the tracks of the homotopy.  Undoing the
shift in a collar leaves a homeomorphism which fixes the path classes of the boundary, so it is
isotopic to the identity.

* `NormalSurfaces.Conjugacy.IsCutDouble.mk_eq_one_of_homotopic`
-/

open Set Function Topology TopManifold Homeomorph
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fromPath)

namespace NormalSurfaces.Conjugacy

/-- The end of a family of homeomorphisms from the identity has the trivial mapping class. -/
theorem mk_eq_one_of_family {X : Type*} [TopologicalSpace X] {G : I → X ≃ₜ X}
    (hG : Continuous fun q : I × X => G q.1 q.2) (h0 : G 0 = Homeomorph.refl X) :
    MappingClassGroup.mk (G 1) = 1 :=
  mk_eq_mk_iff_isotopicThrough.2 (isotopicThrough_iff.2
    ⟨⟨fun p => G (σ p.1) p.2, hG.comp (f := fun p : I × X => (σ p.1, p.2)) (by fun_prop)⟩,
      fun x => by simp, fun x => by simp [h0],
      fun t => ⟨G (σ t), Subgroup.mem_top _, fun _ => rfl⟩⟩)

/-- The end of a motion through homeomorphisms has the trivial mapping class. -/
theorem mk_eq_one_of_levelHomeomorph {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X)
    (E : I × X ≃ₜ I × X) (hlev : ∀ p, (E p).1 = p.1) (h0 : ∀ x, E (0, x) = (0, x))
    (h1 : ∀ x, E (1, x) = (1, g x)) : MappingClassGroup.mk g = 1 := by
  have hinv : ∀ p, (E.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← E.apply_symm_apply p, hlev]
  let G : I → X ≃ₜ X := fun t =>
    { toFun := fun x => (E (t, x)).2
      invFun := fun x => (E.symm (t, x)).2
      left_inv := fun x => by
        show (E.symm (t, (E (t, x)).2)).2 = x
        rw [show (t, (E (t, x)).2) = E (t, x) from Prod.ext (hlev (t, x)).symm rfl,
          E.symm_apply_apply]
      right_inv := fun x => by
        show (E (t, (E.symm (t, x)).2)).2 = x
        rw [show (t, (E.symm (t, x)).2) = E.symm (t, x) from Prod.ext (hinv (t, x)).symm rfl,
          E.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := mk_eq_one_of_family (G := G) (show Continuous fun q : I × X => (E q).2 by fun_prop)
    (Homeomorph.ext fun x => congrArg Prod.snd (h0 x))
  rwa [show G 1 = g from Homeomorph.ext fun x => congrArg Prod.snd (h1 x)] at this

variable {P : Canon.MarkedSurface} {G k : ℕ} {J₁ J₂ : P.carrier → Surface.standard G}
  {x : Fin k → Canon.SimpleClosedCurve (𝓡 2) (Surface.standard G)} {a : Fin k → ℝ → P.carrier}

namespace IsCutDouble

variable (h : IsCutDouble J₁ J₂ x a)
include h

theorem loop_injective_mod (i : Fin k) (s t : ℝ) (e : a i s = a i t) : ∃ n : ℤ, t = s + n :=
  (x i).injective_mod s t (by rw [← h.lift, ← h.lift, e])

/-- A homeomorphism carries each boundary circle into one of them. -/
theorem exists_range_subset (v : P.carrier ≃ₜ P.carrier) (i : Fin k) :
    ∃ i', range (v ∘ a i) ⊆ range (a i') := by
  have hcl : ∀ j, IsClosed (range (a j)) := fun j =>
    ((h.periodic_loop j).compact_of_continuous one_ne_zero (h.continuous_loop j)).isClosed
  have hcov : ∀ t, ∃ j, v (a i t) ∈ range (a j) := fun t => mem_iUnion.1 (by
    rw [h.cover, ← boundary_eq, ← TopManifold.image_boundary (n := 2) v]
    exact mem_image_of_mem v (h.loop_mem_boundary i t))
  obtain ⟨i', hi'⟩ := hcov 0
  have hcov' : range (v ∘ a i) ⊆ range (a i') ∪ ⋃ j : {j // j ≠ i'}, range (a j.1) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨j, hj⟩ := hcov t
    by_cases hji : j = i'
    · exact .inl (hji ▸ hj)
    · exact .inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  have hdis : Disjoint (range (a i')) (⋃ j : {j // j ≠ i'}, range (a j.1)) :=
    disjoint_iUnion_right.2 fun j => h.disjoint_loop (Ne.symm j.2)
  exact ⟨i', (isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_range (v.continuous.comp (h.continuous_loop i))) _ _ (hcl i')
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i'} => hcl j.1) hcov'
    (by rw [hdis.inter_eq, inter_empty])).resolve_right fun hsub =>
      disjoint_left.1 hdis hi' (hsub (mem_range_self 0))⟩

/-- The straight motion of the boundary circles to their shifts. -/
private theorem exists_boundaryFamily (g : Fin k → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (hstep : ∀ i t, g i (t + 1) = g i t + 1) (hmono : ∀ i, StrictMono (g i)) :
    ∃ KS : I → P.boundary → P.boundary, Continuous (fun p : I × P.boundary => KS p.1 p.2) ∧
      (∀ s, Bijective (KS s)) ∧ (∀ y, KS 0 y = y) ∧
      ∀ (s : I) i t (ht : a i t ∈ P.boundary),
        (KS s ⟨a i t, ht⟩ : P.carrier) = a i ((1 - s) * t + s * g i t) := by
  classical
  have hint : ∀ i (n : ℤ) t, a i (t + n) = a i t := fun i n t => by
    simpa using (h.periodic_loop i).int_mul n t
  have hshift : ∀ i (n : ℤ) t, g i (t + n) = g i t + n := fun i n t => by
    have h' : Periodic (fun t => g i t - t) 1 := fun t => by
      show g i (t + 1) - (t + 1) = g i t - t
      rw [hstep]; ring
    have := h'.int_mul n t
    simp only [mul_one] at this
    linarith
  have heq : ∀ {i j : Fin k} {s t : ℝ}, a i s = a j t → i = j ∧ ∃ n : ℤ, t = s + n := by
    intro i j s t e
    obtain rfl : i = j := by_contra fun hne =>
      disjoint_left.1 (h.disjoint_loop hne) ⟨s, rfl⟩ ⟨t, e.symm⟩
    exact ⟨rfl, h.loop_injective_mod i s t e⟩
  let φ : I → Fin k → ℝ → ℝ := fun s i t => (1 - s) * t + s * g i t
  have hφ : ∀ s i (n : ℤ) t, φ s i (t + n) = φ s i t + n := fun s i n t => by
    simp only [φ, hshift]; ring
  have hmem : ∀ i t, a i t ∈ P.boundary := fun i t => h.cover ▸ mem_iUnion.2 ⟨i, t, rfl⟩
  have hsurj : ∀ y : P.boundary, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, a i t = y := fun y => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (h.cover.symm ▸ y.2 : (y : P.carrier) ∈ ⋃ i, range (a i))
    refine ⟨i, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    rw [← ht, ← hint i ⌊t⌋ (Int.fract t), Int.fract_add_floor]
  choose idx par hpar hidx using hsurj
  let KS : I → P.boundary → P.boundary := fun s y =>
    ⟨a (idx y) (φ s (idx y) (par y)), hmem _ _⟩
  have hKS : ∀ s i t, (KS s ⟨a i t, hmem i t⟩ : P.carrier) = a i (φ s i t) := fun s i t => by
    obtain ⟨hi, n, hn⟩ := heq (hidx ⟨a i t, hmem i t⟩).symm
    show a (idx _) (φ s (idx _) (par _)) = _
    rw [← hi, hn, hφ, hint]
  have hbd : IsClosed P.boundary := by
    rw [← boundary_eq]
    exact isClosed_boundary_of_forall_exists_chart
      fun p => ⟨chartAt (EuclideanHalfSpace 2) p, mem_chart_source _ p⟩
  have : CompactSpace P.boundary := isCompact_iff_compactSpace.1 hbd.isCompact
  let cov : I × (Fin k × Icc (0 : ℝ) 1) → I × P.boundary := fun p =>
    (p.1, ⟨a p.2.1 p.2.2, hmem _ _⟩)
  have hcov₀ : Continuous fun p : Fin k × Icc (0 : ℝ) 1 => a p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun i => (h.continuous_loop i).comp continuous_subtype_val
  have hcov : Continuous cov :=
    continuous_fst.prodMk ((hcov₀.comp continuous_snd).subtype_mk _)
  have hKc : Continuous fun p : I × P.boundary => KS p.1 p.2 := by
    refine (hcov.isClosedMap.isQuotientMap hcov fun p => ⟨(p.1, idx p.2, ⟨par p.2, hpar p.2⟩),
      Prod.ext rfl (Subtype.ext (hidx p.2))⟩).continuous_iff.2
        (IsInducing.subtypeVal.continuous_iff.2 ?_)
    rw [show Subtype.val ∘ (fun p : I × P.boundary => KS p.1 p.2) ∘ cov =
      fun p => a p.2.1 (φ p.1 p.2.1 p.2.2) from funext fun p => hKS _ _ _]
    have : Continuous fun p : Fin k × (I × Icc (0 : ℝ) 1) => a p.1 (φ p.2.1 p.1 p.2.2) :=
      continuous_prod_of_discrete_left.2 fun i => (h.continuous_loop i).comp
        (show Continuous fun p : I × Icc (0 : ℝ) 1 => (1 - (p.1 : ℝ)) * p.2 + p.1 * g i p.2 by
          have := hg i; fun_prop)
    exact this.comp (f := fun p : I × (Fin k × Icc (0 : ℝ) 1) => (p.2.1, (p.1, p.2.2)))
      (by fun_prop)
  refine ⟨KS, hKc, fun s => ?_, fun y => Subtype.ext (by simp [KS, φ, hidx]),
    fun s i t _ => hKS s i t⟩
  have hφm : ∀ i, StrictMono (φ s i) := fun i t t' htt => by
    show (1 - (s : ℝ)) * t + s * g i t < (1 - s) * t' + s * g i t'
    rcases s.2.1.lt_or_eq with hs | hs
    · nlinarith [hmono i htt, s.2.2]
    · rw [← hs]; linarith
  constructor
  · intro y y' e
    obtain ⟨hi, n, hn⟩ := heq (congrArg Subtype.val e)
    have hy : par y' = par y + n := (hφm (idx y)).injective (by rw [hφ, ← hn, hi])
    refine Subtype.ext ?_
    rw [← hidx y, ← hidx y', ← hi, hy, hint]
  · intro y
    have hb : Continuous (φ s (idx y)) :=
      show Continuous fun t => (1 - (s : ℝ)) * t + s * g (idx y) t by have := hg (idx y); fun_prop
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := ((⌊par y - φ s (idx y) 0⌋ : ℤ) : ℝ))
      (b := ((⌈par y - φ s (idx y) 0⌉ : ℤ) : ℝ)) hb.continuousOn (show par y ∈ uIcc _ _ by
        rw [show ((⌊par y - φ s (idx y) 0⌋ : ℤ) : ℝ) = 0 + (⌊par y - φ s (idx y) 0⌋ : ℤ) by simp,
          show ((⌈par y - φ s (idx y) 0⌉ : ℤ) : ℝ) = 0 + (⌈par y - φ s (idx y) 0⌉ : ℤ) by simp,
          hφ, hφ, mem_uIcc]
        exact .inl ⟨by linarith [Int.floor_le (par y - φ s (idx y) 0)],
          by linarith [Int.le_ceil (par y - φ s (idx y) 0)]⟩)
    exact ⟨⟨a (idx y) t, hmem _ _⟩, Subtype.ext (by rw [hKS, ht, hidx])⟩

/-- A shift of each boundary circle is the end of a motion of the surface which runs along the
circles straight from the identity to the shift. -/
theorem exists_boundaryMotion (g : Fin k → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (hstep : ∀ i t, g i (t + 1) = g i t + 1) (hmono : ∀ i, StrictMono (g i)) :
    ∃ E : I × P.carrier ≃ₜ I × P.carrier, (∀ p, (E p).1 = p.1) ∧ (∀ y, E (0, y) = (0, y)) ∧
      ∀ i t (s : I), (E (s, a i t)).2 = a i ((1 - s) * t + s * g i t) := by
  obtain ⟨KS, hKc, hKb, hK0, hKS⟩ := h.exists_boundaryFamily g hg hstep hmono
  have hmem : ∀ i t, a i t ∈ P.boundary := fun i t => h.cover ▸ mem_iUnion.2 ⟨i, t, rfl⟩
  have hbd : IsClosed P.boundary := by
    rw [← boundary_eq]
    exact isClosed_boundary_of_forall_exists_chart
      fun p => ⟨chartAt (EuclideanHalfSpace 2) p, mem_chart_source _ p⟩
  have : CompactSpace P.boundary := isCompact_iff_compactSpace.1 hbd.isCompact
  obtain ⟨c, hc, hc0⟩ : ∃ c : P.boundary × Ico (0 : ℝ) 1 → P.carrier, IsOpenEmbedding c ∧
      ∀ y, c (y, ⟨0, left_mem_Ico.2 one_pos⟩) = y := by
    have := P.secondCountableTopology_carrier
    rw [show P.boundary = Canon.manifoldBoundary 2 P.carrier from
      (Canon.manifoldBoundary_eq_boundary (n := 2) (M := P.carrier)).symm]
    obtain ⟨c, hc, hc0, -⟩ := (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace :
      Canon.IsTopologicalManifoldWithBoundary 2 P.carrier).exists_boundaryCollar
    exact ⟨c, hc, hc0⟩
  obtain ⟨E, hlev, hEA, hEid⟩ := Canon.exists_levelHomeomorph_collar hbd hc hc0
    (fun t r => KS (t * σ r)) (hKc.comp (Continuous.prodMk (f := fun p : I × I × P.boundary =>
      p.1 * σ p.2.1) (by fun_prop) (continuous_snd.comp continuous_snd))) (fun t r => hKb _)
    fun t y => by simpa using hK0 y
  have hE0 : ∀ y, E (0, y) = (0, y) := hEid 0 fun r y => by simpa using hK0 y
  refine ⟨E, hlev, hE0, fun i t s => ?_⟩
  rw [show E (s, a i t) = _ from hEA s ⟨a i t, hmem i t⟩]
  simp [hKS]

variable [ConnectedSpace P.carrier]

/-- A homeomorphism homotopic to the identity shifts each boundary circle along itself. -/
private theorem exists_lift_shift {v : P.carrier ≃ₜ P.carrier}
    (H : ContinuousMap.Homotopy (ContinuousMap.id P.carrier) (v : C(P.carrier, P.carrier)))
    (i : Fin k) : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, g (t + 1) = g t + 1) ∧ StrictMono g ∧
      ∀ t, a i (g t) = v (a i t) := by
  have hc := h.continuous_loop
  have hp := h.periodic_loop
  let Ht : C(ℝ × ℝ, P.carrier) :=
    ⟨fun p => H (projIcc 0 1 zero_le_one p.1, a i p.2), H.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk ((hc i).comp continuous_snd))⟩
  have hHt₀ : ∀ t, Ht (0, t) = a i t := fun t => by simp [Ht, projIcc_left]
  have hHt₁ : ∀ t, Ht (1, t) = v (a i t) := fun t => by simp [Ht, projIcc_right]
  -- the image circle is a boundary circle, the same with the same direction
  obtain ⟨i', hi'⟩ := h.exists_range_subset v i
  obtain ⟨g, ε, hg, hε, hstep, hgv⟩ := Surface.exists_lift_of_range_subset_range
    (v.continuous.comp (hc i)) (fun t => congrArg v (hp i t))
    (fun s t e => h.loop_injective_mod i s t (v.injective e)) (hc i') (hp i')
    (h.loop_injective_mod i') hi'
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨rfl, rfl⟩ : i = i' ∧ ε = 1 := by
    have hper : Periodic (fun t => a i' (ε * t)) 1 := fun t => by
      rcases hε with rfl | rfl
      · simpa using hp i' t
      · simpa [mul_add, sub_eq_add_neg] using (hp i').sub_eq (-t)
    have h₁ : Surface.LoopHomotopic (a i) (v ∘ a i) :=
      ⟨Ht, Ht.continuous, hHt₀, hHt₁, fun s t => by simp [Ht, hp i t]⟩
    have h₂ := Surface.LoopHomotopic.comp_reparam (γ' := fun t => a i' (ε * t))
      ((hc i').comp (by fun_prop)) hper (φ := fun t => ε * g t) (by fun_prop)
      fun t => by rw [hstep, mul_add, hεε]
    rw [show (fun t => a i' (ε * (ε * g t))) = v ∘ a i from funext fun t => by
      rw [← mul_assoc, hεε, one_mul, hgv]] at h₂
    exact h.eq_of_loopHomotopic hε (h₁.trans h₂)
  replace hgv : ∀ t, a i (g t) = v (a i t) := hgv
  have hint : ∀ (n : ℤ) t, a i (t + n) = a i t := fun n t => by simpa using (hp i).int_mul n t
  have hshift : ∀ (n : ℤ) t, g (t + n) = g t + n := fun n t => by
    have h' : Periodic (fun t => g t - t) 1 := fun t => by
      show g (t + 1) - (t + 1) = g t - t
      rw [hstep]; ring
    have := h'.int_mul n t
    simp only [mul_one] at this
    linarith
  have hginj : Injective g := fun s t e => by
    obtain ⟨n, rfl⟩ := h.loop_injective_mod i s t (v.injective (by rw [← hgv, ← hgv, e]))
    rw [hshift] at e
    linarith
  have hmono : StrictMono g := (hg.strictMono_of_inj hginj).resolve_right fun hanti => by
    have := hanti (zero_lt_one (α := ℝ))
    have h1 : g 1 = g 0 + 1 := by simpa using hstep 0
    linarith
  exact ⟨g, hg, hstep, hmono, hgv⟩

/-- A homotopy from the identity turns each boundary circle by a lift whose straight tracks have
the classes of the tracks of the homotopy. -/
theorem exists_shift {v : P.carrier ≃ₜ P.carrier}
    (H : ContinuousMap.Homotopy (ContinuousMap.id P.carrier) (v : C(P.carrier, P.carrier)))
    (i : Fin k) : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, g (t + 1) = g t + 1) ∧ StrictMono g ∧
      (∀ t, a i (g t) = v (a i t)) ∧
      ∀ p : Path (a i 0) (v (a i 0)), (∀ s : I, p s = a i (s * g 0)) →
        p.Homotopic (H.evalAt (a i 0)) := by
  have hc := h.continuous_loop
  have hp := h.periodic_loop
  let Ht : C(ℝ × ℝ, P.carrier) :=
    ⟨fun p => H (projIcc 0 1 zero_le_one p.1, a i p.2), H.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk ((hc i).comp continuous_snd))⟩
  have hHt₀ : ∀ t, Ht (0, t) = a i t := fun t => by simp [Ht, projIcc_left]
  have hHt₁ : ∀ t, Ht (1, t) = v (a i t) := fun t => by simp [Ht, projIcc_right]
  obtain ⟨g, hg, hstep, hmono, hgv⟩ := h.exists_lift_shift H i
  have hint : ∀ (n : ℤ) t, a i (t + n) = a i t := fun n t => by simpa using (hp i).int_mul n t
  -- the track and the arc back make a loop which commutes with the boundary loop
  let ρ := periodLoop (hc i) (hp i)
  let back : Path (v (a i 0)) (a i 0) :=
    ⟨⟨fun s => a i ((1 - s) * g 0), (hc i).comp (by fun_prop)⟩, by simp [hgv], by simp⟩
  let vρ : Path (v (a i 0)) (v (a i 0)) := ρ.map v.continuous
  let T : Path (a i 0) (v (a i 0)) := H.evalAt (a i 0)
  have e₁ : (ρ.trans T).Homotopic (T.trans vρ) :=
    loop_trans_track Ht.continuous (fun s t => by simp [Ht, hp i t]) _ _ _ (fun t => (hHt₀ t).symm)
      (fun t => (hHt₁ t).symm) fun s =>
        congrArg (fun u => H (u, a i _)) (projIcc_val zero_le_one s).symm
  have e₂ : (vρ.trans back).Homotopic (back.trans ρ) :=
    loop_trans_track (H := fun p => a i ((1 - p.1) * g p.2 + p.1 * p.2))
      ((hc i).comp (by fun_prop))
      (fun s t => by
        show a i _ = a i _
        rw [hstep, show (1 - s) * (g t + 1) + s * (t + 1) = (1 - s) * g t + s * t + 1 by ring]
        exact hp i _) _ _ _ (fun t => by simp [vρ, ρ, hgv]) (fun t => by simp [ρ])
      fun s => by simp [back]
  have hcomm : Commute (fromPath (Path.Homotopic.Quotient.mk (T.trans back)))
      (fromPath (Path.Homotopic.Quotient.mk ρ)) := by
    show (Path.Homotopic.Quotient.mk ρ).trans _ = Path.Homotopic.Quotient.trans _ (.mk ρ)
    simp only [Path.Homotopic.Quotient.mk_trans]
    rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 e₁, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 e₂, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨n, hn⟩ := h.eq_zpow_of_commute i hcomm
  let rn : Path (a i 0) (a i 0) :=
    ⟨⟨fun s => a i (n * s), (hc i).comp (by fun_prop)⟩, by simp, by simpa using hint n 0⟩
  rw [← mk_eq_periodLoop_zpow (hc i) (hp i) n rn fun _ => rfl] at hn
  refine ⟨fun t => g t + n, hg.add continuous_const, fun t => by simp only [hstep]; ring,
    fun s t hst => by simpa using hmono hst, fun t => by rw [hint, hgv], fun p hpv => ?_⟩
  have hp' : p.Homotopic (rn.trans back.symm) := homotopic_of_lift ⟨a i, hc i⟩
    (Path.segment (0 : ℝ) (g 0 + n)) ((Path.segment 0 (n : ℝ)).trans (Path.segment _ (g 0 + n)))
    (fun t => by simp [hpv, Path.segment_apply, AffineMap.lineMap_apply_module])
    fun t => by
      simp only [Path.trans_apply, Path.symm_apply, comp_apply]
      split_ifs <;>
        simp [rn, back, Path.segment_apply, AffineMap.lineMap_apply_module, mul_comm]
      exact (congrArg (a i) (by ring)).trans (hint n _)
  refine Path.Homotopic.Quotient.eq.1 ((Path.Homotopic.Quotient.eq.2 hp').trans ?_)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← show Path.Homotopic.Quotient.mk (T.trans back) = .mk rn from hn,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

omit [ConnectedSpace P.carrier] in
/-- Two homotopies from the identity with the same end on a circle, whose tracks at its base point
agree, have the same tracks all round it. -/
theorem evalAt_eq_on_circle {v W : P.carrier ≃ₜ P.carrier}
    (H : ContinuousMap.Homotopy (ContinuousMap.id P.carrier) (v : C(P.carrier, P.carrier)))
    (HW : ContinuousMap.Homotopy (ContinuousMap.id P.carrier) (W : C(P.carrier, P.carrier)))
    {i : Fin k} {g : ℝ → ℝ} (hg : Continuous g) (hgv : ∀ t, a i (g t) = v (a i t))
    (hHW : ∀ t (s : I), HW (s, a i t) = a i ((1 - s) * t + s * g t))
    (htrack : ∀ p : Path (a i 0) (v (a i 0)), (∀ s : I, p s = a i (s * g 0)) →
      p.Homotopic (H.evalAt (a i 0)))
    (hend : ∀ t, v (a i t) = W (a i t)) (t : ℝ) :
    Path.Homotopic.Quotient.mk (H.evalAt (a i t)) =
      (Path.Homotopic.Quotient.mk (HW.evalAt (a i t))).cast rfl (hend t) := by
  let seg : Path (a i 0) (a i t) :=
    ⟨⟨fun u => a i (t * u), (h.continuous_loop i).comp (by fun_prop)⟩, by simp, by simp⟩
  let T : ∀ t, Path (a i t) (v (a i t)) := fun t => H.evalAt (a i t)
  let Ht : C(ℝ × ℝ, P.carrier) :=
    ⟨fun p => H (projIcc 0 1 zero_le_one p.1, a i p.2), H.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk
        ((h.continuous_loop i).comp continuous_snd))⟩
  have e₁ : (seg.trans (T t)).Homotopic ((T 0).trans (seg.map v.continuous)) :=
    track_trans_eq Ht.continuous t _ _ _ _ (fun u => by simp [Ht, seg])
      (fun u => by simp [Ht, seg])
      (fun s => congrArg (fun u => H (u, a i _)) (projIcc_val zero_le_one s).symm)
      fun s => congrArg (fun u => H (u, a i _)) (projIcc_val zero_le_one s).symm
  let T₀ : Path (a i 0) (v (a i 0)) := (HW.evalAt (a i 0)).cast rfl (hend 0)
  have e₂ : (seg.trans ((HW.evalAt (a i t)).cast rfl (hend t))).Homotopic
      (T₀.trans (seg.map v.continuous)) :=
    track_trans_eq (H := fun p => a i ((1 - p.1) * p.2 + p.1 * g p.2))
      ((h.continuous_loop i).comp (by have := hg; fun_prop)) t _ _ _ _
      (fun u => by simp [seg]) (fun u => by simp [seg, hgv])
      (fun s => (hHW 0 s).trans (by simp)) fun s => (hHW t s).trans (by simp)
  have e₀ : T₀.Homotopic (T 0) := htrack T₀ fun s => (hHW 0 s).trans (by simp)
  have q₁ := Path.Homotopic.Quotient.eq.2 e₁
  have q₂ := Path.Homotopic.Quotient.eq.2 e₂
  simp only [Path.Homotopic.Quotient.mk_trans] at q₁ q₂
  rw [Path.Homotopic.Quotient.eq.2 e₀, ← q₁] at q₂
  have q₃ : Path.Homotopic.Quotient.mk (T t) =
      Path.Homotopic.Quotient.mk ((HW.evalAt (a i t)).cast rfl (hend t)) := by
    simpa [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk seg).symm
      (Path.Homotopic.Quotient.mk seg)] using
      (congrArg (fun z => (Path.Homotopic.Quotient.mk seg).symm.trans z) q₂).symm
  exact q₃.trans (Path.Homotopic.Quotient.mk_cast _ _ _)

/-- A homeomorphism of the surface homotopic to the identity is isotopic to it. -/
theorem mk_eq_one_of_homotopic (v : P.carrier ≃ₜ P.carrier)
    (hv : (v : C(P.carrier, P.carrier)).Homotopic (ContinuousMap.id P.carrier)) :
    MappingClassGroup.mk v = 1 := by
  classical
  obtain ⟨H⟩ := hv.symm
  choose g hg hstep hmono hgv htrack using h.exists_shift H
  obtain ⟨E, hlev, hE0, hHW⟩ := h.exists_boundaryMotion g hg hstep hmono
  have hinv : ∀ p, (E.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← E.apply_symm_apply p, hlev]
  let W : P.carrier ≃ₜ P.carrier :=
    { toFun := fun y => (E (1, y)).2
      invFun := fun y => (E.symm (1, y)).2
      left_inv := fun y => by
        show (E.symm (1, (E (1, y)).2)).2 = y
        rw [show (1, (E (1, y)).2) = E (1, y) from Prod.ext (hlev (1, y)).symm rfl,
          E.symm_apply_apply]
      right_inv := fun y => by
        show (E (1, (E.symm (1, y)).2)).2 = y
        rw [show (1, (E.symm (1, y)).2) = E.symm (1, y) from Prod.ext (hinv (1, y)).symm rfl,
          E.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hW : MappingClassGroup.mk W = 1 :=
    mk_eq_one_of_levelHomeomorph W E hlev hE0 fun y => Prod.ext (hlev _) rfl
  let HW : ContinuousMap.Homotopy (ContinuousMap.id P.carrier) (W : C(P.carrier, P.carrier)) :=
    ⟨⟨fun p => (E p).2, by fun_prop⟩, fun y => congrArg Prod.snd (hE0 y), fun y => rfl⟩
  have hend : ∀ i t, v (a i t) = W (a i t) := fun i t => by
    show _ = (E (1, a i t)).2
    rw [hHW, ← hgv]
    simp
  -- the tracks of the two motions agree on the boundary
  have htracks : ∀ i t, Path.Homotopic.Quotient.mk (H.evalAt (a i t)) =
      (Path.Homotopic.Quotient.mk (HW.evalAt (a i t))).cast rfl (hend i t) := fun i t =>
    h.evalAt_eq_on_circle H HW (hg i) (hgv i) (fun t s => hHW i t s) (htrack i) (hend i) t
  suffices hfix : Canon.FixesPathClasses P.boundary
      ((v.trans W.symm : P.carrier ≃ₜ P.carrier) : C(P.carrier, P.carrier)) by
    obtain ⟨F, hF, hF0, hF1, -⟩ := P.isIsotopicToIdRel_of_fixesPathClasses
      ⟨_, boundary_eq P ▸ h.loop_mem_boundary ⟨0, h.pos⟩ 0⟩ hfix
    have h1 := mk_eq_one_of_levelHomeomorph _ F hF hF0 hF1
    rw [show v.trans W.symm = W⁻¹ * v from rfl] at h1
    calc MappingClassGroup.mk v = MappingClassGroup.mk W * MappingClassGroup.mk (W⁻¹ * v) := by
          rw [show MappingClassGroup.mk W * MappingClassGroup.mk (W⁻¹ * v) =
            MappingClassGroup.mk (W * (W⁻¹ * v)) from rfl, mul_inv_cancel_left]
      _ = 1 := by rw [hW, h1, one_mul]
  intro y hy z hz p
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 (h.cover.symm ▸ hy : y ∈ ⋃ i, range (a i))
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 (h.cover.symm ▸ hz : z ∈ ⋃ i, range (a i))
  have hfix : ∀ i t, W.symm (v (a i t)) = a i t := fun i t => by
    rw [hend, W.symm_apply_apply]
  refine ⟨hfix i s, hfix j t, ?_⟩
  have h₁ := Canon.isNaturalFamily_evalAt H (a i s) (a j t) (Path.Homotopic.Quotient.mk p)
  have h₂ := Canon.eq_cast_of_trans_eq (hend i s) (hend j t)
    (((congrArg (fun z => Path.Homotopic.Quotient.trans (.mk p) z)
      (htracks j t)).symm.trans h₁).trans
      (congrArg (fun z => Path.Homotopic.Quotient.trans z
        (Path.Homotopic.Quotient.map (.mk p) (v : C(P.carrier, P.carrier)))) (htracks i s)))
    (Canon.isNaturalFamily_evalAt HW (a i s) (a j t) (Path.Homotopic.Quotient.mk p))
  have h₃ := congrArg (fun r => Path.Homotopic.Quotient.cast
    (Path.Homotopic.Quotient.map r (W.symm : C(P.carrier, P.carrier)))
      (hfix i s).symm (hfix j t).symm) h₂
  obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1
    (h₃ : Path.Homotopic.Quotient.mk (((p.map v.continuous).map W.symm.continuous).cast
      (hfix i s).symm (hfix j t).symm) = Path.Homotopic.Quotient.mk
        ((((p.map W.continuous).cast (hend i s) (hend j t)).map W.symm.continuous).cast
          (hfix i s).symm (hfix j t).symm))
  refine ⟨F.cast ?_ ?_⟩
  · ext u
    rfl
  · ext u
    exact W.symm_apply_apply (p u)

end IsCutDouble

end NormalSurfaces.Conjugacy
