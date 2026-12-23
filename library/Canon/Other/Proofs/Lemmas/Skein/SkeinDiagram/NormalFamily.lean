import Canon.Other.Proofs.Lemmas.Analysis.EndProfiles
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Ends
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Family
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Reparam
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families of ribbon diagrams parametrised by height near the faces

The ends of the arcs on the faces stay where they are during an isotopy, and the parameters of the
family may be chosen so that near these ends the height is an affine function of the parameter, in
a uniform neighbourhood.

## Main results

* `Canon.SkeinDiagram.IsDiagramFamily.end_fixed`: ends on the faces do not move.
* `Canon.SkeinDiagram.IsDiagramFamily.exists_normal`: families parametrised by height near the
  faces.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S}

/-- Near the ends on a face the height of the arcs is the distance from the end, measured from
that face, uniformly in the time. -/
def IsHeightParametrised {n : ℕ} (edge : Fin n → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))
    (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 / 2 ∧ ∀ (i : Fin n) (b : Fin 2) (h₀ : ℝ),
    (edge i (0, ((b : ℕ) : ℝ))).proj.2 = h₀ → h₀ = 0 ∨ h₀ = 1 →
      ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, |u - ((b : ℕ) : ℝ)| ≤ δ →
        (edge i (s, u)).proj.2 = h₀ + (1 - 2 * h₀) * |u - ((b : ℕ) : ℝ)|

variable {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ}

omit [FiniteDimensional ℝ E] in
/-- The height of an arc of a family is smooth. -/
lemma IsDiagramFamily.contDiffOn_height (hf : IsDiagramFamily T loop edge coupon) (i) :
    ContDiffOn ℝ ∞ (fun p => (edge i p).proj.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
  ((contMDiff_snd (I := I) (J := 𝓘(ℝ)) (M := S) (N := ℝ)).comp_contMDiffOn
    ((Bundle.contMDiff_proj (n := ∞) (IB := I.prod 𝓘(ℝ))
      (TangentSpace (I.prod 𝓘(ℝ)) : S × ℝ → Type _)).comp_contMDiffOn
        (hf.smooth_edge i))).contDiffOn

omit [FiniteDimensional ℝ E] in
/-- An end of an arc is on a face at all times or never, and there its height is fixed. -/
theorem IsDiagramFamily.height_end_fixed [T2Space S] (hf : IsDiagramFamily T loop edge coupon)
    (i : Fin T.graph.numEdges) (b : Fin 2) (s : ℝ) {s₀ h₀ : ℝ}
    (h : (edge i (s₀, ((b : ℕ) : ℝ))).proj.2 = h₀) (hh : h₀ = 0 ∨ h₀ = 1) :
    (edge i (s, ((b : ℕ) : ℝ))).proj.2 = h₀ := by
  set f : ℝ → ℝ := fun s => (edge i (s, ((b : ℕ) : ℝ))).proj.2 with hfdef
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
  have hpt : Continuous fun s => (edge i (s, ((b : ℕ) : ℝ))).proj :=
    (Bundle.contMDiff_proj (n := ∞) (IB := I.prod 𝓘(ℝ))
      (TangentSpace (I.prod 𝓘(ℝ)) : S × ℝ → Type _)).continuous.comp
        ((hf.smooth_edge i).continuousOn.comp_continuous
          (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, hb⟩)
  have hfc : Continuous f := continuous_snd.comp hpt
  set A := f ⁻¹' {0, 1}
  set B := ⋃ x : Σ c, (T.graph.label c).Port,
    {s | (edge i (s, ((b : ℕ) : ℝ))).proj = coupon x.1 (s, (T.graph.label x.1).portPoint x.2)}
  have hB : IsClosed B := isClosed_iUnion_of_finite fun x => isClosed_eq hpt
    ((hf.smooth_coupon x.1).continuous.comp (continuous_id.prodMk continuous_const))
  have hcases : ∀ s, (s ∈ A ∧ s ∉ B) ∨ (s ∉ A ∧ s ∈ B) := fun s => by
    rcases (hf.member s).end_free_or_attached i b with ⟨⟨e, he⟩, hm⟩ | ⟨⟨⟨c, p⟩, hx⟩, hm⟩
    · refine .inl ⟨hm, fun hB => ?_⟩
      obtain ⟨⟨c, p⟩, hp⟩ := mem_iUnion.1 hB
      exact (hf.member s).graph.end_notMem_coupon i b e he c
        ⟨_, (T.graph.label c).portPoint_mem p, hp.symm⟩
    · refine .inr ⟨fun hA => ?_, mem_iUnion.2 ⟨⟨c, p⟩,
        ((hf.member s).graph.attached i b c p hx).2.2.1⟩⟩
      rcases hA with hA | hA
      · exact hm.1.ne' hA
      · exact hm.2.ne hA
  have hAB : A = Bᶜ := Set.ext fun s => by rcases hcases s with h | h <;> simp [h.1, h.2]
  have hA : A = univ := IsClopen.eq_univ
    ⟨((Set.toFinite _).isClosed).preimage hfc, hAB ▸ hB.isOpen_compl⟩ ⟨s₀, by
      show f s₀ ∈ ({0, 1} : Set ℝ)
      rw [show f s₀ = h₀ from h]
      exact hh⟩
  have h01 : ∀ t, f t = 0 ∨ f t = 1 := eq_univ_iff_forall.1 hA
  by_contra hne
  change ¬f s = h₀ at hne
  have h0 : f s₀ = h₀ := h
  obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ : (∃ a, f a = 0) ∧ ∃ a, f a = 1 := by
    rcases hh with rfl | rfl
    · exact ⟨⟨s₀, h0⟩, s, (h01 s).resolve_left hne⟩
    · exact ⟨⟨s, (h01 s).resolve_right hne⟩, s₀, h0⟩
  obtain ⟨t, ht⟩ : (1 / 2 : ℝ) ∈ range f :=
    mem_range_of_exists_le_of_exists_ge hfc ⟨a, by rw [ha]; norm_num⟩ ⟨a', by rw [ha']; norm_num⟩
  rcases h01 t with h' | h' <;> rw [ht] at h' <;> norm_num at h'

omit [FiniteDimensional ℝ E] in
/-- An end of an arc on a face stays, with its framing, over one point. -/
theorem IsDiagramFamily.end_fixed [T2Space S] (hf : IsDiagramFamily T loop edge coupon)
    (i : Fin T.graph.numEdges) (b : Fin 2) {h₀ : ℝ}
    (h : (edge i (0, ((b : ℕ) : ℝ))).proj.2 = h₀) (hh : h₀ = 0 ∨ h₀ = 1) :
    ∃ j : Fin (if h₀ = 0 then X else Y).size, ∀ s, (edge i (s, ((b : ℕ) : ℝ))).proj.2 = h₀ ∧
      (hf.member s).IsOverPoint (if h₀ = 0 then X else Y) j (Sum.inr i) ((b : ℕ) : ℝ) := by
  set Z := if h₀ = 0 then X else Y with hZ
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
  have hh' := fun s => hf.height_end_fixed i b s h hh
  have hover : ∀ s, ∃ j, (hf.member s).IsOverPoint Z j (Sum.inr i) ((b : ℕ) : ℝ) := fun s => by
    have hv := (hf.member s).exists_vertical_of_height_eq (e := Sum.inr i) hb
    rcases hh with rfl | rfl
    · rw [hZ, if_pos rfl]
      exact hv.1 (hh' s)
    · rw [hZ, if_neg one_ne_zero]
      exact hv.2 (hh' s)
  choose j hj using hover
  refine ⟨j 0, fun s => ⟨hh' s, ?_⟩⟩
  suffices j s = j 0 from this ▸ hj s
  refine Z.injective_proj ?_
  show (Z.point (j s)).proj = (Z.point (j 0)).proj
  have hp : ∀ t, (edge i (t, ((b : ℕ) : ℝ))).proj.1 = (Z.point (j t)).proj := fun t => (hj t).1
  rw [← hp, ← hp]
  refine (isPreconnected_univ (α := ℝ)).constant_of_mapsTo
    (T := range fun k => (Z.point k).proj) ?_
    ((continuous_fst.comp ((Bundle.contMDiff_proj (n := ∞) (IB := I.prod 𝓘(ℝ))
      (TangentSpace (I.prod 𝓘(ℝ)) : S × ℝ → Type _)).continuous.comp
        ((hf.smooth_edge i).continuousOn.comp_continuous
          (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, hb⟩))).continuousOn)
    (fun t _ => ⟨j t, (hp t).symm⟩) (mem_univ s) (mem_univ 0)
  exact (finite_range fun k => (Z.point k).proj).isDiscrete

omit [FiniteDimensional ℝ E] in
/-- A family has, up to the parameters and a smooth change of time, the pictures of a family that
is parametrised by height near the faces. -/
theorem IsDiagramFamily.exists_normal [T2Space S] (hf : IsDiagramFamily T loop edge coupon) :
    ∃ (loop' : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))
      (edge' : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))
      (coupon' : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ)
      (hf' : IsDiagramFamily T loop' edge' coupon') (δ : ℝ),
      IsHeightParametrised edge' δ ∧
        ∀ s, (hf'.member s).picture = (hf.member (Real.smoothTransition s)).picture := by
  classical
  set ρ := Real.smoothTransition
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have hρ0 : ρ 0 = 0 := Real.smoothTransition.zero
  set hgt : Fin T.graph.numEdges → ℝ × ℝ → ℝ := fun i p => (edge i (ρ p.1, p.2)).proj.2
  have hhgt : ∀ i, ContDiffOn ℝ ∞ (hgt i) (univ ×ˢ Icc 0 1) := fun i =>
    (hf.contDiffOn_height i).comp ((hρ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨mem_univ _, hp.2⟩
  set onFace : Fin T.graph.numEdges → Fin 2 → Prop := fun i b =>
    (edge i (0, ((b : ℕ) : ℝ))).proj.2 = 0 ∨ (edge i (0, ((b : ℕ) : ℝ))).proj.2 = 1
  set lev : Fin T.graph.numEdges → Fin 2 → ℝ := fun i b => (edge i (0, ((b : ℕ) : ℝ))).proj.2
  set g₀ : Fin T.graph.numEdges → ℝ × ℝ → ℝ := fun i p =>
    if onFace i 0 then (1 - 2 * lev i 0) * (hgt i p - lev i 0) else p.2
  set g₁ : Fin T.graph.numEdges → ℝ × ℝ → ℝ := fun i p =>
    if onFace i 1 then 1 - (1 - 2 * lev i 1) * (hgt i p - lev i 1) else p.2
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hfix : ∀ i (b : Fin 2), onFace i b → ∀ s,
      hgt i (s, ((b : ℕ) : ℝ)) = lev i b := fun i b hi s =>
    hf.height_end_fixed i b (ρ s) rfl hi
  have hgrow : ∀ i (b : Fin 2), onFace i b → ∀ s,
      0 < (1 - 2 * ((b : ℕ) : ℝ)) * (1 - 2 * lev i b) *
        derivWithin (fun u => hgt i (s, u)) (Icc 0 1) ((b : ℕ) : ℝ) := fun i b hi s =>
    (hf.member (ρ s)).derivWithin_height_pos i b (hfix i b hi s) hi
  have hper : ∀ s, ∃ s' ∈ Icc (0 : ℝ) 1, ∀ i u, hgt i (s, u) = hgt i (s', u) := fun s => by
    rcases lt_trichotomy s 0 with hs | hs | hs
    · exact ⟨0, left_mem_Icc.2 zero_le_one, fun i u => by
        simp [hgt, ρ, Real.smoothTransition.zero_of_nonpos hs.le]⟩
    · exact ⟨0, left_mem_Icc.2 zero_le_one, fun i u => by rw [hs]⟩
    rcases le_or_gt s 1 with hs' | hs'
    · exact ⟨s, ⟨hs.le, hs'⟩, fun _ _ => rfl⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, fun i u => by
        simp [hgt, ρ, Real.smoothTransition.one_of_one_le hs'.le]⟩
  have hpar : ∀ i, ∃ (G ψ : ℝ × ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiffOn ℝ ∞ G (univ ×ˢ Icc 0 1) ∧
      ContDiffOn ℝ ∞ ψ (univ ×ˢ Icc 0 1) ∧ (∀ s, ψ (s, 0) = 0 ∧ ψ (s, 1) = 1) ∧
      (∀ s, ∀ v ∈ Icc (0 : ℝ) 1, ψ (s, v) ∈ Icc (0 : ℝ) 1 ∧ G (s, ψ (s, v)) = v ∧
        G (s, v) ∈ Icc (0 : ℝ) 1 ∧ ψ (s, G (s, v)) = v ∧
        0 < derivWithin (fun x => ψ (s, x)) (Icc 0 1) v ∧
        (v ≤ δ → g₀ i (s, ψ (s, v)) = v) ∧ (1 - δ ≤ v → g₁ i (s, ψ (s, v)) = v)) := fun i => by
    refine exists_endParameter ?_ ?_ (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_)
      fun s => ?_
    · by_cases hi : onFace i 0
      · simp only [g₀, if_pos hi]
        exact contDiffOn_const.mul ((hhgt i).sub contDiffOn_const)
      · simp only [g₀, if_neg hi]
        exact contDiffOn_snd
    · by_cases hi : onFace i 1
      · simp only [g₁, if_pos hi]
        exact contDiffOn_const.sub (contDiffOn_const.mul ((hhgt i).sub contDiffOn_const))
      · simp only [g₁, if_neg hi]
        exact contDiffOn_snd
    · by_cases hi : onFace i 0
      · have := hfix i 0 hi s
        simp only [Fin.val_zero, Nat.cast_zero] at this
        simp [g₀, if_pos hi, this]
      · simp [g₀, if_neg hi]
    · by_cases hi : onFace i 1
      · have := hfix i 1 hi s
        simp only [Fin.val_one, Nat.cast_one] at this
        simp [g₁, if_pos hi, this]
      · simp [g₁, if_neg hi]
    · by_cases hi : onFace i 0
      · have := hgrow i 0 hi s
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, one_mul] at this
        simp only [g₀, if_pos hi]
        rwa [derivWithin_const_mul_field, derivWithin_sub_const]
      · simp only [g₀, if_neg hi]
        rw [((hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)).derivWithin
          (hI 0 (left_mem_Icc.2 zero_le_one))]
        exact one_pos
    · by_cases hi : onFace i 1
      · have := hgrow i 1 hi s
        simp only [Fin.val_one, Nat.cast_one] at this
        simp only [g₁, if_pos hi]
        rw [derivWithin_const_sub, derivWithin_const_mul_field, derivWithin_sub_const]
        linarith
      · simp only [g₁, if_neg hi]
        rw [((hasDerivAt_id' (1 : ℝ)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)).derivWithin
          (hI 1 (right_mem_Icc.2 zero_le_one))]
        exact one_pos
    · obtain ⟨s', hs', he⟩ := hper s
      exact ⟨s', hs', fun u => by simp only [g₀, g₁, he]; exact ⟨trivial, trivial⟩⟩
  choose G ψ d hd hG hψ hψ01 hψp using hpar
  let loop' : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ) :=
    fun i p => loop i (ρ p.1, p.2)
  let edge' : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ) :=
    fun i p => edge i (ρ p.1, ψ i p)
  let coupon' : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ :=
    fun c p => coupon c (ρ p.1, p.2)
  have hre : ∀ s, ∃ W : SkeinDiagram X Y, W.picture = (hf.member (ρ s)).picture ∧
      W.graph.HasPieces T.graph (fun i t => loop' i (s, t)) (fun i t => edge' i (s, t))
        fun c p => coupon' c (s, p) := fun s =>
    (hf.member (ρ s)).exists_reparam (fun _ => id) (fun _ => contDiff_id) (fun _ _ => rfl)
      (fun _ t => by simp) (fun i v => ψ i (s, v))
      (fun i => (hψ i).comp ((contDiff_const (c := s)).prodMk contDiff_id).contDiffOn
        fun v hv => ⟨mem_univ _, hv⟩)
      (fun i => hψ01 i s) fun i v hv => (hψp i s v hv).2.2.2.2.1
  have hf' : IsDiagramFamily T loop' edge' coupon' :=
    { smooth_loop := fun i => (hf.smooth_loop i).comp
        ((hρ.comp contDiff_fst).prodMk contDiff_snd).contMDiff
      smooth_edge := fun i => (hf.smooth_edge i).comp
        ((hρ.comp contDiff_fst).contDiffOn.prodMk (hψ i)).contMDiffOn
        fun p hp => ⟨mem_univ _, (hψp i p.1 p.2 hp.2).1⟩
      smooth_coupon := fun c => (hf.smooth_coupon c).comp
        ((hρ.comp contDiff_fst).prodMk contDiff_snd).contMDiff
      exists_diagram := fun s => (hre s).imp fun _ h => h.2 }
  have hpic : ∀ s, (hf'.member s).picture = (hf.member (ρ s)).picture := fun s => by
    obtain ⟨W, hW, hW'⟩ := hre s
    exact (hf'.picture_eq hW').symm.trans hW
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ : ℝ, (0 < δ ∧ δ < 1 / 2) ∧ ∀ i, δ ≤ d i := by
    rcases isEmpty_or_nonempty (Fin T.graph.numEdges) with hE | hE
    · exact ⟨1 / 4, by norm_num, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min d
      exact ⟨min (1 / 4) (d i₀), ⟨lt_min (by norm_num) (hd i₀),
        (min_le_left _ _).trans_lt (by norm_num)⟩, fun i => (min_le_right _ _).trans (hi₀ i)⟩
  refine ⟨loop', edge', coupon', hf', δ, ⟨hδ.1, hδ.2, fun i b h₀ h hh s u hu hub => ?_⟩, hpic⟩
  · have hend : ψ i (0, ((b : ℕ) : ℝ)) = ((b : ℕ) : ℝ) := by
      fin_cases b
      · simpa using (hψ01 i 0).1
      · simpa using (hψ01 i 0).2
    have hlev : lev i b = h₀ := by simpa [edge', hρ0, hend] using h
    have hon : onFace i b := (hlev ▸ hh : lev i b = 0 ∨ lev i b = 1)
    show hgt i (s, ψ i (s, u)) = _
    fin_cases b
    · simp only [Nat.cast_zero, sub_zero] at hub ⊢
      rw [abs_of_nonneg hu.1] at hub ⊢
      have := (hψp i s u hu).2.2.2.2.2.1 (hub.trans (hδd i))
      simp only [g₀] at this
      rw [if_pos (by simpa using hon)] at this
      simp only [Fin.zero_eta] at hlev
      rw [hlev] at this
      rcases hh with rfl | rfl <;> linarith
    · simp only [Nat.cast_one] at hub ⊢
      rw [abs_of_nonpos (sub_nonpos.2 hu.2)] at hub ⊢
      have := (hψp i s u hu).2.2.2.2.2.2 (by linarith [hδd i])
      simp only [g₁] at this
      rw [if_pos (by simpa using hon)] at this
      simp only [Fin.mk_one] at hlev
      rw [hlev] at this
      rcases hh with rfl | rfl <;> linarith

end Canon.SkeinDiagram

end
