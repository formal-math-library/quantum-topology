/-
A graph in the cube with a spike up to the foot of the loop.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.CubeMove
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.EdgeBend
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopRegion
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Flows

/-!
# Spikes

A graph in the open cube is shrunk into a small box and moved so that no edge is coplanar with the
point `(0, 0, 1/10)` and the middle of a chosen piece of an arc; the piece is then pulled up to
that point and bent there along the short edge where the loop will grow.

## Main definitions

* `HandleCalculus.Shadow.IsBelowLoop`: edges below the loop.

## Main results

* `HandleCalculus.Shadow.exists_spiked_graph`: the spike.
-/

noncomputable section

open Set Geometry Topology Metric
open Canon (IsPiecewiseAffineOn)
open Canon.Ends (isPiecewiseAffineOn_add isPiecewiseAffineOn_sub isPiecewiseAffineOn_const_mul
  isPiecewiseAffineOn_const)
open Knot.BoxChart (clampTo)

namespace HandleCalculus.Shadow

/-- An edge over the small square that reaches the height of the feet at the feet only, and is not
the edge between them. -/
def IsBelowLoop (s : Finset (Fin 3 → ℝ)) : Prop :=
  s ≠ {loopVertex 0, loopVertex 6} ∧ ∀ v ∈ s, |v 0| < 1 / 20 ∧ |v 1| < 1 / 20 ∧
    (v 2 < 1 / 10 ∨ v = loopVertex 0 ∨ v = loopVertex 6)

/-- One of finitely many closed sets that cover an open set contains an open part of it. -/
theorem exists_isOpen_subset_of_subset_biUnion {X ι : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (K : ι → Set X) (F : Finset ι)
    (hK : ∀ i ∈ F, IsClosed (K i)) (hsub : U ⊆ ⋃ i ∈ F, K i) :
    ∃ i ∈ F, ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ K i := by
  classical
  induction F using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    simpa using hsub hx
  | insert i F hi ih =>
    by_cases h : U ⊆ K i
    · exact ⟨i, Finset.mem_insert_self i F, U, hU, hne, subset_rfl, h⟩
    · obtain ⟨x, hxU, hxK⟩ := not_subset.1 h
      obtain ⟨j, hj, V, hV, hVne, hVsub, hVK⟩ := ih
        (hU.inter (hK i (Finset.mem_insert_self i F)).isOpen_compl) ⟨x, hxU, hxK⟩
        (fun j hj => hK j (Finset.mem_insert_of_mem hj)) fun y hy => by
          rw [Finset.set_biUnion_insert] at hsub
          exact (hsub hy.1).resolve_left hy.2
      exact ⟨j, Finset.mem_insert_of_mem hj, V, hV, hVne, hVsub.trans inter_subset_left, hVK⟩

/-- A graph with a flow has, after subdivision, an edge along an arc. -/
theorem exists_arcEdge {T : SimplicialComplex ℝ (Fin 3 → ℝ)} (hT : IsBivalentOrTrivalent T)
    (hne : T.space.Nonempty) {𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))}
    (h𝒜 : IsFlow T.space ∅ 0 𝒜) :
    ∃ T' a x y, a ∈ 𝒜 ∧ IsMovedGraph T.space (Equiv.refl _) T' ∧ {x, y} ∈ T'.faces ∧ x ≠ y ∧
      IsArcEdge a (Equiv.refl _) x y := by
  classical
  have hid : IsPiecewiseAffineOn (id : (Fin 3 → ℝ) → Fin 3 → ℝ) univ :=
    Canon.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _
  have h0 : IsMovedGraph T.space (Equiv.refl _) T :=
    ⟨hid, hid, fun _ => Iff.rfl, fun _ => Iff.rfl, hT, (image_id _).symm⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨s, hs, hs2, -⟩ := hT.mem_space_iff.1 hz
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hs2
  let ℓ : ℝ → Fin 3 → ℝ := fun r => AffineMap.lineMap p q r
  have hℓ : Continuous ℓ := AffineMap.lineMap_continuous
  obtain ⟨a, ha, V, hV, hVne, hV01, hVK⟩ := exists_isOpen_subset_of_subset_biUnion isOpen_Ioo
    (nonempty_Ioo.2 zero_lt_one) (fun a : Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ) => ℓ ⁻¹' a.1) 𝒜
    (fun a ha => (h𝒜.compact a ha).isClosed.preimage hℓ) fun r hr => by
      obtain ⟨a, ha, hm⟩ := h𝒜.exists_mem (SimplicialComplex.convexHull_subset_space hs
        (show ℓ r ∈ convexHull ℝ ((({p, q} : Finset _)) : Set (Fin 3 → ℝ)) by
          rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
          exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩))
      exact mem_biUnion ha hm
  obtain ⟨c, hcV⟩ := hVne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV c hcV
  set r := c - ε / 2 with hrdef
  set r' := c + ε / 2 with hr'def
  have hrV : ∀ t ∈ Icc r r', t ∈ V := fun t ht => hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  have hr : r ∈ Ioo (0 : ℝ) 1 := hV01 (hrV r ⟨le_rfl, by linarith⟩)
  have hr' : r' ∈ Ioo (0 : ℝ) 1 := hV01 (hrV r' ⟨by linarith, le_rfl⟩)
  obtain ⟨T₁, hT₁, hf₁⟩ := h0.subdivide hs hpq hr
  have hxq : ℓ r ≠ q := fun e => hr.2.ne
    (AffineMap.lineMap_injective ℝ hpq (e.trans (AffineMap.lineMap_apply_one p q).symm))
  have he₁ : {ℓ r, q} ∈ T₁.faces :=
    (hf₁ _ (Finset.card_pair hxq)).2 (Or.inr (Or.inr rfl))
  have h1r : (0 : ℝ) < 1 - r := by linarith [hr.2]
  have ht : (r' - r) / (1 - r) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) h1r, (div_lt_one h1r).2 (by linarith [hr'.2])⟩
  have hcomb : AffineMap.lineMap (ℓ r) q ((r' - r) / (1 - r)) = ℓ r' := by
    simp only [ℓ, AffineMap.lineMap_apply_module]
    match_scalars <;> field_simp <;> ring
  obtain ⟨T₂, hT₂, hf₂⟩ := hT₁.subdivide he₁ hxq ht
  rw [hcomb] at hf₂
  have hxy : ℓ r ≠ ℓ r' := fun e => absurd (AffineMap.lineMap_injective ℝ hpq e) (by linarith)
  have he₂ : {ℓ r, ℓ r'} ∈ T₂.faces :=
    (hf₂ _ (Finset.card_pair hxy)).2 (Or.inr (Or.inl rfl))
  have hsub : segment ℝ (ℓ r) (ℓ r') ⊆ a.1 := by
    intro w hw
    rw [← image_segment ℝ (AffineMap.lineMap p q : ℝ →ᵃ[ℝ] Fin 3 → ℝ),
      segment_eq_Icc (by linarith : r ≤ r')] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    exact hVK (hrV t ht)
  rcases lt_trichotomy (a.2 (ℓ r)) (a.2 (ℓ r')) with hlt | heq | hgt
  · exact ⟨T₂, a, ℓ r, ℓ r', ha, hT₂, he₂, hxy, by simpa using hsub, hlt⟩
  · exact absurd (h𝒜.injective a ha (hsub (left_mem_segment ℝ _ _))
      (hsub (right_mem_segment ℝ _ _)) heq) hxy
  · exact ⟨T₂, a, ℓ r', ℓ r, ha, hT₂, by rwa [Finset.pair_comm], hxy.symm,
      by rw [segment_symm]; simpa using hsub, hgt⟩

/-- A PL homeomorphism of space that keeps the cube and shrinks a box in it, differently along
the three axes, then translates it by little. -/
theorem exists_shrink {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {κ τ : Fin 3 → ℝ}
    (hκ : ∀ i, 0 < κ i ∧ κ i ≤ 1 / 100) (hτ : ‖τ‖ < 1 / 100) :
    ∃ G : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsPiecewiseAffineOn G univ ∧
      IsPiecewiseAffineOn G.symm univ ∧
      (∀ x, (‖G x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (‖G x‖ < 1 ↔ ‖x‖ < 1)) ∧
      ∀ x, ‖x‖ ≤ ρ → G x = fun i => κ i * x i + τ i := by
  have hm : ∀ i, 0 < (1 - κ i * ρ) / (1 - ρ) := fun i =>
    div_pos (by nlinarith [hκ i]) (by linarith)
  set m : Fin 3 → ℝ := fun i => (1 - κ i * ρ) / (1 - ρ) with hmdef
  let g : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x i => bentLine (κ i) (m i) ρ (x i)
  let g' : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x i => bentLine (κ i)⁻¹ (m i)⁻¹ (κ i * ρ) (x i)
  have hPA : ∀ k n r : ℝ, IsPiecewiseAffineOn (bentLine k n r) univ := fun k n r => by
    have hcl : IsPiecewiseAffineOn (clampTo r) univ := by
      refine ((isPiecewiseAffineOn_const (-r) univ).max ((isPiecewiseAffineOn_const r univ).min
        (Canon.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) univ))).congr
          fun x _ => ?_
      rfl
    exact (isPiecewiseAffineOn_add (isPiecewiseAffineOn_const_mul k hcl)
      (isPiecewiseAffineOn_const_mul n (isPiecewiseAffineOn_sub
        (Canon.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) univ)
          hcl))).congr fun x _ => rfl
  have hgPA : IsPiecewiseAffineOn g univ := Canon.isPiecewiseAffineOn_pi fun i =>
    (hPA (κ i) (m i) ρ).comp (isPiecewiseAffineOn_coord₃ i) (mapsTo_univ _ _)
  have hg'PA : IsPiecewiseAffineOn g' univ := Canon.isPiecewiseAffineOn_pi fun i =>
    (hPA _ _ _).comp (isPiecewiseAffineOn_coord₃ i) (mapsTo_univ _ _)
  have hbij : ∀ i, ∀ v, bentLine (κ i)⁻¹ (m i)⁻¹ (κ i * ρ) (bentLine (κ i) (m i) ρ v) = v :=
    fun i v => bentLine_bentLine (hκ i).1 (hm i) hρ.le v
  have hbij' : ∀ i, ∀ v, bentLine (κ i) (m i) ρ (bentLine (κ i)⁻¹ (m i)⁻¹ (κ i * ρ) v) = v :=
    fun i v => by
      have := bentLine_bentLine (inv_pos.2 (hκ i).1) (inv_pos.2 (hm i))
        (mul_nonneg (hκ i).1.le hρ.le) v
      rw [inv_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ (hκ i).1.ne', one_mul] at this
      exact this
  let G₁ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
    { toFun := g
      invFun := g'
      left_inv := fun x => funext fun i => hbij i (x i)
      right_inv := fun x => funext fun i => hbij' i (x i)
      continuous_toFun := continuousOn_univ.1 hgPA.1
      continuous_invFun := continuousOn_univ.1 hg'PA.1 }
  have hsmono : ∀ i, StrictMono (bentLine (κ i) (m i) ρ) := fun i =>
    (monotone_bentLine (hκ i).1.le (hm i).le ρ).strictMono_of_injective
      (Function.LeftInverse.injective (hbij i))
  have hone : ∀ i, bentLine (κ i) (m i) ρ 1 = 1 := fun i => by
    have : (1 : ℝ) - ρ ≠ 0 := by linarith
    rw [bentLine, Knot.BoxChart.clampTo_of_le hρ.le hρ1.le]
    simp only [m]
    field_simp
    ring
  have hcube₁ : ∀ x, (‖g x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (‖g x‖ < 1 ↔ ‖x‖ < 1) := fun x => by
    have hneg : ∀ i, bentLine (κ i) (m i) ρ (-1) = -1 := fun i => by
      rw [bentLine_neg hρ.le, hone]
    simp only [pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_lt_iff one_pos, Real.norm_eq_abs,
      abs_le, abs_lt, g]
    constructor <;> refine forall_congr' fun i => and_congr ?_ ?_
    · nth_rw 1 [← hneg i]; exact (hsmono i).le_iff_le
    · nth_rw 1 [← hone i]; exact (hsmono i).le_iff_le
    · nth_rw 1 [← hneg i]; exact (hsmono i).lt_iff_lt
    · nth_rw 1 [← hone i]; exact (hsmono i).lt_iff_lt
  -- the translation
  let b : (Fin 3 → ℝ) → ℝ := fun x => (1 / 2) * max 0 (1 - ‖x‖)
  let ψ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x i => max (-1 * b x) (min (τ i) (b x))
  have hbL : ∀ x y, |b x - b y| ≤ 1 / 2 * dist x y := fun x y => by
    simp only [b, ← mul_sub, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans ?_) (by norm_num)
    rw [sub_self, abs_zero, sub_sub_sub_cancel_left, max_eq_right (abs_nonneg _), dist_eq_norm,
      abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  have hψL : LipschitzWith (1 / 2) ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).2 fun i => ?_
    have h3 : |-1 * b x - -1 * b y| ≤ 1 / 2 * dist x y := by
      rw [← mul_sub, abs_mul, abs_neg, abs_one, one_mul]
      exact hbL x y
    rw [Real.dist_eq, show ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num]
    refine (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le h3 ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (hbL x y))))
    rw [sub_self, abs_zero]
    positivity
  obtain ⟨G₂, hG₂⟩ := Canon.exists_homeomorph_add_of_lipschitzWith hψL
    (show (1 / 2 : NNReal) < 1 by rw [← NNReal.coe_lt_coe]; norm_num)
  have hbPA : IsPiecewiseAffineOn b univ :=
    isPiecewiseAffineOn_const_mul _ ((isPiecewiseAffineOn_const 0 _).max
      (isPiecewiseAffineOn_sub (isPiecewiseAffineOn_const 1 _) isPiecewiseAffineOn_norm₃))
  have hG₂PA : IsPiecewiseAffineOn G₂ univ := by
    refine (Canon.isPiecewiseAffineOn_pi (f := fun x i => x i + ψ x i) fun i => ?_).congr
      fun x _ => hG₂ x
    exact isPiecewiseAffineOn_add (isPiecewiseAffineOn_coord₃ i)
      ((isPiecewiseAffineOn_const_mul (-1) hbPA).max
        ((isPiecewiseAffineOn_const (τ i) _).min hbPA))
  have hcube₂ := norm_le_and_norm_lt_of_fix G₂.injective fun x hx => by
    rw [hG₂, add_eq_left]
    ext i
    have hb0 : b x = 0 := by simp [b, hx]
    rcases le_total (τ i) 0 with h | h <;> simp [ψ, hb0, h]
  refine ⟨G₁.trans G₂, hG₂PA.comp hgPA (mapsTo_univ _ _),
    hg'PA.comp hG₂PA.homeomorph_symm (mapsTo_univ _ _),
    fun x => ⟨((hcube₂ (g x)).1).trans (hcube₁ x).1, ((hcube₂ (g x)).2).trans (hcube₁ x).2⟩,
    fun x hx => ?_⟩
  have hx' : ∀ i, |x i| ≤ ρ := fun i => (norm_le_pi_norm x i).trans hx
  have hgx : g x = fun i => κ i * x i := funext fun i => by
    simp [g, bentLine, Knot.BoxChart.clampTo_of_abs_le (hx' i)]
  have hbx : 1 / 100 ≤ b (g x) := by
    have : ‖g x‖ ≤ 1 / 100 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
      rw [hgx, Real.norm_eq_abs, abs_mul, abs_of_pos (hκ i).1]
      nlinarith [hκ i, hx' i, abs_nonneg (x i)]
    simp only [b]
    linarith [le_max_right (0 : ℝ) (1 - ‖g x‖)]
  show G₂ (g x) = _
  rw [hG₂]
  ext i
  have hi : |τ i| ≤ b (g x) := ((norm_le_pi_norm τ i).trans hτ.le).trans hbx
  rw [abs_le, hgx] at hi
  simp [ψ, min_eq_left hi.2, max_eq_right hi.1, hgx]

/-- A vector with its second coordinate shortened, one time out of two, is off a horizontal line of
slope two. -/
theorem exists_scale {d : Fin 3 → ℝ} (hd : d ≠ 0) :
    ∃ κ : Fin 3 → ℝ, (∀ i, 0 < κ i ∧ κ i ≤ 1 / 100) ∧
      ∀ t : ℝ, (fun i => κ i * d i) ≠ t • ![-1 / 50, -1 / 25, 0] := by
  by_contra! h
  obtain ⟨t, ht⟩ := h (fun _ => 1 / 100) fun i => ⟨by norm_num, le_rfl⟩
  obtain ⟨t', ht'⟩ := h ![1 / 100, 1 / 300, 1 / 100] fun i => by fin_cases i <;> norm_num
  have a := congrFun ht 0
  have b := congrFun ht 1
  have c := congrFun ht 2
  have a' := congrFun ht' 0
  have b' := congrFun ht' 1
  simp at a b c a' b'
  refine hd (funext fun i => ?_)
  fin_cases i <;> simp <;> linarith

/-- The first foot of the loop. -/
theorem loopVertex_zero : loopVertex 0 = ![0, 0, 1 / 10] := rfl

/-- The second foot of the loop. -/
theorem loopVertex_six : loopVertex 6 = ![-1 / 50, -1 / 25, 1 / 10] := rfl

/-- The second foot is off the first in a horizontal direction of slope two. -/
theorem loopVertex_six_sub_zero :
    loopVertex 6 - loopVertex 0 = ![-1 / 50, -1 / 25, 0] := by
  funext i
  fin_cases i <;> simp [loopVertex_zero, loopVertex_six]

/-- A small translation takes a point off finitely many planes through the origin. -/
theorem exists_norm_lt_sub_notMem {ι : Type*} (W : ι → Submodule ℝ (Fin 3 → ℝ)) (F : Finset ι)
    (hW : ∀ i ∈ F, Module.finrank ℝ (W i) ≤ 2) (q : Fin 3 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : Fin 3 → ℝ, ‖τ‖ < ε ∧ ∀ i ∈ F, q - τ ∉ W i := by
  by_contra! h
  obtain ⟨i, hi, V, hV, hVne, -, hVW⟩ := exists_isOpen_subset_of_subset_biUnion
    (isOpen_ball (x := (0 : Fin 3 → ℝ)) (ε := ε)) ⟨0, mem_ball_self hε⟩
    (fun i => (fun τ => q - τ) ⁻¹' (W i : Set (Fin 3 → ℝ))) F
    (fun i _ => (W i).closed_of_finiteDimensional.preimage (by fun_prop)) fun τ hτ => by
      obtain ⟨i, hi, hm⟩ := h τ (mem_ball_zero_iff.1 hτ)
      exact mem_biUnion hi hm
  let φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := (Homeomorph.neg _).trans (Homeomorph.addLeft q)
  have htop : W i = ⊤ := Submodule.eq_top_of_nonempty_interior' _
    ((hVne.image φ).mono (interior_maximal (image_subset_iff.2 fun τ hτ => by
      simpa [φ, ← sub_eq_add_neg] using hVW hτ) (φ.isOpenMap V hV)))
  have := hW i hi
  rw [htop, finrank_top, Module.finrank_fin_fun] at this
  omega

/-- **A flowed graph is shrunk into a small box**, so that one edge runs along an arc, the first
foot of the loop is off the planes of that edge and the second foot, and the other edges miss the
segment from the middle of that edge to the foot. -/
theorem exists_shrunk_graph {T : SimplicialComplex ℝ (Fin 3 → ℝ)} (hT : IsBivalentOrTrivalent T)
    (hne : T.space.Nonempty) (hcube : ∀ x ∈ T.space, ∀ i, |x i| < 1)
    {𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))} (h𝒜 : IsFlow T.space ∅ 0 𝒜) :
    ∃ H T' a x y, a ∈ 𝒜 ∧ IsMovedGraph T.space H T' ∧ {x, y} ∈ T'.faces ∧ x ≠ y ∧
      IsArcEdge a H x y ∧ (∀ s ∈ T'.faces, ∀ v ∈ s, ‖v‖ ≤ 1 / 50) ∧
      (∀ l k n : ℝ, l • (loopVertex 0 - AffineMap.lineMap x y (1 / 2 : ℝ)) =
        k • (y - x) + n • (loopVertex 6 - loopVertex 0) → l = 0) ∧
      (∀ k : ℝ, y - x ≠ k • (loopVertex 6 - loopVertex 0)) ∧
      ∀ s ∈ T'.faces, s.card = 2 → s ≠ {x, y} → Disjoint (convexHull ℝ (s : Set (Fin 3 → ℝ)))
        (segment ℝ (AffineMap.lineMap x y (1 / 2 : ℝ)) (loopVertex 0)) := by
  classical
  obtain ⟨T₁, a, x₁, y₁, ha, hT₁, he₁, hxy₁, hd₁⟩ := exists_arcEdge hT hne h𝒜
  obtain ⟨ρ, hρ, hρ1, hρT⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x ∈ T.space, ‖x‖ ≤ ρ := by
    have hc : IsCompact T.space := hT.finite.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨max ‖z‖ (1 / 2), lt_max_of_lt_right (by norm_num),
      max_lt ((pi_norm_lt_iff one_pos).2 fun i => hcube z hz i) (by norm_num),
      fun x hx => le_max_of_le_left (hmax hx)⟩
  obtain ⟨κ, hκ, hκu⟩ := exists_scale (sub_ne_zero.2 hxy₁.symm)
  let D : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i => κ i • LinearMap.proj i
  have hDinj : Function.Injective D := fun v w e => funext fun i => by
    simpa [D, (hκ i).1.ne'] using congrFun e i
  set p : Fin 3 → ℝ := D (AffineMap.lineMap x₁ y₁ (1 / 2 : ℝ)) with hp
  let others : Finset (Finset (Fin 3 → ℝ)) :=
    hT₁.graph.finite.toFinset.filter fun s => s.card = 2 ∧ s ≠ {x₁, y₁}
  let S : Option (Finset (Fin 3 → ℝ)) → Finset (Fin 3 → ℝ) := fun o =>
    o.elim {D (y₁ - x₁), loopVertex 6 - loopVertex 0} (Finset.image fun v => D v - p)
  obtain ⟨τ, hτ, hgen⟩ := exists_norm_lt_sub_notMem
    (fun o => Submodule.span ℝ (S o : Set (Fin 3 → ℝ))) others.insertNone (fun o ho => by
      refine (finrank_span_finset_le_card (S o)).trans ?_
      cases o with
      | none => exact Finset.card_le_two
      | some s =>
        exact Finset.card_image_le.trans
          (Finset.mem_filter.1 (Finset.some_mem_insertNone.1 ho)).2.1.le)
    (loopVertex 0 - p) (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨G, hG, hG', hGcube, hGlin⟩ := exists_shrink hρ hρ1 hκ hτ
  let L : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) := D.toAffineMap + AffineMap.const ℝ _ τ
  have hL : ∀ v, L v = D v + τ := fun v => rfl
  have hLinj : Function.Injective L := fun v v' e => hDinj (by simpa [hL] using e)
  have hGL : ∀ v ∈ T₁.space, G v = L v := fun v hv => by
    rw [hT₁.space_eq, Equiv.coe_refl, image_id] at hv
    rw [hGlin v (hρT v hv), hL]
    funext i
    simp [D]
  obtain ⟨T₂, hT₂g, hfaces₂, hspace₂⟩ := hT₁.graph.exists_map L hLinj
  have hseg₁ : segment ℝ x₁ y₁ ⊆ T₁.space := by
    refine subset_trans ?_ (SimplicialComplex.convexHull_subset_space he₁)
    rw [Finset.coe_pair, convexHull_pair]
  have hmid : AffineMap.lineMap (L x₁) (L y₁) (1 / 2 : ℝ) = p + τ := by
    rw [← AffineMap.apply_lineMap, hL, hp]
  have hdir : L y₁ - L x₁ = D (y₁ - x₁) := by simp [hL]
  refine ⟨_, T₂, a, L x₁, L y₁, ha, hT₁.trans G hG hG' hGcube hT₂g
    (by rw [hspace₂]; exact (image_congr hGL).symm), ?_, fun e => hxy₁ (hLinj e), ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [hfaces₂]
    exact ⟨_, he₁, by simp⟩
  · have hGx := hGL x₁ (hseg₁ (left_mem_segment ℝ x₁ y₁))
    have hGy := hGL y₁ (hseg₁ (right_mem_segment ℝ x₁ y₁))
    rw [← hGx, ← hGy]
    exact hd₁.map G (by
      rw [hGx, hGy, ← image_segment ℝ L, image_congr fun v hv => hGL v (hseg₁ hv)])
  · intro s hs v hv
    rw [hfaces₂] at hs
    obtain ⟨s₁, hs₁, rfl⟩ := hs
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.1 hv
    have hv' : v₁ ∈ T.space := by
      have := T₁.subset_space hs₁ hv₁
      rwa [hT₁.space_eq, Equiv.coe_refl, image_id] at this
    have h1 : ‖D v₁‖ ≤ 1 / 100 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
      have := (norm_le_pi_norm v₁ i).trans (hρT v₁ hv')
      simp only [D, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
        norm_mul, Real.norm_eq_abs, abs_of_pos (hκ i).1] at this ⊢
      nlinarith [hκ i, abs_nonneg (v₁ i)]
    rw [hL]
    linarith [norm_add_le (D v₁) τ]
  · intro l k n e
    rw [hmid, hdir] at e
    by_contra hl
    refine hgen none (Finset.none_mem_insertNone) ?_
    rw [sub_sub, ← inv_smul_smul₀ hl (loopVertex 0 - (p + τ)), e]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S]))))
  · intro k e
    rw [hdir, loopVertex_six_sub_zero] at e
    exact hκu k (by rw [← e]; funext i; simp [D])
  intro s hs hs2 hne
  rw [hfaces₂] at hs
  obtain ⟨s₁, hs₁, rfl⟩ := hs
  have hs₁2 : s₁.card = 2 := by rwa [Finset.card_image_of_injective _ hLinj] at hs2
  have hne₁ : s₁ ≠ {x₁, y₁} := fun e => hne (by simp [e])
  refine disjoint_left.2 fun z hzs hz => ?_
  rw [hmid, segment_eq_image'] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  dsimp only at hzs
  rw [Finset.coe_image, ← L.image_convexHull] at hzs
  obtain ⟨v, hv, hvz⟩ := hzs
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [zero_smul, add_zero, ← hmid, ← AffineMap.apply_lineMap] at hvz
    have hvm : v ∈ segment ℝ x₁ y₁ :=
      hLinj hvz ▸ segment_eq_image_lineMap ℝ x₁ y₁ ▸
        mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
    rw [hLinj hvz] at hv
    rcases inter_segment_subset he₁ hxy₁ hs₁ hs₁2 hne₁ ⟨hv, hLinj hvz ▸ hvm⟩ with e | e
    · exact absurd (AffineMap.lineMap_injective ℝ hxy₁
        (e.trans (AffineMap.lineMap_apply_zero x₁ y₁).symm)) (by norm_num)
    · exact absurd (AffineMap.lineMap_injective ℝ hxy₁
        (e.trans (AffineMap.lineMap_apply_one x₁ y₁).symm)) (by norm_num)
  refine hgen (some s₁) (by simp [others, hs₁, hs₁2, hne₁]) ?_
  have hsub : convexHull ℝ (s₁ : Set (Fin 3 → ℝ)) ⊆
      {w | D w - p ∈ Submodule.span ℝ (S (some s₁) : Set (Fin 3 → ℝ))} := by
    refine convexHull_min (fun w hw => Submodule.subset_span ?_)
      fun w hw w' hw' c c' _ _ hcc => ?_
    · simp only [S, Option.elim, Finset.coe_image]
      exact ⟨w, hw, rfl⟩
    · show D (c • w + c' • w') - p ∈ Submodule.span ℝ (S (some s₁) : Set (Fin 3 → ℝ))
      obtain rfl : c = 1 - c' := by linarith
      rw [map_add, map_smul, map_smul, show (1 - c') • D w + c' • D w' - p =
        (1 - c') • (D w - p) + c' • (D w' - p) by module]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw) (Submodule.smul_mem _ _ hw')
  have hr' : D v - p = r • (loopVertex 0 - (p + τ)) := by
    rw [hL] at hvz
    linear_combination (norm := module) hvz
  rw [sub_sub, ← inv_smul_smul₀ hr0 (loopVertex 0 - (p + τ)), ← hr']
  exact Submodule.smul_mem _ _ (hsub hv)

/-- **The middle of the edge is pulled up to the first foot.**  The two new sides are off the plane
of the second foot. -/
theorem IsMovedGraph.bend_to_top {Γ : Set (Fin 3 → ℝ)} {H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)}
    {T : SimplicialComplex ℝ (Fin 3 → ℝ)} {a : Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ)}
    {x y : Fin 3 → ℝ} (h : IsMovedGraph Γ H T) (hcont : ContinuousOn a.2 a.1)
    (hinj : InjOn a.2 a.1) (he : {x, y} ∈ T.faces) (hxy : x ≠ y) (hd : IsArcEdge a H x y)
    (hlow : ∀ s ∈ T.faces, ∀ v ∈ s, ‖v‖ ≤ 1 / 50)
    (hoff : ∀ l k n : ℝ, l • (loopVertex 0 - AffineMap.lineMap x y (1 / 2 : ℝ)) =
      k • (y - x) + n • (loopVertex 6 - loopVertex 0) → l = 0)
    (hnot : ∀ k : ℝ, y - x ≠ k • (loopVertex 6 - loopVertex 0))
    (hmiss : ∀ s ∈ T.faces, s.card = 2 → s ≠ {x, y} → Disjoint (convexHull ℝ (s : Set (Fin 3 → ℝ)))
      (segment ℝ (AffineMap.lineMap x y (1 / 2 : ℝ)) (loopVertex 0))) :
    ∃ H' T' P Q, IsMovedGraph Γ H' T' ∧ ‖P‖ ≤ 1 / 50 ∧ ‖Q‖ ≤ 1 / 50 ∧
      {loopVertex 0, Q} ∈ T'.faces ∧ IsArcEdge a H' (loopVertex 0) Q ∧
      (∀ s ∈ T'.faces, s.card = 2 → s ≠ {loopVertex 0, Q} →
        s = {P, loopVertex 0} ∨ ∀ v ∈ s, ‖v‖ ≤ 1 / 50) ∧
      ∀ r α β : ℝ, r • (P - loopVertex 0) =
        α • (Q - loopVertex 0) + β • (loopVertex 6 - loopVertex 0) → r = 0 ∧ α = 0 := by
  classical
  set O := loopVertex 0 with hO
  set m := AffineMap.lineMap x y (1 / 2 : ℝ) with hm
  have hball : ∀ s ∈ T.faces, convexHull ℝ (s : Set (Fin 3 → ℝ)) ⊆ closedBall 0 (1 / 50) :=
    fun s hs => (convex_closedBall _ _).convexHull_subset_iff.2 fun v hv =>
      mem_closedBall_zero_iff.2 (hlow s hs v hv)
  obtain ⟨η, hη, hηdisj⟩ : ∃ η > 0, ∀ s ∈ T.faces, s.card = 2 → s ≠ {x, y} →
      Disjoint (thickening η (segment ℝ m O)) (convexHull ℝ (s : Set (Fin 3 → ℝ))) := by
    let E := {s ∈ T.faces | s.card = 2 ∧ s ≠ {x, y}}
    have hE : IsCompact (⋃ s ∈ E, convexHull ℝ (s : Set (Fin 3 → ℝ))) :=
      (h.graph.finite.subset fun s hs => hs.1).isCompact_biUnion fun s _ =>
        s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hseg : IsCompact (segment ℝ m O) := by
      rw [← convexHull_pair]
      exact (toFinite {m, O}).isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨η, hη, hdis⟩ := (disjoint_iUnion₂_right.2 fun s hs =>
      (hmiss s hs.1 hs.2.1 hs.2.2).symm : Disjoint (segment ℝ m O)
        (⋃ s ∈ E, convexHull ℝ (s : Set (Fin 3 → ℝ)))).exists_thickenings hseg hE.isClosed
    exact ⟨η, hη, fun s hs hs2 hne => hdis.mono_right
      ((subset_biUnion_of_mem (u := fun s : Finset (Fin 3 → ℝ) =>
        convexHull ℝ (s : Set (Fin 3 → ℝ))) (show s ∈ E from ⟨hs, hs2, hne⟩)).trans (self_subset_thickening hη _))⟩
  obtain ⟨δ, hδ, hδ1, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ δ * ‖y - x‖ < η := by
    refine ⟨min (1 / 4) (η / (2 * (‖y - x‖ + 1))), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc min (1 / 4) (η / (2 * (‖y - x‖ + 1))) * ‖y - x‖
        ≤ η / (2 * (‖y - x‖ + 1)) * ‖y - x‖ := mul_le_mul_of_nonneg_right (min_le_right _ _)
          (norm_nonneg _)
      _ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (y - x)]
  set P := AffineMap.lineMap x y (1 / 2 - δ) with hP
  set Q := AffineMap.lineMap x y (1 / 2 + δ) with hQ
  have hPm : P = m - δ • (y - x) := by
    simp only [hP, hm, AffineMap.lineMap_apply_module]; module
  have hQm : Q = m + δ • (y - x) := by
    simp only [hQ, hm, AffineMap.lineMap_apply_module]; module
  have hr₁ : 1 / 2 - δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨T₃, hT₃, hf₃⟩ := h.subdivide he hxy hr₁
  obtain ⟨-, hd₃⟩ := hd.split h.isPiecewiseAffineOn_symm hcont hinj hr₁
  have hPy : P ≠ y := fun e => hr₁.2.ne
    (AffineMap.lineMap_injective ℝ hxy (e.trans (AffineMap.lineMap_apply_one x y).symm))
  have hr₂ : 2 * δ / (1 / 2 + δ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hcomb : AffineMap.lineMap P y (2 * δ / (1 / 2 + δ)) = Q := by
    simp only [P, Q, AffineMap.lineMap_apply_module]
    match_scalars <;> field_simp <;> ring
  have he₃ : {P, y} ∈ T₃.faces := (hf₃ _ (Finset.card_pair hPy)).2 (Or.inr (Or.inr rfl))
  obtain ⟨T₄, hT₄, hf₄⟩ := hT₃.subdivide he₃ hPy hr₂
  rw [hcomb] at hf₄
  have hd₄ : IsArcEdge a H P Q := by
    have := (hd₃.split h.isPiecewiseAffineOn_symm hcont hinj hr₂).1
    rwa [hcomb] at this
  have hPQ : P ≠ Q := fun e => absurd (AffineMap.lineMap_injective ℝ hxy e) (by linarith)
  have he₄ : {P, Q} ∈ T₄.faces := (hf₄ _ (Finset.card_pair hPQ)).2 (Or.inr (Or.inl rfl))
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖AffineMap.lineMap x y t‖ ≤ 1 / 50 := fun t ht =>
    mem_closedBall_zero_iff.1 (hball _ he (by
      rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
      exact mem_image_of_mem _ ht))
  have hPn : ‖P‖ ≤ 1 / 50 := hn _ ⟨hr₁.1.le, hr₁.2.le⟩
  have hQn : ‖Q‖ ≤ 1 / 50 := hn _ ⟨by linarith, by linarith⟩
  have hOn : ‖O‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => by
    fin_cases i <;> norm_num [O, loopVertex_zero, abs_lt]
  have hOQ : O ≠ Q := fun e => by
    have := (norm_le_pi_norm Q 2).trans hQn
    rw [← e, show O 2 = 1 / 10 by simp [O, loopVertex_zero]] at this
    norm_num at this
  have hindPQ : LinearIndependent ℝ ![Q - P, O - P] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have ht : t = 0 := hoff t (-(2 * s * δ + t * δ)) 0 (by
      rw [hPm, hQm] at e
      linear_combination (norm := module) e)
    refine ⟨?_, ht⟩
    rw [ht, zero_smul, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right (sub_ne_zero.2 hPQ.symm)
  have hline : ∀ t : ℝ, AffineMap.lineMap x y t ∈ convexHull ℝ {P, Q, O} →
      1 / 2 - δ ≤ t ∧ t ≤ 1 / 2 + δ := by
    intro t ht
    have hc : convexHull ℝ {P, Q, O} ⊆
        {z | ∃ s l : ℝ, |s| ≤ δ * (1 - l) ∧ 0 ≤ l ∧ z = m + s • (y - x) + l • (O - m)} := by
      refine convexHull_min ?_ ?_
      · rintro z (rfl | rfl | rfl)
        · exact ⟨-δ, 0, by simp [abs_of_pos hδ], le_rfl, by rw [hPm]; module⟩
        · exact ⟨δ, 0, by simp [abs_of_pos hδ], le_rfl, by rw [hQm]; module⟩
        · exact ⟨0, 1, by simp, zero_le_one, by module⟩
      · rintro z ⟨s, l, hs, hl, rfl⟩ z' ⟨s', l', hs', hl', rfl⟩ α β hα hβ hαβ
        obtain rfl : α = 1 - β := by linarith
        refine ⟨(1 - β) * s + β * s', (1 - β) * l + β * l', ?_, by positivity, by module⟩
        rw [abs_le] at hs hs' ⊢
        constructor <;> nlinarith
    obtain ⟨s, l, hs, hl, e⟩ := hc ht
    have e2 : l • (O - m) = (t - 1 / 2 - s) • (y - x) + (0 : ℝ) • (loopVertex 6 - O) := by
      simp only [hm, AffineMap.lineMap_apply_module] at e ⊢
      linear_combination (norm := module) -e
    have hl0 := hoff _ _ _ e2
    rw [hl0, zero_smul, zero_smul, add_zero] at e2
    have hts : t - 1 / 2 - s = 0 :=
      (smul_eq_zero.1 e2.symm).resolve_right (sub_ne_zero.2 hxy.symm)
    rw [hl0, abs_le] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hthick : convexHull ℝ {P, Q, O} ⊆ thickening η (segment ℝ m O) := by
    refine ((convex_segment _ _).thickening η).convexHull_subset_iff.2 ?_
    rintro z (rfl | rfl | rfl)
    · refine mem_thickening_iff.2 ⟨m, left_mem_segment ℝ _ _, ?_⟩
      rw [dist_eq_norm, hPm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ]
      exact hδη
    · refine mem_thickening_iff.2 ⟨m, left_mem_segment ℝ _ _, ?_⟩
      rw [dist_eq_norm, hQm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      exact hδη
    · exact self_subset_thickening hη _ (right_mem_segment ℝ _ _)
  have hmeet₄ : ∀ s ∈ T₄.faces, s.card = 2 → s ≠ {P, Q} →
      convexHull ℝ (s : Set (Fin 3 → ℝ)) ∩ convexHull ℝ {P, Q, O} ⊆ {P, Q} := by
    intro s hs hs2 hne z ⟨hzs, hz⟩
    rcases (hf₄ s hs2).1 hs with ⟨hs, hne₃⟩ | rfl | rfl
    · rcases (hf₃ s hs2).1 hs with ⟨hs, hne₂⟩ | rfl | rfl
      · exact absurd hzs (disjoint_left.1 (hηdisj s hs hs2 hne₂) (hthick hz))
      · rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap] at hzs
        obtain ⟨t, ht, rfl⟩ := hzs
        have e : AffineMap.lineMap x P t = AffineMap.lineMap x y (t * (1 / 2 - δ)) := by
          simp only [hP, AffineMap.lineMap_apply_module]; module
        have h1 := (hline _ (e ▸ hz)).1
        obtain rfl : t = 1 := by nlinarith [ht.2, hr₁.1]
        exact Or.inl (AffineMap.lineMap_apply_one x P)
      · exact absurd rfl hne₃
    · exact absurd rfl hne
    · rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap] at hzs
      obtain ⟨t, ht, rfl⟩ := hzs
      have e : AffineMap.lineMap Q y t =
          AffineMap.lineMap x y (1 / 2 + δ + t * (1 / 2 - δ)) := by
        simp only [hQ, AffineMap.lineMap_apply_module]; module
      have h1 := (hline _ (e ▸ hz)).2
      obtain rfl : t = 0 := by nlinarith [ht.1, hr₁.1]
      exact Or.inr (AffineMap.lineMap_apply_zero Q y)
  obtain ⟨H₅, T₅, hT₅, hf₅, -, hd₅, -⟩ := hT₄.bend hcont hinj he₄ hd₄ hindPQ
    (by linarith) (by linarith) hOn hmeet₄
  refine ⟨H₅, T₅, P, Q, hT₅, hPn, hQn, (hf₅ _ (Finset.card_pair hOQ)).2 (Or.inr (Or.inr rfl)),
    hd₅, fun s hs hs2 hne => ?_, fun r α β e => ?_⟩
  · rcases (hf₅ s hs2).1 hs with ⟨hs, -⟩ | rfl | rfl
    · refine Or.inr fun v hv => ?_
      have hv' : v ∈ T.space := by
        rw [h.space_eq, ← hT₄.space_eq]
        exact T₄.subset_space hs hv
      obtain ⟨s', hs', hv'⟩ := SimplicialComplex.mem_space_iff.1 hv'
      exact mem_closedBall_zero_iff.1 (hball s' hs' hv')
    · exact Or.inl rfl
    · exact absurd rfl hne
  · rw [hPm, hQm] at e
    have h0 : α - r = 0 := hoff (α - r) (δ * (α + r)) β (by
      linear_combination (norm := module) e)
    obtain rfl : α = r := by linarith
    have e' : (2 * α * δ) • (y - x) + β • (loopVertex 6 - O) = 0 := by
      linear_combination (norm := module) -e
    refine (and_self_iff).2 (by_contra fun hne0 => ?_)
    have h2 : 2 * α * δ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hne0) hδ.ne'
    refine hnot (-(β / (2 * α * δ))) ?_
    rw [← inv_smul_smul₀ h2 (y - x), eq_neg_of_add_eq_zero_left e']
    module

/-- **A short piece below the first foot is pulled over to the second.** -/
theorem IsMovedGraph.bend_to_foot {Γ : Set (Fin 3 → ℝ)} {H : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ)}
    {T : SimplicialComplex ℝ (Fin 3 → ℝ)} {a : Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ)}
    {P Q : Fin 3 → ℝ} (h : IsMovedGraph Γ H T) (hcont : ContinuousOn a.2 a.1)
    (hinj : InjOn a.2 a.1) (hPn : ‖P‖ ≤ 1 / 50) (hQn : ‖Q‖ ≤ 1 / 50)
    (he : {loopVertex 0, Q} ∈ T.faces) (hd : IsArcEdge a H (loopVertex 0) Q)
    (hedge : ∀ s ∈ T.faces, s.card = 2 → s ≠ {loopVertex 0, Q} →
      s = {P, loopVertex 0} ∨ ∀ v ∈ s, ‖v‖ ≤ 1 / 50)
    (hoff : ∀ r α β : ℝ, r • (P - loopVertex 0) =
      α • (Q - loopVertex 0) + β • (loopVertex 6 - loopVertex 0) → r = 0 ∧ α = 0) :
    ∃ H' T', IsMovedGraph Γ H' T' ∧ {loopVertex 0, loopVertex 6} ∈ T'.faces ∧
      IsArcEdge a H' (loopVertex 0) (loopVertex 6) ∧
      ∀ s ∈ T'.faces, s.card = 2 → s ≠ {loopVertex 0, loopVertex 6} → IsBelowLoop s := by
  classical
  set O := loopVertex 0 with hO
  set F := loopVertex 6 with hF
  have hO2 : O 2 = 1 / 10 := by simp [O, loopVertex_zero]
  have hF2 : F 2 = 1 / 10 := by simp [F, loopVertex_six]
  have hQ2 := abs_le.1 ((norm_le_pi_norm Q 2).trans hQn)
  have hgap : 0 < 1 / 10 - Q 2 := by linarith
  set lam := (1 / 100) / (1 / 10 - Q 2) with hlam
  have hl : lam ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hgap).2 (by linarith)⟩
  set M := AffineMap.lineMap O Q lam with hM
  have hM2 : M 2 = 9 / 100 := by
    have : lam * (1 / 10 - Q 2) = 1 / 100 := div_mul_cancel₀ _ hgap.ne'
    simp [M, AffineMap.lineMap_apply_module, hO2]
    linarith
  have hOQ : O ≠ Q := fun e => by rw [← e, hO2] at hgap; linarith
  obtain ⟨T₆, hT₆, hf₆⟩ := h.subdivide he hOQ hl
  obtain ⟨hd₆, -⟩ := hd.split h.isPiecewiseAffineOn_symm hcont hinj hl
  have hOM : O ≠ M := fun e => by rw [← e, hO2] at hM2; norm_num at hM2
  have he₆ : {O, M} ∈ T₆.faces := (hf₆ _ (Finset.card_pair hOM)).2 (Or.inr (Or.inl rfl))
  have hOn : ‖O‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => by
    fin_cases i <;> norm_num [O, loopVertex_zero, abs_lt]
  have hFn : ‖F‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => by
    fin_cases i <;> norm_num [F, loopVertex_six, abs_lt]
  have hMn : ‖M‖ < 1 := mem_ball_zero_iff.1 ((convex_ball 0 1).segment_subset
    (mem_ball_zero_iff.2 hOn) (mem_ball_zero_iff.2 (hQn.trans_lt (by norm_num)))
    (segment_eq_image_lineMap ℝ O Q ▸ mem_image_of_mem _ ⟨hl.1.le, hl.2.le⟩))
  have hMO : M - O = lam • (Q - O) := by
    simp only [M, AffineMap.lineMap_apply_module]; module
  have hindOM : LinearIndependent ℝ ![M - O, F - O] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have h0 := (hoff 0 (s * lam) t (by rw [hMO] at e; linear_combination (norm := module) -e)).2
    have hs : s = 0 := (mul_eq_zero.1 h0).resolve_right hl.1.ne'
    refine ⟨hs, ?_⟩
    rw [hs, zero_smul, zero_add] at e
    exact (smul_eq_zero.1 e).resolve_right fun h => by
      have := congrFun h 0
      simp [O, F, loopVertex_zero, loopVertex_six] at this
  have hOF : O ≠ F := fun e => hindOM.ne_zero 1 (by simp [← e])
  have hhigh : ∀ z ∈ convexHull ℝ {O, M, F}, 9 / 100 ≤ z 2 := fun z hz => by
    refine convexHull_min ?_ (convex_halfSpace_ge
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).isLinear _) hz
    rintro z (rfl | rfl | rfl) <;>
      simp only [mem_ofPred_eq, LinearMap.coe_proj, Function.eval] <;> linarith
  have hmeet₆ : ∀ s ∈ T₆.faces, s.card = 2 → s ≠ {O, M} →
      convexHull ℝ (s : Set (Fin 3 → ℝ)) ∩ convexHull ℝ {O, M, F} ⊆ {O, M} := by
    intro s hs hs2 hne z ⟨hzs, hz⟩
    rcases (hf₆ s hs2).1 hs with ⟨hs, hne₅⟩ | rfl | rfl
    · rcases hedge s hs hs2 hne₅ with rfl | hlow
      · refine Or.inl ?_
        rw [Finset.coe_pair, convexHull_pair, segment_symm, segment_eq_image'] at hzs
        obtain ⟨r, hr, rfl⟩ := hzs
        dsimp only at hz ⊢
        have hc : convexHull ℝ {O, M, F} ⊆
            {w | ∃ α β : ℝ, w = O + α • (Q - O) + β • (F - O)} := by
          refine convexHull_min ?_ ?_
          · rintro w (rfl | rfl | rfl)
            · exact ⟨0, 0, by module⟩
            · exact ⟨lam, 0, by rw [← hMO]; module⟩
            · exact ⟨0, 1, by module⟩
          · rintro w ⟨α, β, rfl⟩ w' ⟨α', β', rfl⟩ c c' _ _ hcc
            obtain rfl : c = 1 - c' := by linarith
            exact ⟨(1 - c') * α + c' * α', (1 - c') * β + c' * β', by module⟩
        obtain ⟨α, β, e⟩ := hc hz
        rw [(hoff r α β (by linear_combination (norm := module) e)).1, zero_smul, add_zero]
      · have hz' : z ∈ closedBall (0 : Fin 3 → ℝ) (1 / 50) :=
          (convex_closedBall _ _).convexHull_subset_iff.2
            (fun v hv => mem_closedBall_zero_iff.2 (hlow v hv)) hzs
        have h2 := abs_le.1 ((norm_le_pi_norm z 2).trans (mem_closedBall_zero_iff.1 hz'))
        linarith [hhigh z hz]
    · exact absurd rfl hne
    · refine Or.inr ?_
      rw [Finset.coe_pair, convexHull_pair, segment_eq_image'] at hzs
      obtain ⟨r, hr, rfl⟩ := hzs
      have h9 := hhigh _ hz
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h9
      obtain rfl : r = 0 := by rw [← hM, hM2] at h9; nlinarith [hr.1]
      simp [M]
  obtain ⟨H₇, T₇, hT₇, hf₇, hd₇, -, -⟩ := hT₆.bend hcont hinj he₆ hd₆ hindOM hOn hMn hFn hmeet₆
  refine ⟨H₇, T₇, hT₇, (hf₇ _ (Finset.card_pair hOF)).2 (Or.inr (Or.inl rfl)), hd₇,
    fun s hs hs2 hne => ⟨hne, ?_⟩⟩
  have hpt : ∀ v, ‖v‖ ≤ 1 / 50 → |v 0| < 1 / 20 ∧ |v 1| < 1 / 20 ∧
      (v 2 < 1 / 10 ∨ v = O ∨ v = F) := fun v hv =>
    have h := fun i => (norm_le_pi_norm v i).trans hv
    ⟨(h 0).trans_lt (by norm_num), (h 1).trans_lt (by norm_num),
      Or.inl (by linarith [(abs_le.1 (h 2)).2])⟩
  have hptO : |O 0| < 1 / 20 ∧ |O 1| < 1 / 20 ∧ (O 2 < 1 / 10 ∨ O = O ∨ O = F) :=
    ⟨by norm_num [O, loopVertex_zero], by norm_num [O, loopVertex_zero], Or.inr (Or.inl rfl)⟩
  have hptF : |F 0| < 1 / 20 ∧ |F 1| < 1 / 20 ∧ (F 2 < 1 / 10 ∨ F = O ∨ F = F) :=
    ⟨by norm_num [F, loopVertex_six, abs_lt], by norm_num [F, loopVertex_six, abs_lt],
      Or.inr (Or.inr rfl)⟩
  have hptM : |M 0| < 1 / 20 ∧ |M 1| < 1 / 20 ∧ (M 2 < 1 / 10 ∨ M = O ∨ M = F) := by
    have h0 := (norm_le_pi_norm Q 0).trans hQn
    have h1 := (norm_le_pi_norm Q 1).trans hQn
    rw [Real.norm_eq_abs] at h0 h1
    have hO01 : O 0 = 0 ∧ O 1 = 0 := by simp [O, loopVertex_zero]
    have e : ∀ i, M i = (1 - lam) * O i + lam * Q i := fun i => by
      simp [M, AffineMap.lineMap_apply_module]
    refine ⟨?_, ?_, Or.inl (by rw [hM2]; norm_num)⟩
    · rw [e, hO01.1, mul_zero, zero_add, abs_mul, abs_of_pos hl.1]
      nlinarith [abs_nonneg (Q 0), hl.1, hl.2]
    · rw [e, hO01.2, mul_zero, zero_add, abs_mul, abs_of_pos hl.1]
      nlinarith [abs_nonneg (Q 1), hl.1, hl.2]
  intro v hv
  rcases (hf₇ s hs2).1 hs with ⟨hs, hne₆⟩ | rfl | rfl
  · rcases (hf₆ s hs2).1 hs with ⟨hs, hne₅⟩ | rfl | rfl
    · rcases hedge s hs hs2 hne₅ with rfl | hlow
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        exacts [hpt _ hPn, hptO]
      · exact hpt v (hlow v hv)
    · exact absurd rfl hne₆
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [hptM, hpt _ hQn]
  · exact absurd rfl hne
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    exacts [hptF, hptM]

/-- **A spike.**  A flowed graph in the open cube is moved so that one edge runs along an arc
between the feet of the loop and the rest lies below. -/
theorem exists_spiked_graph {T : SimplicialComplex ℝ (Fin 3 → ℝ)} (hT : IsBivalentOrTrivalent T)
    (hne : T.space.Nonempty) (hcube : ∀ x ∈ T.space, ∀ i, |x i| < 1)
    {𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))} (h𝒜 : IsFlow T.space ∅ 0 𝒜) :
    ∃ H T' a, a ∈ 𝒜 ∧ IsMovedGraph T.space H T' ∧ {loopVertex 0, loopVertex 6} ∈ T'.faces ∧
      IsArcEdge a H (loopVertex 0) (loopVertex 6) ∧
      ∀ s ∈ T'.faces, s.card = 2 → s ≠ {loopVertex 0, loopVertex 6} → IsBelowLoop s := by
  obtain ⟨H, T₂, a, x, y, ha, hT₂, he, hxy, hd, hlow, hoff, hnot, hmiss⟩ :=
    exists_shrunk_graph hT hne hcube h𝒜
  have hcont := h𝒜.continuous a ha
  have hinj := h𝒜.injective a ha
  obtain ⟨H', T', P, Q, hT', hPn, hQn, he', hd', hedge, hoff'⟩ :=
    hT₂.bend_to_top hcont hinj he hxy hd hlow hoff hnot hmiss
  obtain ⟨H'', T'', hT'', he'', hd'', hbelow⟩ :=
    hT'.bend_to_foot hcont hinj hPn hQn he' hd' hedge hoff'
  exact ⟨H'', T'', a, ha, hT'', he'', hd'', hbelow⟩

end HandleCalculus.Shadow
