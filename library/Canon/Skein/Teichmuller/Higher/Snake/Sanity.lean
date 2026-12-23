import Canon.Skein.Teichmuller.Higher.Snake

noncomputable section
open Matrix HigherTeichmuller TrivalentRibbonGraph

namespace HigherTeichmuller.SnakeSanity

/-- The standard basis of `ℚ²`. -/
abbrev b₀ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
/-- `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero
/-- `3 ∈ ℚˣ`. -/
def three : ℚˣ := Units.mk0 3 three_ne_zero

/-- A basis and its multiple by a common scalar give the same projective basis. -/
theorem projectiveBasis_smul (c : ℚˣ) :
    (Quotient.mk'' (c • b₀) : Module.ProjectiveBasis (Fin 2) ℚ (Fin 2 → ℚ)) = Quotient.mk'' b₀ :=
  Quotient.sound' ⟨c, rfl⟩

/-- Rescaling the two vectors of `b₀` by `1` and `2` changes the projective basis: only a common
scalar is divided out. -/
theorem projectiveBasis_unitsSMul_ne :
    (Quotient.mk'' (b₀.unitsSMul ![1, two]) : Module.ProjectiveBasis (Fin 2) ℚ (Fin 2 → ℚ)) ≠
      Quotient.mk'' b₀ := by
  intro h
  obtain ⟨u, hu⟩ := Quotient.exact' h
  have h0 := congrArg (fun c : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) => c 0 0) hu
  have h1 := congrArg (fun c : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) => c 1 1) hu
  simp [Module.Basis.smul_apply, Units.smul_def, Module.Basis.unitsSMul_apply, two] at h0 h1
  rw [h0] at h1
  norm_num at h1

/-- The zero space with the empty index has exactly one projective basis. -/
theorem projectiveBasis_zero_unique :
    Nonempty (Module.ProjectiveBasis (Fin 0) ℚ PUnit) ∧
      Subsingleton (Module.ProjectiveBasis (Fin 0) ℚ PUnit) := by
  refine ⟨⟨Quotient.mk'' (Module.Basis.empty PUnit)⟩, ⟨fun a b => ?_⟩⟩
  induction a using Quotient.inductionOn' with | h b₁ => ?_
  induction b using Quotient.inductionOn' with | h b₂ => ?_
  exact congrArg _ (Module.Basis.eq_of_apply_eq fun i => i.elim0)

/-- `GL(V)` acts on projective bases through `Module.Basis.map`. -/
theorem projectiveBasis_smul_mk (g : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))
    (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)) :
    g • (Quotient.mk'' b : Module.ProjectiveBasis (Fin 2) ℚ (Fin 2 → ℚ)) =
      Quotient.mk'' (b.map g) :=
  rfl

/-- `GL(V)` acts transitively on projective bases (`Module.Basis.equiv` carries one basis to the
other). -/
theorem projectiveBasis_transitive {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p q : Module.ProjectiveBasis ι K V) : ∃ g : V ≃ₗ[K] V, g • p = q := by
  induction p using Quotient.inductionOn' with | h b => ?_
  induction q using Quotient.inductionOn' with | h c => ?_
  refine ⟨b.equiv c (Equiv.refl ι), ?_⟩
  change Quotient.mk'' (b.map (b.equiv c (Equiv.refl ι))) = _
  rw [Module.Basis.map_equiv, Equiv.refl_symm, Module.Basis.reindex_refl]

/-- `g` fixes a projective basis iff `g` is a nonzero scalar: the action factors through a free
action of `PGL(V)`. -/
theorem projectiveBasis_fixed_iff {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : V ≃ₗ[K] V) (p : Module.ProjectiveBasis ι K V) :
    g • p = p ↔ ∃ c : Kˣ, ∀ v, g v = c • v := by
  induction p using Quotient.inductionOn' with | h b => ?_
  change Quotient.mk'' (b.map g) = Quotient.mk'' b ↔ _
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Quotient.exact' h
    refine ⟨c, fun v => ?_⟩
    have key : (g : V →ₗ[K] V) = (c : K) • LinearMap.id := b.ext fun i => by
      have := DFunLike.congr_fun hc i
      simp [Units.smul_def] at this
      simp [this]
    simpa [Units.smul_def] using LinearMap.congr_fun key v
  · rintro ⟨c, hc⟩
    refine Quotient.sound' ⟨c, Module.Basis.eq_of_apply_eq fun i => ?_⟩
    simp [hc]

/-- The vertex `k` of a snake is at distance `n − k` from the side opposite its corner; the last
vertex lies on that side. -/
theorem vertex_corner_add {n : ℕ} (s : Snake n) (k : Fin (n + 1)) :
    s.vertex k s.corner + k = n := by
  induction k using Fin.induction with
  | zero => simp [s.vertex_zero]
  | succ k ih =>
    have h := congrFun (s.vertex_succ k) s.corner
    simp [(s.turn_ne k).symm] at h
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    omega

/-- Every vertex of a snake is a vertex of the `n`-triangulation: `a + b + c = n`. -/
theorem sum_vertex {n : ℕ} (s : Snake n) (k : Fin (n + 1)) : ∑ i, s.vertex k i = n := by
  induction k using Fin.induction with
  | zero => simp [s.vertex_zero]
  | succ k ih =>
    have h := congrArg (fun f : Fin 3 → ℕ => ∑ i, f i) (s.vertex_succ k)
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true] at h
    omega

/-- For `n = 0` (`m = 1`) a snake is its corner alone. -/
theorem snake_zero_eq_iff (s t : Snake 0) : s = t ↔ s.corner = t.corner := by
  refine ⟨fun h => h ▸ rfl, fun h => Snake.ext h ?_ (funext fun k => k.elim0)⟩
  funext k
  obtain rfl : k = 0 := Fin.ext (by have := k.isLt; omega)
  rw [s.vertex_zero, t.vertex_zero, h]

/-- The grey triangle of the `1`-triangulation is the whole triangle, vertices `e₀, e₁, e₂`. -/
theorem greyTriangle_vertex_one (t : GreyTriangle 1) (i : Fin 3) :
    t.vertex i = Pi.single i 1 := by
  obtain ⟨t, ht⟩ := t
  have h0 : t = 0 := by
    funext j
    have := Finset.single_le_sum (fun k _ => Nat.zero_le (t k)) (Finset.mem_univ j)
    simp only [Pi.zero_apply]
    omega
  subst h0
  exact zero_add _

/-- The grey triangles of the `2`-triangulation are the three corner ones: `t = 0` is not grey. -/
theorem greyTriangle_two_ne_zero (t : GreyTriangle 2) : t.1 ≠ 0 := by
  obtain ⟨t, ht⟩ := t
  rintro rfl
  simp at ht

/-- The `1`-triangulation has no white triangle. -/
theorem isEmpty_whiteTriangle_one : IsEmpty (WhiteTriangle 1) := by
  refine ⟨fun ⟨t, hs, hz⟩ => ?_⟩
  have h0 := Nat.pos_of_ne_zero (hz 0)
  have h1 := Nat.pos_of_ne_zero (hz 1)
  have h2 := Nat.pos_of_ne_zero (hz 2)
  rw [Fin.sum_univ_three] at hs
  omega

/-- The white triangle `(1, 1, 1)` of the `2`-triangulation has vertex `(0, 1, 1)` at flag `A`. -/
theorem whiteTriangle_vertex :
    WhiteTriangle.vertex (⟨![1, 1, 1], by decide, by decide⟩ : WhiteTriangle 2) 0 = ![0, 1, 1] := by
  decide

/-- The snake `AB` for `m = 2`. -/
def sAB : Snake 1 where
  corner := 0
  vertex := ![Pi.single 0 1, Pi.single 1 1]
  turn := ![1]
  vertex_zero := rfl
  turn_ne := by decide
  vertex_succ := by decide
/-- The snake `AC` for `m = 2`. -/
def sAC : Snake 1 where
  corner := 0
  vertex := ![Pi.single 0 1, Pi.single 2 1]
  turn := ![2]
  vertex_zero := rfl
  turn_ne := by decide
  vertex_succ := by decide
/-- The snake from `A` going twice towards `B`, `m = 3`. -/
def sBB : Snake 2 where
  corner := 0
  vertex := ![Pi.single 0 2, Pi.single 0 1 + Pi.single 1 1, Pi.single 1 2]
  turn := ![1, 1]
  vertex_zero := rfl
  turn_ne := by decide
  vertex_succ := by decide
/-- The snake from `A` going towards `C`, then `B`, `m = 3` (FG Figure 9.9). -/
def sCB : Snake 2 where
  corner := 0
  vertex := ![Pi.single 0 2, Pi.single 0 1 + Pi.single 2 1, Pi.single 2 1 + Pi.single 1 1]
  turn := ![2, 1]
  vertex_zero := rfl
  turn_ne := by decide
  vertex_succ := by decide
/-- The snake from `A` going towards `B`, then `C`, `m = 3`. -/
def sBC : Snake 2 where
  corner := 0
  vertex := ![Pi.single 0 2, Pi.single 0 1 + Pi.single 1 1, Pi.single 1 1 + Pi.single 2 1]
  turn := ![1, 2]
  vertex_zero := rfl
  turn_ne := by decide
  vertex_succ := by decide

/-- `e₀ = (1, 0)`. -/
def e₀ : Fin 2 → ℚ := ![1, 0]
/-- `e₁ = (0, 1)`. -/
def e₁ : Fin 2 → ℚ := ![0, 1]
/-- The flags `A = ⟨e₀⟩`, `B = ⟨e₁⟩`, `C = ⟨e₀ + e₁⟩` of `ℚ²` (FG §9.8, `m = 2`), on frames. -/
def flagsABC : Fin 3 → Fin 2 → Fin 2 → ℚ := ![![e₀, e₁], ![e₁, e₀], ![e₀ + e₁, e₀]]

/-- `V_{1,0,0} = A¹ = ⟨e₀⟩`. -/
theorem snakeLine_A : snakeLine ℚ flagsABC ![1, 0, 0] = Submodule.span ℚ {e₀} := by
  unfold snakeLine
  apply le_antisymm
  · refine (iInf_le _ 0).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    fin_cases j
    · exact Submodule.subset_span rfl
    · simp at hj
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_iInf]
    intro i
    fin_cases i
    · exact Submodule.subset_span ⟨0, by simp, rfl⟩
    · exact Submodule.subset_span ⟨1, by simp, rfl⟩
    · exact Submodule.subset_span ⟨1, by simp, rfl⟩

/-- `V_{0,1,0} = B¹ = ⟨e₁⟩`. -/
theorem snakeLine_B : snakeLine ℚ flagsABC ![0, 1, 0] = Submodule.span ℚ {e₁} := by
  unfold snakeLine
  apply le_antisymm
  · refine (iInf_le _ 1).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    fin_cases j
    · exact Submodule.subset_span rfl
    · simp at hj
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_iInf]
    intro i
    fin_cases i
    · exact Submodule.subset_span ⟨1, by simp, rfl⟩
    · exact Submodule.subset_span ⟨0, by simp, rfl⟩
    · have : e₁ = flagsABC 2 0 - flagsABC 2 1 := by
        funext t; fin_cases t <;> simp [flagsABC, e₀, e₁]
      rw [this]
      exact sub_mem (Submodule.subset_span ⟨0, by simp, rfl⟩)
        (Submodule.subset_span ⟨1, by simp, rfl⟩)

/-- `V_{0,0,1} = C¹ = ⟨e₀ + e₁⟩`. -/
theorem snakeLine_C : snakeLine ℚ flagsABC ![0, 0, 1] = Submodule.span ℚ {e₀ + e₁} := by
  unfold snakeLine
  apply le_antisymm
  · refine (iInf_le _ 2).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    fin_cases j
    · exact Submodule.subset_span rfl
    · simp at hj
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_iInf]
    intro i
    fin_cases i
    · exact add_mem (Submodule.subset_span ⟨0, by simp, rfl⟩)
        (Submodule.subset_span ⟨1, by simp, rfl⟩)
    · exact add_mem (Submodule.subset_span ⟨1, by simp, rfl⟩)
        (Submodule.subset_span ⟨0, by simp, rfl⟩)
    · exact Submodule.subset_span ⟨0, by simp, rfl⟩

/-- A guarded choice with a unique witness returns that witness. -/
theorem dite_choose_eq {V : Type} [Zero V] {P : V → Prop} {_ : Decidable (∃ w, P w)} (w₀ : V)
    (h₀ : P w₀) (hu : ∀ w, P w → w = w₀) : (if h : ∃ w, P w then h.choose else 0) = w₀ := by
  rw [dif_pos ⟨w₀, h₀⟩]
  exact hu _ (Classical.choose_spec _)

/-- FG §9.8, `m = 2`: the snake `AB` from `e₀` gives `e₁` (`v₁ + v₂ ∈ C`). -/
theorem frame_AB : sAB.frame ℚ flagsABC e₀ = ![e₀, e₁] := by
  funext i
  fin_cases i
  · rfl
  · show sAB.frame ℚ flagsABC e₀ (Fin.succ 0) = e₁
    show greySideFrame ℚ _ flagsABC sAB.corner (sAB.turn 0) e₀ 1 = _
    unfold greySideFrame
    dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hv : ∀ k : Fin 1, sAB.vertex k.castSucc - Pi.single sAB.corner 1 +
        Pi.single (sAB.turn k) 1 =
        ![0, 1, 0] := by decide
    have hu : ∀ k : Fin 1, sAB.vertex k.castSucc - Pi.single sAB.corner 1 +
        Pi.single (-(sAB.corner + sAB.turn k)) 1 = ![0, 0, 1] := by decide
    have hσ : ¬ (sAB.turn 0 = sAB.corner + 2) := by decide
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    refine (dif_pos ?c).trans ?_
    · refine ⟨e₁, ?_, ?_⟩
      · rw [hv 0, snakeLine_B]; exact Submodule.mem_span_singleton_self _
      · rw [hu 0, if_neg hσ, one_smul, snakeLine_C]; exact Submodule.mem_span_singleton_self _
    generalize_proofs _ hp
    obtain ⟨h1, h2⟩ := hp.choose_spec
    generalize hp.choose = w at h1 h2 ⊢
    rw [hv 0, snakeLine_B] at h1
    rw [hu 0, if_neg hσ, one_smul, snakeLine_C] at h2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
    have h0 := congrFun hd 0
    have h1 := congrFun hd 1
    simp [e₀, e₁] at h0 h1
    funext t
    fin_cases t
    · simp [e₁]
    · simp [e₁]; linarith

/-- FG §9.8, `m = 2`: the snake `AC` from `e₀` gives `e₀ + e₁` (`v₁ − v₂ ∈ B`), so
`M_{AB→AC} = F₁`. -/
theorem frame_AC : sAC.frame ℚ flagsABC e₀ = ![e₀, e₀ + e₁] := by
  funext i
  fin_cases i
  · rfl
  · show sAC.frame ℚ flagsABC e₀ (Fin.succ 0) = e₀ + e₁
    show greySideFrame ℚ _ flagsABC sAC.corner (sAC.turn 0) e₀ 1 = _
    unfold greySideFrame
    dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hv : ∀ k : Fin 1, sAC.vertex k.castSucc - Pi.single sAC.corner 1 +
        Pi.single (sAC.turn k) 1 =
        ![0, 0, 1] := by decide
    have hu : ∀ k : Fin 1, sAC.vertex k.castSucc - Pi.single sAC.corner 1 +
        Pi.single (-(sAC.corner + sAC.turn k)) 1 = ![0, 1, 0] := by decide
    have hσ : sAC.turn 0 = sAC.corner + 2 := by decide
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    refine (dif_pos ?c).trans ?_
    · refine ⟨e₀ + e₁, ?_, ?_⟩
      · rw [hv 0, snakeLine_C]; exact Submodule.mem_span_singleton_self _
      · rw [hu 0, if_pos hσ, neg_one_smul, snakeLine_B, ← sub_eq_add_neg, sub_add_cancel_left]
        exact neg_mem (Submodule.mem_span_singleton_self _)
    generalize_proofs _ hp
    obtain ⟨h1, h2⟩ := hp.choose_spec
    generalize hp.choose = w at h1 h2 ⊢
    rw [hv 0, snakeLine_C] at h1
    rw [hu 0, if_pos hσ, neg_one_smul, snakeLine_B] at h2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
    have h0 := congrFun hd 0
    have h1 := congrFun hd 1
    simp [e₀, e₁] at h0 h1
    funext t
    fin_cases t
    · simp [e₀, e₁]; linarith
    · simp [e₀, e₁]; linarith

/-- Degenerate case `m = 1`: the frame of a snake of length `0` is `v₁` alone. -/
theorem frame_zero (s : Snake 0) (x : Fin 3 → Fin 1 → Fin 2 → ℚ) (v : Fin 2 → ℚ) :
    s.frame ℚ x v = ![v] := by
  funext k; fin_cases k; rfl

/-- The snake `AB` from `c e₀` gives `(c e₀, c e₁)`. -/
theorem frame_AB_smul (c : ℚ) : sAB.frame ℚ flagsABC (c • e₀) = ![c • e₀, c • e₁] := by
  funext i
  fin_cases i
  · rfl
  · show greySideFrame ℚ _ flagsABC sAB.corner (sAB.turn 0) (c • e₀) 1 = c • e₁
    unfold greySideFrame
    dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hv : ∀ k : Fin 1, sAB.vertex k.castSucc - Pi.single sAB.corner 1 +
        Pi.single (sAB.turn k) 1 = ![0, 1, 0] := by decide
    have hu : ∀ k : Fin 1, sAB.vertex k.castSucc - Pi.single sAB.corner 1 +
        Pi.single (-(sAB.corner + sAB.turn k)) 1 = ![0, 0, 1] := by decide
    have hσ : ¬ (sAB.turn 0 = sAB.corner + 2) := by decide
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    refine (dif_pos ?c).trans ?_
    · refine ⟨c • e₁, ?_, ?_⟩
      · rw [hv 0, snakeLine_B]; exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
      · rw [hu 0, if_neg hσ, one_smul, snakeLine_C, ← smul_add]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    generalize_proofs _ hp
    obtain ⟨h1, h2⟩ := hp.choose_spec
    generalize hp.choose = w at h1 h2 ⊢
    rw [hv 0, snakeLine_B] at h1
    rw [hu 0, if_neg hσ, one_smul, snakeLine_C] at h2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
    have h0 := congrFun hd 0
    have h1 := congrFun hd 1
    simp [e₀, e₁] at h0 h1
    funext t
    fin_cases t
    · simp [e₁]
    · simp [e₁]; linarith

/-- The frame of `AB` from `c e₀ ≠ 0` is linearly independent. -/
theorem frame_AB_linearIndependent (c : ℚ) (hc : c ≠ 0) :
    LinearIndependent ℚ (sAB.frame ℚ flagsABC (c • e₀)) := by
  rw [frame_AB_smul, LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp [e₀, e₁, hc] at h0 h1
  exact ⟨h0, h1⟩

/-- The frame of `AB` from `c e₀ ≠ 0` spans `ℚ²`. -/
theorem frame_AB_span (c : ℚ) (hc : c ≠ 0) :
    ⊤ ≤ Submodule.span ℚ (Set.range (sAB.frame ℚ flagsABC (c • e₀))) := by
  rw [frame_AB_smul]
  intro v _
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair]
  refine ⟨v 0 / c, v 1 / c, ?_⟩
  funext k
  fin_cases k <;> simp [e₀, e₁] <;> field_simp

/-- `c e₀` lies on the line `V_{w₀} = A¹` at the start of `AB`. -/
theorem smul_e₀_mem (c : ℚ) : c • e₀ ∈ snakeLine ℚ flagsABC (sAB.vertex 0) := by
  rw [show sAB.vertex 0 = ![1, 0, 0] by decide, snakeLine_A]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

/-- The projective basis of the snake `AB` (`m = 2`) does not depend on `v₁`: `e₀` and `2 e₀` give
the same class. -/
theorem projectiveBasis_indep :
    sAB.projectiveBasis flagsABC ((1 : ℚ) • e₀) (smul_e₀_mem 1)
        (frame_AB_linearIndependent 1 one_ne_zero) (frame_AB_span 1 one_ne_zero) =
      sAB.projectiveBasis flagsABC ((2 : ℚ) • e₀) (smul_e₀_mem 2)
        (frame_AB_linearIndependent 2 two_ne_zero) (frame_AB_span 2 two_ne_zero) := by
  unfold Snake.projectiveBasis
  refine Quotient.sound'
    ⟨Units.mk0 (1 / 2) (by norm_num), Module.Basis.eq_of_apply_eq fun i => ?_⟩
  rw [Module.Basis.smul_apply, Module.Basis.mk_apply, Module.Basis.mk_apply, frame_AB_smul,
    frame_AB_smul]
  fin_cases i <;> funext k <;> fin_cases k <;> simp [e₀, e₁, Units.smul_def]

/-- For `m = 2` the snakes `AB` and `AC` differ by a move of type I. -/
theorem isElementaryMove_AB_AC : sAB.IsElementaryMove sAC := by
  unfold Snake.IsElementaryMove; decide

/-- Changing the first of two steps is not an elementary move (type I changes the last step). -/
theorem not_isElementaryMove_first : ¬ sBB.IsElementaryMove sCB := by
  unfold Snake.IsElementaryMove; decide

/-- Degenerate case `m = 1`: snakes of length `0` admit no elementary move. -/
theorem not_isElementaryMove_zero (s t : Snake 0) : ¬ s.IsElementaryMove t := by
  rintro ⟨-, ⟨k, -⟩ | ⟨k, -⟩⟩ <;> exact k.elim0

/-- For `m = 3` the snakes `A → B → C` and `A → C → B` differ by a move of type II: the two steps
are exchanged around the rhombus of the grey triangle `(1, 0, 0)` and the white triangle
`(1, 1, 1)` (FG Figure 9.11). -/
theorem isElementaryMove_BC_CB : sBC.IsElementaryMove sCB := by
  unfold Snake.IsElementaryMove; decide

/-- No snake is an elementary move of itself. -/
theorem not_isElementaryMove_self {n : ℕ} (s : Snake n) : ¬ s.IsElementaryMove s := by
  rintro ⟨-, ⟨k, -, hk, -⟩ | ⟨k, l, -, hkl, h1, -, -⟩⟩
  · exact hk rfl
  · exact hkl h1

/-- `F₁ = φ₀(1 0; 1 1)` in `GL₃` is `1 + E₁₀` (lower, at the coordinates `0, 1`). -/
theorem rootEmbedding_lower :
    ((rootEmbedding (n := 2) (0 : Fin 2) (SpecialLinearGroup.lowerUnipotent (1 : ℚ)) :
      GeneralLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        !![1, 0, 0; 1, 1, 0; 0, 0, 1] := by
  decide +kernel

/-- `H₂(x) = diag(x, x, 1)` commutes with `F₁` in `GL₃`. -/
theorem corootHom_commute :
    ((corootHom (n := 2) (1 : Fin 2) two *
        rootEmbedding 0 (SpecialLinearGroup.lowerUnipotent 1) : GeneralLinearGroup (Fin 3) ℚ) :
      Matrix (Fin 3) (Fin 3) ℚ) =
      ((rootEmbedding 0 (SpecialLinearGroup.lowerUnipotent 1) * corootHom 1 two :
        GeneralLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) := by
  decide +kernel

/-- `H₁(2) = diag(2, 1, 1)` does not commute with `F₁` in `GL₃`. -/
theorem corootHom_not_commute :
    ((corootHom (n := 2) (0 : Fin 2) two *
        rootEmbedding 0 (SpecialLinearGroup.lowerUnipotent 1) : GeneralLinearGroup (Fin 3) ℚ) :
      Matrix (Fin 3) (Fin 3) ℚ) ≠
      ((rootEmbedding 0 (SpecialLinearGroup.lowerUnipotent 1) * corootHom 0 two :
        GeneralLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) := by
  decide +kernel

/-- The theta graph: two vertices, `(v, k)` glued to `(1 - v, -k)`. -/
def theta : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair h := (1 - h.1, -h.2)
  pair_involutive h := by simp

/-- The holonomy of a two-edge path puts the second edge on the left. -/
theorem deltaHolonomy_pair {G : Type*} [Monoid G] (Γ : TrivalentRibbonGraph)
    (M : Γ.Vertex × HexagonVertex → DeltaKind → G) (e f : (Γ.Vertex × HexagonVertex) × DeltaKind) :
    Γ.deltaHolonomy M [e, f] = M f.1 f.2 * M e.1 e.2 := by
  simp [deltaHolonomy]

/-- Holonomy is anti-multiplicative under concatenation of paths. -/
theorem deltaHolonomy_append {G : Type*} [Monoid G] (Γ : TrivalentRibbonGraph)
    (M : Γ.Vertex × HexagonVertex → DeltaKind → G)
    (p q : List ((Γ.Vertex × HexagonVertex) × DeltaKind)) :
    Γ.deltaHolonomy M (p ++ q) = Γ.deltaHolonomy M q * Γ.deltaHolonomy M p := by
  simp [deltaHolonomy]

/-- On the theta graph every kind of step of `Δ` is an involution (each edge has two ends). -/
theorem deltaStep_theta_involutive : ∀ x : theta.Vertex × HexagonVertex,
    theta.deltaStep (theta.deltaStep x .a) .a = x ∧ theta.deltaStep (theta.deltaStep x .b) .b = x ∧
      theta.deltaStep (theta.deltaStep x .c) .c = x := by
  decide

/-- The rectangle along `(0, 0)` joins the pinning `(B₀, B₁)` at `0` to `(B₁, B₀)` at the far end,
whose first flag is the same puncture's (sides glue reversed). -/
theorem deltaStep_theta_b :
    theta.deltaStep ((0 : Fin 2), ⟨(0, 1), by decide⟩) .b = ((1 : Fin 2), ⟨(1, 0), by decide⟩) :=
  rfl

/-- The hexagon loop at `(0, (0, 1))` on theta, alternating `a` and `c`, is a path of `Δ`. -/
theorem isDeltaPath_hexagon :
    theta.IsDeltaPath [(((0 : Fin 2), ⟨(0, 1), by decide⟩), .a),
      (((0 : Fin 2), ⟨(1, 0), by decide⟩), .c), (((0 : Fin 2), ⟨(1, 2), by decide⟩), .a),
      (((0 : Fin 2), ⟨(2, 1), by decide⟩), .c), (((0 : Fin 2), ⟨(2, 0), by decide⟩), .a),
      (((0 : Fin 2), ⟨(0, 2), by decide⟩), .c)] := by
  unfold IsDeltaPath; decide

/-- A repeated `a`-edge from the same start is not a path of `Δ`. -/
theorem not_isDeltaPath_aa :
    ¬ theta.IsDeltaPath [(((0 : Fin 2), ⟨(0, 1), by decide⟩), .a),
      (((0 : Fin 2), ⟨(0, 1), by decide⟩), .a)] := by
  unfold IsDeltaPath; decide

/-- FG Proposition 9.2: for `m = 2`, `M_{AB→AC} = F₁`. -/
theorem snakeTransition_two (X : ℕ → ℕ → ℕ → ℚˣ) :
    (snakeTransition (n := 1) X : GeneralLinearGroup (Fin 2) ℚ) =
      rootEmbedding 0 (SpecialLinearGroup.lowerUnipotent 1) := by
  simp [snakeTransition]

/-- FG Proposition 9.2: for `m = 3`, `M_{AB→AC} = F₂ H₂(X₀₀₀) F₁ F₂`. -/
theorem snakeTransition_three (X : ℕ → ℕ → ℕ → ℚˣ) :
    (snakeTransition (n := 2) X : GeneralLinearGroup (Fin 3) ℚ) =
      rootEmbedding 1 (SpecialLinearGroup.lowerUnipotent 1) * (corootHom 1 (X 0 0 0) *
        rootEmbedding 0 (SpecialLinearGroup.lowerUnipotent 1) *
          rootEmbedding 1 (SpecialLinearGroup.lowerUnipotent 1)) := by
  simp [snakeTransition, List.range_succ]

/-- FG Proposition 9.2, the source's `m = 4` example:
`M_{AB→AC} = F₃ H₃(X₀₀₁) F₂ F₃ H₂(X₁₀₀) F₁ H₃(X₀₁₀) F₂ F₃` (0-indexed below). -/
theorem snakeTransition_four (X : ℕ → ℕ → ℕ → ℚˣ) :
    (snakeTransition (n := 3) X : GeneralLinearGroup (Fin 4) ℚ) =
      rootEmbedding 2 (SpecialLinearGroup.lowerUnipotent 1) *
      (corootHom 2 (X 0 0 1) * (rootEmbedding 1 (SpecialLinearGroup.lowerUnipotent 1) *
      (rootEmbedding 2 (SpecialLinearGroup.lowerUnipotent 1) *
      (corootHom 1 (X 1 0 0) * (rootEmbedding 0 (SpecialLinearGroup.lowerUnipotent 1) *
      (corootHom 2 (X 0 1 0) * (rootEmbedding 1 (SpecialLinearGroup.lowerUnipotent 1) *
        rootEmbedding 2 (SpecialLinearGroup.lowerUnipotent 1)))))))) := by
  simp only [snakeTransition, List.range_succ, List.range_zero, List.nil_append,
    List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.range'_succ, List.range'_zero, List.cons_append,
    mul_one, mul_assoc]
  simp

/-- Degenerate case `m = 1`: (9.14) is trivial. -/
theorem snakeTransition_zero (X : ℕ → ℕ → ℕ → ℚˣ) :
    (snakeTransition (n := 0) X : GeneralLinearGroup (Fin 1) ℚ) = 1 := by
  simp [snakeTransition]

/-- FG Proposition 9.2 b: for `m = 2`, `S e₁ = e₂`, `S e₂ = −e₁`. -/
theorem antidiagonalSign_two :
    ((antidiagonalSign : GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![0, -1; 1, 0] := by
  decide +kernel

/-- (9.16) for `m = 3`: `diag(x₀ x₁, x₁, 1)`. -/
theorem edgeDiagonal_three :
    ((edgeDiagonal ![two, three] : GeneralLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
      diagonal ![6, 3, 1] := by
  decide +kernel

/-- The empty ribbon graph. -/
def emptyGraph : TrivalentRibbonGraph where
  Vertex := Empty
  pair := id
  pair_involutive _ := rfl

/-- `ψ_Γ` is a partial function: a coordinate vector has at most one chart value. -/
theorem isXChartValue_functional {K : Type*} [Field K] {n : ℕ} {Γ : TrivalentRibbonGraph}
    {X : Γ.indexSetJ (n + 1) → Kˣ} {L L' : Γ.FramedModuli (ProjGenLinGroup (Fin (n + 1)) K)
      ((borelUpper (n + 1) K).map ProjGenLinGroup.mk)}
    (hL : Γ.IsXChartValue X L) (hL' : Γ.IsXChartValue X L') : L = L' := by
  obtain ⟨L₀, rfl, ht, hf⟩ := hL
  obtain ⟨L₁, rfl, ht', hf'⟩ := hL'
  refine congrArg _ (FlaggedLocalSystem.ext (Connection.ext (funext fun h => ?_))
    (funext fun c => (hf c).trans (hf' c).symm))
  by_cases hh : Γ.pair h = h
  · rw [L₀.conn.transport_leg h hh, L₁.conn.transport_leg h hh]
  · exact (ht h hh).trans (ht' h hh).symm

/-- On the empty graph every point is the chart value of the empty coordinate vector. -/
theorem isXChartValue_emptyGraph {K : Type*} [Field K] {n : ℕ}
    (X : emptyGraph.indexSetJ (n + 1) → Kˣ) (L : emptyGraph.FramedModuli
      (ProjGenLinGroup (Fin (n + 1)) K) ((borelUpper (n + 1) K).map ProjGenLinGroup.mk)) :
    emptyGraph.IsXChartValue X L :=
  ⟨Quotient.out L, Quotient.out_eq' L, fun h => h.1.elim, fun c => c.1.elim⟩

/-- The tripod: one vertex, its three half-edges legs (the graph dual to the triangle `Ŝ`, a disc
with three marked boundary points). -/
def tripod : TrivalentRibbonGraph where
  Vertex := Unit
  pair := id
  pair_involutive _ := rfl

section chart
variable {n : ℕ} (X : theta.indexSetJ (n + 1) → ℚˣ)

/-- The Borel subgroup of `PGL_{n+1}(ℚ)`. -/
abbrev Bq (n : ℕ) : Subgroup (ProjGenLinGroup (Fin (n + 1)) ℚ) :=
  (borelUpper (n + 1) ℚ).map ProjGenLinGroup.mk
/-- `S` in `PGL_{n+1}(ℚ)`. -/
abbrev sP (n : ℕ) : ProjGenLinGroup (Fin (n + 1)) ℚ := ProjGenLinGroup.mk antidiagonalSign
/-- `M(e)` as `IsXChartValue` applies it on theta. -/
def tM (x : theta.Vertex × HexagonVertex) (κ : DeltaKind) : ProjGenLinGroup (Fin (n + 1)) ℚ :=
  ProjGenLinGroup.mk (theta.deltaElement X x κ)
/-- The hexagon transport `hex` of `IsXChartValue` on theta. -/
def tHex (v : theta.Vertex) (i j : Fin 3) : ProjGenLinGroup (Fin (n + 1)) ℚ :=
  (Nat.rec (motive := fun _ => (theta.Vertex × HexagonVertex) × ProjGenLinGroup (Fin (n + 1)) ℚ)
    ((v, ⟨(0, 1), by decide⟩), 1)
    (fun r p => (theta.deltaStep p.1 (if r % 2 = 0 then DeltaKind.a else DeltaKind.c),
      tM X p.1 (if r % 2 = 0 then DeltaKind.a else DeltaKind.c) * p.2))
    (if j = i + 1 then 2 * (i : ℕ) else 2 * j + 1)).2
/-- `M(c)` leaving `(v, (i, j))`. -/
abbrev cM (v : theta.Vertex) (i j : Fin 3) (h : i ≠ j) : ProjGenLinGroup (Fin (n + 1)) ℚ :=
  tM X (v, ⟨(i, j), h⟩) .c
/-- `M(b)` leaving `(h.1, (h.2, h.2 + 1))`. -/
abbrev bM (h : theta.Vertex × Fin 3) : ProjGenLinGroup (Fin (n + 1)) ℚ :=
  tM X (h.1, ⟨(h.2, h.2 + 1), (by decide : ∀ k : Fin 3, k ≠ k + 1) h.2⟩) .b

section hexagon
variable (v : theta.Vertex)

theorem hex_01 : tHex X v 0 1 = 1 := rfl
theorem hex_10 : tHex X v 1 0 = sP n := by
  have e : tHex X v 1 0 = sP n * 1 := rfl
  rw [e, mul_one]
theorem hex_12 : tHex X v 1 2 = cM X v 1 0 (by decide) * sP n := by
  have e : tHex X v 1 2 = cM X v 1 0 (by decide) * (sP n * 1) := rfl
  rw [e, mul_one]
theorem hex_21 : tHex X v 2 1 = sP n * (cM X v 1 0 (by decide) * sP n) := by
  have e : tHex X v 2 1 = sP n * (cM X v 1 0 (by decide) * (sP n * 1)) := rfl
  rw [e, mul_one]
theorem hex_20 :
    tHex X v 2 0 = cM X v 2 1 (by decide) * (sP n * (cM X v 1 0 (by decide) * sP n)) := by
  have e : tHex X v 2 0 =
      cM X v 2 1 (by decide) * (sP n * (cM X v 1 0 (by decide) * (sP n * 1))) := rfl
  rw [e, mul_one]
theorem hex_02 : tHex X v 0 2 =
    sP n * (cM X v 2 1 (by decide) * (sP n * (cM X v 1 0 (by decide) * sP n))) := by
  have e : tHex X v 0 2 =
      sP n * (cM X v 2 1 (by decide) * (sP n * (cM X v 1 0 (by decide) * (sP n * 1)))) := rfl
  rw [e, mul_one]

/-- The two pinnings of a rectangle side differ by `S`. -/
theorem hexA (l : Fin 3) : tHex X v (l + 1) l = sP n * tHex X v l (l + 1) := by
  fin_cases l
  · show tHex X v 1 0 = sP n * tHex X v 0 1
    rw [hex_10, hex_01, mul_one]
  · show tHex X v 2 1 = sP n * tHex X v 1 2
    rw [hex_21, hex_12]
  · show tHex X v 0 2 = sP n * tHex X v 2 0
    rw [hex_02, hex_20]

/-- Around the hexagon the step from `(l + 1, l)` to `(l + 1, l + 2)` is `M(c)`, given that the
hexagon closes. -/
theorem hexF (hcube : cM X v 0 2 (by decide) * sP n * cM X v 2 1 (by decide) * sP n *
      cM X v 1 0 (by decide) * sP n = 1) (l : Fin 3) :
    tHex X v (l + 1) (l + 2) * (tHex X v (l + 1) l)⁻¹ =
      cM X v (l + 1) l ((by decide : ∀ l : Fin 3, l + 1 ≠ l) l) := by
  fin_cases l
  · show tHex X v 1 2 * (tHex X v 1 0)⁻¹ = cM X v 1 0 (by decide)
    rw [hex_12, hex_10, mul_inv_cancel_right]
  · show tHex X v 2 0 * (tHex X v 2 1)⁻¹ = cM X v 2 1 (by decide)
    rw [hex_20, hex_21, mul_inv_cancel_right]
  · show tHex X v 0 1 * (tHex X v 0 2)⁻¹ = cM X v 0 2 (by decide)
    rw [hex_01, hex_02, one_mul]
    exact inv_eq_of_mul_eq_one_left (by simpa only [mul_assoc] using hcube)

end hexagon

/-- The transport of the chart value of `X` on theta along `h`, as `IsXChartValue` prescribes. -/
def tT (h : theta.Vertex × Fin 3) : ProjGenLinGroup (Fin (n + 1)) ℚ :=
  (tHex X (theta.pair h).1 ((theta.pair h).2 + 1) (theta.pair h).2)⁻¹ * bM X h *
    tHex X h.1 h.2 (h.2 + 1)

/-- The chart value of `X` on theta (Theorem 9.2 a), given that the rectangles and hexagons close
and that `M(b)`, `M(c)` fix `B⁻`. -/
def tChart (hrect : ∀ h, (sP n)⁻¹ * bM X (theta.pair h) * ((sP n)⁻¹ * bM X h) = 1)
    (hcube : ∀ v, cM X v 0 2 (by decide) * sP n * cM X v 2 1 (by decide) * sP n *
      cM X v 1 0 (by decide) * sP n = 1)
    (hc : ∀ v (i j : Fin 3) (h : i ≠ j), j = i - 1 → (sP n)⁻¹ * cM X v i j h * sP n ∈ Bq n)
    (hb : ∀ h, (sP n)⁻¹ * bM X h * sP n ∈ Bq n) :
    FlaggedLocalSystem (ProjGenLinGroup (Fin (n + 1)) ℚ) theta (Bq n) 1 where
  conn :=
    { transport := tT X
      transport_pair := fun h _ => by
        simp only [tT, theta.pair_involutive h]
        rw [hexA, hexA, show ∀ a b B B' : ProjGenLinGroup (Fin (n + 1)) ℚ,
          (sP n * a)⁻¹ * B' * b * ((sP n * b)⁻¹ * B * a) =
            a⁻¹ * ((sP n)⁻¹ * B' * ((sP n)⁻¹ * B)) * a from fun a b B B' => by group,
          hrect, mul_one, inv_mul_cancel]
        rfl
      transport_leg := fun h hh =>
        absurd hh ((by decide : ∀ h : theta.Vertex × Fin 3, theta.pair h ≠ h) h) }
  flag c := ((tHex X c.1 (c.2 + 1) (c.2 + 2))⁻¹ * sP n) •
    ((1 : ProjGenLinGroup (Fin (n + 1)) ℚ) : ProjGenLinGroup (Fin (n + 1)) ℚ ⧸ Bq n)
  flag_flat c _ := by
    show ((tHex X (theta.pair (c.1, c.2 + 1)).1 ((theta.pair (c.1, c.2 + 1)).2 + 1)
      ((theta.pair (c.1, c.2 + 1)).2 + 2))⁻¹ * sP n) • _ = tT X (c.1, c.2 + 1) • _
    have e : c.2 + 1 + 1 = c.2 + 2 := by rw [add_assoc]; rfl
    simp only [tT, e, smul_smul]
    generalize theta.pair (c.1, c.2 + 1) = q
    simp only [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq]
    rw [show ∀ A B C D : ProjGenLinGroup (Fin (n + 1)) ℚ,
      (A⁻¹ * sP n)⁻¹ * (B⁻¹ * D * C * (C⁻¹ * sP n)) =
        (sP n)⁻¹ * (A * B⁻¹) * sP n * ((sP n)⁻¹ * D * sP n) from fun A B C D => by group,
      hexF X q.1 (hcube q.1) q.2]
    exact mul_mem (hc _ _ _ _ (add_sub_cancel_right _ _).symm) (hb _)

/-- `tChart X …` is a chart value of `X`. -/
theorem isXChartValue_tChart (hrect hcube hc hb) :
    theta.IsXChartValue X (Quotient.mk'' (tChart X hrect hcube hc hb)) :=
  ⟨tChart X hrect hcube hc hb, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The base point `B⁺` of `PGL_{n+1} ⧸ B⁺`. -/
abbrev o (n : ℕ) : ProjGenLinGroup (Fin (n + 1)) ℚ ⧸ Bq n :=
  ((1 : ProjGenLinGroup (Fin (n + 1)) ℚ) : ProjGenLinGroup (Fin (n + 1)) ℚ ⧸ Bq n)

/-- The four flags of `Q_E` at the side `k` of `v` of the chart value. -/
theorem quadFlags_tChart (hrect hcube hc hb) (v : theta.Vertex) (k : Fin 3) :
    (tChart X hrect hcube hc hb).quadFlags (v, k) = ![
      ((tHex X v (k + 1) (k + 2))⁻¹ * sP n) • o n,
      ((tHex X v (k + 2) k)⁻¹ * sP n) • o n,
      ((tHex X v k (k + 1))⁻¹ * sP n) • o n,
      (tT X (theta.pair (v, k)) * ((tHex X (theta.pair (v, k)).1 ((theta.pair (v, k)).2 + 2)
        (theta.pair (v, k)).2)⁻¹ * sP n)) • o n] := by
  have h1 : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧ k - 1 + 1 = k ∧ k - 1 + 2 = k + 1 :=
    by decide
  funext i
  fin_cases i
  · rfl
  · show ((tHex X v (k + 1 + 1) (k + 1 + 2))⁻¹ * sP n) • o n = _
    rw [(h1 k).1, (h1 k).2.1]; rfl
  · show ((tHex X v (k - 1 + 1) (k - 1 + 2))⁻¹ * sP n) • o n = _
    rw [(h1 k).2.2.1, (h1 k).2.2.2]; rfl
  · show tT X (theta.pair (v, k)) • ((tHex X (theta.pair (v, k)).1
      ((theta.pair (v, k)).2 + 1 + 1) ((theta.pair (v, k)).2 + 1 + 2))⁻¹ * sP n) • o n = _
    rw [(h1 _).1, (h1 _).2.1, smul_smul]; rfl

end chart

/-- A class of `GL_m(ℚ)` with scalar value is `1` in `PGL_m(ℚ)`. -/
theorem mk_eq_one_of_val {m : ℕ} (g : GeneralLinearGroup (Fin m) ℚ) (c : ℚˣ)
    (h : g.1 = Matrix.diagonal fun _ => (c : ℚ)) : ProjGenLinGroup.mk g = 1 := by
  have : g = GeneralLinearGroup.scalar (Fin m) c := Units.ext <| by
    rw [h]; rfl
  rw [this, ProjGenLinGroup.mk_scalar]

/-- An upper triangular class lies in the Borel subgroup. -/
theorem mk_mem_Bq {n : ℕ} (g : GeneralLinearGroup (Fin (n + 1)) ℚ)
    (h : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ).IsUpperTriangular) :
    ProjGenLinGroup.mk g ∈ Bq n :=
  Subgroup.mem_map_of_mem _ h

/-- The frame `xCoordinate` reads on the coset of `mk A` is `A B` with `B` upper triangular. -/
theorem out_out_eq {m : ℕ} (A : GeneralLinearGroup (Fin m) ℚ) :
    ∃ B : GeneralLinearGroup (Fin m) ℚ, (B : Matrix (Fin m) (Fin m) ℚ).IsUpperTriangular ∧
      ((Quotient.out (Quotient.out ((ProjGenLinGroup.mk A : ProjGenLinGroup (Fin m) ℚ) :
        ProjGenLinGroup (Fin m) ℚ ⧸ (borelUpper m ℚ).map ProjGenLinGroup.mk)) :
          GeneralLinearGroup (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ) = A * B := by
  obtain ⟨⟨b, hb⟩, hq⟩ := QuotientGroup.mk_out_eq_mul ((borelUpper m ℚ).map ProjGenLinGroup.mk)
    (ProjGenLinGroup.mk A)
  obtain ⟨b', hb', rfl⟩ := Subgroup.mem_map.1 hb
  have hR : ProjGenLinGroup.mk (Quotient.out (Quotient.out
      ((ProjGenLinGroup.mk A : ProjGenLinGroup (Fin m) ℚ) :
        ProjGenLinGroup (Fin m) ℚ ⧸ (borelUpper m ℚ).map ProjGenLinGroup.mk))) =
        ProjGenLinGroup.mk (A * b') := by
    rw [map_mul, ← hq]; exact QuotientGroup.out_eq' _
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 hR.symm
  refine ⟨b' * GeneralLinearGroup.scalar (Fin m) u, ?_, ?_⟩
  · have hs : ((GeneralLinearGroup.scalar (Fin m) u : GeneralLinearGroup (Fin m) ℚ) :
        Matrix (Fin m) (Fin m) ℚ).IsUpperTriangular := by
      show BlockTriangular (Matrix.scalar (Fin m) (u : ℚ)) id
      exact blockTriangular_diagonal _
    simpa only [Units.val_mul] using hb'.mul hs
  · rw [← hu, mul_assoc, Units.val_mul]

/-- A sum over `Fin m` of terms vanishing from `a` on is the sum over the first `a`. -/
theorem sum_fin_castLE {M : Type*} [AddCommMonoid M] {m a : ℕ} (ha : a ≤ m) (f : Fin m → M)
    (hf : ∀ s : Fin m, a ≤ s → f s = 0) : ∑ s, f s = ∑ q : Fin a, f (Fin.castLE ha q) := by
  let g : ℕ → M := fun s => if h : s < m then f ⟨s, h⟩ else 0
  have e1 : ∑ s, f s = ∑ s ∈ Finset.range m, g s := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun s _ => by simp [g, s.2]
  have e2 : ∑ q : Fin a, f (Fin.castLE ha q) = ∑ s ∈ Finset.range a, g s := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun q _ => by simp [g, lt_of_lt_of_le q.2 ha]; rfl
  rw [e1, e2]
  refine (Finset.sum_subset (Finset.range_subset_range.2 ha) fun s hs hs' => ?_).symm
  simp only [Finset.mem_range, not_lt] at hs hs'
  simp [g, hs, hf ⟨s, hs⟩ hs']

/-- The same for products. -/
theorem prod_fin_castLE {M : Type*} [CommMonoid M] {m a : ℕ} (ha : a ≤ m) (f : Fin m → M) :
    ∏ q : Fin a, f (Fin.castLE ha q) =
      ∏ s ∈ Finset.univ.filter (fun s : Fin m => (s : ℕ) < a), f s := by
  refine Finset.prod_nbij (Fin.castLE ha) (fun q _ => by simp [q.2])
    (fun q _ q' _ h => Fin.castLE_injective ha h) (fun s hs => ?_) fun _ _ => rfl
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs
  exact ⟨⟨s, hs⟩, by simp, rfl⟩

/-- Wedge minors of frames `Φ Aᵢ Bᵢ` (`Bᵢ` upper triangular, frames as columns) are those of the
`Aᵢ` times `det Φ` and the diagonal entries of the `Bᵢ` on the initial segments they use. -/
theorem wedgeMinor_mul {m k : ℕ} (x : Fin k → Fin m → Fin m → ℚ) (Φ : Matrix (Fin m) (Fin m) ℚ)
    (B : Fin k → Matrix (Fin m) (Fin m) ℚ) (hB : ∀ i, (B i).IsUpperTriangular) (a : Fin k → ℕ) :
    wedgeMinor (fun i r => Φ *ᵥ ∑ s, B i s r • x i s) a =
      Φ.det * (∏ i, ∏ r ∈ Finset.univ.filter (fun r : Fin m => (r : ℕ) < a i), B i r r) *
        wedgeMinor x a := by
  unfold wedgeMinor
  split_ifs with h
  swap; · simp
  have hle : ∀ i, a i ≤ m := fun i =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i)).trans h.le
  let e : Fin m ≃ (i : Fin k) × Fin (a i) := (finCongr h.symm).trans finSigmaFinEquiv.symm
  have hp : ∀ j, finSigmaFinEquiv.symm (Fin.cast h.symm j) = e j := fun _ => rfl
  simp only [hp]
  let pos : Fin m → Fin m := fun j => Fin.castLE (hle (e j).1) (e j).2
  let T : Matrix (Fin m) (Fin m) ℚ := fun j j' =>
    if (e j').1 = (e j).1 then B (e j).1 (pos j') (pos j) else 0
  let G : Fin k → ℕ := fun i => ∑ l : Fin i, a (Fin.castLE i.2.le l)
  have hval : ∀ j : Fin m, (j : ℕ) = G (e j).1 + (e j).2 := fun j => by
    rw [← finSigmaFinEquiv_apply]; simp [e]
  have hrow : ∀ j, ∑ s, B (e j).1 s (pos j) • x (e j).1 s =
      ∑ j', T j j' • x (e j').1 (pos j') := fun j => by
    rw [sum_fin_castLE (hle (e j).1) _ fun s hs => by
      have hlt : pos j < s := by
        show ((e j).2 : ℕ) < s; exact lt_of_lt_of_le (e j).2.2 hs
      rw [show B (e j).1 s (pos j) = 0 from hB (e j).1 hlt, zero_smul]]
    rw [Fintype.sum_equiv e _ (fun σ => if σ.1 = (e j).1 then
      B (e j).1 (Fin.castLE (hle σ.1) σ.2) (pos j) • x σ.1 (Fin.castLE (hle σ.1) σ.2) else 0)
      fun j' => by simp only [T, ite_smul, zero_smul]; rfl]
    rw [Fintype.sum_sigma, Fintype.sum_eq_single (e j).1 fun i hi => by simp [hi]]
    simp
  have hW : (Matrix.of fun j => Φ *ᵥ ∑ s, B (e j).1 s (pos j) • x (e j).1 s) =
      T * (Matrix.of fun j => x (e j).1 (pos j)) * Φᵀ := by
    ext j c
    rw [of_apply, hrow j]
    simp only [of_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hT : T.IsLowerTriangular := fun j j' hjj => by
    simp only [T]
    split_ifs with hb
    · apply hB
      have h1 := hval j
      have h2 := hval j'
      have h3 : G (e j').1 = G (e j).1 := congrArg G hb
      have h4 : (j : ℕ) < j' := hjj
      show (pos j : ℕ) < pos j'
      simp only [pos, Fin.val_castLE]
      omega
    · rfl
  have hdiag : ∏ j, T j j =
      ∏ i, ∏ r ∈ Finset.univ.filter (fun r : Fin m => (r : ℕ) < a i), B i r r := by
    rw [Fintype.prod_equiv e _ (fun σ => B σ.1 (Fin.castLE (hle σ.1) σ.2)
      (Fin.castLE (hle σ.1) σ.2)) fun j => by simp only [T, if_true]; rfl, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← prod_fin_castLE (hle i)]
  have key : (Matrix.of fun j => Φ *ᵥ ∑ s, B (e j).1 s (pos j) • x (e j).1 s).det =
      Φ.det * (∏ i, ∏ r ∈ Finset.univ.filter (fun r : Fin m => (r : ℕ) < a i), B i r r) *
        (Matrix.of fun j => x (e j).1 (pos j)).det := by
    rw [hW, det_mul, det_mul, det_transpose, det_of_isLowerTriangular T hT, hdiag]
    ring
  exact key

/-- `S` in `GL₂(ℚ)`. -/
abbrev sG : GeneralLinearGroup (Fin 2) ℚ := antidiagonalSign (n := 1)
/-- `F₁` in `GL₂(ℚ)`. -/
abbrev fG : GeneralLinearGroup (Fin 2) ℚ :=
  rootEmbedding (n := 1) 0 (SpecialLinearGroup.lowerUnipotent 1)
/-- `S` as an explicit element of `GL₂(ℚ)`. -/
def sT : GeneralLinearGroup (Fin 2) ℚ :=
  ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by rw [mul_fin_two, one_fin_two]; norm_num,
    by rw [mul_fin_two, one_fin_two]; norm_num⟩
/-- `F₁` as an explicit element of `GL₂(ℚ)`. -/
def uT : GeneralLinearGroup (Fin 2) ℚ :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by rw [mul_fin_two, one_fin_two]; norm_num,
    by rw [mul_fin_two, one_fin_two]; norm_num⟩
/-- `M(b) = diag(d, 1)`. -/
def dT (d : ℚˣ) : GeneralLinearGroup (Fin 2) ℚ :=
  ⟨!![(d : ℚ), 0; 0, 1], !![(d : ℚ)⁻¹, 0; 0, 1], by rw [mul_fin_two, one_fin_two]; simp,
    by rw [mul_fin_two, one_fin_two]; simp⟩

theorem sG_eq : sG = sT := Units.ext (by decide +kernel)
theorem fG_eq : fG = uT := Units.ext (by decide +kernel)
theorem sP_two : sP 1 = ProjGenLinGroup.mk sT := congrArg ProjGenLinGroup.mk sG_eq

/-- (9.16) for `m = 2`: `diag(x₀, 1)`. -/
theorem edgeDiagonal_one_val (x : Fin 1 → ℚˣ) :
    ((edgeDiagonal x : GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![(x 0 : ℚ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [edgeDiagonal, Finset.filter_singleton]

/-- The edge coordinate of theta read on the side `k` of `v` (the point `e_k + e_{k+1}`). -/
def thetaCoord (X : theta.indexSetJ (1 + 1) → ℚˣ) (v : theta.Vertex) (k : Fin 3) : ℚˣ :=
  theta.coordAt (n := 1) X v (Pi.single k 1 + Pi.single (k + 1) 1)

/-- `M(c)` is `F₁` on the darts leaving `(i, i - 1)`. -/
theorem cM_two (X : theta.indexSetJ (1 + 1) → ℚˣ) (v : theta.Vertex) (i j : Fin 3) (h : i ≠ j)
    (hj : j = i - 1) : cM X v i j h = ProjGenLinGroup.mk uT := by
  simp only [cM, tM, deltaElement, if_pos hj, snakeTransition_two, ← fG_eq]

/-- `M(b)` on the dart leaving `(k, k + 1)` is (9.16), `diag(d, 1)`. -/
theorem bM_two (X : theta.indexSetJ (1 + 1) → ℚˣ) (h : theta.Vertex × Fin 3) :
    bM X h = ProjGenLinGroup.mk (dT (thetaCoord X h.1 h.2)) := by
  refine congrArg ProjGenLinGroup.mk (Units.ext ?_)
  simp only [deltaElement, if_true]
  rw [edgeDiagonal_one_val]
  simp [dT, thetaCoord, add_comm]

/-- The points `e_k + e_{k+1}` are inner points of the `2`-triangulation. -/
theorem mem_innerTriples_two (k : Fin 3) :
    (Pi.single k 1 + Pi.single (k + 1) 1 : Fin 3 → ℕ) ∈ innerTriples (1 + 1) := by
  revert k; decide

/-- The half-edges `h` and `pair h` of theta carry one side of the dual triangulation. -/
theorem theta_side (v : theta.Vertex) (k : Fin 3) :
    theta.dualTriangulation.side (theta.pair (v, k)).1 (theta.pair (v, k)).2 =
      theta.dualTriangulation.side v k := by
  show theta.edgeOf (theta.pair (v, k)) = theta.edgeOf (v, k)
  unfold TrivalentRibbonGraph.edgeOf
  congr 1
  rw [theta.pair_involutive, Finset.pair_comm]

/-- The side `k` of `v` is glued to the side `-k` of `1 - v`, reversed. -/
theorem theta_gluing (v : theta.Vertex) (k : Fin 3) :
    (theta.pair (v, k)) ≠ (v, k) ∧
      theta.dualTriangulation.side (theta.pair (v, k)).1 (theta.pair (v, k)).2 =
        theta.dualTriangulation.side v k ∧
      (Pi.single (theta.pair (v, k)).2 1 + Pi.single ((theta.pair (v, k)).2 + 1) 1 : Fin 3 → ℕ)
        ((theta.pair (v, k)).2 + 2) = 0 ∧
      (Pi.single k 1 + Pi.single (k + 1) 1 : Fin 3 → ℕ) (k + 2) = 0 ∧
      (Pi.single k 1 + Pi.single (k + 1) 1 : Fin 3 → ℕ) k =
        (Pi.single (theta.pair (v, k)).2 1 + Pi.single ((theta.pair (v, k)).2 + 1) 1 : Fin 3 → ℕ)
          ((theta.pair (v, k)).2 + 1) ∧
      (Pi.single k 1 + Pi.single (k + 1) 1 : Fin 3 → ℕ) (k + 1) =
        (Pi.single (theta.pair (v, k)).2 1 + Pi.single ((theta.pair (v, k)).2 + 1) 1 : Fin 3 → ℕ)
          (theta.pair (v, k)).2 := by
  refine ⟨?_, theta_side v k, ?_⟩ <;> revert v k <;> decide

/-- The two sides of an edge of theta carry one edge coordinate. -/
theorem thetaCoord_pair (X : theta.indexSetJ (1 + 1) → ℚˣ) (h : theta.Vertex × Fin 3) :
    thetaCoord X (theta.pair h).1 (theta.pair h).2 = thetaCoord X h.1 h.2 := by
  obtain ⟨v, k⟩ := h
  unfold thetaCoord coordAt
  rw [dif_pos (mem_innerTriples_two _), dif_pos (mem_innerTriples_two _)]
  have hq : Quot.mk (theta.dualTriangulation.mGluing (1 + 1))
      ((theta.pair (v, k)).1, ⟨_, mem_innerTriples_two (theta.pair (v, k)).2⟩) =
        Quot.mk _ (v, ⟨_, mem_innerTriples_two k⟩) :=
    Quot.sound ⟨(theta.pair (v, k)).2, k, theta_gluing v k⟩
  rw [hq]
  rfl

section two
variable (X : theta.indexSetJ (1 + 1) → ℚˣ)

theorem rect_two (h : theta.Vertex × Fin 3) :
    (sP 1)⁻¹ * bM X (theta.pair h) * ((sP 1)⁻¹ * bM X h) = 1 := by
  rw [bM_two, bM_two, thetaCoord_pair, sP_two, ← map_inv, ← map_mul, ← map_mul]
  refine mk_eq_one_of_val _ (-thetaCoord X h.1 h.2) ?_
  simp only [Units.val_mul, sT, dT, Units.inv_mk, mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem cube_two (v : theta.Vertex) : cM X v 0 2 (by decide) * sP 1 * cM X v 2 1 (by decide) *
    sP 1 * cM X v 1 0 (by decide) * sP 1 = 1 := by
  rw [cM_two X v 0 2 _ (by decide), cM_two X v 2 1 _ (by decide), cM_two X v 1 0 _ (by decide),
    sP_two]
  simp only [← map_mul]
  refine mk_eq_one_of_val _ 1 ?_
  simp only [Units.val_mul, sT, uT, mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

theorem conjC_two (v : theta.Vertex) (i j : Fin 3) (h : i ≠ j) (hj : j = i - 1) :
    (sP 1)⁻¹ * cM X v i j h * sP 1 ∈ Bq 1 := by
  rw [cM_two X v i j h hj, sP_two, ← map_inv, ← map_mul, ← map_mul]
  refine mk_mem_Bq _ ?_
  simp only [Units.val_mul, sT, uT, Units.inv_mk]
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

theorem conjB_two (h : theta.Vertex × Fin 3) : (sP 1)⁻¹ * bM X h * sP 1 ∈ Bq 1 := by
  rw [bM_two, sP_two, ← map_inv, ← map_mul, ← map_mul]
  refine mk_mem_Bq _ ?_
  simp only [Units.val_mul, sT, dT, Units.inv_mk]
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

/-- The chart value of `X` on theta, `m = 2` (Theorem 9.2 a). -/
def thetaChart : FlaggedLocalSystem (ProjGenLinGroup (Fin 2) ℚ) theta (Bq 1) 1 :=
  tChart X (rect_two X) (cube_two X) (conjC_two X) (conjB_two X)

/-- `thetaChart X` is a chart value of `X`. -/
theorem isXChartValue_thetaChart :
    theta.IsXChartValue (n := 1) X (Quotient.mk'' (thetaChart X)) :=
  isXChartValue_tChart X _ _ _ _

/-- Theorem 9.2 a on the theta graph (every half-edge inner), `m = 2`: every `X` has a chart
value. -/
theorem exists_isXChartValue_theta : ∃ L, theta.IsXChartValue (n := 1) X L :=
  ⟨_, isXChartValue_thetaChart X⟩

end two

/-- The frame `xCoordinate` reads on a flag (columns of a representative). -/
abbrev fr {m : ℕ} (F : ProjGenLinGroup (Fin m) ℚ ⧸ (borelUpper m ℚ).map ProjGenLinGroup.mk) :
    Fin m → Fin m → ℚ :=
  ((Quotient.out (Quotient.out F) : GeneralLinearGroup (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ)ᵀ
/-- The columns of `A`. -/
abbrev cols {m : ℕ} (A : GeneralLinearGroup (Fin m) ℚ) : Fin m → Fin m → ℚ :=
  (A : Matrix (Fin m) (Fin m) ℚ)ᵀ

/-- The frame read on `g • [A]` is `out g · A · B`, `B` upper triangular and invertible. -/
theorem fr_smul_mk {m : ℕ} (g : ProjGenLinGroup (Fin m) ℚ) (A : GeneralLinearGroup (Fin m) ℚ) :
    ∃ B : GeneralLinearGroup (Fin m) ℚ, (B : Matrix (Fin m) (Fin m) ℚ).IsUpperTriangular ∧
      fr (g • ((ProjGenLinGroup.mk A : ProjGenLinGroup (Fin m) ℚ) :
        ProjGenLinGroup (Fin m) ℚ ⧸ (borelUpper m ℚ).map ProjGenLinGroup.mk)) =
        fun r => ((Quotient.out g : GeneralLinearGroup (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ) *ᵥ
          ∑ s, (B : Matrix (Fin m) (Fin m) ℚ) s r • cols A s := by
  have e : g • ((ProjGenLinGroup.mk A : ProjGenLinGroup (Fin m) ℚ) :
      ProjGenLinGroup (Fin m) ℚ ⧸ (borelUpper m ℚ).map ProjGenLinGroup.mk) =
      ((ProjGenLinGroup.mk (Quotient.out g * A) : ProjGenLinGroup (Fin m) ℚ) :
        ProjGenLinGroup (Fin m) ℚ ⧸ (borelUpper m ℚ).map ProjGenLinGroup.mk) := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, map_mul]
    congr 2
    exact (QuotientGroup.out_eq' g).symm
  obtain ⟨B, hB, hA⟩ := out_out_eq (Quotient.out g * A)
  refine ⟨B, hB, ?_⟩
  rw [e, fr, hA]
  funext r c
  simp only [transpose_apply, Units.val_mul, Matrix.mul_apply, mulVec, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem diag_ne_zero {m : ℕ} (B : GeneralLinearGroup (Fin m) ℚ)
    (hB : (B : Matrix (Fin m) (Fin m) ℚ).IsUpperTriangular) (r : Fin m) :
    (B : Matrix (Fin m) (Fin m) ℚ) r r ≠ 0 := by
  have h := ((Matrix.isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero
  rw [det_of_isUpperTriangular hB] at h
  exact Finset.prod_ne_zero_iff.1 h r (Finset.mem_univ r)

theorem ratio_aux (d p₀ p₀' p₁ p₁' p₂ p₂' p₃ p₃' w₁ w₂ w₃ w₄ : ℚ) (hd : d ≠ 0) (h₀ : p₀ ≠ 0)
    (h₀' : p₀' ≠ 0) (h₁ : p₁ ≠ 0) (h₁' : p₁' ≠ 0) (h₂ : p₂ ≠ 0) (h₂' : p₂' ≠ 0) (h₃ : p₃ ≠ 0)
    (h₃' : p₃' ≠ 0) :
    d * (p₀ * p₁ * p₂' * p₃') * w₁ * (d * (p₀' * p₁' * p₂ * p₃) * w₂) /
      (d * (p₀' * p₁ * p₂ * p₃') * w₃ * (d * (p₀ * p₁' * p₂' * p₃) * w₄)) =
        w₁ * w₂ / (w₃ * w₄) := by
  rw [show d * (p₀ * p₁ * p₂' * p₃') * w₁ * (d * (p₀' * p₁' * p₂ * p₃) * w₂) =
      (d * d * (p₀ * p₀' * p₁ * p₁' * p₂ * p₂' * p₃ * p₃')) * (w₁ * w₂) by ring,
    show d * (p₀' * p₁ * p₂ * p₃') * w₃ * (d * (p₀ * p₁' * p₂' * p₃) * w₄) =
      (d * d * (p₀ * p₀' * p₁ * p₁' * p₂ * p₂' * p₃ * p₃')) * (w₃ * w₄) by ring]
  exact mul_div_mul_left _ _ (by simp [*])

/-- `X^e_{a,b}` does not see the representatives: frames `Φ Aᵢ Bᵢ` give the value on the `Aᵢ`. -/
theorem edgeXRatio_congr {m : ℕ} (x : Fin 4 → Fin m → Fin m → ℚ) (Φ : Matrix (Fin m) (Fin m) ℚ)
    (hΦ : Φ.det ≠ 0) (A : Fin 4 → GeneralLinearGroup (Fin m) ℚ)
    (hx : ∀ i, ∃ B : GeneralLinearGroup (Fin m) ℚ,
      (B : Matrix (Fin m) (Fin m) ℚ).IsUpperTriangular ∧
        x i = fun r => Φ *ᵥ ∑ s, (B : Matrix (Fin m) (Fin m) ℚ) s r • cols (A i) s)
    (a b : ℕ) : edgeXRatio x a b = edgeXRatio (fun i => cols (A i)) a b := by
  choose B hB hxB using hx
  have hx' : x = fun i r => Φ *ᵥ ∑ s, (B i : Matrix (Fin m) (Fin m) ℚ) s r • cols (A i) s :=
    funext hxB
  have hP : ∀ (i : Fin 4) (c : ℕ),
      ∏ r ∈ Finset.univ.filter (fun r : Fin m => (r : ℕ) < c), (B i : Matrix _ _ ℚ) r r ≠ 0 :=
    fun i c => Finset.prod_ne_zero_iff.2 fun r _ => diag_ne_zero _ (hB i) r
  subst hx'
  unfold edgeXRatio
  simp only [wedgeMinor_mul _ Φ (fun i => (B i : Matrix (Fin m) (Fin m) ℚ)) hB,
    Fin.prod_univ_four]
  simp only [cons_val_zero, cons_val_one, cons_val_two, cons_val_three, head_cons, tail_cons]
  generalize wedgeMinor (fun i => cols (A i)) ![a, 0, b - 1, 1] = w₁
  generalize wedgeMinor (fun i => cols (A i)) ![a - 1, 1, b, 0] = w₂
  generalize wedgeMinor (fun i => cols (A i)) ![a - 1, 0, b, 1] = w₃
  generalize wedgeMinor (fun i => cols (A i)) ![a, 1, b - 1, 0] = w₄
  have h0 := hP 0 a; have h0' := hP 0 (a - 1); have h1 := hP 1 0; have h1' := hP 1 1
  have h2 := hP 2 b; have h2' := hP 2 (b - 1); have h3 := hP 3 0; have h3' := hP 3 1
  exact ratio_aux _ _ _ _ _ _ _ _ _ _ _ _ _ hΦ h0 h0' h1 h1' h2 h2' h3 h3'

/-- `S` as an explicit element of `GL₃(ℚ)`. -/
def s3 : GeneralLinearGroup (Fin 3) ℚ :=
  ⟨!![0, 0, 1; 0, -1, 0; 1, 0, 0], !![0, 0, 1; 0, -1, 0; 1, 0, 0],
    by rw [mul_fin_three, one_fin_three]; norm_num, by rw [mul_fin_three, one_fin_three]; norm_num⟩
/-- (9.14) at `m = 3`, `F₂ H₂(x) F₁ F₂`, as an explicit element of `GL₃(ℚ)`. -/
def n3 (x : ℚˣ) : GeneralLinearGroup (Fin 3) ℚ :=
  ⟨!![(x : ℚ), 0, 0; x, x, 0; x, x + 1, 1],
    !![(x : ℚ)⁻¹, 0, 0; -(x : ℚ)⁻¹, (x : ℚ)⁻¹, 0; (x : ℚ)⁻¹, -((x : ℚ) + 1) * (x : ℚ)⁻¹, 1],
    by
      have hx := x.ne_zero
      ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring,
    by
      have hx := x.ne_zero
      ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring⟩
/-- (9.16) at `m = 3`, `diag(x₀ x₁, x₁, 1)`. -/
def d3 (x y : ℚˣ) : GeneralLinearGroup (Fin 3) ℚ :=
  ⟨!![(x : ℚ) * y, 0, 0; 0, (y : ℚ), 0; 0, 0, 1],
    !![(x : ℚ)⁻¹ * (y : ℚ)⁻¹, 0, 0; 0, (y : ℚ)⁻¹, 0; 0, 0, 1],
    by
      have hx := x.ne_zero; have hy := y.ne_zero
      ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring,
    by
      have hx := x.ne_zero; have hy := y.ne_zero
      ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring⟩

theorem sP_three : sP 2 = ProjGenLinGroup.mk s3 :=
  congrArg ProjGenLinGroup.mk (Units.ext (by decide +kernel))

/-- (9.16) for `m = 3`: `diag(x₀ x₁, x₁, 1)`. -/
theorem edgeDiagonal_two_val (x : Fin 2 → ℚˣ) :
    ((edgeDiagonal x : GeneralLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
      !![(x 0 : ℚ) * x 1, 0, 0; 0, (x 1 : ℚ), 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [edgeDiagonal, Finset.prod_filter, Fin.prod_univ_two]

/-- The vertex coordinate of theta at `v`, `m = 3` (the point `(1, 1, 1)`). -/
def xv (X : theta.indexSetJ (2 + 1) → ℚˣ) (v : theta.Vertex) : ℚˣ :=
  theta.coordAt (n := 2) X v ![1, 1, 1]
/-- The edge coordinate `x₀` of `M(b)` leaving `(v, (k, k + 1))`: the point `2 e_k + e_{k+1}`. -/
def eA (X : theta.indexSetJ (2 + 1) → ℚˣ) (v : theta.Vertex) (k : Fin 3) : ℚˣ :=
  theta.coordAt (n := 2) X v (Pi.single (k + 1) 1 + Pi.single k 2)
/-- The edge coordinate `x₁` of `M(b)` leaving `(v, (k, k + 1))`: the point `e_k + 2 e_{k+1}`. -/
def eB (X : theta.indexSetJ (2 + 1) → ℚˣ) (v : theta.Vertex) (k : Fin 3) : ℚˣ :=
  theta.coordAt (n := 2) X v (Pi.single (k + 1) 2 + Pi.single k 1)

section three
variable (X : theta.indexSetJ (2 + 1) → ℚˣ)

/-- `M(c)` is `F₂ H₂(X₍₁,₁,₁₎) F₁ F₂` on the darts leaving `(i, i - 1)`. -/
theorem cM_three (v : theta.Vertex) (i j : Fin 3) (h : i ≠ j) (hj : j = i - 1) :
    cM X v i j h = ProjGenLinGroup.mk (n3 (xv X v)) := by
  have hpt : ∀ i : Fin 3, (Pi.single i (0 + 1) + Pi.single (i - 1) (0 + 1) +
      Pi.single (i - 2) (0 + 1) : Fin 3 → ℕ) = ![1, 1, 1] := by decide
  simp only [cM, tM, deltaElement, if_pos hj, snakeTransition_three, hpt]
  refine congrArg ProjGenLinGroup.mk (Units.ext ?_)
  have hF₂ : ((rootEmbedding (n := 2) 1 (SpecialLinearGroup.lowerUnipotent 1) :
      GeneralLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) = !![1, 0, 0; 0, 1, 0; 0, 1, 1] :=
    by decide +kernel
  have hF₁ : ((rootEmbedding (n := 2) 0 (SpecialLinearGroup.lowerUnipotent 1) :
      GeneralLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) = !![1, 0, 0; 1, 1, 0; 0, 0, 1] :=
    by decide +kernel
  have hH : ∀ x : ℚˣ, ((corootHom (n := 2) 1 x : GeneralLinearGroup (Fin 3) ℚ) :
      Matrix (Fin 3) (Fin 3) ℚ) = !![(x : ℚ), 0, 0; 0, x, 0; 0, 0, 1] := fun x => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [corootHom, diagonal]
  simp only [Units.val_mul, hF₁, hF₂, hH]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, n3, xv] <;> ring

/-- `M(b)` on the dart leaving `(k, k + 1)` is (9.16), `diag(x₀ x₁, x₁, 1)`. -/
theorem bM_three (h : theta.Vertex × Fin 3) :
    bM X h = ProjGenLinGroup.mk (d3 (eA X h.1 h.2) (eB X h.1 h.2)) := by
  refine congrArg ProjGenLinGroup.mk (Units.ext ?_)
  simp only [deltaElement, if_true]
  rw [edgeDiagonal_two_val]
  simp [d3, eA, eB]

/-- The two ends of an edge of theta read its two coordinates in opposite orders. -/
theorem eA_pair (h : theta.Vertex × Fin 3) :
    eA X (theta.pair h).1 (theta.pair h).2 = eB X h.1 h.2 ∧
      eB X (theta.pair h).1 (theta.pair h).2 = eA X h.1 h.2 := by
  obtain ⟨v, k⟩ := h
  have hm : ∀ k : Fin 3, (Pi.single (k + 1) 1 + Pi.single k 2 : Fin 3 → ℕ) ∈ innerTriples (2 + 1) ∧
      (Pi.single (k + 1) 2 + Pi.single k 1 : Fin 3 → ℕ) ∈ innerTriples (2 + 1) := by decide
  have hg : ∀ (v : theta.Vertex) (k : Fin 3), (theta.pair (v, k)) ≠ (v, k) ∧
      (Pi.single ((theta.pair (v, k)).2 + 1) 1 + Pi.single (theta.pair (v, k)).2 2 : Fin 3 → ℕ)
        ((theta.pair (v, k)).2 + 2) = 0 ∧
      (Pi.single (k + 1) 2 + Pi.single k 1 : Fin 3 → ℕ) (k + 2) = 0 ∧
      (Pi.single (k + 1) 2 + Pi.single k 1 : Fin 3 → ℕ) k =
        (Pi.single ((theta.pair (v, k)).2 + 1) 1 + Pi.single (theta.pair (v, k)).2 2 : Fin 3 → ℕ)
          ((theta.pair (v, k)).2 + 1) ∧
      (Pi.single (k + 1) 2 + Pi.single k 1 : Fin 3 → ℕ) (k + 1) =
        (Pi.single ((theta.pair (v, k)).2 + 1) 1 + Pi.single (theta.pair (v, k)).2 2 : Fin 3 → ℕ)
          (theta.pair (v, k)).2 ∧
      (Pi.single ((theta.pair (v, k)).2 + 1) 2 + Pi.single (theta.pair (v, k)).2 1 : Fin 3 → ℕ)
        ((theta.pair (v, k)).2 + 2) = 0 ∧
      (Pi.single (k + 1) 1 + Pi.single k 2 : Fin 3 → ℕ) (k + 2) = 0 ∧
      (Pi.single (k + 1) 1 + Pi.single k 2 : Fin 3 → ℕ) k =
        (Pi.single ((theta.pair (v, k)).2 + 1) 2 + Pi.single (theta.pair (v, k)).2 1 : Fin 3 → ℕ)
          ((theta.pair (v, k)).2 + 1) ∧
      (Pi.single (k + 1) 1 + Pi.single k 2 : Fin 3 → ℕ) (k + 1) =
        (Pi.single ((theta.pair (v, k)).2 + 1) 2 + Pi.single (theta.pair (v, k)).2 1 : Fin 3 → ℕ)
          (theta.pair (v, k)).2 := by decide
  obtain ⟨hne, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg v k
  unfold eA eB coordAt
  rw [dif_pos (hm _).1, dif_pos (hm _).2, dif_pos (hm _).1, dif_pos (hm _).2]
  constructor
  · have hq : Quot.mk (theta.dualTriangulation.mGluing (2 + 1))
        ((theta.pair (v, k)).1, ⟨_, (hm (theta.pair (v, k)).2).1⟩) =
          Quot.mk _ (v, ⟨_, (hm k).2⟩) :=
      Quot.sound ⟨(theta.pair (v, k)).2, k, hne, theta_side v k, h1, h2, h3, h4⟩
    rw [hq]; rfl
  · have hq : Quot.mk (theta.dualTriangulation.mGluing (2 + 1))
        ((theta.pair (v, k)).1, ⟨_, (hm (theta.pair (v, k)).2).2⟩) =
          Quot.mk _ (v, ⟨_, (hm k).1⟩) :=
      Quot.sound ⟨(theta.pair (v, k)).2, k, hne, theta_side v k, h5, h6, h7, h8⟩
    rw [hq]; rfl

theorem rect_three (h : theta.Vertex × Fin 3) :
    (sP 2)⁻¹ * bM X (theta.pair h) * ((sP 2)⁻¹ * bM X h) = 1 := by
  rw [bM_three, bM_three, (eA_pair X h).1, (eA_pair X h).2, sP_three, ← map_inv, ← map_mul,
    ← map_mul]
  refine mk_eq_one_of_val _ (eA X h.1 h.2 * eB X h.1 h.2) ?_
  simp only [Units.val_mul, s3, d3, Units.inv_mk, mul_fin_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem cube_three (v : theta.Vertex) : cM X v 0 2 (by decide) * sP 2 * cM X v 2 1 (by decide) *
    sP 2 * cM X v 1 0 (by decide) * sP 2 = 1 := by
  rw [cM_three X v 0 2 _ (by decide), cM_three X v 2 1 _ (by decide),
    cM_three X v 1 0 _ (by decide), sP_three]
  simp only [← map_mul]
  refine mk_eq_one_of_val _ (xv X v * xv X v) ?_
  simp only [Units.val_mul, s3, n3, mul_fin_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem conjC_three (v : theta.Vertex) (i j : Fin 3) (h : i ≠ j) (hj : j = i - 1) :
    (sP 2)⁻¹ * cM X v i j h * sP 2 ∈ Bq 2 := by
  rw [cM_three X v i j h hj, sP_three, ← map_inv, ← map_mul, ← map_mul]
  refine mk_mem_Bq _ ?_
  simp only [Units.val_mul, s3, n3, Units.inv_mk, mul_fin_three]
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

theorem conjB_three (h : theta.Vertex × Fin 3) : (sP 2)⁻¹ * bM X h * sP 2 ∈ Bq 2 := by
  rw [bM_three, sP_three, ← map_inv, ← map_mul, ← map_mul]
  refine mk_mem_Bq _ ?_
  simp only [Units.val_mul, s3, d3, Units.inv_mk, mul_fin_three]
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

/-- The chart value of `X` on theta, `m = 3` (Theorem 9.2 a). -/
def thetaChart3 : FlaggedLocalSystem (ProjGenLinGroup (Fin 3) ℚ) theta (Bq 2) 1 :=
  tChart X (rect_three X) (cube_three X) (conjC_three X) (conjB_three X)

/-- Theorem 9.2 a on the theta graph, `m = 3`: every `X` (two vertex and six edge coordinates)
has a chart value. -/
theorem exists_isXChartValue_theta_three : ∃ L, theta.IsXChartValue (n := 2) X L :=
  ⟨_, isXChartValue_tChart X (rect_three X) (cube_three X) (conjC_three X) (conjB_three X)⟩

end three

/-- Products of explicit `4 × 4` matrices. -/
theorem mul_fin_four {α : Type*} [CommRing α]
    (a₁₁ a₁₂ a₁₃ a₁₄ a₂₁ a₂₂ a₂₃ a₂₄ a₃₁ a₃₂ a₃₃ a₃₄ a₄₁ a₄₂ a₄₃ a₄₄
      b₁₁ b₁₂ b₁₃ b₁₄ b₂₁ b₂₂ b₂₃ b₂₄ b₃₁ b₃₂ b₃₃ b₃₄ b₄₁ b₄₂ b₄₃ b₄₄ : α) :
    !![a₁₁, a₁₂, a₁₃, a₁₄; a₂₁, a₂₂, a₂₃, a₂₄; a₃₁, a₃₂, a₃₃, a₃₄; a₄₁, a₄₂, a₄₃, a₄₄] *
      !![b₁₁, b₁₂, b₁₃, b₁₄; b₂₁, b₂₂, b₂₃, b₂₄; b₃₁, b₃₂, b₃₃, b₃₄; b₄₁, b₄₂, b₄₃, b₄₄] =
    !![a₁₁ * b₁₁ + a₁₂ * b₂₁ + a₁₃ * b₃₁ + a₁₄ * b₄₁, a₁₁ * b₁₂ + a₁₂ * b₂₂ + a₁₃ * b₃₂ + a₁₄ * b₄₂,
        a₁₁ * b₁₃ + a₁₂ * b₂₃ + a₁₃ * b₃₃ + a₁₄ * b₄₃,
          a₁₁ * b₁₄ + a₁₂ * b₂₄ + a₁₃ * b₃₄ + a₁₄ * b₄₄;
      a₂₁ * b₁₁ + a₂₂ * b₂₁ + a₂₃ * b₃₁ + a₂₄ * b₄₁, a₂₁ * b₁₂ + a₂₂ * b₂₂ + a₂₃ * b₃₂ + a₂₄ * b₄₂,
        a₂₁ * b₁₃ + a₂₂ * b₂₃ + a₂₃ * b₃₃ + a₂₄ * b₄₃,
          a₂₁ * b₁₄ + a₂₂ * b₂₄ + a₂₃ * b₃₄ + a₂₄ * b₄₄;
      a₃₁ * b₁₁ + a₃₂ * b₂₁ + a₃₃ * b₃₁ + a₃₄ * b₄₁, a₃₁ * b₁₂ + a₃₂ * b₂₂ + a₃₃ * b₃₂ + a₃₄ * b₄₂,
        a₃₁ * b₁₃ + a₃₂ * b₂₃ + a₃₃ * b₃₃ + a₃₄ * b₄₃,
          a₃₁ * b₁₄ + a₃₂ * b₂₄ + a₃₃ * b₃₄ + a₃₄ * b₄₄;
      a₄₁ * b₁₁ + a₄₂ * b₂₁ + a₄₃ * b₃₁ + a₄₄ * b₄₁, a₄₁ * b₁₂ + a₄₂ * b₂₂ + a₄₃ * b₃₂ + a₄₄ * b₄₂,
        a₄₁ * b₁₃ + a₄₂ * b₂₃ + a₄₃ * b₃₃ + a₄₄ * b₄₃,
          a₄₁ * b₁₄ + a₄₂ * b₂₄ + a₄₃ * b₃₄ + a₄₄ * b₄₄]
    := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `S` as an explicit element of `GL₄(ℚ)`. -/
def s4 : GeneralLinearGroup (Fin 4) ℚ :=
  ⟨!![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0],
    !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0],
    by rw [mul_fin_four]; ext i j; fin_cases i <;> fin_cases j <;> simp,
    by rw [mul_fin_four]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩

theorem sP_four : sP 3 = ProjGenLinGroup.mk s4 :=
  congrArg ProjGenLinGroup.mk (Units.ext (by decide +kernel))

/-- (9.14) at `m = 4` as an explicit matrix: `a = X₀₀₁`, `b = X₁₀₀`, `c = X₀₁₀`. -/
def n4 (a b c : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a * b * c, 0, 0, 0; a * b * c, a * b * c, 0, 0; a * b * c, a * c + a * b * c, a * c, 0;
    a * b * c, c + a * c + a * b * c, 1 + c + a * c, 1]

/-- FG Proposition 9.2, `m = 4`, as a matrix. -/
theorem snakeTransition_four_val (X : ℕ → ℕ → ℕ → ℚˣ) :
    ((snakeTransition (n := 3) X : GeneralLinearGroup (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ) =
      n4 (X 0 0 1) (X 1 0 0) (X 0 1 0) := by
  have hF₀ : ((rootEmbedding (n := 3) 0 (SpecialLinearGroup.lowerUnipotent 1) :
      GeneralLinearGroup (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ) =
      !![1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by decide +kernel
  have hF₁ : ((rootEmbedding (n := 3) 1 (SpecialLinearGroup.lowerUnipotent 1) :
      GeneralLinearGroup (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1] := by decide +kernel
  have hF₂ : ((rootEmbedding (n := 3) 2 (SpecialLinearGroup.lowerUnipotent 1) :
      GeneralLinearGroup (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1] := by decide +kernel
  have hH₁ : ∀ x : ℚˣ, ((corootHom (n := 3) 1 x : GeneralLinearGroup (Fin 4) ℚ) :
      Matrix (Fin 4) (Fin 4) ℚ) = !![(x : ℚ), 0, 0, 0; 0, x, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] :=
    fun x => by ext i j; fin_cases i <;> fin_cases j <;> simp [corootHom, diagonal]
  have hH₂ : ∀ x : ℚˣ, ((corootHom (n := 3) 2 x : GeneralLinearGroup (Fin 4) ℚ) :
      Matrix (Fin 4) (Fin 4) ℚ) = !![(x : ℚ), 0, 0, 0; 0, x, 0, 0; 0, 0, x, 0; 0, 0, 0, 1] :=
    fun x => by ext i j; fin_cases i <;> fin_cases j <;> simp [corootHom, diagonal]
  rw [snakeTransition_four]
  simp only [Units.val_mul, hF₀, hF₁, hF₂, hH₁, hH₂]
  ext i j; fin_cases i <;> fin_cases j <;> simp [n4] <;> ring

/-- The vertex coordinate of theta at `v`, `m = 4`, at the point with `2` at `k`. -/
def zc (X : theta.indexSetJ (3 + 1) → ℚˣ) (v : theta.Vertex) (k : Fin 3) : ℚˣ :=
  theta.coordAt (n := 3) X v (Pi.single k 2 + Pi.single (k + 1) 1 + Pi.single (k + 2) 1)
/-- The edge coordinate `x_a` of `M(b)` leaving `(v, (k, k + 1))`, `m = 4`. -/
def ex (X : theta.indexSetJ (3 + 1) → ℚˣ) (v : theta.Vertex) (k : Fin 3) (a : Fin 3) : ℚˣ :=
  theta.coordAt (n := 3) X v (Pi.single (k + 1) ((a : ℕ) + 1) + Pi.single k (3 - (a : ℕ)))

section four
variable (X : theta.indexSetJ (3 + 1) → ℚˣ)

theorem cM_four_val (v : theta.Vertex) (i j : Fin 3) (h : i ≠ j) (hj : j = i - 1) :
    ((theta.deltaElement X (v, ⟨(i, j), h⟩) .c : GeneralLinearGroup (Fin 4) ℚ) :
      Matrix (Fin 4) (Fin 4) ℚ) = n4 (zc X v (i + 1)) (zc X v i) (zc X v (i + 2)) := by
  have h1 : ∀ i : Fin 3, (Pi.single i (0 + 1) + Pi.single (i - 1) (0 + 1) +
      Pi.single (i - 2) (1 + 1) : Fin 3 → ℕ) =
        Pi.single (i + 1) 2 + Pi.single (i + 1 + 1) 1 + Pi.single (i + 1 + 2) 1 := by decide
  have h2 : ∀ i : Fin 3, (Pi.single i (1 + 1) + Pi.single (i - 1) (0 + 1) +
      Pi.single (i - 2) (0 + 1) : Fin 3 → ℕ) =
        Pi.single i 2 + Pi.single (i + 1) 1 + Pi.single (i + 2) 1 := by decide
  have h3 : ∀ i : Fin 3, (Pi.single i (0 + 1) + Pi.single (i - 1) (1 + 1) +
      Pi.single (i - 2) (0 + 1) : Fin 3 → ℕ) =
        Pi.single (i + 2) 2 + Pi.single (i + 2 + 1) 1 + Pi.single (i + 2 + 2) 1 := by decide
  simp only [deltaElement, if_pos hj, snakeTransition_four_val, h1, h2, h3, zc]

/-- (9.16) at `m = 4`: `diag(x₀ x₁ x₂, x₁ x₂, x₂, 1)`. -/
def d4 (x y z : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![x * y * z, 0, 0, 0; 0, y * z, 0, 0; 0, 0, z, 0; 0, 0, 0, 1]

theorem bM_four_val (h : theta.Vertex × Fin 3) :
    ((theta.deltaElement X (h.1, ⟨(h.2, h.2 + 1), (by decide : ∀ k : Fin 3, k ≠ k + 1) h.2⟩) .b :
      GeneralLinearGroup (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ) =
      d4 (ex X h.1 h.2 0) (ex X h.1 h.2 1) (ex X h.1 h.2 2) := by
  simp only [deltaElement, if_true]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [edgeDiagonal, Finset.prod_filter, Fin.prod_univ_three, d4, ex] <;> ring

/-- The two ends of an edge of theta read its three coordinates in opposite orders. -/
theorem ex_pair (h : theta.Vertex × Fin 3) (a : Fin 3) :
    ex X (theta.pair h).1 (theta.pair h).2 a = ex X h.1 h.2 a.rev := by
  obtain ⟨v, k⟩ := h
  have hm : ∀ (k a : Fin 3),
      (Pi.single (k + 1) ((a : ℕ) + 1) + Pi.single k (3 - (a : ℕ)) : Fin 3 → ℕ) ∈
        innerTriples (3 + 1) := by decide
  have hg : ∀ (v : theta.Vertex) (k a : Fin 3), (theta.pair (v, k)) ≠ (v, k) ∧
      (Pi.single ((theta.pair (v, k)).2 + 1) ((a : ℕ) + 1) +
        Pi.single (theta.pair (v, k)).2 (3 - (a : ℕ)) : Fin 3 → ℕ) ((theta.pair (v, k)).2 + 2) = 0 ∧
      (Pi.single (k + 1) ((a.rev : ℕ) + 1) + Pi.single k (3 - (a.rev : ℕ)) : Fin 3 → ℕ) (k + 2) =
        0 ∧
      (Pi.single (k + 1) ((a.rev : ℕ) + 1) + Pi.single k (3 - (a.rev : ℕ)) : Fin 3 → ℕ) k =
        (Pi.single ((theta.pair (v, k)).2 + 1) ((a : ℕ) + 1) +
          Pi.single (theta.pair (v, k)).2 (3 - (a : ℕ)) : Fin 3 → ℕ) ((theta.pair (v, k)).2 + 1) ∧
      (Pi.single (k + 1) ((a.rev : ℕ) + 1) + Pi.single k (3 - (a.rev : ℕ)) : Fin 3 → ℕ) (k + 1) =
        (Pi.single ((theta.pair (v, k)).2 + 1) ((a : ℕ) + 1) +
          Pi.single (theta.pair (v, k)).2 (3 - (a : ℕ)) : Fin 3 → ℕ) (theta.pair (v, k)).2 := by
    decide
  obtain ⟨hne, h1, h2, h3, h4⟩ := hg v k a
  unfold ex coordAt
  rw [dif_pos (hm _ _), dif_pos (hm _ _)]
  have hq : Quot.mk (theta.dualTriangulation.mGluing (3 + 1))
      ((theta.pair (v, k)).1, ⟨_, hm (theta.pair (v, k)).2 a⟩) =
        Quot.mk _ (v, ⟨_, hm k a.rev⟩) :=
    Quot.sound ⟨(theta.pair (v, k)).2, k, hne, theta_side v k, h1, h2, h3, h4⟩
  rw [hq]; rfl

theorem rect_four (h : theta.Vertex × Fin 3) :
    (sP 3)⁻¹ * bM X (theta.pair h) * ((sP 3)⁻¹ * bM X h) = 1 := by
  simp only [bM, tM, sP_four, ← map_inv, ← map_mul]
  refine mk_eq_one_of_val _ (-(ex X h.1 h.2 0 * ex X h.1 h.2 1 * ex X h.1 h.2 2)) ?_
  simp only [Units.val_mul, bM_four_val, ex_pair, s4, Units.inv_mk, d4, mul_fin_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.rev] <;> ring

theorem cube_four (v : theta.Vertex) : cM X v 0 2 (by decide) * sP 3 * cM X v 2 1 (by decide) *
    sP 3 * cM X v 1 0 (by decide) * sP 3 = 1 := by
  simp only [cM, tM, sP_four, ← map_mul]
  refine mk_eq_one_of_val _ ((zc X v 0 * zc X v 1 * zc X v 2) ^ 2) ?_
  simp only [Units.val_mul, cM_four_val X v _ _ _ (by decide : (2 : Fin 3) = 0 - 1),
    cM_four_val X v _ _ _ (by decide : (1 : Fin 3) = 2 - 1),
    cM_four_val X v _ _ _ (by decide : (0 : Fin 3) = 1 - 1), s4, n4, mul_fin_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem conjC_four (v : theta.Vertex) (i j : Fin 3) (h : i ≠ j) (hj : j = i - 1) :
    (sP 3)⁻¹ * cM X v i j h * sP 3 ∈ Bq 3 := by
  simp only [cM, tM, sP_four, ← map_inv, ← map_mul]
  refine mk_mem_Bq _ ?_
  simp only [Units.val_mul, cM_four_val X v i j h hj, s4, Units.inv_mk, n4, mul_fin_four]
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

theorem conjB_four (h : theta.Vertex × Fin 3) : (sP 3)⁻¹ * bM X h * sP 3 ∈ Bq 3 := by
  simp only [bM, tM, sP_four, ← map_inv, ← map_mul]
  refine mk_mem_Bq _ ?_
  simp only [Units.val_mul, bM_four_val, s4, Units.inv_mk, d4, mul_fin_four]
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

/-- Theorem 9.2 a on the theta graph, `m = 4`: every `X` (three vertex coordinates at each vertex,
three edge coordinates on each edge) has a chart value. The hexagons close only when `M(c)` reads
`X_{αβγ}` on the flags `(i, i - 1, i - 2)`. -/
theorem exists_isXChartValue_theta_four : ∃ L, theta.IsXChartValue (n := 3) X L :=
  ⟨_, isXChartValue_tChart X (rect_four X) (cube_four X) (conjC_four X) (conjB_four X)⟩

end four

/-- Gauge equivariance of `Q_E`: a gauge transformation moves its four flags by `φ(v)`. -/
theorem quadFlags_smul {G : Type*} [Group G] {Γ : TrivalentRibbonGraph} {P : Subgroup G}
    {s : Subgroup.center G} (φ : Γ.Vertex → G) (L : FlaggedLocalSystem G Γ P s)
    (h : Γ.Vertex × Fin 3) : (φ • L).quadFlags h = fun i => φ h.1 • L.quadFlags h i := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · show (φ • L.conn).transport (Γ.pair h) •
        (φ (Γ.pair h).1 • L.flag ((Γ.pair h).1, (Γ.pair h).2 + 1)) =
      φ h.1 • (L.conn.transport (Γ.pair h) • L.flag ((Γ.pair h).1, (Γ.pair h).2 + 1))
    rw [Connection.smul_transport, Γ.pair_involutive h, smul_smul, smul_smul, inv_mul_cancel_right]

section read
variable {n : ℕ} (X : theta.indexSetJ (n + 1) → ℚˣ) {hrect hcube hc hb}
  {L : theta.FramedModuli (ProjGenLinGroup (Fin (n + 1)) ℚ) (Bq n)}

/-- The edge ratio of `Q_E` of any chart value is read on words `Q` for the flags of the chart. -/
theorem edgeX_chart (hL : theta.IsXChartValue X L) (v : theta.Vertex) (k : Fin 3)
    (Q : Fin 4 → GeneralLinearGroup (Fin (n + 1)) ℚ)
    (hQ : ∀ i, (tChart X hrect hcube hc hb).quadFlags (v, k) i =
      ((ProjGenLinGroup.mk (Q i) : ProjGenLinGroup (Fin (n + 1)) ℚ) :
        ProjGenLinGroup (Fin (n + 1)) ℚ ⧸ Bq n)) (a b : ℕ) :
    edgeXRatio (fun i => fr ((Quotient.out L).quadFlags (v, k) i)) a b =
      edgeXRatio (fun i => cols (Q i)) a b := by
  obtain rfl := isXChartValue_functional hL (isXChartValue_tChart X hrect hcube hc hb)
  obtain ⟨φ, hφ⟩ := MulAction.mem_orbit_iff.1 (Quotient.exact' (Quotient.out_eq'
    (Quotient.mk'' (tChart X hrect hcube hc hb) :
      theta.FramedModuli (ProjGenLinGroup (Fin (n + 1)) ℚ) (Bq n))))
  rw [← hφ]
  simp only [quadFlags_smul, hQ]
  exact edgeXRatio_congr _ _ ((Matrix.isUnit_iff_isUnit_det _).1
    (Quotient.out (φ v)).isUnit).ne_zero Q (fun i => fr_smul_mk _ _) a b

end read

theorem wedge2 (x : Fin 4 → Fin 2 → Fin 2 → ℚ) (a : Fin 4 → ℕ) (i j : Fin 4) (hs : ∑ k, a k = 2)
    (hM : (Matrix.of fun r : Fin 2 => let p := finSigmaFinEquiv.symm (Fin.cast hs.symm r)
      x p.1 (Fin.castLE ((Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
        (Finset.mem_univ p.1)).trans hs.le) p.2)) = Matrix.of ![x i 0, x j 0]) :
    wedgeMinor x a = (Matrix.of ![x i 0, x j 0]).det := by
  rw [wedgeMinor, dif_pos hs, hM]
/-- Every inner point of the `2`-triangulation is `e_k + e_{k+1}` for one side `k`. -/
theorem innerTriples_two (t : Fin 3 → ℕ) (ht : t ∈ innerTriples (1 + 1)) :
    ∃ k : Fin 3, t = Pi.single k 1 + Pi.single (k + 1) 1 := by
  rw [show innerTriples (1 + 1) = {Pi.single 0 1 + Pi.single (0 + 1) 1,
    Pi.single 1 1 + Pi.single (1 + 1) 1, Pi.single 2 1 + Pi.single (2 + 1) 1} by decide] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- `X^e_{1,1}` at `m = 2` on explicit frames. -/
theorem edgeXRatio_two (x : Fin 4 → Fin 2 → Fin 2 → ℚ) :
    edgeXRatio x 1 1 = (Matrix.of ![x 0 0, x 3 0]).det * (Matrix.of ![x 1 0, x 2 0]).det /
      ((Matrix.of ![x 2 0, x 3 0]).det * (Matrix.of ![x 0 0, x 1 0]).det) := by
  have s4 : ∀ a : Fin 4 → ℕ, ∑ k, a k = a 0 + (a 1 + (a 2 + a 3)) := fun a => by
    simp [Fin.sum_univ_succ]
  simp only [edgeXRatio, Nat.sub_self]
  rw [wedge2 x ![1, 0, 0, 1] 0 3 (by rw [s4]; rfl) (by ext r c; fin_cases r <;> rfl),
    wedge2 x ![0, 1, 1, 0] 1 2 (by rw [s4]; rfl) (by ext r c; fin_cases r <;> rfl),
    wedge2 x ![0, 0, 1, 1] 2 3 (by rw [s4]; rfl) (by ext r c; fin_cases r <;> rfl),
    wedge2 x ![1, 1, 0, 0] 0 1 (by rw [s4]; rfl) (by ext r c; fin_cases r <;> rfl)]

/-- The words in `GL₂(ℚ)` of the four flags `X, Y, Z, T` of `Q_E` for the side `k` of the chart
value on theta (`F S` the hexagon step, `D = diag(d, 1)` the rectangle, flags `B⁻ = S B⁺`). -/
def quadGL (k : Fin 3) (d : ℚˣ) : Fin 4 → GeneralLinearGroup (Fin 2) ℚ :=
  (![![(uT * sT)⁻¹ * sT, (uT * (sT * (uT * sT)))⁻¹ * sT, sT,
      sT⁻¹ * dT d * (uT * (sT * (uT * sT)))⁻¹ * sT],
    ![(uT * (sT * (uT * sT)))⁻¹ * sT, sT, (uT * sT)⁻¹ * sT,
      (sT * (uT * sT))⁻¹ * dT d * (uT * (sT * (uT * sT))) * (uT * sT)⁻¹ * sT],
    ![sT, (uT * sT)⁻¹ * sT, (uT * (sT * (uT * sT)))⁻¹ * sT,
      (sT * (uT * (sT * (uT * sT))))⁻¹ * dT d * (uT * sT) * sT]] :
    Fin 3 → Fin 4 → GeneralLinearGroup (Fin 2) ℚ) k

theorem quadFlags_thetaChart (X : theta.indexSetJ (1 + 1) → ℚˣ) (v : theta.Vertex) (k : Fin 3)
    (i : Fin 4) :
    (tChart X (rect_two X) (cube_two X) (conjC_two X) (conjB_two X)).quadFlags (v, k) i =
      ((ProjGenLinGroup.mk (quadGL k (thetaCoord X v k) i) : ProjGenLinGroup (Fin 2) ℚ) :
        ProjGenLinGroup (Fin 2) ℚ ⧸ Bq 1) := by
  have c10 : ∀ v, cM X v 1 0 (by decide) = ProjGenLinGroup.mk uT :=
    fun v => cM_two X v 1 0 _ (by decide)
  have c21 : ∀ v, cM X v 2 1 (by decide) = ProjGenLinGroup.mk uT :=
    fun v => cM_two X v 2 1 _ (by decide)
  have hp : ∀ h : theta.Vertex × Fin 3, (theta.pair h).2 = -h.2 := fun _ => rfl
  have hn1 : (-1 : Fin 3) = 2 := by decide
  have hn2 : (-2 : Fin 3) = 1 := by decide
  have t0 : thetaCoord X (theta.pair (v, 0)).1 0 = thetaCoord X v 0 := by
    rw [← thetaCoord_pair X (v, 0), hp]; simp [hn1, hn2]
  have t1 : thetaCoord X (theta.pair (v, 1)).1 2 = thetaCoord X v 1 := by
    rw [← thetaCoord_pair X (v, 1), hp]; simp [hn1, hn2]
  have t2 : thetaCoord X (theta.pair (v, 2)).1 1 = thetaCoord X v 2 := by
    rw [← thetaCoord_pair X (v, 2), hp]; simp [hn1, hn2]
  rw [quadFlags_tChart]
  fin_cases k <;> fin_cases i <;>
    simp [quadGL, tT, hex_01, hex_10, hex_12, hex_21, hex_20, hex_02, c10, c21, bM_two,
      thetaCoord_pair, theta.pair_involutive, sP_two, map_mul, map_inv, mul_assoc,
      _root_.mul_inv_rev,
      MulAction.Quotient.smul_coe, smul_eq_mul, hp, hn1, hn2, t0, t1, t2]

/-- The edge ratio of the four flags of `Q_E` of the chart value is the edge coordinate. -/
theorem edgeXRatio_quadGL (k : Fin 3) (d : ℚˣ) :
    edgeXRatio (fun i => cols (quadGL k d i)) 1 1 = d := by
  have hd := d.ne_zero
  rw [edgeXRatio_two]
  fin_cases k <;>
    simp [quadGL, cols, sT, uT, dT, Units.val_mul, Units.inv_mk, _root_.mul_inv_rev, mul_fin_two,
      det_fin_two] <;> field_simp <;> ring

/-- Theorem 9.2 b on the theta graph, `m = 2`, every `X`: the `X`-coordinates (`xCoordinate`,
FG's `X^e_{1,1}` of Figure 9.7) of a chart value of `X` are `X`. -/
theorem xCoordinate_theta (X : theta.indexSetJ (1 + 1) → ℚˣ)
    (L : theta.FramedModuli (ProjGenLinGroup (Fin (1 + 1)) ℚ)
      ((borelUpper (1 + 1) ℚ).map ProjGenLinGroup.mk))
    (hL : theta.IsXChartValue X L) (j : theta.indexSetJ (1 + 1)) :
    theta.xCoordinate L j = X j := by
  have hk2 : ∀ k k' : Fin 3, (Pi.single k 1 + Pi.single (k + 1) 1 : Fin 3 → ℕ) (k' + 2) = 0 ↔
      k' = k := by decide
  have w1 : ∀ k : Fin 3, (Pi.single k 1 + Pi.single (k + 1) 1 : Fin 3 → ℕ) (k + 1) = 1 := by
    decide
  have w0 : ∀ k : Fin 3, (Pi.single k 1 + Pi.single (k + 1) 1 : Fin 3 → ℕ) k = 1 := by decide
  obtain ⟨⟨v, t, ht⟩, hp⟩ : ∃ p, Quot.out j.1 = p := ⟨_, rfl⟩
  obtain ⟨k, rfl⟩ := innerTriples_two t ht
  have hj1 : Quot.mk _ (v, ⟨_, ht⟩) = j.1 := hp ▸ Quot.out_eq j.1
  have hX : thetaCoord X v k = X j := by
    unfold thetaCoord coordAt
    rw [dif_pos ht, dif_pos (hj1 ▸ j.2)]
    exact congrArg X (Subtype.ext hj1)
  rw [← hX]
  unfold TrivalentRibbonGraph.xCoordinate
  simp only [hp]
  rw [dif_pos ⟨k, (hk2 k k).2 rfl⟩]
  generalize_proofs _ hz
  rw [(hk2 _ _).1 hz.choose_spec, w1, w0,
    edgeX_chart X hL v k _ (quadFlags_thetaChart X v k), edgeXRatio_quadGL]

/-- A wedge minor is the determinant of the rows it picks. -/
theorem wedgeMinor_eq {m k : ℕ} (x : Fin k → Fin m → Fin m → ℚ) (a : Fin k → ℕ)
    (w : Fin m → Fin m → ℚ)
    (hs : ∑ i, a i = m)
    (hM : (Matrix.of fun r : Fin m => let p := finSigmaFinEquiv.symm (Fin.cast hs.symm r)
      x p.1 (Fin.castLE ((Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
        (Finset.mem_univ p.1)).trans hs.le) p.2)) = Matrix.of w) :
    wedgeMinor x a = (Matrix.of w).det := by
  rw [wedgeMinor, dif_pos hs, hM]

/-- `X^v_{1,1,1}` does not see the representatives: frames `Φ Aᵢ Bᵢ` give the value on the `Aᵢ`. -/
theorem vertexXRatio_congr {m : ℕ} (x : Fin 3 → Fin m → Fin m → ℚ)
    (Φ : Matrix (Fin m) (Fin m) ℚ) (hΦ : Φ.det ≠ 0) (A : Fin 3 → GeneralLinearGroup (Fin m) ℚ)
    (hx : ∀ i, ∃ B : GeneralLinearGroup (Fin m) ℚ,
      (B : Matrix (Fin m) (Fin m) ℚ).IsUpperTriangular ∧
        x i = fun r => Φ *ᵥ ∑ s, (B : Matrix (Fin m) (Fin m) ℚ) s r • cols (A i) s) :
    vertexXRatio x ![1, 1, 1] = vertexXRatio (fun i => cols (A i)) ![1, 1, 1] := by
  choose B hB hxB using hx
  have hx' : x = fun i r => Φ *ᵥ ∑ s, (B i : Matrix (Fin m) (Fin m) ℚ) s r • cols (A i) s :=
    funext hxB
  have hP : ∀ (i : Fin 3) (c : ℕ),
      ∏ r ∈ Finset.univ.filter (fun r : Fin m => (r : ℕ) < c), (B i : Matrix _ _ ℚ) r r ≠ 0 :=
    fun i c => Finset.prod_ne_zero_iff.2 fun r _ => diag_ne_zero _ (hB i) r
  subst hx'
  obtain ⟨P, hq⟩ : ∃ P : Fin 3 → ℕ → ℚ, ∀ i c,
      ∏ r ∈ Finset.univ.filter (fun r : Fin m => (r : ℕ) < c), (B i : Matrix _ _ ℚ) r r = P i c :=
    ⟨_, fun _ _ => rfl⟩
  have hP' : ∀ i c, P i c ≠ 0 := fun i c => hq i c ▸ hP i c
  have e : ∀ y : Fin 3 → Fin m → Fin m → ℚ, vertexXRatio y ![1, 1, 1] =
      wedgeMinor y ![0, 2, 1] * wedgeMinor y ![1, 0, 2] * wedgeMinor y ![2, 1, 0] /
        (wedgeMinor y ![2, 0, 1] * wedgeMinor y ![1, 2, 0] * wedgeMinor y ![0, 1, 2]) := by
    have v₁ : (![1, 1, 1] - Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℕ) = ![0, 2, 1] := by decide
    have v₂ : (![1, 1, 1] - Pi.single 1 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![1, 0, 2] := by decide
    have v₃ : (![1, 1, 1] - Pi.single 2 1 + Pi.single 0 1 : Fin 3 → ℕ) = ![2, 1, 0] := by decide
    have v₄ : (![1, 1, 1] + Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℕ) = ![2, 0, 1] := by decide
    have v₅ : (![1, 1, 1] + Pi.single 1 1 - Pi.single 2 1 : Fin 3 → ℕ) = ![1, 2, 0] := by decide
    have v₆ : (![1, 1, 1] + Pi.single 2 1 - Pi.single 0 1 : Fin 3 → ℕ) = ![0, 1, 2] := by decide
    intro y
    simp only [vertexXRatio, v₁, v₂, v₃, v₄, v₅, v₆]
  rw [e, e]
  simp only [wedgeMinor_mul _ Φ (fun i => (B i : Matrix (Fin m) (Fin m) ℚ)) hB, hq,
    Fin.prod_univ_three]
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  generalize wedgeMinor (fun i => cols (A i)) ![0, 2, 1] = w₁
  generalize wedgeMinor (fun i => cols (A i)) ![1, 0, 2] = w₂
  generalize wedgeMinor (fun i => cols (A i)) ![2, 1, 0] = w₃
  generalize wedgeMinor (fun i => cols (A i)) ![2, 0, 1] = w₄
  generalize wedgeMinor (fun i => cols (A i)) ![1, 2, 0] = w₅
  generalize wedgeMinor (fun i => cols (A i)) ![0, 1, 2] = w₆
  calc _ = (Φ.det ^ 3 * (P 0 0 * P 0 1 * P 0 2 * P 1 0 * P 1 1 * P 1 2 * P 2 0 * P 2 1 * P 2 2)) *
        (w₁ * w₂ * w₃) / ((Φ.det ^ 3 *
          (P 0 0 * P 0 1 * P 0 2 * P 1 0 * P 1 1 * P 1 2 * P 2 0 * P 2 1 * P 2 2)) *
        (w₄ * w₅ * w₆)) := by ring
    _ = _ := mul_div_mul_left _ _ (by simp [hΦ, hP'])

/-- `X^v_{1,1,1}` on frames, as the six wedge minors it is made of. -/
theorem vertexXRatio_one {m : ℕ} (y : Fin 3 → Fin m → Fin m → ℚ) : vertexXRatio y ![1, 1, 1] =
    wedgeMinor y ![0, 2, 1] * wedgeMinor y ![1, 0, 2] * wedgeMinor y ![2, 1, 0] /
      (wedgeMinor y ![2, 0, 1] * wedgeMinor y ![1, 2, 0] * wedgeMinor y ![0, 1, 2]) := by
  have v₁ : (![1, 1, 1] - Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℕ) = ![0, 2, 1] := by decide
  have v₂ : (![1, 1, 1] - Pi.single 1 1 + Pi.single 2 1 : Fin 3 → ℕ) = ![1, 0, 2] := by decide
  have v₃ : (![1, 1, 1] - Pi.single 2 1 + Pi.single 0 1 : Fin 3 → ℕ) = ![2, 1, 0] := by decide
  have v₄ : (![1, 1, 1] + Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℕ) = ![2, 0, 1] := by decide
  have v₅ : (![1, 1, 1] + Pi.single 1 1 - Pi.single 2 1 : Fin 3 → ℕ) = ![1, 2, 0] := by decide
  have v₆ : (![1, 1, 1] + Pi.single 2 1 - Pi.single 0 1 : Fin 3 → ℕ) = ![0, 1, 2] := by decide
  simp only [vertexXRatio, v₁, v₂, v₃, v₄, v₅, v₆]

/-- `X^v_{1,1,1}` at `m = 3` on explicit frames. -/
theorem vertexXRatio_three (y : Fin 3 → Fin 3 → Fin 3 → ℚ) : vertexXRatio y ![1, 1, 1] =
    (Matrix.of ![y 1 0, y 1 1, y 2 0]).det * (Matrix.of ![y 0 0, y 2 0, y 2 1]).det *
      (Matrix.of ![y 0 0, y 0 1, y 1 0]).det /
    ((Matrix.of ![y 0 0, y 0 1, y 2 0]).det * (Matrix.of ![y 0 0, y 1 0, y 1 1]).det *
      (Matrix.of ![y 1 0, y 2 0, y 2 1]).det) := by
  rw [vertexXRatio_one,
    wedgeMinor_eq y ![0, 2, 1] ![y 1 0, y 1 1, y 2 0] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq y ![1, 0, 2] ![y 0 0, y 2 0, y 2 1] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq y ![2, 1, 0] ![y 0 0, y 0 1, y 1 0] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq y ![2, 0, 1] ![y 0 0, y 0 1, y 2 0] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq y ![1, 2, 0] ![y 0 0, y 1 0, y 1 1] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq y ![0, 1, 2] ![y 1 0, y 2 0, y 2 1] (by decide)
      (by ext r c; fin_cases r <;> rfl)]

/-- `X^e_{1,2}` at `m = 3` on explicit frames. -/
theorem edgeXRatio_three_one_two (x : Fin 4 → Fin 3 → Fin 3 → ℚ) : edgeXRatio x 1 2 =
    (Matrix.of ![x 0 0, x 2 0, x 3 0]).det * (Matrix.of ![x 1 0, x 2 0, x 2 1]).det /
      ((Matrix.of ![x 2 0, x 2 1, x 3 0]).det * (Matrix.of ![x 0 0, x 1 0, x 2 0]).det) := by
  rw [show edgeXRatio x 1 2 = wedgeMinor x ![1, 0, 1, 1] * wedgeMinor x ![0, 1, 2, 0] /
      (wedgeMinor x ![0, 0, 2, 1] * wedgeMinor x ![1, 1, 1, 0]) from rfl,
    wedgeMinor_eq x ![1, 0, 1, 1] ![x 0 0, x 2 0, x 3 0] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq x ![0, 1, 2, 0] ![x 1 0, x 2 0, x 2 1] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq x ![0, 0, 2, 1] ![x 2 0, x 2 1, x 3 0] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq x ![1, 1, 1, 0] ![x 0 0, x 1 0, x 2 0] (by decide)
      (by ext r c; fin_cases r <;> rfl)]

/-- `X^e_{2,1}` at `m = 3` on explicit frames. -/
theorem edgeXRatio_three_two_one (x : Fin 4 → Fin 3 → Fin 3 → ℚ) : edgeXRatio x 2 1 =
    (Matrix.of ![x 0 0, x 0 1, x 3 0]).det * (Matrix.of ![x 0 0, x 1 0, x 2 0]).det /
      ((Matrix.of ![x 0 0, x 2 0, x 3 0]).det * (Matrix.of ![x 0 0, x 0 1, x 1 0]).det) := by
  rw [show edgeXRatio x 2 1 = wedgeMinor x ![2, 0, 0, 1] * wedgeMinor x ![1, 1, 1, 0] /
      (wedgeMinor x ![1, 0, 1, 1] * wedgeMinor x ![2, 1, 0, 0]) from rfl,
    wedgeMinor_eq x ![2, 0, 0, 1] ![x 0 0, x 0 1, x 3 0] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq x ![1, 1, 1, 0] ![x 0 0, x 1 0, x 2 0] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq x ![1, 0, 1, 1] ![x 0 0, x 2 0, x 3 0] (by decide)
      (by ext r c; fin_cases r <;> rfl),
    wedgeMinor_eq x ![2, 1, 0, 0] ![x 0 0, x 0 1, x 1 0] (by decide)
      (by ext r c; fin_cases r <;> rfl)]

section read3
variable {n : ℕ} (X : theta.indexSetJ (n + 1) → ℚˣ) {hrect hcube hc hb}
  {L : theta.FramedModuli (ProjGenLinGroup (Fin (n + 1)) ℚ) (Bq n)}

/-- The vertex ratio of the flags at `v` of any chart value is read on words `Q` for the flags of
the chart. -/
theorem vertexX_chart (hL : theta.IsXChartValue X L) (v : theta.Vertex)
    (Q : Fin 3 → GeneralLinearGroup (Fin (n + 1)) ℚ)
    (hQ : ∀ i, (tChart X hrect hcube hc hb).flag (v, i - 1) =
      ((ProjGenLinGroup.mk (Q i) : ProjGenLinGroup (Fin (n + 1)) ℚ) :
        ProjGenLinGroup (Fin (n + 1)) ℚ ⧸ Bq n)) :
    vertexXRatio (fun i => fr ((Quotient.out L).flag (v, i - 1))) ![1, 1, 1] =
      vertexXRatio (fun i => cols (Q i)) ![1, 1, 1] := by
  obtain rfl := isXChartValue_functional hL (isXChartValue_tChart X hrect hcube hc hb)
  obtain ⟨φ, hφ⟩ := MulAction.mem_orbit_iff.1 (Quotient.exact' (Quotient.out_eq'
    (Quotient.mk'' (tChart X hrect hcube hc hb) :
      theta.FramedModuli (ProjGenLinGroup (Fin (n + 1)) ℚ) (Bq n))))
  rw [← hφ]
  simp only [FlaggedLocalSystem.smul_flag, hQ]
  exact vertexXRatio_congr _ _ ((Matrix.isUnit_iff_isUnit_det _).1
    (Quotient.out (φ v)).isUnit).ne_zero Q (fun i => fr_smul_mk _ _)

end read3

/-- The words in `GL₃(ℚ)` of the flags at the corners `(v, i - 1)` of the chart value on theta,
`m = 3` (`x` the vertex coordinate at `v`). -/
def vertGL (x : ℚˣ) : Fin 3 → GeneralLinearGroup (Fin 3) ℚ :=
  ![s3, (n3 x * s3)⁻¹ * s3, (n3 x * (s3 * (n3 x * s3)))⁻¹ * s3]

theorem flag_thetaChart3 (X : theta.indexSetJ (2 + 1) → ℚˣ) (v : theta.Vertex) (i : Fin 3) :
    (tChart X (rect_three X) (cube_three X) (conjC_three X) (conjB_three X)).flag (v, i - 1) =
      ((ProjGenLinGroup.mk (vertGL (xv X v) i) : ProjGenLinGroup (Fin 3) ℚ) :
        ProjGenLinGroup (Fin 3) ℚ ⧸ Bq 2) := by
  have c10 : ∀ v, cM X v 1 0 (by decide) = ProjGenLinGroup.mk (n3 (xv X v)) :=
    fun v => cM_three X v 1 0 _ (by decide)
  have c21 : ∀ v, cM X v 2 1 (by decide) = ProjGenLinGroup.mk (n3 (xv X v)) :=
    fun v => cM_three X v 2 1 _ (by decide)
  fin_cases i
  · show ((tHex X v 0 1)⁻¹ * sP 2) • o 2 = _
    simp [vertGL, hex_01, sP_three, MulAction.Quotient.smul_coe, smul_eq_mul]
  · show ((tHex X v 1 2)⁻¹ * sP 2) • o 2 = _
    simp [vertGL, hex_12, c10, sP_three, map_mul, map_inv, MulAction.Quotient.smul_coe,
      smul_eq_mul]
  · show ((tHex X v 2 0)⁻¹ * sP 2) • o 2 = _
    simp [vertGL, hex_20, c10, c21, sP_three, map_mul, map_inv, MulAction.Quotient.smul_coe,
      smul_eq_mul]

/-- The vertex ratio of the three flags of the chart value at `v` is the vertex coordinate. -/
theorem vertexXRatio_vertGL (x : ℚˣ) :
    vertexXRatio (fun i => cols (vertGL x i)) ![1, 1, 1] = x := by
  have hx := x.ne_zero
  rw [vertexXRatio_three]
  simp [vertGL, cols, s3, n3, Units.val_mul, Units.inv_mk, _root_.mul_inv_rev, mul_fin_three,
    det_fin_three]
  field_simp
  ring

/-- The words in `GL₃(ℚ)` of the four flags of `Q_E` for the side `k` of the chart value on theta,
`m = 3` (`x`, `y` the vertex coordinates at the two ends, `p`, `q` the edge coordinates `x₀`, `x₁`
of `M(b)` leaving `(v, (k, k + 1))`). -/
def quadGL3 (k : Fin 3) (x y p q : ℚˣ) : Fin 4 → GeneralLinearGroup (Fin 3) ℚ :=
  (![![(n3 x * s3)⁻¹ * s3, (n3 x * (s3 * (n3 x * s3)))⁻¹ * s3, s3,
      s3⁻¹ * d3 q p * (n3 y * (s3 * (n3 y * s3)))⁻¹ * s3],
    ![(n3 x * (s3 * (n3 x * s3)))⁻¹ * s3, s3, (n3 x * s3)⁻¹ * s3,
      (s3 * (n3 x * s3))⁻¹ * d3 q p * (n3 y * (s3 * (n3 y * s3))) * (n3 y * s3)⁻¹ * s3],
    ![s3, (n3 x * s3)⁻¹ * s3, (n3 x * (s3 * (n3 x * s3)))⁻¹ * s3,
      (s3 * (n3 x * (s3 * (n3 x * s3))))⁻¹ * d3 q p * (n3 y * s3) * s3]] :
    Fin 3 → Fin 4 → GeneralLinearGroup (Fin 3) ℚ) k

theorem cM_three_one_zero (X : theta.indexSetJ (2 + 1) → ℚˣ) (v : theta.Vertex) :
    cM X v 1 0 (by decide) = ProjGenLinGroup.mk (n3 (xv X v)) :=
  cM_three X v 1 0 _ (by decide)

theorem cM_three_two_one (X : theta.indexSetJ (2 + 1) → ℚˣ) (v : theta.Vertex) :
    cM X v 2 1 (by decide) = ProjGenLinGroup.mk (n3 (xv X v)) :=
  cM_three X v 2 1 _ (by decide)

/-- The four flags of `Q_E` of the chart value for the side `k = 0`, `m = 3`. -/
theorem quadFlags_thetaChart3_zero (X : theta.indexSetJ (2 + 1) → ℚˣ) (v : theta.Vertex)
    (i : Fin 4) :
    (tChart X (rect_three X) (cube_three X) (conjC_three X) (conjB_three X)).quadFlags (v, 0) i =
      ((ProjGenLinGroup.mk (quadGL3 0 (xv X v) (xv X (theta.pair (v, 0)).1) (eA X v 0) (eB X v 0)
        i) : ProjGenLinGroup (Fin 3) ℚ) : ProjGenLinGroup (Fin 3) ℚ ⧸ Bq 2) := by
  have hp : ∀ h : theta.Vertex × Fin 3, (theta.pair h).2 = -h.2 := fun _ => rfl
  have a0 : eA X (theta.pair (v, 0)).1 0 = eB X v 0 := by
    have := (eA_pair X (v, 0)).1; simp only [hp, neg_zero] at this; exact this
  have b0 : eB X (theta.pair (v, 0)).1 0 = eA X v 0 := by
    have := (eA_pair X (v, 0)).2; simp only [hp, neg_zero] at this; exact this
  have pp : (theta.pair (theta.pair (v, 0))).1 = v := by rw [theta.pair_involutive]
  rw [quadFlags_tChart]
  fin_cases i <;>
    simp only [Nat.reduceAdd, Nat.succ_eq_add_one, Fin.isValue, zero_add, hex_01, hex_10, hex_12,
      hex_20, cM_three_one_zero, cM_three_two_one, sP_three, _root_.mul_inv_rev, mul_assoc,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, inv_one, one_mul, tT, pp, hp, neg_zero,
      bM_three, a0, b0, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val, cons_val_zero,
      cons_val_one, cons_val', cons_val_fin_one, quadGL3, mul_inv_cancel_left, mul_inv_cancel,
      map_mul, map_inv]

/-- The four flags of `Q_E` of the chart value for the side `k = 1`, `m = 3`. -/
theorem quadFlags_thetaChart3_one (X : theta.indexSetJ (2 + 1) → ℚˣ) (v : theta.Vertex)
    (i : Fin 4) :
    (tChart X (rect_three X) (cube_three X) (conjC_three X) (conjB_three X)).quadFlags (v, 1) i =
      ((ProjGenLinGroup.mk (quadGL3 1 (xv X v) (xv X (theta.pair (v, 1)).1) (eA X v 1) (eB X v 1)
        i) : ProjGenLinGroup (Fin 3) ℚ) : ProjGenLinGroup (Fin 3) ℚ ⧸ Bq 2) := by
  have hp : ∀ h : theta.Vertex × Fin 3, (theta.pair h).2 = -h.2 := fun _ => rfl
  have hn1 : (-1 : Fin 3) = 2 := by decide
  have hn2 : (-2 : Fin 3) = 1 := by decide
  have a1 : eA X (theta.pair (v, 1)).1 2 = eB X v 1 := by
    have := (eA_pair X (v, 1)).1; simp only [hp, hn1] at this; exact this
  have b1 : eB X (theta.pair (v, 1)).1 2 = eA X v 1 := by
    have := (eA_pair X (v, 1)).2; simp only [hp, hn1] at this; exact this
  have pp : (theta.pair (theta.pair (v, 1))).1 = v := by rw [theta.pair_involutive]
  rw [quadFlags_tChart]
  fin_cases i <;>
    simp only [Nat.reduceAdd, Nat.succ_eq_add_one, Fin.isValue, Fin.reduceAdd, hex_01, hex_12,
      hex_20, hex_21, cM_three_one_zero, cM_three_two_one, sP_three, _root_.mul_inv_rev, mul_assoc,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, inv_one, one_mul, tT, pp, hp, hn1, hn2,
      bM_three, a1, b1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val, cons_val_zero,
      cons_val_one, cons_val', cons_val_fin_one, quadGL3, mul_inv_cancel_left, mul_inv_cancel,
      map_mul, map_inv]

/-- The four flags of `Q_E` of the chart value for the side `k = 2`, `m = 3`. -/
theorem quadFlags_thetaChart3_two (X : theta.indexSetJ (2 + 1) → ℚˣ) (v : theta.Vertex)
    (i : Fin 4) :
    (tChart X (rect_three X) (cube_three X) (conjC_three X) (conjB_three X)).quadFlags (v, 2) i =
      ((ProjGenLinGroup.mk (quadGL3 2 (xv X v) (xv X (theta.pair (v, 2)).1) (eA X v 2) (eB X v 2)
        i) : ProjGenLinGroup (Fin 3) ℚ) : ProjGenLinGroup (Fin 3) ℚ ⧸ Bq 2) := by
  have hp : ∀ h : theta.Vertex × Fin 3, (theta.pair h).2 = -h.2 := fun _ => rfl
  have hn1 : (-1 : Fin 3) = 2 := by decide
  have hn2 : (-2 : Fin 3) = 1 := by decide
  have a2 : eA X (theta.pair (v, 2)).1 1 = eB X v 2 := by
    have := (eA_pair X (v, 2)).1; simp only [hp, hn2] at this; exact this
  have b2 : eB X (theta.pair (v, 2)).1 1 = eA X v 2 := by
    have := (eA_pair X (v, 2)).2; simp only [hp, hn2] at this; exact this
  have pp : (theta.pair (theta.pair (v, 2))).1 = v := by rw [theta.pair_involutive]
  rw [quadFlags_tChart]
  fin_cases i <;>
    simp only [Nat.reduceAdd, Nat.succ_eq_add_one, Fin.isValue, Fin.reduceAdd, hex_01, hex_02,
      hex_12, hex_20, cM_three_one_zero, cM_three_two_one, sP_three, _root_.mul_inv_rev, mul_assoc,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, inv_one, one_mul, tT, pp, hp, hn1, hn2,
      bM_three, a2, b2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val, cons_val_zero,
      cons_val_one, cons_val', cons_val_fin_one, quadGL3, mul_inv_cancel_left, mul_inv_cancel,
      map_mul, map_inv]

/-- The four flags of `Q_E` of the chart value for every side `k`, `m = 3`, from the three sides. -/
theorem quadFlags_thetaChart3 (X : theta.indexSetJ (2 + 1) → ℚˣ) (v : theta.Vertex) (k : Fin 3)
    (i : Fin 4) :
    (tChart X (rect_three X) (cube_three X) (conjC_three X) (conjB_three X)).quadFlags (v, k) i =
      ((ProjGenLinGroup.mk (quadGL3 k (xv X v) (xv X (theta.pair (v, k)).1) (eA X v k) (eB X v k)
        i) : ProjGenLinGroup (Fin 3) ℚ) : ProjGenLinGroup (Fin 3) ℚ ⧸ Bq 2) := by
  fin_cases k
  exacts [quadFlags_thetaChart3_zero X v i, quadFlags_thetaChart3_one X v i,
    quadFlags_thetaChart3_two X v i]

/-- The edge ratio `X^e_{1,2}` of the four flags of `Q_E` of the chart value is `x₀`. -/
theorem edgeXRatio_quadGL3_one_two (k : Fin 3) (x y p q : ℚˣ) :
    edgeXRatio (fun i => cols (quadGL3 k x y p q i)) 1 2 = p := by
  have hx := x.ne_zero; have hy := y.ne_zero; have hp := p.ne_zero; have hq := q.ne_zero
  rw [edgeXRatio_three_one_two]
  fin_cases k <;>
    simp [quadGL3, cols, s3, n3, d3, Units.val_mul, Units.inv_mk, _root_.mul_inv_rev,
      det_fin_three] <;> (field_simp; try ring_nf) <;> (try field_simp) <;> try ring

/-- The edge ratio `X^e_{2,1}` of the four flags of `Q_E` of the chart value is `x₁`. -/
theorem edgeXRatio_quadGL3_two_one (k : Fin 3) (x y p q : ℚˣ) :
    edgeXRatio (fun i => cols (quadGL3 k x y p q i)) 2 1 = q := by
  have hx := x.ne_zero; have hy := y.ne_zero; have hp := p.ne_zero; have hq := q.ne_zero
  rw [edgeXRatio_three_two_one]
  fin_cases k <;>
    simp [quadGL3, cols, s3, n3, d3, Units.val_mul, Units.inv_mk, _root_.mul_inv_rev,
      det_fin_three] <;> (field_simp; try ring_nf) <;> (try field_simp) <;> try ring

/-- Every inner point of the `3`-triangulation is `(1, 1, 1)` or an edge point `2 e_k + e_{k+1}` or
`e_k + 2 e_{k+1}` of one side `k`. -/
theorem innerTriples_three (t : Fin 3 → ℕ) (ht : t ∈ innerTriples (2 + 1)) :
    t = ![1, 1, 1] ∨ ∃ k : Fin 3, t = Pi.single (k + 1) 1 + Pi.single k 2 ∨
      t = Pi.single (k + 1) 2 + Pi.single k 1 := by
  revert t
  decide

/-- Theorem 9.2 b on the theta graph, `m = 3`, every `X`: the `X`-coordinates of a chart value of
`X` (the vertex coordinate `X^v_{1,1,1}` at each vertex, the edge coordinates `X^e_{1,2}`,
`X^e_{2,1}` on each edge) are `X`. -/
theorem xCoordinate_theta_three (X : theta.indexSetJ (2 + 1) → ℚˣ)
    (L : theta.FramedModuli (ProjGenLinGroup (Fin (2 + 1)) ℚ)
      ((borelUpper (2 + 1) ℚ).map ProjGenLinGroup.mk))
    (hL : theta.IsXChartValue X L) (j : theta.indexSetJ (2 + 1)) :
    theta.xCoordinate L j = X j := by
  obtain ⟨⟨v, t, ht⟩, hp⟩ : ∃ p, Quot.out j.1 = p := ⟨_, rfl⟩
  have hj1 : Quot.mk _ (v, ⟨_, ht⟩) = j.1 := hp ▸ Quot.out_eq j.1
  have hX : theta.coordAt X v t = X j := by
    unfold coordAt
    rw [dif_pos ht, dif_pos (hj1 ▸ j.2)]
    exact congrArg X (Subtype.ext hj1)
  rw [← hX]
  unfold TrivalentRibbonGraph.xCoordinate
  simp only [hp]
  rcases innerTriples_three t ht with rfl | ⟨k, rfl | rfl⟩
  · rw [dif_neg (by decide)]
    exact (vertexX_chart X hL v _ (flag_thetaChart3 X v)).trans (vertexXRatio_vertGL _)
  · have hk2 : ∀ k k' : Fin 3, (Pi.single (k + 1) 1 + Pi.single k 2 : Fin 3 → ℕ) (k' + 2) = 0 ↔
        k' = k := by decide
    have w : ∀ k : Fin 3, (Pi.single (k + 1) 1 + Pi.single k 2 : Fin 3 → ℕ) (k + 1) = 1 ∧
        (Pi.single (k + 1) 1 + Pi.single k 2 : Fin 3 → ℕ) k = 2 := by decide
    rw [dif_pos ⟨k, (hk2 k k).2 rfl⟩]
    generalize_proofs _ hz
    rw [(hk2 _ _).1 hz.choose_spec, (w k).1, (w k).2,
      edgeX_chart X hL v k _ (quadFlags_thetaChart3 X v k), edgeXRatio_quadGL3_one_two]
    rfl
  · have hk2 : ∀ k k' : Fin 3, (Pi.single (k + 1) 2 + Pi.single k 1 : Fin 3 → ℕ) (k' + 2) = 0 ↔
        k' = k := by decide
    have w : ∀ k : Fin 3, (Pi.single (k + 1) 2 + Pi.single k 1 : Fin 3 → ℕ) (k + 1) = 2 ∧
        (Pi.single (k + 1) 2 + Pi.single k 1 : Fin 3 → ℕ) k = 1 := by decide
    rw [dif_pos ⟨k, (hk2 k k).2 rfl⟩]
    generalize_proofs _ hz
    rw [(hk2 _ _).1 hz.choose_spec, (w k).1, (w k).2,
      edgeX_chart X hL v k _ (quadFlags_thetaChart3 X v k), edgeXRatio_quadGL3_two_one]
    rfl

end HigherTeichmuller.SnakeSanity

namespace HigherTeichmuller.SnakeSanity

/-- The grey triangle `t = (1, 0, 1)` of the `3`-triangulation (`1 + 0 + 1 + 1 = 3`). -/
def greyT₃ : GreyTriangle 3 := ⟨![1, 0, 1], by decide⟩
/-- The white triangle `t = (2, 1, 1)` of the `3`-triangulation (sum `4`, no entry zero). -/
def whiteT₃ : WhiteTriangle 3 := ⟨![2, 1, 1], by decide, by decide⟩
/-- `u₀ = (1, 0, 0)` in `ℚ³`. -/
def u₀ : Fin 3 → ℚ := ![1, 0, 0]
/-- `u₁ = (0, 1, 0)` in `ℚ³`. -/
def u₁ : Fin 3 → ℚ := ![0, 1, 0]
/-- `u₂ = (0, 0, 1)` in `ℚ³`. -/
def u₂ : Fin 3 → ℚ := ![0, 0, 1]
/-- Three flags of `ℚ³` on frames (`m = 3`): `A` on `(u₀, u₁, u₂)`, `B` on `(u₂, u₁, u₀)`, `C` on
`(u₀ + u₁ + u₂, u₀, u₁)`. -/
def flags₃ : Fin 3 → Fin 3 → Fin 3 → ℚ :=
  ![![u₀, u₁, u₂], ![u₂, u₁, u₀], ![u₀ + u₁ + u₂, u₀, u₁]]
/-- The snake from `B` going towards `A` for `m = 2`. -/
def sBA : Snake 1 where
  corner := 1
  vertex := ![Pi.single 1 1, Pi.single 0 1]
  turn := ![0]
  vertex_zero := rfl
  turn_ne := by decide
  vertex_succ := by decide

/-- Projective bases of `ℚ²`: scaling both vectors of the standard basis by `3` keeps the class,
scaling the second vector alone by `3` changes it. So the type is the quotient of bases by one
common nonzero scalar: bases themselves (no quotient) fail the first part, a quotient that
identifies everything (a single point) fails the second.
Catalogue: qt-def-projective-basis. -/
theorem projectiveBasis_unitsSMul_three :
    (Quotient.mk'' (b₀.unitsSMul ![three, three]) :
        Module.ProjectiveBasis (Fin 2) ℚ (Fin 2 → ℚ)) = Quotient.mk'' b₀ ∧
      (Quotient.mk'' (b₀.unitsSMul ![1, three]) :
        Module.ProjectiveBasis (Fin 2) ℚ (Fin 2 → ℚ)) ≠ Quotient.mk'' b₀ := by
  refine ⟨Quotient.sound' ⟨three, Module.Basis.eq_of_apply_eq fun i => ?_⟩, fun h => ?_⟩
  · fin_cases i <;> funext k <;> fin_cases k <;>
      simp [Module.Basis.smul_apply, Units.smul_def, Module.Basis.unitsSMul_apply]
  · obtain ⟨u, hu⟩ := Quotient.exact' h
    have h0 := congrArg (fun c : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) => c 0 0) hu
    have h1 := congrArg (fun c : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) => c 1 1) hu
    simp [Module.Basis.smul_apply, Units.smul_def, Module.Basis.unitsSMul_apply, three] at h0 h1
    rw [h0] at h1
    norm_num at h1

/-- The grey triangles of the `2`-triangulation are exactly the three corner ones,
`t = (1, 0, 0), (0, 1, 0), (0, 0, 1)` (`∑ t = 1`): three points, so neither an empty nor a
one-point type, and `t = 0` is not among them (a bound `∑ t + 1 ≤ n` would let it in).
Catalogue: qt-def-snake-in-the-m-1-triangulation-of-a-triangle-with-flags-a-b. -/
theorem range_greyTriangle_two :
    Set.range (fun t : GreyTriangle 2 => t.1) = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by
  ext f
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, rfl⟩
    show t = ![1, 0, 0] ∨ t = ![0, 1, 0] ∨ t = ![0, 0, 1]
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℕ, t = ![a, b, c] :=
      ⟨t 0, t 1, t 2, by funext k; fin_cases k <;> rfl⟩
    simp [Fin.sum_univ_three] at ht
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
        (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
    all_goals decide
  · rintro (rfl | rfl | rfl)
    all_goals exact ⟨⟨_, by decide⟩, rfl⟩

/-- The grey triangle `t = (1, 0, 1)` of the `3`-triangulation has vertex `t + e₁ = (1, 1, 1)` at
flag `B` and `t + e₂ = (1, 0, 2)` at flag `C`: one unit added at the flag's entry. A
reading `t − eᵢ`, `t` itself or `0` gives other values.
Catalogue: qt-def-snake-in-the-m-1-triangulation-of-a-triangle-with-flags-a-b. -/
theorem greyTriangle_vertex_three :
    greyT₃.vertex 1 = ![1, 1, 1] ∧ greyT₃.vertex 2 = ![1, 0, 2] := by
  decide

/-- The white triangles of the `3`-triangulation are exactly `(2, 1, 1), (1, 2, 1), (1, 1, 2)`
(`∑ t = 4`, no entry zero): three points, and `(4, 0, 0)` is not among them (dropping the
nonzero condition would let it in).
Catalogue: qt-def-snake-in-the-m-1-triangulation-of-a-triangle-with-flags-a-b. -/
theorem range_whiteTriangle_three :
    Set.range (fun t : WhiteTriangle 3 => t.1) = {![2, 1, 1], ![1, 2, 1], ![1, 1, 2]} := by
  ext f
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, hs, hz⟩, rfl⟩
    show t = ![2, 1, 1] ∨ t = ![1, 2, 1] ∨ t = ![1, 1, 2]
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℕ, t = ![a, b, c] :=
      ⟨t 0, t 1, t 2, by funext k; fin_cases k <;> rfl⟩
    have ha := hz 0
    have hb := hz 1
    have hc := hz 2
    simp [Fin.sum_univ_three] at hs ha hb hc
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
        (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) := by omega
    all_goals decide
  · rintro (rfl | rfl | rfl)
    all_goals exact ⟨⟨_, by decide, by decide⟩, rfl⟩

/-- The white triangle `t = (2, 1, 1)` of the `3`-triangulation has vertex `t − e₀ = (1, 1, 1)`
opposite flag `A`'s side and `t − e₁ = (2, 0, 1)`: one unit taken off the flag's entry.
A reading `t + eᵢ`, `t` itself or `0` gives other values.
Catalogue: qt-def-snake-in-the-m-1-triangulation-of-a-triangle-with-flags-a-b. -/
theorem whiteTriangle_vertex_three :
    whiteT₃.vertex 0 = ![1, 1, 1] ∧ whiteT₃.vertex 1 = ![2, 0, 1] := by
  decide

/-- For the flags `flags₃` of `ℚ³` (`m = 3`) the line at the vertex `(1, 1, 0)` is
`A¹ ∩ B¹ ∩ C⁰ = ⟨u₀, u₁⟩ ∩ ⟨u₂, u₁⟩ ∩ ℚ³ = ⟨u₁⟩`: each `F^b` is the span of
the first `m − b` frame vectors. The zero or the whole space fails, and so does the reading
`F^b` = first `b` vectors (it gives `⟨u₀⟩ ∩ ⟨u₂⟩ = 0`).
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem snakeLine_one_one_zero : snakeLine ℚ flags₃ ![1, 1, 0] = Submodule.span ℚ {u₁} := by
  unfold snakeLine
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_iInf] at hv
    have hA : v 2 = 0 := by
      have hle : Submodule.span ℚ (flags₃ 0 '' {j | (j : ℕ) + (![1, 1, 0] : Fin 3 → ℕ) 0 ≤ 2}) ≤
          LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        fin_cases j
        · simp [flags₃, u₀]
        · simp [flags₃, u₁]
        · simp at hj
      simpa using hle (hv 0)
    have hB : v 0 = 0 := by
      have hle : Submodule.span ℚ (flags₃ 1 '' {j | (j : ℕ) + (![1, 1, 0] : Fin 3 → ℕ) 1 ≤ 2}) ≤
          LinearMap.ker (LinearMap.proj 0 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        fin_cases j
        · simp [flags₃, u₂]
        · simp [flags₃, u₁]
        · simp at hj
      simpa using hle (hv 1)
    rw [Submodule.mem_span_singleton]
    refine ⟨v 1, funext fun k => ?_⟩
    fin_cases k <;> simp [u₁, hA, hB]
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_iInf]
    intro i
    fin_cases i
    · exact Submodule.subset_span ⟨1, by simp, rfl⟩
    · exact Submodule.subset_span ⟨1, by simp, rfl⟩
    · exact Submodule.subset_span ⟨2, by simp, rfl⟩

/-- For the flags `A = ⟨e₀⟩`, `B = ⟨e₁⟩`, `C = ⟨e₀ + e₁⟩` of `ℚ²` (`m = 2`, `t = 0`), the side
`e₁ → e₀` (from flag `B` to flag `A`) follows the counterclockwise orientation (`0 = 1 + 2` in
`Fin 3`), so from `v = e₁` the second vector `w ∈ A` has `v − w ∈ C`: `w = −e₀`. The
opposite sign gives `e₀`, a fallback gives `0`.
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem greySideFrame_BA : greySideFrame ℚ 0 flagsABC 1 0 e₁ = ![e₁, -e₀] := by
  funext k
  fin_cases k
  · rfl
  · show greySideFrame ℚ 0 flagsABC 1 0 e₁ 1 = -e₀
    unfold greySideFrame
    dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hv : (0 : Fin 3 → ℕ) + Pi.single (0 : Fin 3) 1 = ![1, 0, 0] := by decide
    have hu : (0 : Fin 3 → ℕ) + Pi.single (-((1 : Fin 3) + 0)) 1 = ![0, 0, 1] := by decide
    have hσ : (0 : Fin 3) = 1 + 2 := by decide
    refine (dif_pos ?c).trans ?_
    · refine ⟨-e₀, ?_, ?_⟩
      · rw [hv, snakeLine_A]; exact neg_mem (Submodule.mem_span_singleton_self _)
      · rw [hu, if_pos hσ, neg_one_smul, neg_neg, snakeLine_C, add_comm]
        exact Submodule.mem_span_singleton_self _
    generalize_proofs _ hp
    obtain ⟨h1, h2⟩ := hp.choose_spec
    generalize hp.choose = w at h1 h2 ⊢
    rw [hv, snakeLine_A] at h1
    rw [hu, if_pos hσ, neg_one_smul, snakeLine_C] at h2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
    have h0 := congrFun hd 0
    have h1 := congrFun hd 1
    simp [e₀, e₁] at h0 h1
    funext t
    fin_cases t
    · simp [e₀]; linarith
    · simp [e₀]

/-- Outside its range the side frame is the fallback `0`: for `i = j` there is no side (the
⸢third vertex⸣ is the same corner `e₀`), so for `v = e₁` no `w ∈ A` has `e₁ + w ∈ A`, and the
second vector is `0`, said outright.
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem greySideFrame_same_side : greySideFrame ℚ 0 flagsABC 0 0 e₁ = ![e₁, 0] := by
  funext k
  fin_cases k
  · rfl
  · show greySideFrame ℚ 0 flagsABC 0 0 e₁ 1 = 0
    unfold greySideFrame
    dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hv : (0 : Fin 3 → ℕ) + Pi.single (0 : Fin 3) 1 = ![1, 0, 0] := by decide
    have hu : (0 : Fin 3 → ℕ) + Pi.single (-((0 : Fin 3) + 0)) 1 = ![1, 0, 0] := by decide
    refine dif_neg ?_
    rintro ⟨w, h1, h2⟩
    rw [hv, snakeLine_A] at h1
    rw [hu, snakeLine_A] at h2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
    have h := congrFun hd 1
    simp [e₀, e₁] at h

/-- The snake from `B` towards `A` (`m = 2`) with the flags `A = ⟨e₀⟩`, `B = ⟨e₁⟩`,
`C = ⟨e₀ + e₁⟩`, from `v₁ = e₁`, has the vectors `(e₁, −e₀)`: its one step is the side `B → A` of
the grey triangle `0`, counterclockwise, so `v₁ − v₂ ∈ C`. A frame that walks the side
backwards gives `(e₁, −e₁)`, the clockwise sign `(e₁, e₀)`.
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem frame_BA : sBA.frame ℚ flagsABC e₁ = ![e₁, -e₀] := by
  funext i
  fin_cases i
  · rfl
  · show sBA.frame ℚ flagsABC e₁ (Fin.succ 0) = -e₀
    show greySideFrame ℚ (sBA.vertex (Fin.castSucc 0) - Pi.single sBA.corner 1) flagsABC
      sBA.corner (sBA.turn 0) e₁ 1 = -e₀
    have e : sBA.vertex (Fin.castSucc 0) - Pi.single sBA.corner 1 = 0 := by decide
    rw [e]
    exact congrFun greySideFrame_BA 1

end HigherTeichmuller.SnakeSanity
