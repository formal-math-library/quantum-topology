import Canon.Topology.Knot.FiniteType.ChordDiagram.Tree


noncomputable section

namespace JacobiDiagram

namespace TreeFurtherChecks

open HalfEdge

variable {X : TangleSkeleton} {Y : Type*} [DecidableEq Y]

theorem caterpillar_pair_inner_slots {n : ℕ} (f : Fin (n + 2) → Y) (v : ℕ) (hv : v < n) :
    (caterpillar (X := X) f).pair (.inner v 0) =
        (if v = 0 then .leg (f ⟨0, by omega⟩) 0 else .inner (v - 1) 2) ∧
      (caterpillar (X := X) f).pair (.inner v 1) = .leg (f ⟨v + 1, by omega⟩) (v + 1) ∧
      (caterpillar (X := X) f).pair (.inner v 2) =
        (if v + 1 = n then .leg (f ⟨n + 1, by omega⟩) (n + 1) else .inner (v + 1) 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [caterpillar, caterpillarPair, hv]

theorem basisT_pair_inner_slots {k : ℕ} (τ : Equiv.Perm (Fin k)) (v : ℕ) (hv : v < k) :
    (basisT τ).pair (.inner v 0) = (if v = 0 then .leg 0 0 else .inner (v - 1) 2) ∧
      (basisT τ).pair (.inner v 1) = .leg (τ ⟨v, hv⟩).succ.castSucc (v + 1) ∧
      (basisT τ).pair (.inner v 2) =
        (if v + 1 = k then .leg (Fin.last (k + 1)) (k + 1) else .inner (v + 1) 0) := by
  obtain ⟨h0, h1, h2⟩ := caterpillar_pair_inner_slots (X := .twist 0) (treeLabels τ) v hv
  refine ⟨?_, ?_, ?_⟩
  · rw [basisT, h0]
    split_ifs <;> simp [treeLabels]
  · rw [basisT, h1]
    simp [treeLabels, show v ≠ k by omega]
  · rw [basisT, h2]
    split_ifs <;> simp [treeLabels, Fin.last]

def legLabel : HalfEdge X Y → Option Y
  | .leg y _ => some y
  | _ => none

def legCount (D : JacobiDiagram X Y) (y : Y) : ℕ :=
  (D.ends.filter fun e => legLabel e = some y).card

theorem legCount_relabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hl : ∀ e, legLabel (σ e) = legLabel e) :
    legCount D' = legCount D := by
  have hmem : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
  have hends : D'.ends = D.ends.map σ.toEmbedding := Finset.ext fun e => by
    rw [Finset.mem_map_equiv, ← hmem, Equiv.apply_symm_apply]
  funext y
  simp only [legCount, hends, Finset.filter_map, Finset.card_map, Function.comp_def,
    Equiv.coe_toEmbedding, hl]

omit [DecidableEq Y] in
theorem legLabel_swap {inst : DecidableEq (HalfEdge X Y)} {a b : HalfEdge X Y}
    (h : legLabel a = legLabel b) (e : HalfEdge X Y) :
    legLabel (Equiv.swap a b e) = legLabel e := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    exact h.symm
  · subst h2
    exact h
  · rfl

omit [DecidableEq Y] in
theorem eq_of_mem_support_single {R : Type*} [CommRing R] {D E : JacobiDiagram X Y} {a : R}
    (h : E ∈ (Finsupp.single D a).support) : E = D :=
  Finset.mem_singleton.1 (Finsupp.support_single_subset h)

theorem relator_legCount {R : Type*} [CommRing R] {r : JacobiDiagram (.twist 0) Y →₀ R}
    (hr : Relator R true r) : ∃ c : Y → ℕ, ∀ D ∈ r.support, legCount D = c := by
  classical
  cases hr with
  | @iso D D' h =>
    obtain ⟨σ, hσ, hv, hl, φ, hf, -, -⟩ := h
    have key : ∀ e, legLabel (σ e) = legLabel e := by
      rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
      · obtain ⟨w, r, hw⟩ := hv v
        rw [hw]
        rfl
      · obtain ⟨m, hm⟩ := hl y n
        rw [hm]
        rfl
      · rw [hf]
        rfl
    have hc := legCount_relabel hσ key
    refine ⟨legCount D, fun E hE => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_sub hE) with h | h
    · rw [eq_of_mem_support_single h]
    · rw [eq_of_mem_support_single h, hc]
  | @as D D' _ h =>
    obtain ⟨v, -, hσ⟩ := h
    have hc := legCount_relabel hσ (legLabel_swap rfl)
    refine ⟨legCount D, fun E hE => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hE) with h | h
    · rw [eq_of_mem_support_single h]
    · rw [eq_of_mem_support_single h, hc]
  | @ihx D₁ D₂ D₃ _ h =>
    obtain ⟨u, w, -, -, h12, h23⟩ := h
    have hc12 := legCount_relabel h12 fun e => by
      rw [Equiv.Perm.mul_apply,
        legLabel_swap (a := HalfEdge.inner u 1) (b := HalfEdge.inner u 2) rfl,
        legLabel_swap (a := HalfEdge.inner u 2) (b := HalfEdge.inner w 1) rfl]
    have hc23 := legCount_relabel h23 fun e => by
      rw [Equiv.Perm.mul_apply,
        legLabel_swap (a := HalfEdge.inner u 1) (b := HalfEdge.inner u 2) rfl,
        legLabel_swap (a := HalfEdge.inner u 2) (b := HalfEdge.inner w 1) rfl]
    refine ⟨legCount D₁, fun E hE => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hE) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      · rw [eq_of_mem_support_single h]
      · rw [eq_of_mem_support_single h, hc12]
    · rw [eq_of_mem_support_single h, hc23, hc12]
  | @stu S T U h =>
    obtain ⟨v, j, -⟩ := h
    rcases j with ⟨i, hi⟩ | ⟨i, hi⟩ <;> exact absurd hi (by simp [TangleSkeleton.twist])

theorem isOnPoints_iff_legCount {m : ℕ} (D : JacobiDiagram (.twist 0) (Fin m)) :
    D.IsOnPoints ↔ legCount D = fun _ => 1 := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [legCount, Finset.card_eq_one]
  constructor
  · rintro ⟨n, hn, hu⟩
    refine ⟨.leg i n, Finset.ext fun e => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hl⟩
      rcases e with ⟨v, k⟩ | ⟨y, n'⟩ | ⟨j, t⟩
      · exact absurd hl (by simp [legLabel])
      · have hy : y = i := by simpa [legLabel] using hl
        subst hy
        rw [hu n' he]
      · exact absurd hl (by simp [legLabel])
    · rintro rfl
      exact ⟨hn, rfl⟩
  · rintro ⟨a, ha⟩
    have hmem : ∀ n, HalfEdge.leg i n ∈ D.ends ↔ HalfEdge.leg i n = a := fun n => by
      have := Finset.ext_iff.1 ha (.leg i n)
      rw [Finset.mem_filter, Finset.mem_singleton] at this
      rw [← this]
      exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
    have ha' : a ∈ D.ends.filter fun e => legLabel e = some i := by
      rw [ha]
      exact Finset.mem_singleton_self a
    rw [Finset.mem_filter] at ha'
    rcases a with ⟨v, k⟩ | ⟨y, n₀⟩ | ⟨j, t⟩
    · exact absurd ha'.2 (by simp [legLabel])
    · have hy : y = i := by simpa [legLabel] using ha'.2
      subst hy
      exact ⟨n₀, ha'.1, fun n hn => (HalfEdge.leg.inj ((hmem n).1 hn)).2⟩
    · exact absurd ha'.2 (by simp [legLabel])

def slSubst (R : Type*) [CommRing R] {k : ℕ} (τ : Equiv.Perm (Fin k)) (ℓ : Fin (k + 2)) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
  if ℓ = 0 then Matrix.single 0 1 1 else
    ∑ i : Fin k, if ℓ = (τ i).succ.castSucc then Matrix.single i.succ.castSucc i.succ.succ 1
      else 0

def spineEval (R : Type*) [CommRing R] {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    ℕ → Matrix (Fin (k + 2)) (Fin (k + 2)) R
  | 0 => slSubst R τ 0
  | v + 1 => ⁅spineEval R τ v,
      slSubst R τ ((legLabel ((basisT τ).pair (.inner v 1))).getD 0)⁆

theorem spineEval_eq (R : Type*) [CommRing R] {k : ℕ} (τ : Equiv.Perm (Fin k)) (v : ℕ)
    (hv : v ≤ k) : spineEval R τ v = Matrix.single 0 ⟨v + 1, by omega⟩ 1 := by
  induction v with
  | zero =>
    rw [spineEval, slSubst, if_pos rfl]
    congr 1
  | succ v ih =>
    have hv' : v < k := by omega
    have hl : (legLabel ((basisT τ).pair (.inner v 1))).getD 0 = (τ ⟨v, hv'⟩).succ.castSucc := by
      rw [(basisT_pair_inner_slots τ v hv').2.1]
      rfl
    have hs : slSubst R τ (τ ⟨v, hv'⟩).succ.castSucc =
        Matrix.single ⟨v + 1, by omega⟩ ⟨v + 1 + 1, by omega⟩ 1 := by
      rw [slSubst, if_neg (by simp [Fin.ext_iff]), Finset.sum_eq_single ⟨v, hv'⟩]
      · rw [if_pos rfl]
        rfl
      · intro i _ hi
        rw [if_neg]
        intro h
        exact hi (τ.injective (Fin.succ_injective _ (Fin.castSucc_injective _ h))).symm
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hne : (⟨v + 1 + 1, by omega⟩ : Fin (k + 2)) ≠ 0 := by simp [Fin.ext_iff]
    rw [spineEval, hl, hs, ih (by omega), Ring.lie_def, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne (h := hne), sub_zero, mul_one]

theorem spineEval_last (R : Type*) [CommRing R] {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    spineEval R τ k = Matrix.single 0 (Fin.last (k + 1)) 1 :=
  spineEval_eq R τ k le_rfl

end TreeFurtherChecks

end JacobiDiagram

open JacobiDiagram JacobiDiagram.TreeFurtherChecks

namespace JacobiSpace

namespace TreeFurtherChecks

variable {Y : Type*} [DecidableEq Y]

open Classical in
def legProjectionFree (R : Type*) [CommRing R] (c : Y → ℕ) :
    (JacobiDiagram (.twist 0) Y →₀ R) →ₗ[R] (JacobiDiagram (.twist 0) Y →₀ R) :=
  Finsupp.linearCombination R fun D => if legCount D = c then Finsupp.single D 1 else 0

open Classical in
theorem legProjectionFree_of_homogeneous (R : Type*) [CommRing R] (c : Y → ℕ) {c' : Y → ℕ}
    {r : JacobiDiagram (.twist 0) Y →₀ R} (h : ∀ D ∈ r.support, legCount D = c') :
    legProjectionFree R c r = if c' = c then r else 0 := by
  rw [legProjectionFree, Finsupp.linearCombination_apply, Finsupp.sum]
  split_ifs with hc
  · conv_rhs => rw [← Finsupp.sum_single r]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [if_pos ((h D hD).trans hc), Finsupp.smul_single_one]
  · refine Finset.sum_eq_zero fun D hD => ?_
    rw [if_neg (fun h' => hc ((h D hD).symm.trans h')), smul_zero]

theorem legProjectionFree_le (R : Type*) [CommRing R] (c : Y → ℕ) :
    Submodule.span R {r : JacobiDiagram (.twist 0) Y →₀ R | Relator R true r} ≤
      (Submodule.span R {r | Relator R true r}).comap (legProjectionFree R c) := by
  rw [Submodule.span_le]
  intro r hr
  obtain ⟨c', hc'⟩ := relator_legCount hr
  rw [SetLike.mem_coe, Submodule.mem_comap, legProjectionFree_of_homogeneous R c hc']
  split_ifs
  · exact Submodule.subset_span hr
  · exact Submodule.zero_mem _

def legProjection (R : Type*) [CommRing R] (c : Y → ℕ) :
    JacobiSpace R (.twist 0) Y →ₗ[R] JacobiSpace R (.twist 0) Y :=
  Submodule.mapQ _ _ (legProjectionFree R c) (legProjectionFree_le R c)

open Classical in
theorem legProjection_mk (R : Type*) [CommRing R] (c : Y → ℕ) (D : JacobiDiagram (.twist 0) Y) :
    legProjection R c (Submodule.Quotient.mk (Finsupp.single D 1)) =
      if legCount D = c then Submodule.Quotient.mk (Finsupp.single D 1) else 0 := by
  rw [legProjection, Submodule.mapQ_apply, legProjectionFree, Finsupp.linearCombination_single,
    one_smul]
  split_ifs
  · rfl
  · exact Submodule.Quotient.mk_zero _

theorem range_legProjection (R : Type*) [CommRing R] (c : Y → ℕ) :
    LinearMap.range (legProjection R c) = Submodule.span R
      ((fun D => Submodule.Quotient.mk (Finsupp.single D 1)) ''
        {D : JacobiDiagram (.twist 0) Y | legCount D = c}) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction y using Finsupp.induction_linear with
    | zero => rw [Submodule.Quotient.mk_zero, map_zero]; exact Submodule.zero_mem _
    | add f g hf hg => rw [Submodule.Quotient.mk_add, map_add]; exact Submodule.add_mem _ hf hg
    | single D a =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, legProjection_mk]
      split_ifs with h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, h, rfl⟩)
      · rw [smul_zero]
        exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    exact ⟨Submodule.Quotient.mk (Finsupp.single D 1), by
      rw [legProjection_mk, if_pos (show legCount D = c from hD)]⟩

theorem legProjection_idem (R : Type*) [CommRing R] (c : Y → ℕ) :
    IsIdempotentElem (legProjection R c) := by
  classical
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Module.End.mul_apply]
  induction y using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
  | add f g hf hg => rw [Submodule.Quotient.mk_add, map_add, map_add, hf, hg]
  | single D a =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, map_smul,
      legProjection_mk]
    split_ifs with h
    · rw [legProjection_mk, if_pos h]
    · rw [map_zero]

theorem isCompl_span_legCount (R : Type*) [CommRing R] (c : Y → ℕ) :
    IsCompl (Submodule.span R ((fun D => Submodule.Quotient.mk (Finsupp.single D 1)) ''
        {D : JacobiDiagram (.twist 0) Y | legCount D = c}))
      (LinearMap.ker (legProjection R c)) := by
  rw [← range_legProjection]
  exact LinearMap.IsIdempotentElem.isCompl (legProjection_idem R c)

theorem mk_eq_zero_iff_of_legCount (R : Type*) [CommRing R] (c : Y → ℕ)
    {x : JacobiDiagram (.twist 0) Y →₀ R} (hx : ∀ D ∈ x.support, legCount D = c) :
    (Submodule.Quotient.mk x : JacobiSpace R (.twist 0) Y) = 0 ↔
      x ∈ Submodule.span R {r | Relator R true r ∧ ∀ D ∈ r.support, legCount D = c} := by
  constructor
  · intro h
    have hx' : x ∈ Submodule.span R {r | Relator R true r} :=
      (Submodule.Quotient.mk_eq_zero _).1 h
    have hP : legProjectionFree R c x = x := by
      rw [legProjectionFree_of_homogeneous R c hx, if_pos rfl]
    rw [← hP]
    have hm := Submodule.mem_map_of_mem (f := legProjectionFree R c) hx'
    rw [Submodule.map_span] at hm
    refine (Submodule.span_le.2 ?_) hm
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨c', hc'⟩ := relator_legCount hr
    rw [SetLike.mem_coe, legProjectionFree_of_homogeneous R c hc']
    split_ifs with h'
    · subst h'
      exact Submodule.subset_span ⟨hr, hc'⟩
    · exact Submodule.zero_mem _
  · intro h
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.span_mono (fun r hr => hr.1) h)

theorem span_isOnPoints_eq_range (R : Type*) [CommRing R] (m : ℕ) :
    Submodule.span R ((fun D => Submodule.Quotient.mk (Finsupp.single D 1)) ''
        {D : JacobiDiagram (.twist 0) (Fin m) | D.IsOnPoints}) =
      LinearMap.range (legProjection R (fun _ : Fin m => 1)) := by
  rw [range_legProjection]
  congr 2
  ext D
  exact isOnPoints_iff_legCount D

theorem mk_eq_zero_iff_of_isOnPoints (R : Type*) [CommRing R] {m : ℕ}
    {x : JacobiDiagram (.twist 0) (Fin m) →₀ R} (hx : ∀ D ∈ x.support, D.IsOnPoints) :
    (Submodule.Quotient.mk x : JacobiSpace R (.twist 0) (Fin m)) = 0 ↔
      x ∈ Submodule.span R {r | Relator R true r ∧ ∀ D ∈ r.support, D.IsOnPoints} := by
  have hset : {r : JacobiDiagram (.twist 0) (Fin m) →₀ R |
      Relator R true r ∧ ∀ D ∈ r.support, D.IsOnPoints} =
      {r | Relator R true r ∧ ∀ D ∈ r.support, legCount D = fun _ => 1} := by
    ext r
    exact and_congr_right' (forall₂_congr fun D _ => isOnPoints_iff_legCount D)
  rw [hset]
  exact mk_eq_zero_iff_of_legCount R _ fun D hD => (isOnPoints_iff_legCount D).1 (hx D hD)

theorem treePart_le_range (R : Type*) [CommRing R] (m : ℕ) :
    treePart R m ≤ LinearMap.range (legProjection R (fun _ : Fin m => 1)) := by
  rw [← span_isOnPoints_eq_range, treePart]
  exact Submodule.span_mono (Set.image_mono fun D hD => hD.1)

end TreeFurtherChecks

end JacobiSpace
