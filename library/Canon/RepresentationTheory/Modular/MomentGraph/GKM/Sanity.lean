import Canon.RepresentationTheory.Modular.MomentGraph.GKM
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Field.ZMod

open RootPairing TensorProduct

namespace GKMSanity

section General

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {B : Type*} {C : CoxeterMatrix B}

/-- The length does not decrease along the Bruhat order. -/
theorem length_le_of_bruhatLE {W : Type*} [Group W] (cs : CoxeterSystem C W) {u w : W}
    (h : cs.BruhatLE u w) : cs.length u ≤ cs.length w := by
  unfold CoxeterSystem.BruhatLE at h
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => obtain ⟨_, _, _, hlt⟩ := hbc; exact ih.trans hlt.le

/-- Only the identity lies below the identity. -/
theorem bruhatLE_one_iff {W : Type*} [Group W] (cs : CoxeterSystem C W) {x : W} :
    cs.BruhatLE x 1 ↔ x = 1 :=
  ⟨fun h ↦ cs.length_eq_zero_iff.mp (Nat.le_zero.mp (by simpa using length_le_of_bruhatLE cs h)),
    fun h ↦ by subst h; exact Relation.ReflTransGen.refl⟩

/-- The Bruhat order is antisymmetric. -/
theorem bruhatLE_antisymm {W : Type*} [Group W] (cs : CoxeterSystem C W) {u w : W}
    (h1 : cs.BruhatLE u w) (h2 : cs.BruhatLE w u) : u = w := by
  have hl := le_antisymm (length_le_of_bruhatLE cs h1) (length_le_of_bruhatLE cs h2)
  unfold CoxeterSystem.BruhatLE at h1
  rcases h1.cases_tail with h | ⟨c, hc, t, -, -, hlt⟩
  · exact h.symm
  · have := length_le_of_bruhatLE cs hc
    omega

/-- `J(∅) = {e}`. -/
theorem belowSubwords_nil {W : Type*} [Group W] (cs : CoxeterSystem C W) :
    cs.belowSubwords [] = {1} := by
  have he : ∀ e : Fin ([] : List B).length → Bool, cs.subexpressionEndpoint [] e = 1 := fun e ↦ by
    simp [CoxeterSystem.subexpressionEndpoint, CoxeterSystem.bruhatStroll]
  ext x
  refine ⟨fun ⟨e, hx⟩ ↦ (bruhatLE_one_iff cs).mp (he e ▸ hx), fun hx ↦ ⟨Fin.elim0, ?_⟩⟩
  rw [he, Set.mem_singleton_iff.mp hx]
  exact Relation.ReflTransGen.refl

/-- The all-ones subword of `s` expresses `s_1 ⋯ s_l`. -/
theorem subexpressionEndpoint_true {W : Type*} [Group W] (cs : CoxeterSystem C W) (ω : List B) :
    cs.subexpressionEndpoint ω (fun _ ↦ true) = cs.wordProd ω := by
  simp [CoxeterSystem.subexpressionEndpoint, CoxeterSystem.bruhatStroll, CoxeterSystem.wordProd,
    List.ofFn_getElem_eq_map, List.take_of_length_le]

variable (P : RootPairing ι ℤ M N)

/-- An affine reflection `s_{α,m}` is not the identity (`s_{α,m}(α^∨) = (m - 1) α^∨`). -/
theorem affineReflection_ne_one (i : ι) (m : ℤ) : P.flip.affineReflection i m ≠ 1 := by
  intro h
  have h0 := congrArg (fun f : N ≃ᵃ[ℤ] N ↦ f 0) h
  have h1 := congrArg (fun f : N ≃ᵃ[ℤ] N ↦ f (P.coroot i)) h
  simp only [affineReflection_apply, map_zero, add_zero, AffineEquiv.coe_one, id_eq] at h0 h1
  rw [h0, zero_add] at h1
  have h2 : P.flip.reflection i (P.coroot i) = -P.coroot i := P.flip.reflection_apply_self i
  rw [h2] at h1
  have h3 := congrArg (P.root' i) h1
  have h4 : P.root' i (P.coroot i) = 2 := P.root_coroot_two i
  rw [map_neg, h4] at h3
  norm_num at h3

/-- No edge joins a vertex to itself. -/
theorem not_eq_affineReflection_mul_self (i : ι) (m : ℤ) (x : N ≃ᵃ[ℤ] N) :
    x ≠ P.flip.affineReflection i m * x := fun h ↦ by
  have h' : P.flip.affineReflection i m * x = 1 * x := by rw [one_mul]; exact h.symm
  exact affineReflection_ne_one P i m (mul_right_cancel h')

/-- Degenerate: the one-vertex graph `Ĝ_{e}` carries no label. -/
theorem momentGraphLabels_singleton_one (b : P.Base) : b.momentGraphLabels {1} = ∅ := by
  ext a
  refine ⟨?_, fun h ↦ by simp at h⟩
  rintro ⟨-, x, hx, y, hy, h⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst hx hy
  exact not_eq_affineReflection_mul_self P a.1 (-a.2) _ h

/-- Degenerate: the maximal label height of the one-vertex graph is `0`. -/
theorem maxLabelHeight_singleton_one (b : P.Base) (γ : ι) : b.maxLabelHeight γ {1} = 0 := by
  simp [Base.maxLabelHeight, momentGraphLabels_singleton_one]

/-- Degenerate: `N(∅) = 0` (`J(∅) = {e}` has no edge). -/
theorem labelHeightBound_nil (b : P.Base) (γ : ι) (cs : CoxeterSystem C P.flip.affineWeylGroup) :
    b.labelHeightBound γ cs [] = 0 := by
  rw [Base.labelHeightBound, belowSubwords_nil, maxLabelHeight_singleton_one]

/-- Degenerate: `N(e) = 0` (`{≤ e} = {e}` has no edge). -/
theorem labelHeightBoundBelow_one (b : P.Base) (γ : ι)
    (cs : CoxeterSystem C P.flip.affineWeylGroup) : b.labelHeightBoundBelow γ cs 1 = 0 := by
  have h : {x | cs.BruhatLE x (1 : P.flip.affineWeylGroup)} = {1} :=
    Set.ext fun _ ↦ bruhatLE_one_iff cs
  rw [Base.labelHeightBoundBelow, h, maxLabelHeight_singleton_one]

/-- The labels of `Ĝ_{J'}` are labels of `Ĝ_J` for `J' ⊆ J`. -/
theorem momentGraphLabels_mono (b : P.Base) {J J' : Set P.flip.affineWeylGroup} (h : J' ⊆ J) :
    b.momentGraphLabels J' ⊆ b.momentGraphLabels J := by
  rintro a ⟨hp, x, hx, y, hy, e⟩
  exact ⟨hp, x, h hx, y, h hy, e⟩

/-- Characterisation: `N(s_1 ⋯ s_l) ≤ N(s)`, since `{≤ s_1 ⋯ s_l} ⊆ J(s)` (the full subword). -/
theorem labelHeightBoundBelow_wordProd_le (b : P.Base) (γ : ι)
    (cs : CoxeterSystem C P.flip.affineWeylGroup) (s : List B) :
    b.labelHeightBoundBelow γ cs (cs.wordProd s) ≤ b.labelHeightBound γ cs s := by
  unfold Base.labelHeightBoundBelow Base.labelHeightBound Base.maxLabelHeight
  exact biSup_mono (momentGraphLabels_mono P b (fun x hx ↦
    show ∃ e : Fin s.length → Bool, cs.BruhatLE x (cs.subexpressionEndpoint s e) from
      ⟨fun _ ↦ true, by rw [subexpressionEndpoint_true]; exact hx⟩))

/-- GKM-pairs are inherited by subsets. -/
theorem isGKMPair_mono (K : Type*) [Field K] {J J' : Set P.flip.affineWeylGroup} (h : J' ⊆ J)
    (hJ : P.IsGKMPair K J) : P.IsGKMPair K J' :=
  fun x hx y hy y' hy' hyy' ↦ hJ x (h hx) y (h hy) y' (h hy') hyy'

/-- Characterisation: a two-vertex set `{e, w}` is a GKM-pair over every field (each vertex has at
most one edge in it). -/
theorem isGKMPair_pair (K : Type*) [Field K] (w : P.flip.affineWeylGroup) :
    P.IsGKMPair K {1, w} := by
  intro x hx y hy y' hy' hne i j m n h h' c
  exfalso
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;>
    first
    | exact hne rfl
    | exact not_eq_affineReflection_mul_self P _ _ _ h
    | exact not_eq_affineReflection_mul_self P _ _ _ h'

/-- Degenerate: `(K, ∅)` is a GKM-pair for every field `K`. -/
theorem isGKMPairSeq_nil (K : Type*) [Field K] (cs : CoxeterSystem C P.flip.affineWeylGroup) :
    P.IsGKMPairSeq K cs [] := by
  rw [IsGKMPairSeq, belowSubwords_nil]
  exact isGKMPair_mono P K (Set.subset_insert 1 {1}) (isGKMPair_pair P K 1)

/-- Characterisation: if `(K, s)` is a GKM-pair then so is `(K, s_1 ⋯ s_l)`, since
`{≤ s_1 ⋯ s_l} ⊆ J(s)`. -/
theorem isGKMPair_below_wordProd (K : Type*) [Field K]
    (cs : CoxeterSystem C P.flip.affineWeylGroup) (s : List B) (h : P.IsGKMPairSeq K cs s) :
    P.IsGKMPair K {x | cs.BruhatLE x (cs.wordProd s)} :=
  isGKMPair_mono P K (fun x hx ↦
    show ∃ e : Fin s.length → Bool, cs.BruhatLE x (cs.subexpressionEndpoint s e) from
      ⟨fun _ ↦ true, by rw [subexpressionEndpoint_true]; exact hx⟩) h

/-- Agreement: the labels `α` and `α - δ` of `s_{α,0}` and `s_{α,1}` differ in `Y_ℚ`. -/
theorem affineRootTensor_ne (i : ι) : P.affineRootTensor ℚ i 0 ≠ P.affineRootTensor ℚ i 1 := by
  intro h
  have h' := congrArg (Module.Dual.baseChange ℚ (LinearMap.snd ℤ M ℤ)) h
  simp [affineRootTensor] at h'

/-- Non-instance: in AMRW's realization the root of an affine simple reflection `s_{γ,1}`, `γ`
positive, is `-γ`, not `γ`. -/
theorem isAffineRealization_root_ne (b : P.Base) (cs : CoxeterSystem C P.flip.affineWeylGroup)
    [Module.Free ℚ (ℚ ⊗[ℤ] N)] [Module.Finite ℚ (ℚ ⊗[ℤ] N)] (h : C.Realization ℚ (ℚ ⊗[ℤ] N))
    (hh : P.IsAffineRealization b cs ℚ h) (s : B) (γ : ι) (hγ : b.IsPos γ)
    (hs : (cs.simple s : N ≃ᵃ[ℤ] N) = P.flip.affineReflection γ 1) :
    h.root s ≠ Module.Dual.baseChange ℚ (P.root' γ) := by
  intro he
  have h1 := ((hh.2 s).2 γ hγ hs).1
  rw [he] at h1
  have h2 := LinearMap.congr_fun h1 ((1 : ℚ) ⊗ₜ P.coroot γ)
  have h4 : P.root' γ (P.coroot γ) = 2 := P.root_coroot_two γ
  simp only [LinearMap.neg_apply, Module.Dual.baseChange_apply_tmul, h4] at h2
  norm_num at h2

/-- Non-instance: in AMRW's realization the root of a finite simple reflection `s_{α,0}` is `α`,
not `-α`. -/
theorem isAffineRealization_root_ne_neg (b : P.Base)
    (cs : CoxeterSystem C P.flip.affineWeylGroup) [Module.Free ℚ (ℚ ⊗[ℤ] N)]
    [Module.Finite ℚ (ℚ ⊗[ℤ] N)] (h : C.Realization ℚ (ℚ ⊗[ℤ] N))
    (hh : P.IsAffineRealization b cs ℚ h) (s : B) (i : ι) (hi : i ∈ b.support)
    (hs : (cs.simple s : N ≃ᵃ[ℤ] N) = P.flip.affineReflection i 0) :
    h.root s ≠ -Module.Dual.baseChange ℚ (P.root' i) := by
  intro he
  have h1 := ((hh.2 s).1 i hi hs).1
  rw [he] at h1
  have h2 := LinearMap.congr_fun h1 ((1 : ℚ) ⊗ₜ P.coroot i)
  have h4 : P.root' i (P.coroot i) = 2 := P.root_coroot_two i
  simp only [LinearMap.neg_apply, Module.Dual.baseChange_apply_tmul, h4] at h2
  norm_num at h2

/-- Degenerate: over a subsingleton ring `k` (so `k ⊗ N = 0`) the root and coroot clauses are
automatic, and `h` is an affine realization iff the simple reflections of `cs` are the wall
reflections `s_{α,0}` (`α` simple) and `s_{γ,1}` (`γ` maximal). -/
theorem isAffineRealization_iff_of_subsingleton (b : P.Base)
    (cs : CoxeterSystem C P.flip.affineWeylGroup) (k : Type*) [CommRing k] [Subsingleton k]
    [Module.Free k (k ⊗[ℤ] N)] [Module.Finite k (k ⊗[ℤ] N)] (h : C.Realization k (k ⊗[ℤ] N)) :
    P.IsAffineRealization b cs k h ↔ Set.range (fun s ↦ (cs.simple s : N ≃ᵃ[ℤ] N)) =
      (fun i ↦ P.flip.affineReflection i 0) '' b.support ∪
        (fun γ ↦ P.flip.affineReflection γ 1) '' {γ | ∀ j,
          P.root j - P.root γ ∈ AddSubmonoid.closure (P.root '' b.support) → j = γ} := by
  have : Subsingleton (k ⊗[ℤ] N) := Module.subsingleton k _
  exact ⟨And.left, fun hc ↦ ⟨hc, fun _ ↦ ⟨fun _ _ _ ↦ ⟨Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩, fun _ _ _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩⟩

end General

section Alcove

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {B : Type*} {C : CoxeterMatrix B}
  {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Module K M] [Module K N]
  {P : RootPairing ι K M N} (b : P.Base) (cs : CoxeterSystem C P.flip.affineWeylGroup)

/-- Non-instance: `e` is not `ŵ₀` once `A_e` is nonempty and there is a simple root (`A_e` lies on
the positive side of every simple wall, `Π⁻` on the negative side). -/
theorem not_isLowestAntiFundamentalBoxElement_one (v : N)
    (hv : ∀ i, b.IsPos i → 0 < P.root' i v ∧ P.root' i v < 1) (i : ι) (hi : i ∈ b.support) :
    ¬ b.IsLowestAntiFundamentalBoxElement cs 1 := by
  intro h
  have hbox : v ∈ b.antiFundamentalBox := h.1 ⟨v, hv, rfl⟩
  have h1 := (hbox i hi).2
  have h2 := (hv i (Base.isPos_of_mem_support hi)).1
  linarith

/-- Degenerate: for the empty root system `Ŵ` is trivial and `ŵ₀ = e`. -/
theorem isLowestAntiFundamentalBoxElement_one_of_isEmpty [IsEmpty ι] :
    b.IsLowestAntiFundamentalBoxElement cs 1 := by
  refine ⟨fun _ _ i _ ↦ isEmptyElim i, fun u _ ↦ ?_⟩
  have h2 : (u : N ≃ᵃ[K] N) ∈ Subgroup.closure (∅ : Set (N ≃ᵃ[K] N)) := by
    have h3 : Set.range (fun im : ι × ℤ ↦ P.flip.affineReflection im.1 im.2) = ∅ :=
      Set.range_eq_empty _
    rw [← h3]
    exact u.2
  rw [Subgroup.closure_empty, Subgroup.mem_bot] at h2
  have hu : u = 1 := Subtype.ext h2
  subst hu
  exact Relation.ReflTransGen.refl

/-- Characterisation: `ŵ₀` is unique. -/
theorem isLowestAntiFundamentalBoxElement_unique {w w' : P.flip.affineWeylGroup}
    (h : b.IsLowestAntiFundamentalBoxElement cs w)
    (h' : b.IsLowestAntiFundamentalBoxElement cs w') : w = w' :=
  bruhatLE_antisymm cs (h'.2 w h.1) (h.2 w' h'.1)

end Alcove

section SL2

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`. -/
def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp only [unitsScale_apply,
      Units.val_one, mul_one, LinearMap.mul_apply_apply, Units.val_neg, Int.reduceNeg, mul_neg,
      map_neg, LinearMap.neg_apply, neg_neg]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceMul, Int.reduceSub, Equiv.neg_apply, Units.val_neg,
        Int.reduceNeg, mul_neg, map_neg, LinearMap.neg_apply, neg_mul, sub_neg_eq_add,
        Int.reduceAdd, neg_neg]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceSub, Equiv.neg_apply, Units.val_neg, Int.reduceNeg, mul_neg,
        sub_neg_eq_add, Int.reduceAdd, neg_neg, map_neg, LinearMap.neg_apply]

/-- The base `{α}`, `α = 2`, of `sl2`. -/
def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)

lemma sl2Base_height_one : sl2Base.height 1 = 1 :=
  Base.height_one_of_mem_support (Finset.mem_singleton_self 1)

lemma sl2Base_height_neg_one : sl2Base.height (-1) = -1 := by
  rw [Base.height_eq_sum (b := sl2Base) (f := fun _ => -1)]
  · simp [sl2Base]
  · simp [sl2, sl2Base]

/-- `s_{±α,m}(v) = ±m - v` on `N = ℤ`. -/
lemma sl2_s (u : ℤˣ) (m x : ℤ) : (sl2.flip.affineReflection u m) x = m * u - x := by
  have hu : (u : ℤ) * u = 1 := by rcases units_int_cases u with rfl | rfl <;> simp
  change m • ((1 : ℤ) * u) + (x - ((2 * u) * x) • ((1 : ℤ) * u)) = m * u - x
  simp only [smul_eq_mul]
  linear_combination (-2 * x) * hu

/-- `s_{u,m}` as an element of `Ŵ`. -/
def refl (u : ℤˣ) (m : ℤ) : sl2.flip.affineWeylGroup :=
  ⟨sl2.flip.affineReflection u m, Subgroup.subset_closure ⟨(u, m), rfl⟩⟩

lemma refl_apply (u : ℤˣ) (m x : ℤ) : ((refl u m : sl2.flip.affineWeylGroup) : ℤ ≃ᵃ[ℤ] ℤ) x =
    m * u - x :=
  sl2_s u m x

lemma eval_eq {f g h : ℤ ≃ᵃ[ℤ] ℤ} (e : f = g * h) (v : ℤ) : f v = g (h v) := by rw [e]; rfl

/-- The only label of `Ĝ_{e, s_{γ,1}}` is the simple affine root `-γ + δ`. -/
theorem momentGraphLabels_pair :
    sl2Base.momentGraphLabels {1, refl 1 1} = {((-1 : ℤˣ), (1 : ℤ))} := by
  ext ⟨u, n⟩
  simp only [Base.momentGraphLabels, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hpos, x, hx, y, hy, h⟩
    have h0 := eval_eq h 0
    have h1 := eval_eq h 1
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp only [refl_apply, sl2_s, OneMemClass.coe_one, AffineEquiv.coe_one, id_eq] at h0 h1 <;>
      rcases units_int_cases u with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, neg_neg] at h0 h1 <;>
      rcases hpos with hpos | ⟨hpos, -⟩ <;>
      first | (exfalso; omega) | exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨Or.inl one_pos, 1, Set.mem_insert _ _, refl 1 1, Set.mem_insert_of_mem _ rfl, ?_⟩
    ext v
    simp only [OneMemClass.coe_one, AffineEquiv.coe_one, id_eq, AffineEquiv.coe_mul,
      Function.comp_apply, refl_apply, sl2_s, Units.val_neg, Units.val_one]
    ring

/-- `N({e, s_{γ,1}}) = ht(-γ + δ) = 1` (the source's sign would give `ht(γ + δ) = 3`). -/
theorem maxLabelHeight_pair : sl2Base.maxLabelHeight 1 {1, refl 1 1} = 1 := by
  rw [Base.maxLabelHeight, momentGraphLabels_pair]
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Base.affineHeight, sl2Base_height_one,
    sl2Base_height_neg_one]
  norm_num

/-- `3` is prime. -/
instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Non-instance: over `𝔽₃` the labels `α` and `α - 3δ` at `e` of `{e, s_{α,0}, s_{α,3}}` are
proportional, so it is not a GKM-pair. -/
theorem not_isGKMPair_zmod_three : ¬ sl2.IsGKMPair (ZMod 3) {1, refl 1 0, refl 1 3} := by
  intro h
  refine h 1 (Set.mem_insert _ _) (refl 1 0) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (refl 1 3) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) ?_ 1 1 0 3 ?_ ?_ 1 ?_
  · intro e
    have h0 := congrArg (fun w : sl2.flip.affineWeylGroup ↦ (w : ℤ ≃ᵃ[ℤ] ℤ) 0) e
    simp only [refl_apply] at h0
    norm_num at h0
  · ext v
    simp only [OneMemClass.coe_one, AffineEquiv.coe_one, id_eq, AffineEquiv.coe_mul,
      Function.comp_apply, refl_apply, sl2_s]
    ring
  · ext v
    simp only [OneMemClass.coe_one, AffineEquiv.coe_one, id_eq, AffineEquiv.coe_mul,
      Function.comp_apply, refl_apply, sl2_s]
    ring
  · simp only [affineRootTensor, one_smul]
    have e : ((sl2.root 1, -3) : ℤ × ℤ) = (sl2.root 1, -0) + (-3 : ℤ) • ((0, 1) : ℤ × ℤ) := by
      ext <;> simp
    have h3 : (-3 : ℤ) • (1 : ZMod 3) = 0 := by decide
    rw [e, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul', h3,
      TensorProduct.zero_tmul, add_zero]

end SL2

section SL2Rat

/-- Multiplication `ℚ × ℚ → ℚ` is a perfect pairing. -/
lemma isPerfPair_mul_rat : (LinearMap.mul ℚ ℚ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℚ`, for `c ≠ 0`. -/
def unitsScaleRat (c : ℚ) (hc : c ≠ 0) : ℤˣ ↪ ℚ :=
  ⟨fun u => c * ((u : ℤ) : ℚ), fun _ _ h => Units.ext (by exact_mod_cast mul_left_cancel₀ hc h)⟩

@[simp] lemma unitsScaleRat_apply (c : ℚ) (hc : c ≠ 0) (u : ℤˣ) :
    unitsScaleRat c hc u = c * ((u : ℤ) : ℚ) := rfl

/-- The root pairing of `SL₂` over `ℚ`: `M = N = ℚ`, roots `±2`, coroots `±1`. -/
def sl2Rat : RootPairing ℤˣ ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  isPerfPair_toLinearMap := isPerfPair_mul_rat
  root := unitsScaleRat 2 two_ne_zero
  coroot := unitsScaleRat 1 one_ne_zero
  root_coroot_two u := by
    rcases units_int_cases u with rfl | rfl <;> norm_num
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      norm_num
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      norm_num

/-- The base `{α}`, `α = 2`, of `sl2Rat`. -/
def sl2RatBase : sl2Rat.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by norm_num [sl2Rat])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by norm_num [sl2Rat])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by norm_num [sl2Rat]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by norm_num [sl2Rat]⟩)

/-- `⟨±α, v⟩ = ±2v`. -/
lemma sl2Rat_root' (u : ℤˣ) (v : ℚ) : sl2Rat.root' u v = 2 * ((u : ℤ) : ℚ) * v := rfl

/-- `-α` is not positive. -/
lemma sl2RatBase_not_isPos_neg_one : ¬ sl2RatBase.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2RatBase) (f := fun _ => -1)]
  · simp [sl2RatBase]
  · simp [sl2Rat, sl2RatBase]

/-- `s_{±α,m}(v) = ±m - v` on `N = ℚ`. -/
lemma sl2Rat_s (u : ℤˣ) (m : ℤ) (x : ℚ) :
    (sl2Rat.flip.affineReflection u m) x = m * ((u : ℤ) : ℚ) - x := by
  have hu : ((u : ℤ) : ℚ) * ((u : ℤ) : ℚ) = 1 := by
    rcases units_int_cases u with rfl | rfl <;> norm_num
  change m • ((1 : ℚ) * ((u : ℤ) : ℚ)) +
      (x - ((2 * ((u : ℤ) : ℚ)) * x) • ((1 : ℚ) * ((u : ℤ) : ℚ))) = m * ((u : ℤ) : ℚ) - x
  simp only [smul_eq_mul, zsmul_eq_mul]
  linear_combination (-2 * x) * hu

/-- Every element of `Ŵ` for `sl2Rat` is `v ↦ v + n` or `v ↦ n - v`, `n ∈ ℤ`. -/
lemma sl2Rat_affineWeylGroup_cases {u : ℚ ≃ᵃ[ℚ] ℚ} (hu : u ∈ sl2Rat.flip.affineWeylGroup) :
    ∃ n : ℤ, (∀ v, u v = v + n) ∨ (∀ v, u v = n - v) := by
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨⟨u, m⟩, rfl⟩ := hx
    exact ⟨m * u, Or.inr fun v ↦ by rw [sl2Rat_s]; push_cast; ring⟩
  | one => exact ⟨0, Or.inl fun v ↦ by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn | hn⟩ := hx <;> obtain ⟨n', hn' | hn'⟩ := hy
    · exact ⟨n + n', Or.inl fun v ↦ by
        rw [AffineEquiv.coe_mul, Function.comp_apply, hn, hn']; push_cast; ring⟩
    · exact ⟨n + n', Or.inr fun v ↦ by
        rw [AffineEquiv.coe_mul, Function.comp_apply, hn, hn']; push_cast; ring⟩
    · exact ⟨n - n', Or.inr fun v ↦ by
        rw [AffineEquiv.coe_mul, Function.comp_apply, hn, hn']; push_cast; ring⟩
    · exact ⟨n - n', Or.inl fun v ↦ by
        rw [AffineEquiv.coe_mul, Function.comp_apply, hn, hn']; push_cast; ring⟩
  | inv x _ hx =>
    obtain ⟨n, hn | hn⟩ := hx
    · refine ⟨-n, Or.inl fun v ↦ ?_⟩
      have h := hn (x⁻¹ v)
      have e : x (x⁻¹ v) = v := by change (x * x⁻¹) v = v; rw [mul_inv_cancel]; rfl
      rw [e] at h
      push_cast; linarith
    · refine ⟨n, Or.inr fun v ↦ ?_⟩
      have h := hn (x⁻¹ v)
      have e : x (x⁻¹ v) = v := by change (x * x⁻¹) v = v; rw [mul_inv_cancel]; rfl
      rw [e] at h
      linarith

/-- `s_{α,0}` as an element of `Ŵ`. -/
def sl2RatRefl : sl2Rat.flip.affineWeylGroup :=
  ⟨sl2Rat.flip.affineReflection 1 0, Subgroup.subset_closure ⟨(1, 0), rfl⟩⟩

/-- Instance: for `SL₂` over `ℚ` (`A_e = (0, 1/2)`, `Π⁻ = (-1/2, 0)`), `ŵ₀ = s_{α,0}`, for every
Coxeter system on `Ŵ`. -/
theorem isLowestAntiFundamentalBoxElement_sl2Rat {B : Type*} {C : CoxeterMatrix B}
    (cs : CoxeterSystem C sl2Rat.flip.affineWeylGroup) :
    sl2RatBase.IsLowestAntiFundamentalBoxElement cs sl2RatRefl := by
  have hpos : ∀ i, sl2RatBase.IsPos i → i = 1 := fun i hi ↦ by
    rcases units_int_cases i with rfl | rfl
    · rfl
    · exact absurd hi sl2RatBase_not_isPos_neg_one
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ i hi
    obtain rfl : i = 1 := Finset.mem_singleton.mp hi
    have h := hv 1 (Base.isPos_of_mem_support (Finset.mem_singleton_self 1))
    change -1 < sl2Rat.root' 1 (sl2Rat.flip.affineReflection 1 0 v) ∧
      sl2Rat.root' 1 (sl2Rat.flip.affineReflection 1 0 v) < 0
    simp only [sl2Rat_root', sl2Rat_s] at h ⊢
    norm_num at h ⊢
    constructor <;> linarith [h.1, h.2]
  · have hA : (1 / 4 : ℚ) ∈ {v : ℚ | ∀ i, sl2RatBase.IsPos i → 0 < sl2Rat.root' i v ∧
        sl2Rat.root' i v < 1} := fun i hi ↦ by
      obtain rfl := hpos i hi
      simp only [sl2Rat_root']
      norm_num
    have hb := hu ⟨_, hA, rfl⟩ 1 (Finset.mem_singleton_self 1)
    simp only [sl2Rat_root'] at hb
    obtain ⟨n, hn | hn⟩ := sl2Rat_affineWeylGroup_cases u.2
    · rw [hn] at hb
      norm_num at hb
      obtain ⟨h1, h2⟩ := hb
      have h3 : (-1 : ℚ) < n := by linarith
      have h4 : (n : ℚ) < 0 := by linarith
      have h5 : (-1 : ℤ) < n := by exact_mod_cast h3
      have h6 : n < 0 := by exact_mod_cast h4
      omega
    · rw [hn] at hb
      norm_num at hb
      obtain ⟨h1, h2⟩ := hb
      have h3 : (-1 : ℚ) < n := by linarith
      have h4 : (n : ℚ) < 1 := by linarith
      have h5 : (-1 : ℤ) < n := by exact_mod_cast h3
      have h6 : n < 1 := by exact_mod_cast h4
      obtain rfl : n = 0 := by omega
      have : u = sl2RatRefl := by
        apply Subtype.ext
        ext v
        change (u : ℚ ≃ᵃ[ℚ] ℚ) v = sl2Rat.flip.affineReflection 1 0 v
        rw [hn, sl2Rat_s]
        simp
      rw [this]
      exact Relation.ReflTransGen.refl

end SL2Rat

section SL2SL2

/-- The dot product `ℤ² × ℤ² → ℤ`. -/
def dotInt : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ) +
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)

@[simp] lemma dotInt_apply (x y : ℤ × ℤ) : dotInt x y = x.1 * y.1 + x.2 * y.2 := rfl

lemma dual_ext_int {f g : (ℤ × ℤ) →ₗ[ℤ] ℤ} (h1 : f (1, 0) = g (1, 0)) (h2 : f (0, 1) = g (0, 1)) :
    f = g := by
  apply LinearMap.ext
  intro x
  have hx : x = x.1 • ((1 : ℤ), (0 : ℤ)) + x.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
  rw [hx, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h1, h2]

/-- The dot product on `ℤ²` is a perfect pairing. -/
lemma isPerfPair_dotInt : dotInt.IsPerfPair where
  bijective_left := ⟨fun a b h => by
      have h1 := LinearMap.congr_fun h (1, 0)
      have h2 := LinearMap.congr_fun h (0, 1)
      simp at h1 h2
      exact Prod.ext h1 h2,
    fun f => ⟨(f (1, 0), f (0, 1)), dual_ext_int (by simp) (by simp)⟩⟩
  bijective_right := ⟨fun a b h => by
      have h1 := LinearMap.congr_fun h (1, 0)
      have h2 := LinearMap.congr_fun h (0, 1)
      simp at h1 h2
      exact Prod.ext h1 h2,
    fun f => ⟨(f (1, 0), f (0, 1)), dual_ext_int (by simp) (by simp)⟩⟩

/-- `(c u, 0)` and `(0, c u)`, `ℤˣ ⊕ ℤˣ ↪ ℤ²`, for `c ≠ 0`. -/
def sumScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ⊕ ℤˣ ↪ ℤ × ℤ :=
  ⟨Sum.elim (fun u => (c * u, 0)) (fun u => (0, c * u)), by
    rintro (u | u) (v | v) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · exact congrArg _ (Units.ext (mul_left_cancel₀ hc h.1))
    · rcases units_int_cases u with rfl | rfl <;> simp_all
    · rcases units_int_cases u with rfl | rfl <;> simp_all
    · exact congrArg _ (Units.ext (mul_left_cancel₀ hc h.2))⟩

@[simp] lemma sumScale_inl (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) :
    sumScale c hc (Sum.inl u) = (c * u, 0) := rfl

@[simp] lemma sumScale_inr (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) :
    sumScale c hc (Sum.inr u) = (0, c * u) := rfl

/-- The reflection permutation of `SL₂ × SL₂`: `s_{±α_1}` swaps `±α_1`, fixes `±α_2`. -/
def sl2sqPerm : ℤˣ ⊕ ℤˣ → Equiv.Perm (ℤˣ ⊕ ℤˣ) :=
  Sum.elim (fun _ => Equiv.sumCongr (Equiv.neg ℤˣ) (Equiv.refl ℤˣ))
    (fun _ => Equiv.sumCongr (Equiv.refl ℤˣ) (Equiv.neg ℤˣ))

/-- The root datum of `SL₂ × SL₂`: `X = Y = ℤ²`, roots `(±2, 0), (0, ±2)`, coroots
`(±1, 0), (0, ±1)`, indexed by `ℤˣ ⊕ ℤˣ`. -/
def sl2sq : RootPairing (ℤˣ ⊕ ℤˣ) ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dotInt
  isPerfPair_toLinearMap := isPerfPair_dotInt
  root := sumScale 2 two_ne_zero
  coroot := sumScale 1 one_ne_zero
  root_coroot_two i := by
    rcases i with u | u <;> rcases units_int_cases u with rfl | rfl <;> simp
  reflectionPerm := sl2sqPerm
  reflectionPerm_root i j := by
    rcases i with u | u <;> rcases j with v | v <;> rcases units_int_cases u with rfl | rfl <;>
      rcases units_int_cases v with rfl | rfl <;> simp [sl2sqPerm]
  reflectionPerm_coroot i j := by
    rcases i with u | u <;> rcases j with v | v <;> rcases units_int_cases u with rfl | rfl <;>
      rcases units_int_cases v with rfl | rfl <;> simp [sl2sqPerm]

lemma sl2sq_root (i : ℤˣ ⊕ ℤˣ) : sl2sq.root i = sumScale 2 two_ne_zero i := rfl

lemma sl2sq_ne : (Sum.inl 1 : ℤˣ ⊕ ℤˣ) ≠ Sum.inr 1 := Sum.inl_ne_inr

lemma sl2sq_coroot (i : ℤˣ ⊕ ℤˣ) : sl2sq.coroot i = sumScale 1 one_ne_zero i := rfl

/-- The closure of `(c, 0), (0, c)` is `{(cm, cn) | m, n ∈ ℕ}`. -/
lemma mem_closure_sl2sq (c : ℤ) (x : ℤ × ℤ) :
    x ∈ AddSubmonoid.closure ({(c, (0 : ℤ)), ((0 : ℤ), c)} : Set (ℤ × ℤ)) ↔
      ∃ m n : ℕ, x = (c * m, c * n) := by
  rw [AddSubmonoid.mem_closure_pair]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ext <;> simp [mul_comm]⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by ext <;> simp [mul_comm]⟩

/-- The base `{α_1, α_2}`, `α_1 = (2, 0)`, `α_2 = (0, 2)`, of `sl2sq`. -/
def sl2sqBase : sl2sq.Base where
  support := {Sum.inl 1, Sum.inr 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ sl2sq_ne]
    intro c d h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [sl2sq_root] at h1 h2
    exact ⟨h1, h2⟩
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ sl2sq_ne]
    intro c d h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [sl2sq] at h1 h2
    exact ⟨h1, h2⟩
  root_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_pair]
    simp only [sl2sq_root, sumScale_inl, sumScale_inr, Units.val_one, mul_one,
      mem_closure_sl2sq]
    rcases i with u | u <;> rcases units_int_cases u with rfl | rfl
    · exact Or.inl ⟨1, 0, by simp⟩
    · exact Or.inr ⟨1, 0, by simp⟩
    · exact Or.inl ⟨0, 1, by simp⟩
    · exact Or.inr ⟨0, 1, by simp⟩
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_pair]
    simp only [sl2sq_coroot, sumScale_inl, sumScale_inr, Units.val_one, mul_one,
      mem_closure_sl2sq]
    rcases i with u | u <;> rcases units_int_cases u with rfl | rfl
    · exact Or.inl ⟨1, 0, by simp⟩
    · exact Or.inr ⟨1, 0, by simp⟩
    · exact Or.inl ⟨0, 1, by simp⟩
    · exact Or.inr ⟨0, 1, by simp⟩

/-- The maximal roots of `sl2sq` (`γ' - γ ∈ ℕΠ` only for `γ' = γ`) are `α_1` and `α_2`,
the highest roots of the two factors; neither is a highest root of the whole datum. -/
lemma sl2sq_maximal : {γ | ∀ j, sl2sq.root j - sl2sq.root γ ∈
    AddSubmonoid.closure (sl2sq.root '' (sl2sqBase.support : Set (ℤˣ ⊕ ℤˣ))) → j = γ} =
      {Sum.inl 1, Sum.inr 1} := by
  have hs : (sl2sqBase.support : Set (ℤˣ ⊕ ℤˣ)) = {Sum.inl 1, Sum.inr 1} := by
    simp [sl2sqBase]
  ext γ
  simp only [hs, Set.image_pair, sl2sq_root, sumScale_inl, sumScale_inr, Units.val_one, mul_one,
    mem_closure_sl2sq, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases γ with u | u <;> rcases units_int_cases u with rfl | rfl
    · exact Or.inl rfl
    · exact absurd (h (Sum.inl 1) ⟨2, 0, by simp⟩) (by decide)
    · exact Or.inr rfl
    · exact absurd (h (Sum.inr 1) ⟨0, 2, by simp⟩) (by decide)
  · rintro (rfl | rfl) j ⟨m, n, hj⟩ <;>
      rcases j with v | v <;> rcases units_int_cases v with rfl | rfl <;>
      simp [Prod.ext_iff] at hj ⊢ <;> omega

/-- `s_{α_1,0}`, `s_{α_2,0}`, `s_{α_1,1}`, `s_{α_2,1}` on `N = ℤ²`. -/
abbrev sl2sqWalls : Set ((ℤ × ℤ) ≃ᵃ[ℤ] (ℤ × ℤ)) :=
  {sl2sq.flip.affineReflection (Sum.inl 1) 0, sl2sq.flip.affineReflection (Sum.inr 1) 0,
    sl2sq.flip.affineReflection (Sum.inl 1) 1, sl2sq.flip.affineReflection (Sum.inr 1) 1}

/-- Instance (reducible case): for `SL₂ × SL₂` over a subsingleton `k` (no root condition), `h` is
an affine realization iff the simple reflections of `cs` are the four walls `s_{α_1,0}`,
`s_{α_2,0}`, `s_{α_1,1}`, `s_{α_2,1}` of the fundamental alcove `(0, 1/2)²`: one affine simple
reflection per simple factor, each with its own `γ` (no highest root of the whole datum). -/
theorem isAffineRealization_sl2sq_iff_of_subsingleton {B : Type*} {C : CoxeterMatrix B}
    (cs : CoxeterSystem C sl2sq.flip.affineWeylGroup) (k : Type*) [CommRing k] [Subsingleton k]
    [Module.Free k (k ⊗[ℤ] (ℤ × ℤ))] [Module.Finite k (k ⊗[ℤ] (ℤ × ℤ))]
    (h : C.Realization k (k ⊗[ℤ] (ℤ × ℤ))) :
    sl2sq.IsAffineRealization sl2sqBase cs k h ↔
      Set.range (fun s ↦ (cs.simple s : (ℤ × ℤ) ≃ᵃ[ℤ] (ℤ × ℤ))) = sl2sqWalls := by
  have hs : (sl2sqBase.support : Set (ℤˣ ⊕ ℤˣ)) = {Sum.inl 1, Sum.inr 1} := by
    simp [sl2sqBase]
  rw [isAffineRealization_iff_of_subsingleton, sl2sq_maximal, hs, Set.image_pair, Set.image_pair,
    Set.insert_union, Set.singleton_union]

/-- Characterisation (reducible case): in an affine realization for `SL₂ × SL₂` each factor has
its affine simple reflection `s_{α_i,1}`, with root the image of `-α_i`. -/
theorem isAffineRealization_sl2sq_root {B : Type*} {C : CoxeterMatrix B}
    (cs : CoxeterSystem C sl2sq.flip.affineWeylGroup) (k : Type*) [CommRing k]
    [Module.Free k (k ⊗[ℤ] (ℤ × ℤ))] [Module.Finite k (k ⊗[ℤ] (ℤ × ℤ))]
    (h : C.Realization k (k ⊗[ℤ] (ℤ × ℤ))) (hh : sl2sq.IsAffineRealization sl2sqBase cs k h) :
    ∀ i ∈ ({Sum.inl 1, Sum.inr 1} : Set (ℤˣ ⊕ ℤˣ)), ∃ s : B,
      (cs.simple s : (ℤ × ℤ) ≃ᵃ[ℤ] (ℤ × ℤ)) = sl2sq.flip.affineReflection i 1 ∧
        h.root s = -Module.Dual.baseChange k (sl2sq.root' i) := by
  intro i hi
  have hw : sl2sq.flip.affineReflection i 1 ∈
      Set.range (fun s ↦ (cs.simple s : (ℤ × ℤ) ≃ᵃ[ℤ] (ℤ × ℤ))) := by
    rw [hh.1, sl2sq_maximal]
    exact Or.inr ⟨i, hi, rfl⟩
  obtain ⟨s, hs⟩ := hw
  have hpos : sl2sqBase.IsPos i := by
    rcases hi with rfl | rfl <;>
      exact Base.isPos_of_mem_support (by simp [sl2sqBase])
  exact ⟨s, hs, ((hh.2 s).2 i hpos hs).1⟩

end SL2SL2

end GKMSanity
