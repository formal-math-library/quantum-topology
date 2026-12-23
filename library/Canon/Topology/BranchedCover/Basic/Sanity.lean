import Canon.Topology.BranchedCover.Basic
import Canon.Lemmas.BranchedCover.EvenlyCovered
import Canon.Lemmas.BranchedCover.TameLink
import Canon.Lemmas.Topology.BranchedCover.Completion
import Canon.Lemmas.Topology.BranchedCover.Polynomial
import Canon.Lemmas.Topology.BranchedCover.PowerMap
import Canon.Lemmas.Topology.BranchedCover.SimplicialCriterion

/-!
# Tests for branched coverings

* The branched coverings over `B` are the completions, in the sense of Fox, of the coverings of the
  complement of `B`; each covering of the complement has one, and only one up to homeomorphism.
* Without a branch set they are the coverings.  The branch set contains the singular set, and may be
  replaced by it.
* A simplicial map is a branched covering exactly when it meets Fox's criterion on open stars.
* Complex polynomials are branched coverings over their critical values, the power map `z ↦ z ^ n`
  over the origin, and `(z, t) ↦ (z ^ n, t)` over the axis.
* The branched coverings of the 3-sphere over a tame link are the compact branched coverings over
  it.
* Branched coverings are continuous and onto, and coverings of Hausdorff spaces are Hausdorff
  spaces.
* Squaring is a branched covering over the origin only, not over the empty set; folding a line, the
  exponential map, and a plane together with a punctured plane are no branched coverings, and none
  is branched over a point of a line.
-/

namespace BranchedCoveringSanity

open Set Topology TopologicalSpace Published3 Polynomial

section

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- **Branched coverings are the completions of coverings**: a map onto `X` that is a covering off
`B` is a branched covering exactly when the complement of `B` is dense and locally connected in `X`,
and the domain is the completion of this covering in the sense of Fox. -/
theorem iff_completion : IsBranchedCovering p B ↔
    Function.Surjective p ∧ IsCoveringMapOn p Bᶜ ∧
      (∀ y, ∀ N ∈ 𝓝 y, ∃ V ⊆ N, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ B)) ∧
        ∃ e : M ≃ₜ FoxCompletion (fun x : ↥(p ⁻¹' Bᶜ) => p x),
          (∀ y, FoxCompletion.proj _ (e y) = p y) ∧
            ∀ x : ↥(p ⁻¹' Bᶜ), e x = FoxCompletion.of _ x :=
  isBranchedCovering_iff_exists_homeomorph

/-- **Every covering has a completion**, which is a branched covering. -/
theorem completion {E : Type*} [TopologicalSpace E] {q : E → X} (hB : IsClosed B)
    (hq : IsCoveringMapOn q Bᶜ) (hqB : ∀ x, q x ∉ B)
    (hX : ∀ y, ∀ N ∈ 𝓝 y, ∃ V ⊆ N, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ B))
    (hs : Function.Surjective (FoxCompletion.proj q)) :
      IsBranchedCovering (FoxCompletion.proj q) B :=
  FoxCompletion.isBranchedCovering_proj hB hq hqB hX hs

/-- **A branched covering is determined by the covering off the branch set**. -/
theorem unique {M' : Type*} [TopologicalSpace M'] {p' : M' → X} (h : IsBranchedCovering p B)
    (h' : IsBranchedCovering p' B) (φ : ↥(p ⁻¹' Bᶜ) ≃ₜ ↥(p' ⁻¹' Bᶜ)) (hφ : ∀ x, p' (φ x) = p x) :
    ∃ e : M ≃ₜ M', (∀ x, p' (e x) = p x) ∧ ∀ x : ↥(p ⁻¹' Bᶜ), e x = φ x :=
  h.exists_homeomorph_extending h' φ hφ

/-- **The branched coverings without a branch set** are the coverings. -/
theorem empty_iff [LocallyConnectedSpace X] :
    IsBranchedCovering p ∅ ↔ IsCoveringMap p ∧ Function.Surjective p :=
  isBranchedCovering_empty_iff

/-- **The singular set**, off which the map is a covering, lies in the branch set, and may replace
it. -/
theorem singularSet (h : IsBranchedCovering p B) : {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})} ⊆ B ∧
    IsBranchedCovering p {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})} :=
  have hB : {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})} ⊆ B := fun y hy => by_contra fun hyB =>
    hy (h.isCoveringMapOn y hyB)
  ⟨hB, h.mono hB fun _ hy => not_not.1 hy⟩

/-- A branched covering is continuous. -/
theorem continuous (h : IsBranchedCovering p B) : Continuous p :=
  h.continuous

/-- A branched covering is onto. -/
theorem surjective (h : IsBranchedCovering p B) : Function.Surjective p :=
  h.surjective

/-- A branched covering of a Hausdorff space is a Hausdorff space: no point is double. -/
theorem t2Space [T2Space X] (h : IsBranchedCovering p B) : T2Space M := by
  refine ⟨fun x x' hne => ?_⟩
  by_cases hx : p x = p x'
  · obtain ⟨U, hU⟩ : ∃ U : OpenNhdsOf (p x), x' ∉ connectedComponentIn (p ⁻¹' U) x := by
      by_contra! hU
      exact hne ((h.existsUnique_mem (FoxCompletion.isConsistent_connectedComponentIn p x).2
        (FoxCompletion.isConsistent_connectedComponentIn p x).1).unique
          ⟨rfl, fun U => mem_connectedComponentIn U.mem⟩ ⟨hx.symm, hU⟩)
    have hxU : p x' ∈ U := hx ▸ U.mem
    refine ⟨_, _, h.isOpen_connectedComponentIn x U.isOpen,
      h.isOpen_connectedComponentIn x' U.isOpen,
      mem_connectedComponentIn U.mem, mem_connectedComponentIn hxU,
        disjoint_left.2 fun z hz hz' => ?_⟩
    rw [connectedComponentIn_eq hz, ← connectedComponentIn_eq hz'] at hU
    exact hU (mem_connectedComponentIn hxU)
  · obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hx
    exact ⟨_, _, hU.preimage h.continuous, hV.preimage h.continuous, hxU, hxV, hUV.preimage p⟩

end

/-- **Fox's criterion for simplicial maps.** Let the family `F` of faces of `K` be a subcomplex. A
simplicial map from `J` onto `K` that is injective on the faces and a covering off `F` is a branched
covering over `F` exactly when the open stars of the faces in `F` are connected off `F`, and the
open stars of the faces over `F` are connected off the preimage of `F`. -/
theorem simplicial {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {J : AbstractSimplicialComplex ι} {K : AbstractSimplicialComplex κ} {φ : ι → κ}
    (hφ : ∀ s ∈ J.faces, s.image φ ∈ K.faces) (hinj : ∀ s ∈ J.faces, InjOn φ s)
    (hs : Function.Surjective (AbstractSimplicialComplex.simplicialMap hφ)) {F : Set (Finset κ)}
    (hF : ∀ s ∈ F, s ∈ K.faces ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) {B : Set K.stdRealization}
    (hB : ∀ y, y ∈ B ↔ ∃ s ∈ F, (y : κ → ℝ) ∈ AbstractSimplicialComplex.closedFace s)
    (hcov : IsCoveringMapOn (AbstractSimplicialComplex.simplicialMap hφ) Bᶜ) :
    IsBranchedCovering (AbstractSimplicialComplex.simplicialMap hφ) B ↔
      (∀ s ∈ F, IsConnected (openStar K s \ B)) ∧ ∀ t ∈ J.faces, t.image φ ∈ F →
        IsConnected (openStar J t \ AbstractSimplicialComplex.simplicialMap hφ ⁻¹' B) :=
  AbstractSimplicialComplex.isBranchedCovering_simplicialMap_iff_openStar hB hF hinj hs hcov

/-- **A complex polynomial** is a branched covering of the plane over its critical values. -/
theorem polynomial {P : ℂ[X]} (hP : 0 < P.natDegree) :
    IsBranchedCovering (fun z => P.eval z) (P.eval '' {z | P.derivative.eval z = 0}) :=
  P.isBranchedCovering_eval hP (((finite_setOfPred_isRoot fun h => hP.ne'
    (derivative_eq_zero.1 h)).image _)) fun z hz => ⟨z, hz, rfl⟩

/-- The power map `z ↦ z ^ n` is a branched covering of the plane over the origin. -/
theorem pow {n : ℕ} (hn : n ≠ 0) : IsBranchedCovering (fun z : ℂ => z ^ n) {0} := by
  have h := (X ^ n : ℂ[X]).isBranchedCovering_eval (S := {0}) (by simpa using hn.bot_lt)
    (finite_singleton 0) fun z hz => by
      have hz' : z = 0 ∧ ¬n - 1 = 0 := by simpa [derivative_X_pow, hn] using hz
      simp [hz'.1, hn]
  simpa using h

/-- The map `(z, t) ↦ (z ^ n, t)` is a branched covering over the axis. -/
theorem model {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (hn : 0 < n) :
    IsBranchedCovering (fun q : ℂ × F => (q.1 ^ n, q.2)) {q | q.1 = 0} :=
  (isBranchedCovering_restrictPreimage_pow hn isOpen_univ).of_homeomorph
    (Homeomorph.Set.univ _).symm (Homeomorph.Set.univ _).symm (fun _ => rfl) fun _ => Iff.rfl

/-- **The branched coverings of the 3-sphere over a tame link** are the compact Hausdorff ones. -/
theorem overLink_iff {M : Type*} [TopologicalSpace M] [Nonempty M] {n : ℕ}
    {K : Fin n → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) (ht : ∀ i, Knot.IsTame (K i))
    (hK : IsClassicalLink (⋃ i, K i)) {p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    IsBranchedCoveringOverLink (⋃ i, K i) p ↔
      CompactSpace M ∧ T2Space M ∧ IsBranchedCovering p (⋃ i, K i) := by
  have hL : IsClosed (⋃ i, K i) := TameLink.isClosed_iUnion ht
  constructor
  · intro h
    have := h.compactSpace
    have := h.t2Space
    have := Sphere3.locallyConnectedSpace_sphere
    refine ⟨h.compactSpace, h.t2Space, .of_isProperMap_of_hasBasis h.continuous.isProperMap
      (TameLink.surjective hd ht h) h.isCoveringMapOn (fun y N hN => ?_)
      (fun x N hN => ?_) h.spread⟩
    · by_cases hy : y ∈ ⋃ i, K i
      · exact TameLink.exists_isConnected_diff hd ht hy hN
      · obtain ⟨V, hVN, hV, hyV, hVc⟩ :=
          exists_isConnected_of_mem_nhds (Filter.inter_mem hN (hL.isOpen_compl.mem_nhds hy))
        refine ⟨V, hVN.trans inter_subset_left, hV, hyV, ?_⟩
        rwa [sdiff_eq_left.2 (disjoint_left.2 fun z hz => (hVN hz).2)]
    · by_cases hx : p x ∈ ⋃ i, K i
      · obtain ⟨V, ⟨hV, hxV, hVc⟩, hVN⟩ := (h.hasBasis_nhds x hx).mem_iff.1 hN
        exact ⟨V, hVN, hV, hxV, hVc⟩
      · obtain ⟨U, ⟨hU, hxU⟩, hUN⟩ := (h.spread x).mem_iff.1 (Filter.inter_mem hN
          ((hL.isOpen_compl.preimage h.continuous).mem_nhds hx))
        refine ⟨_, hUN.trans inter_subset_left,
          FoxCompletion.isOpen_connectedComponentIn h.spread x hU, mem_connectedComponentIn hxU, ?_⟩
        have hdis : Disjoint (connectedComponentIn (p ⁻¹' U) x) (p ⁻¹' ⋃ i, K i) :=
          disjoint_left.2 fun z hz => (hUN hz).2
        rw [hdis.sdiff_eq_left]
        exact ⟨⟨x, mem_connectedComponentIn hxU⟩, isPreconnected_connectedComponentIn⟩
  · rintro ⟨_, _, h⟩
    have hb : ∀ x ∈ p ⁻¹' ⋃ i, K i, (𝓝 x).HasBasis
        (fun V : Set M => IsOpen V ∧ x ∈ V ∧ IsConnected (V ∩ p ⁻¹' (⋃ i, K i)ᶜ)) id :=
      fun x _ => ⟨fun N => ⟨fun hN => by
        obtain ⟨V, hVN, hV, hxV, hVc⟩ := h.exists_isConnected_diff_preimage x hN
        exact ⟨V, ⟨hV, hxV, hVc⟩, hVN⟩, fun ⟨V, hV, hVN⟩ =>
          Filter.mem_of_superset (hV.1.mem_nhds hV.2.1) hVN⟩⟩
    exact ⟨hK, h.continuous, inferInstance, inferInstance,
      h.isCoveringMapOn, BranchedCover.dense_preimage_compl hb, hb, h.hasBasis_nhds⟩

/-- Squaring is no branched covering without a branch set: it is no covering at the origin. -/
theorem not_sq_empty : ¬ IsBranchedCovering (fun z : ℂ => z ^ 2) ∅ := fun h => by
  have h0 := h.isCoveringMapOn 0 (by simp)
  obtain ⟨y, hy, hy0 : y ≠ 0⟩ :=
    ((h0.eventually.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y two_pos
  have h1 : Nat.card ((fun z : ℂ => z ^ 2) ⁻¹' {(0 : ℂ)}) = 1 := by
    rw [show (fun z : ℂ => z ^ 2) ⁻¹' {(0 : ℂ)} = {0} by ext; simp]
    exact Nat.card_unique
  have := (Nat.card_eq_one_iff_unique.1 (hy.natCard_fiber.trans h1)).1
  have h2 : w = -w := congrArg Subtype.val
    (Subsingleton.elim (⟨w, rfl⟩ : (fun z : ℂ => z ^ 2) ⁻¹' {w ^ 2}) ⟨-w, neg_sq w⟩)
  exact hy0 (by simp [self_eq_neg.1 h2])

/-- The exponential map is no branched covering over the origin: no point lies over the origin. -/
theorem not_exp : ¬ IsBranchedCovering Complex.exp {0} := fun h =>
  let ⟨z, hz⟩ := h.surjective 0
  Complex.exp_ne_zero z hz

/-- A subset of the line without the point `0` that has points on both sides is not connected. -/
theorem not_isConnected_diff {V : Set ℝ} (hV : V ∈ 𝓝 0) : ¬ IsConnected (V \ {0}) := fun h => by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have h1 : ε / 2 ∈ V \ {0} := ⟨hεV (by simp [abs_of_pos hε, hε]), by simp [hε.ne']⟩
  have h2 : -(ε / 2) ∈ V \ {0} := ⟨hεV (by simp [abs_of_pos hε, hε]), by simp [hε.ne']⟩
  exact (h.isPreconnected.ordConnected.out h2 h1 ⟨by linarith, by linarith⟩ :
    (0 : ℝ) ∈ V \ {0}).2 rfl

/-- **No branched covering of a line is branched over a point**, as the point separates the line. -/
theorem not_line {M : Type*} [TopologicalSpace M] (p : M → ℝ) :
    ¬ IsBranchedCovering p {0} := fun h => by
  obtain ⟨V, -, hV, h0, hVc⟩ := h.exists_isConnected_diff 0 Filter.univ_mem
  exact not_isConnected_diff (hV.mem_nhds h0) hVc

/-- **Folding a line** onto a half-line is no branched covering: the completion of the covering of
the open half-line by two half-lines is not the line but two closed half-lines. -/
theorem not_fold : ¬ IsBranchedCovering Real.nnabs {0} := fun h => by
  obtain ⟨V, -, hV, h0, hVc⟩ := h.exists_isConnected_diff_preimage 0 Filter.univ_mem
  refine not_isConnected_diff (hV.mem_nhds h0) ?_
  rwa [show Real.nnabs ⁻¹' {0} = {0} by ext; simp] at hVc

/-- **Missing points**: the plane together with a punctured plane is no branched covering of the
plane, though it has a point over the origin. -/
theorem not_punctured :
    ¬ IsBranchedCovering (Sum.elim Subtype.val id : ({0}ᶜ : Set ℂ) ⊕ ℂ → ℂ) {0} := fun h => by
  set p : ({0}ᶜ : Set ℂ) ⊕ ℂ → ℂ := Sum.elim Subtype.val id
  choose r hr hrU using fun U : OpenNhdsOf (0 : ℂ) =>
    Metric.mem_nhds_iff.1 (U.isOpen.mem_nhds U.mem)
  have hmem : ∀ (U : OpenNhdsOf (0 : ℂ)) (t : ℝ), 0 < t → t < r U → (t : ℂ) ∈ U := fun U t h0 ht =>
    hrU U (by simpa [abs_of_pos h0] using ht)
  have hne : ∀ t : ℝ, 0 < t → (t : ℂ) ∈ ({0}ᶜ : Set ℂ) := fun t ht => by simp [ht.ne']
  -- the components over the neighbourhoods of the origin in the punctured plane
  let K : OpenNhdsOf (0 : ℂ) → Set (({0}ᶜ : Set ℂ) ⊕ ℂ) := fun U =>
    connectedComponentIn (p ⁻¹' U) (Sum.inl ⟨_, hne _ (half_pos (hr U))⟩)
  have hK : Monotone K := fun U V hUV => by
    have := Subtype.preconnectedSpace (isPreconnected_Ioo (a := (0 : ℝ)) (b := max (r U) (r V)))
    have hf : Continuous fun t : Ioo (0 : ℝ) (max (r U) (r V)) =>
        (Sum.inl ⟨((t : ℝ) : ℂ), hne t t.2.1⟩ : ({0}ᶜ : Set ℂ) ⊕ ℂ) := by fun_prop
    have h1 : Sum.inl ⟨_, hne _ (half_pos (hr U))⟩ ∈ K V :=
      (isPreconnected_range hf).subset_connectedComponentIn
        ⟨⟨r V / 2, half_pos (hr V), (half_lt_self (hr V)).trans_le (le_max_right _ _)⟩, rfl⟩
        (range_subset_iff.2 fun t => (lt_max_iff.1 t.2.2).elim (fun h => hUV (hmem U t t.2.1 h))
          (hmem V t t.2.1))
        ⟨⟨r U / 2, half_pos (hr U), (half_lt_self (hr U)).trans_le (le_max_left _ _)⟩, rfl⟩
    exact (connectedComponentIn_mono _ (preimage_mono hUV)).trans (connectedComponentIn_eq h1).ge
  have hKU : ∀ U : OpenNhdsOf (0 : ℂ), Sum.inl ⟨_, hne _ (half_pos (hr U))⟩ ∈ p ⁻¹' U := fun U =>
    hmem U _ (half_pos (hr U)) (half_lt_self (hr U))
  obtain ⟨x, ⟨hx, hxK⟩, -⟩ := h.existsUnique_mem hK fun U => ⟨_, hKU U, rfl⟩
  obtain ⟨z, rfl⟩ : x ∈ range Sum.inl := isPreconnected_connectedComponentIn.subset_isClopen
    isClopen_range_inl ⟨_, mem_connectedComponentIn (hKU ⊤), ⟨_, rfl⟩⟩ (hxK ⊤)
  exact z.2 hx

end BranchedCoveringSanity
