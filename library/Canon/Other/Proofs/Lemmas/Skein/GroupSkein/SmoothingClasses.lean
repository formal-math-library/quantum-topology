import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# The classes of the smoothings of a crossing between two components

If the two arcs of a crossing lie on the two components of a link, whose loops based at the
crossing are `g` and `h`, then both smoothings are knots: one represents `g * h` and the other
`g * h⁻¹`, up to inversion.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

section Group

variable {G : Type*} [Group G]

/-- The elements conjugate to a given one or to its inverse: the class of an undirected loop. -/
def undirectedClass (g : G) : Set G := {x | IsConj g x ∨ IsConj g⁻¹ x}

lemma mem_undirectedClass_self (g : G) : g ∈ undirectedClass g := .inl (IsConj.refl g)

lemma isConj_inv {g x : G} (h : IsConj g x) : IsConj g⁻¹ x⁻¹ := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, by group⟩

lemma undirectedClass_eq_of_mem {g x : G} (h : x ∈ undirectedClass g) :
    undirectedClass x = undirectedClass g := by
  ext y
  rcases h with h | h
  · exact ⟨Or.imp h.trans (isConj_inv h).trans, Or.imp h.symm.trans (isConj_inv h).symm.trans⟩
  · have h' : IsConj g x⁻¹ := by simpa using isConj_inv h
    exact ⟨fun hy => hy.symm.imp h'.trans h.trans,
      fun hy => hy.symm.imp h.symm.trans h'.symm.trans⟩

lemma undirectedClass_conj (c g : G) : undirectedClass (c * g * c⁻¹) = undirectedClass g :=
  undirectedClass_eq_of_mem (.inl (isConj_iff.2 ⟨c, rfl⟩))

lemma isLoopInvariant_undirectedClass : IsLoopInvariant (undirectedClass (G := G)) :=
  ⟨fun a b => undirectedClass_eq_of_mem (.inl (isConj_iff.2 ⟨b⁻¹, by group⟩)),
    fun a => undirectedClass_eq_of_mem (.inr (IsConj.refl _))⟩

/-- An undirected class as a one-element multiset, so that the value of a link is the multiset of
the classes of its components. -/
def classValue (g : G) : Multiplicative (Multiset (Set G)) :=
  Multiplicative.ofAdd {undirectedClass g}

lemma isLoopInvariant_classValue : IsLoopInvariant (classValue (G := G)) :=
  isLoopInvariant_undirectedClass.comp fun s => Multiplicative.ofAdd ({s} : Multiset (Set G))

end Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [PathConnectedSpace M] {x₀ : M}

/-- A link whose multiset of classes is a single class is a knot that represents it. -/
lemma knot_of_linkValue_eq {N : FramedLink I M} {v w : FundamentalGroup M x₀}
    (h : linkValue (MonoidHom.id (FundamentalGroup M x₀)) classValue N = classValue v)
    (hw : undirectedClass w = undirectedClass v) :
    N.numComponents = 1 ∧
      ∀ k, LoopRepresents (N.curve k) w ∨ LoopRepresents (N.curve k) w⁻¹ := by
  choose g hg using fun k =>
    exists_loopRepresents (curveMap N k) (isCircuit_curveMap N k).periodic x₀
  have hk : ∀ k, loopValue (MonoidHom.id (FundamentalGroup M x₀)) classValue (curveMap N k) =
      classValue (g k) := fun k => (isLoopInvariant_classValue.value_eq_loopValue (hg k)).symm
  have hsum : ∑ k, ({undirectedClass (g k)} : Multiset (Set (FundamentalGroup M x₀))) =
      {undirectedClass v} := by
    have := congrArg Multiplicative.toAdd h
    rw [linkValue, toAdd_prod] at this
    simpa [hk, classValue] using this
  have hcard := congrArg Multiset.card hsum
  simp only [Multiset.card_sum, Multiset.card_singleton, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hcard
  refine ⟨hcard, fun k => ?_⟩
  have hmem : undirectedClass (g k) ∈
      ∑ k, ({undirectedClass (g k)} : Multiset (Set (FundamentalGroup M x₀))) :=
    Multiset.mem_sum.2 ⟨k, Finset.mem_univ k, Multiset.mem_singleton_self _⟩
  rw [hsum, Multiset.mem_singleton, ← hw] at hmem
  have := hmem.symm ▸ mem_undirectedClass_self w
  rcases this with hc | hc
  · exact .inl ((hg k).of_isConj hc)
  · exact .inr ((hg k).of_isConj (by simpa using isConj_inv hc))

variable [T2Space M] {G : Type*} [Group G] {ρ : FundamentalGroup M x₀ →* G} {X : Type*}
  [TopologicalSpace X] [SimplyConnectedSpace X]

omit [IsManifold I ∞ M] [ChartedSpace H M] in
/-- The transport once round a circuit from a point of an arc on it, in terms of that from the
start of the arc. -/
lemma IsCircuit.transport_period_of_arc {c : C(ℝ, M)} (hc : IsCircuit c) (φ : C(X, M))
    (α : C(ℝ, X)) (hα : InjOn (φ.comp α) (Icc 0 1)) (hsub : φ.comp α '' Icc 0 1 ⊆ range c)
    {r s t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : c s = φ (α 0)) (ht : c t = φ (α r)) :
    transport ρ c t (t + 1) =
      transport ρ φ (α r) (α 0) * transport ρ c s (s + 1) * transport ρ φ (α 0) (α r) := by
  obtain ⟨θ, hθ0, hθ, -⟩ := hc.exists_lift_arc (φ.comp α) hα hsub hs
  obtain ⟨k, rfl⟩ := hc.eq_add_int (θ r) t ((hθ r hr).trans ht.symm)
  have hk : c.comp ⟨fun u => u + (k : ℝ), by fun_prop⟩ = c := ContinuousMap.ext fun u => by
    simpa using hc.periodic.int_mul k u
  have hshift : transport ρ c (θ r + k) (θ r + k + 1) = transport ρ c (θ r) (θ r + 1) := by
    conv_rhs => rw [← hk, transport_comp]
    simp [add_right_comm]
  let scale : C(ℝ, ℝ) := ⟨fun u => u * r, by fun_prop⟩
  have harc : transport ρ c s (θ r) = transport ρ φ (α 0) (α r) := by
    have h := transport_eq_of_eqOn (ρ := ρ) c ((φ.comp α).comp scale) (θ.comp scale) fun u hu =>
      (hθ (u * r) ⟨mul_nonneg hu.1 hr.1, mul_le_one₀ hu.2 hr.1 hr.2⟩).symm
    simpa [scale, hθ0, transport_comp] using h.symm
  rw [hshift, ← transport_inv φ (α 0) (α r), ← harc, transport_inv, mul_assoc,
    ← transport_add_one (ρ := ρ) hc.periodic s (θ r), transport_mul, transport_mul]

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)} {L LA LB : FramedLink I M}

/-- **The classes of the smoothings.** At a crossing whose arcs lie on the two components `i` and
`j` of a link, the two smoothings are knots. With `g` and `h` the loops of the two components
based at the middle of the under arc, one smoothing represents `g * h` and the other `g * h⁻¹`,
up to inversion. -/
theorem smoothing_classes (hφ : IsPositiveEmbedding o φ) (hL : AgreesWith φ K crossingModel L)
    (hA : AgreesWith φ K smoothingModelA LA) (hB : AgreesWith φ K smoothingModelB LB)
    {i j : Fin L.numComponents} (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j) {t₁ t₂ : ℝ}
    (h₁ : L.curve i t₁ = φ (modelPoint 0 0 (bend 0))) (h₂ : L.curve j t₂ = φ 0) :
    let T := transport (MonoidHom.id (FundamentalGroup M x₀)) ⟨φ, hφ.1.continuous⟩
    let g := T 0 (modelPoint 0 0 (bend 0)) *
      transport (MonoidHom.id (FundamentalGroup M x₀)) (curveMap L i) t₁ (t₁ + 1) *
      T (modelPoint 0 0 (bend 0)) 0
    let h := transport (MonoidHom.id (FundamentalGroup M x₀)) (curveMap L j) t₂ (t₂ + 1)
    LA.numComponents = 1 ∧ LB.numComponents = 1 ∧
      ((∀ k, LoopRepresents (LA.curve k) (g * h) ∨ LoopRepresents (LA.curve k) (g * h)⁻¹) ∧
          (∀ k, LoopRepresents (LB.curve k) (g * h⁻¹) ∨ LoopRepresents (LB.curve k) (g * h⁻¹)⁻¹) ∨
        (∀ k, LoopRepresents (LA.curve k) (g * h⁻¹) ∨ LoopRepresents (LA.curve k) (g * h⁻¹)⁻¹) ∧
          ∀ k, LoopRepresents (LB.curve k) (g * h) ∨ LoopRepresents (LB.curve k) (g * h)⁻¹) := by
  intro T g h
  set ι := MonoidHom.id (FundamentalGroup M x₀)
  set φ' : C(EuclideanSpace ℝ (Fin 3), M) := ⟨φ, hφ.1.continuous⟩
  obtain ⟨α₂, β₂, α₃, β₃, w₁, w₂, w₃⟩ := exists_isTwoArcLink_triple hφ hL hA hB
  set a := modelPoint (-1) 0 0
  set c := modelPoint 0 (-1) 0
  set d := modelPoint 0 1 0
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hover : overArc (1 / 2) = modelPoint 0 0 (bend 0) := by
    show modelPoint _ _ _ = _
    norm_num
  have hunder : underArc (1 / 2) = 0 := by
    show modelPoint _ _ _ = _
    exact (eq_modelPoint_iff.2 ⟨by norm_num, by norm_num, by norm_num⟩).symm
  -- each arc lies on the component through its middle
  have hon : ∀ {k : Fin L.numComponents} {α : C(ℝ, EuclideanSpace ℝ (Fin 3))} {t : ℝ},
      φ'.comp α '' Icc 0 1 ⊆ L.image → L.curve k t = φ (α (1 / 2)) →
        φ'.comp α '' Icc 0 1 ⊆ range (L.curve k) := fun {k α t} hsub ht => by
    obtain ⟨l, hl⟩ := exists_component L ((nonempty_Icc.2 zero_le_one).image _)
      (isPreconnected_Icc.image _ (φ'.comp α).continuous.continuousOn) hsub
    obtain ⟨u, hu⟩ := hl (mem_image_of_mem _ hhalf)
    obtain rfl := (L.isFramedLinkBand.injective k l t u (ht.trans hu.symm)).1
    exact hl
  have hi := hon (t := t₁) w₁.image_left_subset (h₁.trans (congrArg φ hover.symm))
  have hj := hon (t := t₂) w₁.swap.image_left_subset (h₂.trans (congrArg φ hunder.symm))
  have hd := L.disjoint_range_curve hij
  obtain ⟨Y, hY, -, s₁, hs₁, hT₁⟩ := IsTwoArcLink.exists_outer_of_disjoint (ρ := ι)
    isLoopInvariant_classValue w₁ hi (hd.symm.mono_left hj)
  obtain ⟨Z, hZ, -, s₂, hs₂, hT₂⟩ := IsTwoArcLink.exists_outer_of_disjoint (ρ := ι)
    isLoopInvariant_classValue w₁.swap hj (hd.mono_left hi)
  have hset : ({c, d, a, modelPoint 1 0 0} : Set _) = {a, modelPoint 1 0 0, c, d} := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  rw [hset] at hZ
  obtain ⟨-, hA', hB'⟩ :=
    w₁.linkValue_of_outer (σ := ι) isLoopInvariant_classValue w₂ w₃ hY hZ
  have hpart : partValue ι classValue (Bundle.TotalSpace.proj '' K) L = 1 := by
    classical
    refine Finset.prod_eq_one fun k hk => absurd (Finset.mem_filter.1 hk).2 fun hsub => ?_
    have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    rcases hall k with rfl | rfl
    · exact w₁.notMem_outside (w₁.mapsTo_left hmid) (hsub (hi (mem_image_of_mem _ hhalf)))
    · exact w₁.notMem_outside (w₁.mapsTo_right hmid) (hsub (hj (mem_image_of_mem _ hhalf)))
  rw [hpart, one_mul] at hA' hB'
  set Q := transport ι φ' a (modelPoint 1 0 0) * (transport ι Y 0 1)⁻¹
  set Q' := transport ι φ' a c * transport ι Z 0 1 * transport ι φ' d a with hQ'
  set k₀ := transport ι φ' 0 a with hk₀
  have hg : g = k₀ * transport ι (curveMap L i) s₁ (s₁ + 1) * k₀⁻¹ := by
    have e := (isCircuit_curveMap L i).transport_period_of_arc (ρ := ι) φ' overArc w₁.injOn_left
      hi hhalf (hs₁.trans (congrArg φ' w₁.source_left.symm))
      (h₁.trans (congrArg φ hover.symm))
    rw [w₁.source_left, hover] at e
    change transport ι φ' 0 (modelPoint 0 0 (bend 0)) *
      transport ι (curveMap L i) t₁ (t₁ + 1) *
        transport ι φ' (modelPoint 0 0 (bend 0)) 0 = _
    rw [e, hk₀, transport_inv]
    simp only [mul_assoc, transport_mul]
    rw [← mul_assoc (transport ι φ' 0 _), transport_mul]
  have hh : h = transport ι φ' 0 c * transport ι (curveMap L j) s₂ (s₂ + 1) *
      transport ι φ' c 0 := by
    have e := (isCircuit_curveMap L j).transport_period_of_arc (ρ := ι) φ' underArc w₁.injOn_right
      hj hhalf (hs₂.trans (congrArg φ' w₁.source_right.symm))
      (h₂.trans (congrArg φ hunder.symm))
    rwa [w₁.source_right, hunder] at e
  have hQc : transport ι φ' 0 c * (transport ι φ' c d * (transport ι Z 0 1)⁻¹)⁻¹ *
      transport ι φ' c 0 = k₀ * Q' * k₀⁻¹ := by
    simp only [hQ', hk₀, mul_inv_rev, transport_inv, mul_assoc, transport_mul]
    rw [← mul_assoc (transport ι φ' 0 a), transport_mul]
  have hg' : g = k₀ * Q * k₀⁻¹ ∨ g = k₀ * Q⁻¹ * k₀⁻¹ := by
    rw [hg]
    exact hT₁.imp (fun e => by rw [e]) (fun e => by rw [e])
  have hh' : h = k₀ * Q' * k₀⁻¹ ∨ h = k₀ * Q'⁻¹ * k₀⁻¹ := by
    rcases hT₂ with e | e
    · refine .inr ?_
      rw [← inv_inj, conj_inv, inv_inv, ← hQc, hh, e]
      simp only [mul_inv_rev, transport_inv, mul_assoc]
      rfl
    · exact .inl (by rw [← hQc, hh, e])
  have inv' := isLoopInvariant_undirectedClass (G := FundamentalGroup M x₀)
  have hAB : (undirectedClass (g * h) = undirectedClass (Q'⁻¹ * Q) ∧
        undirectedClass (g * h⁻¹) = undirectedClass (Q' * Q)) ∨
      undirectedClass (g * h⁻¹) = undirectedClass (Q'⁻¹ * Q) ∧
        undirectedClass (g * h) = undirectedClass (Q' * Q) := by
    have e₁ : undirectedClass (Q⁻¹ * Q'⁻¹) = undirectedClass (Q' * Q) := by
      rw [← mul_inv_rev, inv'.inv]
    have e₂ : undirectedClass (Q⁻¹ * Q') = undirectedClass (Q'⁻¹ * Q) := by
      rw [← inv'.inv, mul_inv_rev, inv_inv]
    rcases hg' with eg | eg <;> rcases hh' with eh | eh <;>
      simp only [eg, eh, conj_inv, conj_mul, inv_inv, undirectedClass_conj, e₁, e₂,
        inv'.mul_comm Q, and_self, or_true, true_or]
  rcases hAB with ⟨eA, eB⟩ | ⟨eA, eB⟩
  · obtain ⟨nA, rA⟩ := knot_of_linkValue_eq hA' eA
    obtain ⟨nB, rB⟩ := knot_of_linkValue_eq hB' eB
    exact ⟨nA, nB, .inl ⟨rA, rB⟩⟩
  · obtain ⟨nA, rA⟩ := knot_of_linkValue_eq hA' eA
    obtain ⟨nB, rB⟩ := knot_of_linkValue_eq hB' eB
    exact ⟨nA, nB, .inr ⟨rA, rB⟩⟩

end Canon.Skein
