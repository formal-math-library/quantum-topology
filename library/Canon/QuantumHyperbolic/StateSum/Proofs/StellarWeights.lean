/-
Stellar subdivision of an edge of barycentric weights.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Weights

/-!
# Stellar subdivision of an edge

The midpoint of an edge with ends `a`, `w` becomes the vertex `c`: with `m` the smaller of the
weights at the two ends, the new weights take `m` away at each end and give `2 m` to `c`.  The
simplices through the edge are cut in two, and the others stay.  Vertex maps send `c` to the
midpoint of the values at the ends, and the map of `a` serves for `c`, as the open star of `c` is
that of the edge.

## Main results

* `Manifold3.VertexMaps.exists_stellar`
-/

noncomputable section

open Set

namespace Manifold3

namespace Weights

variable {M : Type*} [TopologicalSpace M] {N : Type*} [DecidableEq N] (W : Weights M N)
  {a w c : N} {p : M} {v : N} {s : Finset N}

/-- The change of the weights for each unit moved to the midpoint: `2` at it, `-1` at the ends. -/
def stellarShift (a w c v : N) : ℝ :=
  (if v = c then 2 else 0) - (if v = a then 1 else 0) - if v = w then 1 else 0

/-- The weight moved to the midpoint: the smaller of those at the two ends. -/
def stellarMass (a w : N) (p : M) : ℝ := min (W.weight a p) (W.weight w p)

/-- The weights after the subdivision. -/
def stellarWeight (a w c v : N) (p : M) : ℝ :=
  W.weight v p + W.stellarMass a w p * stellarShift a w c v

/-- The vertices of positive weight after the subdivision. -/
def stellarCarrier (a w c : N) (p : M) : Finset N :=
  (insert c (W.carrier p)).filter fun v => 0 < W.stellarWeight a w c v p

/-- The simplices after the subdivision. -/
def stellarFaces (a w c : N) : Set (Finset N) :=
  {s | (s ∈ W.faces ∧ ¬{a, w} ⊆ s) ∨
    (c ∈ s ∧ ¬{a, w} ⊆ s.erase c ∧ s.erase c ∪ {a, w} ∈ W.faces)}

variable {W}

/-- Other vertices are not shifted. -/
theorem stellarShift_of_ne (hc : v ≠ c) (ha : v ≠ a) (hw : v ≠ w) : stellarShift a w c v = 0 := by
  simp [stellarShift, hc, ha, hw]

omit [DecidableEq N] in
/-- A new vertex is in no simplex. -/
theorem notMem_face (hc : {c} ∉ W.faces) (hs : s ∈ W.faces) : c ∉ s := fun h =>
  hc (W.mono s hs _ (Finset.singleton_subset_iff.2 h) (Finset.singleton_nonempty c))

omit [DecidableEq N] in
/-- A new vertex has no weight. -/
theorem weight_eq_zero_of_notMem_faces (hc : {c} ∉ W.faces) (p : M) : W.weight c p = 0 :=
  weight_eq_zero (notMem_face hc (W.carrier_mem p))

omit [DecidableEq N] in
/-- The moved weight is not negative. -/
theorem stellarMass_nonneg (a w : N) (p : M) : 0 ≤ W.stellarMass a w p :=
  le_min (W.weight_nonneg a p) (W.weight_nonneg w p)

/-- Either nothing is moved or both ends are in the carrier. -/
theorem stellarMass_cases (a w : N) (p : M) : W.stellarMass a w p = 0 ∨
    a ∈ W.carrier p ∧ w ∈ W.carrier p := by
  by_cases h : a ∈ W.carrier p ∧ w ∈ W.carrier p
  · exact Or.inr h
  · rcases not_and_or.1 h with h | h
    · exact Or.inl (by rw [stellarMass, weight_eq_zero h, min_eq_left (W.weight_nonneg w p)])
    · exact Or.inl (by rw [stellarMass, weight_eq_zero h, min_eq_right (W.weight_nonneg a p)])

/-- The midpoint gets twice the moved weight. -/
theorem stellarWeight_self (hca : c ≠ a) (hcw : c ≠ w) (hc : {c} ∉ W.faces) :
    W.stellarWeight a w c c p = 2 * W.stellarMass a w p := by
  simp [stellarWeight, stellarShift, hca, hcw, weight_eq_zero_of_notMem_faces hc]
  ring

/-- The weights of the old vertices do not grow. -/
theorem stellarWeight_le (hv : v ≠ c) : W.stellarWeight a w c v p ≤ W.weight v p := by
  have h := W.stellarMass_nonneg a w p
  rw [stellarWeight, stellarShift, if_neg hv]
  split_ifs <;> linarith

/-- The new weights are not negative. -/
theorem stellarWeight_nonneg (haw : a ≠ w) (v : N) (p : M) :
    0 ≤ W.stellarWeight a w c v p := by
  have h := W.stellarMass_nonneg a w p
  have h₀ := W.weight_nonneg v p
  rw [stellarWeight, stellarShift]
  by_cases hva : v = a
  · subst hva
    have := min_le_left (W.weight v p) (W.weight w p)
    rw [if_pos rfl, if_neg haw]
    split_ifs <;> (simp only [stellarMass] at *; nlinarith)
  · by_cases hvw : v = w
    · subst hvw
      have := min_le_right (W.weight a p) (W.weight v p)
      rw [if_neg hva, if_pos rfl]
      split_ifs <;> (simp only [stellarMass] at *; nlinarith)
    · rw [if_neg hva, if_neg hvw]
      split_ifs <;> nlinarith

/-- The new carrier consists of the vertices of positive new weight. -/
theorem mem_stellarCarrier :
    v ∈ W.stellarCarrier a w c p ↔ 0 < W.stellarWeight a w c v p := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  rcases eq_or_ne v c with rfl | hv
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (W.mem_carrier.2 (h.trans_le (stellarWeight_le hv)))

/-- Sums over the new carrier are sums over the old one and a correction at the midpoint. -/
theorem sum_stellarCarrier (haw : a ≠ w) (hc : {c} ∉ W.faces) {F : Type*} [AddCommGroup F]
    [Module ℝ F] (f : N → F) (p : M) :
    ∑ v ∈ W.stellarCarrier a w c p, W.stellarWeight a w c v p • f v =
      ∑ v ∈ W.carrier p, W.weight v p • f v +
        W.stellarMass a w p • ((2 : ℝ) • f c - f a - f w) := by
  have h₀ : ∀ v ∈ insert c (W.carrier p), v ∉ W.stellarCarrier a w c p →
      W.stellarWeight a w c v p • f v = 0 := fun v _ hv => by
    rw [le_antisymm (not_lt.1 fun h => hv (mem_stellarCarrier.2 h)) (stellarWeight_nonneg haw v p),
      zero_smul]
  rw [stellarCarrier, Finset.sum_subset (Finset.filter_subset _ _) h₀]
  simp only [stellarWeight, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_insert (notMem_face hc (W.carrier_mem p)),
      weight_eq_zero_of_notMem_faces hc, zero_smul, zero_add]
  · rcases stellarMass_cases (W := W) a w p with h | ⟨ha, hw⟩
    · simp [h]
    · simp only [mul_smul, ← Finset.smul_sum]
      simp only [stellarShift, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem ha),
        if_pos (Finset.mem_insert_of_mem hw)]

/-- The old carrier lies in a new simplex with the two ends. -/
theorem carrier_subset_stellar (hs : W.stellarCarrier a w c p ⊆ s) (hc : {c} ∉ W.faces) :
    W.carrier p ⊆ s.erase c ∪ {a, w} := fun v hv => by
  have hvc : v ≠ c := fun h => notMem_face hc (W.carrier_mem p) (h ▸ hv)
  by_cases hva : v = a
  · simp [hva]
  by_cases hvw : v = w
  · simp [hvw]
  refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hvc, hs (mem_stellarCarrier.2 ?_)⟩)
  rw [stellarWeight, stellarShift_of_ne hvc hva hvw, mul_zero, add_zero]
  exact W.mem_carrier.1 hv

/-- Where nothing is moved the carriers agree. -/
theorem stellarCarrier_eq (h : W.stellarMass a w p = 0) :
    W.stellarCarrier a w c p = W.carrier p := by
  ext v
  rw [mem_stellarCarrier, stellarWeight, h, zero_mul, add_zero, W.mem_carrier]

/-- The new carriers are new simplices. -/
theorem stellarCarrier_mem (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w) (he : {a, w} ∈ W.faces)
    (hc : {c} ∉ W.faces) (p : M) : W.stellarCarrier a w c p ∈ W.stellarFaces a w c := by
  rcases eq_or_lt_of_le (W.stellarMass_nonneg a w p) with h | h
  · refine Or.inl ⟨?_, fun hsub => ?_⟩
    · rw [stellarCarrier_eq h.symm]
      exact W.carrier_mem p
    · rw [stellarCarrier_eq h.symm] at hsub
      have ha := W.mem_carrier.1 (hsub (Finset.mem_insert_self a _))
      have hw := W.mem_carrier.1 (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
      exact (lt_min ha hw).ne h
  · have haw' : a ∈ W.carrier p ∧ w ∈ W.carrier p :=
      (stellarMass_cases a w p).resolve_left h.ne'
    refine Or.inr ⟨mem_stellarCarrier.2 (by rw [stellarWeight_self hca hcw hc]; linarith),
      fun hsub => ?_, W.mono _ (W.carrier_mem p) _ (fun v hv => ?_)
        ⟨a, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩⟩
    · have ha := mem_stellarCarrier.1
        (Finset.mem_erase.1 (hsub (Finset.mem_insert_self a _))).2
      have hw := mem_stellarCarrier.1 (Finset.mem_erase.1
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))).2
      simp only [stellarWeight, stellarShift, if_neg hca.symm, if_neg hcw.symm, if_neg haw,
        if_neg haw.symm, if_pos, stellarMass] at ha hw
      rcases min_choice (W.weight a p) (W.weight w p) with e | e <;> rw [e] at ha hw <;> linarith
    · rcases Finset.mem_union.1 hv with hv | hv
      · exact ((Finset.mem_insert.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hv).2).1).resolve_left
          (Finset.mem_erase.1 hv).1)
      · rcases Finset.mem_insert.1 hv with rfl | hv
        exacts [haw'.1, Finset.mem_singleton.1 hv ▸ haw'.2]

/-- The simplices after the subdivision at a vertex are finitely many. -/
theorem finite_stellarFaces_star (v : N) :
    {s ∈ W.stellarFaces a w c | v ∈ s}.Finite := by
  refine ((W.finite_star v).union (insert c (W.nbr a)).powerset.finite_toSet).subset ?_
  rintro s ⟨h | ⟨-, -, hr⟩, hv⟩
  · exact Or.inl ⟨h.1, hv⟩
  · refine Or.inr (Finset.mem_coe.2 (Finset.mem_powerset.2 fun u hu => ?_))
    rcases eq_or_ne u c with rfl | huc
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (subset_nbr hr
        (Finset.mem_union_right _ (Finset.mem_insert_self a _))
        (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨huc, hu⟩)))

/-- All new weights in a new simplex are those of a point. -/
theorem exists_stellarPoint (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w) (hc : {c} ∉ W.faces)
    (hs : s ∈ W.stellarFaces a w c) (u : N → ℝ) (hu : ∀ v ∈ s, 0 ≤ u v)
    (h1 : ∑ v ∈ s, u v = 1) :
    ∃ p, ∀ v, W.stellarWeight a w c v p = (↑s : Set N).indicator u v := by
  rcases hs with ⟨hsF, hns⟩ | ⟨hcs, hns, hr⟩
  · obtain ⟨p, hp⟩ := W.exists_point s hsF u hu h1
    refine ⟨p, fun v => ?_⟩
    have hm : W.stellarMass a w p = 0 := by
      rcases stellarMass_cases (W := W) a w p with h | ⟨ha, hw⟩
      · exact h
      · refine absurd ?_ hns
        have : ∀ x ∈ W.carrier p, x ∈ s := fun x hx => by
          by_contra hxs
          have h := W.mem_carrier.1 hx
          rw [hp x, indicator_of_notMem (by simpa using hxs)] at h
          exact lt_irrefl _ h
        simpa [Finset.insert_subset_iff] using And.intro (this a ha) (this w hw)
    rw [stellarWeight, hm, zero_mul, add_zero, hp v]
  set U : N → ℝ := (↑s : Set N).indicator u
  have hU : ∀ v, 0 ≤ U v := fun v => indicator_nonneg (fun x hx => hu x (by simpa using hx)) v
  set r := s.erase c ∪ {a, w}
  have hcr : c ∉ r := notMem_face hc hr
  let z : N → ℝ := fun v => U v - U c / 2 * stellarShift a w c v
  have hzoff : ∀ v ∉ r, z v = 0 := fun v hv => by
    rcases eq_or_ne v c with rfl | hvc
    · simp only [z, stellarShift, if_neg hca, if_neg hcw, ↓reduceIte]
      ring
    · have ha : v ≠ a := fun h => hv (by simp [r, h])
      have hw : v ≠ w := fun h => hv (by simp [r, h])
      have hvs : v ∉ s := fun h => hv (by simp [r, hvc, h])
      simp [z, stellarShift_of_ne hvc ha hw, U, indicator_of_notMem, hvs]
  have hz : ∀ v ∈ r, 0 ≤ z v := fun v hv => by
    have hvc : v ≠ c := fun h => hcr (h ▸ hv)
    have := hU v
    have := hU c
    simp only [z, stellarShift, if_neg hvc]
    split_ifs <;> linarith
  have hsum : ∑ v ∈ r, z v = 1 := by
    have h2 : ∑ v ∈ r, stellarShift a w c v = -2 := by
      simp only [stellarShift, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_neg hcr]
      rw [if_pos (by simp [r]), if_pos (by simp [r])]
      norm_num
    have h3 : ∑ v ∈ r, U v = ∑ v ∈ s.erase c, u v := by
      rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := {a, w})) fun v hv hv' => ?_]
      · exact Finset.sum_congr rfl fun v hv =>
          indicator_of_mem (Finset.mem_coe.2 (Finset.mem_erase.1 hv).2) u
      · refine indicator_of_notMem (fun h => hv' (Finset.mem_erase.2 ⟨?_, h⟩)) u
        exact fun h => hcr (h ▸ hv)
    have h4 : u c + ∑ v ∈ s.erase c, u v = 1 := (Finset.add_sum_erase _ _ hcs).trans h1
    simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, h3]
    rw [show U c = u c from indicator_of_mem (Finset.mem_coe.2 hcs) u]
    linarith
  obtain ⟨p, hp⟩ := W.exists_point r hr z hz hsum
  have hp' : ∀ v, W.weight v p = z v := fun v => by
    by_cases hv : v ∈ r
    · rw [hp, indicator_of_mem (Finset.mem_coe.2 hv)]
    · rw [hp, indicator_of_notMem (by simpa using hv), hzoff v hv]
  refine ⟨p, fun v => ?_⟩
  have hm : W.stellarMass a w p = U c / 2 := by
    have hend : U a = 0 ∨ U w = 0 := by
      by_contra! h
      refine hns (Finset.insert_subset_iff.2 ⟨?_, Finset.singleton_subset_iff.2 ?_⟩) <;>
        refine Finset.mem_erase.2 ⟨?_, ?_⟩
      exacts [hca.symm, Finset.mem_coe.1 (mem_of_indicator_ne_zero h.1), hcw.symm,
        Finset.mem_coe.1 (mem_of_indicator_ne_zero h.2)]
    have hUa := hU a
    have hUw := hU w
    rw [stellarMass, hp', hp']
    simp only [z, stellarShift, if_neg hca.symm, if_neg hcw.symm, if_neg haw, if_neg haw.symm,
      if_pos]
    rcases hend with h | h
    · rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right (by linarith)]
      linarith
  show W.weight v p + W.stellarMass a w p * stellarShift a w c v = U v
  rw [hp', hm]
  simp only [z]
  ring

variable (W)

/-- The weights with the edge of `a` and `w` subdivided at the new vertex `c`. -/
def stellar (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w) (he : {a, w} ∈ W.faces)
    (hc : {c} ∉ W.faces) : Weights M N where
  faces := W.stellarFaces a w c
  nonempty s hs := by
    rcases hs with h | h
    exacts [W.nonempty s h.1, ⟨c, h.1⟩]
  mono s hs t hts ht := by
    rcases hs with ⟨hs, hn⟩ | ⟨-, hn, hr⟩
    · exact Or.inl ⟨W.mono s hs t hts ht, fun h => hn (h.trans hts)⟩
    · have hsub : t.erase c ⊆ s.erase c := Finset.erase_subset_erase c hts
      by_cases hct : c ∈ t
      · exact Or.inr ⟨hct, fun h => hn (h.trans hsub), W.mono _ hr _
          (Finset.union_subset_union_left hsub)
          ⟨a, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩⟩
      · rw [Finset.erase_eq_of_notMem hct] at hsub
        exact Or.inl ⟨W.mono _ hr t (hsub.trans Finset.subset_union_left) ht,
          fun h => hn (h.trans hsub)⟩
  weight := W.stellarWeight a w c
  continuous_weight v := (W.continuous_weight v).add
    (((W.continuous_weight a).min (W.continuous_weight w)).mul continuous_const)
  weight_nonneg v p := stellarWeight_nonneg haw v p
  carrier := W.stellarCarrier a w c
  mem_carrier := mem_stellarCarrier
  carrier_mem := stellarCarrier_mem haw hca hcw he hc
  sum_carrier p := by
    have h := sum_stellarCarrier haw hc (fun _ => (1 : ℝ)) p
    simp only [smul_eq_mul, mul_one, W.sum_carrier] at h
    rw [h]
    ring
  eq_of_weight p q h := W.eq_of_weight p q fun v => by
    have hm : W.stellarMass a w p = W.stellarMass a w q := by
      have := h c
      rw [stellarWeight_self hca hcw hc, stellarWeight_self hca hcw hc] at this
      linarith
    simpa [stellarWeight, hm] using h v
  exists_point s hs u hu h1 := exists_stellarPoint haw hca hcw hc hs u hu h1
  finite_star := finite_stellarFaces_star
  isCompact_face s hs := by
    obtain ⟨r, hr, hsub⟩ : ∃ r ∈ W.faces,
        {p | W.stellarCarrier a w c p ⊆ s} ⊆ W.closedFace r := by
      rcases hs with ⟨hs, -⟩ | ⟨-, -, hr⟩
      · refine ⟨s, hs, fun p hp => ?_⟩
        have hm : W.stellarMass a w p = 0 := le_antisymm (not_lt.1 fun h => notMem_face hc hs
          (hp (mem_stellarCarrier.2 (by rw [stellarWeight_self hca hcw hc]; linarith))))
          (W.stellarMass_nonneg a w p)
        rwa [mem_ofPred_eq, stellarCarrier_eq hm] at hp
      · exact ⟨_, hr, fun p hp => carrier_subset_stellar hp hc⟩
    have heq : {p | W.stellarCarrier a w c p ⊆ s} =
        ⋂ v ∈ (↑s : Set N)ᶜ, {p | W.stellarWeight a w c v p ≤ 0} := by
      ext p
      simp only [mem_iInter₂, mem_compl_iff, Finset.mem_coe, mem_ofPred_eq]
      exact ⟨fun h v hv => not_lt.1 fun h' => hv (h (mem_stellarCarrier.2 h')),
        fun h v hv => by_contra fun hvs => (h v hvs).not_gt (mem_stellarCarrier.1 hv)⟩
    refine (W.isCompact_face r hr).of_isClosed_subset (heq ▸ ?_) hsub
    exact isClosed_biInter fun v _ => isClosed_le ((W.continuous_weight v).add
      (((W.continuous_weight a).min (W.continuous_weight w)).mul continuous_const))
      continuous_const

end Weights

namespace VertexMaps

open Weights

variable {M : Type*} [TopologicalSpace M] {N : Type*} [DecidableEq N] {W : Weights M N}
  {a w c : N}

/-- **Stellar subdivision of an edge**: weights with vertex maps in which a new vertex cuts the
edge in two, and the simplices off the edge stay. -/
theorem exists_stellar (P : VertexMaps W) (haw : a ≠ w) (he : {a, w} ∈ W.faces)
    (hc : {c} ∉ W.faces) :
    ∃ (W' : Weights M N) (_ : VertexMaps W'),
      (∀ s : Finset N, s ∈ W'.faces ↔ (s ∈ W.faces ∧ ¬{a, w} ⊆ s) ∨
        (c ∈ s ∧ ¬{a, w} ⊆ s.erase c ∧ s.erase c ∪ {a, w} ∈ W.faces)) ∧
      (W.faces.Finite → W'.faces.Finite) ∧
      ∀ e ∈ W.faces, ¬{a, w} ⊆ e → W'.closedFace e = W.closedFace e := by
  have hca : c ≠ a := fun h => notMem_face hc he (by simp [h])
  have hcw : c ≠ w := fun h => notMem_face hc he (by simp [h])
  let pos' : N → N → EuclideanSpace ℝ (Fin 3) := fun u v =>
    if v = c then (2 : ℝ)⁻¹ • (P.pos u a + P.pos u w) else P.pos u v
  have key : ∀ u p, p ∈ W.openStar {u} →
      ∑ v ∈ W.stellarCarrier a w c p, W.stellarWeight a w c v p • pos' u v =
        W.linearMapAt (P.pos u) u p := fun u p hp => by
    rw [sum_stellarCarrier haw hc, linearMapAt_eq_carrier _ hp]
    have hmid : (2 : ℝ) • pos' u c - pos' u a - pos' u w = 0 := by
      simp only [pos', if_neg hca.symm, if_neg hcw.symm, ↓reduceIte, smul_smul]
      norm_num
    rw [hmid, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvc : v ≠ c := by
      rintro rfl
      exact notMem_face hc (W.carrier_mem p) hv
    simp only [pos', if_neg hvc]
  refine ⟨W.stellar haw hca hcw he hc,
    { pos := fun u => pos' (if u = c then a else u), injOn := fun u => ?_ },
    fun s => Iff.rfl, fun hF => ?_, fun e he' hn => ?_⟩
  · have hstar : ∀ p ∈ (W.stellar haw hca hcw he hc).openStar {u},
        p ∈ W.openStar {if u = c then a else u} := fun p hp => by
      rw [mem_openStar_singleton] at hp ⊢
      split_ifs with h
      · subst h
        change 0 < W.stellarWeight a w u u p at hp
        rw [stellarWeight_self hca hcw hc] at hp
        have := min_le_left (W.weight a p) (W.weight w p)
        simp only [stellarMass] at hp
        linarith
      · exact hp.trans_le (stellarWeight_le h)
    intro p hp q hq hpq
    rw [linearMapAt_eq_carrier _ hp, linearMapAt_eq_carrier _ hq] at hpq
    refine P.injOn _ (hstar p hp) (hstar q hq) ?_
    rw [← key _ p (hstar p hp), ← key _ q (hstar q hq)]
    exact hpq
  · refine (hF.union (insert c (W.nbr a)).powerset.finite_toSet).subset ?_
    rintro s (h | ⟨-, -, hr⟩)
    · exact Or.inl h.1
    · refine Or.inr (Finset.mem_coe.2 (Finset.mem_powerset.2 fun x hx => ?_))
      rcases eq_or_ne x c with rfl | hxc
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (subset_nbr hr
          (Finset.mem_union_right _ (Finset.mem_insert_self a _))
          (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxc, hx⟩)))
  · ext p
    simp only [mem_closedFace]
    change W.stellarCarrier a w c p ⊆ e ↔ _
    have hm : W.carrier p ⊆ e ∨ W.stellarCarrier a w c p ⊆ e → W.stellarMass a w p = 0 := by
      rintro (h | h)
      · exact (stellarMass_cases a w p).resolve_right fun h' =>
          hn (Finset.insert_subset_iff.2 ⟨h h'.1, Finset.singleton_subset_iff.2 (h h'.2)⟩)
      · refine le_antisymm (not_lt.1 fun h' => notMem_face hc he'
          (h (mem_stellarCarrier.2 ?_))) (W.stellarMass_nonneg a w p)
        rw [stellarWeight_self hca hcw hc]
        linarith
    exact ⟨fun h => stellarCarrier_eq (hm (Or.inr h)) ▸ h,
      fun h => (stellarCarrier_eq (hm (Or.inl h))).symm ▸ h⟩

end VertexMaps

end Manifold3

end
