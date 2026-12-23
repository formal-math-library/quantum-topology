import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanPair
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Loops about an arc through a point

Let a set `S` lie in two contractible sets missing a point, both in a contractible set, and let
the loops in `S` be multiples of one of them. A chain whose boundary is the difference of fillings
of a loop in the two sets measures the loop by its class at the point. The model is an open slab
of `ℝ × ℂ` with the axis removed and with the two closed halves of the axis at a point removed.

## Main definitions

* `Canon.IsHalvesFilling`: the boundary of the chain is the difference of two such fillings.

## Main results

* `Canon.IsHalvesFilling.eval_eq`: values of cocycles on loops compare as the classes do.
-/

noncomputable section

open Set Metric

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- In a contractible set the cycles of positive degree bound. -/
theorem exists_boundary_eq_of_mem_contractible {A : Set X} [ContractibleSpace A] {n : ℕ}
    {z : singularChains X (n + 1)} (hz : z ∈ chainsWithin A (n + 1))
    (hb : singularBoundary X n z = 0) :
    ∃ w ∈ chainsWithin A (n + 2), singularBoundary X (n + 1) w = z := by
  obtain ⟨z', rfl⟩ := exists_pushChain_eq hz
  have := subsingleton_reducedHomology_of_contractible (X := A) (n := n + 1)
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 (Subsingleton.elim
    (reducedClass (⟨z', mem_reducedCycles_of_pushChain hb⟩ : reducedCycles A (n + 1))) 0)
  exact ⟨pushChain (subtypeInclusion A) _ w, pushChain_mem _ (fun p ↦ p.2) _, by
    rw [← pushChain_singularBoundary, hw]⟩

/-- Where first reduced homology is cyclic, loops are multiples of one of them up to boundaries. -/
theorem exists_generator_within {S : Set X} (hS : IsAddCyclic (ReducedHomology S 1)) :
    ∃ G ∈ chainsWithin S 1, singularBoundary X 0 G = 0 ∧ ∀ z ∈ chainsWithin S 1,
      singularBoundary X 0 z = 0 →
        ∃ m : ℤ, ∃ w ∈ chainsWithin S 2, z = m • G + singularBoundary X 1 w := by
  obtain ⟨g, hg⟩ := hS.exists_zsmul_surjective
  obtain ⟨G, rfl⟩ := reducedClass_surjective g
  refine ⟨pushChain (subtypeInclusion S) 1 G.1, pushChain_mem _ (fun p ↦ p.2) _, ?_,
    fun z hz hb ↦ ?_⟩
  · rw [← pushChain_singularBoundary, show singularBoundary S 0 G.1 = 0 from G.2, map_zero]
  · obtain ⟨z', rfl⟩ := exists_pushChain_eq hz
    let Z : reducedCycles S 1 := ⟨z', mem_reducedCycles_of_pushChain hb⟩
    obtain ⟨m, hm⟩ := hg (reducedClass Z)
    have h : reducedClass (Z - m • G) = 0 := by
      rw [map_sub, map_zsmul]
      exact sub_eq_zero.2 hm.symm
    obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 h
    refine ⟨m, pushChain (subtypeInclusion S) 2 w, pushChain_mem _ (fun p ↦ p.2) _, ?_⟩
    rw [← pushChain_singularBoundary, hw, ← map_zsmul, ← map_add]
    congr 1
    simp [Z]

/-- The boundary of `J`, a chain of `U`, is the difference of fillings of the loop `L` in `S₁`
and in `S₂`. -/
def IsHalvesFilling (U S₁ S₂ : Set X) (L : singularChains X 1) (J : singularChains X 3) : Prop :=
  J ∈ chainsWithin U 3 ∧ ∃ P₁ ∈ chainsWithin S₁ 2, ∃ P₂ ∈ chainsWithin S₂ 2,
    singularBoundary X 1 P₁ = L ∧ singularBoundary X 1 P₂ = L ∧
      singularBoundary X 2 J = P₁ - P₂

variable {U S₁ S₂ S : Set X} {L L' : singularChains X 1} {J J' : singularChains X 3}

theorem IsHalvesFilling.add (h : IsHalvesFilling U S₁ S₂ L J)
    (h' : IsHalvesFilling U S₁ S₂ L' J') : IsHalvesFilling U S₁ S₂ (L + L') (J + J') := by
  obtain ⟨hJ, P, hP, Q, hQ, e₁, e₂, e₃⟩ := h
  obtain ⟨hJ', P', hP', Q', hQ', e₁', e₂', e₃'⟩ := h'
  refine ⟨add_mem hJ hJ', P + P', add_mem hP hP', Q + Q', add_mem hQ hQ', ?_, ?_, ?_⟩
  · rw [map_add, e₁, e₁']
  · rw [map_add, e₂, e₂']
  · rw [map_add, e₃, e₃']
    abel

theorem IsHalvesFilling.zsmul (h : IsHalvesFilling U S₁ S₂ L J) (k : ℤ) :
    IsHalvesFilling U S₁ S₂ (k • L) (k • J) := by
  obtain ⟨hJ, P, hP, Q, hQ, e₁, e₂, e₃⟩ := h
  refine ⟨zsmul_mem hJ k, k • P, zsmul_mem hP k, k • Q, zsmul_mem hQ k, ?_, ?_, ?_⟩
  · rw [map_zsmul, e₁]
  · rw [map_zsmul, e₂]
  · rw [map_zsmul, e₃, zsmul_sub]

variable [ContractibleSpace U] [ContractibleSpace S₁] [ContractibleSpace S₂]

/-- When the loop bounds in the intersection, the chain is null away from a point missing from
both sets. -/
theorem IsHalvesFilling.isNullAway (h₁ : S₁ ⊆ U) (h₂ : S₂ ⊆ U) {q : X} (q₁ : q ∉ S₁) (q₂ : q ∉ S₂)
    (h : IsHalvesFilling U S₁ S₂ L J) {w : singularChains X 2}
    (hw : w ∈ chainsWithin (S₁ ∩ S₂) 2) (hL : singularBoundary X 1 w = L) :
    IsNullAway {q} J := by
  obtain ⟨hJ, P, hP, Q, hQ, e₁, e₂, e₃⟩ := h
  obtain ⟨R, hR, eR⟩ := exists_boundary_eq_of_mem_contractible
    (sub_mem hP (chainsWithin_mono inter_subset_left hw)) (by rw [map_sub, e₁, hL, sub_self])
  obtain ⟨T, hT, eT⟩ := exists_boundary_eq_of_mem_contractible
    (sub_mem hQ (chainsWithin_mono inter_subset_right hw)) (by rw [map_sub, e₂, hL, sub_self])
  obtain ⟨W, -, eW⟩ := exists_boundary_eq_of_mem_contractible (A := U) (z := J - R + T)
    (add_mem (sub_mem hJ (chainsWithin_mono h₁ hR)) (chainsWithin_mono h₂ hT))
    (by rw [map_add, map_sub, e₃, eR, eT]; abel)
  refine ⟨W, ?_⟩
  rw [eW, show J - (J - R + T) = R - T by abel]
  exact sub_mem (chainsWithin_mono (fun p hp hpq ↦ q₁ ((show p = q from hpq) ▸ hp)) hR)
    (chainsWithin_mono (fun p hp hpq ↦ q₂ ((show p = q from hpq) ▸ hp)) hT)

/-- Values of a homomorphism killing boundaries in `S` on two loops of `S` are in the ratio of
their classes at the point, when the second class is a unit multiple of one of infinite order. -/
theorem IsHalvesFilling.eval_eq (h₁ : S₁ ⊆ U) (h₂ : S₂ ⊆ U) {q : X} (q₁ : q ∉ S₁) (q₂ : q ∉ S₂)
    (hS₁ : S ⊆ S₁) (hS₂ : S ⊆ S₂) (hS : IsAddCyclic (ReducedHomology S 1))
    (hLS : L ∈ chainsWithin S 1) (hLb : singularBoundary X 0 L = 0)
    (hLS' : L' ∈ chainsWithin S 1) (hLb' : singularBoundary X 0 L' = 0)
    (h : IsHalvesFilling U S₁ S₂ L J) (h' : IsHalvesFilling U S₁ S₂ L' J')
    {c : singularChains X 3} (hc : ∀ a : ℤ, IsNullAway {q} (a • c) → a = 0) {k s : ℤ}
    (hs : s * s = 1) (hJ : IsNullAway {q} (J - k • c)) (hJ' : IsNullAway {q} (J' - s • c))
    (f : singularChains X 1 →+ ℤ)
    (hf : ∀ w ∈ chainsWithin S 2, f (singularBoundary X 1 w) = 0) :
    f L = k * s * f L' := by
  have hSS : S ⊆ S₁ ∩ S₂ := subset_inter hS₁ hS₂
  obtain ⟨G, -, -, hG⟩ := exists_generator_within hS
  obtain ⟨m, w, hw, rfl⟩ := hG L hLS hLb
  obtain ⟨l, w', hw', rfl⟩ := hG L' hLS' hLb'
  have hn := ((h.zsmul l).add (h'.zsmul (-m))).isNullAway h₁ h₂ q₁ q₂
    (w := l • w + (-m) • w')
    (chainsWithin_mono hSS (add_mem (zsmul_mem hw l) (zsmul_mem hw' (-m))))
    (by rw [map_add, map_zsmul, map_zsmul, zsmul_add, zsmul_add, ← mul_zsmul, ← mul_zsmul,
          add_add_add_comm, ← add_zsmul, show l * m + -m * l = 0 by ring, zero_zsmul, zero_add])
  have hrel : l * k + -m * s = 0 := hc _ (by
    have h0 := (hn.sub (IsNullAway.zsmul hJ l)).sub (IsNullAway.zsmul hJ' (-m))
    convert h0 using 1
    simp only [zsmul_sub, add_zsmul, mul_zsmul]
    abel)
  have hm : m = l * k * s := by
    calc m = m * (s * s) := by rw [hs, mul_one]
      _ = l * k * s := by linear_combination (-s) * hrel
  simp only [map_add, map_zsmul, hf w hw, hf w' hw', add_zero, smul_eq_mul, hm]
  ring

section Slab

variable {I : Set ℝ} (hI : Convex ℝ I)

/-- The slab with the axis removed. -/
def slabOffAxis (I : Set ℝ) : Set (ℝ × ℂ) :=
  I ×ˢ {0}ᶜ

/-- The slab with one closed half of the axis at `x` removed; the other half has the sign of
`δ`. -/
def slabOffHalf (I : Set ℝ) (x δ : ℝ) : Set (ℝ × ℂ) :=
  (I ×ˢ univ) ∩ {p | p.2 ≠ 0 ∨ 0 < δ * (p.1 - x)}

theorem slabOffAxis_subset_slabOffHalf {x δ : ℝ} : slabOffAxis I ⊆ slabOffHalf I x δ :=
  fun _ hp ↦ ⟨⟨hp.1, mem_univ _⟩, Or.inl hp.2⟩

include hI in
/-- The slab without one half of the axis is star-shaped about the points of the other half. -/
theorem starConvex_slabOffHalf {x δ a : ℝ} (ha : a ∈ I) (hpos : 0 < δ * (a - x)) :
    StarConvex ℝ ((a, 0) : ℝ × ℂ) (slabOffHalf I x δ) := by
  rintro ⟨p, z⟩ ⟨⟨hp, -⟩, h⟩ u v hu hv huv
  refine ⟨⟨?_, mem_univ _⟩, ?_⟩
  · exact hI ha hp hu hv huv
  · rcases hv.eq_or_lt with rfl | hv'
    · right
      simp [show u = 1 by linarith, hpos]
    rcases h with h | h
    · left
      simp [hv'.ne', h]
    · right
      show 0 < δ * (u * a + v * p - x)
      rw [show δ * (u * a + v * p - x) = u * (δ * (a - x)) + v * (δ * (p - x)) by
        linear_combination (δ * x) * huv]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu hpos.le) (mul_pos hv' h)

include hI in
/-- The slab without one half of the axis is contractible. -/
theorem contractibleSpace_slabOffHalf {x δ a : ℝ} (ha : a ∈ I) (hpos : 0 < δ * (a - x)) :
    ContractibleSpace (slabOffHalf I x δ) :=
  (starConvex_slabOffHalf hI ha hpos).contractibleSpace
    ⟨(a, 0), ⟨ha, mem_univ _⟩, Or.inr hpos⟩

include hI in
/-- The first reduced homology of the slab without the axis is cyclic. -/
theorem isAddCyclic_slabOffAxis {a : ℝ} (ha : a ∈ I) :
    IsAddCyclic (ReducedHomology (slabOffAxis I) 1) := by
  let i : C(sphere (0 : ℂ) 1, slabOffAxis I) :=
    ⟨fun u ↦ ⟨(a, (u : ℂ)), ha, ne_zero_of_mem_unit_sphere u⟩, by fun_prop⟩
  have hne : ∀ p : slabOffAxis I, (p : ℝ × ℂ).2 ≠ 0 := fun p ↦ p.2.2
  let r : C(slabOffAxis I, sphere (0 : ℂ) 1) := (unitSphereRetraction ℂ).comp
    ⟨fun p ↦ ⟨(p : ℝ × ℂ).2, hne p⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  have hh : (i.comp r).Homotopic (ContinuousMap.id _) := by
    have hpos : ∀ q : unitInterval × slabOffAxis I,
        0 < (1 - (q.1 : ℝ)) * ‖(q.2 : ℝ × ℂ).2‖⁻¹ + q.1 := fun q ↦ by
      have h := inv_pos.2 (norm_pos_iff.2 (hne q.2))
      rcases q.1.2.1.eq_or_lt with ht | ht
      · simp [← ht, hne q.2]
      · linarith [mul_nonneg (sub_nonneg.2 q.1.2.2) h.le]
    have hc : Continuous fun q : unitInterval × slabOffAxis I ↦ ‖(q.2 : ℝ × ℂ).2‖⁻¹ :=
      (by fun_prop : Continuous fun q : unitInterval × slabOffAxis I ↦ ‖(q.2 : ℝ × ℂ).2‖).inv₀
        fun q ↦ norm_ne_zero_iff.2 (hne q.2)
    refine ⟨{ toFun := fun q ↦ ⟨((1 - (q.1 : ℝ)) * a + q.1 * (q.2 : ℝ × ℂ).1,
        ((1 - (q.1 : ℝ)) * ‖(q.2 : ℝ × ℂ).2‖⁻¹ + q.1) • (q.2 : ℝ × ℂ).2),
        hI ha q.2.2.1 (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel 1 _),
        smul_ne_zero (hpos q).ne' (hne q.2)⟩
              continuous_toFun := Continuous.subtype_mk (by fun_prop) _
              map_zero_left := fun p ↦ Subtype.ext ?_
              map_one_left := fun p ↦ Subtype.ext (by simp) }⟩
    simp [i, r, coe_unitSphereRetraction]
  obtain ⟨e⟩ := (reducedHomology_sphere 1 ℂ Complex.finrank_real_complex).1
  refine isAddCyclic_of_surjective ((reducedMap i 1).comp e.symm.toAddMonoidHom) fun u ↦
    ⟨e (reducedMap r 1 u), ?_⟩
  show reducedMap i 1 (e.symm (e _)) = u
  rw [e.symm_apply_apply, ← reducedMap_comp, reducedMap_eq_of_homotopic hh, reducedMap_id]

end Slab

end Canon

end
