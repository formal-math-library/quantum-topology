/-
Flips of triangulated cones of dimension four and their traces on the facets.
-/
import Canon.Lemmas.SpineCalculus.Filling.Flip

/-!
# Flips of triangulated cones of dimension four

Two simplices on a common facet are exchanged for three round the segment of their apexes, or two
diagonals of a flat quadrilateral are exchanged under one apex or two. The first kind of flip
leaves the triangulation of every facet alone; the second changes it only on a facet that contains
the quadrilateral, and there by the flip of the diagonal.

## Main definitions

* `SpineCalculus.CellFlips.IsTwoThree`, `SpineCalculus.CellFlips.IsTwoTwo`: the flips.

## Main results

* `SpineCalculus.CellFlips.IsTwoThree.faceTrace_eq`
* `SpineCalculus.CellFlips.IsTwoTwo.faceTrace_eq`,
  `SpineCalculus.CellFlips.IsTwoTwo.isFlip_faceTrace`
-/

noncomputable section

open Finset
open SpineCalculus.Filling

namespace SpineCalculus.CellFlips

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V] (w : ι → V)

/-- The simplices with apexes `a`, `b` on the triangle `c₀ c₁ c₂` are exchanged for the three
round the segment `ab`. -/
def IsTwoThree (T T' : Finset (Finset ι)) : Prop :=
  ∃ (a b c₀ c₁ c₂ : ι) (α β γ₀ γ₁ γ₂ : ℝ) (S : Finset (Finset ι)),
    List.Nodup [a, b, c₀, c₁, c₂] ∧ 0 < α ∧ 0 < β ∧ 0 < γ₀ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      α • w a + β • w b = γ₀ • w c₀ + γ₁ • w c₁ + γ₂ • w c₂ ∧
      T = S ∪ {{a, c₀, c₁, c₂}, {b, c₀, c₁, c₂}} ∧
      T' = S ∪ {{a, b, c₁, c₂}, {a, b, c₀, c₂}, {a, b, c₀, c₁}} ∧
      Disjoint S {{a, c₀, c₁, c₂}, {b, c₀, c₁, c₂}} ∧
      Disjoint S {{a, b, c₁, c₂}, {a, b, c₀, c₂}, {a, b, c₀, c₁}}

/-- The simplices over the triangles. -/
def coneOn (Q : Finset ι) (P : Finset (Finset ι)) : Finset (Finset ι) :=
  Q.biUnion fun r => P.image (insert r)

/-- The diagonal `q 0 q 2` of a flat quadrilateral is exchanged for `q 1 q 3` under the apexes
`Q`: one apex with all of `A` on its side, or two on opposite sides. -/
structure IsTwoTwo (A : Finset ι) (q : Fin 4 → ι) (Q : Finset ι) (T T' : Finset (Finset ι)) :
    Prop where
  injective : Function.Injective q
  ratio : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
    w (q 3) = α • w (q 0) - β • w (q 1) + γ • w (q 2)
  apexes : ∃ φ : V →ₗ[ℝ] ℝ, (∀ i, φ (w (q i)) = 0) ∧
    ((∃ r, Q = {r} ∧ 0 < φ (w r) ∧ ∀ i ∈ A, 0 ≤ φ (w i)) ∨
      ∃ r r', Q = {r, r'} ∧ 0 < φ (w r) ∧ φ (w r') < 0)
  rest : ∃ S, Disjoint S (coneOn Q (oldPair q)) ∧ Disjoint S (coneOn Q (newPair q)) ∧
    T = S ∪ coneOn Q (oldPair q) ∧ T' = S ∪ coneOn Q (newPair q)

variable {w} {A F t : Finset ι} {T T' : Finset (Finset ι)} {q : Fin 4 → ι} {Q : Finset ι}
  {φ : V →ₗ[ℝ] ℝ}

/-- The simplices over the triangles, by members. -/
theorem mem_coneOn {P : Finset (Finset ι)} {s : Finset ι} :
    s ∈ coneOn Q P ↔ ∃ r ∈ Q, ∃ t ∈ P, insert r t = s := by
  simp [coneOn]

omit [DecidableEq ι] in
/-- A simplex has a vertex off a facet. -/
theorem exists_notMem (hT : IsConeTriangulation w A T)
    (h4 : Module.finrank ℝ (Submodule.span ℝ (w '' (A : Set ι))) = 4)
    (h3 : Module.finrank ℝ (Submodule.span ℝ (w '' (F : Set ι))) = 3) {s : Finset ι} (hs : s ∈ T) :
    ∃ a ∈ s, a ∉ F := by
  by_contra! hsub
  have hspan := hT.span_eq s hs
  have : FiniteDimensional ℝ (Submodule.span ℝ (w '' (F : Set ι))) :=
    FiniteDimensional.span_of_finite ℝ (F.finite_toSet.image w)
  have hle := Submodule.finrank_mono (R := ℝ) (Submodule.span_mono (Set.image_mono hsub) :
    Submodule.span ℝ (w '' (s : Set ι)) ≤ Submodule.span ℝ (w '' (F : Set ι)))
  rw [hspan, h4, h3] at hle
  omega

/-- The triangles of a facet are the triples of it in a simplex. -/
theorem mem_faceTrace_iff (hT : IsConeTriangulation w A T)
    (h4 : Module.finrank ℝ (Submodule.span ℝ (w '' (A : Set ι))) = 4)
    (h3 : Module.finrank ℝ (Submodule.span ℝ (w '' (F : Set ι))) = 3) :
    t ∈ faceTrace w F T ↔ t ⊆ F ∧ t.card = 3 ∧ ∃ s ∈ T, t ⊆ s := by
  have hrank : ∀ {s u : Finset ι}, s ∈ T → u ⊆ s →
      Module.finrank ℝ (Submodule.span ℝ (w '' (u : Set ι))) = u.card := fun {s u} hs hu => by
    have := finrank_span_eq_card ((hT.indep s hs).mono (coe_subset.2 hu)).linearIndependent
    rw [← Set.image_eq_range w (u : Set ι)] at this
    simpa using this
  simp only [faceTrace, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hspan⟩
    refine ⟨inter_subset_right, ?_, s, hs, inter_subset_left⟩
    rw [← hrank hs inter_subset_left, hspan, h3]
  · rintro ⟨htF, hcard, s, hs, hts⟩
    obtain ⟨a, ha, haF⟩ := exists_notMem hT h4 h3 hs
    have hsub : s ∩ F ⊆ s.erase a := fun i hi => by
      obtain ⟨hi, hiF⟩ := mem_inter.1 hi
      exact mem_erase.2 ⟨fun e => haF (e ▸ hiF), hi⟩
    have he : t = s ∩ F := eq_of_subset_of_card_le (subset_inter hts htF) (by
      have := card_le_card hsub
      rw [card_erase_of_mem ha, hT.card_eq hs, h4] at this
      omega)
    refine ⟨⟨s, hs, he.symm⟩, ?_⟩
    have : FiniteDimensional ℝ (Submodule.span ℝ (w '' (F : Set ι))) :=
      FiniteDimensional.span_of_finite ℝ (F.finite_toSet.image w)
    exact Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono (coe_subset.2 htF)))
      (by rw [hrank hs hts, h3, hcard])

/-- Two exchanged families with the same triples on a facet have equal traces there. -/
theorem faceTrace_union_eq {S X Y : Finset (Finset ι)} (hX : IsConeTriangulation w A (S ∪ X))
    (hY : IsConeTriangulation w A (S ∪ Y))
    (h4 : Module.finrank ℝ (Submodule.span ℝ (w '' (A : Set ι))) = 4)
    (h3 : Module.finrank ℝ (Submodule.span ℝ (w '' (F : Set ι))) = 3)
    (hiff : ∀ t : Finset ι, t ⊆ F → t.card = 3 → ((∃ s ∈ X, t ⊆ s) ↔ ∃ s ∈ Y, t ⊆ s)) :
    faceTrace w F (S ∪ X) = faceTrace w F (S ∪ Y) := by
  ext t
  rw [mem_faceTrace_iff hX h4 h3, mem_faceTrace_iff hY h4 h3]
  refine and_congr_right fun htF => and_congr_right fun hc => ?_
  simp only [mem_union, or_and_right, exists_or, hiff t htF hc]

variable (h4 : Module.finrank ℝ (Submodule.span ℝ (w '' (A : Set ι))) = 4)
  (h3 : Module.finrank ℝ (Submodule.span ℝ (w '' (F : Set ι))) = 3)
  (hnonneg : ∀ a ∈ A, 0 ≤ φ (w a)) (hzero : ∀ a ∈ A, φ (w a) = 0 ↔ a ∈ F)

include h4 h3 hnonneg hzero

/-- **A flip between two and three simplices keeps the triangulation of every facet.** -/
theorem IsTwoThree.faceTrace_eq (hf : IsTwoThree w T T') (hT : IsConeTriangulation w A T)
    (hT' : IsConeTriangulation w A T') : faceTrace w F T = faceTrace w F T' := by
  obtain ⟨a, b, c₀, c₁, c₂, α, β, γ₀, γ₁, γ₂, S, hnd, hα, hβ, hγ₀, hγ₁, hγ₂, hrel, rfl, rfl,
    -, -⟩ := hf
  have hsa := hT.subset {a, c₀, c₁, c₂} (by simp)
  have hsb := hT.subset {b, c₀, c₁, c₂} (by simp)
  simp only [insert_subset_iff, singleton_subset_iff] at hsa hsb
  obtain ⟨ha, h₀, h₁, h₂⟩ := hsa
  obtain ⟨hb, -⟩ := hsb
  have e : α * φ (w a) + β * φ (w b) = γ₀ * φ (w c₀) + γ₁ * φ (w c₁) + γ₂ * φ (w c₂) := by
    simpa using congrArg φ hrel
  have na := hnonneg a ha
  have nb := hnonneg b hb
  have n₀ := hnonneg c₀ h₀
  have n₁ := hnonneg c₁ h₁
  have n₂ := hnonneg c₂ h₂
  -- not both apexes and not the whole triangle lie in the facet
  obtain ⟨-, ⟨p, hp, hpF⟩⟩ : True ∧ ∃ p ∈ ({a, c₀, c₁, c₂} : Finset ι), p ∉ F :=
    ⟨trivial, exists_notMem hT h4 h3 (by simp)⟩
  have hab : ¬(a ∈ F ∧ b ∈ F) := fun ⟨haF, hbF⟩ => by
    rw [(hzero a ha).2 haF, (hzero b hb).2 hbF] at e
    have z₀ : φ (w c₀) = 0 := by nlinarith
    have z₁ : φ (w c₁) = 0 := by nlinarith
    have z₂ : φ (w c₂) = 0 := by nlinarith
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [hpF haF, hpF ((hzero _ h₀).1 z₀), hpF ((hzero _ h₁).1 z₁), hpF ((hzero _ h₂).1 z₂)]
  have hc : ¬(c₀ ∈ F ∧ c₁ ∈ F ∧ c₂ ∈ F) := fun ⟨f₀, f₁, f₂⟩ => by
    rw [(hzero _ h₀).2 f₀, (hzero _ h₁).2 f₁, (hzero _ h₂).2 f₂] at e
    have za : φ (w a) = 0 := by nlinarith
    have zb : φ (w b) = 0 := by nlinarith
    exact hab ⟨(hzero a ha).1 za, (hzero b hb).1 zb⟩
  refine faceTrace_union_eq hT hT' h4 h3 fun t htF hcard => ?_
  simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  -- a triple of the facet in one family misses a point of the other
  have key : ∀ {x : ι}, x ∉ t → ∀ s : Finset ι, t ⊆ insert x s → t ⊆ s := fun {x} hx s hs i hi =>
    (mem_insert.1 (hs hi)).resolve_left fun e => hx (e ▸ hi)
  have hnot : (c₀ ∉ t ∨ c₁ ∉ t ∨ c₂ ∉ t) := by
    by_contra! h'
    exact hc ⟨htF h'.1, htF h'.2.1, htF h'.2.2⟩
  have hnot' : a ∉ t ∨ b ∉ t := by
    by_contra! h'
    exact hab ⟨htF h'.1, htF h'.2⟩
  simp only [subset_iff, mem_insert, mem_singleton]
  grind

/-- The old and new triangles of a quadrilateral off the facet have the same triples there. -/
theorem IsTwoTwo.faceTrace_eq (hf : IsTwoTwo w A q Q T T') (hT : IsConeTriangulation w A T)
    (hT' : IsConeTriangulation w A T') (hq : ¬∀ i, q i ∈ F) :
    faceTrace w F T = faceTrace w F T' := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hrel⟩ := hf.ratio
  obtain ⟨S, -, -, rfl, rfl⟩ := hf.rest
  rcases Q.eq_empty_or_nonempty with hQ | ⟨r, hr⟩
  · simp [coneOn, hQ]
  have hmem : ∀ i, q i ∈ A := fun i => by
    have h1 := hT.subset (insert r {q 0, q 1, q 2}) (mem_union_right _ (mem_coneOn.2
      ⟨r, hr, _, by simp [oldPair], rfl⟩))
    have h2 := hT.subset (insert r {q 0, q 2, q 3}) (mem_union_right _ (mem_coneOn.2
      ⟨r, hr, _, by simp [oldPair], rfl⟩))
    simp only [insert_subset_iff, singleton_subset_iff] at h1 h2
    fin_cases i <;> tauto
  have e : φ (w (q 3)) + β * φ (w (q 1)) = α * φ (w (q 0)) + γ * φ (w (q 2)) := by
    rw [hrel]; simp; ring
  have n := fun i => hnonneg _ (hmem i)
  have h02 : ¬(q 0 ∈ F ∧ q 2 ∈ F) := fun ⟨f0, f2⟩ => by
    rw [(hzero _ (hmem 0)).2 f0, (hzero _ (hmem 2)).2 f2] at e
    have h1 := mul_nonneg hβ.le (n 1)
    have z1 : φ (w (q 1)) = 0 :=
      (mul_eq_zero.1 (by linarith [n 3] : β * φ (w (q 1)) = 0)).resolve_left hβ.ne'
    have z3 : φ (w (q 3)) = 0 := by linarith [n 3]
    exact hq fun i => (hzero _ (hmem i)).1 (by
      fin_cases i <;> first | exact (hzero _ (hmem _)).2 ‹_› | assumption)
  have h13 : ¬(q 1 ∈ F ∧ q 3 ∈ F) := fun ⟨f1, f3⟩ => by
    rw [(hzero _ (hmem 1)).2 f1, (hzero _ (hmem 3)).2 f3] at e
    have h0 := mul_nonneg hα.le (n 0)
    have h2 := mul_nonneg hγ.le (n 2)
    have z0 : φ (w (q 0)) = 0 :=
      (mul_eq_zero.1 (by linarith : α * φ (w (q 0)) = 0)).resolve_left hα.ne'
    have z2 : φ (w (q 2)) = 0 :=
      (mul_eq_zero.1 (by linarith : γ * φ (w (q 2)) = 0)).resolve_left hγ.ne'
    exact hq fun i => (hzero _ (hmem i)).1 (by
      fin_cases i <;> first | exact (hzero _ (hmem _)).2 ‹_› | assumption)
  refine faceTrace_union_eq hT hT' h4 h3 fun t htF hcard => ?_
  have h02' : q 0 ∉ t ∨ q 2 ∉ t := by
    by_contra! h'
    exact h02 ⟨htF h'.1, htF h'.2⟩
  have h13' : q 1 ∉ t ∨ q 3 ∉ t := by
    by_contra! h'
    exact h13 ⟨htF h'.1, htF h'.2⟩
  simp only [mem_coneOn, oldPair, newPair, mem_insert, mem_singleton]
  -- the triangle that omits the end of the other diagonal takes the triple over
  have go : ∀ {x : ι} {r' : ι} {u u' : Finset ι}, x ∉ t → t ⊆ insert r' u → u ⊆ insert x u' →
      t ⊆ insert r' u' := fun {x r' u u'} hx h1 h2 i hi => by
    rcases mem_insert.1 (h1 hi) with rfl | hu
    · exact mem_insert_self _ _
    rcases mem_insert.1 (h2 hu) with rfl | hu'
    exacts [absurd hi hx, mem_insert_of_mem hu']
  constructor
  · rintro ⟨_, ⟨r', hr', u, hu, rfl⟩, hsub⟩
    rcases h02' with hx | hx
    · exact ⟨_, ⟨r', hr', _, Or.inr rfl, rfl⟩, go hx hsub (by
        rcases hu with rfl | rfl <;> simp [insert_subset_iff])⟩
    · exact ⟨_, ⟨r', hr', _, Or.inl rfl, rfl⟩, go hx hsub (by
        rcases hu with rfl | rfl <;> simp [insert_subset_iff])⟩
  · rintro ⟨_, ⟨r', hr', u, hu, rfl⟩, hsub⟩
    rcases h13' with hx | hx
    · exact ⟨_, ⟨r', hr', _, Or.inr rfl, rfl⟩, go hx hsub (by
        rcases hu with rfl | rfl <;> simp [insert_subset_iff])⟩
    · exact ⟨_, ⟨r', hr', _, Or.inl rfl, rfl⟩, go hx hsub (by
        rcases hu with rfl | rfl <;> simp [insert_subset_iff])⟩

/-- **On a facet through the quadrilateral the flip exchanges its diagonals.** -/
theorem IsTwoTwo.isFlip_faceTrace (hf : IsTwoTwo w A q Q T T') (hT : IsConeTriangulation w A T)
    (hT' : IsConeTriangulation w A T') (hF : F ⊆ A) (hq : ∀ i, q i ∈ F) :
    Filling.IsFlip w (faceTrace w F T) (faceTrace w F T') q := by
  obtain ⟨S, hS, hS', rfl, rfl⟩ := hf.rest
  obtain ⟨ψ, hψ, hQ⟩ := hf.apexes
  obtain ⟨r, hr⟩ : Q.Nonempty := by
    rcases hQ with ⟨r, rfl, -⟩ | ⟨r, r', rfl, -⟩ <;> simp
  have hmemT : ∀ {r}, r ∈ Q → insert r {q 0, q 1, q 2} ∈ S ∪ coneOn Q (oldPair q) := fun hr =>
    mem_union_right _ (mem_coneOn.2 ⟨_, hr, _, by simp [oldPair], rfl⟩)
  -- the apexes are off the facet, hence there is only one
  have hoff : ∀ {r}, r ∈ Q → r ∉ F ∧ r ∈ A := fun {r} hr => by
    obtain ⟨p, hp, hpF⟩ := exists_notMem hT h4 h3 (hmemT hr)
    simp only [mem_insert, mem_singleton] at hp
    refine ⟨?_, hT.subset _ (hmemT hr) (mem_insert_self _ _)⟩
    rcases hp with rfl | rfl | rfl | rfl
    exacts [hpF, absurd (hq 0) hpF, absurd (hq 1) hpF, absurd (hq 2) hpF]
  obtain ⟨r, rfl⟩ : ∃ r, Q = {r} := by
    rcases hQ with ⟨r, rfl, -⟩ | ⟨r₁, r₂, rfl, h1, h2⟩
    · exact ⟨r, rfl⟩
    exfalso
    obtain ⟨hF₁, hA₁⟩ := hoff (mem_insert_self r₁ {r₂})
    obtain ⟨hF₂, hA₂⟩ :=
      hoff (mem_insert_of_mem (mem_singleton_self r₂) : r₂ ∈ ({r₁, r₂} : Finset ι))
    have p₁ : 0 < φ (w r₁) := lt_of_le_of_ne (hnonneg _ hA₁) fun h => hF₁ ((hzero _ hA₁).1 h.symm)
    have p₂ : 0 < φ (w r₂) := lt_of_le_of_ne (hnonneg _ hA₂) fun h => hF₂ ((hzero _ hA₂).1 h.symm)
    have hsp : w r₂ ∈ Submodule.span ℝ
        (w '' ((insert r₁ {q 0, q 1, q 2} : Finset ι) : Set ι)) := by
      rw [hT.span_eq _ (hmemT (mem_insert_self _ _))]
      exact Submodule.subset_span ⟨r₂, hA₂, rfl⟩
    have hz : Set.EqOn ((φ (w r₁) • ψ : V →ₗ[ℝ] ℝ)) ((ψ (w r₁) • φ : V →ₗ[ℝ] ℝ))
        (w '' ((insert r₁ {q 0, q 1, q 2} : Finset ι) : Set ι)) := by
      rintro _ ⟨i, hi, rfl⟩
      change φ (w r₁) * ψ (w i) = ψ (w r₁) * φ (w i)
      have z : ∀ j, φ (w (q j)) = 0 := fun j => (hzero _ (hF (hq j))).2 (hq j)
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [z, hψ, mul_comm]
    have := LinearMap.eqOn_span hz hsp
    simp only [LinearMap.smul_apply, smul_eq_mul] at this
    nlinarith [mul_pos h1 p₂, mul_neg_of_pos_of_neg p₁ h2]
  obtain ⟨hrF, hrA⟩ := hoff (mem_singleton_self r)
  have hrpos : 0 < φ (w r) := lt_of_le_of_ne (hnonneg _ hrA) fun h => hrF ((hzero _ hrA).1 h.symm)
  have hpair : ∀ {u : Finset ι}, u ∈ oldPair q ∪ newPair q → u ⊆ F ∧ u.card = 3 ∧ r ∉ u :=
    fun {u} hu => by
    have hne := fun i j (h : i ≠ j) => hf.injective.ne h
    simp only [oldPair, newPair, mem_union, mem_insert, mem_singleton] at hu
    rcases hu with (rfl | rfl) | rfl | rfl <;>
      refine ⟨by simp [insert_subset_iff, hq], card_eq_three.2 ⟨_, _, _, hne _ _ (by decide),
        hne _ _ (by decide), hne _ _ (by decide), rfl⟩, fun h => hrF ?_⟩ <;>
      simp only [mem_insert, mem_singleton] at h <;>
      rcases h with rfl | rfl | rfl <;> exact hq _
  -- a simplex of the facet lies in no other member
  have huniq : ∀ {P : Finset (Finset ι)}, IsConeTriangulation w A (S ∪ coneOn {r} P) →
      Disjoint S (coneOn {r} P) → ∀ u ∈ P, u ∈ oldPair q ∪ newPair q → ∀ s ∈ S, ¬u ⊆ s := by
    intro P hP hd u huP hu s hs hus
    obtain ⟨huF, hu3, hru⟩ := hpair hu
    obtain ⟨p, hp, hpF⟩ := exists_notMem hP h4 h3 (mem_union_left _ hs)
    have hpu : p ∉ u := fun h => hpF (huF h)
    have he : insert p u = s := eq_of_subset_of_card_le (insert_subset hp hus) (by
      rw [card_insert_of_notMem hpu, hu3, hP.card_eq (mem_union_left _ hs), h4])
    have hpA := hP.subset s (mem_union_left _ hs) hp
    have hin : insert r u ∈ coneOn {r} P := mem_coneOn.2 ⟨r, mem_singleton_self r, u, huP, rfl⟩
    have := hP.eq_of_same_side hpu hru (he ▸ mem_union_left _ hs) (mem_union_right _ hin)
      (φ := φ) (fun i hi => (hzero i (hF (huF hi))).2 (huF hi))
      (lt_of_le_of_ne (hnonneg _ hpA) fun h => hpF ((hzero _ hpA).1 h.symm)) hrpos
    subst this
    exact disjoint_left.1 hd (he ▸ hs) hin
  have hsplit : ∀ {P : Finset (Finset ι)}, IsConeTriangulation w A (S ∪ coneOn {r} P) →
      P ⊆ oldPair q ∪ newPair q → ∀ {t}, t ∈ faceTrace w F (S ∪ coneOn {r} P) ↔
        (t ⊆ F ∧ t.card = 3 ∧ ∃ s ∈ S, t ⊆ s) ∨ t ∈ P := by
    intro P hP hPq t
    rw [mem_faceTrace_iff hP h4 h3]
    constructor
    · rintro ⟨htF, htc, s, hs, hts⟩
      rcases mem_union.1 hs with hs | hs
      · exact Or.inl ⟨htF, htc, s, hs, hts⟩
      obtain ⟨r', hr', u, hu, rfl⟩ := mem_coneOn.1 hs
      obtain rfl := mem_singleton.1 hr'
      obtain ⟨-, hu3, -⟩ := hpair (hPq hu)
      have : t ⊆ u := fun i hi =>
        (mem_insert.1 (hts hi)).resolve_left fun e => hrF (e ▸ htF hi)
      exact Or.inr (eq_of_subset_of_card_le this (by omega) ▸ hu)
    · rintro (⟨htF, htc, s, hs, hts⟩ | ht)
      · exact ⟨htF, htc, s, mem_union_left _ hs, hts⟩
      · exact ⟨(hpair (hPq ht)).1, (hpair (hPq ht)).2.1, insert r t,
          mem_union_right _ (mem_coneOn.2 ⟨r, mem_singleton_self r, t, ht, rfl⟩),
          subset_insert _ _⟩
  refine ⟨hf.injective, fun t ht => (hsplit hT subset_union_left).2 (Or.inr ht), ?_, hf.ratio⟩
  ext t
  rw [hsplit hT' subset_union_right, mem_union, mem_sdiff, hsplit hT subset_union_left]
  refine or_congr_left' fun _ => ?_
  constructor
  · rintro ⟨htF, htc, s, hs, hts⟩
    exact ⟨Or.inl ⟨htF, htc, s, hs, hts⟩,
      fun ho => huniq hT hS t ho (mem_union_left _ ho) s hs hts⟩
  · rintro ⟨h | h, hn⟩
    exacts [h, absurd h hn]

end SpineCalculus.CellFlips

end
