/-
Shears of a realisation that move only the points near an edge.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Mollify
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.ShearOrdering

/-!
# Narrow shears

The shear along an edge by a narrow family of reparametrisations moves only points near the edge.
These regions are disjoint for different edges, also in one simplex, so that the shears along any
set of edges make one homeomorphism of the realisation.  A triangulation read through it has the
same positive orderings.

## Main definitions

* `TuraevViro.Surfaces.IsNarrowShear`: narrow families on different edges.

## Main results

* `TuraevViro.Surfaces.IsNarrowShear.exists_homeomorph`: the shear is a homeomorphism.
* `TuraevViro.Surfaces.IsNarrowShear.isPositiveOrderingOver_iff`: it changes no positive ordering.
-/

open Function Set AbstractSimplicialComplex

noncomputable section

namespace TuraevViro.Surfaces

variable {V : Type*} {F : V × V → ℝ → ℝ → ℝ} {y : V → ℝ}

section

variable [Fintype V]

/-- A narrow family moves only the points near the edge. -/
theorem IsNarrow.lt_of_shearCoeff_ne {F : ℝ → ℝ → ℝ} (hF : IsNarrow F) (hy : y ∈ stdSimplex ℝ V)
    {a b : V} (hab : a ≠ b) (h : shearCoeff F a b y ≠ 0) :
    1 - (y a + y b) < y a ∧ 1 - (y a + y b) < y b := by
  classical
  obtain ⟨hr, -⟩ := IsShear.edge_mem_Icc hy hab
  have ht : y a + y b ≠ 0 := fun ht => h (shearCoeff_eq_zero hF.map_zero hF.map_one
    (Or.inl (by linarith [hy.1 a, hy.1 b])))
  obtain ⟨h₁, h₂⟩ := hF.narrow _ (y b / (y a + y b)) hr.1 fun he => h (by
    rw [shearCoeff, he, mul_div_cancel₀ _ ht, sub_self])
  rw [mul_one_sub, sub_sub_cancel, mul_div_cancel₀ _ ht] at h₂
  rw [sub_sub_cancel, mul_div_cancel₀ _ ht] at h₁
  exact ⟨by linarith, h₁⟩

/-- No point of the standard simplex is near two edges. -/
theorem eq_or_eq_swap_of_near (hy : y ∈ stdSimplex ℝ V) {p q : V × V} (hp : p.1 ≠ p.2)
    (hq : q.1 ≠ q.2) (h₁ : 1 - (y p.1 + y p.2) < y p.1) (h₂ : 1 - (y p.1 + y p.2) < y p.2)
    (h₃ : 1 - (y q.1 + y q.2) < y q.1) (h₄ : 1 - (y q.1 + y q.2) < y q.2) :
    q = p ∨ q = p.swap := by
  classical
  have h3 : ∀ {a b c : V}, a ≠ b → c ≠ a → c ≠ b → y c ≤ 1 - (y a + y b) :=
    fun {a b c} hab ha hb => by
      have : ∑ v ∈ ({c, a, b} : Finset V), y v ≤ ∑ v, y v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hy.1 v
      rw [Finset.sum_insert (by simp [ha, hb]), Finset.sum_pair hab, hy.2] at this
      linarith
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [Prod.mk.injEq, Prod.swap] at *
  by_cases hca : c = a
  · by_cases hdb : d = b
    · exact Or.inl ⟨hca, hdb⟩
    have h5 := h3 hp (fun h => hq (hca.trans h.symm)) hdb
    have h6 := h3 hq (fun h => hp (hca.symm.trans h.symm)) (Ne.symm hdb)
    linarith
  by_cases hcb : c = b
  · by_cases hda : d = a
    · exact Or.inr ⟨hcb, hda⟩
    have h5 := h3 hp hda (fun h => hq (hcb.trans h.symm))
    have h6 := h3 hq (Ne.symm hca) (Ne.symm hda)
    linarith
  have h5 := h3 hp hca hcb
  by_cases hda : d = a
  · have h6 := h3 hq (Ne.symm hcb) (fun h => hp (hda.symm.trans h.symm))
    linarith
  · have h6 := h3 hq (Ne.symm hca) (Ne.symm hda)
    linarith

end

/-- Narrow families on different edges. -/
structure IsNarrowShear (E : Finset (V × V)) (F : V × V → ℝ → ℝ → ℝ) : Prop where
  ne : ∀ p ∈ E, p.1 ≠ p.2
  swap_notMem : ∀ p ∈ E, p.swap ∉ E
  isNarrow : ∀ p ∈ E, IsNarrow (F p)

namespace IsNarrowShear

variable {E : Finset (V × V)} (h : IsNarrowShear E F)
include h

theorem mono {E' : Finset (V × V)} (hE : E' ⊆ E) : IsNarrowShear E' F :=
  ⟨fun p hp => h.ne p (hE hp), fun p hp hs => h.swap_notMem p (hE hp) (hE hs),
    fun p hp => h.isNarrow p (hE hp)⟩

/-- One edge of them. -/
theorem isShear (K : AbstractSimplicialComplex V) {p : V × V} (hp : p ∈ E) : IsShear K {p} F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Finset.mem_singleton, forall_eq]
  exacts [h.ne p hp, (h.isNarrow p hp).continuous, (h.isNarrow p hp).map_zero,
    (h.isNarrow p hp).map_one, fun r _ => ((h.isNarrow p hp).strictMono r).strictMonoOn _,
    fun _ _ _ _ _ _ => trivial]

variable [Fintype V]

/-- One edge at most moves a given point. -/
theorem shearCoeff_eq_zero_of_ne (hy : y ∈ stdSimplex ℝ V) {p q : V × V} (hp : p ∈ E) (hq : q ∈ E)
    (hpq : q ≠ p) (h0 : shearCoeff (F p) p.1 p.2 y ≠ 0) : shearCoeff (F q) q.1 q.2 y = 0 := by
  by_contra h1
  obtain ⟨a, b⟩ := (h.isNarrow p hp).lt_of_shearCoeff_ne hy (h.ne p hp) h0
  obtain ⟨c, d⟩ := (h.isNarrow q hq).lt_of_shearCoeff_ne hy (h.ne q hq) h1
  rcases eq_or_eq_swap_of_near hy (h.ne p hp) (h.ne q hq) a b c d with rfl | rfl
  exacts [hpq rfl, h.swap_notMem p hp hq]

variable [DecidableEq V]

/-- A point that an edge moves. -/
theorem map_eq (hy : y ∈ stdSimplex ℝ V) {p : V × V} (hp : p ∈ E)
    (h0 : shearCoeff (F p) p.1 p.2 y ≠ 0) : shearMap E F y = shearMap {p} F y := by
  rw [shearMap, shearMap, Finset.sum_singleton, Finset.sum_eq_single p (fun q hq hqp => by
    rw [h.shearCoeff_eq_zero_of_ne hy hp hq hqp h0, zero_smul]) fun h' => absurd hp h']

/-- A point that an edge moves goes to such a point. -/
theorem shearCoeff_map_ne {K : AbstractSimplicialComplex V} (hy : y ∈ K.stdRealization)
    {p : V × V} (hp : p ∈ E) (h0 : shearCoeff (F p) p.1 p.2 y ≠ 0) :
    shearCoeff (F p) p.1 p.2 (shearMap {p} F y) ≠ 0 := by
  have hab := h.ne p hp
  have hF := h.isNarrow p hp
  have ht : y p.1 + y p.2 ≠ 0 := fun ht => h0 (shearCoeff_eq_zero hF.map_zero hF.map_one (Or.inl (by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 hy
    linarith [hs.1.1 p.1, hs.1.1 p.2])))
  have e₁ : shearMap {p} F y p.1 = y p.1 - shearCoeff (F p) p.1 p.2 y := by
    simp [shearMap, hab, sub_eq_add_neg]
  have e₂ : shearMap {p} F y p.2 = y p.2 + shearCoeff (F p) p.1 p.2 y := by
    simp [shearMap, hab.symm]
  have e₃ : y p.2 + shearCoeff (F p) p.1 p.2 y = (y p.1 + y p.2) *
      F p (1 - (y p.1 + y p.2)) (y p.2 / (y p.1 + y p.2)) := by
    rw [shearCoeff]; ring
  have e₄ : y p.1 - shearCoeff (F p) p.1 p.2 y + (y p.2 + shearCoeff (F p) p.1 p.2 y) =
    y p.1 + y p.2 := by ring
  intro h1
  refine h0 ?_
  rw [shearCoeff, e₁, e₂, e₄, e₃, mul_div_cancel_left₀ _ ht, sub_eq_zero] at h1
  have := (hF.strictMono _).injective (mul_left_cancel₀ ht h1)
  rw [shearCoeff, this, mul_div_cancel₀ _ ht, sub_self]

omit h in
/-- **The shears along different edges are done one after the other.** -/
theorem map_insert {K : AbstractSimplicialComplex V} {p : V × V} (hp : p ∉ E)
    (h : IsNarrowShear (insert p E) F) (hy : y ∈ K.stdRealization) :
    shearMap (insert p E) F y = shearMap {p} F (shearMap E F y) := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
  have hpE := Finset.mem_insert_self p E
  by_cases hq : ∃ q ∈ E, shearCoeff (F q) q.1 q.2 y ≠ 0
  · obtain ⟨q, hq, h0⟩ := hq
    have hq' := Finset.mem_insert_of_mem (b := p) hq
    rw [h.map_eq hys.1 hq' h0, (h.mono (Finset.subset_insert _ _)).map_eq hys.1 hq h0]
    have hz := (h.isShear K hq').mem_closedFace hs hys
    rw [shearMap.eq_def {p}, Finset.sum_singleton, h.shearCoeff_eq_zero_of_ne hz.1 hq' hpE
      (fun e => hp (e ▸ hq)) (h.shearCoeff_map_ne hy hq' h0), zero_smul, add_zero]
  · push Not at hq
    have : shearMap E F y = y := by
      rw [shearMap, Finset.sum_eq_zero fun q hq' => by rw [hq q hq', zero_smul], add_zero]
    rw [this, shearMap, Finset.sum_insert hp, Finset.sum_eq_zero fun q hq' => by
      rw [hq q hq', zero_smul], add_zero, shearMap, Finset.sum_singleton]

/-- **The shear is a homeomorphism of the realisation.** -/
theorem exists_homeomorph (K : AbstractSimplicialComplex V) :
    ∃ e : K.stdRealization ≃ₜ K.stdRealization, ∀ y, (e y : V → ℝ) = shearMap E F y := by
  induction E using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl _, fun y => by simp [shearMap]⟩
  | insert p E hp ih =>
    obtain ⟨e, he⟩ := ih (h.mono (Finset.subset_insert _ _))
    obtain ⟨e₁, he₁⟩ := (h.isShear K (Finset.mem_insert_self p E)).exists_homeomorph
    exact ⟨e.trans e₁, fun y => by
      rw [map_insert hp h y.2, ← he, ← he₁, Homeomorph.trans_apply]⟩

omit [Fintype V] in
/-- Where both ends of no edge have positive coordinates, the shear is the identity. -/
theorem map_eq_self (hy : ∀ p ∈ E, y p.1 = 0 ∨ y p.2 = 0) : shearMap E F y = y := by
  rw [shearMap, Finset.sum_eq_zero fun p hp => by
    rw [shearCoeff_eq_zero (h.isNarrow p hp).map_zero (h.isNarrow p hp).map_one (hy p hp),
      zero_smul], add_zero]

omit [Fintype V] in
/-- **The shear on an edge** is the member of the family at height `0`. -/
theorem map_edge {p : V × V} (hp : p ∈ E) (s : ℝ) :
    shearMap E F (Pi.single p.1 (1 - s) + Pi.single p.2 s) =
      Pi.single p.1 (1 - F p 0 s) + Pi.single p.2 (F p 0 s) := by
  have hab := h.ne p hp
  set y : V → ℝ := Pi.single p.1 (1 - s) + Pi.single p.2 s with hy
  have hy₁ : y p.1 = 1 - s := by simp [hy, hab]
  have hy₂ : y p.2 = s := by simp [hy, hab.symm]
  have hy₃ : ∀ v, v ≠ p.1 → v ≠ p.2 → y v = 0 := fun v h₁ h₂ => by simp [hy, h₁, h₂]
  rw [shearMap, Finset.sum_eq_single p (fun q hq hqp => ?_) fun h' => absurd hp h']
  · have hc : shearCoeff (F p) p.1 p.2 y = F p 0 s - s := by
      simp [shearCoeff, hy₁, hy₂]
    rw [hc]
    funext v
    by_cases h₁ : v = p.1
    · subst h₁
      simp [hy₁, hab]
    by_cases h₂ : v = p.2
    · subst h₂
      simp [hy₂, hab.symm]
    simp [hy₃ v h₁ h₂, h₁, h₂]
  · rw [shearCoeff_eq_zero (h.isNarrow q hq).map_zero (h.isNarrow q hq).map_one ?_, zero_smul]
    by_contra! hne
    have h₁ : q.1 = p.1 ∨ q.1 = p.2 := by
      by_contra! h'
      exact hne.1 (hy₃ _ h'.1 h'.2)
    have h₂ : q.2 = p.1 ∨ q.2 = p.2 := by
      by_contra! h'
      exact hne.2 (hy₃ _ h'.1 h'.2)
    have h₃ := h.ne q hq
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact h₃ (h₁.trans h₂.symm)
    · exact hqp (Prod.ext h₁ h₂)
    · exact h.swap_notMem p hp ((Prod.ext h₁ h₂ : q = p.swap) ▸ hq)
    · exact h₃ (h₁.trans h₂.symm)

end IsNarrowShear

section Ordering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {X : Type*} [TopologicalSpace X] {o : Manifold.Orientation I M} {π : M → X}
  {d : ℕ}

/-- **A narrow shear changes no positive ordering.** -/
theorem IsNarrowShear.isPositiveOrderingOver_iff {T : TriangulationB X}
    {B : Finset (Fin T.numVertices × Fin T.numVertices)}
    {F : Fin T.numVertices × Fin T.numVertices → ℝ → ℝ → ℝ} (h : IsNarrowShear B F)
    {e : T.complex.stdRealization ≃ₜ T.complex.stdRealization}
    (he : ∀ y, (e y : Fin T.numVertices → ℝ) = shearMap B F y) (hd : 2 ≤ d)
    (v : Fin (d + 1) → Fin T.numVertices) :
    (reparametrise T e).IsPositiveOrderingOver o π v ↔ T.IsPositiveOrderingOver o π v := by
  suffices key : ∀ e g : T.complex.stdRealization ≃ₜ T.complex.stdRealization,
      (∀ y, (e y : Fin T.numVertices → ℝ) = shearMap B F y) →
        ((reparametrise T (e.trans g)).IsPositiveOrderingOver o π v ↔
          (reparametrise T g).IsPositiveOrderingOver o π v) from key e (Homeomorph.refl _) he
  clear he e
  induction B using Finset.induction_on with
  | empty =>
    intro e g he
    obtain rfl : e = Homeomorph.refl _ := Homeomorph.ext fun y => Subtype.ext ((he y).trans
      (by simp [shearMap]))
    rfl
  | insert p B hp ih =>
    intro e g he
    have h' := h.mono (Finset.subset_insert p B)
    obtain ⟨e₀, he₀⟩ := h'.exists_homeomorph T.complex
    have hS := h.isShear T.complex (Finset.mem_insert_self p B)
    obtain ⟨e₁, he₁⟩ := hS.exists_homeomorph
    obtain rfl : e = e₀.trans e₁ := Homeomorph.ext fun y => Subtype.ext ((he y).trans (by
      rw [IsNarrowShear.map_insert hp h y.2, ← he₀, ← he₁, Homeomorph.trans_apply]))
    refine (ih h' e₀ (e₁.trans g) he₀).trans ?_
    exact IsShear.isPositiveOrderingOver_iff (T := reparametrise T g) hS (fun q hq => by
      rw [Finset.mem_singleton.1 hq]
      exact (h.isNarrow p (Finset.mem_insert_self p B)).regular) he₁ hd v

end Ordering

end TuraevViro.Surfaces
