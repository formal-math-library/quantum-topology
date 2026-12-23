/-
Homeomorphisms that keep each cell of a cell system are isotopic to the identity.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.DiscMotion

/-!
# Cell systems

A cell system cuts a space into finitely many closed discs and arcs: the open discs are disjoint
and avoid the arcs, the rims lie on the arcs and are made of whole arcs, and the arcs meet only
in end points.  A homeomorphism that maps every disc and every arc to itself and fixes the end
points is isotopic to the identity: slide along the arcs, cone, then use the Alexander trick in
each disc.

## Main definitions

* `NormalSurfaces.Conjugacy.CellSystem`: a cell system.
* `NormalSurfaces.Conjugacy.discRadius`: the point at a height of a radius of the round disc.

## Main results

* `NormalSurfaces.Conjugacy.CellSystem.isotopicThrough_one`: the isotopy.
-/

open Set Metric Topology Homeomorph

namespace NormalSurfaces.Conjugacy

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*}

/-- The rim of the closed unit disc. -/
abbrev DiscRim : Type :=
  {z : closedBall (0 : ℂ) 1 // ‖(z : ℂ)‖ = 1}

/-- The point at height `ρ` of the radius to a rim point `u`. -/
noncomputable def discRadius (p : unitInterval × DiscRim) : closedBall (0 : ℂ) 1 :=
  ⟨(p.1 : ℝ) • (p.2.1 : ℂ), mem_closedBall_zero_iff.2 (by
    rw [norm_smul, p.2.2, mul_one, Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2)⟩

/-- The point on a radius depends continuously on height and rim point. -/
theorem continuous_discRadius : Continuous discRadius :=
  Continuous.subtype_mk (by fun_prop) _

/-- The norm of the point on a radius is its height. -/
theorem norm_discRadius (ρ : unitInterval) (u : DiscRim) : ‖(discRadius (ρ, u) : ℂ)‖ = ρ := by
  rw [discRadius, norm_smul, u.2, mul_one, Real.norm_of_nonneg ρ.2.1]

/-- At height one is the rim point. -/
theorem discRadius_one (u : DiscRim) : discRadius (1, u) = u.1 :=
  Subtype.ext (one_smul ℝ _)

/-- All radii start at the centre. -/
theorem discRadius_eq_of_zero {ρ : unitInterval} (h : (ρ : ℝ) = 0) (u v : DiscRim) :
    discRadius (ρ, u) = discRadius (ρ, v) :=
  Subtype.ext (by simp [discRadius, h])

/-- Every point of the disc lies on a radius. -/
theorem surjective_discRadius : Function.Surjective discRadius := fun z => by
  by_cases hz : (z : ℂ) = 0
  · exact ⟨(0, ⟨⟨1, by simp⟩, by simp⟩), Subtype.ext (by simp [discRadius, hz])⟩
  · have hn : (0 : ℝ) < ‖(z : ℂ)‖ := norm_pos_iff.2 hz
    exact ⟨(⟨‖(z : ℂ)‖, hn.le, mem_closedBall_zero_iff.1 z.2⟩,
      ⟨⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), by simp [hn.ne']⟩, by simp [hn.ne']⟩),
      Subtype.ext (by simp [discRadius, hn.ne'])⟩

/-- Closed discs `cell i` and arcs `arc a` that cut a space into cells. -/
structure CellSystem (X : Type*) [TopologicalSpace X] (ι κ : Type*) where
  /-- The closed discs. -/
  cell : ι → C((closedBall (0 : ℂ) 1), X)
  /-- The arcs. -/
  arc : κ → C(unitInterval, X)
  /-- Each disc is embedded. -/
  injective_cell : ∀ i, Function.Injective (cell i)
  /-- Each arc is embedded. -/
  injective_arc : ∀ a, Function.Injective (arc a)
  /-- The discs cover the space. -/
  cover : ∀ x, ∃ i, x ∈ range (cell i)
  /-- The rims lie on the arcs. -/
  rim_subset : ∀ i (z : (closedBall (0 : ℂ) 1)), ‖(z : ℂ)‖ = 1 → ∃ a, cell i z ∈ range (arc a)
  /-- An open disc meets no other disc. -/
  eq_of_cell_eq : ∀ i j (z w : (closedBall (0 : ℂ) 1)), ‖(z : ℂ)‖ < 1 →
    cell i z = cell j w → i = j
  /-- The open discs avoid the arcs. -/
  notMem_arc : ∀ i (z : (closedBall (0 : ℂ) 1)) a, ‖(z : ℂ)‖ < 1 → cell i z ∉ range (arc a)
  /-- Two arcs meet only in end points. -/
  eq_zero_or_one : ∀ a b s t, a ≠ b → arc a s = arc b t → s = 0 ∨ s = 1
  /-- An arc whose interior meets a disc lies in it. -/
  arc_subset : ∀ i a s, s ≠ 0 → s ≠ 1 → arc a s ∈ range (cell i) →
    range (arc a) ⊆ range (cell i)

namespace CellSystem

variable (C : CellSystem X ι κ)

/-- A cell system carried by a homeomorphism. -/
noncomputable def map (g : X ≃ₜ X) : CellSystem X ι κ where
  cell i := ⟨fun z => g (C.cell i z), by fun_prop⟩
  arc a := ⟨fun s => g (C.arc a s), by fun_prop⟩
  injective_cell i := g.injective.comp (C.injective_cell i)
  injective_arc a := g.injective.comp (C.injective_arc a)
  cover x := (C.cover (g.symm x)).imp fun i ⟨z, hz⟩ => ⟨z, by simp [hz]⟩
  rim_subset i z hz := (C.rim_subset i z hz).imp fun a ⟨s, hs⟩ => ⟨s, by simp [hs]⟩
  eq_of_cell_eq i j z w hz h := C.eq_of_cell_eq i j z w hz (g.injective h)
  notMem_arc i z a hz := fun ⟨s, hs⟩ => C.notMem_arc i z a hz ⟨s, g.injective hs⟩
  eq_zero_or_one a b s t hab h := C.eq_zero_or_one a b s t hab (g.injective h)
  arc_subset i a s h0 h1 := by
    rintro ⟨z, hz⟩ _ ⟨t, rfl⟩
    obtain ⟨w, hw⟩ := C.arc_subset i a s h0 h1 ⟨z, g.injective hz⟩ (mem_range_self t)
    exact ⟨w, congrArg g hw⟩

/-- A point of a disc is on the arcs if and only if it is on the rim. -/
theorem norm_eq_one_iff {i : ι} {z : (closedBall (0 : ℂ) 1)} :
    ‖(z : ℂ)‖ = 1 ↔ ∃ a, C.cell i z ∈ range (C.arc a) := by
  refine ⟨C.rim_subset i z, fun ⟨a, ha⟩ => ?_⟩
  exact (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun h => C.notMem_arc i z a h ha

variable [Finite ι] [T2Space X]

/-- The discs of a cell system are cut off. -/
theorem isCutOffDisc (i : ι) : IsCutOffDisc (C.cell i) := by
  refine ⟨C.injective_cell i, ?_⟩
  rintro _ ⟨hx, z, rfl⟩
  rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
  · have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, range (C.cell j)) :=
      (toFinite _).isClosed_biUnion fun j _ => (isCompact_range (C.cell j).continuous).isClosed
    have hsub : (range (C.cell i))ᶜ ⊆ ⋃ j ∈ {j | j ≠ i}, range (C.cell j) := fun y hy => by
      obtain ⟨j, hj⟩ := C.cover y
      exact mem_biUnion (show j ≠ i from fun h => hy (h ▸ hj)) hj
    obtain ⟨j, hj, w, hw⟩ := mem_iUnion₂.1 (hcl.closure_subset_iff.2 hsub hx)
    exact absurd (C.eq_of_cell_eq i j z w h hw.symm).symm hj
  · exact ⟨z, h, rfl⟩

/-- A homeomorphism that fixes all arcs pointwise and keeps each disc is isotopic to the
identity through homeomorphisms that fix all arcs. -/
theorem isotopicThrough_one_of_fixes {G : Subgroup (X ≃ₜ X)}
    (hG : ∀ g : X ≃ₜ X, (∀ a s, g (C.arc a s) = C.arc a s) → g ∈ G) (m : X ≃ₜ X)
    (hcell : ∀ i, m '' range (C.cell i) = range (C.cell i))
    (harc : ∀ a s, m (C.arc a s) = C.arc a s) :
    IsotopicThrough G m 1 := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ S : Finset ι, ∃ g : X ≃ₜ X, IsotopicThrough G g 1 ∧
      (∀ i ∈ S, ∀ z, g (C.cell i z) = m (C.cell i z)) ∧
      ∀ x, (∀ i ∈ S, ∀ z : (closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → C.cell i z ≠ x) → g x = x by
    obtain ⟨g, hg, hgm, -⟩ := h Finset.univ
    rwa [show m = g from Homeomorph.ext fun x => (C.cover x).elim fun i ⟨z, hz⟩ =>
      hz ▸ (hgm i (Finset.mem_univ i) z).symm]
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, IsotopicThrough.refl G.one_mem, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g, hg, hgm, hgfix⟩ := ih
    have hemb : IsClosedEmbedding (C.cell i) :=
      (C.cell i).continuous.isClosedEmbedding (C.injective_cell i)
    let e := hemb.isEmbedding.toHomeomorph
    let k : (closedBall (0 : ℂ) 1) ≃ₜ (closedBall (0 : ℂ) 1) :=
      e.trans ((m.subtype fun x => (⟨fun hx => (hcell i).subset (mem_image_of_mem m hx),
        fun hx => by
          obtain ⟨y, hy, he⟩ := (hcell i).superset hx
          exact m.injective he ▸ hy⟩ : x ∈ range (C.cell i) ↔ m x ∈ range (C.cell i))).trans e.symm)
    have hk : ∀ z, C.cell i (k z) = m (C.cell i z) := fun z =>
      congrArg Subtype.val (e.apply_symm_apply _)
    have hkfix : ∀ z : (closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → k z = z := fun z hz => by
      obtain ⟨a, s, hs⟩ := C.rim_subset i z hz
      exact C.injective_cell i (by rw [hk, ← hs, harc])
    obtain ⟨q, hq, hqz, hqfix⟩ := (C.isCutOffDisc i).exists_motion (fun g' hg' => hG g' fun a s =>
      hg' _ fun ⟨z, hz, he⟩ => C.notMem_arc i z a hz ⟨s, he.symm⟩) k hkfix
    refine ⟨q * g, by simpa using hq.mul hg, fun j hj z => ?_, fun x hx => ?_⟩
    · rw [Homeomorph.mul_apply]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [hgfix _ fun l hl w hw h => hi (C.eq_of_cell_eq l j w z hw h ▸ hl), hqz, hk]
      · rw [hgm j hj z]
        refine hqfix _ ?_
        rintro ⟨w, hw, he⟩
        obtain ⟨w', hw'⟩ := (hcell j).subset (mem_image_of_mem m (mem_range_self z))
        exact hi (C.eq_of_cell_eq i j w w' hw (he.trans hw'.symm) ▸ hj)
    · rw [Homeomorph.mul_apply, hgfix x fun l hl w hw => hx l (Finset.mem_insert_of_mem hl) w hw,
        hqfix x]
      rintro ⟨w, hw, he⟩
      exact hx i (Finset.mem_insert_self i S) w hw he

omit [Finite ι] in
/-- A homeomorphism that keeps an arc and fixes its ends slides along it to the identity. -/
theorem exists_arc_slide (k : X ≃ₜ X) (a : κ) (harc : k '' range (C.arc a) = range (C.arc a))
    (hend : ∀ s, s = 0 ∨ s = 1 → k (C.arc a s) = C.arc a s) :
    ∃ r : C(unitInterval × unitInterval, unitInterval),
      (∀ s, C.arc a (r (0, s)) = k (C.arc a s)) ∧ (∀ s, r (1, s) = s) ∧
      (∀ t s, k (C.arc a s) = C.arc a s → r (t, s) = s) ∧
      ∀ t, Function.Bijective fun s => r (t, s) := by
  have hemb : IsClosedEmbedding (C.arc a) :=
    (C.arc a).continuous.isClosedEmbedding (C.injective_arc a)
  let e := hemb.isEmbedding.toHomeomorph
  let ρ : unitInterval → unitInterval := fun s =>
    e.symm ⟨k (C.arc a s), harc.subset (mem_image_of_mem k (mem_range_self s))⟩
  have hρ : ∀ s, C.arc a (ρ s) = k (C.arc a s) := fun s =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hρc : Continuous ρ := e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have hρi : Function.Injective ρ := fun s t h =>
    C.injective_arc a (k.injective ((hρ s).symm.trans ((congrArg (C.arc a) h).trans (hρ t))))
  have hρe : ∀ s, k (C.arc a s) = C.arc a s → ρ s = s := fun s hs =>
    C.injective_arc a (by rw [hρ, hs])
  have hmono : StrictMono ρ := (hρc.strictMono_of_inj hρi).resolve_right fun h => by
    have := h (show (0 : unitInterval) < 1 from zero_lt_one)
    rw [hρe 0 (hend 0 (.inl rfl)), hρe 1 (hend 1 (.inr rfl))] at this
    exact lt_asymm this zero_lt_one
  have hmem : ∀ p : unitInterval × unitInterval,
      (1 - (p.1 : ℝ)) * ρ p.2 + (p.1 : ℝ) * p.2 ∈ Icc (0 : ℝ) 1 := fun p => by
    constructor
    · nlinarith [p.1.2.1, p.1.2.2, (ρ p.2).2.1, p.2.2.1]
    · nlinarith [p.1.2.1, p.1.2.2, (ρ p.2).2.2, p.2.2.2]
  let r : C(unitInterval × unitInterval, unitInterval) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) * ρ p.2 + (p.1 : ℝ) * p.2, hmem p⟩,
      Continuous.subtype_mk (by fun_prop) hmem⟩
  have hre : ∀ t s, k (C.arc a s) = C.arc a s → r (t, s) = s := fun t s hs => Subtype.ext (by
    show (1 - (t : ℝ)) * ρ s + (t : ℝ) * s = s
    rw [hρe s hs, ← add_mul, sub_add_cancel, one_mul])
  refine ⟨r, fun s => ?_, fun s => Subtype.ext (by simp [r]), hre,
    fun t => ⟨StrictMono.injective fun s s' h => ?_, fun y => ?_⟩⟩
  · rw [← hρ, show r (0, s) = ρ s from Subtype.ext (by simp [r])]
  · show (1 - (t : ℝ)) * ρ s + (t : ℝ) * s < (1 - (t : ℝ)) * ρ s' + (t : ℝ) * s'
    have h1 : (ρ s : ℝ) < ρ s' := hmono h
    have h2 : (s : ℝ) < s' := h
    rcases t.2.1.eq_or_lt with h0 | h0
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 t.2.2),
        mul_lt_mul_of_pos_left h2 h0]
  · obtain ⟨s, hs⟩ := intermediate_value_univ (0 : unitInterval) 1
      (show Continuous fun s => r (t, s) by fun_prop)
      (show y ∈ Icc (r (t, 0)) (r (t, 1)) by
        rw [hre t 0 (hend 0 (.inl rfl)), hre t 1 (hend 1 (.inr rfl))]
        exact ⟨y.2.1, y.2.2⟩)
    exact ⟨s, hs⟩

omit [Finite ι] in
/-- Slides of the arcs which fix the ends fit to a slide of their union. -/
theorem exists_union_slide [Finite κ] (r : κ → C(unitInterval × unitInterval, unitInterval))
    (hre : ∀ a t s, s = 0 ∨ s = 1 → r a (t, s) = s)
    (hrb : ∀ a t, Function.Bijective fun s => r a (t, s)) :
    ∃ H : unitInterval × (⋃ a, range (C.arc a) : Set X) → X, Continuous H ∧
      (∀ t a s, H (t, ⟨C.arc a s, mem_iUnion.2 ⟨a, mem_range_self s⟩⟩) = C.arc a (r a (t, s))) ∧
      ∀ t, Function.Injective (fun x => H (t, x)) ∧ ∀ y : (⋃ a, range (C.arc a) : Set X),
        ∃ x, H (t, x) = y := by
  classical
  let S : Set X := ⋃ a, range (C.arc a)
  let q : unitInterval × (κ × unitInterval) → unitInterval × S := fun p =>
    (p.1, ⟨C.arc p.2.1 p.2.2, mem_iUnion.2 ⟨p.2.1, mem_range_self p.2.2⟩⟩)
  let : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  have hqc : Continuous q := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    have : Continuous fun p : κ × unitInterval => C.arc p.1 p.2 :=
      continuous_prod_of_discrete_left.2 fun a => (C.arc a).continuous
    exact this.comp continuous_snd
  have hqs : Function.Surjective q := fun ⟨t, x, hx⟩ => by
    obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(t, a, s), rfl⟩
  have : T2Space S := inferInstance
  have hquot : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  let H : unitInterval × S → X := fun p =>
    C.arc (mem_iUnion.1 p.2.2).choose
      (r (mem_iUnion.1 p.2.2).choose (p.1, (mem_iUnion.1 p.2.2).choose_spec.choose))
  have hH : ∀ p : unitInterval × (κ × unitInterval),
      H (q p) = C.arc p.2.1 (r p.2.1 (p.1, p.2.2)) := by
    rintro ⟨t, a, s⟩
    have hsp := (mem_iUnion.1 (q (t, a, s)).2.2).choose_spec.choose_spec
    simp only [H]
    generalize (mem_iUnion.1 (q (t, a, s)).2.2).choose_spec.choose = s' at hsp ⊢
    generalize (mem_iUnion.1 (q (t, a, s)).2.2).choose = b at hsp ⊢
    change C.arc b s' = C.arc a s at hsp
    rcases eq_or_ne b a with rfl | hba
    · rw [C.injective_arc b hsp]
    · show C.arc b (r b (t, s')) = C.arc a (r a (t, s))
      rw [hre b t s' (C.eq_zero_or_one b a s' s hba hsp),
        hre a t s (C.eq_zero_or_one a b s s' hba.symm hsp.symm), hsp]
  have hHc : Continuous H := hquot.continuous_iff.2 (by
    rw [show H ∘ q = fun p => C.arc p.2.1 (r p.2.1 (p.1, p.2.2)) from funext hH]
    have : Continuous fun p : κ × (unitInterval × unitInterval) => C.arc p.1 (r p.1 p.2) :=
      continuous_prod_of_discrete_left.2 fun a => (C.arc a).continuous.comp (r a).continuous
    exact this.comp (by fun_prop :
      Continuous fun p : unitInterval × (κ × unitInterval) => (p.2.1, (p.1, p.2.2))))
  have hHbij : ∀ t, Function.Injective (fun x => H (t, x)) ∧ ∀ y : S, ∃ x, H (t, x) = y := by
    intro t
    refine ⟨fun x x' h => ?_, fun y => ?_⟩
    · obtain ⟨a, s, hs⟩ := mem_iUnion.1 x.2
      obtain ⟨b, s', hs'⟩ := mem_iUnion.1 x'.2
      have hx : ((t, x) : unitInterval × S) = q (t, a, s) := Prod.ext rfl (Subtype.ext hs.symm)
      have hx' : ((t, x') : unitInterval × S) = q (t, b, s') := Prod.ext rfl (Subtype.ext hs'.symm)
      simp only [hx, hx', hH] at h
      refine Subtype.ext (hs.symm.trans (Eq.trans ?_ hs'))
      rcases eq_or_ne a b with rfl | hab
      · rw [(hrb a t).1 (C.injective_arc a h)]
      · have he : ∀ (c : κ) (u : unitInterval),
            (r c (t, u) = 0 ∨ r c (t, u) = 1) → r c (t, u) = u := fun c u hu => by
          have : u = r c (t, u) := (hrb c t).1 (hre c t _ hu).symm
          exact this.symm
        rw [he a s (C.eq_zero_or_one a b _ _ hab h),
          he b s' (C.eq_zero_or_one b a _ _ hab.symm h.symm)] at h
        exact h
    · obtain ⟨a, s, hs⟩ := mem_iUnion.1 y.2
      obtain ⟨s', hs'⟩ := (hrb a t).2 s
      exact ⟨(q (t, a, s')).2, (hH (t, a, s')).trans ((congrArg (C.arc a) hs').trans hs)⟩
  exact ⟨H, hHc, fun t a s => hH (t, a, s), hHbij⟩

omit [Finite ι] [T2Space X] in
/-- A point of a rim lies on the arcs. -/
theorem cell_rim_mem (i : ι) (u : DiscRim) : C.cell i u.1 ∈ ⋃ a, range (C.arc a) :=
  mem_iUnion.2 (C.rim_subset i u.1 u.2)

omit [Finite ι] [T2Space X] in
/-- Two radii meet in a single disc at a single height, or both in their rim points. -/
theorem eq_of_cell_discRadius_eq {i j : ι} {ρ σ : unitInterval} {u v : DiscRim}
    (h : C.cell i (discRadius (ρ, u)) = C.cell j (discRadius (σ, v))) :
    (ρ = 1 ∧ σ = 1) ∨ (i = j ∧ ρ = σ ∧ ((ρ : ℝ) = 0 ∨ u = v)) := by
  have key : ∀ (τ : unitInterval) (w : DiscRim), τ ≠ 1 → ‖(discRadius (τ, w) : ℂ)‖ < 1 :=
    fun τ w hτ => by
      rw [norm_discRadius]
      exact τ.2.2.lt_of_ne fun e => hτ (Subtype.ext e)
  by_cases hij : i = j
  · subst hij
    have he : (ρ : ℝ) • ((u.1 : ℂ)) = (σ : ℝ) • (v.1 : ℂ) :=
      congrArg Subtype.val (C.injective_cell i h)
    have hρσ : ρ = σ := Subtype.ext (by
      rw [← norm_discRadius ρ u, ← norm_discRadius σ v]
      exact congrArg (‖·‖) he)
    subst hρσ
    refine .inr ⟨rfl, rfl, ?_⟩
    by_cases h0 : (ρ : ℝ) = 0
    · exact .inl h0
    · exact .inr (Subtype.ext (Subtype.ext ((smul_right_inj h0).1 he)))
  · refine .inl ⟨by_contra fun hρ => ?_, by_contra fun hσ => ?_⟩
    · exact hij (C.eq_of_cell_eq i j _ _ (key ρ u hρ) h)
    · exact hij (C.eq_of_cell_eq j i _ _ (key σ v hσ) h.symm).symm

omit [Finite ι] [T2Space X] in
/-- A slide of the union of the arcs at a rim point which lies on a given arc. -/
theorem slide_rim_apply {r : κ → C(unitInterval × unitInterval, unitInterval)}
    {H : unitInterval × (⋃ a, range (C.arc a) : Set X) → X}
    (hHv : ∀ t a s,
      H (t, ⟨C.arc a s, mem_iUnion.2 ⟨a, mem_range_self s⟩⟩) = C.arc a (r a (t, s)))
    {i : ι} {u : DiscRim} {a : κ} {s : unitInterval} (hs : C.arc a s = C.cell i u.1)
    (t : unitInterval) : H (t, ⟨_, C.cell_rim_mem i u⟩) = C.arc a (r a (t, s)) := by
  rw [← hHv t a s]
  exact congrArg H (Prod.ext rfl (Subtype.ext hs.symm))

omit [Finite ι] in
/-- A slide of the union of the arcs, seen in the rim of a disc. -/
theorem exists_rim_slide (r : κ → C(unitInterval × unitInterval, unitInterval))
    (hre : ∀ a t s, s = 0 ∨ s = 1 → r a (t, s) = s)
    (hrb : ∀ a t, Function.Bijective fun s => r a (t, s))
    (H : unitInterval × (⋃ a, range (C.arc a) : Set X) → X) (hHc : Continuous H)
    (hHv : ∀ t a s,
      H (t, ⟨C.arc a s, mem_iUnion.2 ⟨a, mem_range_self s⟩⟩) = C.arc a (r a (t, s)))
    (i : ι) :
    ∃ h : C(unitInterval × DiscRim, DiscRim),
      (∀ t u, C.cell i (h (t, u)).1 = H (t, ⟨_, C.cell_rim_mem i u⟩)) ∧
      ∀ t, Function.Surjective fun u => h (t, u) := by
  have hemb : IsClosedEmbedding (C.cell i) :=
    (C.cell i).continuous.isClosedEmbedding (C.injective_cell i)
  have hval : ∀ t (u : DiscRim), ∃ a s, C.arc a s = C.cell i u.1 ∧
      H (t, ⟨_, C.cell_rim_mem i u⟩) = C.arc a (r a (t, s)) := fun t u => by
    obtain ⟨a, s, hs⟩ := C.rim_subset i u.1 u.2
    exact ⟨a, s, hs, C.slide_rim_apply hHv hs t⟩
  have hmem : ∀ p : unitInterval × DiscRim,
      H (p.1, ⟨_, C.cell_rim_mem i p.2⟩) ∈ range (C.cell i) := fun ⟨t, u⟩ => by
    obtain ⟨a, s, hs, he⟩ := hval t u
    rw [he]
    by_cases h01 : s = 0 ∨ s = 1
    · rw [hre a t s h01, hs]
      exact mem_range_self _
    · push Not at h01
      exact C.arc_subset i a s h01.1 h01.2 (hs ▸ mem_range_self _) (mem_range_self _)
  let e := hemb.isEmbedding.toHomeomorph
  let h₀ : unitInterval × DiscRim → closedBall (0 : ℂ) 1 := fun p => e.symm ⟨_, hmem p⟩
  have hh₀ : ∀ p, C.cell i (h₀ p) = H (p.1, ⟨_, C.cell_rim_mem i p.2⟩) := fun p =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hh₀n : ∀ p, ‖(h₀ p : ℂ)‖ = 1 := fun p => C.norm_eq_one_iff.2 (by
    obtain ⟨a, s, -, he⟩ := hval p.1 p.2
    rw [hh₀, he]
    exact ⟨a, mem_range_self _⟩)
  refine ⟨⟨fun p => ⟨h₀ p, hh₀n p⟩, Continuous.subtype_mk (e.symm.continuous.comp
    (Continuous.subtype_mk (hHc.comp (by fun_prop)) _)) _⟩, fun t u => hh₀ (t, u), fun t u => ?_⟩
  obtain ⟨a, s, hs⟩ := C.rim_subset i u.1 u.2
  obtain ⟨s', hs'⟩ := (hrb a t).2 s
  replace hs' : r a (t, s') = s := hs'
  have hin : C.arc a s' ∈ range (C.cell i) := by
    by_cases h01 : s' = 0 ∨ s' = 1
    · rw [hre a t s' h01] at hs'
      exact hs' ▸ hs.symm ▸ mem_range_self u.1
    · have hne : ∀ e, e = 0 ∨ e = 1 → s ≠ e := fun e he hse => h01
        ((hrb a t).1 (hs'.trans (hse.trans (hre a t e he).symm)) ▸ he)
      exact C.arc_subset i a s (hne 0 (.inl rfl)) (hne 1 (.inr rfl))
        (hs ▸ mem_range_self _) (mem_range_self s')
  obtain ⟨z, hz⟩ := hin
  refine ⟨⟨z, C.norm_eq_one_iff.2 ⟨a, s', hz.symm⟩⟩, Subtype.ext (C.injective_cell i ?_)⟩
  show C.cell i (h₀ (t, ⟨z, _⟩)) = _
  rw [hh₀, ← hs, ← hs', ← hHv]
  exact congrArg H (Prod.ext rfl (Subtype.ext hz))

/-- Maps of the rims which agree on the arcs extend by cones over the discs. -/
theorem exists_cone_extension (H : unitInterval × (⋃ a, range (C.arc a) : Set X) → X)
    (h : ι → C(unitInterval × DiscRim, DiscRim))
    (hh : ∀ i t u, C.cell i (h i (t, u)).1 = H (t, ⟨_, C.cell_rim_mem i u⟩)) :
    ∃ G : C(unitInterval × X, X), ∀ t i ρ u,
      G (t, C.cell i (discRadius (ρ, u))) = C.cell i (discRadius (ρ, h i (t, u))) := by
  let P := ι × (unitInterval × DiscRim)
  let π : P → X := fun p => C.cell p.1 (discRadius p.2)
  let Ψ : unitInterval × P → X := fun p =>
    C.cell p.2.1 (discRadius (p.2.2.1, h p.2.1 (p.1, p.2.2.2)))
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have : CompactSpace DiscRim := isCompact_iff_compactSpace.1
    (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact
  have hπc : Continuous π := continuous_prod_of_discrete_left.2 fun i =>
    (C.cell i).continuous.comp continuous_discRadius
  have hΨc : Continuous Ψ := by
    have : Continuous fun p : ι × (unitInterval × unitInterval × DiscRim) =>
        Ψ (p.2.1, p.1, p.2.2) := continuous_prod_of_discrete_left.2 fun i =>
      (C.cell i).continuous.comp (continuous_discRadius.comp (continuous_snd.fst.prodMk
        ((h i).continuous.comp (continuous_fst.prodMk continuous_snd.snd))))
    exact this.comp (by fun_prop :
      Continuous fun p : unitInterval × (ι × (unitInterval × DiscRim)) => (p.2.1, p.1, p.2.2))
  have hπs : Function.Surjective π := fun x => by
    obtain ⟨i, z, rfl⟩ := C.cover x
    obtain ⟨p, rfl⟩ := surjective_discRadius z
    exact ⟨(i, p), rfl⟩
  have hfib : ∀ t p p', π p = π p' → Ψ (t, p) = Ψ (t, p') := by
    rintro t ⟨i, ρ, u⟩ ⟨j, σ, v⟩ hp
    rcases C.eq_of_cell_discRadius_eq hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h0 | rfl⟩
    · simp only [π, Ψ, discRadius_one] at hp ⊢
      rw [hh, hh]
      exact congrArg H (Prod.ext rfl (Subtype.ext hp))
    · exact congrArg (C.cell i) (discRadius_eq_of_zero h0 _ _)
    · rfl
  let G : unitInterval × X → X := fun p => Ψ (p.1, (hπs p.2).choose)
  have hG : ∀ t p, G (t, π p) = Ψ (t, p) := fun t p => hfib t _ _ (hπs (π p)).choose_spec
  have hc : Continuous fun p : unitInterval × P => (p.1, π p.2) := by fun_prop
  refine ⟨⟨G, (hc.isClosedMap.isQuotientMap hc
      (fun ⟨t, x⟩ => ⟨(t, (hπs x).choose), Prod.ext rfl (hπs x).choose_spec⟩)).continuous_iff.2 ?_⟩,
    fun t i ρ u => hG t (i, ρ, u)⟩
  rw [show G ∘ (fun p : unitInterval × P => (p.1, π p.2)) = Ψ from funext fun p => hG p.1 p.2]
  exact hΨc

omit [Finite ι] [T2Space X] in
/-- The cone over bijections of the rims is a bijection. -/
theorem bijective_cone (t : unitInterval)
    (H : unitInterval × (⋃ a, range (C.arc a) : Set X) → X)
    (hH : Function.Injective fun x => H (t, x))
    (h : ι → C(unitInterval × DiscRim, DiscRim))
    (hh : ∀ i t u, C.cell i (h i (t, u)).1 = H (t, ⟨_, C.cell_rim_mem i u⟩))
    (hsurj : ∀ i, Function.Surjective fun u => h i (t, u)) (G : unitInterval × X → X)
    (hG : ∀ t i ρ u, G (t, C.cell i (discRadius (ρ, u))) = C.cell i (discRadius (ρ, h i (t, u)))) :
    Function.Bijective fun x => G (t, x) := by
  refine ⟨fun x x' hxx => ?_, fun y => ?_⟩
  · obtain ⟨i, z, rfl⟩ := C.cover x
    obtain ⟨⟨ρ, u⟩, rfl⟩ := surjective_discRadius z
    obtain ⟨j, w, rfl⟩ := C.cover x'
    obtain ⟨⟨σ, v⟩, rfl⟩ := surjective_discRadius w
    simp only [hG] at hxx
    rcases C.eq_of_cell_discRadius_eq hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h0 | huv⟩
    · simp only [discRadius_one] at hxx ⊢
      rw [hh, hh] at hxx
      exact congrArg Subtype.val (hH hxx)
    · exact congrArg (C.cell i) (discRadius_eq_of_zero h0 _ _)
    · have := congrArg (fun z : DiscRim => C.cell i z.1) huv
      simp only [hh] at this
      rw [show u = v from Subtype.ext (C.injective_cell i (congrArg Subtype.val (hH this) :))]
  · obtain ⟨i, z, rfl⟩ := C.cover y
    obtain ⟨⟨ρ, u⟩, rfl⟩ := surjective_discRadius z
    obtain ⟨v, rfl⟩ := hsurj i u
    exact ⟨_, hG t i ρ v⟩

/-- **Cones.**  A slide of the arcs extends by cones over the discs to an isotopy from a
homeomorphism which keeps the discs. -/
theorem exists_cone_slide [Finite κ] [CompactSpace X]
    (r : κ → C(unitInterval × unitInterval, unitInterval)) (hr1 : ∀ a s, r a (1, s) = s)
    (hre : ∀ a t s, s = 0 ∨ s = 1 → r a (t, s) = s)
    (hrb : ∀ a t, Function.Bijective fun s => r a (t, s)) {G : Subgroup (X ≃ₜ X)}
    (hG : ∀ g : X ≃ₜ X, (∀ a, (∀ t s, r a (t, s) = s) → ∀ s, g (C.arc a s) = C.arc a s) → g ∈ G) :
    ∃ k₀ : X ≃ₜ X, IsotopicThrough G k₀ 1 ∧ (∀ a s, k₀ (C.arc a s) = C.arc a (r a (0, s))) ∧
      ∀ j, k₀ '' range (C.cell j) ⊆ range (C.cell j) := by
  obtain ⟨H, hHc, hHv, hHbij⟩ := C.exists_union_slide r hre hrb
  choose h hh hsurj using C.exists_rim_slide r hre hrb H hHc hHv
  obtain ⟨M, hM⟩ := C.exists_cone_extension H h hh
  have hbij : ∀ t, Function.Bijective fun x => M (t, x) := fun t =>
    C.bijective_cone t H (hHbij t).1 h hh (fun i => hsurj i t) M hM
  -- the values on the arcs
  have harc : ∀ t a s, M (t, C.arc a s) = C.arc a (r a (t, s)) := fun t a s => by
    obtain ⟨i, z, hz⟩ := C.cover (C.arc a s)
    let u : DiscRim := ⟨z, C.norm_eq_one_iff.2 ⟨a, s, hz.symm⟩⟩
    have hu := hM t i 1 u
    rw [discRadius_one, discRadius_one, hh] at hu
    rw [C.slide_rim_apply hHv (u := u) hz.symm] at hu
    rw [← hz]
    exact hu
  have hstage : ∀ t, ∃ k' ∈ G, ∀ x, k' x = M (t, x) := fun t =>
    ⟨(M.continuous.comp (by fun_prop : Continuous fun x => (t, x))).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ (hbij t)), hG _ fun a ha s => (harc t a s).trans (by rw [ha]),
      fun x => rfl⟩
  have hM1 : ∀ x, M (1, x) = x := fun x => by
    obtain ⟨i, z, rfl⟩ := C.cover x
    obtain ⟨⟨ρ, u⟩, rfl⟩ := surjective_discRadius z
    rw [hM]
    obtain ⟨a, s, hs⟩ := C.rim_subset i u.1 u.2
    rw [show h i (1, u) = u from Subtype.ext (C.injective_cell i (by
      rw [hh, C.slide_rim_apply hHv hs, hr1, hs]))]
  obtain ⟨k₀, -, hk₀⟩ := hstage 0
  refine ⟨k₀, isotopicThrough_iff.2 ⟨M, fun x => (hk₀ x).symm, hM1, hstage⟩,
    fun a s => (hk₀ _).trans (harc 0 a s), ?_⟩
  rintro j _ ⟨_, ⟨z, rfl⟩, rfl⟩
  obtain ⟨⟨ρ, u⟩, rfl⟩ := surjective_discRadius z
  rw [hk₀, hM]
  exact mem_range_self _

/-- **A homeomorphism that keeps each disc and each arc of a cell system, and fixes the end
points of the arcs, is isotopic to the identity**, through homeomorphisms that fix the arcs which it
fixes. -/
theorem isotopicThrough_one [Finite κ] [CompactSpace X] (k : X ≃ₜ X)
    (hcell : ∀ i, k '' range (C.cell i) = range (C.cell i))
    (harc : ∀ a, k '' range (C.arc a) = range (C.arc a))
    (hend : ∀ a s, s = 0 ∨ s = 1 → k (C.arc a s) = C.arc a s) {G : Subgroup (X ≃ₜ X)}
    (hG : ∀ g : X ≃ₜ X,
      (∀ a, (∀ s, k (C.arc a s) = C.arc a s) → ∀ s, g (C.arc a s) = C.arc a s) → g ∈ G) :
    IsotopicThrough G k 1 := by
  classical
  choose r hr0 hr1 hrk hrb using fun a => C.exists_arc_slide k a (harc a) (hend a)
  have hre : ∀ a t s, s = 0 ∨ s = 1 → r a (t, s) = s := fun a t s hs => hrk a t s (hend a s hs)
  obtain ⟨k₀, hiso, hk₀r, hsub⟩ := C.exists_cone_slide r hr1 hre hrb fun g hg =>
    hG g fun a ha => hg a fun t s => hrk a t s (ha s)
  have hk₀arc : ∀ a s, k₀ (C.arc a s) = k (C.arc a s) := fun a s => by rw [hk₀r, hr0]
  have hk₀cell : ∀ i, k₀ '' range (C.cell i) = range (C.cell i) := by
    intro i
    refine (hsub i).antisymm ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := k₀.surjective (C.cell i z)
    obtain ⟨j, w, rfl⟩ := C.cover x
    obtain ⟨w', hw'⟩ := hsub j (mem_image_of_mem k₀ (mem_range_self w))
    by_cases hz : ‖(z : ℂ)‖ < 1
    · rw [show i = j from C.eq_of_cell_eq i j z w' hz (hw'.trans hx).symm]
      exact ⟨_, mem_range_self w, by rw [hx, show i = j from
        C.eq_of_cell_eq i j z w' hz (hw'.trans hx).symm]⟩
    · have hz1 : ‖(z : ℂ)‖ = 1 :=
        (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt hz
      obtain ⟨a, s, hs⟩ := C.rim_subset i z hz1
      obtain ⟨_, ⟨s', rfl⟩, hks⟩ := (harc a).superset (mem_range_self s)
      refine ⟨C.arc a s', ?_, by rw [hk₀arc, hks, hs]⟩
      by_cases h01 : s' = 0 ∨ s' = 1
      · rw [hend a s' h01] at hks
        exact hks.symm ▸ hs.symm ▸ mem_range_self z
      · have hne : ∀ e, e = 0 ∨ e = 1 → s ≠ e := fun e he h => h01 (by
          rw [h, ← hend a e he] at hks
          exact C.injective_arc a (k.injective hks) ▸ he)
        exact C.arc_subset i a s (hne 0 (.inl rfl)) (hne 1 (.inr rfl)) (hs ▸ mem_range_self z)
          (mem_range_self s')
  have hm := C.isotopicThrough_one_of_fixes (fun g hg => hG g fun a _ => hg a) (k₀⁻¹ * k)
    (fun i => by
    rw [show ⇑(k₀⁻¹ * k) = k₀.symm ∘ k from rfl, image_comp, hcell]
    conv_lhs => rw [← hk₀cell i]
    exact k₀.toEquiv.symm_image_image _) fun a s => by
    rw [show (k₀⁻¹ * k) (C.arc a s) = k₀.symm (k (C.arc a s)) from rfl, ← hk₀arc]
    exact k₀.symm_apply_apply _
  simpa using hiso.mul_one hm

end CellSystem

end NormalSurfaces.Conjugacy
