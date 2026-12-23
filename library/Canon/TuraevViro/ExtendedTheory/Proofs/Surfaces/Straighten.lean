/-
Triangulated curves made of class C1.
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Shear
import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential
import Mathlib.Topology.UnitInterval

/-!
# Straightening a triangulated curve

In a curve in which every arc has a regular `C¹` parametrisation, a topological triangulation
becomes one of class `C¹` by reparametrising each edge.

## Main results

* `TuraevViro.Surfaces.isOfClass_of_edges`: triangulated curves with regular edges.
* `TuraevViro.Surfaces.exists_straightening`: the reparametrised triangulation.
-/

open Function Set AbstractSimplicialComplex
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace TuraevViro.Surfaces

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X]
  [IsManifold (𝓡 1) 1 X]

variable (X) in
/-- Every arc has a regular parametrisation of class `C¹`. -/
def HasRegularArcs : Prop :=
  ∀ γ : C(I, X), Injective γ → ∃ (g : ℝ → X) (h : ℝ → ℝ),
    ContMDiff 𝓘(ℝ) (𝓡 1) 1 g ∧ (∀ s, Injective (mfderiv 𝓘(ℝ) (𝓡 1) g s)) ∧
    Continuous h ∧ StrictMonoOn h I ∧ h 0 = 0 ∧ h 1 = 1 ∧ ∀ s : I, g (h s) = γ s

/-- The edges, each listed upwards. -/
def edges (T : TriangulationB X) : Finset (Fin T.numVertices × Fin T.numVertices) :=
  open scoped Classical in
    Finset.univ.filter fun p => p.1 < p.2 ∧ {p.1, p.2} ∈ T.faces

omit [IsManifold (𝓡 1) 1 X] in
/-- A simplex of a triangulated curve is a vertex or an edge. -/
theorem exists_edge_of_card {T : TriangulationB X} {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.faces) : (∃ a, s = {a}) ∨ ∃ p ∈ edges T, s = {p.1, p.2} := by
  have h1 := (T.nonempty_of_mem s hs).card_pos
  have h2 := T.card_le_of_chartedSpace (n := 1) hs
  obtain h | h : s.card = 1 ∨ s.card = 2 := by omega
  · exact Or.inl (Finset.card_eq_one.1 h)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
  rcases hab.lt_or_gt with hl | hl
  · exact Or.inr ⟨(a, b), by simp [edges, hl, hs], rfl⟩
  · exact Or.inr ⟨(b, a), by simp [edges, hl, Finset.pair_comm b a, hs], Finset.pair_comm a b⟩

omit [IsManifold (𝓡 1) 1 X] in
theorem isShear_edges {T : TriangulationB X}
    {h : Fin T.numVertices × Fin T.numVertices → ℝ → ℝ}
    (hc : ∀ p ∈ edges T, Continuous (h p)) (hm : ∀ p ∈ edges T, StrictMonoOn (h p) I)
    (h0 : ∀ p ∈ edges T, h p 0 = 0) (h1 : ∀ p ∈ edges T, h p 1 = 1) :
    IsShear T.complex (edges T) fun p _ => h p := by
  classical
  refine ⟨fun p hp => (Finset.mem_filter.1 hp).2.1.ne, fun p hp => (hc p hp).comp continuous_snd,
    fun p hp _ => h0 p hp, fun p hp _ => h1 p hp, fun p hp _ _ => hm p hp,
    fun s hs p hp q hq hp1 hp2 hq1 hq2 => ?_⟩
  have hp' := (Finset.mem_filter.1 hp).2.1
  have hq' := (Finset.mem_filter.1 hq).2.1
  have hc2 : s.card ≤ 1 + 1 := T.card_le_of_chartedSpace (n := 1) hs
  have hsp : ({p.1, p.2} : Finset (Fin T.numVertices)) = s :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hp1, hp2])
      (by rw [Finset.card_pair hp'.ne]; omega)
  rw [← hsp] at hq1 hq2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
  ext <;> omega

/-- A point of an edge by its barycentric coordinate. -/
theorem mem_and_eq_of_mem_pair {V : Type*} [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b)
    {y : V → ℝ} (hy : y ∈ closedFace ({a, b} : Finset V)) :
    y b ∈ I ∧ y = Pi.single a (1 - y b) + Pi.single b (y b) := by
  have h := hy.1.2
  rw [Fintype.sum_eq_add a b hab fun w hw => hy.2 w (by simpa using hw)] at h
  refine ⟨⟨hy.1.1 b, by linarith [hy.1.1 a]⟩, funext fun v => ?_⟩
  by_cases hva : v = a
  · subst hva
    simpa [hab] using eq_sub_of_add_eq h
  by_cases hvb : v = b
  · subst hvb
    simp [hab.symm]
  rw [hy.2 v (by simp [hva, hvb])]
  simp [hva, hvb]

/-- **A triangulated curve with regular edges is of class `C¹`.** -/
theorem isOfClass_of_edges {T : TriangulationB X}
    (h : ∀ p ∈ edges T, ∃ g : ℝ → X, ContMDiff 𝓘(ℝ) (𝓡 1) 1 g ∧
      (∀ s, Injective (mfderiv 𝓘(ℝ) (𝓡 1) g s)) ∧
      ∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace ({p.1, p.2} : Finset (Fin T.numVertices)) →
        g ((y : Fin T.numVertices → ℝ) p.2) = T.toHomeomorph y) :
    T.IsOfClass (𝓡 1) 1 := by
  classical
  refine ⟨le_rfl, fun s hs => ?_⟩
  rcases exists_edge_of_card hs with ⟨a, rfl⟩ | ⟨⟨a, b⟩, hp, rfl⟩
  · have hpt : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace {a} →
        (y : Fin T.numVertices → ℝ) = Pi.single a 1 := fun y hy => funext fun v => by
      by_cases hv : v = a
      · subst hv
        have := hy.1.2
        rw [Fintype.sum_eq_single v fun w hw => hy.2 w (by simpa using hw)] at this
        simpa using this
      · rw [hy.2 v (by simpa using hv), Pi.single_eq_of_ne hv]
    let y₀ : T.complex.stdRealization :=
      ⟨_, closedFace_subset_realization T.complex hs
        (single_mem_closedFace (Finset.mem_singleton_self a))⟩
    refine ⟨fun _ => T.toHomeomorph y₀, fun y hy => congrArg T.toHomeomorph (Subtype.ext
      (hpt _ hy).symm), contMDiffOn_const, fun y _ L _ v hv hsum _ => funext fun i => ?_⟩
    by_cases hi : i = a
    · subst hi
      rwa [Fintype.sum_eq_single i fun w hw => hv w (by simpa using hw)] at hsum
    · exact hv i (by simpa using hi)
  have hab : a < b := (Finset.mem_filter.1 hp).2.1
  obtain ⟨g, hg, hgd, hgT⟩ := h _ hp
  have hproj : ContMDiff 𝓘(ℝ, Fin T.numVertices → ℝ) 𝓘(ℝ) 1 fun w : Fin T.numVertices → ℝ => w b :=
    (contDiff_apply ℝ ℝ b).contMDiff
  refine ⟨fun w => g (w b), fun y hy => hgT y hy, (hg.comp hproj).contMDiffOn, ?_⟩
  intro y hy L hL v hv hsum hLv
  have hva : v a = -v b := by
    rw [Fintype.sum_eq_add a b hab.ne fun w hw => hv w (by simpa using hw)] at hsum
    linarith
  let d : Fin T.numVertices → ℝ := Pi.single b 1 - Pi.single a 1
  have hvd : v = v b • d := funext fun w => by
    by_cases hwa : w = a
    · subst hwa; simp [d, hab.ne, hva]
    by_cases hwb : w = b
    · subst hwb; simp [d, hab.ne']
    simp [d, hwa, hwb, hv w (by simp [hwa, hwb])]
  let c : ℝ → (Fin T.numVertices → ℝ) := fun t => Pi.single a 1 + t • d
  have hcI : MapsTo c I (closedFace ({a, b} : Finset _)) := fun t ht => by
    have : c t = (1 - t) • Pi.single a 1 + t • Pi.single b 1 := by
      simp only [c, d, smul_sub, sub_smul, one_smul]
      abel
    rw [this]
    exact convex_closedFace _ (single_mem_closedFace (by simp)) (single_mem_closedFace (by simp))
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  obtain ⟨hyI, hye⟩ := mem_and_eq_of_mem_pair hab.ne hy
  have hcy : c (y b) = y :=
    Eq.trans (by simp [c, d, smul_sub, Pi.single_sub, ← Pi.single_smul]; abel) hye.symm
  have hcd : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, Fin T.numVertices → ℝ) c I (y b)
      (ContinuousLinearMap.toSpanSingleton ℝ d) :=
    (((hasDerivAt_id (y b)).smul_const d).const_add _).hasFDerivAt.congr_fderiv
      (congrArg (ContinuousLinearMap.toSpanSingleton ℝ) (one_smul ℝ d))
        |>.hasMFDerivAt.hasMFDerivWithinAt
  have hL' : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 1) (fun w => g (w b))
      (closedFace ({a, b} : Finset _)) (c (y b)) L := by rw [hcy]; exact hL
  have hcomp := hL'.comp (y b) hcd hcI
  have hgc : ((fun w : Fin T.numVertices → ℝ => g (w b)) ∘ c) = g :=
    funext fun t => by simp [c, d, hab.ne']
  rw [hgc] at hcomp
  have heq := (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc zero_lt_one (y b) hyI)).eq hcomp
    ((hg.mdifferentiableAt one_ne_zero).hasMFDerivAt.hasMFDerivWithinAt)
  have hLd : L d = mfderiv 𝓘(ℝ) (𝓡 1) g (y b) (1 : ℝ) := by
    have := congrArg (fun M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => M 1) heq
    refine Eq.trans ?_ this
    show L d = L ((1 : ℝ) • d)
    rw [one_smul]
  rcases eq_or_ne (v b) 0 with h0 | h0
  · rw [hvd, h0, zero_smul]
  have h2 : v b • L d = 0 := (map_smul L (v b) d).symm.trans ((congrArg L hvd).symm.trans hLv)
  have hd0 : L d = 0 := (smul_eq_zero.1 h2).resolve_left h0
  exact absurd (hgd (y b) ((hLd.symm.trans hd0).trans (map_zero _).symm)) (one_ne_zero (α := ℝ))

/-- The triangulation read through a homeomorphism of its realisation. -/
abbrev reparametrise {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (e : T.complex.stdRealization ≃ₜ T.complex.stdRealization) : TriangulationB X :=
  { T with toHomeomorph := e.trans T.toHomeomorph }

/-- **Straightening.**  A shear of the edges carries the triangulation to one of class `C¹`. -/
theorem exists_straightening (hX : HasRegularArcs X) (T : TriangulationB X) :
    ∃ (h : Fin T.numVertices × Fin T.numVertices → ℝ → ℝ)
      (e : T.complex.stdRealization ≃ₜ T.complex.stdRealization),
      IsShear T.complex (edges T) (fun p _ => h p) ∧
      (∀ y, (e y : Fin T.numVertices → ℝ) = shearMap (edges T) (fun p _ => h p) y) ∧
      (reparametrise T e.symm).IsOfClass (𝓡 1) 1 := by
  classical
  have hex : ∀ p : edges T, ∃ (γ : C(I, X)), Injective γ ∧ ∀ (s : I) (y : T.complex.stdRealization),
      (y : Fin T.numVertices → ℝ) = Pi.single p.1.1 (1 - (s : ℝ)) + Pi.single p.1.2 (s : ℝ) →
      T.toHomeomorph y = γ s := by
    rintro ⟨⟨a, b⟩, hp⟩
    obtain ⟨-, hab, hf⟩ := Finset.mem_filter.1 hp
    let c : I → (Fin T.numVertices → ℝ) := fun s => Pi.single a (1 - (s : ℝ)) + Pi.single b (s : ℝ)
    have hmem : ∀ s, c s ∈ closedFace ({a, b} : Finset _) := fun s => by
      refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
      · simp only [c, Pi.add_apply, Pi.single_apply]
        have := s.2.1; have := s.2.2
        split_ifs <;> linarith
      · simp [c, Finset.sum_add_distrib]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [c, hv.1, hv.2]
    let cr : C(I, T.complex.stdRealization) :=
      ⟨fun s => ⟨c s, closedFace_subset_realization T.complex hf (hmem s)⟩,
        Continuous.subtype_mk (continuous_pi fun v => by
          simp only [c, Pi.add_apply, Pi.single_apply]
          split_ifs <;> fun_prop) _⟩
    refine ⟨(T.toHomeomorph : C(T.complex.stdRealization, X)).comp cr, fun s s' he => ?_,
      fun s y hy => congrArg T.toHomeomorph (Subtype.ext hy)⟩
    have := congrFun (congrArg Subtype.val (T.toHomeomorph.injective he)) b
    exact Subtype.ext (by simpa [cr, c, hab.ne'] using this)
  choose γ hγi hγ using hex
  choose g h hg hgd hc hm h0 h1 hgh using fun p : edges T => hX (γ p) (hγi p)
  let h' : Fin T.numVertices × Fin T.numVertices → ℝ → ℝ := fun p =>
    if hp : p ∈ edges T then h ⟨p, hp⟩ else id
  have hh : ∀ p (hp : p ∈ edges T), h' p = h ⟨p, hp⟩ := fun p hp => dif_pos hp
  have hS : IsShear T.complex (edges T) fun p _ => h' p :=
    isShear_edges (fun p hp => by rw [hh p hp]; exact hc _)
      (fun p hp => by rw [hh p hp]; exact hm _)
      (fun p hp => by rw [hh p hp]; exact h0 _) (fun p hp => by rw [hh p hp]; exact h1 _)
  obtain ⟨e, he⟩ := hS.exists_homeomorph
  have hpre : ∀ {s}, s ∈ T.faces → ∀ {y : T.complex.stdRealization},
      (y : Fin T.numVertices → ℝ) ∈ closedFace s →
        (e.symm y : Fin T.numVertices → ℝ) ∈ closedFace s := fun {s} hs {y} hy => by
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (e.symm y).2
    refine ⟨hyt.1, fun v hv => (hS.apply_eq_zero_iff ht hyt v).1 ?_⟩
    rw [← he, e.apply_symm_apply]
    exact hy.2 v hv
  refine ⟨h', e, hS, he, isOfClass_of_edges fun p (hp : p ∈ edges T) =>
    ⟨g ⟨p, hp⟩, hg _, hgd _, fun y hy => ?_⟩⟩
  obtain ⟨-, hab, hf⟩ := Finset.mem_filter.1 hp
  set x := e.symm y
  have hyx : y = e x := (e.apply_symm_apply y).symm
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
  have hx : (x : Fin T.numVertices → ℝ) ∈ closedFace ({p.1, p.2} : Finset _) :=
    ⟨hxt.1, fun v hv => (hS.apply_eq_zero_iff ht hxt v).1 (by rw [← he, ← hyx]; exact hy.2 v hv)⟩
  obtain ⟨hxI, hxe⟩ := mem_and_eq_of_mem_pair hab.ne hx
  have hy' : (y : Fin T.numVertices → ℝ) p.2 = h ⟨p, hp⟩ ((x : Fin T.numVertices → ℝ) p.2) := by
    have hsum := hx.1.2
    rw [Fintype.sum_eq_add p.1 p.2 hab.ne fun w hw => hx.2 w (by simpa using hw)] at hsum
    rw [hyx, he, (hS.apply_of_edge hf hx hp (by simp) (by simp)).2.1]
    simp [hsum, hh _ hp]
  exact (congrArg (g ⟨p, hp⟩) hy').trans ((hgh _ ⟨_, hxI⟩).trans (hγ ⟨p, hp⟩ ⟨_, hxI⟩ x hxe).symm)

end TuraevViro.Surfaces
