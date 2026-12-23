import Canon.Other.Proofs.Lemmas.Algebra.Homology.CocycleChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SkeletalDeformation

/-!
# Labelling singular simplices by cocycles

Let the homotopy groups of a path-connected space vanish in positive degrees below `N` and in the
degrees above `N` up to `q`, and let a degree of the `N`-simplices with constant frontier classify
them up to homotopy and vanish on boundaries. A simplex with constant `(N - 1)`-skeleton is
labelled by the cocycle of the degrees of its `N`-dimensional faces; fillers give a map back and a
homotopy. So a multiple that kills the chains on cocycles in degree `q` kills the homology of the
space in that degree.

## Main statements

* `Canon.exists_simplex_of_signed_sum_eq_zero`
* `Canon.exists_boundary_eq_nsmul_of_degree`
-/

noncomputable section

open Finsupp Set
open scoped Topology Topology.Homotopy

namespace Canon

variable {X : Type} [TopologicalSpace X] {n N : ℕ}

/-- A simplex of dimension `N` is based below `N` exactly when its frontier is at the base point. -/
theorem isBasedBelow_iff_frontier {x₀ : X} {σ : SingularSimplex X N} :
    IsBasedBelow x₀ N σ ↔ ∀ t ∈ simplexFrontier N, σ t = x₀ := by
  refine forall_congr' fun t => imp_congr_left ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · by_contra hne
    simp only [simplexFrontier, mem_ofPred_eq, not_exists] at hne
    rw [Set.eq_univ_of_forall (s := {k | t k ≠ 0}) hne, Set.ncard_univ, Nat.card_fin] at h
    omega
  · refine Nat.le_of_lt_succ (lt_of_lt_of_eq (Set.ncard_lt_ncard (ssubset_univ_iff.2 fun h => ?_))
      (by rw [Set.ncard_univ, Nat.card_fin]))
    exact (show k ∈ {k | t k ≠ 0} from h ▸ mem_univ k) hk

/-- The simplex spanned by some of the vertices of a simplex. -/
def subSimplex {p q : ℕ} (σ : SingularSimplex X q) (v : Fin (p + 1) → Fin (q + 1)) :
    SingularSimplex X p :=
  σ.comp ⟨stdSimplex.map v, stdSimplex.continuous_map v⟩

theorem subSimplex_id (σ : SingularSimplex X n) : subSimplex σ id = σ :=
  ContinuousMap.ext fun t => congrArg σ (stdSimplex.map_id_apply t)

theorem subSimplex_face (σ : SingularSimplex X (n + 1)) (i : Fin (n + 2)) {p : ℕ}
    (v : Fin (p + 1) → Fin (n + 1)) :
    subSimplex (σ.face i) v = subSimplex σ (i.succAbove ∘ v) :=
  ContinuousMap.ext fun _ => congrArg σ (stdSimplex.map_comp_apply ..)

theorem face_subSimplex {p q : ℕ} (σ : SingularSimplex X q) (v : Fin (p + 2) → Fin (q + 1))
    (i : Fin (p + 2)) : (subSimplex σ v).face i = subSimplex σ (v ∘ i.succAbove) :=
  ContinuousMap.ext fun _ => congrArg σ (stdSimplex.map_comp_apply ..)

/-- Pushing weights along an injection keeps the number of non-zero ones. -/
theorem ncard_support_map {p q : ℕ} {v : Fin (p + 1) → Fin (q + 1)} (hv : Function.Injective v)
    (t : ClosedSimplex p) : {k | stdSimplex.map v t k ≠ 0}.ncard = {k | t k ≠ 0}.ncard := by
  rw [← Set.ncard_image_of_injective _ hv]
  congr 1
  ext k
  by_cases hk : k ∈ range v
  · obtain ⟨j, rfl⟩ := hk
    simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.filter_eq', hv.eq_iff,
      hv.mem_set_image]
  · simp only [mem_ofPred_eq, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [Finset.filter_false_of_mem fun j _ h => hk ⟨j, h⟩, Finset.sum_empty]
    simp only [ne_eq, not_true, false_iff]
    rintro ⟨j, -, hj⟩
    exact hk ⟨j, hj⟩

theorem IsBasedBelow.subSimplex {x₀ : X} {p q : ℕ} {σ : SingularSimplex X q}
    (h : IsBasedBelow x₀ N σ) {v : Fin (p + 1) → Fin (q + 1)} (hv : Function.Injective v) :
    IsBasedBelow x₀ N (subSimplex σ v) := fun t ht => h _ ((ncard_support_map hv t).trans_le ht)

theorem IsBasedBelow.face {x₀ : X} {σ : SingularSimplex X (n + 1)} (h : IsBasedBelow x₀ N σ)
    (i : Fin (n + 2)) : IsBasedBelow x₀ N (σ.face i) :=
  h.subSimplex Fin.succAbove_right_injective

/-- A degree on the `N`-simplices with constant frontier: it vanishes on the boundaries of based
simplices, takes every value, and classifies them up to homotopy keeping the frontier fixed. -/
structure IsSimplexDegree (x₀ : X) (N : ℕ) (deg : SingularSimplex X N → ℤ) : Prop where
  sum_eq_zero : ∀ σ : SingularSimplex X (N + 1), IsBasedBelow x₀ N σ →
    ∑ i : Fin (N + 2), (-1) ^ (i : ℕ) * deg (σ.face i) = 0
  exists_eq : ∀ m, ∃ σ, IsBasedBelow x₀ N σ ∧ deg σ = m
  homotopic : ∀ σ τ, IsBasedBelow x₀ N σ → IsBasedBelow x₀ N τ → deg σ = deg τ →
    ∃ G : C(ClosedSimplex N × unitInterval, X), (∀ t, G (t, 0) = σ t) ∧ (∀ t, G (t, 1) = τ t) ∧
      ∀ t ∈ simplexFrontier N, ∀ u, G (t, u) = x₀

/-- Pushing towards the facet opposite to the first vertex retracts a simplex onto its horn. -/
theorem exists_horn_retraction (n : ℕ) :
    ∃ r : C(ClosedSimplex (n + 1), simplexFrontier (n + 1)),
      ∀ t : ClosedSimplex (n + 1), (∃ i, i ≠ 0 ∧ t i = 0) → (r t).1 = t := by
  let m : ClosedSimplex (n + 1) → ℝ := fun t =>
    Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 1) => t j.succ
  let w : ClosedSimplex (n + 1) → Fin (n + 2) → ℝ := fun t =>
    Fin.cons (t 0 + (n + 1) * m t) fun j => t j.succ - m t
  have hm : Continuous m := Continuous.finset_inf'_apply _ fun j _ =>
    (continuous_apply j.succ).comp continuous_subtype_val
  have hm0 : ∀ t, 0 ≤ m t := fun t => Finset.le_inf' _ _ fun j _ => t.2.1 _
  have hsum : ∀ t : ClosedSimplex (n + 1), t 0 + ∑ j : Fin (n + 1), t j.succ = 1 := fun t =>
    (Fin.sum_univ_succ fun i => t i).symm.trans (stdSimplex.sum_eq_one t)
  have hw : ∀ t, w t ∈ stdSimplex ℝ (Fin (n + 2)) := fun t => by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact add_nonneg (t.2.1 0) (mul_nonneg (by positivity) (hm0 t))
      · exact sub_nonneg.2 (Finset.inf'_le _ (Finset.mem_univ j))
    · rw [Fin.sum_univ_succ]
      simp only [w, Fin.cons_zero, Fin.cons_succ, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith [hsum t]
  have hfr : ∀ t, (⟨w t, hw t⟩ : ClosedSimplex (n + 1)) ∈ simplexFrontier (n + 1) := fun t => by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (n + 1)))
      fun j => t j.succ
    exact ⟨j.succ, by show w t j.succ = 0; simp only [w, Fin.cons_succ, m, hj, sub_self]⟩
  have hwc : Continuous w := continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [w, Fin.cons_zero]
      exact ((continuous_apply 0).comp continuous_subtype_val).add (continuous_const.mul hm)
    · simp only [w, Fin.cons_succ]
      exact ((continuous_apply j.succ).comp continuous_subtype_val).sub hm
  refine ⟨⟨fun t => ⟨⟨w t, hw t⟩, hfr t⟩, (hwc.subtype_mk _).subtype_mk _⟩,
    fun t ⟨i, hi, hti⟩ => ?_⟩
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
  have hmt : m t = 0 := le_antisymm ((Finset.inf'_le _ (Finset.mem_univ j)).trans hti.le) (hm0 t)
  refine stdSimplex.ext (funext (Fin.cases ?_ fun k => ?_))
  · show w t 0 = t 0
    simp [w, hmt]
  · show w t k.succ = t k.succ
    simp [w, hmt]

/-- Coherent based faces whose degrees have alternating sum zero are the faces of a simplex. -/
theorem exists_simplex_of_signed_sum_eq_zero {x₀ : X} {deg : SingularSimplex X N → ℤ}
    (hdeg : IsSimplexDegree x₀ N deg) (F : Fin (N + 2) → SingularSimplex X N)
    (hb : ∀ i, IsBasedBelow x₀ N (F i))
    (hF : ∀ i j s s', facetInclusion i s = facetInclusion j s' → F i s = F j s')
    (h : ∑ i : Fin (N + 2), (-1) ^ (i : ℕ) * deg (F i) = 0) :
    ∃ σ : SingularSimplex X (N + 1), ∀ i, σ.face i = F i := by
  obtain ⟨f, hf⟩ := exists_frontier_map (Z := PUnit.{1})
    (F := fun i => (F i).comp ContinuousMap.fst) fun i j s s' h _ => hF i j s s' h
  obtain ⟨r, hr⟩ := exists_horn_retraction N
  let σ : SingularSimplex X (N + 1) := f.comp (r.prodMk (ContinuousMap.const _ PUnit.unit))
  have hσ : ∀ i, i ≠ 0 → σ.face i = F i := fun i hi => ContinuousMap.ext fun s => by
    refine Eq.trans ?_ (hf i s PUnit.unit)
    exact congrArg f (Prod.ext (Subtype.ext
      (hr _ ⟨i, hi, facetInclusion_apply_self i s⟩)) rfl)
  have hex : ∀ t : ClosedSimplex (N + 1), {k | t k ≠ 0}.ncard ≤ N → ∃ i, i ≠ 0 ∧ t i = 0 := by
    intro t ht
    by_contra hne
    simp only [not_exists, not_and] at hne
    have := Set.ncard_le_ncard (s := ({0}ᶜ : Set (Fin (N + 2)))) (t := {k | t k ≠ 0})
      (fun i hi => hne i hi) (Set.toFinite _)
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin] at this
    exact absurd (this.trans ht) (by omega)
  have hbσ : IsBasedBelow x₀ N σ := fun t ht => by
    obtain ⟨i, hi, hti⟩ := hex t ht
    obtain ⟨s, rfl⟩ := exists_facetInclusion_eq hti
    exact (DFunLike.congr_fun (hσ i hi) s).trans (hb i s (ncard_support_facetInclusion i s ▸ ht))
  have h0 : deg (σ.face 0) = deg (F 0) := by
    have e := hdeg.sum_eq_zero σ hbσ
    rw [Fin.sum_univ_succ] at e h
    have : ∀ i : Fin (N + 1), σ.face i.succ = F i.succ := fun i => hσ _ (Fin.succ_ne_zero i)
    simp only [this] at e
    simp only [Fin.val_zero, pow_zero, one_mul] at e h
    linarith
  obtain ⟨K, hK₀, hK₁, hKb⟩ := hdeg.homotopic _ _ (hbσ.face 0) (hb 0) h0
  classical
  let H : Fin (N + 2) → C(ClosedSimplex N × unitInterval, X) := fun i =>
    if i = 0 then K else (σ.face i).comp ContinuousMap.fst
  have hH₀ : ∀ i s, H i (s, 0) = σ.face i s := fun i s => by
    by_cases hi : i = 0
    · subst hi; simpa [H] using hK₀ s
    · simp [H, hi]
  have hH₁ : ∀ i s, H i (s, 1) = F i s := fun i s => by
    by_cases hi : i = 0
    · subst hi; simpa [H] using hK₁ s
    · simp [H, hi, hσ i hi]
  have hHc : IsFaceCoherent H := fun i j s s' e u => by
    rcases eq_or_ne i j with rfl | hij
    · rw [injective_facetInclusion i e]
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
    have hs : s ∈ simplexFrontier N :=
      ⟨k, by rw [← facetInclusion_apply_succAbove i, hk, e, facetInclusion_apply_self]⟩
    have hs' : s' ∈ simplexFrontier N :=
      ⟨l, by rw [← facetInclusion_apply_succAbove j, hl, ← e, facetInclusion_apply_self]⟩
    have hval : ∀ i s, s ∈ simplexFrontier N → H i (s, u) = x₀ := fun i s hs => by
      by_cases hi : i = 0
      · subst hi; simpa [H] using hKb s hs u
      · simpa [H, hi] using isBasedBelow_iff_frontier.1 (hbσ.face i) s hs
    rw [hval i s hs, hval j s' hs']
  obtain ⟨G, hG₀, hG⟩ := exists_homotopy_of_faces σ hHc hH₀
  exact ⟨endSimplex G, fun i => ContinuousMap.ext fun s => (hG i s 1).trans (hH₁ i s)⟩

/-- The cocycle of the degrees of the `N`-dimensional faces of a based simplex. -/
def cocycleLabel {x₀ : X} {deg : SingularSimplex X N → ℤ} (hdeg : IsSimplexDegree x₀ N deg)
    {p : ℕ} (σ : {σ : SingularSimplex X p // IsBasedBelow x₀ N σ}) : simplexCocycles N p :=
  ⟨fun v => deg (subSimplex σ.1 v), funext fun w => by
    show ∑ i : Fin (N + 2), (-1 : ℤ) ^ (i : ℕ) * deg (subSimplex σ.1 (w ∘ i.succAbove)) = 0
    refine Eq.trans ?_ (hdeg.sum_eq_zero (subSimplex σ.1 w) (σ.2.subSimplex w.injective))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [face_subSimplex]⟩

/-- Every cocycle labels a based simplex, compatibly with faces. -/
theorem exists_labelled_family {x₀ : X} {deg : SingularSimplex X N → ℤ}
    (hdeg : IsSimplexDegree x₀ N deg) (hN : 0 < N) (m : ℕ)
    (hπ : ∀ p, N < p → p < m → Subsingleton (π_ p X x₀)) :
    ∃ Φ : ∀ p, simplexCocycles N p → SingularSimplex X p,
      (∀ p ≤ m, ∀ z, IsBasedBelow x₀ N (Φ p z) ∧
        ∀ v : SimplexFace N p, deg (subSimplex (Φ p z) v) = z.1 v) ∧
      ∀ p < m, ∀ z i, (Φ (p + 1) z).face i = Φ p (simplexCocycles.face i z) := by
  have : Nonempty X := ⟨x₀⟩
  refine (exists_compatible_family (Z := PUnit.{1}) (X := X)
    (A := fun p => simplexCocycles N p) (d := fun p z i => simplexCocycles.face i z)
    (fun p z i j k l h => Subtype.ext (funext fun v => congrArg z.1
      (DFunLike.ext _ _ fun a => congrFun h (v a)))) m
    (fun p z G => IsBasedBelow x₀ N (G.comp ((ContinuousMap.id _).prodMk (.const _ .unit))) ∧
      ∀ v : SimplexFace N p,
        deg (subSimplex (G.comp ((ContinuousMap.id _).prodMk (.const _ .unit))) v) = z.1 v)
    (fun z => ⟨ContinuousMap.const _ x₀, fun _ _ => rfl, fun v => by
      have := Fintype.card_le_of_injective _ v.injective
      simp at this
      omega⟩)
    fun p hp z F hF hcoh => ?_).elim fun G ⟨hP, hnat⟩ => ?_
  rotate_left
  · exact ⟨fun p z => (G p z).comp ((ContinuousMap.id _).prodMk (.const _ .unit)), hP,
      fun p hp z i => ContinuousMap.ext fun s => hnat p hp z i s .unit⟩
  let F' : Fin (p + 2) → SingularSimplex X p := fun i =>
    (F i).comp ((ContinuousMap.id _).prodMk (.const _ .unit))
  suffices hs : ∃ σ : SingularSimplex X (p + 1), (∀ i, σ.face i = F' i) ∧
      IsBasedBelow x₀ N σ ∧ ∀ v : SimplexFace N (p + 1), deg (subSimplex σ v) = z.1 v by
    obtain ⟨σ, hσ, hb, hl⟩ := hs
    exact ⟨σ.comp ContinuousMap.fst, ⟨hb, hl⟩, fun i s _ => DFunLike.congr_fun (hσ i) s⟩
  rcases lt_trichotomy (p + 1) N with hp' | hp' | hp'
  · refine ⟨ContinuousMap.const _ x₀, fun i => ContinuousMap.ext fun s =>
      ((hF i).1 s (le_trans (Set.ncard_le_card _) (by simpa using hp'.le))).symm,
      fun _ _ => rfl, fun v => ?_⟩
    have := Fintype.card_le_of_injective _ v.injective
    simp at this
    omega
  · subst hp'
    obtain ⟨σ, hb, hσ⟩ := hdeg.exists_eq (z.1 (RelEmbedding.refl _))
    refine ⟨σ, fun i => ContinuousMap.ext fun s => ?_, hb, fun v => ?_⟩
    · exact (isBasedBelow_iff_frontier.1 hb _ ⟨i, facetInclusion_apply_self i s⟩).trans
        ((hF i).1 s (le_trans (Set.ncard_le_card _) (by simp))).symm
    · obtain rfl : v = RelEmbedding.refl _ := DFunLike.ext' (Finite.injective_iff_surjective.1
        v.injective |> fun h => (StrictMono.range_inj v.strictMono strictMono_id).1
          (h.range_eq.trans range_id.symm))
      exact (congrArg deg (subSimplex_id σ)).trans hσ
  · have hσ : ∃ σ : SingularSimplex X (p + 1), ∀ i, σ.face i = F' i := by
      rcases (Nat.lt_succ_iff.1 hp').lt_or_eq with h | rfl
      · have : NeZero p := ⟨by omega⟩
        exact exists_simplex_of_faces (hπ p h hp) F' (fun i j s s' e => hcoh i j s s' e .unit)
          ⟨0, simplexVertex 0, (hF 0).1 _ (le_trans (Set.ncard_le_ncard
            (t := {0}) (fun k hk => by
              by_contra hne
              exact hk (by simp [simplexVertex, stdSimplex.vertex, Ne.symm hne])))
            (by rw [Set.ncard_singleton]; omega))⟩
      · refine exists_simplex_of_signed_sum_eq_zero hdeg F' (fun i => (hF i).1)
          (fun i j s s' e => hcoh i j s s' e .unit) ?_
        refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
          (congrFun (AddMonoidHom.mem_ker.1 z.2) (RelEmbedding.refl _))
        have := (hF i).2 (RelEmbedding.refl _)
        exact (congrArg deg (subSimplex_id (F' i)).symm).trans this
    obtain ⟨σ, hσ⟩ := hσ
    have hb : IsBasedBelow x₀ N σ := fun t ht => by
      obtain ⟨i, hi⟩ : ∃ i, t i = 0 := by
        by_contra h
        simp only [not_exists] at h
        rw [Set.eq_univ_of_forall (s := {k | t k ≠ 0}) h, Set.ncard_univ, Nat.card_fin] at ht
        omega
      obtain ⟨s, rfl⟩ := exists_facetInclusion_eq hi
      exact (DFunLike.congr_fun (hσ i) s).trans
        ((hF i).1 s (ncard_support_facetInclusion i s ▸ ht))
    refine ⟨σ, hσ, hb, fun v => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, ∀ a, v a ≠ i := by
      by_contra h
      simp only [not_exists, not_forall, not_not] at h
      have := Fintype.card_le_of_surjective v h
      simp at this
      omega
    choose w hw using fun a => Fin.exists_succAbove_eq (hi a)
    have hwm : StrictMono w := fun a b hab => (i.strictMono_succAbove.lt_iff_lt).1 (by
      rw [hw, hw]; exact v.strictMono hab)
    have hvw : v = (OrderEmbedding.ofStrictMono w hwm).trans (Fin.succAboveOrderEmb i) :=
      DFunLike.ext _ _ fun a => (hw a).symm
    rw [hvw]
    refine (congrArg deg (subSimplex_face σ i w).symm).trans ?_
    rw [hσ i]
    exact (hF i).2 (OrderEmbedding.ofStrictMono w hwm)

/-- A multiple that kills the chains on cocycles in a degree above `N` kills the homology in that
degree of a space whose homotopy vanishes up to there apart from degree `N`, given a degree for the
based `N`-simplices. -/
theorem exists_boundary_eq_nsmul_of_degree [PathConnectedSpace X] {x₀ : X}
    {deg : SingularSimplex X N → ℤ} (hdeg : IsSimplexDegree x₀ N deg) (hN : 0 < N) {m : ℕ}
    (hlow : ∀ p, 0 < p → p < N → Subsingleton (π_ p X x₀))
    (hhigh : ∀ p, N < p → p ≤ m + 1 → Subsingleton (π_ p X x₀)) {e : ℕ}
    (he : ∀ z : simplexCocycles N (m + 1) →₀ ℤ, cocycleBoundary N m z = 0 →
      ∃ w, cocycleBoundary N (m + 1) w = e • z)
    {c : singularChains X (m + 1)} (hc : singularBoundary X m c = 0) :
    ∃ w, singularBoundary X (m + 1) w = e • c := by
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨D, hD, hDn⟩ := exists_skeletal_deformation x₀ hlow (m + 1)
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_labelled_family hdeg hN (m + 2) fun p h h' => hhigh p h (by omega)
  let A : ℕ → Type := fun p => {σ : SingularSimplex X p // IsBasedBelow x₀ N σ}
  refine (exists_compatible_family (Z := unitInterval) (X := X) (A := A)
    (d := fun p σ i => ⟨σ.1.face i, σ.2.face i⟩)
    (fun p σ i j k l h => Subtype.ext (isFaceSystem_face p σ.1 i j k l h)) (m + 1)
    (fun p σ G => (∀ t, G (t, 0) = σ.1 t) ∧ (∀ t, G (t, 1) = Φ p (cocycleLabel hdeg σ) t) ∧
      ∀ t : ClosedSimplex p, {k | t k ≠ 0}.ncard ≤ N → ∀ u, G (t, u) = x₀)
    (fun σ => ⟨ContinuousMap.const _ x₀, fun t => (σ.2 t ((Set.ncard_le_card _).trans
        (by simp; omega))).symm, fun t => ((hΦ 0 (Nat.zero_le _) _).1 t
        ((Set.ncard_le_card _).trans (by simp; omega))).symm, fun _ _ _ => rfl⟩)
    fun p hp σ F hF hcoh => ?_).elim fun K ⟨hK, hKn⟩ => ?_
  rotate_left
  · let end₁ : ∀ p, p ≤ m + 1 → SingularSimplex X p → A p := fun p h σ =>
      ⟨endSimplex (D p σ), (hD p h σ).2⟩
    let d := evalChain (fun σ => Finsupp.single (end₁ (m + 1) le_rfl σ) (1 : ℤ)) c
    let face : A (m + 1) → Fin (m + 2) → A m := fun σ i => ⟨σ.1.face i, σ.2.face i⟩
    have hd : (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.mapDomain.addMonoidHom (fun a => face a i)) d = 0 := by
      have key := DFunLike.congr_fun (singularChains_addHom_ext
        (f := (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.mapDomain.addMonoidHom (fun a => face a i)).comp
            (evalChain fun σ => Finsupp.single (end₁ (m + 1) le_rfl σ) (1 : ℤ)))
        (g := (evalChain fun σ => Finsupp.single (end₁ m m.le_succ σ) (1 : ℤ)).comp
          (singularBoundary X m)) fun σ => ?_) c
      · simpa [hc] using key
      · simp only [AddMonoidHom.comp_apply, evalChain_toChain, singularBoundary_toChain, map_sum,
          map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
          mapDomain.addMonoidHom_apply, mapDomain_single]
        refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg (Finsupp.single · 1)
          (Subtype.ext (ContinuousMap.ext fun s => hDn m m.lt_succ_self σ i s 1)))
    let z := Finsupp.mapDomain.addMonoidHom (cocycleLabel hdeg (p := m + 1)) d
    have hlabel : ∀ (σ : A (m + 1)) i, simplexCocycles.face i (cocycleLabel hdeg σ) =
        cocycleLabel hdeg (face σ i) := fun σ i => Subtype.ext (funext fun v =>
      congrArg deg (subSimplex_face σ.1 i v).symm)
    have hz : cocycleBoundary N m z = 0 := by
      have key := DFunLike.congr_fun (Finsupp.addHom_ext
        (f := (cocycleBoundary N m).comp
          (Finsupp.mapDomain.addMonoidHom (cocycleLabel hdeg (p := m + 1))))
        (g := (Finsupp.mapDomain.addMonoidHom (cocycleLabel hdeg (p := m))).comp
          (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) •
            Finsupp.mapDomain.addMonoidHom (fun a => face a i))) fun σ r => ?_) d
      · simpa [hd, z] using key
      · simp only [AddMonoidHom.comp_apply, mapDomain.addMonoidHom_apply, mapDomain_single,
          cocycleBoundary_single, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
          mapDomain_finsetSum, hlabel]
        exact Finset.sum_congr rfl fun i _ => by simp [Finsupp.smul_single]
    obtain ⟨w, hw⟩ := he z hz
    obtain ⟨w₁, hw₁⟩ := exists_boundary_eq_evalChain_end_sub (D (m + 1)) (D m)
      (fun σ => (hD (m + 1) le_rfl σ).1) (hDn m m.lt_succ_self) hc
    have h₁ : simplexLift (fun a : A (m + 1) => a.1) d =
        evalChain (fun σ => (endSimplex (D (m + 1) σ)).toChain) c := by
      refine DFunLike.congr_fun (singularChains_addHom_ext
        (f := (simplexLift fun a : A (m + 1) => a.1).comp
          (evalChain fun σ => Finsupp.single (end₁ (m + 1) le_rfl σ) (1 : ℤ)))
        (g := evalChain fun σ => (endSimplex (D (m + 1) σ)).toChain) fun σ => ?_) c
      simp [simplexLift_single, end₁]
    have h₂ := singularBoundary_sweptLift face (fun a => a.1) (K (m + 1)) (K m)
      (fun a => (hK (m + 1) le_rfl a).1) (hKn m m.lt_succ_self) d
    rw [hd, map_zero, sub_zero, h₁] at h₂
    have h₃ : singularBoundary X (m + 1) (simplexLift (Φ (m + 2)) w) =
        e • simplexLift (fun a : A (m + 1) => endSimplex (K (m + 1) a)) d := by
      rw [singularBoundary_simplexLift (fun a i => simplexCocycles.face i a) _ (Φ (m + 1))
        (hΦn (m + 1) (by omega))]
      refine (congrArg (simplexLift (Φ (m + 1))) hw).trans ?_
      rw [map_nsmul]
      refine congrArg _ (DFunLike.congr_fun (Finsupp.addHom_ext
        (f := (simplexLift (Φ (m + 1))).comp
          (Finsupp.mapDomain.addMonoidHom (cocycleLabel hdeg (p := m + 1))))
        (g := simplexLift fun a : A (m + 1) => endSimplex (K (m + 1) a)) fun σ r => ?_) d)
      simp only [AddMonoidHom.comp_apply, mapDomain.addMonoidHom_apply, mapDomain_single,
        simplexLift_single]
      exact congrArg (r • SingularSimplex.toChain ·)
        (ContinuousMap.ext fun t => ((hK (m + 1) le_rfl σ).2.1 t).symm)
    refine ⟨simplexLift (Φ (m + 2)) w - e • (Finsupp.liftAddHom
      (fun a => zmultiplesHom _ (sweptSimplexChain (K (m + 1) a))) d + w₁), ?_⟩
    rw [map_sub, map_nsmul, map_add, h₃, h₂, hw₁, ← nsmul_sub]
    congr 1
    abel
  rcases lt_trichotomy (p + 1) N with hp' | hp' | hp'
  · have hall : ∀ t : ClosedSimplex (p + 1), {k | t k ≠ 0}.ncard ≤ N := fun t =>
      (Set.ncard_le_card _).trans (by simpa using hp')
    refine ⟨ContinuousMap.const _ x₀, ⟨fun t => (σ.2 t (hall t)).symm,
      fun t => ((hΦ (p + 1) (by omega) _).1 t (hall t)).symm, fun _ _ _ => rfl⟩, fun i s u => ?_⟩
    exact ((hF i).2.2 s ((Set.ncard_le_card _).trans (by simpa using hp'.le)) u).symm
  · subst hp'
    have hb := (hΦ (p + 1) (by omega) (cocycleLabel hdeg σ)).1
    have heq : deg σ.1 = deg (Φ (p + 1) (cocycleLabel hdeg σ)) := by
      have h := (hΦ (p + 1) (by omega) (cocycleLabel hdeg σ)).2 (RelEmbedding.refl _)
      rw [← subSimplex_id (Φ (p + 1) (cocycleLabel hdeg σ))]
      exact ((congrArg deg (subSimplex_id σ.1)).symm.trans h.symm)
    obtain ⟨G, hG₀, hG₁, hGb⟩ := hdeg.homotopic σ.1 _ σ.2 hb heq
    refine ⟨G, ⟨hG₀, hG₁, fun t ht u => ?_⟩, fun i s u => ?_⟩
    · refine hGb t ?_ u
      by_contra h
      simp only [simplexFrontier, mem_ofPred_eq, not_exists] at h
      rw [Set.eq_univ_of_forall (s := {k | t k ≠ 0}) h, Set.ncard_univ, Nat.card_fin] at ht
      omega
    · exact (hGb _ ⟨i, facetInclusion_apply_self i s⟩ u).trans
        ((hF i).2.2 s ((Set.ncard_le_card _).trans (by simp)) u).symm
  · have hvert : {k | simplexVertex (n := p + 1) 0 k ≠ 0}.ncard ≤ N :=
      le_trans (Set.ncard_le_ncard (t := {0}) fun k hk => by
        by_contra hne
        exact hk (by simp [simplexVertex, stdSimplex.vertex, Ne.symm hne]))
        (by rw [Set.ncard_singleton]; omega)
    have hb := (hΦ (p + 1) (by omega) (cocycleLabel hdeg σ)).1
    obtain ⟨G, hG₀, hG₁, hG⟩ := exists_homotopy_between_of_faces
      (hhigh (p + 1) hp' (by omega)) σ.1 (Φ (p + 1) (cocycleLabel hdeg σ)) hcoh
      (fun i => (hF i).1) (fun i s => by
        refine ((hF i).2.1 s).trans (DFunLike.congr_fun ?_ s)
        rw [hΦn p (by omega)]
        exact congrArg _ (Subtype.ext (funext fun v =>
          congrArg deg (subSimplex_face σ.1 i v))))
      ⟨simplexVertex 0, hb _ hvert⟩
    refine ⟨G, ⟨hG₀, hG₁, fun t ht u => ?_⟩, hG⟩
    obtain ⟨i, hi⟩ : ∃ i, t i = 0 := by
      by_contra h
      simp only [not_exists] at h
      rw [Set.eq_univ_of_forall (s := {k | t k ≠ 0}) h, Set.ncard_univ, Nat.card_fin] at ht
      omega
    obtain ⟨s, rfl⟩ := exists_facetInclusion_eq hi
    rw [hG]
    exact (hF i).2.2 s (ncard_support_facetInclusion i s ▸ ht) u

end Canon

end
