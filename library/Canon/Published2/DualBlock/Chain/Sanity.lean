/-
Tests for dual blocks as chains.
-/
import Canon.Lemmas.Links2.DualBlockChain
import Canon.Published2.DualBlock
import Canon.Published2.DualBlock.Chain

/-!
# Tests for dual blocks as chains

* The incidence numbers are the coefficients of the boundaries of simplices.
* The boundary of a dual block is the sum of the dual blocks of the simplices of one dimension more.
* The dual block of a simplex of top dimension is a point, and the dimensions are complementary.
* The chains of the boundary of a block are those of an order complex.
* As a set, the dual block is the one in a triangulated polyhedron.
* The dual block of a vertex of a triangle.
-/

namespace Published2.DualBlockChainSanity

universe u v

open AbstractSimplicialComplex Published2.DualBlock Published2.OrderComplex
  Published2.OrderedSimplex

section General

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} {R : Type v} [Ring R]

/-- **Incidence numbers.** They are the coefficients of the boundaries of simplices. -/
theorem incidence_eq {k : ℕ} (s : K.Simplex k) (t : K.Simplex (k + 1)) :
    (incidence s.vertices t.vertices : R) =
      K.simplicialBoundaryMap R k (Finsupp.single t 1) s :=
  (simplicialBoundaryMap_single_apply R t s).symm

/-- **The boundary of a dual block.** If `γ` is a cycle, the boundary of the block dual to `s` is
the sum of the blocks dual to the simplices `t` that have `s` as a face of codimension one, with
the coefficients of `s` in the boundaries `∂t`. -/
theorem d_chain {n : ℕ} {γ : K.Simplex (n + 1) →₀ R} (hγ : K.simplicialBoundaryMap R n γ = 0)
    {k : ℕ} (s : K.Simplex k) (j : ℕ) :
    ((chainComplex (orderedComplex K.faces) R).d (j + 1) j).hom
        (chain γ ⟨s.vertices, s.mem⟩ (j + 1)) =
      ∑ᶠ t : K.Simplex (k + 1), K.simplicialBoundaryMap ℤ k (Finsupp.single t 1) s •
        chain γ ⟨t.vertices, t.mem⟩ j := by
  classical
  let e (t : K.Simplex (k + 1)) : K.faces := ⟨t.vertices, t.mem⟩
  have he : Function.Injective e := fun t t' h => Simplex.ext (congrArg Subtype.val h)
  let f (w : K.faces) := incidence s.vertices w.1 • coeff γ w j
  have h1 : ∑ᶠ t, f (e t) = ∑ w ∈ faces γ, f w := by
    rw [← finsum_mem_range he]
    refine Eq.trans ?_ (finsum_eq_sum_of_support_subset f fun w hw => ?_)
    · refine finsum_congr fun w => ?_
      rw [finsum_eq_if]
      refine ite_eq_left_iff.2 fun hw => Eq.symm ?_
      by_contra h
      exact hw ⟨⟨w.1, w.2, (card_eq_of_incidence_ne_zero (left_ne_zero_of_smul h)).trans
        (congrArg (· + 1) s.card_eq)⟩, rfl⟩
    · exact mem_faces_of_coeff_ne_zero γ (right_ne_zero_of_smul hw)
  refine (d_coeff hγ ⟨s.vertices, s.mem⟩ j).trans (h1.symm.trans (finsum_congr fun t => ?_))
  rw [simplicialBoundaryMap_single_apply]
  rfl

/-- **A simplex of top dimension.** Its dual block is its barycentre, with the coefficient that the
simplex has in `γ`. -/
theorem chain_zero {n : ℕ} (γ : K.Simplex n →₀ R) (s : K.Simplex n)
    {t : (orderedComplex K.faces).OrderedSimplex 0} (ht : (t.1 0).1 = s.vertices) :
    chain γ ⟨s.vertices, s.mem⟩ 0 = Finsupp.single t (γ s) := by
  have h1 : t = vertex ⟨s.vertices, s.mem⟩ := Subtype.ext (funext fun i => by
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact Subtype.ext ht)
  rw [h1]
  exact (coeff_zero γ _).trans (congrArg _ (Finsupp.mapDomain_apply (vertices_injective n) γ s))

/-- **The dimension of a dual block.** The block dual to a `k`-simplex in an `n`-dimensional
manifold has dimension `n - k`. -/
theorem chain_eq_zero {n k j : ℕ} (γ : K.Simplex n →₀ R) (s : K.Simplex k) (h : k + j ≠ n) :
    chain γ ⟨s.vertices, s.mem⟩ j = 0 := by
  by_contra h1
  obtain ⟨t, ht⟩ := DFunLike.ne_iff.1
    (show coeff γ ⟨s.vertices, s.mem⟩ j ≠ 0 from h1)
  have h2 := card_of_coeff_ne_zero ht (Fin.last j)
  rw [coeff_apply, Finsupp.zero_apply, ite_ne_right_iff] at ht
  obtain ⟨τ, -, h3⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.2 (right_ne_zero_of_smul ht.2)))
  rw [← h3, τ.card_eq, s.card_eq, Fin.val_last] at h2
  omega

/-- The boundary of a dual block is a chain of the boundary of the block. -/
theorem d_chain_mem {n : ℕ} {γ : K.Simplex (n + 1) →₀ R}
    (hγ : K.simplicialBoundaryMap R n γ = 0) (s : K.faces) (j : ℕ) :
    ((chainComplex (orderedComplex K.faces) R).d (j + 1) j).hom (chain γ s (j + 1)) ∈
      boundaryChains K R s j := by
  have h1 (w : K.faces) : incidence s.1 w.1 • coeff γ w j ∈
      Finsupp.supported R R {t : (orderedComplex K.faces).OrderedSimplex j | ∀ i, s < t.1 i} := by
    refine (Finsupp.mem_supported R _).2 fun t ht => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.smul_apply, coeff_apply] at ht
    have h2 := (ite_ne_right_iff.1 (right_ne_zero_of_smul ht)).1
    exact fun i => (lt_of_incidence_ne_zero (left_ne_zero_of_smul ht)).trans_le
      (h2.symm.le.trans ((strictMono t).monotone (Fin.zero_le i)))
  exact (d_coeff hγ s j).symm ▸ Submodule.sum_mem _ fun w _ => h1 w

omit [LinearOrder V] in
/-- **The chains of the boundary.** They are the chains of the order complex of the faces that
contain `s` and are different from `s`. -/
theorem exists_linearEquiv (s : K.faces) :
    ∃ e : ∀ j, (chainComplex (orderedComplex (Set.Ioi s)) R).X j ≃ₗ[R] boundaryChains K R s j,
      (∀ j c, (e j (((chainComplex (orderedComplex (Set.Ioi s)) R).d (j + 1) j).hom c)).1 =
        ((chainComplex (orderedComplex K.faces) R).d (j + 1) j).hom (e (j + 1) c).1) ∧
      ∀ j t (t' : (orderedComplex K.faces).OrderedSimplex j), (∀ i, t'.1 i = (t.1 i).1) →
        (e j (Finsupp.single t 1)).1 = Finsupp.single t' (1 : R) := by
  refine ⟨aboveLinearEquiv R s, fun j c => aboveLinearEquiv_d s c, fun j t t' h => ?_⟩
  have h1 : (aboveEquiv s j t).1 = t' := Subtype.ext (funext fun i => (h i).symm)
  exact (aboveLinearEquiv_single s t).trans (congrArg (Finsupp.single · 1) h1)

/-- **The dual block as a set.** Let the complex `K` be purely `n`-dimensional and realised by a
complex `L` in a real vector space, and let no coefficient of `γ` be zero. Then the union of the
simplices of the dual block as a chain is the dual block in `L`. -/
theorem iUnion_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Geometry.SimplicialComplex ℝ E} {f : V ↪ E} (hL : L.faces = Finset.map f '' K.faces)
    {n k j : ℕ} (h : k + j = n) {γ : K.Simplex n →₀ R}
    (hγ : ∀ u ∈ K.faces, ∃ t : K.Simplex n, u ⊆ t.vertices ∧ γ t ≠ 0) (s : K.Simplex k) :
    ⋃ t ∈ Finsupp.support (α := (orderedComplex K.faces).OrderedSimplex j) (M := R)
        (chain γ ⟨s.vertices, s.mem⟩ j),
      convexHull ℝ (Set.range fun i => ((t.1 i).1.map f).centroid ℝ id) =
        block L (s.vertices.map f) := by
  classical
  have hmem {u : Finset V} (hu : u ∈ K.faces) : u.map f ∈ L.faces := hL ▸ Set.mem_image_of_mem _ hu
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun t ht => ?_) (Set.iUnion₂_subset fun c hc => ?_)
  · have h1 : coeff γ ⟨s.vertices, s.mem⟩ j t ≠ 0 := Finsupp.mem_support_iff.1 ht
    rw [coeff_apply, ite_ne_right_iff] at h1
    have hmono : Monotone fun i => (t.1 i).1.map f := fun i i' h =>
      Finset.map_subset_map.2 ((strictMono t).monotone h)
    let c : Finset (Finset E) := Finset.univ.image fun i => (t.1 i).1.map f
    have hc : (c : Set (Finset E)) = Set.range fun i => (t.1 i).1.map f := by simp [c]
    refine fun x hx => Set.mem_iUnion₂.2 ⟨c, ⟨⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩,
      ?_, hc ▸ ?_⟩, ?_⟩, ?_⟩
    · simpa [c] using fun i => hmem (t.1 i).2
    · exact hmono.isChain_range
    · simp only [c, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      exact fun i => (congrArg (fun u => u.1.map f) h1.1).ge.trans (hmono (Fin.zero_le i))
    · rwa [hc, ← Set.range_comp]
  · obtain ⟨⟨hc0, hcL, hc⟩, hcs⟩ := hc
    have hinj : Function.Injective (Finset.map f) := Finset.map_injective f
    let c' : Finset (Finset V) := c.preimage (Finset.map f) hinj.injOn
    have hcK {u : Finset E} (hu : u ∈ c) : ∃ v ∈ K.faces, v.map f = u := by
      simpa [hL] using hcL u hu
    have hc' : IsChain (· ⊆ ·) (c' : Set (Finset V)) := fun u hu v hv huv =>
      (hc (Finset.mem_preimage.1 hu) (Finset.mem_preimage.1 hv) (hinj.ne huv)).imp
        Finset.map_subset_map.1 Finset.map_subset_map.1
    obtain ⟨M, hM, hmax⟩ := c'.exists_max_image Finset.card (by
      obtain ⟨u, hu⟩ := hc0
      obtain ⟨v, -, rfl⟩ := hcK hu
      exact ⟨v, Finset.mem_preimage.2 hu⟩)
    have hMK : M ∈ K.faces := by
      obtain ⟨v, hv, h⟩ := hcK (Finset.mem_preimage.1 hM)
      exact hinj h ▸ hv
    obtain ⟨τ, hMτ, hτ⟩ := hγ M hMK
    have hs {u : Finset V} (hu : u ∈ c') : s.vertices ⊆ u :=
      Finset.map_subset_map.1 (hcs _ (Finset.mem_preimage.1 hu))
    have hu {u : Finset V} (hu : u ∈ c') : u ⊆ τ.vertices :=
      Finset.Subset.trans ((hc'.total hu hM).elim id fun h =>
        (Finset.eq_of_subset_of_card_le h (hmax u hu)).ge) hMτ
    obtain ⟨t, h0, hj, ht, htc⟩ := exists_flag (j := j) ((hs hM).trans (hu hM))
      (by rw [τ.card_eq, s.card_eq]; omega) hc' fun u hu' => ⟨hs hu', hu hu'⟩
    have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun i => by
      obtain ⟨v, hv, h⟩ := exists_insert_eq_of_incidence_ne_zero (ht i).ne_zero
      exact h ▸ Finset.ssubset_insert hv
    have htK (i : Fin (j + 1)) : t i ∈ K.faces :=
      (K.isRelLowerSet_faces τ.mem).2 (hj ▸ hmono.monotone (Fin.le_last i))
        ((K.isRelLowerSet_faces s.mem).1.mono (h0 ▸ hmono.monotone (Fin.zero_le i)))
    let t' : (orderedComplex K.faces).OrderedSimplex j := ofStrictMono (fun i => ⟨t i, htK i⟩) hmono
    have ht' : coeff γ ⟨s.vertices, s.mem⟩ j t' ≠ 0 := by
      have h1 : IsUnit (∏ i : Fin j, incidence (t i.castSucc) (t i.succ)) :=
        Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i _ => ht i
      have h2 : γ.mapDomain Simplex.vertices (t (Fin.last j)) ≠ 0 := by
        rwa [hj, Finsupp.mapDomain_apply (vertices_injective n)]
      rw [coeff_apply, if_pos (Subtype.ext h0)]
      rcases Int.isUnit_iff.1 h1 with h1 | h1
      · exact fun h => h2 (by simpa [t', ofStrictMono, h1] using h)
      · exact fun h => h2 (by simpa [t', ofStrictMono, h1] using h)
    refine fun x hx => Set.mem_iUnion₂.2 ⟨t', Finsupp.mem_support_iff.2 ht', convexHull_mono ?_ hx⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, -, rfl⟩ := hcK hu
    obtain ⟨i, rfl⟩ := htc v (Finset.mem_preimage.2 hu)
    exact ⟨i, rfl⟩

end General

/-- **The boundary of a triangle.** The edges `01`, `12` and `20` make up a closed curve. The block
dual to the vertex `0` runs from the midpoint of `01` to the midpoint of `20`. -/
theorem chain_triangle {K : AbstractSimplicialComplex (Fin 3)} {e : Fin 3 → K.Simplex 1}
    (he : ∀ i, (e i).vertices = {i}ᶜ) {s : K.faces} (hs : s.1 = {0})
    {t₁ t₂ : (orderedComplex K.faces).OrderedSimplex 1} (h₁ : t₁.1 0 = s ∧ (t₁.1 1).1 = {0, 1})
    (h₂ : t₂.1 0 = s ∧ (t₂.1 1).1 = {0, 2}) :
    chain (Finsupp.single (e 2) (1 : ℤ) + Finsupp.single (e 0) 1 - Finsupp.single (e 1) 1) s 1 =
      (Finsupp.single t₂ 1 - Finsupp.single t₁ 1 : _ →₀ ℤ) := by
  classical
  refine Finsupp.ext fun t => ?_
  have hγ (u : Finset (Fin 3)) : (Finsupp.single (e 2) (1 : ℤ) + Finsupp.single (e 0) 1 -
      Finsupp.single (e 1) 1).mapDomain Simplex.vertices u =
        (if {2}ᶜ = u then 1 else 0) + (if {0}ᶜ = u then 1 else 0) - if {1}ᶜ = u then 1 else 0 := by
    simp [sub_eq_add_neg, ← Finsupp.single_neg, Finsupp.mapDomain_add, he, Finsupp.single_apply]
    split_ifs <;> rfl
  have ht {t' : (orderedComplex K.faces).OrderedSimplex 1} {i : Fin 3}
      (h : t'.1 0 = s ∧ (t'.1 1).1 = {0, i}) : t' = t ↔ t.1 0 = s ∧ (t.1 1).1 = {0, i} := by
    refine ⟨fun h' => h' ▸ h, fun h' => Subtype.ext (funext fun k => ?_)⟩
    refine Fin.cases (h.1.trans h'.1.symm) (fun k => ?_) k
    rw [Subsingleton.elim k 0]
    exact Subtype.ext (h.2.trans h'.2.symm)
  show coeff _ s 1 t = _
  rw [coeff_apply, hγ, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [ht h₁, ht h₂, Fin.prod_univ_one]
  by_cases h : t.1 0 = s
  · simp only [h, if_true, true_and]
    rw [show (t.1 (Fin.castSucc 0)).1 = {0} from (congrArg Subtype.val h).trans hs]
    exact (by decide : ∀ u : Finset (Fin 3), incidence {0} u • (((if {2}ᶜ = u then 1 else 0) +
      (if {0}ᶜ = u then 1 else 0) - if {1}ᶜ = u then 1 else 0) : ℤ) =
        (if u = {0, 2} then 1 else 0) - if u = {0, 1} then 1 else 0) (t.1 1).1
  · simp [h]

end Published2.DualBlockChainSanity
