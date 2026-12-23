/-
Every encoding of a homeomorphism of a listed surface has a witness of its sign.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Algorithm
import Canon.Surface.ConjugacyProblem.Proofs.Double.Listed
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Coordinates
import Canon.Surface.ConjugacyProblem.Proofs.Small.Sign

/-!
# Witnesses exist

The triangles of a connected listed surface hang together across edges, so ordered triangles
that turn alike lead from one to any other.  A triangle of the first subdivision of an encoding
lies in a triangle of the surface, as does the one with the same numbers in the second.

## Main results

* `NormalSurfaces.Conjugacy.reflTransGen_adj_topFaces`: the triangles hang together.
* `NormalSurfaces.Conjugacy.exists_checksWitness`: a witness exists.
-/

open Set Topology Manifold3 AbstractSimplicialComplex Canon Canon.TriangleSurface PLEncoding

namespace NormalSurfaces.Conjugacy

/-- The triangles of a connected surface are joined across edges. -/
theorem reflTransGen_adj_topFaces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E]
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hM : TopManifold.IsTopologicalManifold 2 K.space) (hconn : IsPreconnected K.space)
    {s t : Finset E} (hs : s ∈ topFaces hK 2) (ht : t ∈ topFaces hK 2) :
    Relation.ReflTransGen (Adj (topFaces hK 2) fun _ => True) s t := by
  classical
  by_contra hst
  let R := Relation.ReflTransGen (Adj (topFaces hK 2) fun _ => True)
  let C₁ := (topFaces hK 2).filter fun u => R s u
  let C₂ := (topFaces hK 2).filter fun u => ¬ R s u
  have hclosed : ∀ C : Finset (Finset E), IsClosed (⋃ u ∈ C, convexHull ℝ (u : Set E)) := fun C =>
    C.finite_toSet.isClosed_biUnion fun u _ => u.finite_toSet.isClosed_convexHull ℝ
  have hne : ∀ u ∈ topFaces hK 2, (K.space ∩ convexHull ℝ (u : Set E)).Nonempty := fun u hu => by
    obtain ⟨hu, -⟩ := (mem_topFaces hK).1 hu
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hu)
    exact ⟨y, openFace_subset_space hu hy, openFace_subset_convexHull u hy⟩
  obtain ⟨x, hxK, hx₁, hx₂⟩ := isPreconnected_closed_iff.1 hconn _ _ (hclosed C₁) (hclosed C₂)
    (fun y hy => by
      obtain ⟨f, hf, hyf⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
      obtain ⟨u, hu, hfu⟩ := exists_triangle_superset hK hM hf
      have hyu := convexHull_mono (Finset.coe_subset.2 hfu) hyf
      by_cases h : R s u
      exacts [Or.inl (mem_biUnion (Finset.mem_filter.2 ⟨hu, h⟩) hyu),
        Or.inr (mem_biUnion (Finset.mem_filter.2 ⟨hu, h⟩) hyu)])
    ((hne s hs).mono fun y hy =>
      ⟨hy.1, mem_biUnion (Finset.mem_filter.2 ⟨hs, Relation.ReflTransGen.refl⟩) hy.2⟩)
    ((hne t ht).mono fun y hy => ⟨hy.1, mem_biUnion (Finset.mem_filter.2 ⟨ht, hst⟩) hy.2⟩)
  obtain ⟨u₁, hu₁, hxu₁⟩ := mem_iUnion₂.1 hx₁
  obtain ⟨u₂, hu₂, hxu₂⟩ := mem_iUnion₂.1 hx₂
  simp only [C₁, C₂, Finset.mem_filter] at hu₁ hu₂
  obtain ⟨f, hfsub, hf, hxf⟩ := exists_mem_openFace hxu₁
  obtain ⟨v, hv⟩ := hf
  have hfK : f ∈ K.faces := K.down_closed ((mem_topFaces hK).1 hu₁.1).1 hfsub ⟨v, hv⟩
  have hf₂ := face_subset_of_mem hfK ((mem_topFaces hK).1 hu₂.1).1 hxf hxu₂
  refine hu₂.2 (hu₁.2.trans (Relation.ReflTransGen.mono ?_ _ _
    (reflTransGen_adj_star hK hM hu₁.1 (hfsub hv) hu₂.1 (hf₂ hv))))
  rintro a b ⟨ha, hb, e, he, -, hea, heb⟩
  obtain ⟨he2, q, hq, heq⟩ := mem_edges.1 he
  exact ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 hb).1, e,
    mem_edges.2 ⟨he2, q, (Finset.mem_filter.1 hq).1, heq⟩, trivial, hea, heb⟩

/-- Three elements that make a set of three are distinct. -/
theorem ne_of_card_triple {α : Type*} [DecidableEq α] {a b d : α}
    (h : ({a, b, d} : Finset α).card = 3) : a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h
  · have := Finset.card_le_two (a := b) (b := d)
    simp at h
    omega
  · have := Finset.card_le_two (a := b) (b := d)
    simp at h
    omega
  · have := Finset.card_le_two (a := a) (b := d)
    simp at h
    omega

variable {c : ℕ × List (List ℕ)}

/-- The labels of an ordered triangle as numbers. -/
def tripleOf (a b d : Fin (c.1 + 1)) : OrderedTriangle :=
  (a, b, d)

/-- An ordered listed triangle is one for the program. -/
theorem IsTriangle.isOrderedTriangle {a b d : Fin (c.1 + 1)} (h : IsTriangle c {a, b, d}) :
    Conjugacy.isOrderedTriangle c (tripleOf a b d) = true := by
  obtain ⟨hcard, l, hl, hmem⟩ := h
  obtain ⟨hab, had, hbd⟩ := ne_of_card_triple hcard
  have hlab : ∀ i ∈ ({a, b, d} : Finset (Fin (c.1 + 1))),
      hasLabel (faceLabels c l) (i : ℕ) = true := fun i hi => by
    simp [hasLabel, mem_faceLabels, hmem i hi, Nat.lt_succ_iff.1 i.2]
  simp only [Conjugacy.isOrderedTriangle, tripleOf, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, List.any_eq_true]
  exact ⟨⟨⟨decide_eq_false (Fin.val_ne_of_ne hab), decide_eq_false (Fin.val_ne_of_ne had)⟩,
    decide_eq_false (Fin.val_ne_of_ne hbd)⟩, l, hl,
    ⟨hlab a (by simp), hlab b (by simp)⟩, hlab d (by simp)⟩

/-- What a chain is. -/
theorem checksChain_iff {l : List OrderedTriangle} : checksChain c l = true ↔ l.length ≠ 0 ∧
    (∀ x ∈ l, isOrderedTriangle c x = true) ∧ ∀ i, i + 1 < l.length →
      sameTurn (l.getD i (0, 0, 0)) (l.getD (i + 1) (0, 0, 0)) = true := by
  simp only [checksChain, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, List.mem_range, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => ⟨fun h hi => h (by omega), fun h hi => h (by omega)⟩

/-- Chains lengthen by one step. -/
theorem exists_checksChain_step {t x y : OrderedTriangle}
    (h : ∃ l, checksChain c l = true ∧ l.getD 0 (0, 0, 0) = t ∧
      l.getD (l.length - 1) (0, 0, 0) = x)
    (hy : isOrderedTriangle c y = true) (hxy : sameTurn x y = true) :
    ∃ l, checksChain c l = true ∧ l.getD 0 (0, 0, 0) = t ∧
      l.getD (l.length - 1) (0, 0, 0) = y := by
  obtain ⟨l, hl, hl0, hlx⟩ := h
  obtain ⟨hne, hall, hstep⟩ := checksChain_iff.1 hl
  refine ⟨l ++ [y], checksChain_iff.2 ⟨by simp, ?_, fun i hi => ?_⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hall x hx
    · rwa [List.mem_singleton.1 hx]
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge (i + 1) l.length with h1 | h1
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h1]
      exact hstep i h1
    · obtain rfl : i = l.length - 1 := by omega
      rw [List.getD_append _ _ _ _ (by omega), hlx,
        List.getD_append_right _ _ _ _ (by omega), show l.length - 1 + 1 - l.length = 0 by omega]
      exact hxy
  · rw [List.getD_append _ _ _ _ (by omega), hl0]
  · simp

/-- **Any triangle is reached by a chain**, in some order of its labels. -/
theorem exists_checksChain_to (hc : IsListedSurface c) {a b d : Fin (c.1 + 1)}
    (hs : IsTriangle c {a, b, d}) {t : Finset (Fin (c.1 + 1))} (ht : IsTriangle c t) :
    ∃ a' b' d', t = {a', b', d'} ∧ ∃ l, checksChain c l = true ∧
      l.getD 0 (0, 0, 0) = tripleOf a b d ∧
      l.getD (l.length - 1) (0, 0, 0) = tripleOf a' b' d' := by
  classical
  have hsp := space_listComplex c
  have := hc.2.1
  have hpath := reflTransGen_adj_topFaces (finite_faces_listComplex c) (hsp.symm ▸ hc.1)
    (hsp.symm ▸ isPreconnected_iff_preconnectedSpace.2 inferInstance) hs.mem_topFaces
    ht.mem_topFaces
  generalize hu : t.map unitVertex = u at hpath
  clear ht
  induction hpath generalizing t with
  | refl =>
    refine ⟨a, b, d, Finset.map_injective _ hu, [tripleOf a b d],
      checksChain_iff.2 ⟨by simp, by simpa using hs.isOrderedTriangle, by simp⟩, rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hv, hw, e, he, -, hev, heu⟩ := hstep
    obtain ⟨v, hvT, rfl⟩ := exists_isTriangle_of_mem_topFaces hv
    obtain ⟨u', huT, hu'⟩ := exists_isTriangle_of_mem_topFaces hw
    obtain rfl : u' = t := Finset.map_injective _ (hu'.trans hu.symm)
    obtain ⟨p, q, r, rfl, hchain⟩ := ih rfl
    by_cases hsame : u' = {p, q, r}
    · exact ⟨p, q, r, hsame, hchain⟩
    obtain ⟨hpq, hpr, hqr⟩ := ne_of_card_triple hvT.1
    -- bring the common edge to the front
    obtain ⟨p', q', r', hperm, hp', hq', hchain'⟩ : ∃ p' q' r',
        ({p', q', r'} : Finset (Fin (c.1 + 1))) = {p, q, r} ∧ p' ∈ u' ∧ q' ∈ u' ∧
        ∃ l, checksChain c l = true ∧ l.getD 0 (0, 0, 0) = tripleOf a b d ∧
          l.getD (l.length - 1) (0, 0, 0) = tripleOf p' q' r' := by
      obtain ⟨e', he', rfl⟩ := Finset.subset_map_iff.1 hev
      have hcard : e'.card = 2 := by simpa using (mem_edges.1 he).1
      have hsub : e' ⊆ u' := Finset.map_subset_map.1 (hu ▸ heu)
      have hrot1 : IsTriangle c {q, r, p} := by
        rwa [show ({q, r, p} : Finset (Fin (c.1 + 1))) = {p, q, r} by ext; simp; tauto]
      have hrot2 : IsTriangle c {r, p, q} := by
        rwa [show ({r, p, q} : Finset (Fin (c.1 + 1))) = {p, q, r} by ext; simp; tauto]
      have h1 := exists_checksChain_step hchain hrot1.isOrderedTriangle
        (by simp [sameTurn, tripleOf])
      have h2 := exists_checksChain_step h1 hrot2.isOrderedTriangle
        (by simp [sameTurn, tripleOf])
      have hmem : ∀ x ∈ ({p, q, r} : Finset (Fin (c.1 + 1))), x ∉ u' →
          ∀ y ∈ ({p, q, r} : Finset (Fin (c.1 + 1))), y ≠ x → y ∈ u' := by
        intro x hx hxu y hy hyx
        have he'' : e' = ({p, q, r} : Finset (Fin (c.1 + 1))).erase x :=
          Finset.eq_of_subset_of_card_le
            (fun z hz => Finset.mem_erase.2 ⟨fun h => hxu (h ▸ hsub hz), he' hz⟩)
            (by rw [Finset.card_erase_of_mem hx, hvT.1, hcard])
        exact hsub (he'' ▸ Finset.mem_erase.2 ⟨hyx, hy⟩)
      by_cases hp : p ∈ u'
      · by_cases hq : q ∈ u'
        · exact ⟨p, q, r, rfl, hp, hq, hchain⟩
        · exact ⟨r, p, q, by ext; simp; tauto,
            hmem q (by simp) hq r (by simp) hqr.symm, hp, h2⟩
      · exact ⟨q, r, p, by ext; simp; tauto, hmem p (by simp) hp q (by simp) hpq.symm,
          hmem p (by simp) hp r (by simp) hpr.symm, h1⟩
    obtain ⟨k, hk, hknot⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {p', q'}) (t := u')
      (by rw [huT.1]; exact Finset.card_le_two.trans_lt (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
    have hp'q' : p' ≠ q' := by
      intro h
      have : ({p', q', r'} : Finset (Fin (c.1 + 1))).card = 3 := hperm ▸ hvT.1
      rw [h, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at this
      have := Finset.card_le_two (a := q') (b := r')
      omega
    have hu'' : u' = {q', p', k} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · simp [Finset.insert_subset_iff, hp', hq', hk]
      · rw [huT.1, Finset.card_eq_three.2 ⟨q', p', k, hp'q'.symm, Ne.symm hknot.2,
          Ne.symm hknot.1, rfl⟩]
    refine ⟨q', p', k, hu'', exists_checksChain_step hchain' (hu'' ▸ huT).isOrderedTriangle ?_⟩
    have hkr : k ≠ r' := by
      rintro rfl
      exact hsame (hu''.trans ((Finset.insert_comm _ _ _).trans hperm))
    simp [sameTurn, tripleOf, Fin.val_ne_of_ne hkr]

/-- The turn parts differ at three independent points in a listed triangle. -/
theorem spansIn_of_affineIndependent {P : List (List ℕ)} {j : Fin 3 → ℕ} {a b d : Fin (c.1 + 1)}
    (hlen : ∀ k, (P.getD (j k) []).length = c.1 + 1 ∧ (P.getD (j k) []).sum ≠ 0)
    (hind : AffineIndependent ℝ fun k => point c.1 P (j k))
    (hzero : ∀ k, ∀ i ∉ ({a, b, d} : Finset (Fin (c.1 + 1))), point c.1 P (j k) i = 0)
    (hcard : ({a, b, d} : Finset (Fin (c.1 + 1))).card = 3)
    (hone : ∀ k, ∑ i, point c.1 P (j k) i = 1) :
    spansIn P (tripleOf a b d) (j 0, j 1, j 2) = true := by
  classical
  obtain ⟨hab, had, hbd⟩ := ne_of_card_triple hcard
  have hval : ∀ k (i : Fin (c.1 + 1)), ((P.getD (j k) []).getD i 0 : ℝ) =
      (P.getD (j k) []).sum * point c.1 P (j k) i := fun k i => by
    rw [point, ratPoint, mul_div_cancel₀]
    exact_mod_cast (hlen k).2
  have hsum : ∀ k, point c.1 P (j k) a + point c.1 P (j k) b + point c.1 P (j k) d = 1 :=
      fun k => by
    rw [← hone k, ← Finset.sum_subset (Finset.subset_univ {a, b, d}) fun i _ hi => hzero k i hi,
      Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd, add_assoc]
  let N : Matrix (Fin 3) (Fin 3) ℝ :=
    fun k i => ((P.getD (j k) []).getD (![a, b, d] i : Fin (c.1 + 1)) 0 : ℝ)
  have hdet : N.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hvN⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    let w : Fin 3 → ℝ := fun k => v k * (P.getD (j k) []).sum
    have hcol : ∀ i ∈ ({a, b, d} : Finset (Fin (c.1 + 1))),
        ∑ k, w k * point c.1 P (j k) i = 0 := by
      intro i hi
      have : ∀ m, i = ![a, b, d] m → ∑ k, w k * point c.1 P (j k) i = 0 := fun m hm => by
        rw [← show Matrix.vecMul v N m = 0 by rw [hvN]; rfl]
        show ∑ k, w k * point c.1 P (j k) i = ∑ k, v k * N k m
        exact Finset.sum_congr rfl fun k _ => by
          simp only [w, N, mul_assoc, ← hval, hm]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      exacts [this 0 rfl, this 1 rfl, this 2 rfl]
    have hw : ∑ k, w k = 0 := by
      calc ∑ k, w k = ∑ k, (w k * point c.1 P (j k) a + w k * point c.1 P (j k) b +
            w k * point c.1 P (j k) d) :=
            Finset.sum_congr rfl fun k _ => by rw [← mul_add, ← mul_add, hsum, mul_one]
        _ = 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcol a (by simp),
              hcol b (by simp), hcol d (by simp), add_zero, add_zero]
    have := affineIndependent_iff.1 hind Finset.univ w hw (funext fun i => by
      rw [Finset.sum_apply]
      by_cases hi : i ∈ ({a, b, d} : Finset (Fin (c.1 + 1)))
      · simpa using hcol i hi
      · simp [hzero _ i hi])
    refine hv (funext fun k => ?_)
    exact (mul_eq_zero.1 (this k (Finset.mem_univ k))).resolve_right
      (by exact_mod_cast (hlen k).2)
  have hlie : ∀ k, liesIn P (tripleOf a b d) (j k) = true := fun k => by
    simp only [liesIn, coordsIn, tripleOf]
    have := congrArg (((P.getD (j k) []).sum : ℝ) * ·) (hsum k)
    simp only [mul_one, mul_add, ← hval] at this
    exact decide_eq_true (by exact_mod_cast this.symm)
  simp only [spansIn, turnParts, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨hlie 0, hlie 1⟩, hlie 2⟩, decide_eq_false fun h => hdet ?_⟩
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  simp only [detPos, detNeg, coordsIn, tripleOf] at h'
  push_cast at h'
  rw [Matrix.det_fin_three]
  simp only [N, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linarith

/-- A member of a subdivision with three independent points lies in a triangle. -/
theorem exists_spansIn (hc : IsListedSurface c) {P L : List (List ℕ)}
    (h : IsRationalSubdivision c P L) {l : List ℕ} (hl : l ∈ L) {j : Fin 3 → ℕ}
    (hj : ∀ k, j k ∈ l) (hinj : Function.Injective j) :
    ∃ t, IsTriangle c t ∧ ∀ a b d, t = {a, b, d} →
      spansIn P (tripleOf a b d) (j 0, j 1, j 2) = true := by
  classical
  obtain ⟨hP, hlt, hinjP, K, hK, -, hsub⟩ := h
  have hpinj : Function.Injective fun k => point c.1 P (j k) := fun k k' he =>
    hinj (hinjP ⟨l, hl, hj k⟩ ⟨l, hl, hj k'⟩ he)
  have hface : Finset.univ.image (fun k => point c.1 P (j k)) ∈ K.faces := by
    refine (hK _).2 ⟨Finset.univ_nonempty.image _, l, hl, ?_⟩
    rintro _ hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨j k, hj k, rfl⟩
  obtain ⟨m, hm, hmsub⟩ := hsub _ hface
  have hmem : ∀ k, point c.1 P (j k) ∈ closedFace
      (Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ m) := fun k =>
    hmsub (subset_convexHull ℝ _ (Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  have hne : (Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ m).Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((hmem 0).1.2.trans_ne one_ne_zero)
    exact ⟨i, by_contra fun h => hi ((hmem 0).2 i h)⟩
  obtain ⟨s, hs, hmt⟩ := exists_triangle_superset (finite_faces_listComplex c)
    ((space_listComplex c).symm ▸ hc.1)
    ((mem_faces_listComplex c).2 ⟨hne, m, hm, fun i hi => (Finset.mem_filter.1 hi).2⟩)
  obtain ⟨t, ht, rfl⟩ := exists_isTriangle_of_mem_topFaces hs
  refine ⟨t, ht, fun a b d htd => ?_⟩
  subst htd
  refine spansIn_of_affineIndependent (fun k => ?_) ?_ (fun k i hi => ?_) ht.1
    fun k => (hmem k).1.2
  · rw [List.getD_eq_getElem _ _ (hlt l hl _ (hj k))]
    exact hP _ (List.getElem_mem _)
  · exact (K.indep hface).comp_embedding ⟨fun k => ⟨_, Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩,
      fun k k' he => hpinj (congrArg Subtype.val he)⟩
  · exact (hmem k).2 i fun h => hi (Finset.map_subset_map.1 hmt h)

/-- **Witnesses exist.** -/
theorem exists_checksWitness (hc : IsListedSurface c)
    {e : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f : tetrahedraSpace c ≃ₜ tetrahedraSpace c} (h : IsEncodingOf c e f) :
    ∃ w, checksWitness c e w = true := by
  classical
  obtain ⟨hP, hQ, -⟩ := h
  -- a triangle of the first subdivision
  obtain ⟨-, hlt, -, K, hK, hsp, -⟩ := id hP
  have hfin : K.faces.Finite := by
    refine ((Finset.range e.1.length).image (point c.1 e.1)).powerset.finite_toSet.subset
      fun s hs => Finset.mem_coe.2 (Finset.mem_powerset.2 fun y hy => ?_)
    obtain ⟨-, l, hl, hsl⟩ := (hK s).1 hs
    obtain ⟨i, hi, rfl⟩ := hsl (Finset.mem_coe.2 hy)
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (hlt l hl i hi))
  have := hc.2.1
  obtain ⟨x⟩ := (inferInstance : Nonempty (tetrahedraSpace c))
  obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hsp.symm.subset x.2)
  obtain ⟨u, hu, -⟩ := exists_triangle_superset hfin (hsp.symm ▸ hc.1) hs
  obtain ⟨huK, hu3⟩ := (mem_topFaces hfin).1 hu
  obtain ⟨-, l, hl, hul⟩ := (hK u).1 huK
  obtain ⟨y, z, w, hyz, hyw, hzw, rfl⟩ := Finset.card_eq_three.1 hu3
  obtain ⟨jy, hjy, rfl⟩ := hul (show y ∈ (({y, z, w} : Finset _) : Set _) by simp)
  obtain ⟨jz, hjz, rfl⟩ := hul (show z ∈ (({_, z, w} : Finset _) : Set _) by simp)
  obtain ⟨jw, hjw, rfl⟩ := hul (show w ∈ (({_, _, w} : Finset _) : Set _) by simp)
  let j : Fin 3 → ℕ := ![jy, jz, jw]
  have hj : ∀ k, j k ∈ l := by
    intro k; fin_cases k <;> assumption
  have hinj : Function.Injective j := by
    intro k k' he
    fin_cases k <;> fin_cases k' <;>
      simp [j] at he ⊢ <;> subst he <;> simp_all
  obtain ⟨t, ht, hspan⟩ := exists_spansIn hc hP hl hj hinj
  obtain ⟨t', ht', hspan'⟩ := exists_spansIn hc hQ hl hj hinj
  obtain ⟨a, b, d, -, -, -, rfl⟩ := Finset.card_eq_three.1 ht.1
  obtain ⟨a', b', d', rfl, chain, hchain, hfirst, hlast⟩ := exists_checksChain_to hc ht ht'
  refine ⟨(chain, (j 0, j 1, j 2)), ?_⟩
  simp only [checksWitness, Bool.and_eq_true, List.any_eq_true, hchain, firstTriangle,
    lastTriangle, hfirst, hlast, hspan a b d rfl, hspan' a' b' d' rfl, and_true, true_and]
  exact ⟨l, hl, ⟨by simpa [hasLabel] using hj 0, by simpa [hasLabel] using hj 1⟩,
    by simpa [hasLabel] using hj 2⟩

end NormalSurfaces.Conjugacy
