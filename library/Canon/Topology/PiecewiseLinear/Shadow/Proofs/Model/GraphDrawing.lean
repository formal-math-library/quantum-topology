/-
A graph in the cube has, after a small motion, a diagram.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.CubeMotion
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.DrawingDiagram
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.GenericSegments

/-!
# Drawings of graphs

The vertices of a graph in the open cube, of valence one to three, are moved by little so that
the projection to the plane is in general position; at each free end a low segment is added that
runs down to the lower side of the rectangle.  The diagram of this drawing has the moved graph as
its sheared high edges.

## Main results

* `HandleCalculus.Shadow.exists_diagram_of_graph`: the diagram of a graph.
-/

noncomputable section

open Set Function Topology Filter Canon Geometry

namespace HandleCalculus.Shadow

/-- The parameter of the projection of a point to the line through two points. -/
def lineParam (A B x : ℝ × ℝ) : ℝ :=
  ((x.1 - A.1) * (B.1 - A.1) + (x.2 - A.2) * (B.2 - A.2)) /
    ((B.1 - A.1) * (B.1 - A.1) + (B.2 - A.2) * (B.2 - A.2))

/-- A point of a line has its parameter. -/
theorem lineParam_apply {A B : ℝ × ℝ} (h : A ≠ B) (t : ℝ) :
    lineParam A B (A + t • (B - A)) = t := by
  have : (B.1 - A.1) * (B.1 - A.1) + (B.2 - A.2) * (B.2 - A.2) ≠ 0 := by
    intro h0
    refine h (Prod.ext ?_ ?_) <;>
      nlinarith [mul_self_nonneg (B.1 - A.1), mul_self_nonneg (B.2 - A.2)]
  rw [lineParam, div_eq_iff this]
  simp
  ring

/-- Vertices in the open cube are moved by a homeomorphism of the cube to points in general
position over given neighbourhoods of their projections, together with further points below the
cube. -/
theorem exists_generic_motion {T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hT : T.faces.Finite)
    (hcube : ∀ x ∈ T.space, ∀ i, |x i| < 1) (V free : Finset (Fin 3 → ℝ))
    (hV : ∀ s ∈ T.faces, ∀ v ∈ s, v ∈ V) {σ : ℝ} (hσ : 0 < σ)
    (hVσ : ∀ v ∈ V, |v 0| < σ ∧ |v 1| < σ) {O : (Fin 3 → ℝ) → Set (ℝ × ℝ)}
    (hO : ∀ v, O v ∈ 𝓝 (v 0, v 1)) :
    ∃ (q : (Fin 3 → ℝ) ⊕ (Fin 3 → ℝ) → ℝ × ℝ) (H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)),
      IsGenericPlane (V.disjSum free) q ∧
      (∀ v ∈ V, |(q (.inl v)).1| < σ ∧ |(q (.inl v)).2| < σ) ∧
      (∀ v ∈ V, q (.inl v) ∈ O v) ∧
      (∀ u ∈ free, |(q (.inr u)).1| < σ ∧ (q (.inr u)).2 < -1) ∧
      IsPiecewiseAffineOn H univ ∧ IsPiecewiseAffineOn H.symm univ ∧
      (∀ x, (∃ i, 1 ≤ |x i|) → H x = x) ∧
      ∀ s ∈ T.faces, ∀ w : (Fin 3 → ℝ) → ℝ, (∀ v ∈ s, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
        H (∑ v ∈ s, w v • v) =
          ∑ v ∈ s, w v • ![(q (.inl v)).1, (q (.inl v)).2, v 2] := by
  classical
  -- the positions allowed by the motion
  let Φ : ((Fin 3 → ℝ) → ℝ × ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun P v => if v ∈ V then ![(P v).1, (P v).2, v 2] else v
  let P₀ : (Fin 3 → ℝ) → ℝ × ℝ := fun v => (v 0, v 1)
  have hΦ : Tendsto Φ (𝓝 P₀) (𝓝 id) := by
    have h0 : Φ P₀ = id := by
      funext v i
      simp only [Φ, P₀]
      split_ifs
      · fin_cases i <;> simp
      · rfl
    refine Continuous.tendsto' (continuous_pi fun v => ?_) _ _ h0
    simp only [Φ]
    split_ifs
    · refine continuous_pi fun i => ?_
      fin_cases i
      · simpa using (continuous_apply v).fst
      · simpa using (continuous_apply v).snd
      · simpa using continuous_const
    · exact continuous_const
  have hev := hΦ.eventually (eventually_exists_cubeMotion hT hcube)
  rw [Filter.Eventually, nhds_pi, Filter.mem_pi] at hev
  obtain ⟨I, -, nb, hnb, hmotion⟩ := hev
  -- general position
  let U : (Fin 3 → ℝ) ⊕ (Fin 3 → ℝ) → Set (ℝ × ℝ) := Sum.elim
    (fun v => (interior (nb v) ∩ interior (O v)) ∩ (Ioo (-σ) σ ×ˢ Ioo (-σ) σ)) fun _ =>
      Ioo (-σ) σ ×ˢ Iio (-1)
  have hUopen : ∀ a ∈ V.disjSum free, IsOpen (U a) := by
    rintro (v | v) -
    · exact (isOpen_interior.inter isOpen_interior).inter (isOpen_Ioo.prod isOpen_Ioo)
    · exact isOpen_Ioo.prod isOpen_Iio
  have hUne : ∀ a ∈ V.disjSum free, (U a).Nonempty := by
    rintro (v | v) ha
    · exact ⟨P₀ v, ⟨mem_interior_iff_mem_nhds.2 (hnb v), mem_interior_iff_mem_nhds.2 (hO v)⟩,
        abs_lt.1 (hVσ v (Finset.inl_mem_disjSum.1 ha)).1,
        abs_lt.1 (hVσ v (Finset.inl_mem_disjSum.1 ha)).2⟩
    · exact ⟨(0, -2), ⟨by simpa using hσ, hσ⟩, by norm_num⟩
  obtain ⟨q, hqU, hq⟩ := exists_isGenericPlane _ U hUopen hUne
  let P : (Fin 3 → ℝ) → ℝ × ℝ := fun v => if v ∈ V then q (.inl v) else P₀ v
  have hP : P ∈ I.pi nb := fun v _ => by
    simp only [P]
    split_ifs with hv
    · exact interior_subset (hqU _ (Finset.inl_mem_disjSum.2 hv)).1.1
    · exact mem_of_mem_nhds (hnb v)
  obtain ⟨H, hHPA, hHsymm, hHfix, hHlin⟩ := hmotion hP
  refine ⟨q, H, hq, fun v hv => ?_,
    fun v hv => interior_subset (hqU _ (Finset.inl_mem_disjSum.2 hv)).1.2, fun u hu => ?_, hHPA,
    hHsymm, hHfix, fun s hs w hw hw1 => ?_⟩
  · obtain ⟨-, h1, h2⟩ := hqU _ (Finset.inl_mem_disjSum.2 hv)
    exact ⟨abs_lt.2 h1, abs_lt.2 h2⟩
  · obtain ⟨h1, h2⟩ := hqU _ (Finset.inr_mem_disjSum.2 hu)
    exact ⟨abs_lt.2 h1, h2⟩
  · rw [hHlin s hs w hw hw1]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp [Φ, P, hV s hs v hv]

/-- A finite set of two elements, or of three with a property, as the other elements. -/
theorem exists_others {ι : Type*} [DecidableEq ι] {K : Finset ι} {i : ι} (hi : i ∈ K)
    {p : ι → Prop} (hK : K.card = 2 ∨ (K.card = 3 ∧ ∀ j ∈ K, p j)) :
    (∃ i', i' ≠ i ∧ ∀ j, j ∈ K ↔ j = i ∨ j = i') ∨
      ∃ i' i'', i' ≠ i ∧ i'' ≠ i ∧ i' ≠ i'' ∧ p i ∧ p i' ∧ p i'' ∧
        ∀ j, j ∈ K ↔ j = i ∨ j = i' ∨ j = i'' := by
  have herase := Finset.card_erase_of_mem hi
  rcases hK with hc | ⟨hc, hp⟩ <;> rw [hc] at herase
  · obtain ⟨i', hi'⟩ := Finset.card_eq_one.1 herase
    have hj : ∀ j, j ≠ i ∧ j ∈ K ↔ j = i' := fun j => by
      rw [← Finset.mem_singleton, ← hi', Finset.mem_erase]
    refine Or.inl ⟨i', ((hj i').2 rfl).1, fun j => ?_⟩
    by_cases hji : j = i
    · simp [hji, hi]
    · simp [hji, ← hj j]
  · obtain ⟨i', i'', hne', hi'⟩ := Finset.card_eq_two.1 herase
    have hj : ∀ j, j ≠ i ∧ j ∈ K ↔ j = i' ∨ j = i'' := fun j => by
      rw [← Finset.mem_singleton (a := i''), ← Finset.mem_insert, ← hi', Finset.mem_erase]
    refine Or.inr ⟨i', i'', ((hj i').2 (Or.inl rfl)).1, ((hj i'').2 (Or.inr rfl)).1, hne',
      hp i hi, hp i' ((hj i').2 (Or.inl rfl)).2, hp i'' ((hj i'').2 (Or.inr rfl)).2, fun j => ?_⟩
    by_cases hji : j = i
    · simp [hji, hi]
    · simp [hji, ← hj j]

/-- A graph in the open cube whose vertices have one to three edges is, moved by a homeomorphism
of the cube that is linear on its edges and takes its vertices over given neighbourhoods of their
projections, the sheared graph of the high edges of a diagram. Each high edge of the diagram lies
on one of its edges, whose projections meet in points only. -/
theorem exists_diagram_of_graph {T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hT : T.faces.Finite) (hdim : ∀ s ∈ T.faces, s.card ≤ 2)
    (hval : ∀ x, {x} ∈ T.faces → 1 ≤ {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
      {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ≤ 3)
    (hcube : ∀ x ∈ T.space, ∀ i, |x i| < 1) {O : (Fin 3 → ℝ) → Set (ℝ × ℝ)}
    (hO : ∀ v, O v ∈ 𝓝 (v 0, v 1)) :
    ∃ (σ ρ : ℝ) (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) (g : ℝ × ℝ → ℝ)
      (H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)),
      σ < 1 ∧ ρ < 1 ∧ IsDiagram σ ρ S ∧ IsPiecewiseAffineOn g univ ∧ (∀ q, |g q| < 1) ∧
      (∀ e ∈ S, ∀ p ∈ liftedEdge e, |p.2 + g p.1| < 1) ∧
      IsPiecewiseAffineOn H univ ∧ IsPiecewiseAffineOn H.symm univ ∧
      (∀ x, (∃ i, 1 ≤ |x i|) → H x = x) ∧ highGraph S g = H '' T.space ∧
      σ < ρ ∧ (∀ v, {v} ∈ T.faces → (H v 0, H v 1) ∈ O v ∧ ∀ i, (1 + |v i|) / 2 ≤ σ) ∧
      (∀ a b, {a, b} ∈ T.faces → ∀ t ∈ Icc (0 : ℝ) 1,
        H ((1 - t) • a + t • b) = (1 - t) • H a + t • H b) ∧
      (∀ a b a' b', {a, b} ∈ T.faces → {a', b'} ∈ T.faces → a ≠ b → a' ≠ b' →
        ({a, b} : Finset (Fin 3 → ℝ)) ≠ {a', b'} →
        (segment ℝ (H a 0, H a 1) (H b 0, H b 1) ∩
          segment ℝ (H a' 0, H a' 1) (H b' 0, H b' 1)).Subsingleton) ∧
      (∀ e ∈ S, e.2 = true → ∃ a b, {a, b} ∈ T.faces ∧ a ≠ b ∧ ∀ p ∈ liftedEdge e,
        ∃ t ∈ Icc (0 : ℝ) 1, ![p.1.1, p.1.2, p.2 + g p.1] = (1 - t) • H a + t • H b) ∧
      ((∀ v, {v} ∈ T.faces → {s ∈ T.faces | s.card = 2 ∧ v ∈ s}.ncard ≠ 1) →
        ∀ e ∈ S, e.2 = true) := by
  classical
  -- vertices and free ends
  set V : Finset (Fin 3 → ℝ) := hT.toFinset.biUnion id with hV
  have memV : ∀ {v}, v ∈ V ↔ {v} ∈ T.faces := fun {v} => by
    simp only [V, Finset.mem_biUnion, Set.Finite.mem_toFinset, id]
    exact ⟨fun ⟨s, hs, hv⟩ => T.down_closed hs (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v), fun h => ⟨_, h, Finset.mem_singleton_self v⟩⟩
  set E : Finset (Finset (Fin 3 → ℝ)) := hT.toFinset.filter fun s => s.card = 2 with hE
  have memE : ∀ {s}, s ∈ E ↔ s ∈ T.faces ∧ s.card = 2 := fun {s} => by simp [E]
  have hdeg : ∀ v ∈ V, 1 ≤ (E.filter (v ∈ ·)).card ∧ (E.filter (v ∈ ·)).card ≤ 3 := fun v hv => by
    have : {s ∈ T.faces | s.card = 2 ∧ v ∈ s} = (E.filter (v ∈ ·) : Set (Finset (Fin 3 → ℝ))) := by
      ext s
      simp [E, and_assoc]
    have h := hval v (memV.1 hv)
    rwa [this, Set.ncard_coe_finset] at h
  set free := V.filter fun v => (E.filter (v ∈ ·)).card = 1 with hfree
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ v ∈ V, ∀ i, |v i| ≤ m := by
    refine ⟨(insert 0 (V.image fun v => ‖v‖)).max' (Finset.insert_nonempty _ _),
      Finset.le_max' _ _ (Finset.mem_insert_self _ _), (Finset.max'_lt_iff _ _).2 ?_,
      fun v hv i => (norm_le_pi_norm v i).trans (Finset.le_max' _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv)))⟩
    simp only [Finset.mem_insert, Finset.mem_image]
    rintro _ (rfl | ⟨v, hv, rfl⟩)
    · exact one_pos
    · exact norm_lt_one_iff.2 (hcube v (T.convexHull_subset_space (memV.1 hv) (by simp)))
  set σ := (1 + m) / 2 with hσ
  have hσ1 : σ < 1 := by simp only [σ]; linarith
  have hσ0 : 0 < σ := by simp only [σ]; linarith
  obtain ⟨q, H, hq, hqV, hqO, hqfree, hHPA, hHsymm, hHfix, hHlin⟩ :=
    exists_generic_motion hT hcube V free
      (fun s hs v hv => Finset.mem_biUnion.2 ⟨s, hT.mem_toFinset.2 hs, hv⟩) hσ0 (fun v hv =>
        ⟨by have := hm v hv 0; simp only [σ]; linarith,
          by have := hm v hv 1; simp only [σ]; linarith⟩) hO
  -- the edges
  have hex : ∀ s : {s // s ∈ E}, ∃ a b, a ≠ b ∧ (s : Finset (Fin 3 → ℝ)) = {a, b} :=
    fun s => Finset.card_eq_two.1 (memE.1 s.2).2
  choose ea eb heab hs using hex
  have hea : ∀ s, ea s ∈ V := fun s => Finset.mem_biUnion.2
    ⟨s.1, hT.mem_toFinset.2 (memE.1 s.2).1, by simp [hs s]⟩
  have heb : ∀ s, eb s ∈ V := fun s => Finset.mem_biUnion.2
    ⟨s.1, hT.mem_toFinset.2 (memE.1 s.2).1, by simp [hs s]⟩
  let pe : {s // s ∈ E} ⊕ {u // u ∈ free} → ((Fin 3 → ℝ) ⊕ (Fin 3 → ℝ)) :=
    Sum.elim (fun s => .inl (ea s)) fun u => .inl u.1
  let qe : {s // s ∈ E} ⊕ {u // u ∈ free} → ((Fin 3 → ℝ) ⊕ (Fin 3 → ℝ)) :=
    Sum.elim (fun s => .inl (eb s)) fun u => .inr u.1
  have hpe : ∀ i, pe i ∈ V.disjSum free := by
    rintro (s | u)
    exacts [Finset.inl_mem_disjSum.2 (hea s),
      Finset.inl_mem_disjSum.2 (Finset.mem_filter.1 u.2).1]
  have hqe : ∀ i, qe i ∈ V.disjSum free := by
    rintro (s | u)
    exacts [Finset.inl_mem_disjSum.2 (heb s), Finset.inr_mem_disjSum.2 u.2]
  have hpq : ∀ i, pe i ≠ qe i := by
    rintro (s | u)
    · exact fun e => heab s (Sum.inl.inj e)
    · exact Sum.inl_ne_inr
  have hsets : ∀ i j, ({pe i, qe i} : Set _) = {pe j, qe j} → i = j := by
    rintro (s | u) (s' | u') e
    · have e' : ({ea s, eb s} : Set (Fin 3 → ℝ)) = {ea s', eb s'} := by
        have := congrArg (fun A => Sum.inl ⁻¹' A) e
        ext x
        have := Set.ext_iff.1 this x
        simpa [pe, qe] using this
      exact congrArg Sum.inl (Subtype.ext (by
        rw [hs s, hs s', ← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, e']))
    · simpa [pe, qe] using (Set.ext_iff.1 e (.inr u'.1)).2 (Or.inr rfl)
    · simpa [pe, qe] using (Set.ext_iff.1 e (.inr u.1)).1 (Or.inr rfl)
    · have := (Set.ext_iff.1 e (.inr u.1)).1 (Or.inr rfl)
      simp [pe, qe] at this
      exact congrArg Sum.inr this
  -- their full segments and the lower side of the rectangle
  let full := fun i => segment ℝ (q (pe i)) (q (qe i))
  have hfull : ∀ i j, i ≠ j → (full i ∩ full j).Subsingleton := fun i j hij =>
    hq.subsingleton_inter (hpe i) (hqe i) (hpe j) (hqe j) (hpq i) (hpq j) fun e => hij (hsets i j e)
  have hfin : (⋃ p : {p : ({s // s ∈ E} ⊕ {u // u ∈ free}) × ({s // s ∈ E} ⊕ {u // u ∈ free}) //
      p.1 ≠ p.2}, (fun x : ℝ × ℝ => -x.2) '' (full p.1.1 ∩ full p.1.2)).Finite :=
    Set.finite_iUnion fun p => ((hfull _ _ p.2).finite).image _
  obtain ⟨ρ, ⟨hσρ, hρ1⟩, hρO⟩ := ((Ioo_infinite hσ1).sdiff hfin).nonempty
  have hρ0 : 0 < ρ := hσ0.trans hσρ
  have havoid : ∀ i j, ∀ x ∈ full i, x ∈ full j → x.2 = -ρ → i = j := fun i j x hi hj h2 => by
    by_contra hij
    exact hρO (mem_iUnion.2 ⟨⟨(i, j), hij⟩, x, ⟨hi, hj⟩, by simp [h2]⟩)
  have hinl : ∀ v ∈ V, |(q (.inl v)).1| < σ ∧ -ρ < (q (.inl v)).2 ∧ (q (.inl v)).2 < ρ :=
    fun v hv => by
      obtain ⟨h1, h2⟩ := hqV v hv
      exact ⟨h1, by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩
  have hinr : ∀ u ∈ free, |(q (.inr u)).1| < σ ∧ (q (.inr u)).2 < -ρ := fun u hu =>
    ⟨(hqfree u hu).1, by linarith [(hqfree u hu).2]⟩
  have hclip : ∀ u : {u // u ∈ free}, ∃ R ∈ full (.inr u), R.2 = -ρ ∧ R ≠ q (.inl u.1) ∧
      R ≠ q (.inr u.1) ∧ segment ℝ (q (.inl u.1)) R ⊆ full (.inr u) ∧
        ∀ z ∈ segment ℝ (q (.inl u.1)) R, -ρ ≤ z.2 := fun u =>
    exists_clip (hinl u.1 (Finset.mem_filter.1 u.2).1).2.1 (hinr u.1 u.2).2
  choose R hR hR2 hRA hRB hRsub hRge using hclip
  -- the heights of the low segments
  set N := Fintype.card {u // u ∈ free}
  let lev : {u // u ∈ free} → ℝ := fun u =>
    m + (1 - m) * (((Fintype.equivFin _ u : ℕ) : ℝ) + 1) / ((N : ℝ) + 2)
  have hlev : ∀ u, m < lev u ∧ lev u < 1 := fun u => by
    have h1 : ((Fintype.equivFin _ u : ℕ) : ℝ) + 1 < (N : ℝ) + 2 := by
      have : (Fintype.equivFin _ u : ℕ) < N := (Fintype.equivFin _ u).2
      exact_mod_cast (by omega : (Fintype.equivFin _ u : ℕ) + 1 < N + 2)
    refine ⟨lt_add_of_pos_right _ (div_pos (mul_pos (by linarith) (by positivity)) (by positivity)),
      ?_⟩
    have : (1 - m) * (((Fintype.equivFin _ u : ℕ) : ℝ) + 1) / ((N : ℝ) + 2) < 1 - m := by
      rw [div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left h1 (by linarith)
    simp only [lev]
    linarith
  have hlevinj : Injective lev := fun u u' e => by
    simp only [lev, add_right_inj, div_left_inj' (show (N : ℝ) + 2 ≠ 0 by positivity),
      mul_right_inj' (show 1 - m ≠ 0 by linarith), add_left_inj, Nat.cast_inj] at e
    exact (Fintype.equivFin _).injective (Fin.ext e)
  let D : Drawing ({s // s ∈ E} ⊕ {u // u ∈ free}) :=
    { σ := σ
      ρ := ρ
      fst := fun i => q (pe i)
      lst := Sum.elim (fun s => q (.inl (eb s))) R
      high := Sum.elim (fun _ => true) fun _ => false
      height := Sum.elim
        (fun s x => ea s 2 + lineParam (q (.inl (ea s))) (q (.inl (eb s))) x * (eb s 2 - ea s 2))
        fun u x => if x = q (.inl u.1) then u.1 2 else lev u }
  have hseg : ∀ i, D.seg i ⊆ full i := by
    rintro (s | u)
    · exact Subset.rfl
    · exact hRsub u
  have hge : ∀ i, ∀ x ∈ D.seg i, -ρ ≤ x.2 := by
    rintro (s | u) x hx
    · refine (convex_halfSpace_ge (f := Prod.snd) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        (-ρ)).segment_subset
        ?_ ?_ hx
      exacts [(hinl _ (hea s)).2.1.le, (hinl _ (heb s)).2.1.le]
    · exact hRge u x hx
  have hne : ∀ s : {s // s ∈ E}, q (.inl (ea s)) ≠ q (.inl (eb s)) := fun s e =>
    heab s (Sum.inl.inj (hq.injOn (hpe (.inl s)) (hqe (.inl s)) e))
  -- a chosen point in a clipped segment is an end of it
  have hvert : ∀ a ∈ V.disjSum free, ∀ j, q a ∈ D.seg j →
      (a = pe j ∨ (a = qe j ∧ D.high j = true)) := by
    intro a ha j hm
    rcases hq.eq_or_eq_of_mem_segment (hpe j) (hqe j) ha (hpq j) (hseg j hm) with e | e
    · exact Or.inl e
    · rcases j with s | u
      · exact Or.inr ⟨e, rfl⟩
      · have := hge _ _ hm
        rw [e] at this
        linarith [(hinr u.1 u.2).2, show -ρ ≤ (q (Sum.inr u.1)).2 from this]
  have hends : ∀ i, ∀ x ∈ D.ends i, (∃ v ∈ V, x = q (.inl v)) ∨ x.2 = -ρ := by
    rintro (s | u) x (rfl | rfl)
    · exact Or.inl ⟨_, hea s, rfl⟩
    · exact Or.inl ⟨_, heb s, rfl⟩
    · exact Or.inl ⟨_, (Finset.mem_filter.1 u.2).1, rfl⟩
    · exact Or.inr (hR2 u)
  have hinc : ∀ v ∈ V, ∀ j, q (.inl v) ∈ D.seg j ↔
      Sum.elim (fun s : {s // s ∈ E} => v ∈ (s : Finset (Fin 3 → ℝ)))
        (fun u : {u // u ∈ free} => v = u.1) j := by
    intro v hv j
    constructor
    · intro hm
      rcases hvert _ (Finset.inl_mem_disjSum.2 hv) j hm with e | ⟨e, -⟩ <;> rcases j with s | u
      · simp [hs s, Sum.inl.inj e]
      · exact Sum.inl.inj e
      · simp [hs s, Sum.inl.inj e]
      · exact absurd e Sum.inl_ne_inr
    · rcases j with s | u
      · simp only [Sum.elim_inl, hs s, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      · rintro rfl
        exact left_mem_segment ℝ _ _
  have hend_of : ∀ v ∈ V, ∀ j, q (.inl v) ∈ D.seg j → q (.inl v) ∈ D.ends j := by
    intro v hv j hm
    rcases hvert _ (Finset.inl_mem_disjSum.2 hv) j hm with e | ⟨e, hh⟩ <;> rcases j with s | u
    · exact Or.inl (congrArg q e)
    · exact Or.inl (congrArg q e)
    · exact Or.inr (congrArg q e)
    · exact absurd hh Bool.false_ne_true
  -- points of segments in space
  let pos : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v => ![(q (.inl v)).1, (q (.inl v)).2, v 2]
  have hpoint : ∀ (s : {s // s ∈ E}) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      H ((1 - t) • ea s + t • eb s) = (1 - t) • pos (ea s) + t • pos (eb s) := fun s t ht => by
    have := hHlin _ (memE.1 s.2).1 (fun v => if v = ea s then 1 - t else t) (fun v _ => by
      split_ifs <;> linarith [ht.1, ht.2]) (by simp [hs s, Finset.sum_pair (heab s), (heab s).symm])
    simpa [pos, hs s, Finset.sum_pair (heab s), (heab s).symm] using this
  have hcoord : ∀ (s : {s // s ∈ E}) (t : ℝ),
      ((((1 - t) • pos (ea s) + t • pos (eb s)) 0, ((1 - t) • pos (ea s) + t • pos (eb s)) 1) :
        ℝ × ℝ) = D.point (.inl s) t ∧
      ((1 - t) • pos (ea s) + t • pos (eb s)) 2 = ea s 2 + t * (eb s 2 - ea s 2) := fun s t => by
    simp only [Drawing.point, D, pe, pos, Sum.elim_inl]
    refine ⟨Prod.ext ?_ ?_, ?_⟩ <;> simp <;> ring
  have hparam : ∀ (s : {s // s ∈ E}) (t : ℝ), D.height (.inl s) (D.point (.inl s) t) =
      ea s 2 + t * (eb s 2 - ea s 2) := fun s t => by
    simp only [D, Drawing.point, pe, Sum.elim_inl, lineParam_apply (hne s) t]
  have hbd : ∀ (s : {s // s ∈ E}) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      |ea s 2 + t * (eb s 2 - ea s 2)| ≤ m := fun s t ht => by
    have h0 := abs_le.1 (hm _ (hea s) 2)
    have h1 := abs_le.1 (hm _ (heb s) 2)
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  have hvz : ∀ v ∈ V, ∀ j, q (.inl v) ∈ D.seg j → D.height j (q (.inl v)) = v 2 := by
    intro v hv j hm
    rcases hvert _ (Finset.inl_mem_disjSum.2 hv) j hm with e | ⟨e, hh⟩ <;> rcases j with s | u
    · obtain rfl := Sum.inl.inj e
      have := hparam s 0
      simpa [Drawing.point, D, pe] using this
    · obtain rfl := Sum.inl.inj e
      simp [D]
    · obtain rfl := Sum.inl.inj e
      have := hparam s 1
      simpa [Drawing.point, D, pe] using this
    · exact absurd hh Bool.false_ne_true
  have hvalid : D.IsValid := by
    refine ⟨hσ0, hρ0, ?_,
      fun i j hij => (hfull i j hij).anti (inter_subset_inter (hseg i) (hseg j)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (s | u)
      exacts [hne s, (hRA u).symm]
    · intro i j x hx hj
      rcases hends i x hx with ⟨v, hv, rfl⟩ | h2
      · exact hend_of v hv j hj
      · obtain rfl := havoid i j x (hseg i (Drawing.mem_seg_of_mem_ends hx)) (hseg j hj) h2
        exact hx
    · intro i j k x hi hxi hj hk hij hik
      by_contra hjk
      have hnot : ∀ w ∈ V.disjSum free, q w ≠ x := by
        intro w hw e
        subst e
        rcases hvert w hw i hi with e | ⟨e, hh⟩
        · exact hxi (Or.inl (congrArg q e))
        · rcases i with s | u
          · exact hxi (Or.inr (congrArg q e))
          · exact absurd hh Bool.false_ne_true
      exact hjk (hsets j k (hq.eq_of_three (hpe i) (hqe i) (hpe j) (hqe j) (hpe k) (hqe k)
        (hpq i) (hpq j) (hpq k) (fun e => hij (hsets i j e)) (fun e => hik (hsets i k e)) hnot
        (hseg i hi) (hseg j hj) (hseg k hk)))
    · intro i x hx
      refine ⟨?_, hge i x (Drawing.mem_seg_of_mem_ends hx), ?_⟩
      · rcases hends i x hx with ⟨v, hv, rfl⟩ | h2
        · exact (hinl v hv).1
        · rcases i with s | u
          · rcases hx with rfl | rfl
            exacts [(hinl _ (hea s)).1, (hinl _ (heb s)).1]
          · rcases hx with rfl | rfl
            · exact (hinl _ (Finset.mem_filter.1 u.2).1).1
            · have hconv : Convex ℝ {z : ℝ × ℝ | |z.1| < σ} := by
                simp only [abs_lt]
                exact (convex_halfSpace_gt (f := Prod.fst) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).inter
                  (convex_halfSpace_lt (f := Prod.fst) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
              exact hconv.segment_subset (hinl _ (Finset.mem_filter.1 u.2).1).1 (hinr u.1 u.2).1
                (hR u)
      · rcases hends i x hx with ⟨v, hv, rfl⟩ | h2
        · exact (hinl v hv).2.2
        · rw [h2]
          exact neg_lt_self hρ0
    · intro i h
      have := h.1
      rcases i with s | u
      · exact (hinl _ (hea s)).2.1.ne' this
      · exact (hinl _ (Finset.mem_filter.1 u.2).1).2.1.ne' this
    · intro i x hx h2
      refine ⟨?_, fun j hj => (havoid i j x (hseg i (Drawing.mem_seg_of_mem_ends hx)) (hseg j hj)
        h2).symm⟩
      rcases i with s | u
      · rcases hx with rfl | rfl
        exacts [absurd h2 (hinl _ (hea s)).2.1.ne', absurd h2 (hinl _ (heb s)).2.1.ne']
      · rfl
    · intro i x hx h2
      obtain ⟨v, hv, rfl⟩ := (hends i x hx).resolve_right h2
      -- the segments at the vertex
      set K := Finset.univ.filter fun j => q (Sum.inl v) ∈ D.seg j
      have memK : ∀ {j}, j ∈ K ↔ q (Sum.inl v) ∈ D.seg j := fun {j} => by simp [K]
      have hKeq : K = (Finset.univ.filter fun s : {s // s ∈ E} => v ∈ s.1).disjSum
          (Finset.univ.filter fun u : {u // u ∈ free} => v = u.1) := by
        ext (s | u) <;> simp [K, hinc v hv]
      have hF : (Finset.univ.filter fun s : {s // s ∈ E} => v ∈ s.1).card =
          (E.filter (v ∈ ·)).card := by
        refine Finset.card_bij (fun s _ => s.1) (fun s hs => ?_) (fun a _ b _ h => Subtype.ext h)
          fun s hs => ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact Finset.mem_filter.2 ⟨s.2, hs⟩
        · exact ⟨⟨s, (Finset.mem_filter.1 hs).1⟩, by simpa using (Finset.mem_filter.1 hs).2, rfl⟩
      have hcard : K.card = if (E.filter (v ∈ ·)).card = 1 then 2 else (E.filter (v ∈ ·)).card := by
        rw [hKeq, Finset.card_disjSum, hF]
        split_ifs with h1
        · rw [h1, Finset.card_eq_one.2 ⟨⟨v, Finset.mem_filter.2 ⟨hv, h1⟩⟩, ?_⟩]
          ext u
          simp [Subtype.ext_iff, eq_comm]
        · rw [add_eq_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro u - rfl
          exact h1 (Finset.mem_filter.1 u.2).2
      have hi : i ∈ K := memK.2 (Drawing.mem_seg_of_mem_ends hx)
      obtain ⟨d1, d3⟩ := hdeg v hv
      have hK : K.card = 2 ∨ (K.card = 3 ∧ ∀ j ∈ K, D.high j = true) := by
        split_ifs at hcard with h1
        · exact Or.inl hcard
        · rcases (show K.card = 2 ∨ K.card = 3 by omega) with hc | hc
          · exact Or.inl hc
          · refine Or.inr ⟨hc, ?_⟩
            rintro (s | u) hjK
            · rfl
            · have e : v = u.1 := (hinc v hv _).1 (memK.1 hjK)
              exact absurd (e ▸ (Finset.mem_filter.1 u.2).2) h1
      simp only [← memK]
      exact exists_others hi hK
    · rintro (s | u) x hx
      · obtain ⟨t, ht, rfl⟩ := Drawing.mem_seg_iff.1 hx
        rw [hparam]
        exact (hbd s t ht).trans_lt hm1
      · simp only [D, Sum.elim_inr]
        split_ifs
        · exact (hm _ (Finset.mem_filter.1 u.2).1 2).trans_lt hm1
        · exact abs_lt.2 ⟨by linarith [(hlev u).1], (hlev u).2⟩
    · intro i j x hi hj
      rcases hends i x hi with ⟨v, hv, rfl⟩ | h2
      · rw [hvz v hv i (Drawing.mem_seg_of_mem_ends hi),
          hvz v hv j (Drawing.mem_seg_of_mem_ends hj)]
      · rw [havoid i j x (hseg i (Drawing.mem_seg_of_mem_ends hi))
          (hseg j (Drawing.mem_seg_of_mem_ends hj)) h2]
    · intro i j hij x hi hj hxi
      have hnov : ∀ v ∈ V, q (.inl v) ≠ x := fun v hv e => hxi (e ▸ hend_of v hv i (e ▸ hi))
      have hlowz : ∀ (u : {u // u ∈ free}), D.height (.inr u) x = lev u := fun u => by
        simp only [D, Sum.elim_inr, if_neg (Ne.symm (hnov _ (Finset.mem_filter.1 u.2).1))]
      have hhighz : ∀ (s : {s // s ∈ E}), x ∈ D.seg (.inl s) → |D.height (.inl s) x| ≤ m := by
        intro s hx
        obtain ⟨t, ht, rfl⟩ := Drawing.mem_seg_iff.1 hx
        rw [hparam]
        exact hbd s t ht
      rcases i with s | u <;> rcases j with s' | u'
      · -- two points of the moved graph one above the other
        intro e
        obtain ⟨t, ht, rfl⟩ := Drawing.mem_seg_iff.1 hi
        obtain ⟨t', ht', hpt⟩ := Drawing.mem_seg_iff.1 hj
        rw [hparam, ← hpt, hparam] at e
        have hmem : ∀ (s : {s // s ∈ E}) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
            (1 - t) • ea s + t • eb s ∈ convexHull ℝ ((s : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) :=
          fun s t ht => by
            rw [hs s, Finset.coe_pair, convexHull_pair]
            exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
        have heq : (1 - t) • ea s + t • eb s = (1 - t') • ea s' + t' • eb s' := by
          refine H.injective ?_
          rw [hpoint s t ht, hpoint s' t' ht']
          have c1 := hcoord s t
          have c2 := hcoord s' t'
          ext k
          fin_cases k
          · exact (congrArg Prod.fst c1.1).trans ((congrArg Prod.fst hpt.symm).trans
              (congrArg Prod.fst c2.1).symm)
          · exact (congrArg Prod.snd c1.1).trans ((congrArg Prod.snd hpt.symm).trans
              (congrArg Prod.snd c2.1).symm)
          · exact c1.2.trans (e.trans c2.2.symm)
        have hin := T.inter_subset_convexHull (memE.1 s.2).1 (memE.1 s'.2).1
          ⟨hmem s t ht, heq ▸ hmem s' t' ht'⟩
        have hsub : ((s.1 : Set (Fin 3 → ℝ)) ∩ s'.1).Subsingleton := by
          intro v hv w hw
          by_contra hvw
          have key : ∀ r : {s // s ∈ E}, v ∈ r.1 → w ∈ r.1 → r.1 = {v, w} := fun r h1 h2 =>
            (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.2
              ⟨h1, Finset.singleton_subset_iff.2 h2⟩)
              (by rw [(memE.1 r.2).2, Finset.card_pair hvw])).symm
          exact hij (congrArg Sum.inl
            (Subtype.ext ((key s hv.1 hw.1).trans (key s' hv.2 hw.2).symm)))
        rcases hsub.eq_empty_or_singleton with h0 | ⟨v, hv⟩
        · rw [h0, convexHull_empty] at hin
          exact hin
        · rw [hv, convexHull_singleton, mem_singleton_iff] at hin
          have hvs : v ∈ s.1 := (hv.symm.subset rfl).1
          have hvV : v ∈ V :=
            Finset.mem_biUnion.2 ⟨s.1, hT.mem_toFinset.2 (memE.1 s.2).1, hvs⟩
          have hHv : H v = pos v := by
            simpa using hHlin {v} (memV.1 hvV) (fun _ => 1) (fun _ _ => zero_le_one) (by simp)
          refine hnov v hvV ?_
          rw [← (hcoord s t).1, ← hpoint s t ht, hin, hHv]
          simp [pos]
      · rw [hlowz]
        exact fun e => absurd (hhighz s hi) (not_le.2 (e ▸ (hlev u').1.trans_le (le_abs_self _)))
      · rw [hlowz]
        exact fun e => absurd (hhighz s' hj) (not_le.2 (e ▸ (hlev u).1.trans_le (le_abs_self _)))
      · rw [hlowz, hlowz]
        exact fun e => hij (congrArg Sum.inr (hlevinj e))
    · rintro (s | u) hh t -
      · have h0 := hparam s 0
        have h1 := hparam s 1
        simp only [Drawing.point_zero, Drawing.point_one] at h0 h1
        rw [hparam, h0, h1]
        ring
      · exact absurd hh Bool.false_ne_true
  obtain ⟨S, g, hS, hg, hg1, hS1, hpart, hhigh⟩ := hvalid.exists_diagram
  have hHv : ∀ v ∈ V, H v = pos v := fun v hv => by
    simpa using hHlin {v} (memV.1 hv) (fun _ => 1) (fun _ _ => zero_le_one) (by simp)
  have hπ : ∀ v ∈ V, (H v 0, H v 1) = q (.inl v) := fun v hv => by simp [hHv v hv, pos]
  have hedge : ∀ a b : Fin 3 → ℝ, {a, b} ∈ T.faces → a ≠ b → ∃ s : {s // s ∈ E}, s.1 = {a, b} :=
    fun a b h hab => ⟨⟨_, memE.2 ⟨h, Finset.card_pair hab⟩⟩, rfl⟩
  have hmemV : ∀ {a : Fin 3 → ℝ} {s : Finset (Fin 3 → ℝ)}, s ∈ T.faces → a ∈ s → a ∈ V :=
    fun hs ha => Finset.mem_biUnion.2 ⟨_, hT.mem_toFinset.2 hs, ha⟩
  refine ⟨σ, ρ, S, g, H, hσ1, hρ1, hS, hg, hg1, hS1, hHPA, hHsymm, hHfix, ?_, hσρ,
    fun v hv => ⟨hπ v (memV.2 hv) ▸ hqO v (memV.2 hv), fun i => ?_⟩, fun a b hab t ht => ?_,
    fun a b a' b' h h' hne hne' hdiff => ?_, fun e he hf => ?_, fun hfull' e he => ?_⟩
  rotate_left
  · have := hm v (memV.2 hv) i
    simp only [σ]
    linarith
  · rcases eq_or_ne a b with rfl | hne
    · rw [Convex.combo_self (by ring), Convex.combo_self (by ring)]
    · have := hHlin _ hab (fun v => if v = a then 1 - t else t) (fun v _ => by
        split_ifs <;> linarith [ht.1, ht.2]) (by simp [Finset.sum_pair hne, hne.symm])
      rw [hHv a (hmemV hab (by simp)), hHv b (hmemV hab (by simp))]
      simpa [pos, Finset.sum_pair hne, hne.symm] using this
  · obtain ⟨r, hr⟩ := hedge a b h hne
    obtain ⟨r', hr'⟩ := hedge a' b' h' hne'
    have hcast : ∀ (r : {s // s ∈ E}) (a b : Fin 3 → ℝ), r.1 = {a, b} → a ≠ b →
        full (.inl r) = segment ℝ (H a 0, H a 1) (H b 0, H b 1) := fun r a b e hab => by
      rw [hπ a (hmemV (memE.1 r.2).1 (by simp [e])), hπ b (hmemV (memE.1 r.2).1 (by simp [e]))]
      have e' : ({ea r, eb r} : Set (Fin 3 → ℝ)) = {a, b} := by
        rw [← Finset.coe_pair, ← Finset.coe_pair, ← hs r, e]
      rcases Set.pair_eq_pair_iff.1 e' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp only [full, pe, qe, Sum.elim_inl, ha, hb]
      · simp only [full, pe, qe, Sum.elim_inl, ha, hb]
        rw [segment_symm]
    rw [← hcast r a b hr hne, ← hcast r' a' b' hr' hne']
    exact hfull _ _ fun e => hdiff (by rw [← hr, ← hr', Sum.inl.inj e])
  · obtain ⟨i, hi, hpi⟩ := hpart e he
    rw [hf] at hi
    rcases i with s | u
    · refine ⟨ea s, eb s, hs s ▸ (memE.1 s.2).1, heab s, fun p hp => ?_⟩
      obtain ⟨t, ht, h01, h2⟩ := hpi hi.symm p hp
      refine ⟨t, ht, ?_⟩
      rw [hHv _ (hea s), hHv _ (heb s)]
      have c := hcoord s t
      have h0 := hparam s 0
      have h1 := hparam s 1
      simp only [Drawing.point_zero, Drawing.point_one] at h0 h1
      rw [h0, h1] at h2
      ext k
      fin_cases k
      · exact (congrArg Prod.fst h01).trans (congrArg Prod.fst c.1).symm
      · exact (congrArg Prod.snd h01).trans (congrArg Prod.snd c.1).symm
      · refine Eq.trans ?_ c.2.symm
        change p.2 + g p.1 = _
        rw [h2]
        ring
    · exact absurd hi.symm Bool.false_ne_true
  · obtain ⟨i, hi, -⟩ := hpart e he
    rcases i with s | u
    · exact hi
    · obtain ⟨hu, hu1⟩ := Finset.mem_filter.1 u.2
      refine absurd ?_ (hfull' u.1 (memV.1 hu))
      rwa [show {s ∈ T.faces | s.card = 2 ∧ u.1 ∈ s} =
          (E.filter (u.1 ∈ ·) : Set (Finset (Fin 3 → ℝ))) from by
        ext s
        simp [E, and_assoc], Set.ncard_coe_finset]
  ext z
  rw [hhigh]
  constructor
  · rintro ⟨s | u, hh, t, ht, h01, h2⟩
    · refine ⟨(1 - t) • ea s + t • eb s, T.convexHull_subset_space (memE.1 s.2).1 ?_, ?_⟩
      · rw [hs s, Finset.coe_pair, convexHull_pair]
        exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
      · rw [hpoint s t ht]
        have c := hcoord s t
        have h0 := hparam s 0
        have h1 := hparam s 1
        simp only [Drawing.point_zero, Drawing.point_one] at h0 h1
        rw [h0, h1] at h2
        ext k
        fin_cases k
        · exact (congrArg Prod.fst c.1).trans (congrArg Prod.fst h01.symm)
        · exact (congrArg Prod.snd c.1).trans (congrArg Prod.snd h01.symm)
        · refine c.2.trans ?_
          change _ = z 2
          rw [h2]
          ring
    · exact absurd hh Bool.false_ne_true
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨f, hf, hpf⟩ := T.mem_space_iff.1 hp
    -- every point is on an edge
    obtain ⟨s, hps⟩ : ∃ s : {s // s ∈ E}, p ∈ convexHull ℝ (s.1 : Set (Fin 3 → ℝ)) := by
      have h1 : 1 ≤ f.card := Finset.card_pos.2 (T.nonempty_of_mem_faces hf)
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h.symm
        obtain ⟨s, hs'⟩ := Finset.card_pos.1 (hdeg v (memV.2 hf)).1
        rw [Finset.mem_filter] at hs'
        exact ⟨⟨s, hs'.1⟩, convexHull_mono (by simpa using hs'.2) hpf⟩
      · exact ⟨⟨f, memE.2 ⟨hf, le_antisymm (hdim f hf) h⟩⟩, hpf⟩
    rw [hs s, Finset.coe_pair, convexHull_pair] at hps
    obtain ⟨a, t, ha, ht, hat, rfl⟩ := hps
    obtain rfl : a = 1 - t := by linarith
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
    refine ⟨.inl s, rfl, t, ht', ?_, ?_⟩
    · rw [hpoint s t ht', ← (hcoord s t).1]
    · have h0 := hparam s 0
      have h1 := hparam s 1
      simp only [Drawing.point_zero, Drawing.point_one] at h0 h1
      rw [hpoint s t ht', (hcoord s t).2, h0, h1]
      ring

end HandleCalculus.Shadow
