/-
Positional sums of triangulations with weights at the middles of the triangles.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.ChangeInvariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.MoveSigns
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.SideSplit

/-!
# Sums with weights at the middles are invariant under moves

A weight of states at the points of a space gives a weight to every triangle of a triangulation,
at its middle.  When the weight is one off the boundary and the identities of all patterns hold,
the positional sum of the triangulation, divided by a constant at every vertex, is invariant
under congruence, moves inside and homeomorphisms fixing the boundary.

## Main definitions

* `ShortProofs.TVInvariance.middleWeight`: the weight of a triangle.
* `ShortProofs.TVInvariance.middleSum`: the sum.

## Main results

* `ShortProofs.TVInvariance.isMoveInvariant_middleSum`: invariance under moves.
-/

open Function PreAbstractSimplicialComplex StateSum
open DefectTQFT (NamedTriangulation IsMoveInvariant signedTuples push_signedTuples_vertex_comp)
open DefectTQFT.NamedTriangulation (Coincide singleton_mem_faces_iff)
open Canon.Stellar (push)
open scoped Manifold ContDiff Classical

noncomputable section

namespace ShortProofs.TVInvariance

variable {W : Type} [TopologicalSpace W] {k : Type*} [Field k] {J I₀ : Type*}

/-- The weight of the triangle `x y z` of a triangulation is that at its middle. -/
def middleWeight (T : TriangulationB W) (w : W → I₀ → k) (x y z : Fin T.numVertices) (i : I₀) : k :=
  if h : ({x, y, z} : Finset _) ∈ T.complex.faces then
    w (T.toHomeomorph ⟨stdSimplex.map ![x, y, z] stdSimplex.barycenter,
      T.complex.map_mem_realization _ h (fun j => by fin_cases j <;> simp) _⟩) i
  else 1

/-- The positional sum with weights at the middles of the triangles, divided by `c` at every
vertex, a tetrahedron being positive when its sign is `-1`. -/
def middleSum [Fintype I₀] (M : LabelModel k J I₀) (c : k) (w : W → I₀ → k) (T : TriangulationB W)
    (ε : T.Simplex 3 → ℤˣ) (_ : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) : k :=
  c⁻¹ ^ T.numVertices *
    positionalSum M.gp M.gn ∅ (fun _ _ => M.d) (middleWeight T w)
      T.complex.toPreAbstractSimplicialComplex (T.signedOrderings fun s => -ε s)

section Names

variable {p q : NamedTriangulation W ℕ}

omit [TopologicalSpace W] in
/-- The coordinate of a name is the sum of the coordinates of its vertices. -/
theorem coord_map [TopologicalSpace W] (p : NamedTriangulation W ℕ) {n : ℕ}
    (g : Fin n → Fin p.T.numVertices) (x : stdSimplex ℝ (Fin n))
    (hz : (stdSimplex.map g x : Fin p.T.numVertices → ℝ) ∈ p.T.complex.stdRealization) (v : ℕ) :
    p.coord ⟨_, hz⟩ v = ∑ i ∈ Finset.univ.filter (fun i => p.name (g i) = v), x.1 i := by
  by_cases hv : v ∈ Set.range p.name
  · obtain ⟨a, rfl⟩ := hv
    rw [p.coord_name]
    show (stdSimplex.map g x : Fin p.T.numVertices → ℝ) a = _
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, p.name.injective.eq_iff]
    rfl
  · rw [NamedTriangulation.coord, extend_apply' _ _ _ fun ⟨a, ha⟩ => hv ⟨a, ha⟩]
    exact (Finset.sum_eq_zero fun i hi => absurd ⟨g i, (Finset.mem_filter.1 hi).2⟩ hv).symm

/-- Triangles with the same names in coinciding triangulations have one weight. -/
theorem middleWeight_eq (hco : Coincide p q) (w : W → I₀ → k) {a b z : Fin p.T.numVertices}
    {a' b' z' : Fin q.T.numVertices} (ha : p.name a = q.name a') (hb : p.name b = q.name b')
    (hz : p.name z = q.name z') (h : ({a, b, z} : Finset _) ∈ p.T.complex.faces)
    (h' : ({a', b', z'} : Finset _) ∈ q.T.complex.faces) :
    middleWeight p.T w a b z = middleWeight q.T w a' b' z' := by
  funext i
  rw [middleWeight, middleWeight, dif_pos h, dif_pos h']
  refine congrArg (w · i) (hco _ _ (funext fun v => ?_))
  rw [coord_map, coord_map]
  refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
  fin_cases j <;> simp [ha, hb, hz]

/-- A named face is the image of a face. -/
theorem mem_of_image_name (q : NamedTriangulation W ℕ) {s : Finset (Fin q.T.numVertices)}
    (hs : s.Nonempty) (h : s.image q.name ∈ q.faces) : s ∈ q.T.complex.faces := by
  obtain ⟨u, hu, e⟩ := h
  obtain rfl : u = s := Finset.image_injective q.name.injective e
  exact hu.resolve_left hs.ne_empty

/-- A positive tetrahedron is one of sign `-1`, read by names. -/
theorem toFun_mem_signedOrderings_iff_push (p : NamedTriangulation W ℕ)
    (ε : p.T.Simplex 3 → ℤˣ) (τ : p.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    τ.toFun ∈ p.T.signedOrderings (fun s => -ε s) ↔
      push p.name (signedTuples p.T ε) (p.name ∘ τ.toFun) = -1 := by
  let s : p.T.Simplex 3 := ⟨τ.verts, τ.2.2.2.2, by
    rw [← OrdTetrahedron.image_toFun, Finset.card_image_of_injective _ τ.toFun_injective]
    rfl⟩
  have hv : τ.toFun = s.vertex := Finset.orderEmbOfFin_unique s.2.2
    (fun i => (OrdTetrahedron.image_toFun τ).le (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exacts [τ.2.1, τ.2.2.1, τ.2.2.2.1])
  constructor
  · rintro ⟨t, π, e, hπ⟩
    rw [e, push_signedTuples_vertex_comp, hπ]
    rcases Int.units_eq_one_or (ε t) with e' | e' <;> simp [e']
  · intro h
    have h1 : push p.name (signedTuples p.T ε) (p.name ∘ s.vertex) = (ε s : ℤ) := by
      simpa using push_signedTuples_vertex_comp (φ := p.name) (ε := ε) s 1
    rw [hv, h1] at h
    refine ⟨s, 1, by rw [hv]; rfl, ?_⟩
    show _ = -ε s
    rw [Units.ext (show (ε s : ℤ) = ((-1 : ℤˣ) : ℤ) by simpa using h)]
    simp

variable [Fintype I₀] (M : LabelModel k J I₀) (c : k) (w : W → I₀ → k)

/-- **Numberings with one order on the edges have one sum.** -/
theorem middleSum_congr {ε : p.T.Simplex 3 → ℤˣ} {η : q.T.Simplex 3 → ℤˣ}
    {h : Fin p.T.numVertices → Fin p.T.numVertices → PUnit.{1}}
    {h' : Fin q.T.numVertices → Fin q.T.numVertices → PUnit.{1}}
    (hf : q.faces = p.faces) (hco : Coincide p q)
    (hord : ∀ x y, {x, y} ∈ p.faces → p.Before x y → q.Before x y)
    (hpush : push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η)) :
    middleSum M c w q.T η h' = middleSum M c w p.T ε h := by
  have hex : ∀ i, ∃ j, q.name j = p.name i := fun i => singleton_mem_faces_iff.1 (by
    rw [hf]; exact singleton_mem_faces_iff.2 ⟨i, rfl⟩)
  choose f hf' using hex
  have hinj : Injective f := fun a b e => p.name.injective (by rw [← hf', ← hf', e])
  have hsurj : Surjective f := fun j => by
    obtain ⟨i, hi⟩ := singleton_mem_faces_iff.1
      (hf ▸ singleton_mem_faces_iff.2 ⟨j, rfl⟩ : {q.name j} ∈ p.faces)
    exact ⟨i, q.name.injective ((hf' i).trans hi)⟩
  have hn : q.T.numVertices = p.T.numVertices := by
    simpa using (Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
  have himage : ∀ s : Finset (Fin p.T.numVertices),
      (s.image f).image q.name = s.image p.name := fun s => by
    rw [Finset.image_image]
    exact Finset.image_congr fun a _ => hf' a
  have hE : IsOrdEmbedding f p.T.complex.toPreAbstractSimplicialComplex
      q.T.complex.toPreAbstractSimplicialComplex := by
    refine ⟨hinj, fun x y hxy hm => ?_, fun s hs => mem_of_image_name q ?_ ?_⟩
    · have hb := hord (p.name x) (p.name y) ⟨{x, y}, Or.inr hm, by simp⟩
        ((p.before_iff x y).2 hxy)
      rw [← hf' x, ← hf' y] at hb
      exact (q.before_iff _ _).1 hb
    · exact (p.T.complex.isRelLowerSet_faces hs).1.image f
    · rw [himage, hf]
      exact ⟨s, Or.inr hs, rfl⟩
  unfold middleSum
  rw [congrArg (c⁻¹ ^ ·) hn, positionalSum_eq_of_forall_exists_image hE (fun t ht => ?_)
    (P := p.T.signedOrderings fun s => -ε s) (de := fun _ _ => M.d)
    (wt := middleWeight p.T w) (fun τ => ?_) (fun _ => rfl) (fun τ => ?_)]
  · have : t.image q.name ∈ p.faces := hf ▸ ⟨t, Or.inr ht, rfl⟩
    obtain ⟨s, hs, hst⟩ := this
    refine ⟨s, ?_, Finset.image_injective q.name.injective ((himage s).trans hst)⟩
    exact hs.resolve_left fun h0 =>
      ((q.T.complex.isRelLowerSet_faces ht).1.image q.name).ne_empty (by
        rw [← hst, h0]; rfl)
  · rw [← OrdTetrahedron.toFun_push hE, toFun_mem_signedOrderings_iff_push,
      toFun_mem_signedOrderings_iff_push, hpush, OrdTetrahedron.toFun_push,
      show q.name ∘ (f ∘ τ.toFun) = p.name ∘ τ.toFun from funext fun i => hf' _]
  · exact (middleWeight_eq hco w (hf' _).symm (hf' _).symm (hf' _).symm τ.2.2.2
      (τ.push hE).2.2.2).symm

variable [Fintype J] [Nonempty J] [Nonempty I₀]

/-- The named faces of a renumbered triangulation. -/
theorem mem_map_faces_iff {r : NamedTriangulation W ℕ} {N : ℕ} {ν : Fin N → ℕ} (hν : Injective ν)
    {f : Fin r.T.numVertices → Fin N} (hf : ∀ i, ν (f i) = r.name i) (t : Finset (Fin N)) :
    t ∈ (r.T.complex.toPreAbstractSimplicialComplex.map f).faces ↔
      t.Nonempty ∧ t.image ν ∈ r.faces := by
  have himage : ∀ s : Finset (Fin r.T.numVertices),
      (s.image f).image ν = s.image r.name := fun s => by
    rw [Finset.image_image]
    exact Finset.image_congr fun a _ => hf a
  constructor
  · intro ht
    obtain ⟨s, hs, rfl⟩ := mem_faces_map.1 ht
    exact ⟨(r.T.complex.isRelLowerSet_faces hs).1.image f, s, Or.inr hs, (himage s).symm⟩
  · rintro ⟨hne, s, hs, e⟩
    have hst : s.image f = t := Finset.image_injective hν ((himage s).trans e)
    refine mem_faces_map.2 ⟨s, hs.resolve_left fun h0 => ?_, hst⟩
    rw [← hst, h0] at hne
    simp at hne

/-- **One side of a move in a common numbering.**  The sum is a sum over the values shared by
the side and the rest of the sums of the rest times those of the side. -/
theorem middleSum_eq_sum_sideSum {r : NamedTriangulation W ℕ} {N : ℕ} {ν : Fin N → ℕ}
    (hν : Injective ν) {f : Fin r.T.numVertices → Fin N} (hf : StrictMono f)
    (hfν : ∀ i, ν (f i) = r.name i) {wN : Fin N → Fin N → Fin N → I₀ → k}
    (hwN : ∀ τ : r.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      wN (f τ.1.1) (f τ.1.2.1) (f τ.1.2.2) = middleWeight r.T w τ.1.1 τ.1.2.1 τ.1.2.2)
    {e : Fin 5 → Fin N} (he : StrictMono e) {P : Finset (Fin 5)} (hP : P.Nonempty)
    (hP' : Pᶜ.Nonempty) {L : PreAbstractSimplicialComplex (Fin 5)}
    (hL : ∀ t, t ∈ L.faces ↔ t.Nonempty ∧ ¬P ⊆ t ∧ ¬Pᶜ ⊆ t)
    {K₁ : PreAbstractSimplicialComplex (Fin N)}
    (hK₁ : ∀ t, t ∈ K₁.faces ↔ t.Nonempty ∧ t.image ν ∈ r.faces ∧ ¬Pᶜ.image e ⊆ t)
    (hmem : ∀ s : Finset (Fin 5), s.image (ν ∘ e) ∈ r.faces ↔ ¬P ⊆ s)
    (hstar : ∀ t ∈ r.faces, Pᶜ.image (ν ∘ e) ⊆ t → t ⊆ Finset.univ.image (ν ∘ e))
    (hin : ∀ x ∈ sideTriangles P, ∀ i,
      wN (e (triangleVertex x 0)) (e (triangleVertex x 1)) (e (triangleVertex x 2)) i = 1)
    {ε : r.T.Simplex 3 → ℤˣ} {σ : Bool}
    (hσ : ∀ (s : r.T.Simplex 3) (l : Fin 5), r.name ∘ s.vertex = (ν ∘ e) ∘ l.succAbove →
      (ε s == -1) = xor σ (decide (Even (l : ℕ))))
    {ψ : (Fin 4 → ℕ) → ℤ}
    (hψ : ∀ τ : K₁.OrdTetrahedron,
      push r.name (signedTuples r.T ε) (ν ∘ τ.toFun) = ψ (ν ∘ τ.toFun))
    (h : Fin r.T.numVertices → Fin r.T.numVertices → PUnit.{1}) :
    middleSum M c w r.T ε h = c⁻¹ ^ (Finset.univ.filter fun a => {a} ∈ K₁.faces).card *
      ∑ᶠ v : (L.OrdEdge → J) × (L.OrdTriangle → I₀),
        positionalSum M.gp M.gn ∅ (outerEdgeWeight e L M.d v.1) (outerTriangleWeight e L wN v.2)
            K₁ {g | ψ (ν ∘ g) = -1} *
          sideSum M.gp M.gn (fun _ : PUnit.{1} => Finset.univ) (fun _ _ _ => Finset.univ) M.d c σ
            (fun _ _ => PUnit.unit) P (edgeLabels L v.1) (triangleStates L v.2) := by
  set K := r.T.complex.toPreAbstractSimplicialComplex.map f
  have hK : ∀ t, t ∈ K.faces ↔ t.Nonempty ∧ t.image ν ∈ r.faces := mem_map_faces_iff hν hfν
  have hE : IsOrdEmbedding f r.T.complex.toPreAbstractSimplicialComplex K :=
    ⟨hf.injective, fun _ _ hxy _ => hf hxy, fun s hs => mem_faces_map.2 ⟨s, hs, rfl⟩⟩
  have hee : Injective (ν ∘ e) := hν.comp he.injective
  -- the vertices
  have hcard : r.T.numVertices =
      (Finset.univ.filter fun a => {a} ∈ K₁.faces).card + if P.card = 4 then 1 else 0 := by
    have h1 : (Finset.univ.filter fun a => {a} ∈ K.faces) = Finset.univ.image f := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hK,
        Finset.singleton_nonempty, Finset.image_singleton, singleton_mem_faces_iff]
      exact exists_congr fun i => by rw [← hfν, hν.eq_iff]
    have h2 : (Finset.univ.filter fun a => {a} ∈ K₁.faces) =
        (Finset.univ.image f).filter fun a => ¬Pᶜ.image e ⊆ {a} := by
      ext a
      simp only [← h1, Finset.mem_filter, Finset.mem_univ, true_and, hK₁, hK, and_assoc]
    rw [h2]
    refine ((Fintype.card_fin _).symm.trans ((Finset.card_image_of_injective _ hf.injective).symm.trans
      (Finset.card_filter_add_card_filter_not (s := Finset.univ.image f)
        (fun a => ¬Pᶜ.image e ⊆ {a})).symm)).trans ?_
    refine congrArg _ ?_
    simp only [not_not]
    have hc : P.card + Pᶜ.card = 5 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hc' : 0 < Pᶜ.card := hP'.card_pos
    split_ifs with h4
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show Pᶜ.card = 1 by omega)
      refine Finset.card_eq_one.2 ⟨e b, ?_⟩
      ext a
      simp only [Finset.mem_filter, hb, Finset.image_singleton, Finset.singleton_subset_iff,
        Finset.mem_singleton]
      refine ⟨fun ha => ha.2.symm, ?_⟩
      rintro rfl
      refine ⟨?_, rfl⟩
      rw [← h1]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hK _).2 ⟨Finset.singleton_nonempty _, ?_⟩⟩
      have := (hmem {b}).2 fun hsub => by
        obtain ⟨a, ha⟩ := hP
        exact Finset.mem_compl.1 (hb ▸ hsub ha : a ∈ Pᶜ) ha
      simpa using this
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ hs => h4 ?_)
      have := Finset.card_le_card hs
      rw [Finset.card_image_of_injective _ he.injective, Finset.card_singleton] at this
      omega
  have hO : ∀ a ∈ P, e ∘ a.succAbove ∈
      {g : Fin 4 → Fin N | push r.name (signedTuples r.T ε) (ν ∘ g) = -1} ↔
        xor σ (decide (Even (a : ℕ))) = true := by
    intro a ha
    have hm : (Finset.univ.image a.succAbove).image (ν ∘ e) ∈ r.faces := (hmem _).2 fun hsub =>
      Fin.succAbove_ne a _ (Finset.mem_image.1 (hsub ha)).choose_spec.2
    obtain ⟨u, hu, hue⟩ := hm
    have hue' : u.image r.name = (Finset.univ.image a.succAbove).image (ν ∘ e) := hue
    have hu4 : u.card = 4 := by
      have := congrArg Finset.card hue'
      rwa [Finset.card_image_of_injective _ r.name.injective, Finset.card_image_of_injective _ hee,
        Finset.card_image_of_injective _ Fin.succAbove_right_injective, Finset.card_univ,
        Fintype.card_fin] at this
    let s : r.T.Simplex 3 := ⟨u, hu.resolve_left fun h0 => by simp [h0] at hu4, hu4⟩
    have hv : f ∘ s.vertex = e ∘ a.succAbove := by
      refine ((hf.comp s.vertex.strictMono).range_inj (he.comp (Fin.strictMono_succAbove a))).1 ?_
      rw [Set.range_comp, Set.range_comp e, ← hν.image_injective.eq_iff,
        Set.image_image, Set.image_image]
      simp only [hfν]
      have hr : Set.range s.vertex = ↑u := Finset.range_orderEmbOfFin u hu4
      rw [hr, ← Finset.coe_image, hue', Finset.image_image, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, ← Set.range_comp]
      rfl
    have hv' : r.name ∘ s.vertex = (ν ∘ e) ∘ a.succAbove := by
      rw [comp_assoc, ← hv]
      funext i
      exact (hfν _).symm
    rw [← hσ s a hv', Set.mem_ofPred_eq, ← comp_assoc, ← hv',
      show push r.name (signedTuples r.T ε) (r.name ∘ s.vertex) = (ε s : ℤ) by
        simpa using push_signedTuples_vertex_comp (φ := r.name) (ε := ε) s 1]
    rcases Int.units_eq_one_or (ε s) with e' | e' <;> simp [e']
  have key := positionalSum_eq_sum_sideSum (K := K) (K₁ := K₁) he hL
    (fun t => by rw [hK₁, hK, and_assoc])
    (fun t => by rw [hK, Finset.image_nonempty, Finset.image_image, hmem])
    (fun t ht hA => by
      have := hstar _ ((hK t).1 ht).2 (by
        rw [← Finset.image_image]; exact Finset.image_subset_image hA)
      rw [← Finset.image_image] at this
      exact (Finset.image_subset_image_iff hν).1 this)
    (σ := σ) hO
    (O₁ := {g | ψ (ν ∘ g) = -1}) (fun τ => by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hψ])
    M.gp M.gn M.d hin c fun _ _ => PUnit.unit
  rw [middleSum, ← positionalSum_eq_of_forall_exists_image hE (fun t ht => mem_faces_map.1 ht)
    (P' := {g : Fin 4 → Fin N | push r.name (signedTuples r.T ε) (ν ∘ g) = -1})
    (de' := fun _ _ => M.d) (wt' := wN) (fun τ => ?_) (fun _ => rfl) hwN, ← key]
  · rw [congrArg (c⁻¹ ^ ·) hcard, pow_add, pow_ite, pow_one, pow_zero]
    ring
  · rw [toFun_mem_signedOrderings_iff_push, Set.mem_ofPred_eq, ← comp_assoc,
      show ν ∘ f = ⇑r.name from funext hfν]

/-- The middle of a triangle through a set of names is off a set that the open star avoids. -/
theorem point_notMem_of_subset {r : NamedTriangulation W ℕ} {B : Set W} {S : Finset ℕ}
    (hS : ∀ z, (∀ a ∈ S, r.coord z a ≠ 0) → r.T.toHomeomorph z ∉ B)
    {a b z : Fin r.T.numVertices} (hm : ({a, b, z} : Finset _) ∈ r.T.complex.faces)
    (hsub : S ⊆ {r.name a, r.name b, r.name z}) :
    r.T.toHomeomorph ⟨stdSimplex.map ![a, b, z] stdSimplex.barycenter,
      r.T.complex.map_mem_realization _ hm (fun j => by fin_cases j <;> simp) _⟩ ∉ B := by
  refine hS _ fun v hv => ne_of_gt ?_
  rw [coord_map]
  refine Finset.sum_pos (fun i _ => ?_) ?_
  · show (0 : ℝ) < (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).val i
    simp [stdSimplex.barycenter_apply]
  · have := hsub hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]

omit [Fintype I₀] [Fintype J] [Nonempty J] [Nonempty I₀] in
/-- The triangles inside a side weigh one. -/
theorem eq_one_of_mem_sideTriangles {B : Set W} (hw : ∀ x ∉ B, ∀ i, w x i = 1)
    {r : NamedTriangulation W ℕ} {N : ℕ} {ν : Fin N → ℕ} (hν : Injective ν)
    {g : Fin r.T.numVertices → Fin N} (hg : StrictMono g) (hgν : ∀ i, ν (g i) = r.name i)
    {e : Fin 5 → Fin N} (he : StrictMono e) {R : Finset (Fin 5)}
    (hR : ∀ s : Finset (Fin 5), s.image (ν ∘ e) ∈ r.faces ↔ ¬R ⊆ s)
    (hrbd : ∀ z, (∀ a ∈ Rᶜ.image (ν ∘ e), r.coord z a ≠ 0) → r.T.toHomeomorph z ∉ B)
    {wN : Fin N → Fin N → Fin N → I₀ → k}
    (hwr : ∀ τ : r.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      wN (g τ.1.1) (g τ.1.2.1) (g τ.1.2.2) = middleWeight r.T w τ.1.1 τ.1.2.1 τ.1.2.2)
    {x : Fin 5 × Fin 5} (hx : x ∈ sideTriangles R) (i : I₀) :
    wN (e (triangleVertex x 0)) (e (triangleVertex x 1)) (e (triangleVertex x 2)) i = 1 := by
  obtain ⟨-, hlt, hx1, hx2⟩ := Finset.mem_filter.1 hx
  set t : Finset (Fin 5) := {triangleVertex x 0, triangleVertex x 1, triangleVertex x 2} with ht
  have hm : t.image (ν ∘ e) ∈ r.faces :=
    (hR t).2 fun h => ((exists_triangleVertex_iff x hlt _).1 (h hx1)).1 rfl
  obtain ⟨u, hu, hue⟩ := hm
  have hue' : u.image r.name = t.image (ν ∘ e) := hue
  have hu0 : u ∈ r.T.complex.faces := hu.resolve_left fun h0 => by
    rw [h0, Finset.image_empty] at hue'
    exact ((Finset.insert_nonempty _ _).image _).ne_empty hue'.symm
  obtain ⟨h0, h1⟩ := triangleVertex_strictMono x hlt
  have hex : ∀ l : Fin 3, ∃ a ∈ u, g a = e (triangleVertex x l) := fun l => by
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 (hue'.symm ▸ Finset.mem_image_of_mem (ν ∘ e)
      (by fin_cases l <;> simp [ht] : triangleVertex x l ∈ t) : _ ∈ u.image r.name)
    exact ⟨a, ha, hν ((hgν a).trans hae)⟩
  choose a ha hae using hex
  have hf3 : ({a 0, a 1, a 2} : Finset _) ∈ r.T.complex.faces :=
    mem_faces_of_subset hu0 (by simp [Finset.insert_subset_iff, ha]) ⟨a 0, by simp⟩
  have hlt0 : a 0 < a 1 := hg.lt_iff_lt.1 (by rw [hae, hae]; exact he h0)
  have hlt1 : a 1 < a 2 := hg.lt_iff_lt.1 (by rw [hae, hae]; exact he h1)
  have := congrFun (hwr ⟨(a 0, a 1, a 2), hlt0, hlt1, hf3⟩) i
  rw [hae, hae, hae] at this
  rw [this, middleWeight, dif_pos hf3]
  refine hw _ (point_notMem_of_subset hrbd hf3 fun y hy => ?_) i
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  have hb3 := (exists_triangleVertex_iff x hlt b).2
    ⟨fun h => Finset.mem_compl.1 hb (h ▸ hx1), fun h => Finset.mem_compl.1 hb (h ▸ hx2)⟩
  simp only [← hgν, hae, Finset.mem_insert, Finset.mem_singleton, comp_apply] at hb3 ⊢
  rcases hb3 with rfl | rfl | rfl <;> simp

variable [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
  [IsManifold (𝓡∂ 3) ∞ W] {o : Manifold.Orientation (𝓡∂ 3) W}

/-- **A move inside keeps the sum.** -/
theorem middleSum_move {A Q : Finset ℕ}
    (hid : ∀ P : Finset (Fin 5), P.Nonempty → Pᶜ.Nonempty →
      IsPatternIdentity M.gp M.gn (fun _ : PUnit.{1} => Finset.univ) (fun _ _ _ => Finset.univ)
        M.d c P)
    (hw : ∀ x ∉ (𝓡∂ 3).boundary W, ∀ i, w x i = 1) (hex : p.IsExchangeOf q A Q)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A Q)
    (hbd : ∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ (𝓡∂ 3).boundary W)
    {ε : p.T.Simplex 3 → ℤˣ} {η : q.T.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε))
    (hη : Manifold.IsFundamentalCycle o (q.T.signedChain η))
    (hag : DefectTQFT.Away.Agree A Q (push p.name (signedTuples p.T ε))
      (push q.name (signedTuples q.T η)))
    (hp : Fin p.T.numVertices → Fin p.T.numVertices → PUnit.{1})
    (hq : Fin q.T.numVertices → Fin q.T.numVertices → PUnit.{1}) :
    middleSum M c w q.T η hq = middleSum M c w p.T ε hp := by
  have hK := p.isFiniteComplex_faces
  have hex' := hex.exchange
  have hqfaces := hex.faces_eq
  -- one numbering for the vertices of both
  obtain ⟨x₀, hx₀, huniq⟩ : ∃ x₀, (∀ i, p.name i ≠ x₀) ∧
      ∀ j, (∀ i, p.name i ≠ q.name j) → q.name j = x₀ := by
    by_cases hnew : ∃ j, ∀ i, p.name i ≠ q.name j
    · obtain ⟨j, hj⟩ := hnew
      refine ⟨q.name j, hj, fun j' hj' => ?_⟩
      have h1 := hex.eq_singleton_of_new ⟨j, rfl⟩ fun ⟨i, hi⟩ => hj i hi
      have h2 := hex.eq_singleton_of_new ⟨j', rfl⟩ fun ⟨i, hi⟩ => hj' i hi
      exact Finset.singleton_injective (h2.symm.trans h1)
    · obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (Finset.univ.map p.name)
      exact ⟨x₀, fun i hi => hx₀ (Finset.mem_map.2 ⟨i, Finset.mem_univ _, hi⟩),
        fun j hj => absurd ⟨j, hj⟩ hnew⟩
  let ν : Fin (p.T.numVertices + 1) → ℕ := Fin.lastCases x₀ p.name
  have hνp : ∀ i, ν (Fin.castSucc i) = p.name i := fun i => Fin.lastCases_castSucc ..
  have hνlast : ν (Fin.last _) = x₀ := Fin.lastCases_last ..
  have hν : Injective ν := by
    intro a b hab
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [hνp, hνlast] at hab
    exacts [rfl, absurd hab.symm (hx₀ _), absurd hab (hx₀ _), congrArg _ (p.name.injective hab)]
  have hexq : ∀ j, ∃ a, ν a = q.name j := fun j => by
    by_cases hj : ∃ i, p.name i = q.name j
    · obtain ⟨i, hi⟩ := hj
      exact ⟨Fin.castSucc i, (hνp i).trans hi⟩
    · exact ⟨Fin.last _, hνlast.trans (huniq j fun i hi => hj ⟨i, hi⟩).symm⟩
  choose f hfν using hexq
  have hf : StrictMono f := fun j j' hjj => by
    refine lt_of_not_ge fun hle => ?_
    rcases hle.eq_or_lt with heq | hlt
    · exact hjj.ne' (q.name.injective (by rw [← hfν, ← hfν, heq]))
    obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (hlt.trans_le (Fin.le_last _)))
    have hi'q : p.name i' = q.name j' := by rw [← hfν, ← hi', hνp]
    rcases Fin.eq_castSucc_or_eq_last (f j) with ⟨i, hi⟩ | hi
    · refine lt_asymm hjj (hex.lt_of_lt i' i j' j hi'q (by rw [← hfν, hi, hνp]) ?_)
      rw [← Fin.castSucc_lt_castSucc_iff, hi', ← hi]
      exact hlt
    · exact lt_asymm hjj (hex.lt_of_new i' j' j hi'q fun l hl => hx₀ l (by
        rw [hl, ← hfν, hi, hνlast]))
  -- the five vertices
  have hQq : Q ∈ q.faces := hqfaces.symm ▸ ⟨fun h => by
      obtain ⟨a, ha⟩ := hex'.nonempty_left
      exact Finset.disjoint_left.1 hex'.disjoint ha (h ha),
    Or.inr (by rw [Finset.sdiff_self, Finset.union_empty]; exact hex'.mem)⟩
  set U := Finset.univ.filter fun a => ν a ∈ A ∪ Q with hUdef
  have hU : U.image ν = A ∪ Q := by
    ext x
    simp only [hUdef, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ?_⟩
    suffices ∃ a, ν a = x by
      obtain ⟨a, rfl⟩ := this
      exact ⟨a, hx, rfl⟩
    rcases Finset.mem_union.1 hx with hxA | hxQ
    · obtain ⟨i, rfl⟩ := singleton_mem_faces_iff.1
        (hK.mem_of_subset hex'.mem (Finset.singleton_subset_iff.2 hxA))
      exact ⟨_, hνp i⟩
    · obtain ⟨j, rfl⟩ := singleton_mem_faces_iff.1
        (q.isFiniteComplex_faces.mem_of_subset hQq (Finset.singleton_subset_iff.2 hxQ))
      exact ⟨_, hfν j⟩
  have hUc : U.card = 5 := by
    rw [← Finset.card_image_of_injective U hν, hU, Finset.card_union_of_disjoint hex'.disjoint,
      (hadm 4 rfl).1]
  set e := U.orderEmbOfFin hUc
  have he : StrictMono e := e.strictMono
  have hee : Injective (ν ∘ e) := hν.comp he.injective
  have huniv : Finset.univ.image (ν ∘ e) = A ∪ Q := by
    rw [← Finset.image_image, Finset.image_orderEmbOfFin_univ, hU]
  set P := Finset.univ.filter fun a => ν (e a) ∈ Q with hPdef
  have hPQ : P.image (ν ∘ e) = Q := by
    ext x
    simp only [hPdef, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, comp_apply]
    refine ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hx => ?_⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (huniv ▸ Finset.mem_union_right A hx :
      x ∈ Finset.univ.image (ν ∘ e))
    exact ⟨a, show ν (e a) ∈ Q by rw [show ν (e a) = x from ha]; exact hx, ha⟩
  have hPA : Pᶜ.image (ν ∘ e) = A := by
    rw [Finset.compl_eq_univ_sdiff, Finset.image_sdiff _ _ hee, huniv, hPQ,
      Finset.union_sdiff_cancel_right hex'.disjoint]
  have hP : P.Nonempty := Finset.image_nonempty.1 (hPQ.symm ▸ hex'.nonempty_right)
  have hP' : Pᶜ.Nonempty := Finset.image_nonempty.1 (hPA.symm ▸ hex'.nonempty_left)
  have hsub : ∀ s : Finset (Fin 5), s.image (ν ∘ e) ⊆ A ∪ Q := fun s =>
    huniv ▸ Finset.image_subset_image (Finset.subset_univ s)
  have hface_p : ∀ s : Finset (Fin 5), s.image (ν ∘ e) ∈ p.faces ↔ ¬P ⊆ s := fun s => by
    rw [← Finset.image_subset_image_iff hee, hPQ]
    refine ⟨fun hs => hex'.not_subset hK hs, fun hs => ?_⟩
    set t := s.image (ν ∘ e)
    have h1 : A ∪ t ∩ Q ∈ p.faces := hex'.union_mem (t ∩ Q)
      (hex'.disjoint.mono_right Finset.inter_subset_right)
      (fun h => hs (h.trans Finset.inter_subset_left)) (by
        rw [Finset.sdiff_eq_empty_iff_subset.2 Finset.inter_subset_right, Finset.union_empty]
        exact hex'.mem)
    refine hK.mem_of_subset h1 fun x hx => ?_
    rcases Finset.mem_union.1 (hsub s hx) with h | h
    exacts [Finset.mem_union_left _ h, Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, h⟩)]
  have hface_q : ∀ s : Finset (Fin 5), s.image (ν ∘ e) ∈ q.faces ↔ ¬Pᶜ ⊆ s := fun s => by
    rw [← Finset.image_subset_image_iff hee, hPA, hqfaces]
    refine ⟨fun hs => hs.1, fun hs => ⟨hs, Or.inr ?_⟩⟩
    rw [Finset.union_eq_left.2 fun x hx => ?_]
    · exact hex'.mem
    obtain ⟨hxt, hxQ⟩ := Finset.mem_sdiff.1 hx
    exact (Finset.mem_union.1 (hsub s hxt)).resolve_right hxQ
  have hexq : Pachner.IsAdmissible (some 4) q.faces Q A := fun d hd =>
    ⟨by rw [Nat.add_comm, (hadm d hd).1], fun x h1 h2 hm => (hadm d hd).2 x h2 h1
      ((hex'.union_mem_exchange_iff_of_disjoint hK h2 h1).1 (hqfaces ▸ hm))⟩
  have hcommon : ∀ t, (t ∈ p.faces ∧ ¬A ⊆ t) ↔ (t ∈ q.faces ∧ ¬Q ⊆ t) := fun t =>
    ⟨fun h => ⟨hqfaces ▸ ⟨h.2, Or.inl h.1⟩, hex'.not_subset hK h.1⟩,
      fun h => hex.mem_faces_of_not_subset h.1 h.2⟩
  -- the weights of both
  let ap : p.T.complex.toPreAbstractSimplicialComplex.OrdTriangle → _ := fun τ =>
    (Fin.castSucc τ.1.1, Fin.castSucc τ.1.2.1, Fin.castSucc τ.1.2.2)
  let aq : q.T.complex.toPreAbstractSimplicialComplex.OrdTriangle → _ := fun τ =>
    (f τ.1.1, f τ.1.2.1, f τ.1.2.2)
  have hap : Injective ap := fun τ τ' h => Subtype.ext
    ((Fin.castSucc_injective _).prodMap ((Fin.castSucc_injective _).prodMap
      (Fin.castSucc_injective _)) h)
  have haq : Injective aq := fun τ τ' h =>
    Subtype.ext (hf.injective.prodMap (hf.injective.prodMap hf.injective) h)
  let wN : Fin (p.T.numVertices + 1) → Fin (p.T.numVertices + 1) → Fin (p.T.numVertices + 1) →
      I₀ → k := fun x y z => extend ap (fun τ => middleWeight p.T w τ.1.1 τ.1.2.1 τ.1.2.2)
    (extend aq (fun τ => middleWeight q.T w τ.1.1 τ.1.2.1 τ.1.2.2) fun _ _ => 1) (x, y, z)
  have hwp : ∀ τ, wN (ap τ).1 (ap τ).2.1 (ap τ).2.2 =
      middleWeight p.T w τ.1.1 τ.1.2.1 τ.1.2.2 := fun τ => hap.extend_apply _ _ τ
  have hwq : ∀ τ, wN (aq τ).1 (aq τ).2.1 (aq τ).2.2 =
      middleWeight q.T w τ.1.1 τ.1.2.1 τ.1.2.2 := fun τ => by
    by_cases hτ : ∃ τ', ap τ' = aq τ
    · obtain ⟨τ', hτ'⟩ := hτ
      rw [← hτ', hwp]
      have h0 := congrArg (fun x => ν x.1) hτ'
      have h1 := congrArg (fun x => ν x.2.1) hτ'
      have h2 := congrArg (fun x => ν x.2.2) hτ'
      simp only [ap, aq, hνp, hfν] at h0 h1 h2
      exact middleWeight_eq hex.coincide w h0 h1 h2 τ'.2.2.2 τ.2.2.2
    · exact (extend_apply' _ _ (aq τ) hτ).trans (haq.extend_apply _ _ τ)
  -- the open stars avoid the boundary
  have hbdq : ∀ z, (∀ b ∈ Q, q.coord z b ≠ 0) → q.T.toHomeomorph z ∉ (𝓡∂ 3).boundary W := by
    intro z hz hzB
    obtain ⟨x, hx⟩ := p.T.toHomeomorph.surjective (q.T.toHomeomorph z)
    obtain ⟨u, hu, hiff, h0, hsum⟩ := (p.inFaces_coord x).exists_support hK
    have hAu : ¬A ⊆ u := fun hA => hbd x (fun a ha => (hiff a).1 (hA ha)) (hx.symm ▸ hzB)
    obtain ⟨z', hz'⟩ := q.exists_coord_eq (x := p.coord x)
      ⟨u, ((hcommon u).1 ⟨hu, hAu⟩).1, h0, fun v hv => not_not.1 (mt (hiff v).2 hv), hsum⟩
    obtain rfl : z' = z := q.T.toHomeomorph.injective
      ((hex.coincide x z' hz'.symm).symm.trans hx)
    exact hex'.not_subset hK hu fun b hb => (hiff b).2 (hz' ▸ hz b hb)
  -- the signs
  obtain ⟨σ, hσp, hσq⟩ := hex.exists_star_signs hadm hbd hε hη
    (v := ⟨ν ∘ e, hee⟩) (by rw [Finset.map_eq_image]; exact huniv.symm)
  -- the shared part
  let K₁ := offFace (p.T.complex.toPreAbstractSimplicialComplex.map Fin.castSucc) (Pᶜ.image e)
  have hK₁p : ∀ t, t ∈ K₁.faces ↔
      t.Nonempty ∧ t.image ν ∈ p.faces ∧ ¬Pᶜ.image e ⊆ t := fun t =>
    (and_congr_left fun _ => mem_map_faces_iff hν hνp t).trans and_assoc
  have himg : ∀ (R : Finset (Fin 5)) (t : Finset (Fin (p.T.numVertices + 1))),
      R.image e ⊆ t ↔ R.image (ν ∘ e) ⊆ t.image ν := fun R t => by
    rw [← Finset.image_image, Finset.image_subset_image_iff hν]
  have hK₁q : ∀ t, t ∈ K₁.faces ↔
      t.Nonempty ∧ t.image ν ∈ q.faces ∧ ¬Pᶜᶜ.image e ⊆ t := fun t => by
    rw [hK₁p, compl_compl, himg, himg, hPA, hPQ, hcommon]
  have hout : ∀ τ : K₁.OrdTetrahedron, push q.name (signedTuples q.T η) (ν ∘ τ.toFun) =
      push p.name (signedTuples p.T ε) (ν ∘ τ.toFun) := fun τ => by
    obtain ⟨-, hm, hA⟩ := (hK₁p _).1 τ.2.2.2.2
    have hA' : ¬A ⊆ τ.verts.image ν := by rw [← hPA, ← himg]; exact hA
    have hQ' : ¬Q ⊆ τ.verts.image ν := hex'.not_subset hK hm
    rw [← OrdTetrahedron.image_toFun, Finset.image_image] at hA' hQ'
    exact hag _ hA' hQ'
  rw [middleSum_eq_sum_sideSum M c w hν hf hfν hwq he hP' (by rwa [compl_compl])
      (L := sharedComplex P) (fun t => by rw [compl_compl]; exact and_congr_right' and_comm)
      (σ := !σ) hK₁q hface_q
      (fun t ht hA => by
        rw [compl_compl, hPQ] at hA
        rw [huniv, Finset.union_comm]
        exact DefectTQFT.Away.subset_union_of_mem_star q.isFiniteComplex_faces hexq ht hA)
      (fun x hx i => eq_one_of_mem_sideTriangles w hw hν hf hfν he hface_q
        (by rw [compl_compl, hPQ]; exact hbdq) hwq hx i)
      (fun s l hs => by
        rw [hσq s l hs]
        cases σ <;> simp [← Nat.not_even_iff_odd])
      (ψ := push p.name (signedTuples p.T ε)) hout hq,
    middleSum_eq_sum_sideSum M c w hν Fin.strictMono_castSucc hνp hwp he hP hP'
      (L := sharedComplex P) (fun _ => Iff.rfl) hK₁p hface_p
      (fun t ht hA => by
        rw [hPA] at hA
        rw [huniv]
        exact DefectTQFT.Away.subset_union_of_mem_star hK hadm ht hA)
      (fun x hx i => eq_one_of_mem_sideTriangles w hw hν Fin.strictMono_castSucc hνp he hface_p
        (by rw [hPA]; exact hbd) hwp hx i)
      (fun s l hs => hσp s l hs) (ψ := push p.name (signedTuples p.T ε)) (fun _ => rfl) hp]
  refine congrArg _ (finsum_congr fun v => congrArg _ ?_)
  exact (hid P hP hP' σ (fun _ _ => PUnit.unit) _ _ (fun _ _ _ _ _ => rfl)
    fun _ _ _ => Finset.mem_univ _).symm

/-- **Sums with weights at the middles are invariant under moves.** -/
theorem isMoveInvariant_middleSum
    (hid : ∀ P : Finset (Fin 5), P.Nonempty → Pᶜ.Nonempty →
      IsPatternIdentity M.gp M.gn (fun _ : PUnit.{1} => Finset.univ) (fun _ _ _ => Finset.univ)
        M.d c P)
    (hw : ∀ x ∉ (𝓡∂ 3).boundary W, ∀ i, w x i = 1) :
    IsMoveInvariant (d := 2) o (middleSum M c w) where
  congr _ _ _ _ _ _ hf hco hord _ _ hpush _ _ := middleSum_congr M c w hf hco hord hpush
  move _ _ _ _ _ _ _ _ hex hadm _ hbd hε hε' hag _ _ _ :=
    middleSum_move M c w hid hw hex hadm hbd hε hε' hag _ _
  homeo T e ε h he _ _ := by
    refine congrArg (c⁻¹ ^ T.numVertices * ·) ?_
    refine congrArg (fun wt => positionalSum M.gp M.gn ∅ (fun _ _ => M.d) wt
      T.complex.toPreAbstractSimplicialComplex (T.signedOrderings fun s => -ε s)) ?_
    funext x y z i
    unfold middleWeight
    split_ifs with hm
    · set X := T.toHomeomorph ⟨stdSimplex.map ![x, y, z] stdSimplex.barycenter,
        T.complex.map_mem_realization _ hm (fun j => by fin_cases j <;> simp) _⟩
      show w (e X) i = w X i
      by_cases hX : X ∈ (𝓡∂ 3).boundary W
      · rw [he X hX]
      · rw [hw X hX, hw (e X) fun heX => hX (e.injective (he _ heX) ▸ heX)]
    · rfl

end Names

end ShortProofs.TVInvariance
