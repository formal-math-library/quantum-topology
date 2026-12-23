/-
Classes of degree one on the links of a flat polyhedron, off the polyhedron.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.OneClasses
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereLinks
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.LinkClasses

/-!
# Links off the polyhedron

The centres beyond a face `r` of a flat polyhedron form a sphere in the derived subdivision; those
of faces off the polyhedron are its complement.  Round a triangle this is a circle, beyond an edge
it is joined, and round a vertex or an edge a closed function is exact when it is exact on the
circles of the triangles there.

## Main definitions and results

* `ShadowSignature.centresBeyond`, `ShadowSignature.offCentres`: the centres beyond a face, and
  those of faces off the polyhedron.
* `ShadowSignature.exists_generator_triangle`, `ShadowSignature.isJoinedOn_triangle`,
  `ShadowSignature.isJoinedOn_edge`.
* `ShadowSignature.isExactOn_off_edge`, `ShadowSignature.isExactOn_off_vertex`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus SimplicialCochain
open StandardSimplex (verts affineIndependent_verts)

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {X : Set E}

/-- The centres of the faces beyond `r`. -/
def centresBeyond (K : SimplicialComplex ℝ E) (c : Finset E → E) (r : Finset E) : Set E :=
  c '' {t | t ∈ K.faces ∧ r ⊂ t}

/-- The centres of the faces beyond `r` that are not in `X`. -/
def offCentres (K : SimplicialComplex ℝ E) (c : Finset E → E) (X : Set E) (r : Finset E) :
    Set E :=
  c '' {t | t ∈ K.faces ∧ r ⊂ t ∧ ¬↑t ⊆ X}

/-- The triangles of `X` beyond `r`, by their centres. -/
def trianglesBeyond (K : SimplicialComplex ℝ E) (c : Finset E → E) (X : Set E) (r : Finset E) :
    Set E :=
  c '' {t | t ∈ K.faces ∧ r ⊂ t ∧ ↑t ⊆ X ∧ t.card = 3}

omit [DecidableEq E] in
theorem offCentres_subset (r : Finset E) : offCentres K c X r ⊆ centresBeyond K c r :=
  image_mono fun _ h => ⟨h.1, h.2.1⟩

variable (hc : IsCentreMap K c)
include hc

/-- A face of the derived subdivision through centres of given faces is a chain of them. -/
theorem exists_chain_of_subset {S : Set (Finset E)} (hS : ∀ t ∈ S, t ∈ K.faces) {s : Finset E}
    (hs : s ∈ (derived K c hc).faces) (hsS : ↑s ⊆ c '' S) :
    ∃ C, IsFaceChain K C ∧ C.Nonempty ∧ ↑C ⊆ S ∧ C.image c = s := by
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hs
  refine ⟨C, hC, hne, fun t ht => ?_, rfl⟩
  obtain ⟨q, hq, he⟩ := hsS (Finset.mem_coe.2 (Finset.mem_image_of_mem c ht))
  exact hc.injOn (hS q hq) (hC.1 t ht) he ▸ hq

/-- The faces through centres beyond `r` are those of the upper link. -/
theorem mem_upperLink_iff {r s : Finset E} :
    s ∈ (upperLink K c hc r).faces ↔
      s ∈ (derived K c hc).faces ∧ ↑s ⊆ centresBeyond K c r := by
  rw [mem_upperLink]
  constructor
  · rintro ⟨C, hC, hne, hall, rfl⟩
    refine ⟨mem_derived.2 ⟨C, hC, hne, rfl⟩, ?_⟩
    rw [Finset.coe_image]
    exact image_mono fun t ht => ⟨hC.1 t ht, hall t ht⟩
  · rintro ⟨hs, hsS⟩
    obtain ⟨C, hC, hne, hCS, rfl⟩ :=
      exists_chain_of_subset hc (S := {t | t ∈ K.faces ∧ r ⊂ t}) (fun _ h => h.1) hs hsS
    exact ⟨C, hC, hne, fun t ht => (hCS ht).2, rfl⟩

theorem isClosedOn_upperLink {r : Finset E} {χ : E → E → ℝ}
    (h : IsClosedOn (derived K c hc) (centresBeyond K c r) χ) :
    IsClosedOn (upperLink K c hc r) univ χ := fun s hs _ =>
  h s ((mem_upperLink_iff hc).1 hs).1 ((mem_upperLink_iff hc).1 hs).2

theorem isExactOn_of_upperLink {r : Finset E} {χ : E → E → ℝ}
    (h : IsExactOn (upperLink K c hc r) univ χ) :
    IsExactOn (derived K c hc) (centresBeyond K c r) χ :=
  h.imp fun _ hP s hs hsV => hP s ((mem_upperLink_iff hc).2 ⟨hs, hsV⟩) (subset_univ _)

theorem isJoinedOn_of_upperLink {r : Finset E} (h : IsJoinedOn (upperLink K c hc r) univ) :
    IsJoinedOn (derived K c hc) (centresBeyond K c r) := fun P hP x hx hxV y hy hyV =>
  h P (fun s hs _ => hP s ((mem_upperLink_iff hc).1 hs).1 ((mem_upperLink_iff hc).1 hs).2)
    x ((mem_upperLink_iff hc).2 ⟨hx, by simpa using hxV⟩) (mem_univ _)
    y ((mem_upperLink_iff hc).2 ⟨hy, by simpa using hyV⟩) (mem_univ _)

/-- In a chain through a centre the other faces are comparable with its face. -/
theorem comparable_of_mem {S : Set (Finset E)} (hS : ∀ t ∈ S, t ∈ K.faces) {r s : Finset E}
    (hr : r ∈ K.faces) (hs : s ∈ (derived K c hc).faces) (hrs : c r ∈ s)
    (hrest : ↑(s.erase (c r)) ⊆ c '' S) {x : E} (hx : x ∈ s.erase (c r)) :
    ∃ t ∈ S, c t = x ∧ t ≠ r ∧ (t ⊆ r ∨ r ⊆ t) := by
  obtain ⟨t, ht, rfl⟩ := hrest (Finset.mem_coe.2 hx)
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hs
  obtain ⟨r', hr', he⟩ := Finset.mem_image.1 hrs
  obtain rfl := hc.injOn (hC.1 r' hr') hr he
  obtain ⟨t', ht', he'⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hx)
  obtain rfl := hc.injOn (hC.1 t' ht') (hS t ht) he'
  exact ⟨t', ht, rfl, fun e => Finset.ne_of_mem_erase hx (by rw [e]), hC.2 t' ht' r' hr'⟩

/-- Two centres of faces of one size share no face. -/
theorem eq_of_card_eq {k : ℕ} {s : Finset E} (hs : s ∈ (derived K c hc).faces) {x y : E}
    (hxs : x ∈ s) (hys : y ∈ s) (hx : ∃ t ∈ K.faces, c t = x ∧ t.card = k)
    (hy : ∃ t ∈ K.faces, c t = y ∧ t.card = k) : x = y := by
  obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hs
  obtain ⟨t, ht, rfl, htk⟩ := hx
  obtain ⟨u, hu, rfl, huk⟩ := hy
  obtain ⟨t', ht', e⟩ := Finset.mem_image.1 hxs
  obtain ⟨u', hu', e'⟩ := Finset.mem_image.1 hys
  obtain rfl := hc.injOn (hC.1 t' ht') ht e
  obtain rfl := hc.injOn (hC.1 u' hu') hu e'
  rcases hC.2 t' ht' u' hu' with h | h
  · rw [Finset.eq_of_subset_of_card_le h (by omega)]
  · rw [Finset.eq_of_subset_of_card_le h (by omega)]

variable (hK : K.faces.Finite) [FiniteDimensional ℝ E]
  (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X)
  (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
include hK

omit [FiniteDimensional ℝ E] in
/-- A preconnected upper link is joined. -/
theorem isJoinedOn_of_sphere {r : Finset E} {n : ℕ} {q : E → Fin (n + 2) → ℝ}
    (hq : IsPiecewiseAffineBijOn q (upperLink K c hc r).space (Metric.sphere 0 1)) :
    IsJoinedOn (derived K c hc) (centresBeyond K c r) := by
  obtain ⟨g, hg, -⟩ := exists_symm_space (finite_upperLink hK) hq
  refine isJoinedOn_of_upperLink hc (isJoinedOn_univ (finite_upperLink hK) ?_)
  rw [← hg.bijOn.image_eq]
  refine (isPreconnected_sphere ?_ 0 1).image g hg.isPiecewiseAffineOn.1
  rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
  exact_mod_cast (show 1 < n + 2 by omega)

/-- Beyond a face with a sphere of dimension at least two round it closed functions are exact. -/
theorem isExactOn_of_sphere {r : Finset E} {n : ℕ} {q : E → Fin (n + 3) → ℝ}
    (hq : IsPiecewiseAffineBijOn q (upperLink K c hc r).space (Metric.sphere 0 1))
    {χ : E → E → ℝ} (hχ : IsClosedOn (derived K c hc) (centresBeyond K c r) χ) :
    IsExactOn (derived K c hc) (centresBeyond K c r) χ := by
  obtain ⟨h, h', hhc, hhc', hm, hm', hi, hi'⟩ := exists_maps_properFaces (finite_upperLink hK) hq
  exact isExactOn_of_upperLink hc (isExactOn_univ_of_sphere (fun _ => Iff.rfl)
    (finite_upperLink hK) hhc hhc' hm hm' hi hi' (by rw [card_verts]; omega)
    (isClosedOn_upperLink hc hχ))

include hX hfull

/-- **The sphere round a vertex.** -/
theorem exists_sphere_vertex {v : E} (hv : {v} ∈ K.faces) (hvX : v ∈ X) :
    ∃ q : E → Fin 4 → ℝ,
      IsPiecewiseAffineBijOn q (upperLink K c hc {v}).space (Metric.sphere 0 1) := by
  obtain ⟨-, -, q, hq, -⟩ := exists_linkPair_flat hX hvX hK (M := restrict K X) (fun _ h => h.1)
    ⟨hv, by simpa using hvX⟩ (.of_forall fun _ => Iff.rfl)
    (.of_forall fun _ => by rw [space_restrict, hfull])
  obtain ⟨e, he⟩ := exists_bijOn_upperLink (c := c) (hc := hc) (s := {v}) hK
  exact ⟨q ∘ e, hq.comp he⟩

/-- **The circle round a triangle.** -/
theorem exists_sphere_triangle {r : Finset E} (hr : r ∈ K.faces) (hrX : ↑r ⊆ X)
    (hr3 : r.card = 3) :
    ∃ q : E → Fin 2 → ℝ,
      IsPiecewiseAffineBijOn q (upperLink K c hc r).space (Metric.sphere 0 1) := by
  obtain ⟨v, u, w, hvu, hvw, huw, rfl⟩ := Finset.card_eq_three.1 hr3
  have hv : ({v} : Finset E) ∈ K.faces :=
    K.down_closed hr (by simp) (Finset.singleton_nonempty v)
  obtain ⟨-, -, q, hq, -⟩ := exists_linkPair_flat hX (hrX (by simp : v ∈ ({v, u, w} : Finset E)))
    hK (M := restrict K X) (fun _ h => h.1) ⟨hv, by simpa using hrX (by simp : v ∈ ({v, u, w} :
      Finset E))⟩ (.of_forall fun _ => Iff.rfl)
    (.of_forall fun _ => by rw [space_restrict, hfull])
  obtain ⟨ψ₀, hψ₀, -⟩ := exists_symm_space (finite_link hK {v}) hq
  rw [← plSphere_eq_sphere 3] at hψ₀
  have hu : ({u} : Finset E) ∈ (K.link {v}).faces :=
    ⟨K.down_closed hr (by simp) (Finset.singleton_nonempty u), by simp [hvu],
      K.down_closed hr (by simp) (by simp)⟩
  obtain ⟨ψ₁, hψ₁⟩ := exists_link_sphere_of_plSphere (m := 2) (finite_link hK _) hψ₀ hu
  rw [← link_pair_eq hvu.symm] at hψ₁
  have hw : ({w} : Finset E) ∈ (K.link {v, u}).faces :=
    ⟨K.down_closed hr (by simp) (Finset.singleton_nonempty w), by simp [hvw.symm, huw.symm],
      K.down_closed hr (by simp) (by simp)⟩
  obtain ⟨ψ₂, hψ₂⟩ := exists_link_sphere_of_plSphere (m := 1) (finite_link hK _) hψ₁ hw
  have hll : (K.link {v, u}).link {w} = K.link {v, u, w} := by
    refine SimplicialComplex.ext (Set.ext fun t => ?_)
    show (t ∈ K.faces ∧ Disjoint {v, u} t ∧ {v, u} ∪ t ∈ K.faces) ∧ Disjoint {w} t ∧
      ({w} ∪ t ∈ K.faces ∧ Disjoint {v, u} ({w} ∪ t) ∧ {v, u} ∪ ({w} ∪ t) ∈ K.faces) ↔
      t ∈ K.faces ∧ Disjoint {v, u, w} t ∧ {v, u, w} ∪ t ∈ K.faces
    rw [show ({v, u} : Finset E) ∪ ({w} ∪ t) = {v, u, w} ∪ t by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto]
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.disjoint_union_right, Finset.disjoint_singleton_right, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ht, ⟨hv', hu'⟩, -⟩, hw', -, -, h⟩
      exact ⟨ht, ⟨hv', hu', hw'⟩, h⟩
    · rintro ⟨ht, ⟨hv', hu', hw'⟩, h⟩
      refine ⟨⟨ht, ⟨hv', hu'⟩, K.down_closed h (Finset.union_subset_union_left (by
        simp [Finset.insert_subset_iff])) ⟨v, by simp⟩⟩, hw',
        K.down_closed h (Finset.union_subset_union_left (by simp)) ⟨w, by simp⟩,
        ⟨?_, hv', hu'⟩, h⟩
      rintro (rfl | rfl)
      exacts [hvw rfl, huw rfl]
  rw [hll] at hψ₂
  obtain ⟨Q, hQ, hQs⟩ := exists_complex_plSphere 1
  obtain ⟨g, hg, -⟩ := exists_symm_space hQ (hQs.symm ▸ hψ₂)
  obtain ⟨e, he⟩ := exists_bijOn_upperLink (c := c) (hc := hc) (s := {v, u, w}) hK
  rw [hQs, plSphere_eq_sphere] at hg
  exact ⟨g ∘ e, hg.comp he⟩

/-- **The generator round a triangle.** -/
theorem exists_generator_triangle {r : Finset E} (hr : r ∈ K.faces) (hrX : ↑r ⊆ X)
    (hr3 : r.card = 3) :
    ∃ u : E → E → ℝ, IsClosedOn (derived K c hc) (centresBeyond K c r) u ∧
      ∀ χ, IsClosedOn (derived K c hc) (centresBeyond K c r) χ → ∃ m : ℝ,
        IsExactOn (derived K c hc) (centresBeyond K c r) fun x y => χ x y - m * u x y := by
  obtain ⟨q, hq⟩ := exists_sphere_triangle hc hK hX hfull hr hrX hr3
  obtain ⟨h, h', hhc, hhc', hm, hm', hi, hi'⟩ := exists_maps_properFaces (finite_upperLink hK) hq
  obtain ⟨u, hu, hgen⟩ := exists_generator_circle (fun _ => Iff.rfl) (finite_upperLink hK)
    hhc hhc' hm hm' hi hi' (card_verts _)
  refine ⟨u, fun s hs hsV => hu s ((mem_upperLink_iff hc).2 ⟨hs, hsV⟩) (subset_univ _),
    fun χ hχ => ?_⟩
  exact (hgen χ (isClosedOn_upperLink hc hχ)).imp fun m hm => isExactOn_of_upperLink hc hm

/-- **The circle round a triangle is joined.** -/
theorem isJoinedOn_triangle {r : Finset E} (hr : r ∈ K.faces) (hrX : ↑r ⊆ X)
    (hr3 : r.card = 3) : IsJoinedOn (derived K c hc) (centresBeyond K c r) := by
  obtain ⟨q, hq⟩ := exists_sphere_triangle hc hK hX hfull hr hrX hr3
  exact isJoinedOn_of_sphere hc hK (n := 0) hq

include h3

omit hc hK hX hfull [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Beyond a triangle of `X` all faces are off `X`. -/
theorem centresBeyond_triangle {r : Finset E} (hr3 : r.card = 3) :
    centresBeyond K c r = offCentres K c X r := by
  refine subset_antisymm (image_mono fun t ⟨ht, hrt⟩ => ⟨ht, hrt, fun htX => ?_⟩)
    (offCentres_subset r)
  have := h3 t ⟨ht, htX⟩
  have := Finset.card_lt_card hrt
  omega

omit hK hX hfull h3 [FiniteDimensional ℝ E] in
/-- Next to the centre of a triangle the centres off `X` or of other triangles lie beyond it. -/
theorem erase_subset_beyond {r σ : Finset E} {s : Finset E} (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X)
    (hs : s ∈ (derived K c hc).faces) (hσs : c σ ∈ s)
    (hrest : ↑(s.erase (c σ)) ⊆ offCentres K c X r) :
    ↑(s.erase (c σ)) ⊆ centresBeyond K c σ := fun x hx => by
  obtain ⟨t, ⟨ht, -, htX⟩, rfl, hne, hcomp⟩ := comparable_of_mem hc
    (S := {t | t ∈ K.faces ∧ r ⊂ t ∧ ¬(↑t : Set E) ⊆ X}) (fun _ h => h.1) hσ hs hσs hrest
      (Finset.mem_coe.1 hx)
  exact ⟨t, ⟨ht, (hcomp.resolve_left fun h => htX ((Finset.coe_subset.2 h).trans hσX)
    ).ssubset_of_ne hne.symm⟩, rfl⟩

omit hK hX hfull h3 [FiniteDimensional ℝ E] in
/-- A function closed off `X` round a face and exact round its triangles extends over them. -/
theorem exists_extend_triangles {r : Finset E} {χ : E → E → ℝ}
    (hχ : IsClosedOn (derived K c hc) (offCentres K c X r) χ)
    (htri : ∀ σ ∈ K.faces, r ⊂ σ → ↑σ ⊆ X → σ.card = 3 →
      IsExactOn (derived K c hc) (centresBeyond K c σ) χ) :
    ∃ χ', IsClosedOn (derived K c hc) (offCentres K c X r ∪ trianglesBeyond K c X r) χ' ∧
      ∀ x ∈ offCentres K c X r, ∀ y ∈ offCentres K c X r, χ' x y = χ x y := by
  refine hχ.exists_extend (fun x ⟨t, ⟨ht, _, htX, _⟩, e⟩ ⟨u, ⟨hu, _, huX⟩, e'⟩ =>
      huX (hc.injOn hu ht (e'.trans e.symm) ▸ htX))
    (fun s hs x hx y hy ⟨t, ⟨ht, _, _, ht3⟩, e⟩ ⟨u, ⟨hu, _, _, hu3⟩, e'⟩ =>
      eq_of_card_eq hc hs hx hy ⟨t, ht, e, ht3⟩ ⟨u, hu, e', hu3⟩) ?_
  rintro _ ⟨σ, ⟨hσ, hrσ, hσX, hσ3⟩, rfl⟩
  obtain ⟨P, hP⟩ := htri σ hσ hrσ hσX hσ3
  refine ⟨P, fun s hs hσs hrest x hx y hy => ?_⟩
  exact hP _ ((derived K c hc).down_closed hs (Finset.erase_subset _ _) ⟨x, hx⟩)
    (erase_subset_beyond hc hσ hσX hs hσs hrest) x hx y hy

/-- **Exactness beyond an edge.** -/
theorem isExactOn_off_edge {r : Finset E} (hr : r ∈ K.faces) (hrX : ↑r ⊆ X) (hr2 : r.card = 2)
    {χ : E → E → ℝ} (hχ : IsClosedOn (derived K c hc) (offCentres K c X r) χ)
    (htri : ∀ σ ∈ K.faces, r ⊂ σ → ↑σ ⊆ X → σ.card = 3 →
      IsExactOn (derived K c hc) (centresBeyond K c σ) χ) :
    IsExactOn (derived K c hc) (offCentres K c X r) χ := by
  obtain ⟨p₀, q₀, hpq, rfl⟩ := Finset.card_eq_two.1 hr2
  obtain ⟨⟨q, hq⟩, -⟩ := exists_upperLink_edge hX
    (hrX (by simp : p₀ ∈ ({p₀, q₀} : Finset E))) hK (M := restrict K X) (fun _ h => h.1)
    hpq.symm ⟨hr, hrX⟩ hc (isCentreMap_restrict hc) (.of_forall fun _ => Iff.rfl)
    (.of_forall fun _ => by rw [space_restrict, hfull])
  obtain ⟨χ', hχ', he⟩ := exists_extend_triangles hc hχ htri
  have hW : centresBeyond K c {p₀, q₀} ⊆
      offCentres K c X {p₀, q₀} ∪ trianglesBeyond K c X {p₀, q₀} := by
    rintro _ ⟨t, ⟨ht, hrt⟩, rfl⟩
    by_cases htX : ↑t ⊆ X
    · refine Or.inr ⟨t, ⟨ht, hrt, htX, le_antisymm (h3 t ⟨ht, htX⟩) ?_⟩, rfl⟩
      have := Finset.card_lt_card hrt
      omega
    · exact Or.inl ⟨t, ⟨ht, hrt, htX⟩, rfl⟩
  refine ((isExactOn_of_sphere hc hK (n := 0) hq fun s hs hsV => hχ' s hs (hsV.trans hW)).mono
    (offCentres_subset _)).congr fun s _ hsV x hx y hy => (he x (hsV hx) y (hsV hy)).symm

/-- **Exactness round a vertex.** -/
theorem isExactOn_off_vertex {v : E} (hv : {v} ∈ K.faces) (hvX : v ∈ X) {χ : E → E → ℝ}
    (hχ : IsClosedOn (derived K c hc) (offCentres K c X {v}) χ)
    (htri : ∀ σ ∈ K.faces, {v} ⊂ σ → ↑σ ⊆ X → σ.card = 3 →
      IsExactOn (derived K c hc) (centresBeyond K c σ) χ) :
    IsExactOn (derived K c hc) (offCentres K c X {v}) χ := by
  obtain ⟨χ₂, hχ₂, he₂⟩ := exists_extend_triangles hc hχ htri
  set V₂ := offCentres K c X {v} ∪ trianglesBeyond K c X {v}
  have hV₂ : ∀ x ∈ V₂, ∃ t ∈ K.faces, c t = x ∧ (↑t ⊆ X → t.card = 3) := by
    rintro _ (⟨t, ⟨ht, -, htX⟩, rfl⟩ | ⟨t, ⟨ht, -, -, ht3⟩, rfl⟩)
    · exact ⟨t, ht, rfl, fun h => absurd h htX⟩
    · exact ⟨t, ht, rfl, fun _ => ht3⟩
  obtain ⟨χ₁, hχ₁, he₁⟩ := hχ₂.exists_extend
    (P := c '' {t | t ∈ K.faces ∧ {v} ⊂ t ∧ ↑t ⊆ X ∧ t.card = 2})
    (fun x ⟨t, ⟨ht, _, htX, ht2⟩, e⟩ hx => by
      obtain ⟨u, hu, e', hu3⟩ := hV₂ x hx
      obtain rfl := hc.injOn hu ht (e'.trans e.symm)
      have := hu3 htX
      omega)
    (fun s hs x hx y hy ⟨t, ⟨ht, _, _, ht2⟩, e⟩ ⟨u, ⟨hu, _, _, hu2⟩, e'⟩ =>
      eq_of_card_eq hc hs hx hy ⟨t, ht, e, ht2⟩ ⟨u, hu, e', hu2⟩) (by
    rintro _ ⟨r, ⟨hr, hvr, hrX, hr2⟩, rfl⟩
    obtain ⟨p₀, q₀, hpq, rfl⟩ := Finset.card_eq_two.1 hr2
    obtain ⟨⟨q, hq⟩, -⟩ := exists_upperLink_edge hX
      (hrX (by simp : p₀ ∈ ({p₀, q₀} : Finset E))) hK (M := restrict K X) (fun _ h => h.1)
      hpq.symm ⟨hr, hrX⟩ hc (isCentreMap_restrict hc) (.of_forall fun _ => Iff.rfl)
      (.of_forall fun _ => by rw [space_restrict, hfull])
    have hW : centresBeyond K c {p₀, q₀} ⊆ V₂ := by
      rintro _ ⟨t, ⟨ht, hrt⟩, rfl⟩
      by_cases htX : ↑t ⊆ X
      · refine Or.inr ⟨t, ⟨ht, hvr.trans hrt, htX, le_antisymm (h3 t ⟨ht, htX⟩) ?_⟩, rfl⟩
        have := Finset.card_lt_card hrt
        omega
      · exact Or.inl ⟨t, ⟨ht, hvr.trans hrt, htX⟩, rfl⟩
    obtain ⟨P, hP⟩ := isExactOn_of_sphere hc hK (n := 0) hq
      fun s hs hsV => hχ₂ s hs (hsV.trans hW)
    refine ⟨P, fun s hs hes hrest x hx y hy => hP _
      ((derived K c hc).down_closed hs (Finset.erase_subset _ _) ⟨x, hx⟩) (fun z hz => ?_)
      x hx y hy⟩
    have hrest' : ↑(s.erase (c {p₀, q₀})) ⊆
        c '' {t | t ∈ K.faces ∧ (↑t ⊆ X → t.card = 3)} := fun w hw => by
      obtain ⟨t, ht, e, ht3⟩ := hV₂ w (hrest hw)
      exact ⟨t, ⟨ht, ht3⟩, e⟩
    obtain ⟨t, ⟨ht, ht3⟩, rfl, hne, hcomp⟩ := comparable_of_mem hc (fun _ h => h.1) hr hs hes
      hrest' (Finset.mem_coe.1 hz)
    refine ⟨t, ⟨ht, (hcomp.resolve_left fun h => ?_).ssubset_of_ne hne.symm⟩, rfl⟩
    have := ht3 ((Finset.coe_subset.2 h).trans hrX)
    have := Finset.card_le_card h
    omega)
  have hW : centresBeyond K c {v} ⊆
      V₂ ∪ c '' {t | t ∈ K.faces ∧ {v} ⊂ t ∧ ↑t ⊆ X ∧ t.card = 2} := by
    rintro _ ⟨t, ⟨ht, hvt⟩, rfl⟩
    by_cases htX : ↑t ⊆ X
    · have := h3 t ⟨ht, htX⟩
      have h1 := Finset.card_lt_card hvt
      rw [Finset.card_singleton] at h1
      obtain h | h : t.card = 3 ∨ t.card = 2 := by omega
      · exact Or.inl (Or.inr ⟨t, ⟨ht, hvt, htX, h⟩, rfl⟩)
      · exact Or.inr ⟨t, ⟨ht, hvt, htX, h⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨t, ⟨ht, hvt, htX⟩, rfl⟩)
  obtain ⟨q, hq⟩ := exists_sphere_vertex hc hK hX hfull hv hvX
  refine ((isExactOn_of_sphere hc hK (n := 1) hq fun s hs hsV => hχ₁ s hs (hsV.trans hW)).mono
    (offCentres_subset _)).congr fun s _ hsV x hx y hy => ?_
  rw [he₁ x (Or.inl (hsV hx)) y (Or.inl (hsV hy)), he₂ x (hsV hx) y (hsV hy)]

/-- **The complement beyond an edge is joined.** -/
theorem isJoinedOn_edge {r : Finset E} (hr : r ∈ K.faces) (hrX : ↑r ⊆ X) (hr2 : r.card = 2) :
    IsJoinedOn (derived K c hc) (offCentres K c X r) := by
  obtain ⟨p₀, q₀, hpq, rfl⟩ := Finset.card_eq_two.1 hr2
  obtain ⟨⟨q, hq⟩, -⟩ := exists_upperLink_edge hX
    (hrX (by simp : p₀ ∈ ({p₀, q₀} : Finset E))) hK (M := restrict K X) (fun _ h => h.1)
    hpq.symm ⟨hr, hrX⟩ hc (isCentreMap_restrict hc) (.of_forall fun _ => Iff.rfl)
    (.of_forall fun _ => by rw [space_restrict, hfull])
  refine isJoinedOn_of_links (isJoinedOn_of_sphere hc hK (n := 1) hq) (offCentres_subset _)
    (P := trianglesBeyond K c X {p₀, q₀}) ?_
    (fun s hs x hx y hy ⟨t, ⟨ht, _, _, ht3⟩, e⟩ ⟨u, ⟨hu, _, _, hu3⟩, e'⟩ =>
      eq_of_card_eq hc hs hx hy ⟨t, ht, e, ht3⟩ ⟨u, hu, e', hu3⟩) ?_
  · rintro _ ⟨t, ⟨ht, hrt⟩, rfl⟩
    by_cases htX : ↑t ⊆ X
    · refine Or.inr ⟨t, ⟨ht, hrt, htX, le_antisymm (h3 t ⟨ht, htX⟩) ?_⟩, rfl⟩
      have := Finset.card_lt_card hrt
      omega
    · exact Or.inl ⟨t, ⟨ht, hrt, htX⟩, rfl⟩
  · rintro F hF _ ⟨σ, ⟨hσ, hrσ, hσX, hσ3⟩, rfl⟩
    have hsub : centresBeyond K c σ ⊆ offCentres K c X {p₀, q₀} := by
      rw [centresBeyond_triangle h3 hσ3]
      exact image_mono fun t ⟨ht, hσt, htX⟩ => ⟨ht, hrσ.trans hσt, htX⟩
    by_cases hne : ∃ x ∈ centresBeyond K c σ, x ∈ (derived K c hc).vertices
    · obtain ⟨x₀, hx₀, hx₀v⟩ := hne
      refine ⟨F x₀, fun s hs hσs hrest x hx => ?_⟩
      have hbey := erase_subset_beyond hc hσ hσX hs hσs hrest
      exact isJoinedOn_triangle hc hK hX hfull hσ hσX hσ3 F
        (fun s hs hsV => hF s hs (hsV.trans hsub)) x
        ((derived K c hc).down_closed hs (by simpa using Finset.mem_of_mem_erase hx)
          (Finset.singleton_nonempty x)) (hbey hx) x₀ hx₀v hx₀
    · refine ⟨0, fun s hs hσs hrest x hx => absurd ⟨x, erase_subset_beyond hc hσ hσX
        hs hσs hrest hx, ?_⟩ hne⟩
      exact (derived K c hc).down_closed hs (by simpa using Finset.mem_of_mem_erase hx)
        (Finset.singleton_nonempty x)

end ShadowSignature
