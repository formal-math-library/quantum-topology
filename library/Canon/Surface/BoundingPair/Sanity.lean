/-
Tests for bounding pairs.
-/
import Canon.Surface.BoundingPair
import Canon.Surface.Torelli.Sanity
import Canon.Surface.Intersection.Sanity
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Surface.IntersectionTorus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for `Surface.IsBoundingPair`

* A bounding pair of genus one with two sides whose curves are not isotopic is a bounding pair; a
  closed surface of genus three has one.
* Non-examples, each failing one clause: two parallel circles of the torus (isotopic); two
  circles in the product of a circle and a punctured plane (the union does not separate); two
  curves of the torus that cross twice (not disjoint); two curves with three sides; a small
  circle and a meridian (the circle separates); a circle with a further point (not a curve).
-/

namespace Surface.BoundingPairSanity

open Set Topology
open scoped Real

variable {X : Type*} [TopologicalSpace X] {a b : Set X}

/-- The order of the two curves does not matter. -/
theorem isBoundingPair_comm : IsBoundingPair a b ↔ IsBoundingPair b a := by
  suffices ∀ a b : Set X, IsBoundingPair a b → IsBoundingPair b a from ⟨this a b, this b a⟩
  rintro a b ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h2, h1, h3.symm, h5, h4, by rwa [union_comm], fun h => h7 h.symm⟩

/-- No curve forms a bounding pair with itself. -/
theorem not_isBoundingPair_self (a : Set X) : ¬ IsBoundingPair a a := fun h =>
  h.2.2.2.2.2.2 (IntersectionSanity.isotopicWithCompactSupport_refl a)

/-- A set made of finitely many disjoint connected pieces, each open, has as many components as
pieces. -/
theorem card_connectedComponents {Z Y : Type*} [TopologicalSpace Z] [Finite Y] {A : Set Z}
    {F : Y → Set Z} (ho : ∀ i, IsOpen (F i)) (hne : ∀ i, (F i).Nonempty)
    (hpre : ∀ i, IsPreconnected (F i)) (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hA : A = ⋃ i, F i) : Nat.card (ConnectedComponents ↥A) = Nat.card Y := by
  subst hA
  let c : ↥(⋃ i, F i) → Y := fun x => (Set.mem_iUnion.1 x.2).choose
  have hc : ∀ x, (x : Z) ∈ F (c x) := fun x => (Set.mem_iUnion.1 x.2).choose_spec
  have huniq : ∀ (x : ↥(⋃ i, F i)) i, (x : Z) ∈ F i → c x = i := fun x i hi =>
    by_contra fun h => Set.disjoint_left.1 (hd _ _ h) (hc x) hi
  let _ : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  have hcont : Continuous c := continuous_discrete_rng.2 fun i => by
    convert (ho i).preimage continuous_subtype_val using 1
    ext x
    exact ⟨fun h => h ▸ hc x, huniq x i⟩
  refine Nat.card_congr (Equiv.ofBijective hcont.connectedComponentsLift ⟨?_, fun i => ?_⟩)
  · intro p q h
    induction p using Quotient.inductionOn' with | h x => ?_
    induction q using Quotient.inductionOn' with | h y => ?_
    have hxy : c x = c y := h
    have hF : IsPreconnected (Subtype.val ⁻¹' F (c y) : Set ↥(⋃ i, F i)) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_val,
        Set.inter_eq_right.2 (Set.subset_iUnion F (c y))]
      exact hpre _
    exact ConnectedComponents.coe_eq_coe'.2
      (hF.subset_connectedComponent (hc y) (show (x : Z) ∈ F (c y) from hxy ▸ hc x))
  · obtain ⟨z, hz⟩ := hne i
    exact ⟨ConnectedComponents.mk ⟨z, Set.mem_iUnion.2 ⟨i, hz⟩⟩, huniq _ i hz⟩

/-- A set with two components is not preconnected. -/
theorem not_isPreconnected_of_card_eq_two {A : Set X}
    (h : Nat.card (ConnectedComponents ↥A) = 2) : ¬ IsPreconnected A := fun hpre => by
  have : PreconnectedSpace ↥A := isPreconnected_iff_preconnectedSpace.1 hpre
  rw [Nat.card_eq_two_iff] at h
  obtain ⟨x, y, hxy, -⟩ := h
  exact hxy (Subsingleton.elim x y)

/-- A bounding pair of genus one with curves that are not isotopic and with two sides is a
bounding pair. -/
theorem isBoundingPair_of_isGenusOneBoundingPair
    (h : IsGenusOneBoundingPair ∅ a b) (h' : ¬ IsotopicWithCompactSupport a b)
    (h'' : Nat.card (ConnectedComponents ↥(a ∪ b)ᶜ) = 2) : IsBoundingPair a b :=
  ⟨h.1, h.2.1, h.2.2.1, by simpa using h.2.2.2.2.2.1, by simpa using h.2.2.2.2.2.2.1, h'', h'⟩

open GenusThreePair in
/-- The surface outside the two circles has two sides. -/
theorem card_sides_genusThree :
    Nat.card (ConnectedComponents ↥(seam 1 ∪ seam (-1))ᶜ) = 2 := by
  have hA : IsConnected (scaled '' {q : standard 1 | 1 / 36 < TorusTunnel.axisDist q}) :=
    TorusTunnel.isConnected_torusPart_open.image _ continuous_scaled.continuousOn
  have hsub : scaled '' {q : standard 1 | 1 / 36 < TorusTunnel.axisDist q} ⊆ carrier := by
    rintro _ ⟨q, hq, rfl⟩
    change _ ^ 2 = height (planePoint _ _)
    simp only [scaled, point₃_zero, point₃_one, point₃_two]
    rw [height_eq, planePoint_zero, planePoint_one, mul_pow,
      Real.sq_sqrt (inner'_pos (w := planePoint _ _) (le_of_lt hq)).le,
      TorusTunnel.mem_standard_one.1 q.2]
  have hout : IsConnected {x : ↥carrier | 1 / 36 < axis x} := by
    have e : {x : ↥carrier | 1 / 36 < axis x} =
        Subtype.val ⁻¹' (scaled '' {q : standard 1 | 1 / 36 < TorusTunnel.axisDist q}) := by
      ext x
      constructor
      · intro hx
        have hin : 0 < inner' (doubleBase x) := inner'_pos (le_of_lt hx)
        have hs0 := Real.sqrt_pos.2 hin
        have hq : point₃ ((x : EuclideanSpace ℝ (Fin 3)) 0) ((x : EuclideanSpace ℝ (Fin 3)) 1)
            ((x : EuclideanSpace ℝ (Fin 3)) 2 / √(inner' (doubleBase x))) ∈ standard 1 := by
          rw [TorusTunnel.mem_standard_one]
          simp only [point₃_zero, point₃_one, point₃_two]
          rw [div_pow, sq_two, Real.sq_sqrt hin.le, height_eq, mul_div_assoc, div_self hin.ne',
            mul_one]
          rfl
        refine ⟨⟨_, hq⟩, hx, Eq.trans ?_ (point₃_eta _)⟩
        simp only [scaled, point₃_zero, point₃_one, point₃_two]
        congr 1
        exact div_mul_cancel₀ _ hs0.ne'
      · rintro ⟨q, hq, hqx⟩
        show 1 / 36 < TorusTunnel.axisDist (x : EuclideanSpace ℝ (Fin 3))
        rw [← hqx]
        exact hq
    rw [e]
    exact TorusTunnel.isConnected_preimage_val hsub hA
  have hin' : IsConnected {x : ↥carrier | axis x < 1 / 36} := by
    convert hout.image inversion inversion.continuous.continuousOn using 1
    ext x
    have hkey : axis x < 1 / 36 ↔ 1 / 36 < axis (invert x) := by
      have hd := axis_pos x
      rw [axis_invert, lt_div_iff₀ (show (0 : ℝ) < 1296 * axis x by positivity)]
      constructor <;> intro h <;> linarith
    constructor
    · exact fun hx => ⟨invert x, hkey.1 hx, invert_invert x⟩
    · rintro ⟨y, hy, rfl⟩
      refine hkey.2 ?_
      show 1 / 36 < axis (invert (invert y))
      rwa [invert_invert]
  refine (card_connectedComponents (Y := Bool)
    (F := fun v => if v then {x : ↥carrier | 1 / 36 < axis x} else {x | axis x < 1 / 36})
    (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v w hvw => ?_) ?_).trans (by simp)
  · cases v
    exacts [isOpen_lt continuous_axis continuous_const, isOpen_lt continuous_const continuous_axis]
  · cases v
    exacts [hin'.nonempty, hout.nonempty]
  · cases v
    exacts [hin'.isPreconnected, hout.isPreconnected]
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    cases v <;> cases w <;> simp at hvw hx hx' <;> linarith
  · ext x
    simp only [Set.mem_compl_iff, mem_seams_iff, Set.mem_iUnion, Bool.exists_bool]
    simp [lt_or_lt_iff_ne]

/-- **The standard example.**  A closed surface of genus three has a bounding pair. -/
theorem exists_isBoundingPair_genusThree :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 3))) (a b : Set ↥X),
      IsOfType ↥X 3 0 0 ∧ IsBoundingPair a b := by
  have h1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  refine ⟨GenusThreePair.carrier, GenusThreePair.seam 1, GenusThreePair.seam (-1),
    GenusThreePair.isOfType_carrier,
    ⟨_, GenusThreePair.isEmbedding_seamMap 1 h1, GenusThreePair.range_seamMap 1 h1⟩,
    ⟨_, GenusThreePair.isEmbedding_seamMap (-1) h2, GenusThreePair.range_seamMap (-1) h2⟩,
    GenusThreePair.disjoint_seams, GenusThreePair.isConnected_compl_seam h1,
    GenusThreePair.isConnected_compl_seam h2, card_sides_genusThree, ?_⟩
  rintro ⟨h, hc, h0, -, himg⟩
  refine GenusThreePair.not_homotopic_seamMap
    (δ := ⟨h 1 ∘ GenusThreePair.seamMap 1 h1,
      (h 1).continuous.comp (GenusThreePair.seamMap 1 h1).continuous⟩) ?_
    ⟨⟨⟨fun p => h p.1 (GenusThreePair.seamMap 1 h1 p.2), hc.comp (continuous_fst.prodMk
      ((GenusThreePair.seamMap 1 h1).continuous.comp continuous_snd))⟩, fun z => ?_,
      fun z => rfl⟩⟩
  · rintro _ ⟨z, rfl⟩
    rw [← himg]
    exact Set.mem_image_of_mem _ (GenusThreePair.range_seamMap 1 h1 ▸ Set.mem_range_self z)
  · change h 0 (GenusThreePair.seamMap 1 h1 z) = _
    rw [h0]
    rfl

/-- A graph with two vertices and three edges between them, as a finite space: the points are the
two vertices and the three edges, and a set is open when it contains all edges at each of its
vertices. -/
inductive Theta : Type
  | vertex (v : Bool)
  | edge (i : Fin 3)

instance : TopologicalSpace Theta where
  IsOpen U := ∀ v, Theta.vertex v ∈ U → ∀ i, Theta.edge i ∈ U
  isOpen_univ := fun _ _ _ => trivial
  isOpen_inter _ _ hU hV := fun v hv i => ⟨hU v hv.1 i, hV v hv.2 i⟩
  isOpen_sUnion _ h := fun v ⟨U, hU, hv⟩ i => ⟨U, hU, h U hU v hv i⟩

/-- An edge is open. -/
theorem isOpen_edge (i : Fin 3) : IsOpen ({Theta.edge i} : Set Theta) := fun v hv => by simp at hv

/-- A vertex is closed. -/
theorem isClosed_vertex (v : Bool) : IsClosed ({Theta.vertex v} : Set Theta) :=
  ⟨fun w _ i => by simp⟩

/-- The points over a vertex of the product of the circle with the graph form a simple closed
curve. -/
theorem isSimpleClosedCurve_vertex (v : Bool) :
    IsSimpleClosedCurve {p : Circle × Theta | p.2 = Theta.vertex v} := by
  refine ⟨fun z => (z, Theta.vertex v), ?_, ?_⟩
  · exact Topology.IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst
      (by fun_prop)
  · ext ⟨z, w⟩
    simp [eq_comm]

/-- One vertex does not separate the product. -/
theorem isConnected_compl_vertex (v : Bool) :
    IsConnected {p : Circle × Theta | p.2 = Theta.vertex v}ᶜ := by
  have hw : IsConnected ({Theta.vertex v}ᶜ : Set Theta) := by
    refine ⟨⟨Theta.edge 0, by simp⟩, ?_⟩
    rintro U W hU hW hcov ⟨x, hx, hxU⟩ ⟨y, hy, hyW⟩
    have hnot : Theta.vertex (!v) ∈ ({Theta.vertex v}ᶜ : Set Theta) := by cases v <;> simp
    have hedge : ∀ {O : Set Theta} {x : Theta}, IsOpen O → x ∈ ({Theta.vertex v}ᶜ : Set Theta) →
        x ∈ O → ∃ i, Theta.edge i ∈ O := fun {O} {x} hO hx hxO => by
      cases x with
      | vertex u => exact ⟨0, hO u hxO 0⟩
      | edge i => exact ⟨i, hxO⟩
    rcases hcov hnot with h | h
    · obtain ⟨i, hi⟩ := hedge hW hy hyW
      exact ⟨Theta.edge i, by simp, hU _ h i, hi⟩
    · obtain ⟨i, hi⟩ := hedge hU hx hxU
      exact ⟨Theta.edge i, by simp, hi, hW _ h i⟩
  convert (isConnected_univ (α := Circle)).prod hw using 1
  ext p
  simp

/-- The three edges are the three components of the complement of the two vertices. -/
theorem card_three_sides :
    Nat.card (ConnectedComponents ↥({p : Circle × Theta | p.2 = Theta.vertex false} ∪
      {p | p.2 = Theta.vertex true})ᶜ) = 3 := by
  refine card_connectedComponents (Y := Fin 3) (F := fun i => {p : Circle × Theta | p.2 = Theta.edge i})
    (fun i => (isOpen_edge i).preimage continuous_snd)
    (fun i => ⟨(1, Theta.edge i), rfl⟩) (fun i => ?_) (fun i j h => ?_) ?_ |>.trans (by simp)
  · convert (isPreconnected_univ (α := Circle)).prod (isPreconnected_singleton (x := Theta.edge i))
      using 1
    ext p
    simp
  · refine Set.disjoint_left.2 fun p hp hp' => h ?_
    simpa [show p.2 = _ from hp] using hp'
  · ext ⟨z, w⟩
    cases w with
    | vertex u => cases u <;> simp
    | edge i => simp

/-- No isotopy moves one vertex onto the other: a vertex cannot be moved off the closed set of
the vertices, on which the two are separated. -/
theorem not_isotopic_vertices :
    ¬ IsotopicWithCompactSupport {p : Circle × Theta | p.2 = Theta.vertex false}
      {p | p.2 = Theta.vertex true} := by
  rintro ⟨h, hc, h0, -, himg⟩
  have hcl : ∀ (t : unitInterval), ∃ v, (h t (1, Theta.vertex false)).2 = Theta.vertex v := by
    intro t
    rcases hp : h t (1, Theta.vertex false) with ⟨z, w⟩
    cases w with
    | vertex u => exact ⟨u, rfl⟩
    | edge i =>
      exfalso
      have h1 : IsClosed ({((1 : Circle), Theta.vertex false)} : Set (Circle × Theta)) := by
        simpa [Set.singleton_prod_singleton] using
          (isClosed_singleton (x := (1 : Circle))).prod (isClosed_vertex false)
      have h2 := ((h t).isClosedMap _ h1)
      rw [Set.image_singleton, hp] at h2
      have h3 : IsClosed ({Theta.edge i} : Set Theta) := by
        convert h2.preimage (f := fun w : Theta => ((z : Circle), w)) (by fun_prop) using 1
        ext w
        simp
      have h4 := h3.isOpen_compl true (by simp) i
      exact h4 rfl
  let f : unitInterval → Theta := fun t => (h t (1, Theta.vertex false)).2
  have hf : Continuous f :=
    continuous_snd.comp (hc.comp (continuous_id.prodMk continuous_const))
  have h1 : f 1 = Theta.vertex true := by
    have : h 1 ((1 : Circle), Theta.vertex false) ∈ {p : Circle × Theta | p.2 = Theta.vertex true} :=
      himg ▸ Set.mem_image_of_mem _ rfl
    exact this
  obtain ⟨t, -, ha, hb⟩ := isPreconnected_univ (f ⁻¹' (insert (Theta.vertex false) (range Theta.edge)))
    (f ⁻¹' (insert (Theta.vertex true) (range Theta.edge)))
    ((show IsOpen (insert (Theta.vertex false) (range Theta.edge)) from
      fun v _ i => by simp).preimage hf)
    ((show IsOpen (insert (Theta.vertex true) (range Theta.edge)) from
      fun v _ i => by simp).preimage hf)
    (fun t _ => by
      obtain ⟨v, hv⟩ := hcl t
      cases v <;> simp [f, hv])
    ⟨0, trivial, by simp [f, h0]⟩ ⟨1, trivial, by simp [h1]⟩
  obtain ⟨v, hv⟩ := hcl t
  cases v <;> simp [f, hv] at ha hb

/-- **Exactly two sides.**  In the product of the circle with a graph of three edges between two
vertices, the two vertices give disjoint curves that are not isotopic; neither separates, together
they cut the space into three parts, so they are not a bounding pair. -/
theorem not_isBoundingPair_three_sides :
    IsSimpleClosedCurve {p : Circle × Theta | p.2 = Theta.vertex false} ∧
    IsSimpleClosedCurve {p : Circle × Theta | p.2 = Theta.vertex true} ∧
    Disjoint {p : Circle × Theta | p.2 = Theta.vertex false} {p | p.2 = Theta.vertex true} ∧
    IsConnected {p : Circle × Theta | p.2 = Theta.vertex false}ᶜ ∧
    IsConnected {p : Circle × Theta | p.2 = Theta.vertex true}ᶜ ∧
    Nat.card (ConnectedComponents ↥({p : Circle × Theta | p.2 = Theta.vertex false} ∪
      {p | p.2 = Theta.vertex true})ᶜ) = 3 ∧
    ¬ IsotopicWithCompactSupport {p : Circle × Theta | p.2 = Theta.vertex false}
      {p | p.2 = Theta.vertex true} ∧
    ¬ IsBoundingPair {p : Circle × Theta | p.2 = Theta.vertex false}
      {p | p.2 = Theta.vertex true} := by
  refine ⟨isSimpleClosedCurve_vertex false, isSimpleClosedCurve_vertex true, ?_,
    isConnected_compl_vertex false, isConnected_compl_vertex true, card_three_sides,
    not_isotopic_vertices, fun h => ?_⟩
  · exact Set.disjoint_left.2 fun p (hp : p.2 = _) (hp' : p.2 = _) => by simp [hp] at hp'
  · have h2 := h.2.2.2.2.2.1
    rw [card_three_sides] at h2
    omega

/-- An isotopy of `a` onto `b` moves a loop in `a` through a homotopy to a loop in `b`. -/
theorem exists_homotopic_of_isotopic (h : IsotopicWithCompactSupport a b) (γ : C(Circle, X))
    (hγ : ∀ z, γ z ∈ a) : ∃ δ : C(Circle, X), γ.Homotopic δ ∧ ∀ z, δ z ∈ b := by
  obtain ⟨h, hc, h0, -, himg⟩ := h
  refine ⟨⟨fun z => h 1 (γ z), (h 1).continuous.comp γ.continuous⟩,
    ⟨⟨⟨fun p => h p.1 (γ p.2), hc.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩,
      fun z => by simp [h0], fun z => rfl⟩⟩, fun z => himg ▸ mem_image_of_mem _ (hγ z)⟩

/-- A set is connected if it contains a connected set `T` and is made of connected sets meeting
`T`. -/
theorem isConnected_of_sections {Y : Type*} [TopologicalSpace Y] {A T : Set Y} (hT : IsConnected T)
    (hTA : T ⊆ A) (F : Y → Set Y) (hF : ∀ y ∈ A, IsPreconnected (F y) ∧ y ∈ F y ∧
      (F y ∩ T).Nonempty ∧ F y ⊆ A) : IsConnected A := by
  refine ⟨hT.nonempty.mono hTA, ?_⟩
  obtain ⟨t, ht⟩ := hT.nonempty
  refine isPreconnected_of_forall t fun y hy => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hF y hy
  obtain ⟨u, hu, hu'⟩ := h3
  exact ⟨F y ∪ T, union_subset h4 hTA, Or.inr ht, Or.inl h2,
    h1.union u hu hu' hT.isPreconnected⟩

/-- The complement in the plane of finitely many points is connected. -/
theorem isConnected_compl_finite {s : Set ℂ} (hs : s.Finite) : IsConnected sᶜ :=
  hs.countable.isConnected_compl_of_one_lt_rank (by simp) 

/-- The punctured plane. -/
abbrev Punctured := {w : ℂ // w ≠ 0}

/-- Outside finitely many graphs over the circle, the product of the circle and the punctured
plane is connected, when the constant `3` avoids the graphs. -/
theorem isConnected_compl_graphs (P : Circle → Set ℂ) (hP : ∀ z, (P z).Finite)
    (h3 : ∀ z, (3 : ℂ) ∉ P z) :
    IsConnected {p : Circle × Punctured | (p.2 : ℂ) ∈ P p.1}ᶜ := by
  let c : Punctured := ⟨3, by norm_num⟩
  refine isConnected_of_sections (T := range fun z : Circle => (z, c))
    (isConnected_range (by fun_prop)) (by rintro _ ⟨z, rfl⟩; exact h3 z)
    (fun q => {p | p.1 = q.1 ∧ (p.2 : ℂ) ∉ P q.1}) fun q hq => ⟨?_, ⟨rfl, hq⟩,
      ⟨(q.1, c), ⟨rfl, h3 _⟩, q.1, rfl⟩, fun p hp => by simpa [hp.1] using hp.2⟩
  have hV : IsPreconnected {w : Punctured | (w : ℂ) ∉ P q.1} := by
    refine (Topology.IsInducing.subtypeVal (t := {w : ℂ | w ≠ 0})).isPreconnected_image.1 ?_
    convert (isConnected_compl_finite ((hP q.1).union (finite_singleton 0))).isPreconnected using 1
    ext w
    simp [and_comm]
  convert hV.image (fun w => (q.1, w)) (by fun_prop) using 1
  ext ⟨z, w⟩
  simp [and_comm, eq_comm]

/-- The direction of a point of the punctured plane. -/
noncomputable def direction : C(Punctured, Circle) :=
  ⟨fun w => ⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [w.2])⟩, by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun w => ?_) _
    simpa using w.2⟩

/-- The direction of `w` is `w / |w|`. -/
theorem coe_direction (w : Punctured) : (direction w : ℂ) = (w : ℂ) / (‖(w : ℂ)‖ : ℂ) := rfl

/-- **The union must separate.**  In the product of the circle with the punctured plane the curve
`w = 1` and the curve `w = 2 z` are disjoint, neither separates and they are not isotopic, but
the complement of their union is connected. -/
theorem not_isBoundingPair_of_union_not_separating :
    IsSimpleClosedCurve {p : Circle × {w : ℂ // w ≠ 0} | (p.2 : ℂ) = 1} ∧
    IsSimpleClosedCurve {p : Circle × {w : ℂ // w ≠ 0} | (p.2 : ℂ) = 2 * p.1} ∧
    Disjoint {p : Circle × {w : ℂ // w ≠ 0} | (p.2 : ℂ) = 1}
      {p : Circle × {w : ℂ // w ≠ 0} | (p.2 : ℂ) = 2 * p.1} ∧
    IsConnected {p : Circle × {w : ℂ // w ≠ 0} | (p.2 : ℂ) = 1}ᶜ ∧
    IsConnected {p : Circle × {w : ℂ // w ≠ 0} | (p.2 : ℂ) = 2 * p.1}ᶜ ∧
    ¬ IsotopicWithCompactSupport {p : Circle × {w : ℂ // w ≠ 0} | (p.2 : ℂ) = 1}
      {p : Circle × {w : ℂ // w ≠ 0} | (p.2 : ℂ) = 2 * p.1} ∧
    ¬ IsBoundingPair {p : Circle × {w : ℂ // w ≠ 0} | (p.2 : ℂ) = 1}
      {p : Circle × {w : ℂ // w ≠ 0} | (p.2 : ℂ) = 2 * p.1} := by
  have hz : ∀ z : Circle, ‖(2 : ℂ) * z‖ = 2 := fun z => by simp [Circle.norm_coe]
  have h23 : ∀ z : Circle, (3 : ℂ) ≠ 2 * z := fun z h => by
    have h' := congrArg (‖·‖) h
    simp [Circle.norm_coe] at h'
  let u : C(Circle, Circle × Punctured) := ⟨fun z => (z, ⟨1, one_ne_zero⟩), by fun_prop⟩
  let v : C(Circle, Circle × Punctured) :=
    ⟨fun z => (z, ⟨2 * z, mul_ne_zero two_ne_zero z.coe_ne_zero⟩), by fun_prop⟩
  have hu : IsSimpleClosedCurve {p : Circle × Punctured | (p.2 : ℂ) = 1} := by
    refine ⟨u, (u.continuous.isClosedEmbedding fun z z' h => (Prod.ext_iff.1 h).1).isEmbedding, ?_⟩
    ext ⟨z, w⟩
    simp [u, Prod.ext_iff, Subtype.ext_iff, eq_comm]
  have hv : IsSimpleClosedCurve {p : Circle × Punctured | (p.2 : ℂ) = 2 * p.1} := by
    refine ⟨v, (v.continuous.isClosedEmbedding fun z z' h => (Prod.ext_iff.1 h).1).isEmbedding, ?_⟩
    ext ⟨z, w⟩
    simp [v, Prod.ext_iff, Subtype.ext_iff, eq_comm]
  refine ⟨hu, hv, ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.2 fun p h h' => ?_
    have := hz p.1
    rw [show (2 : ℂ) * p.1 = 1 from (show (p.2 : ℂ) = 2 * p.1 from h').symm.trans h] at this
    norm_num at this
  · exact isConnected_compl_graphs (fun _ => {1}) (fun _ => finite_singleton _) (by norm_num)
  · exact isConnected_compl_graphs (fun z => {2 * (z : ℂ)}) (fun _ => finite_singleton _) h23
  · intro h
    obtain ⟨δ, hδ, hb⟩ := exists_homotopic_of_isotopic h u fun z => rfl
    have h1 : (⟨fun z : Circle => z, continuous_id⟩ : C(Circle, Circle)).Homotopic
        ⟨fun z => (δ z).1, by fun_prop⟩ :=
      (ContinuousMap.Homotopic.refl ⟨Prod.fst, continuous_fst⟩).comp hδ
    have h2 : (ContinuousMap.const Circle (1 : Circle)).Homotopic
        ⟨fun z => (δ z).1, by fun_prop⟩ := by
      have h' := (ContinuousMap.Homotopic.refl
        (direction.comp ⟨Prod.snd, continuous_snd⟩)).comp hδ
      convert h' using 1
      · refine ContinuousMap.ext fun z => Circle.ext ?_
        change _ = (direction (u z).2 : ℂ)
        simp [coe_direction, u]
      · refine ContinuousMap.ext fun z => Circle.ext ?_
        have hb' : ((δ z).2 : ℂ) = 2 * (δ z).1 := hb z
        change _ = (direction (δ z).2 : ℂ)
        simp [coe_direction, hb', Circle.norm_coe]
    have := Circle.degree_eq_of_homotopic (h1.trans h2.symm)
    rw [Circle.degree_const] at this
    exact one_ne_zero (Circle.degree_id.symm.trans this)
  · intro h
    refine not_isPreconnected_of_card_eq_two h.2.2.2.2.2.1 ?_
    convert (isConnected_compl_graphs (fun z => {1, 2 * (z : ℂ)}) (fun _ => toFinite _) ?_).isPreconnected
      using 2
    · ext p
      simp
    · exact fun z => by simp [h23 z]

/-- The circle without a point is connected. -/
theorem isConnected_compl_one : IsConnected ({1}ᶜ : Set Circle) := by
  have hπ : Circle.exp π = -1 := Circle.ext (by simp)
  convert (isConnected_Ioo (neg_lt_self Real.pi_pos)).image (fun t => Circle.exp (t + π))
    (by fun_prop) using 1
  ext z
  constructor
  · intro hz
    refine ⟨Complex.arg ((-z : Circle) : ℂ), ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne
      (Complex.arg_le_pi _) fun e => hz ?_⟩, ?_⟩
    · have := Circle.exp_arg (-z)
      rw [e, hπ] at this
      exact (neg_injective this).symm
    · change Circle.exp (Complex.arg ((-z : Circle) : ℂ) + π) = z
      rw [Circle.exp_add, Circle.exp_arg, hπ]
      simp
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩ h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    have h3 : (0 : ℝ) < n := by by_contra h; push Not at h; nlinarith [Real.pi_pos]
    have h4 : (n : ℝ) < 1 := by by_contra h; push Not at h; nlinarith [Real.pi_pos]
    norm_cast at h3 h4
    omega

/-- A set made of two disjoint connected open pieces has two components. -/
theorem card_two_pieces {Z : Type*} [TopologicalSpace Z] {A U V : Set Z} (hU : IsOpen U)
    (hV : IsOpen V) (hUc : IsConnected U) (hVc : IsConnected V) (hd : Disjoint U V)
    (hA : A = U ∪ V) : Nat.card (ConnectedComponents ↥A) = 2 := by
  refine (card_connectedComponents (F := fun v : Bool => if v then U else V) (fun v => ?_)
    (fun v => ?_) (fun v => ?_) (fun v w h => ?_) ?_).trans (by simp)
  · cases v
    exacts [hV, hU]
  · cases v
    exacts [hVc.nonempty, hUc.nonempty]
  · cases v
    exacts [hVc.isPreconnected, hUc.isPreconnected]
  · cases v <;> cases w <;> first | exact absurd rfl h | exact hd | exact hd.symm
  · ext x
    simp [hA, or_comm]

/-- The open upper half of the circle is connected. -/
theorem isConnected_upper : IsConnected {w : Circle | 0 < (w : ℂ).im} := by
  convert (isConnected_Ioo Real.pi_pos).image Circle.exp (by fun_prop) using 1
  ext w
  constructor
  · intro hw
    refine ⟨Complex.arg (w : ℂ), ⟨lt_of_le_of_ne ?_ ?_, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩,
      Circle.exp_arg w⟩
    · exact Complex.arg_nonneg_iff.2 (le_of_lt hw)
    · exact fun e => hw.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    · exact fun e => hw.ne' (Complex.arg_eq_pi_iff.1 e).2
  · rintro ⟨t, ht, rfl⟩
    show 0 < (Circle.exp t : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_mem_Ioo ht

/-- The open lower half of the circle is connected. -/
theorem isConnected_lower : IsConnected {w : Circle | (w : ℂ).im < 0} := by
  convert isConnected_upper.image (fun w => -w) (by fun_prop) using 1
  ext w
  exact ⟨fun h => ⟨-w, by simpa using h, neg_neg w⟩, by rintro ⟨u, hu, rfl⟩; simpa using hu⟩

/-- The points of the circle off the real axis are those other than `1` and `-1`. -/
theorem im_eq_zero_iff_circle (w : Circle) : (w : ℂ).im = 0 ↔ w = 1 ∨ w = -1 := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp⟩
  have hn : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe w
  rw [h] at hn
  rcases sq_eq_one_iff.1 (show (w : ℂ).re ^ 2 = 1 by linarith) with e | e
  · exact Or.inl (Circle.ext (Complex.ext (by simpa using e) (by simpa using h)))
  · exact Or.inr (Circle.ext (Complex.ext (by simpa using e) (by simpa using h)))

/-- Two parallel circles cut the torus into two annuli. -/
theorem card_sides_parallel :
    Nat.card (ConnectedComponents ↥({p : Circle × Circle | p.2 = 1} ∪ {p | p.2 = -1})ᶜ) = 2 := by
  refine card_two_pieces (U := univ ×ˢ {w : Circle | 0 < (w : ℂ).im})
    (V := univ ×ˢ {w : Circle | (w : ℂ).im < 0})
    (isOpen_univ.prod (isOpen_lt continuous_const (by fun_prop)))
    (isOpen_univ.prod (isOpen_lt (by fun_prop) continuous_const))
    (isConnected_univ.prod isConnected_upper) (isConnected_univ.prod isConnected_lower) ?_ ?_
  · refine Set.disjoint_left.2 fun p h h' => ?_
    exact lt_asymm (show 0 < (p.2 : ℂ).im from h.2) h'.2
  · ext p
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, ← im_eq_zero_iff_circle, mem_prod,
      mem_univ, true_and]
    exact (lt_or_lt_iff_ne.symm.trans or_comm)

/-- The circle `w = 1` and the curve `w = z²` cut the torus into two parts. -/
theorem card_sides_crossing :
    Nat.card (ConnectedComponents ↥({p : Circle × Circle | p.2 = 1} ∪ {p | p.2 = p.1 ^ 2})ᶜ) =
      2 := by
  let L : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q => ((q.1 - q.2) / 2, q.1)
      invFun := fun q => (q.2, q.2 - 2 * q.1)
      left_inv := fun q => Prod.ext rfl (by dsimp only; ring)
      right_inv := fun q => Prod.ext (by dsimp only; ring) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let f : ℝ × ℝ → Circle × Circle := fun q => (Circle.exp ((q.1 - q.2) / 2), Circle.exp q.1)
  have hfo : IsOpenMap f := (IsOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap
    Circle.isCoveringMap_exp.isOpenMap).comp L.isOpenMap
  have hf : Continuous f := by fun_prop
  let G : ℝ → Set (Circle × Circle) := fun k =>
    f '' (Ioo 0 (2 * π) ×ˢ Ioo k (k + 2 * π))
  have hG : ∀ k, IsConnected (G k) := fun k =>
    ((isConnected_Ioo Real.two_pi_pos).prod
      (isConnected_Ioo (by linarith [Real.two_pi_pos]))).image f hf.continuousOn
  have hint : ∀ m : ℤ, -(2 * π) < m * (2 * π) → (m : ℝ) * (2 * π) < 2 * π → m = 0 := by
    intro m h1 h2
    have h3 : ((-1 : ℤ) : ℝ) < m := by
      push_cast
      exact lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    have h4 : (m : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      exact lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    norm_cast at h3 h4
    omega
  have hone : ∀ u k : ℝ, u ∈ Ioo k (k + 2 * π) → (k = 0 ∨ k = 2 * π) → Circle.exp u ≠ 1 := by
    intro u k hu hk e
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 e
    rcases hk with rfl | rfl
    · have := hint n (by linarith [hu.1, Real.two_pi_pos]) (by linarith [hu.2])
      subst this
      simp at hn
      linarith [hu.1]
    · have := hint (n - 1) (by push_cast; linarith [hu.1, Real.two_pi_pos])
        (by push_cast; linarith [hu.2])
      rw [show n = 1 by omega] at hn
      push_cast at hn
      linarith [hu.1]
  refine card_two_pieces (U := G 0) (V := G (2 * π)) (hfo _ (isOpen_Ioo.prod isOpen_Ioo))
    (hfo _ (isOpen_Ioo.prod isOpen_Ioo)) (hG 0) (hG _) ?_ ?_
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩ ⟨⟨t', u'⟩, ⟨ht', hu'⟩, h⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 h).2
    have := hint m (by linarith [ht.2, ht'.1]) (by linarith [ht.1, ht'.2])
    subst this
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 h).1
    push_cast at hm
    simp only [mem_Ioo] at hu hu'
    rcases le_or_gt 0 n with hn0 | hn0
    · have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith [Real.two_pi_pos]
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      nlinarith [Real.two_pi_pos]
  · ext ⟨z, w⟩
    constructor
    · intro hp
      obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo 0 (2 * π), Circle.exp t = w := by
        have hπ : Circle.exp π = -1 := Circle.ext (by simp)
        refine ⟨Complex.arg ((-w : Circle) : ℂ) + π, ⟨by linarith [Complex.neg_pi_lt_arg ((-w : Circle) : ℂ)],
          ?_⟩, by rw [Circle.exp_add, Circle.exp_arg, hπ]; simp⟩
        refine lt_of_le_of_ne (by linarith [Complex.arg_le_pi ((-w : Circle) : ℂ)]) fun e => hp ?_
        have h := Circle.exp_arg (-w)
        rw [show Complex.arg ((-w : Circle) : ℂ) = π by linarith, hπ] at h
        exact Or.inl (neg_injective h).symm
      obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
      have h4 : (0 : ℝ) < 4 * π := by linarith [Real.pi_pos]
      obtain ⟨n, u, hu, hueq⟩ : ∃ n : ℤ, ∃ u ∈ Ico 0 (4 * π), u = t - 2 * s - n * (4 * π) := by
        refine ⟨toIcoDiv h4 0 (t - 2 * s), _, toIcoMod_mem_Ico' h4 (t - 2 * s), ?_⟩
        rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      have key : f (t, u) = (Circle.exp s, Circle.exp t) :=
        Prod.ext (Circle.exp_eq_exp.2 ⟨n, by dsimp only; rw [hueq]; ring⟩) rfl
      have hne : ∀ j : ℤ, u ≠ j * (2 * π) := fun j e => hp (Or.inr (by
        change Circle.exp t = Circle.exp s ^ 2
        rw [sq, ← Circle.exp_add]
        exact Circle.exp_eq_exp.2 ⟨j + 2 * n, by rw [hueq] at e; push_cast; linarith⟩))
      rcases lt_trichotomy u (2 * π) with h | h | h
      · exact Or.inl ⟨(t, u), ⟨ht, lt_of_le_of_ne hu.1 fun e => hne 0 (by simpa using e.symm),
          by linarith⟩, key⟩
      · exact absurd (by simpa using h) (hne 1)
      · exact Or.inr ⟨(t, u), ⟨ht, h, by linarith [hu.2]⟩, key⟩
    · rintro (h | h) <;> obtain ⟨⟨t, u⟩, ⟨ht, hu⟩, e⟩ := h <;> rw [← e] <;> rintro (e' | e') <;>
        first
        | exact hone t 0 ⟨ht.1, by simpa using ht.2⟩ (Or.inl rfl) e'
        | (have e'' : Circle.exp u = 1 := by
            change Circle.exp t = Circle.exp ((t - u) / 2) ^ 2 at e'
            rw [sq, ← Circle.exp_add, show (t - u) / 2 + (t - u) / 2 = t - u by ring,
              Circle.exp_sub] at e'
            rw [eq_comm, div_eq_self] at e'
            exact e'
           first | exact hone u 0 hu (Or.inl rfl) e'' | exact hone u _ hu (Or.inr rfl) e'')

/-- The square without the unit disc is connected. -/
theorem isConnected_square_sdiff_disc :
    IsConnected {u : ℂ | |u.re| < π ∧ |u.im| < π ∧ 1 < ‖u‖} := by
  let m : Circle → ℝ := fun z => max |(z : ℂ).re| |(z : ℂ).im|
  have hm : ∀ z, 0 < m z ∧ m z ≤ 1 := fun z => by
    refine ⟨?_, max_le ((Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le)
      ((Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le)⟩
    by_contra h
    obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 h)
    exact z.coe_ne_zero (Complex.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2))
  have hgap : ∀ z, 1 < π / m z := fun z => by
    rw [lt_div_iff₀ (hm z).1]
    linarith [(hm z).2, Real.pi_gt_three]
  let g : Circle × ℝ → ℂ := fun q => (1 + q.2 * (π / m q.1 - 1)) • (q.1 : ℂ)
  have hg : Continuous g := by
    have : Continuous fun q : Circle × ℝ => π / m q.1 :=
      continuous_const.div (by fun_prop) fun q => (hm q.1).1.ne'
    fun_prop
  convert ((isConnected_univ (α := Circle)).prod (isConnected_Ioo (zero_lt_one' ℝ))).image g
    hg.continuousOn using 1
  ext u
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hr : 0 < ‖u‖ := one_pos.trans h3
    let z : Circle := ⟨u / (‖u‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hr.ne'])⟩
    have hz : m z = max |u.re| |u.im| / ‖u‖ := by
      simp only [m, z, Complex.div_ofReal_re, Complex.div_ofReal_im, abs_div, abs_norm,
        max_div_div_right hr.le]
    have hlt : ‖u‖ < π / m z := by
      rw [lt_div_iff₀ (hm z).1, hz, mul_div_cancel₀ _ hr.ne']
      exact max_lt h1 h2
    have hd : 0 < π / m z - 1 := sub_pos.2 (hgap z)
    refine ⟨(z, (‖u‖ - 1) / (π / m z - 1)), ⟨trivial, div_pos (by linarith) hd,
      (div_lt_one hd).2 (by linarith)⟩, ?_⟩
    change (1 + (‖u‖ - 1) / (π / m z - 1) * (π / m z - 1)) • (u / (‖u‖ : ℂ)) = u
    rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel, Complex.real_smul,
      mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
  · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    have hd : 0 < π / m z - 1 := sub_pos.2 (hgap z)
    set c := 1 + t * (π / m z - 1) with hc
    have h1 : 1 < c := by nlinarith [ht.1]
    have h2 : c < π / m z := by nlinarith [ht.2]
    have h3 : c * m z < π := (lt_div_iff₀ (hm z).1).1 h2
    show |(c • (z : ℂ)).re| < π ∧ |(c • (z : ℂ)).im| < π ∧ 1 < ‖c • (z : ℂ)‖
    simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
      abs_of_pos (zero_lt_one.trans h1)]
    exact ⟨lt_of_le_of_lt (by gcongr; exact le_max_left _ _) h3,
      lt_of_le_of_lt (by gcongr; exact le_max_right _ _) h3, h1⟩

/-- **Parallel curves are excluded.**  The circles `Circle × {1}` and `Circle × {-1}` of the torus
are disjoint, separate it together and not alone, and are not a bounding pair. -/
theorem not_isBoundingPair_torus_parallel :
    IsSimpleClosedCurve {p : Circle × Circle | p.2 = 1} ∧
    IsSimpleClosedCurve {p : Circle × Circle | p.2 = -1} ∧
    Disjoint {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = -1} ∧
    IsConnected {p : Circle × Circle | p.2 = 1}ᶜ ∧
    IsConnected {p : Circle × Circle | p.2 = -1}ᶜ ∧
    Nat.card (ConnectedComponents ↥({p : Circle × Circle | p.2 = 1} ∪ {p | p.2 = -1})ᶜ) = 2 ∧
    ¬ IsBoundingPair {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = -1} := by
  have hneg : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at this
  have hcirc : ∀ c : Circle, IsSimpleClosedCurve {p : Circle × Circle | p.2 = c} := fun c => by
    refine ⟨fun z => (z, c), (Continuous.isClosedEmbedding (by fun_prop) fun z z' h =>
      (Prod.ext_iff.1 h).1).isEmbedding, ?_⟩
    ext ⟨z, w⟩
    simp [eq_comm]
  have hconn : ∀ c : Circle, IsConnected {p : Circle × Circle | p.2 = c}ᶜ := fun c => by
    convert (isConnected_univ (α := Circle)).prod isConnected_compl_one |>.image
      (fun p => (p.1, c * p.2)) (by fun_prop) using 1
    ext ⟨z, w⟩
    constructor
    · intro h
      exact ⟨(z, c⁻¹ * w), ⟨trivial, fun e => h (inv_mul_eq_one.1 e).symm⟩, by simp⟩
    · rintro ⟨⟨z', w'⟩, ⟨-, hw⟩, h⟩ e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact hw (mul_left_cancel (a := c) (e.trans (mul_one c).symm))
  refine ⟨hcirc 1, hcirc (-1), ?_, hconn 1, hconn (-1), ?_, ?_⟩
  · exact Set.disjoint_left.2 fun p h h' => hneg (h'.symm.trans h)
  · exact card_sides_parallel
  rintro ⟨-, -, -, -, -, -, h⟩
  refine h (IntersectionSanity.isotopicWithCompactSupport_iff_ambientIsotopic.2 ?_)
  have hπ : Circle.exp π = -1 := Circle.ext (by simp)
  have e : {p : Circle × Circle | p.2 = -1} =
      (fun x : Circle × Circle => (x.1 * Circle.exp 0, x.2 * Circle.exp π)) ''
        {p : Circle × Circle | p.2 = 1} := by
    ext p
    constructor
    · intro hp
      exact ⟨(p.1, 1), rfl, Prod.ext (by simp) (by simpa [hπ] using hp.symm)⟩
    · rintro ⟨q, hq, rfl⟩
      simp [show q.2 = 1 from hq, hπ]
  rw [e]
  exact ambientIsotopic_torus_translate _ 0 π

/-- **The curves are disjoint.**  On the torus the curves `w = 1` and `w = z²` cross twice;
neither separates, together they do, and they are not isotopic. -/
theorem not_isBoundingPair_crossing :
    IsSimpleClosedCurve {p : Circle × Circle | p.2 = 1} ∧
    IsSimpleClosedCurve {p : Circle × Circle | p.2 = p.1 ^ 2} ∧
    IsConnected {p : Circle × Circle | p.2 = 1}ᶜ ∧
    IsConnected {p : Circle × Circle | p.2 = p.1 ^ 2}ᶜ ∧
    Nat.card (ConnectedComponents ↥({p : Circle × Circle | p.2 = 1} ∪ {p | p.2 = p.1 ^ 2})ᶜ) =
      2 ∧
    ¬ IsotopicWithCompactSupport {p : Circle × Circle | p.2 = 1} {p | p.2 = p.1 ^ 2} ∧
    ¬ IsBoundingPair {p : Circle × Circle | p.2 = 1} {p | p.2 = p.1 ^ 2} := by
  let γ : ℕ → C(Circle, Circle × Circle) := fun k => ⟨fun z => (z, z ^ k), by fun_prop⟩
  have hγ : ∀ k, IsEmbedding (γ k) := fun k =>
    ((γ k).continuous.isClosedEmbedding fun z z' h => (Prod.ext_iff.1 h).1).isEmbedding
  have hconn : ∀ k : ℕ, IsConnected {p : Circle × Circle | p.2 = p.1 ^ k}ᶜ := fun k => by
    have hc := isConnected_compl_one
    convert (isConnected_univ (α := Circle)).prod hc |>.image
      (fun p => (p.1, p.1 ^ k * p.2)) (by fun_prop) using 1
    ext ⟨z, w⟩
    constructor
    · intro h
      refine ⟨(z, (z ^ k)⁻¹ * w), ⟨trivial, fun e => h ?_⟩, by simp⟩
      exact (inv_mul_eq_one.1 e).symm
    · rintro ⟨⟨z', w'⟩, ⟨-, hw⟩, h⟩ e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact hw (mul_left_cancel (a := z' ^ k) (e.trans (mul_one _).symm))
  refine ⟨⟨γ 0, hγ 0, ?_⟩, ⟨γ 2, hγ 2, ?_⟩, ?_, hconn 2, ?_, ?_, ?_⟩
  · ext ⟨z, w⟩
    simp [γ, eq_comm]
  · ext ⟨z, w⟩
    simp [γ, eq_comm]
  · simpa using hconn 0
  · exact card_sides_crossing
  · intro h
    obtain ⟨δ, hδ, hb⟩ := exists_homotopic_of_isotopic h (γ 0) fun z => pow_zero z
    have h1 : (⟨fun z : Circle => z ^ (2 : ℤ), by fun_prop⟩ : C(Circle, Circle)).Homotopic
        ⟨fun z => (δ z).2, by fun_prop⟩ := by
      have h' := (ContinuousMap.Homotopic.refl
        (⟨fun p : Circle × Circle => p.1 ^ 2, by fun_prop⟩ : C(Circle × Circle, Circle))).comp hδ
      convert h' using 1
      · ext z
        simp [γ, zpow_ofNat]
      · ext z
        exact congrArg Subtype.val (hb z)
    have h2 : (ContinuousMap.const Circle (1 : Circle)).Homotopic
        ⟨fun z => (δ z).2, by fun_prop⟩ := by
      have h' := (ContinuousMap.Homotopic.refl
        (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle))).comp hδ
      convert h' using 1
      · ext z
        simp [γ]
      · rfl
    have := Circle.degree_eq_of_homotopic (h1.trans h2.symm)
    rw [Circle.degree_zpow, Circle.degree_const] at this
    exact two_ne_zero this
  · intro h
    refine Set.disjoint_left.1 h.2.2.1 (show ((1 : Circle), (1 : Circle)) ∈ {p : Circle × Circle | p.2 = 1} from rfl) ?_
    simp

/-- **Neither curve separates.**  On the torus a small circle, the image of the unit circle
under the covering by the plane, and the circle `w = -1` are disjoint and not isotopic and their
union separates; the small circle separates alone, so they are not a bounding pair. -/
theorem not_isBoundingPair_separating :
    let γ : Circle → Circle × Circle := fun z => (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)
    IsSimpleClosedCurve (range γ) ∧ IsSimpleClosedCurve {p : Circle × Circle | p.2 = -1} ∧
    Disjoint (range γ) {p : Circle × Circle | p.2 = -1} ∧
    IsConnected {p : Circle × Circle | p.2 = -1}ᶜ ∧
    Nat.card (ConnectedComponents ↥(range γ ∪ {p : Circle × Circle | p.2 = -1})ᶜ) = 2 ∧
    ¬ IsotopicWithCompactSupport (range γ) {p : Circle × Circle | p.2 = -1} ∧
    ¬ IsBoundingPair (range γ) {p : Circle × Circle | p.2 = -1} := by
  intro γ
  let E : ℂ → Circle × Circle := fun u => (Circle.exp u.re, Circle.exp u.im)
  have hE : Continuous E := by fun_prop
  have hEopen : IsOpenMap E := (IsOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap
    Circle.isCoveringMap_exp.isOpenMap).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap
  have hbd : ∀ u : ℂ, ‖u‖ ≤ 1 → u.re ∈ Ioc (-π) π ∧ u.im ∈ Ioc (-π) π := fun u hu => by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm u).trans hu)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm u).trans hu)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [Real.pi_gt_three]
  have hinj : ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → E u = E v → u = v := fun u v hu hv h => by
    have h1 := congrArg (fun p : Circle × Circle => Complex.arg (p.1 : ℂ)) h
    have h2 := congrArg (fun p : Circle × Circle => Complex.arg (p.2 : ℂ)) h
    simp only [E, Circle.arg_exp (hbd u hu).1.1 (hbd u hu).1.2, Circle.arg_exp (hbd v hv).1.1
      (hbd v hv).1.2] at h1
    simp only [E, Circle.arg_exp (hbd u hu).2.1 (hbd u hu).2.2, Circle.arg_exp (hbd v hv).2.1
      (hbd v hv).2.2] at h2
    exact Complex.ext h1 h2
  have hγc : Continuous γ := hE.comp continuous_subtype_val
  have hγ : IsSimpleClosedCurve (range γ) := ⟨γ, (hγc.isClosedEmbedding fun z z' h =>
    Circle.ext (hinj _ _ (Circle.norm_coe z).le (Circle.norm_coe z').le h)).isEmbedding, rfl⟩
  have hoff : ∀ u : ℂ, ‖u‖ ≤ 1 → (E u).2 ≠ -1 := fun u hu h => by
    have h1 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h
    simp only [E, Circle.arg_exp (hbd u hu).2.1 (hbd u hu).2.2, Circle.coe_neg, Circle.coe_one,
      Complex.arg_neg_one] at h1
    linarith [abs_le.1 ((Complex.abs_im_le_norm u).trans hu), Real.pi_gt_three]
  let In : Set (Circle × Circle) := E '' Metric.ball 0 1
  let Out : Set (Circle × Circle) := (E '' Metric.closedBall 0 1)ᶜ
  have hInO : IsOpen In := hEopen _ Metric.isOpen_ball
  have hOutO : IsOpen Out := ((isCompact_closedBall 0 1).image hE).isClosed.isOpen_compl
  have hcov : (range γ)ᶜ ⊆ In ∪ Out := fun p hp => by
    by_cases h : p ∈ E '' Metric.closedBall 0 1
    · obtain ⟨u, hu, rfl⟩ := h
      rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h' | h'
      · exact Or.inl ⟨u, mem_ball_zero_iff.2 h', rfl⟩
      · exact absurd ⟨⟨u, mem_sphere_zero_iff_norm.2 h'⟩, rfl⟩ hp
    · exact Or.inr h
  have h0 : E 0 ∈ (range γ ∪ {p : Circle × Circle | p.2 = -1})ᶜ := by
    rintro (⟨z, hz⟩ | hz)
    · have := hinj _ _ (Circle.norm_coe z).le (by simp) hz
      exact z.coe_ne_zero this
    · exact hoff 0 (by simp) hz
  have hi : ((1 : Circle), Circle.exp 2) ∈ (range γ ∪ {p : Circle × Circle | p.2 = -1})ᶜ ∧
      ((1 : Circle), Circle.exp 2) ∈ Out := by
    have key : ∀ u : ℂ, ‖u‖ ≤ 1 → E u ≠ ((1 : Circle), Circle.exp 2) := fun u hu h => by
      have h2 := congrArg (fun p : Circle × Circle => Complex.arg (p.2 : ℂ)) h
      simp only [E, Circle.arg_exp (hbd u hu).2.1 (hbd u hu).2.2,
        Circle.arg_exp (show -π < (2 : ℝ) by linarith [Real.pi_gt_three])
          (show (2 : ℝ) ≤ π by linarith [Real.pi_gt_three])] at h2
      linarith [abs_le.1 ((Complex.abs_im_le_norm u).trans hu)]
    refine ⟨?_, fun ⟨u, hu, h⟩ => key u (mem_closedBall_zero_iff.1 hu) h⟩
    rintro (⟨z, hz⟩ | hz)
    · exact key _ (Circle.norm_coe z).le hz
    · have hπ : Circle.exp π = -1 := Circle.ext (by simp)
      have h2 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) (show Circle.exp 2 = _ from hz)
      simp only [Circle.arg_exp (show -π < (2 : ℝ) by linarith [Real.pi_gt_three])
        (show (2 : ℝ) ≤ π by linarith [Real.pi_gt_three]), Circle.coe_neg, Circle.coe_one,
        Complex.arg_neg_one] at h2
      linarith [Real.pi_gt_three]
  have hdisj : ∀ p, p ∈ In → p ∈ Out → False := fun p hp hp' =>
    hp' (image_mono Metric.ball_subset_closedBall hp)
  have hsep : ∀ A : Set (Circle × Circle), A ⊆ (range γ)ᶜ → E 0 ∈ A →
      ((1 : Circle), Circle.exp 2) ∈ A → ¬ IsPreconnected A := fun A hA ha hb hpre => by
    obtain ⟨p, -, hp, hp'⟩ := hpre In Out hInO hOutO (hA.trans hcov)
      ⟨_, ha, ⟨0, Metric.mem_ball_self one_pos, rfl⟩⟩ ⟨_, hb, hi.2⟩
    exact hdisj p hp hp'
  have hsepγ : ¬ IsPreconnected (range γ)ᶜ :=
    hsep _ subset_rfl (fun h => h0 (Or.inl h)) (fun h => hi.1 (Or.inl h))
  have hb : IsConnected {p : Circle × Circle | p.2 = -1}ᶜ := by
    convert (isConnected_univ (α := Circle)).prod isConnected_compl_one |>.image
      (fun p => (p.1, -p.2)) (by fun_prop) using 1
    ext ⟨z, w⟩
    constructor
    · intro h
      exact ⟨(z, -w), ⟨trivial, fun e => h (show w = -1 from neg_eq_iff_eq_neg.1 e)⟩, by simp⟩
    · rintro ⟨⟨z', w'⟩, ⟨-, hw⟩, h⟩ e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact hw (neg_injective e)
  refine ⟨hγ, ⟨fun z => (z, -1), (Continuous.isClosedEmbedding (by fun_prop) fun z z' h =>
    (Prod.ext_iff.1 h).1).isEmbedding, ?_⟩, ?_, hb, ?_, ?_, fun h => hsepγ h.2.2.2.1.isPreconnected⟩
  · ext ⟨z, w⟩
    simp [eq_comm]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ h
    exact hoff _ (Circle.norm_coe z).le h
  · let S : Set ℂ := {u : ℂ | |u.re| < π ∧ |u.im| < π ∧ 1 < ‖u‖}
    have hm1 : Circle.exp π = -1 := Circle.ext (by simp)
    refine card_two_pieces (U := In) (V := Out ∩ {p | p.2 = -1}ᶜ) hInO
      (hOutO.inter (isClosed_eq continuous_snd continuous_const).isOpen_compl)
      (((convex_ball (0 : ℂ) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩).image E
        hE.continuousOn)
      ((isConnected_square_sdiff_disc.image E hE.continuousOn).subset_closure ?_ ?_)
      (Set.disjoint_left.2 fun p hp hp' => hdisj p hp hp'.1) ?_
    · rintro _ ⟨u, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨fun ⟨v, hv, e⟩ => ?_, fun e => ?_⟩
      · have hv' := mem_closedBall_zero_iff.1 hv
        obtain rfl : v = u := Complex.ext
          (by
            have := congrArg (fun p : Circle × Circle => Complex.arg (p.1 : ℂ)) e
            simpa only [E, Circle.arg_exp (hbd v hv').1.1 (hbd v hv').1.2,
              Circle.arg_exp (abs_lt.1 h1).1 (abs_lt.1 h1).2.le] using this)
          (by
            have := congrArg (fun p : Circle × Circle => Complex.arg (p.2 : ℂ)) e
            simpa only [E, Circle.arg_exp (hbd v hv').2.1 (hbd v hv').2.2,
              Circle.arg_exp (abs_lt.1 h2).1 (abs_lt.1 h2).2.le] using this)
        linarith
      · have h := congrArg (fun z : Circle => Complex.arg (z : ℂ)) (show (E u).2 = -1 from e)
        simp only [E, Circle.arg_exp (abs_lt.1 h2).1 (abs_lt.1 h2).2.le, Circle.coe_neg,
          Circle.coe_one, Complex.arg_neg_one] at h
        linarith [(abs_lt.1 h2).2]
    · rintro ⟨z, w⟩ ⟨hout, hw⟩
      set u : ℂ := ⟨Complex.arg (z : ℂ), Complex.arg (w : ℂ)⟩ with hu
      have hEu : E u = (z, w) := Prod.ext (Circle.exp_arg z) (Circle.exp_arg w)
      have h3 : 1 < ‖u‖ := by
        by_contra h
        exact hout ⟨u, mem_closedBall_zero_iff.2 (not_lt.1 h), hEu⟩
      have h2 : |u.im| < π := by
        refine abs_lt.2 ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun e => ?_⟩
        exact hw (by change w = -1; rw [← hm1, ← e]; exact (Circle.exp_arg w).symm)
      have hS : u ∈ closure S := by
        rcases (Complex.arg_le_pi (z : ℂ)).lt_or_eq with h | h
        · exact subset_closure ⟨abs_lt.2 ⟨Complex.neg_pi_lt_arg _, h⟩, h2, h3⟩
        · have hcl : π ∈ closure (Ioo (1 : ℝ) π) := by
            rw [closure_Ioo (by linarith [Real.pi_gt_three])]
            exact ⟨by linarith [Real.pi_gt_three], le_rfl⟩
          have hu' : u = (π : ℂ) + (u.im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [hu, h]
          rw [hu']
          refine map_mem_closure (f := fun t : ℝ => (t : ℂ) + (u.im : ℂ) * Complex.I)
            (by fun_prop) hcl fun t ht => ⟨?_, by simpa using h2, ?_⟩
          · simpa [abs_lt] using ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
          · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
            simpa using lt_of_lt_of_le ht.1 (le_abs_self t)
      rw [← hEu]
      exact map_mem_closure hE hS (mapsTo_image E S)
    · ext p
      constructor
      · intro hp
        rcases hcov (fun h => hp (Or.inl h)) with h | h
        exacts [Or.inl h, Or.inr ⟨h, fun e => hp (Or.inr e)⟩]
      · rintro (h | h) (⟨z, hz⟩ | e)
        · obtain ⟨v, hv, hv'⟩ := h
          have hv1 := mem_ball_zero_iff.1 hv
          have := hinj v z hv1.le (Circle.norm_coe z).le (hv'.trans hz.symm)
          rw [this, Circle.norm_coe] at hv1
          exact lt_irrefl _ hv1
        · obtain ⟨v, hv, rfl⟩ := h
          exact hoff v (mem_ball_zero_iff.1 hv).le e
        · exact h.1 ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le, hz⟩
        · exact h.2 e
  · rintro ⟨h, -, -, -, himg⟩
    refine hsepγ ?_
    have e : (range γ)ᶜ = (h 1).symm '' {p : Circle × Circle | p.2 = -1}ᶜ := by
      rw [← himg, Homeomorph.image_symm, preimage_compl, Homeomorph.preimage_image]
    rw [e]
    exact hb.isPreconnected.image _ (h 1).symm.continuous.continuousOn

/-- **Each member is a curve.**  On the torus the circle `w = -1` with one further point and the
circle `w = 1` are disjoint, neither separates, their union does and they are not isotopic; the
first is not a simple closed curve, so they are not a bounding pair. -/
theorem not_isBoundingPair_point_added :
    let a : Set (Circle × Circle) := {p | p.2 = -1} ∪ {((1 : Circle), Circle.exp 1)}
    Disjoint a {p | p.2 = 1} ∧ IsConnected aᶜ ∧
    Nat.card (ConnectedComponents ↥(a ∪ {p : Circle × Circle | p.2 = 1})ᶜ) = 2 ∧
    ¬ IsotopicWithCompactSupport a {p | p.2 = 1} ∧
    IsSimpleClosedCurve {p : Circle × Circle | p.2 = 1} ∧
    IsConnected {p : Circle × Circle | p.2 = 1}ᶜ ∧
    ¬ IsBoundingPair a {p : Circle × Circle | p.2 = 1} := by
  intro a
  have hπ : Circle.exp π = -1 := Circle.ext (by simp)
  have hne : ∀ t : ℝ, t ∈ Ioc (-π) π → t ≠ π → Circle.exp t ≠ -1 := fun t ht h e => by
    have h2 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) e
    simp only [Circle.arg_exp ht.1 ht.2, Circle.coe_neg, Circle.coe_one,
      Complex.arg_neg_one] at h2
    exact h h2
  have hone : ∀ t : ℝ, t ∈ Ioc (-π) π → t ≠ 0 → Circle.exp t ≠ 1 := fun t ht h e => by
    have h2 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) e
    simp only [Circle.arg_exp ht.1 ht.2, Circle.coe_one, Complex.arg_one] at h2
    exact h h2
  have ht1 : (1 : ℝ) ∈ Ioc (-π) π := ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hp1 : Circle.exp 1 ≠ -1 := hne 1 ht1 (by linarith [Real.pi_gt_three])
  have hp2 : Circle.exp 1 ≠ 1 := hone 1 ht1 one_ne_zero
  have hneg : (-1 : Circle) ≠ 1 := fun e => by
    have := congrArg (fun z : Circle => (z : ℂ).re) e
    norm_num at this
  have hb1 : IsSimpleClosedCurve {p : Circle × Circle | p.2 = 1} :=
    not_isBoundingPair_torus_parallel.1
  refine ⟨?_, ?_, ?_, ?_, hb1, not_isBoundingPair_torus_parallel.2.2.2.1, ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro ⟨z, w⟩ (hw | hw) (hw' : w = 1)
    · exact hneg (hw.symm.trans hw')
    · exact hp2 ((Prod.ext_iff.1 hw).2.symm.trans hw')
  · have hU : ∀ t : ℝ, t ∈ Ioo (-π) π → t ≠ 1 → ((1 : Circle), Circle.exp t) ∈ aᶜ := fun t ht h => by
      rintro (e | e)
      · exact hne t ⟨ht.1, ht.2.le⟩ ht.2.ne e
      · have h2 := congrArg (fun p : Circle × Circle => Complex.arg (p.2 : ℂ)) e
        simp only [Circle.arg_exp ht.1 ht.2.le, Circle.arg_exp ht1.1 ht1.2] at h2
        exact h h2
    let O : Set (Circle × Circle) := ({1}ᶜ : Set Circle) ×ˢ ({-1}ᶜ : Set Circle)
    have hO : O ⊆ aᶜ := by
      rintro ⟨z, w⟩ ⟨hz, hw⟩ (e | e)
      · exact hw e
      · exact hz (Prod.ext_iff.1 e).1
    have hOc : IsConnected O := by
      refine isConnected_compl_one.prod ?_
      convert isConnected_compl_one.image (fun w : Circle => -w) (by fun_prop) using 1
      ext w
      exact ⟨fun h => ⟨-w, fun e => h (show w = -1 from neg_eq_iff_eq_neg.1 e), neg_neg w⟩,
        by rintro ⟨u, hu, rfl⟩ e; exact hu (neg_injective e)⟩
    refine hOc.subset_closure hO fun p _ => ?_
    have hd : ∀ c : Circle, Dense ({c}ᶜ : Set Circle) := fun c => by
      refine dense_compl_singleton_iff_not_open.2 fun ho => ?_
      have hu := IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty c)
      have h1 : (1 : Circle) ∈ ({c} : Set Circle) := hu ▸ mem_univ _
      have h2 : (-1 : Circle) ∈ ({c} : Set Circle) := hu ▸ mem_univ _
      exact hneg (h2.trans h1.symm)
    exact ((hd 1).prod (hd (-1))) p
  · have hq : 0 < (Circle.exp 1 : ℂ).im := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    have hd : Dense ({1}ᶜ : Set Circle) := by
      refine dense_compl_singleton_iff_not_open.2 fun ho => ?_
      have hu := IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty 1)
      exact hneg (show (-1 : Circle) ∈ ({1} : Set Circle) from hu ▸ mem_univ _)
    refine card_two_pieces (U := univ ×ˢ {w : Circle | 0 < (w : ℂ).im} \ {(1, Circle.exp 1)})
      (V := univ ×ˢ {w : Circle | (w : ℂ).im < 0})
      ((isOpen_univ.prod (isOpen_lt continuous_const (by fun_prop))).sdiff isClosed_singleton)
      (isOpen_univ.prod (isOpen_lt (by fun_prop) continuous_const))
      ((isConnected_compl_one.prod isConnected_upper).subset_closure ?_ ?_)
      (isConnected_univ.prod isConnected_lower) ?_ ?_
    · exact fun p hp => ⟨⟨trivial, hp.2⟩, fun e => hp.1 (Prod.ext_iff.1 e).1⟩
    · rintro p ⟨⟨-, hp⟩, -⟩
      rw [closure_prod_eq]
      exact ⟨hd p.1, subset_closure hp⟩
    · exact Set.disjoint_left.2 fun p h h' => lt_asymm (show 0 < (p.2 : ℂ).im from h.1.2) h'.2
    · ext p
      simp only [a, mem_compl_iff, mem_union, mem_ofPred_eq, mem_singleton_iff, mem_prod, mem_univ,
        true_and, Set.mem_sdiff]
      constructor
      · intro h
        rcases lt_trichotomy (p.2 : ℂ).im 0 with h' | h' | h'
        · exact Or.inr h'
        · rcases (im_eq_zero_iff_circle p.2).1 h' with e | e
          exacts [absurd (Or.inr e) h, absurd (Or.inl (Or.inl e)) h]
        · exact Or.inl ⟨h', fun e => h (Or.inl (Or.inr e))⟩
      · rintro (⟨h, h'⟩ | h) ((e | e) | e)
        · simp [e] at h
        · exact h' e
        · simp [e] at h
        · simp [e] at h
        · rw [e] at h
          exact lt_asymm hq h
        · simp [e] at h
  · rintro ⟨h, -, -, -, himg⟩
    have hb : IsPreconnected {p : Circle × Circle | p.2 = 1} := by
      convert isPreconnected_range (f := fun z : Circle => (z, (1 : Circle))) (by fun_prop) using 1
      ext ⟨z, w⟩
      simp [eq_comm]
    rw [← himg, Homeomorph.isPreconnected_image] at hb
    let f : Circle × Circle → ℝ := fun p => (p.2 : ℂ).re
    have ha : (1, -1) ∈ a := Or.inl rfl
    have ha' : (1, Circle.exp 1) ∈ a := Or.inr rfl
    have hc : 0 < Real.cos 1 := Real.cos_one_pos
    obtain ⟨p, hp, hp0⟩ := hb.intermediate_value ha ha' (f := f) (by fun_prop)
      (show (0 : ℝ) ∈ _ from ⟨by simp [f], by
        simp only [f, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]; exact hc.le⟩)
    rcases hp with e | e
    · simp [f, show p.2 = -1 from e] at hp0
    · rw [show p = _ from e] at hp0
      simp only [f, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hp0
      exact hc.ne' hp0
  · rintro ⟨⟨γ, hγ, hr⟩, -⟩
    have hb : IsPreconnected a := hr ▸ isPreconnected_range hγ.continuous
    let f : Circle × Circle → ℝ := fun p => (p.2 : ℂ).re
    have hc : 0 < Real.cos 1 := Real.cos_one_pos
    obtain ⟨p, hp, hp0⟩ := hb.intermediate_value (show (1, -1) ∈ a from Or.inl rfl)
      (show (1, Circle.exp 1) ∈ a from Or.inr rfl) (f := f) (by fun_prop)
      (show (0 : ℝ) ∈ _ from ⟨by simp [f], by
        simp only [f, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]; exact hc.le⟩)
    rcases hp with e | e
    · simp [f, show p.2 = -1 from e] at hp0
    · rw [show p = _ from e] at hp0
      simp only [f, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hp0
      exact hc.ne' hp0

end Surface.BoundingPairSanity
