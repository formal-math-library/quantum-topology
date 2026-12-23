import Canon.Lemmas.ComplementaryLemmas.Webs.Isotopy
import Canon.Lemmas.ComplementaryLemmas.Webs.PlaneExamples
import Canon.Skein.Web.Kuperberg
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Set Metric LabeledManifoldGraph LabeledManifoldGraph.WithCrossings
open scoped Manifold ContDiff

namespace LabeledManifoldGraph.WithCrossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every diagram with crossings is isotopic to itself, by the constant isotopy.
Catalogue: qt-def-a1-web-kuperberg-sl2-spider-diagram. -/
theorem Isotopic.refl {Λ : Type*} {τ : Λ → Λ} (D : WithCrossings I M τ) : D.Isotopic D := by
  refine ⟨ComplementaryLemmas.isotopyRefl _, fun c b => ?_, image_id _, fun i j b hij _ => ?_⟩
  · exact congrArg (D.label c) (Bool.xor_false b)
  · obtain rfl : i = j := Sum.inl.inj hij
    exact congrArg D.over (congrArg (Prod.mk i) (Bool.xor_false b))

/-- Isotopies of diagrams with crossings can be run backwards.
Catalogue: qt-def-a1-web-kuperberg-sl2-spider-diagram. -/
theorem Isotopic.symm {Λ : Type*} {τ : Λ → Λ} {D D' : WithCrossings I M τ} (h : D.Isotopic D') :
    D'.Isotopic D := by
  obtain ⟨h, hl, hX, ho⟩ := h
  have hxor : ∀ a b : Bool, ((a ^^ b) ^^ b) = a := by decide
  refine ⟨ComplementaryLemmas.isotopySymm h, fun c b => ?_, ?_, fun i j b hij hi => ?_⟩
  · have := hl (h.σ.symm c) (b ^^ h.rev (h.σ.symm c))
    rw [hxor, Equiv.apply_symm_apply] at this
    exact this.symm
  · rw [← hX, image_image]
    refine (image_congr fun x _ => ?_).trans (image_id _)
    show h.toFun (unitInterval.symm 1) ((h.toFun 1).symm (h.toFun 1 x)) = x
    rw [unitInterval.symm_one, h.toFun_zero, Homeomorph.symm_apply_apply]
    rfl
  · have hji : h.σ (.inl j) = .inl i := (h.σ.symm_apply_eq.1 hij).symm
    have hrev : (ComplementaryLemmas.isotopySymm h).rev (.inl i) = h.rev (.inl j) := congrArg h.rev hij
    have he := ComplementaryLemmas.edge_isotopy_end h hji (b ^^ h.rev (.inl j))
    have := ho j i (b ^^ h.rev (.inl j)) hji ?_
    · rw [hxor] at this
      rw [hrev, this]
    · rw [hxor] at he
      rw [← hX] at hi
      obtain ⟨x, hx, hxi⟩ := hi
      have hx' : x = D.endPt (j, b ^^ h.rev (.inl j)) := (h.toFun 1).injective (hxi.trans he)
      exact hx' ▸ hx

/-- Isotopies of diagrams with crossings can be composed.
Catalogue: qt-def-a1-web-kuperberg-sl2-spider-diagram. -/
theorem Isotopic.trans {Λ : Type*} {τ : Λ → Λ} {D D' D'' : WithCrossings I M τ}
    (h : D.Isotopic D') (k : D'.Isotopic D'') : D.Isotopic D'' := by
  obtain ⟨h, hl, hX, ho⟩ := h
  obtain ⟨k, kl, kX, ko⟩ := k
  refine ⟨ComplementaryLemmas.isotopyTrans h k, fun c b => ?_, ?_, fun i l b hil hi => ?_⟩
  · have := kl (h.σ c) (b ^^ h.rev c)
    rw [hl, Bool.xor_assoc] at this
    exact this
  · rw [← kX, ← hX, image_image]
    rfl
  · obtain ⟨j, hij⟩ := ComplementaryLemmas.exists_isotopy_edge h i
    have hjl : k.σ (.inl j) = .inl l := by
      rw [← hij]
      exact hil
    have hj : D'.endPt (j, b ^^ h.rev (.inl i)) ∈ D'.X := by
      rw [← hX]
      exact ⟨_, hi, (ComplementaryLemmas.edge_isotopy_end h hij b).symm⟩
    have := ko j l _ hjl hj
    rw [ho i j b hij hi, Bool.xor_assoc, ← hij] at this
    exact this

/-- Isotopic diagrams have the same number of crossings: the end homeomorphism of the isotopy
carries the crossings of one onto those of the other.
Catalogue: qt-def-a1-web-kuperberg-sl2-spider-diagram. -/
theorem Isotopic.ncard_X_eq {Λ : Type*} {τ : Λ → Λ} {D D' : WithCrossings I M τ}
    (h : D.Isotopic D') : D'.X.ncard = D.X.ncard := by
  obtain ⟨h, -, hX, -⟩ := h
  rw [← hX, Set.ncard_image_of_injective _ (h.toFun 1).injective]

/-- Over and under matter at crossings only: two diagrams without crossings are isotopic exactly
when they are isotopic as labelled graphs, whatever their over and under marks are.
Catalogue: qt-def-b2-web-kuperberg-spider-for-b2-c2. -/
theorem isotopic_iff_of_X_eq_empty {Λ : Type*} {τ : Λ → Λ} {D D' : WithCrossings I M τ}
    (hD : D.X = ∅) (hD' : D'.X = ∅) : D.Isotopic D' ↔ LabeledManifoldGraph.Isotopic D.1 D'.1 := by
  constructor
  · rintro ⟨h, hl, -⟩
    exact ⟨h, hl⟩
  · rintro ⟨h, hl⟩
    refine ⟨h, hl, by rw [hD, hD', image_empty], fun i j b _ hi => ?_⟩
    rw [hD] at hi
    exact hi.elim

/-- The theta graph in the plane has no crossings, so it is isotopic to itself with any other over
and under marks at the ends of its edges.
Catalogue: qt-def-b2-web-kuperberg-spider-for-b2-c2. -/
theorem isotopic_thetaWeb (o o' : Fin 3 × Bool → Bool) :
    (ComplementaryLemmas.thetaWeb o).Isotopic (ComplementaryLemmas.thetaWeb o') :=
  (isotopic_iff_of_X_eq_empty rfl rfl).2 ⟨ComplementaryLemmas.isotopyRefl _, fun _ _ => rfl⟩

/-- At a crossing over and under do matter: a single edge over a double one is not isotopic to the
single edge under the double one.
Catalogue: qt-def-b2-webs-with-crossings. -/
theorem not_isotopic_crossWeb :
    ¬ (ComplementaryLemmas.crossWeb true).Isotopic (ComplementaryLemmas.crossWeb false) := by
  rintro ⟨h, hl, -, ho⟩
  obtain ⟨j, hj⟩ := ComplementaryLemmas.exists_isotopy_edge h (0 : Fin 4)
  have h1 : (false ^^ ComplementaryLemmas.crossDouble j) = (true ^^ ComplementaryLemmas.crossDouble 0) :=
    ho (0 : Fin 4) j false hj (by simp [endPt, ComplementaryLemmas.crossWeb])
  have h2 := hl (.inl (0 : Fin 4)) false
  rw [hj] at h2
  have h2 : (if ComplementaryLemmas.crossDouble j then 2 else 1) =
    if ComplementaryLemmas.crossDouble 0 then 2 else 1 := h2
  have h0 : ComplementaryLemmas.crossDouble 0 = false := rfl
  rw [h0] at h1 h2
  cases hd : ComplementaryLemmas.crossDouble j <;> simp [hd] at h1 h2

section WebQuotient

variable {Λ : Type*} {τ : Λ → Λ} (R : Type*) [Ring R] (P : WithCrossings I M τ → Prop)

/-- Without further relations, the quotient is the free module on the isotopy classes of webs.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
noncomputable def webQuotientEquiv : WebQuotient R P ∅ ≃ₗ[R]
    (Quot fun D D' : Subtype P => D.1.Isotopic D'.1) →₀ R :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ (Finsupp.lmapDomain R R (Quot.mk _)) (Submodule.span_le.2 (by
      rintro _ (⟨D, D', h, rfl⟩ | h)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lmapDomain_apply,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single, sub_eq_zero]
        exact congrArg (Finsupp.single · 1) (Quot.sound h)
      · exact h.elim)))
    (Finsupp.linearCombination R (Quot.lift (fun D => Submodule.Quotient.mk (.single D 1))
      fun D D' h => (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ⟨D, D', h, rfl⟩))))
    (by
      ext c
      obtain ⟨D, rfl⟩ := Quot.exists_rep c
      simp)
    (by
      ext D
      simp)

/-- Two webs have one class in the quotient without further relations exactly when they are
isotopic: there is one generator for each web up to isotopy.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem mk_single_eq_iff [Nontrivial R] (D D' : Subtype P) :
    (Submodule.Quotient.mk (.single D 1) : WebQuotient R P ∅) =
      Submodule.Quotient.mk (.single D' 1) ↔ D.1.Isotopic D'.1 := by
  rw [← (webQuotientEquiv R P).injective.eq_iff]
  have key : ∀ D : Subtype P, webQuotientEquiv R P (Submodule.Quotient.mk (.single D 1)) =
      .single (Quot.mk _ D) 1 := fun D => by simp [webQuotientEquiv]
  rw [key, key, (Finsupp.single_left_injective one_ne_zero).eq_iff, Quot.eq, Equivalence.eqvGen_iff]
  exact ⟨fun D => .refl _, .symm, .trans⟩

/-- Diagrams of the plane which differ only in the over and under marks away from crossings give one
generator.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem mk_single_thetaWeb_eq (o o' : Fin 3 × Bool → Bool) :
    (Submodule.Quotient.mk (.single ⟨ComplementaryLemmas.thetaWeb o, trivial⟩ 1) :
      WebQuotient ℤ (fun _ : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : ℕ → ℕ) => True) ∅) =
      Submodule.Quotient.mk (.single ⟨ComplementaryLemmas.thetaWeb o', trivial⟩ 1) :=
  (mk_single_eq_iff ℤ _ _ _).2 (isotopic_thetaWeb o o')

/-- The theta graph with a double edge and two single ones is a closed B2-web of the plane.
Catalogue: qt-def-b2-web-kuperberg-spider-for-b2-c2. -/
theorem isB2Web_thetaWeb (o : Fin 3 × Bool → Bool) (β : ℂ → ℕ) :
    IsB2Web ∅ β (ComplementaryLemmas.thetaWeb o) := by
  refine ⟨rfl, ?_, fun c b => ?_, fun _ hp => hp.elim, fun v hv => ?_⟩
  · rw [ComplementaryLemmas.boundary_plane, inter_empty]
  · by_cases h : c = .inl (1 : Fin 3)
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  · have key : ∀ b : Bool, ComplementaryLemmas.thetaEdge 0 (if b then 1 else 0) = v →
        Nat.card {p : Fin 3 × Bool // ComplementaryLemmas.thetaEdge p.1 (if p.2 then 1 else 0) = v} = 3 ∧
        Nat.card {p : Fin 3 × Bool // ComplementaryLemmas.thetaEdge p.1 (if p.2 then 1 else 0) = v ∧
          (if (Sum.inl p.1 : Fin 3 ⊕ Fin 0) = .inl 1 then 2 else 1) = 2} = 1 := by
      rintro b rfl
      constructor
      · rw [ComplementaryLemmas.natCard_eq_length (l := [(0, b), (1, b), (2, b)]) (by simp) ?_]
        · simp
        · rintro ⟨k, c⟩
          fin_cases k <;> cases b <;> cases c <;>
            simp [ComplementaryLemmas.thetaEdge, Complex.ext_iff] <;> norm_num
      · rw [ComplementaryLemmas.natCard_eq_length (l := [(1, b)]) (by simp) ?_]
        · simp
        · rintro ⟨k, c⟩
          fin_cases k <;> cases b <;> cases c <;>
            norm_num [ComplementaryLemmas.thetaEdge, Complex.ext_iff]
    rcases hv.1 with rfl | rfl
    · exact key false (by simp [ComplementaryLemmas.thetaEdge, Complex.ext_iff])
    · exact key true (by norm_num [ComplementaryLemmas.thetaEdge, Complex.ext_iff])

attribute [local instance] Complex.finrank_real_complex_fact in
/-- The theta web has one class in the B2-web space of the plane, whatever over and under marks its
edges carry.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem mk_thetaWeb_eq (q : Rˣ) (β : ℂ → ℕ) (o o' : Fin 3 × Bool → Bool) :
    (Submodule.Quotient.mk (.single ⟨_, isB2Web_thetaWeb o β⟩ 1) :
      Kuperberg.B2WebSpace 𝓘(ℝ, ℂ) R q ∅ β) =
      Submodule.Quotient.mk (.single ⟨_, isB2Web_thetaWeb o' β⟩ 1) :=
  (Submodule.Quotient.eq _).2
    (Submodule.subset_span (Or.inl ⟨_, _, isotopic_thetaWeb o o', rfl⟩))

end WebQuotient

/-- A point of `D` in the disc that is not a vertex lies on a cell.
Catalogue: qt-def-kauffman-bracket-skein-module-5. -/
private theorem exists_cell_of_mem {Λ : Type*} {τ : Λ → Λ} {D : WithCrossings I M τ} {x : M}
    (hx : x ∈ D.support) (hV : x ∉ D.V) : ∃ c t, t ∈ D.dom c ∧ D.path c t = x := by
  rcases (show x ∈ D.V ∪ ⋃ c, D.path c '' D.dom c from hx) with hx | hx
  · exact absurd hx hV
  · obtain ⟨c, t, ht, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨c, t, ht, rfl⟩

/-- A base point of a diagram is the end of some edge.
Catalogue: qt-def-a2-web-kuperberg-sl3-spider-diagram. -/
private theorem exists_endPt_eq {Λ : Type*} {τ : Λ → Λ} {D : WithCrossings I M τ} {b : M}
    (hb : b ∈ D.V ∩ I.boundary M) : ∃ p, D.endPt p = b := by
  have h1 := D.valence_ext b hb.1 hb.2
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 (h1 ▸ one_pos)).1
  exact ⟨p, hp⟩

/-- A trivial circle is not an arc picture: its strands in the disc never reach the rim, so the
circle of T2 is never a smoothing of T1.
Catalogue: qt-def-kauffman-bracket-skein-module-5. -/
theorem IsBlob.not_isArcs {Λ : Type*} {τ : Λ → Λ} {φ : ℂ → M} {D : WithCrossings I M τ}
    (h : D.IsBlob φ 0 0 0) : ¬ D.IsArcs φ := by
  rintro ⟨hV, hR⟩
  obtain ⟨-, -, hr, hc⟩ := h
  obtain ⟨x, hxS, hxK⟩ := hc.nonempty
  have hxV : x ∉ D.V := fun hxV => (Set.eq_empty_iff_forall_notMem.1 hV) x ⟨hxV, hxK⟩
  obtain ⟨c, t, ht, rfl⟩ := exists_cell_of_mem hxS hxV
  obtain ⟨y, hy, c', t', hpath, S, -, -, hb, hS⟩ := hR c t ht hxK
  obtain ⟨c'', t'', ht'', -, heq⟩ := hS _ hb
  have he : D.path c'' t'' = D.path c' t' :=
    congrArg (Quot.lift (fun a => D.path a.1 a.2) fun _ _ hab => hab.2.2.1) heq
  have hys : y ∈ D.support ∩ φ '' sphere 0 1 :=
    ⟨Or.inr (Set.mem_iUnion.2 ⟨c'', t'', ht'', he.trans hpath⟩), hy⟩
  rw [Set.encard_eq_zero.1 hr] at hys
  exact hys

/-- A circle picture carries one label: the circle relations T1 (label `1`) and T2 (label `2`)
of the B2 space never apply to the same circle.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem IsBlob.eq_of_labelOn {Λ : Type*} {τ : Λ → Λ} {φ : ℂ → M} {D : WithCrossings I M τ}
    {l l' : Λ} (h : D.IsBlob φ 0 0 0) (hl : LabelOn (φ '' closedBall 0 1) D l)
    (hl' : LabelOn (φ '' closedBall 0 1) D l') : l = l' := by
  obtain ⟨hv, -, -, hc⟩ := h
  obtain ⟨x, hxS, hxK⟩ := hc.nonempty
  have hV : D.V ∩ φ '' closedBall 0 1 = ∅ :=
    (Set.ncard_eq_zero (D.finite_V.subset inter_subset_left)).1 hv
  have hxV : x ∉ D.V := fun hxV => (Set.eq_empty_iff_forall_notMem.1 hV) x ⟨hxV, hxK⟩
  obtain ⟨c, t, ht, rfl⟩ := exists_cell_of_mem hxS hxV
  rw [← hl c t ht hxK, ← hl' c t ht hxK]

/-- Distinct ends reach a common rim point only as the two ends of one edge lying wholly in
`φ(D̄²)`: an edge leaving the disc (the loop of a kink, a leg leaving and re-entering) attaches
each of its rim points to one of its ends only.
Catalogue: qt-def-kauffman-bracket-skein-module-5. -/
theorem EndReaches.eq_of_ne {Λ : Type*} {τ : Λ → Λ} {φ : ℂ → M} {D : WithCrossings I M τ}
    {p q : Fin D.nE × Bool} {y : M} (hV : Disjoint D.V (φ '' sphere 0 1))
    (hy : y ∈ φ '' sphere 0 1) (hp : D.EndReaches φ p y) (hq : D.EndReaches φ q y)
    (hpq : p ≠ q) : q.1 = p.1 ∧ D.edge p.1 '' Icc 0 1 ⊆ φ '' closedBall 0 1 := by
  obtain ⟨t, ht, hty, hts⟩ := hp
  obtain ⟨s, hs, hsy, hss⟩ := hq
  have hyV : y ∉ D.V := fun h => Set.disjoint_left.1 hV h hy
  have hIoo : ∀ (i : Fin D.nE) (u : ℝ), u ∈ Icc (0 : ℝ) 1 → D.edge i u = y →
      u ∈ Ioo (0 : ℝ) 1 := by
    intro i u hu hu'
    refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
    · rintro rfl
      exact hyV (hu' ▸ by
        simpa only [Bool.false_eq_true, ↓reduceIte] using D.edge_end_mem i false)
    · rintro rfl
      exact hyV (hu' ▸ by
        simpa only [↓reduceIte] using D.edge_end_mem i true)
  obtain ⟨h1, rfl⟩ := D.cell_inj (.inl p.1) (.inl q.1) t s (hIoo _ _ ht hty) (hIoo _ _ hs hsy)
    (by simp only [Sum.elim_inl, hty, hsy])
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  obtain rfl : i = j := Sum.inl.inj h1
  have hbc : b ≠ c := fun h => hpq (by rw [h])
  refine ⟨rfl, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rcases le_total u t with hut | htu <;> cases b <;> cases c <;> simp only [ne_eq,
    not_true_eq_false] at hbc
  · exact hts ⟨u, Set.mem_uIcc.2 (Or.inl ⟨hu.1, hut⟩), rfl⟩
  · exact hss ⟨u, Set.mem_uIcc.2 (Or.inl ⟨hu.1, hut⟩), rfl⟩
  · exact hss ⟨u, Set.mem_uIcc.2 (Or.inr ⟨htu, hu.2⟩), rfl⟩
  · exact hts ⟨u, Set.mem_uIcc.2 (Or.inr ⟨htu, hu.2⟩), rfl⟩

/-- T1 at a crossing with a loop edge (a kink): distinct ends whose edges leave `φ(D̄²)` reach
distinct rim points, so a smoothing joins each rim point to one other rim point only.
Catalogue: qt-def-kauffman-bracket-skein-module-5. -/
theorem EndReaches.ne_of_ne {Λ : Type*} {τ : Λ → Λ} {φ : ℂ → M} {D : WithCrossings I M τ}
    {p q : Fin D.nE × Bool} {y z : M} (hV : Disjoint D.V (φ '' sphere 0 1))
    (hy : y ∈ φ '' sphere 0 1) (hout : ¬ D.edge p.1 '' Icc 0 1 ⊆ φ '' closedBall 0 1)
    (hp : D.EndReaches φ p y) (hq : D.EndReaches φ q z) (hpq : p ≠ q) : y ≠ z := by
  rintro rfl
  exact hout (EndReaches.eq_of_ne hV hy hp hq hpq).2

/-- B2 pairing is read at one vertex: if the rim point `y` is reached from the end `p` whose edge
leaves `φ(D̄²)`, every rim point vertex-paired with `y` is reached from an end at `p`'s vertex.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem VertexPaired.exists_endPt_eq {Λ : Type*} {τ : Λ → Λ} {φ : ℂ → M}
    {D : WithCrossings I M τ} {p : Fin D.nE × Bool} {y z : M}
    (hV : Disjoint D.V (φ '' sphere 0 1)) (hy : y ∈ φ '' sphere 0 1)
    (hp : D.EndReaches φ p y) (hout : ¬ D.edge p.1 '' Icc 0 1 ⊆ φ '' closedBall 0 1)
    (h : D.VertexPaired φ y z) : ∃ q, D.endPt q = D.endPt p ∧ D.EndReaches φ q z := by
  obtain ⟨p', q, -, hq, hp', hqz⟩ := h
  obtain rfl : p' = p := by
    by_contra hne
    exact hout (EndReaches.eq_of_ne hV hy hp hp' (Ne.symm hne)).2
  exact ⟨q, hq, hqz⟩

/-- B2 pairing on a re-entrant leg (the theta web around its double edge): the rim points reached
from the two ends of an edge that joins distinct vertices and leaves `φ(D̄²)` are not
vertex-paired, so a T6 or T6' arc picture never has to join them.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem VertexPaired.not_of_edge {Λ : Type*} {τ : Λ → Λ} {φ : ℂ → M} {D : WithCrossings I M τ}
    {ℓ : Fin D.nE} {y z : M} (hV : Disjoint D.V (φ '' sphere 0 1)) (hy : y ∈ φ '' sphere 0 1)
    (hz : z ∈ φ '' sphere 0 1) (hℓ : D.edge ℓ 0 ≠ D.edge ℓ 1)
    (hout : ¬ D.edge ℓ '' Icc 0 1 ⊆ φ '' closedBall 0 1) (hy' : D.EndReaches φ (ℓ, false) y)
    (hz' : D.EndReaches φ (ℓ, true) z) : ¬ D.VertexPaired φ y z := by
  intro h
  obtain ⟨q, hq, hqz⟩ := VertexPaired.exists_endPt_eq hV hy hy' hout h
  obtain rfl : q = (ℓ, true) := by
    by_contra hne
    exact hout (EndReaches.eq_of_ne hV hz hz' hqz (Ne.symm hne)).2
  exact hℓ (by simpa only [endPt, Bool.false_eq_true, ↓reduceIte] using hq.symm)

/-- A point of a cell that is not a vertex is a point of the open cell.
Catalogue: qt-def-kauffman-bracket-skein-module-5. -/
private theorem exists_open_param {Λ : Type*} {τ : Λ → Λ} {D : WithCrossings I M τ} {y : M}
    {c : Fin D.nE ⊕ Fin D.nC} {u : ℝ} (hyV : y ∉ D.V) (hu : u ∈ D.dom c) (hcu : D.path c u = y) :
    ∃ u' ∈ Sum.elim (fun _ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ Ico (0 : ℝ) 1) c, D.path c u' = y := by
  rcases c with i | j
  · refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, hcu⟩
    · rintro rfl
      exact hyV (hcu ▸ D.edge_end_mem i false)
    · rintro rfl
      exact hyV (hcu ▸ D.edge_end_mem i true)
  · refine ⟨Int.fract u, ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩
    rw [← hcu, Int.fract, ← mul_one (⌊u⌋ : ℝ)]
    exact (D.periodic_loop j).sub_int_mul_eq _

/-- Each cell of a diagram is compact.
Catalogue: qt-def-kauffman-bracket-skein-module-5. -/
private theorem isCompact_path {Λ : Type*} {τ : Λ → Λ} (D : WithCrossings I M τ)
    (c : Fin D.nE ⊕ Fin D.nC) : IsCompact (D.path c '' D.dom c) := by
  rcases c with i | j
  · exact isCompact_Icc.image_of_continuousOn (D.contMDiffOn_edge i).continuousOn
  · show IsCompact (D.loop j '' univ)
    rw [image_univ, ← (D.periodic_loop j).image_Icc one_pos 0]
    exact isCompact_Icc.image (D.contMDiff_loop j).continuous

/-- Rim transversality: a cell through a rim point that is not a vertex leaves `φ(D̄²)`, so no
cell lies in the closed disc touching the rim from inside (a tangent circle or a tangent edge).
Catalogue: qt-def-sl3-web-skein-space-kuperberg-relations. -/
theorem RimTransverse.not_subset_closedBall [T2Space M] {Λ : Type*} {τ : Λ → Λ} {φ : ℂ → M}
    {D : WithCrossings I M τ} {c : Fin D.nE ⊕ Fin D.nC} {s : ℝ} {y : M}
    (hT : D.RimTransverse φ) (hy : y ∈ φ '' sphere 0 1) (hyV : y ∉ D.V) (hs : s ∈ D.dom c)
    (hcs : D.path c s = y) : ¬ D.path c '' D.dom c ⊆ φ '' closedBall 0 1 := by
  intro hsub
  set K : Set M := D.V ∪ ⋃ c' : {c' // c' ≠ c}, D.path c'.1 '' D.dom c'.1 with hK
  have hKc : IsClosed K :=
    D.finite_V.isClosed.union (isClosed_iUnion_of_finite fun c' => (isCompact_path D c'.1).isClosed)
  have hsK : D.support \ φ '' closedBall 0 1 ⊆ K := by
    rintro x ⟨hx | hx, hxB⟩
    · exact Or.inl hx
    · obtain ⟨c', hc'⟩ := mem_iUnion.1 hx
      by_cases h : c' = c
      · exact absurd (hsub (h ▸ hc')) hxB
      · exact Or.inr (mem_iUnion.2 ⟨⟨c', h⟩, hc'⟩)
  have hyK : y ∈ K := closure_minimal hsK hKc
    (hT y ⟨Or.inr (mem_iUnion.2 ⟨c, s, hs, hcs⟩), hy⟩).2
  rcases hyK with hyK | hyK
  · exact hyV hyK
  · obtain ⟨⟨c', hc'⟩, u, hu, hcu⟩ := mem_iUnion.1 hyK
    obtain ⟨u', hu', hcu'⟩ := exists_open_param hyV hu hcu
    obtain ⟨s', hs', hcs'⟩ := exists_open_param hyV hs hcs
    exact hc' (D.cell_inj c' c u' s' hu' hs' (hcu'.trans hcs'.symm)).1

/-- In a transverse disc a rim point is reached (`EndReaches`) from at most one edge end:
`EndReaches.eq_of_ne` without the hypothesis that the edge leaves the disc.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem EndReaches.eq_of_rimTransverse [T2Space M] {Λ : Type*} {τ : Λ → Λ} {φ : ℂ → M}
    {D : WithCrossings I M τ} {p q : Fin D.nE × Bool} {y : M} (hT : D.RimTransverse φ)
    (hV : Disjoint D.V (φ '' sphere 0 1)) (hy : y ∈ φ '' sphere 0 1) (hp : D.EndReaches φ p y)
    (hq : D.EndReaches φ q y) : p = q := by
  by_contra hpq
  obtain ⟨t, ht, hty, -⟩ := id hp
  exact hT.not_subset_closedBall (c := .inl p.1) hy (fun h => disjoint_left.1 hV h hy) ht hty
    (EndReaches.eq_of_ne hV hy hp hq hpq).2

/-- Through a relation disc (`AgreeOffDisc`), a rim point of the first web is reached from at most
one edge end, so a tangent cell cannot attach a rim point to two ends.
Catalogue: qt-def-sl3-web-skein-space-kuperberg-relations. -/
theorem EndReaches.eq_of_agreeOffDisc [T2Space M] {Λ : Type*} {τ : Λ → Λ} {φ : ℂ → M}
    {D D' : WithCrossings I M τ} {p q : Fin D.nE × Bool} {y : M} (h : AgreeOffDisc φ D D')
    (hy : y ∈ φ '' sphere 0 1) (hp : D.EndReaches φ p y) (hq : D.EndReaches φ q y) : p = q :=
  EndReaches.eq_of_rimTransverse h.2.2.2.2.2.1 h.2.2.1 hy hp hq

/-- Through a relation disc (`AgreeOffDisc`), no cell of the second web (an arc picture) through a
rim point that is not one of its vertices lies in `φ(D̄²)`: a circle in the disc touching the rim
from inside, the arc picture of a false bigon instance, is excluded.
Catalogue: qt-def-sl3-web-skein-space-kuperberg-relations. -/
theorem AgreeOffDisc.not_subset_closedBall [T2Space M] {Λ : Type*} {τ : Λ → Λ} {φ : ℂ → M}
    {D D' : WithCrossings I M τ} {c : Fin D'.nE ⊕ Fin D'.nC} {s : ℝ} {y : M}
    (h : AgreeOffDisc φ D D') (hy : y ∈ φ '' sphere 0 1) (hyV : y ∉ D'.V) (hs : s ∈ D'.dom c)
    (hcs : D'.path c s = y) : ¬ D'.path c '' D'.dom c ⊆ φ '' closedBall 0 1 :=
  h.2.2.2.2.2.2.not_subset_closedBall hy hyV hs hcs

/-- B2 pairing in a relation disc is read at one vertex: for the second web `D` of an
`AgreeOffDisc` (the web `W` of T6'), if the rim point `y` is reached from the end `p`, every rim
point vertex-paired with `y` is reached from an end at `p`'s vertex (`exists_endPt_eq` without the
hypothesis that the edge leaves the disc).
Catalogue: qt-def-extended-b2-web-family-with-the-t6-relation-and-rule-s6. -/
theorem VertexPaired.exists_endPt_eq_of_agreeOffDisc [T2Space M] {Λ : Type*} {τ : Λ → Λ}
    {φ : ℂ → M} {D' D : WithCrossings I M τ} {p : Fin D.nE × Bool} {y z : M}
    (h : AgreeOffDisc φ D' D) (hV : Disjoint D.V (φ '' sphere 0 1)) (hy : y ∈ φ '' sphere 0 1)
    (hp : D.EndReaches φ p y) (hyz : D.VertexPaired φ y z) :
    ∃ q, D.endPt q = D.endPt p ∧ D.EndReaches φ q z := by
  obtain ⟨p', q, -, hq, hp', hqz⟩ := hyz
  obtain rfl : p' = p := EndReaches.eq_of_rimTransverse h.2.2.2.2.2.2 hV hy hp' hp
  exact ⟨q, hq, hqz⟩

/-- A closed crossing-free A1-web has no edges, so it is a disjoint union of circles.
Catalogue: qt-def-a1-web-kuperberg-sl2-spider-diagram. -/
theorem IsA1Web.nE_eq_zero {D : WithCrossings I M (id : Unit → Unit)} (h : D.IsA1Web ∅)
    (hX : D.X = ∅) : D.nE = 0 := by
  have hV : D.V = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv => ?_
    by_cases hb : v ∈ I.boundary M
    · have h' : v ∈ D.V ∩ I.boundary M := ⟨hv, hb⟩
      rw [h.1] at h'
      exact h'
    · have h' : v ∈ D.V \ I.boundary M := ⟨hv, hb⟩
      rw [h.2, hX] at h'
      exact h'
  by_contra hn
  have h' := D.edge_end_mem ⟨0, Nat.pos_of_ne_zero hn⟩ true
  rw [hV] at h'
  exact h'

/-- Every internal vertex of an A1-web is `4`-valent (a crossing).
Catalogue: qt-def-a1-web-kuperberg-sl2-spider-diagram. -/
theorem IsA1Web.valence_eq_four {D : WithCrossings I M (id : Unit → Unit)} {B : Set M}
    (h : D.IsA1Web B) {v : M} (hv : v ∈ D.V) (hb : v ∉ I.boundary M) : D.valence v = 4 := by
  classical
  have hx : v ∈ D.X := by rw [← h.2]; exact ⟨hv, hb⟩
  have h1 := D.card_strand v hx true
  have h2 := D.card_strand v hx false
  simp only [ManifoldGraph.valence, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1 h2 ⊢
  rw [← Finset.card_filter_add_card_filter_not (fun p => D.over p = true),
    Finset.filter_filter, Finset.filter_filter]
  simp only [Bool.not_eq_true]
  rw [h1, h2]

/-- Test (marking convention): at a base point marked `+1` the external edge points into the
surface, i.e. is oriented away from its end at the base point.
Catalogue: qt-def-a2-web-kuperberg-sl3-spider-diagram. -/
theorem IsA2Web.label_inward {D : WithCrossings I M (Neg.neg : SignType → SignType)} {B : Set M}
    {ε : M → SignType} (h : D.IsA2Web B ε) (p : Fin D.nE × Bool) (hp : D.endPt p ∈ B)
    (h1 : ε (D.endPt p) = 1) : D.label (.inl p.1) (!p.2) = 1 := by
  rw [D.label_not, h.2.2.1 p hp, h1]
  rfl

/-- At an internal vertex of an A2-web that is not a crossing, all edge ends point the same way
(a sink or a source).
Catalogue: qt-def-a2-web-kuperberg-sl3-spider-diagram. -/
theorem IsA2Web.label_eq_of_notMem_X {D : WithCrossings I M (Neg.neg : SignType → SignType)}
    {B : Set M} {ε : M → SignType} (h : D.IsA2Web B ε) {p q : Fin D.nE × Bool}
    (hb : D.endPt p ∉ I.boundary M) (hX : D.endPt p ∉ D.X) (hq : D.endPt q = D.endPt p) :
    D.label (.inl q.1) q.2 = D.label (.inl p.1) p.2 := by
  rcases h.2.2.2 _ ⟨D.edge_end_mem p.1 p.2, hb⟩ with hx | ⟨-, s, hs⟩
  · exact absurd hx hX
  · rw [hs q hq, hs p rfl]

/-- Degenerate: a base point marked `0` admits no A2-web (its edge end would carry label `0`).
Catalogue: qt-def-a2-web-kuperberg-sl3-spider-diagram. -/
theorem IsA2Web.not_of_eq_zero {D : WithCrossings I M (Neg.neg : SignType → SignType)}
    {B : Set M} {ε : M → SignType} (hε : ∃ b ∈ B, ε b = 0) : ¬ D.IsA2Web B ε := by
  rintro ⟨hB, hl, hε', -⟩
  obtain ⟨b, hb, h0⟩ := hε
  obtain ⟨p, hp⟩ := exists_endPt_eq (hB ▸ hb : b ∈ D.V ∩ I.boundary M)
  have h := hε' p (hp ▸ hb)
  rw [hp, h0, neg_zero] at h
  exact hl _ _ h

/-- Every internal vertex of a B2-web has a double end (no vertex of three single edges).
Catalogue: qt-def-b2-web-kuperberg-spider-for-b2-c2. -/
theorem IsB2Web.exists_double {D : WithCrossings I M (id : ℕ → ℕ)} {B : Set M} {β : M → ℕ}
    (h : D.IsB2Web B β) {v : M} (hv : v ∈ D.V \ I.boundary M) :
    ∃ p, D.endPt p = v ∧ D.label (.inl p.1) p.2 = 2 := by
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_eq_one_iff_unique.1 (h.2.2.2.2 v hv).2).2
  exact ⟨p, hp⟩

/-- Every internal vertex of a B2-web has exactly two single ends.
Catalogue: qt-def-b2-web-kuperberg-spider-for-b2-c2. -/
theorem IsB2Web.card_single {D : WithCrossings I M (id : ℕ → ℕ)} {B : Set M} {β : M → ℕ}
    (h : D.IsB2Web B β) {v : M} (hv : v ∈ D.V \ I.boundary M) :
    Nat.card {p // D.endPt p = v ∧ D.label (.inl p.1) p.2 = 1} = 2 := by
  classical
  obtain ⟨h3, h2⟩ := h.2.2.2.2 v hv
  simp only [ManifoldGraph.valence, endPt, Nat.card_eq_fintype_card, Fintype.card_subtype]
    at h3 h2 ⊢
  rw [← Finset.card_filter_add_card_filter_not (fun p => D.label (.inl p.1) p.2 = 2),
    Finset.filter_filter, Finset.filter_filter, h2] at h3
  have hs : (Finset.univ.filter fun p : Fin D.nE × Bool =>
      D.edge p.1 (if p.2 then 1 else 0) = v ∧ ¬ D.label (.inl p.1) p.2 = 2) =
      Finset.univ.filter fun p => D.edge p.1 (if p.2 then 1 else 0) = v ∧
        D.label (.inl p.1) p.2 = 1 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h.2.2.1 (.inl p.1) p.2 with h1 | h1 <;>
      simp only [h1, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, not_false_eq_true,
        not_true_eq_false, and_true, and_false]
  rw [hs] at h3
  omega

/-- Degenerate: a base point labeled neither `1` nor `2` admits no B2-web.
Catalogue: qt-def-b2-web-kuperberg-spider-for-b2-c2. -/
theorem IsB2Web.not_of_notMem {D : WithCrossings I M (id : ℕ → ℕ)} {B : Set M} {β : M → ℕ}
    (hβ : ∃ b ∈ B, β b ∉ ({1, 2} : Set ℕ)) : ¬ D.IsB2Web B β := by
  rintro ⟨-, hB, hl, hβ', -⟩
  obtain ⟨b, hb, hb2⟩ := hβ
  obtain ⟨p, hp⟩ := exists_endPt_eq (hB ▸ hb : b ∈ D.V ∩ I.boundary M)
  have h := hβ' p (hp ▸ hb)
  rw [hp] at h
  rcases hl (.inl p.1) p.2 with h1 | h1 <;> exact hb2 (by
    rw [← h, h1]
    simp only [mem_insert_iff, mem_singleton_iff, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one,
      or_false, or_true])

/-- B2-webs are extended B2-webs.
Catalogue: qt-def-extended-b2-web-family-with-the-t6-relation-and-rule-s6. -/
theorem IsB2Web.isB2ExtWeb {D : WithCrossings I M (id : ℕ → ℕ)} {B : Set M} {β : M → ℕ}
    (h : D.IsB2Web B β) : D.IsB2ExtWeb B β :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun v hv => Or.inl (h.2.2.2.2 v hv)⟩

/-- An extended B2-web with a `4`-valent internal vertex is not a B2-web.
Catalogue: qt-def-extended-b2-web-family-with-the-t6-relation-and-rule-s6. -/
theorem not_isB2Web_of_valence_eq_four {D : WithCrossings I M (id : ℕ → ℕ)} {B : Set M}
    {β : M → ℕ} {v : M} (hv : v ∈ D.V \ I.boundary M) (h4 : D.valence v = 4) :
    ¬ D.IsB2Web B β := fun h => by
  have h3 := (h.2.2.2.2 v hv).1
  omega

/-- In `ℂ` with the identity disc, the frame `(1, i)` at `0` has sign `1` and not sign `-1`: this
rules out both the always-False and the always-True value of `FrameSign`.
Catalogue: qt-def-kauffman-bracket-skein-module-5. -/
theorem frameSign_test_id :
    FrameSign 𝓘(ℝ, ℂ) (id : ℂ → ℂ) 0 1 Complex.I 1 ∧
      ¬ FrameSign 𝓘(ℝ, ℂ) (id : ℂ → ℂ) 0 1 Complex.I (-1) := by
  refine ⟨⟨0, (1 : ℂ), Complex.I, rfl, by rw [mfderiv_id]; rfl, by rw [mfderiv_id]; rfl,
    by simp⟩, ?_⟩
  rintro ⟨z, a, b, -, ha, hb, hs⟩
  simp only [mfderiv_id, ContinuousLinearMap.coe_id', id_eq] at ha hb
  subst ha hb
  simp at hs

end LabeledManifoldGraph.WithCrossings

namespace Kuperberg

section A2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [Fact (Module.finrank ℝ E = 2)] {R : Type*} [Ring R] {t : Rˣ}
  {o : ManifoldOrientation I M} {B : Set M} {ε : M → SignType}

/-- T1, T2: a trivial oriented circle is `q + 1 + q⁻¹`.
Catalogue: qt-def-sl3-web-skein-space-kuperberg-relations. -/
theorem mk_circle {φ : ℂ → M} {D D' : Subtype (IsA2Web (I := I) B ε)}
    (hφ : IsOrientedEmbeddedDisc o φ) (h : AgreeOffDisc φ D.1 D'.1) (hD : IsBlob φ D.1 0 0 0)
    (hD' : D'.1.support ∩ φ '' closedBall 0 1 = ∅) :
    (Submodule.Quotient.mk (.single D 1) : A2WebSpace I R t o B ε) =
      ((t : R) ^ 6 + 1 + (↑t⁻¹ : R) ^ 6) • Submodule.Quotient.mk (.single D' 1) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  exact Submodule.subset_span (Or.inr (Or.inl (Or.inl (Or.inl ⟨φ, D, D', hφ, h, hD, hD', rfl⟩))))

/-- T3: a bigon is `-(q^{1/2} + q^{-1/2})` times an arc.
Catalogue: qt-def-sl3-web-skein-space-kuperberg-relations. -/
theorem mk_bigon {φ : ℂ → M} {D D' : Subtype (IsA2Web (I := I) B ε)}
    (hφ : IsOrientedEmbeddedDisc o φ) (h : AgreeOffDisc φ D.1 D'.1) (hD : IsBlob φ D.1 2 0 2) (hD' : IsArcs φ D'.1) :
    (Submodule.Quotient.mk (.single D 1) : A2WebSpace I R t o B ε) =
      -((t : R) ^ 3 + (↑t⁻¹ : R) ^ 3) • Submodule.Quotient.mk (.single D' 1) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_neg, sub_neg_eq_add]
  exact Submodule.subset_span (Or.inr (Or.inl (Or.inl (Or.inr ⟨φ, D, D', hφ, h, hD, hD', rfl⟩))))

/-- T5, T6: a crossing of sign `s` (`s = 1`: right-handed) is `q^{-s/3}` times its smoothing plus
`q^{s/6}` times its H-web.
Catalogue: qt-def-sl3-web-skein-space-kuperberg-relations. -/
theorem mk_crossing {φ : ℂ → M} {D D₁ D₂ : Subtype (IsA2Web (I := I) B ε)} {s : SignType}
    (hφ : IsOrientedEmbeddedDisc o φ) (h₁ : AgreeOffDisc φ D.1 D₁.1) (h₂ : AgreeOffDisc φ D.1 D₂.1)
    (hD : IsBlob φ D.1 1 1 4) (hs : CrossingSign φ D.1 s) (hD₁ : IsArcs φ D₁.1)
    (hD₂ : IsBlob φ D₂.1 2 0 4) :
    (Submodule.Quotient.mk (.single D 1) : A2WebSpace I R t o B ε) =
      (↑(t ^ (-2 * (s : ℤ))) : R) • Submodule.Quotient.mk (.single D₁ 1) +
        (↑(t ^ (s : ℤ)) : R) • Submodule.Quotient.mk (.single D₂ 1) := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.eq, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, sub_add_eq_sub_sub]
  exact Submodule.subset_span
    (Or.inr (Or.inr ⟨φ, D, D₁, D₂, s, hφ, h₁, h₂, hD, hs, hD₁, hD₂, rfl⟩))

omit [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] in
/-- The two pictures of the crossing relation are distinct webs: the smoothing has no vertex in
the disc, the H-web two.
Catalogue: qt-def-sl3-web-skein-space-kuperberg-relations. -/
theorem crossing_pictures_ne {φ : ℂ → M} {D₁ D₂ : Subtype (IsA2Web (I := I) B ε)}
    (hD₁ : IsArcs φ D₁.1) (hD₂ : IsBlob φ D₂.1 2 0 4) : D₁ ≠ D₂ := by
  rintro rfl
  have h := hD₂.1
  rw [hD₁.1, Set.ncard_empty] at h
  exact two_ne_zero h.symm

/-- Degenerate: a base point marked `0` admits no A2-web, and the A2-web space is zero.
Catalogue: qt-def-sl3-web-skein-space-kuperberg-relations. -/
theorem subsingleton_a2WebSpace (hε : ∃ b ∈ B, ε b = 0) :
    Subsingleton (A2WebSpace I R t o B ε) := by
  have : IsEmpty (Subtype (IsA2Web (I := I) B ε)) := ⟨fun D => IsA2Web.not_of_eq_zero hε D.2⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Subsingleton.elim x y]

end A2

section B2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {R : Type*} [Ring R] {q : Rˣ} {B : Set M} {β : M → ℕ}

/-- A trivial single circle is `-(q² + q + q⁻¹ + q⁻²)`.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem mk_single_circle {φ : ℂ → M} {D D' : Subtype (IsB2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (h : AgreeOffDisc φ D.1 D'.1)
    (hD : IsBlob φ D.1 0 0 0) (hl : LabelOn (φ '' closedBall 0 1) D.1 1)
    (hD' : D'.1.support ∩ φ '' closedBall 0 1 = ∅) :
    (Submodule.Quotient.mk (.single D 1) : B2WebSpace I R q B β) =
      -((q : R) ^ 2 + q + ↑q⁻¹ + ↑q⁻¹ ^ 2) • Submodule.Quotient.mk (.single D' 1) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  exact Submodule.subset_span
    (Or.inr (Or.inl (Or.inl (Or.inl ⟨φ, D, D', 1, hφ, h, hD, hl, hD', by rw [if_pos rfl]⟩))))

/-- A monogon in a transverse disc with no vertex on the rim and `3`-valent vertices is `0`.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem mk_monogon {φ : ℂ → M} {D : Subtype (IsB2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (hT : D.1.RimTransverse φ)
    (hV : Disjoint D.1.V (φ '' sphere 0 1))
    (h3 : ∀ v ∈ D.1.V ∩ φ '' closedBall 0 1, D.1.valence v = 3) (hD : IsBlob φ D.1 1 0 1) :
    (Submodule.Quotient.mk (.single D 1) : B2WebSpace I R q B β) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span
    (Or.inr (Or.inl (Or.inl (Or.inr ⟨φ, D, hφ, hT, hV, h3, Or.inl hD, rfl⟩))))

/-- Every T1–T5 relation is a two-term combination `D ∓ c D'` (circle, bigon) or a single web `D`
(monogon, triangle) through a disc with no vertex of `D` on the rim and every vertex of `D` in
`φ(D̄²)` `3`-valent. So the single-web clause never fires at a `4`-valent vertex of an extended
web (the figure-eight with its vertex on the rim and one loop in the disc).
Catalogue: qt-def-extended-b2-web-family-with-the-t6-relation-and-rule-s6. -/
theorem valence_eq_three_of_mem_b2Relations {P : WithCrossings I M (id : ℕ → ℕ) → Prop}
    {x : Subtype P →₀ R} (hx : x ∈ b2Relations I R q P) :
    (∃ (D D' : Subtype P) (c : R),
        x = .single D 1 - .single D' c ∨ x = .single D 1 + .single D' c) ∨
      ∃ (φ : ℂ → M) (D : Subtype P), Disjoint D.1.V (φ '' sphere 0 1) ∧
        (∀ v ∈ D.1.V ∩ φ '' closedBall 0 1, D.1.valence v = 3) ∧ x = .single D 1 := by
  rcases hx with (⟨-, D, D', -, -, -, -, -, -, -, rfl⟩ | ⟨φ, D, -, -, hV, h3, -, rfl⟩) |
      ⟨-, D, D', -, -, -, -, -, -, rfl⟩
  · exact Or.inl ⟨D, D', _, Or.inl rfl⟩
  · exact Or.inr ⟨φ, D, hV, h3, rfl⟩
  · exact Or.inl ⟨D, D', _, Or.inr rfl⟩

/-- for double-edge webs `W₀`, `W₁` with different vertex pairings of the four rim points and
the arcs `A₀`, `A₁` with the same pairings, `W₀ - W₁ = A₀ - A₁`.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem mk_square {φ : ℂ → M} {W₀ W₁ A₀ A₁ : Subtype (IsB2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (h₁ : AgreeOffDisc φ W₀.1 W₁.1)
    (h₂ : AgreeOffDisc φ W₀.1 A₀.1) (h₃ : AgreeOffDisc φ W₀.1 A₁.1) (hW₀ : IsBlob φ W₀.1 2 0 4)
    (hW₁ : IsBlob φ W₁.1 2 0 4) (hl : LabelOn (φ '' sphere 0 1) W₀.1 1) (hA₀ : IsArcs φ A₀.1)
    (hA₁ : IsArcs φ A₁.1) (hp : ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1,
      (W₀.1.VertexPaired φ y z ↔ A₀.1.RimJoined φ y z) ∧
        (W₁.1.VertexPaired φ y z ↔ A₁.1.RimJoined φ y z))
    (hne : ∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      W₀.1.VertexPaired φ y z ∧ ¬ W₁.1.VertexPaired φ y z) :
    (Submodule.Quotient.mk (.single W₀ 1) : B2WebSpace I R q B β) -
      Submodule.Quotient.mk (.single W₁ 1) =
      Submodule.Quotient.mk (.single A₀ 1) - Submodule.Quotient.mk (.single A₁ 1) := by
  rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  have he : Finsupp.single W₀ (1 : R) - .single W₁ 1 - (.single A₀ 1 - .single A₁ 1) =
      .single W₀ 1 - .single W₁ 1 - .single A₀ 1 + .single A₁ 1 := by abel
  rw [he]
  exact Submodule.subset_span (Or.inr (Or.inr
    ⟨φ, W₀, W₁, A₀, A₁, hφ, h₁, h₂, h₃, hW₀, hW₁, hl, hA₀, hA₁, hp, hne, rfl⟩))

/-- Degenerate: base points off `∂M` or labeled neither `1` nor `2` carry no B2-web, and the
B2-web space is zero.
Catalogue: qt-def-b2-web-skein-space-kuperberg-relations. -/
theorem subsingleton_b2WebSpace
    (h : ¬ B ⊆ I.boundary M ∨ ∃ b ∈ B, β b ∉ ({1, 2} : Set ℕ)) :
    Subsingleton (B2WebSpace I R q B β) := by
  have : IsEmpty (Subtype (IsB2Web (I := I) B β)) := ⟨fun D => h.elim
    (fun hB => hB fun x hx => by rw [← D.2.2.1] at hx; exact hx.2)
    (fun hβ => IsB2Web.not_of_notMem hβ D.2)⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Subsingleton.elim x y]

end B2

end Kuperberg

