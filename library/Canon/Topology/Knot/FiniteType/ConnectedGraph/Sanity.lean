import Canon.Topology.Knot.FiniteType.ConnectedGraph
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing.FramingFreeEmbedding.Canonical
import Canon.Lemmas.ComplementaryLemmas.ThetaGraph

open JacobiDiagram (HalfEdge)
open JacobiDiagram UniTrivalentSpace

namespace ConnectedGraphSanity

theorem mem_ends_iff {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (e : HalfEdge X Y) :
    e ∈ D.ends ↔ D.pair e ≠ e := by
  rw [Ne, D.pair_eq_self, not_not]

theorem pair_mem' {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) {e : HalfEdge X Y}
    (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
  rw [mem_ends_iff, D.pair_pair]; exact fun h => (mem_ends_iff D e).1 he h.symm

theorem ends_of_isRelabel {X : TangleSkeleton} {Y : Type*} {σ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') : D'.ends = D.ends.map σ.toEmbedding := by
  ext x
  rw [Finset.mem_map_equiv, mem_ends_iff, mem_ends_iff]
  have hx := h (σ.symm x)
  rw [σ.apply_symm_apply] at hx
  rw [hx, Ne, Ne, ← σ.eq_symm_apply]

theorem card_ends_of_isRelabel {X : TangleSkeleton} {Y : Type*} {σ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') : D'.ends.card = D.ends.card := by
  rw [ends_of_isRelabel h, Finset.card_map]

theorem noFoot (j : Fin (TangleSkeleton.twist 0).circles ⊕ Fin (TangleSkeleton.twist 0).arcs) :
    False := j.elim (fun i => i.elim0) (fun i => i.elim0)

/-- `3 |V|` inner half-edges for the vertices `V`. -/
theorem inner_card {D : JacobiDiagram (.twist 0) Unit} (V : Finset ℕ)
    (hV : ∀ v ∈ V, HalfEdge.inner v 0 ∈ D.ends) :
    3 * V.card ≤ (D.ends.filter (·.isInner)).card := by
  have hinj : Function.Injective fun p : ℕ × Fin 3 => (HalfEdge.inner p.1 p.2 :
      HalfEdge (.twist 0) Unit) := fun p q h => by
    obtain ⟨h1, h2⟩ := HalfEdge.inner.inj h; exact Prod.ext h1 h2
  calc 3 * V.card = ((V ×ˢ (Finset.univ : Finset (Fin 3))).image fun p =>
        (HalfEdge.inner p.1 p.2 : HalfEdge (.twist 0) Unit)).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ,
            Fintype.card_fin, mul_comm]
    _ ≤ _ := Finset.card_le_card fun x hx => by
          obtain ⟨⟨v, k⟩, hp, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_filter.2 ⟨D.inner_mem v 0 k (hV v (Finset.mem_product.1 hp).1), rfl⟩

theorem inner_three {D : JacobiDiagram (.twist 0) Unit} {v : ℕ} {k : Fin 3}
    (h : HalfEdge.inner v k ∈ D.ends) : 3 ≤ (D.ends.filter (·.isInner)).card := by
  have := inner_card (D := D) {v} (by simpa using D.inner_mem v k 0 h)
  simpa using this

theorem degree_eq (D : JacobiDiagram (.twist 0) Unit) :
    D.degree = ((D.ends.filter (·.isInner)).card / 3 + D.legs.card) / 2 := rfl

/-- The vertex of a trivalent slot. -/
def vertexOf : HalfEdge (.twist 0) Unit → ℕ
  | .inner v _ => v
  | _ => 0

/-- The inner half-edges are the three slots of each trivalent vertex. -/
theorem inner_card_eq (D : JacobiDiagram (.twist 0) Unit) :
    (D.ends.filter (·.isInner)).card = 3 * ((D.ends.filter (·.isInner)).image vertexOf).card := by
  refine le_antisymm ?_ (inner_card _ fun v hv => ?_)
  · have hinj : Function.Injective fun p : ℕ × Fin 3 => (HalfEdge.inner p.1 p.2 :
        HalfEdge (.twist 0) Unit) := fun p q h => by
      obtain ⟨h1, h2⟩ := HalfEdge.inner.inj h; exact Prod.ext h1 h2
    calc (D.ends.filter (·.isInner)).card ≤ ((((D.ends.filter (·.isInner)).image vertexOf) ×ˢ
          (Finset.univ : Finset (Fin 3))).image fun p =>
          (HalfEdge.inner p.1 p.2 : HalfEdge (.twist 0) Unit)).card := by
          refine Finset.card_le_card fun e he => ?_
          obtain ⟨he, hi⟩ := Finset.mem_filter.1 he
          rcases e with ⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩
          · exact Finset.mem_image.2 ⟨(v, k), Finset.mem_product.2 ⟨Finset.mem_image.2
              ⟨_, Finset.mem_filter.2 ⟨he, hi⟩, rfl⟩, Finset.mem_univ _⟩, rfl⟩
          · cases hi
          · exact (noFoot j).elim
      _ = _ := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ,
            Fintype.card_fin, mul_comm]
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨he, hi⟩ := Finset.mem_filter.1 he
    rcases e with ⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩
    · exact D.inner_mem v k 0 he
    · cases hi
    · exact (noFoot j).elim

/-- Handshake: `pair` is a fixed-point-free involution of the half-edges. -/
theorem even_card_ends {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    Even D.ends.card := by
  have h : ∑ _x ∈ D.ends, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => D.pair a) (fun _ _ => by decide)
      (fun a ha _ => (mem_ends_iff D a).1 ha) (fun _ ha => pair_mem' D ha)
      (fun a _ => D.pair_pair a)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.1 h

theorem card_split (D : JacobiDiagram (.twist 0) Unit) :
    (D.ends.filter (·.isInner)).card + D.legs.card = D.ends.card := by
  have h : D.legs = D.ends.filter (fun e => ¬ e.isInner = true) :=
    Finset.filter_congr fun e _ => by cases e.isInner <;> simp
  rw [h]
  exact Finset.card_filter_add_card_filter_not _

/-- Counting: `3t` inner half-edges and `b` legs, with `3t + b` even. -/
theorem counts (D : JacobiDiagram (.twist 0) Unit) : ∃ t,
    (D.ends.filter (·.isInner)).card = 3 * t ∧ (3 * t + D.legs.card) % 2 = 0 := by
  refine ⟨_, inner_card_eq D, ?_⟩
  rw [← inner_card_eq, card_split]
  exact Nat.even_iff.1 (even_card_ends D)

/-- A nonempty uni-trivalent graph has positive degree. -/
theorem degree_pos {D : JacobiDiagram (.twist 0) Unit} {e : HalfEdge (.twist 0) Unit}
    (he : e ∈ D.ends) : 0 < D.degree := by
  obtain ⟨t, ht, hp⟩ := counts D
  have hc := card_split D
  have hne : 0 < D.ends.card := Finset.card_pos.2 ⟨e, he⟩
  rw [degree_eq, ht]
  omega

/-- Degenerate: `B_conn^(0) = 0`; the empty graph is not connected and every nonempty graph has
positive degree.
Catalogue: qt-def-b-and-b-conn-d-uni-trivalent-graphs-modulo-as-and-ihx. -/
theorem connectedPart_zero (R : Type*) [CommRing R] : connectedPart R 0 = ⊥ := by
  rw [connectedPart, Submodule.span_eq_bot]
  rintro _ ⟨D, ⟨hc, -, hd⟩, rfl⟩
  exfalso
  obtain ⟨S, e, he, -⟩ := Set.nonempty_of_ncard_ne_zero (s := D.components)
    (by rw [show D.components.ncard = 1 from hc]; exact one_ne_zero)
  have := degree_pos he
  omega

theorem strut_reach : ∀ e ∈ strut.ends, Relation.ReflTransGen strut.Adj e (.leg () 0) ∧
    Relation.ReflTransGen strut.Adj (.leg () 0) e := by
  intro e he
  simp only [strut, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨.refl, .refl⟩
  · exact ⟨.single (Or.inl rfl), .single (Or.inl rfl)⟩

theorem strut_hasOneComponent : strut.HasOneComponent := by
  have hc : strut.components = {{b | Relation.ReflTransGen strut.Adj (.leg () 0) b}} := by
    ext S
    simp only [components, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact Set.ext fun b => ⟨fun hb => (strut_reach e he).2.trans hb,
        fun hb => (strut_reach e he).1.trans hb⟩
    · rintro rfl; exact ⟨.leg () 0, by decide, rfl⟩
  rw [HasOneComponent, hc, Set.ncard_singleton]

theorem strut_isBoundaryConnected : strut.IsBoundaryConnected := fun e he =>
  ⟨.leg () 0, rfl, (strut_reach e he).1⟩

/-- The diagrams with exactly two half-edges. -/
noncomputable def twoEnds : (JacobiDiagram (.twist 0) Unit →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun D => if D.ends.card = 2 then (1 : ℚ) else 0

theorem twoEnds_single (D : JacobiDiagram (.twist 0) Unit) :
    twoEnds (.single D 1) = if D.ends.card = 2 then 1 else 0 := by
  simp [twoEnds, Finsupp.linearCombination_single]

theorem twoEnds_relator {r : JacobiDiagram (.twist 0) Unit →₀ ℚ} (h : Relator ℚ true r) :
    twoEnds r = 0 := by
  have big : ∀ {D : JacobiDiagram (.twist 0) Unit} {v : ℕ}, HalfEdge.inner v 0 ∈ D.ends →
      D.ends.card ≠ 2 := fun {D v} hv h2 => by
    have := inner_three hv
    have := Finset.card_filter_le D.ends (·.isInner)
    omega
  cases h with
  | iso h =>
    obtain ⟨σ, hσ, -⟩ := h
    rw [map_sub, twoEnds_single, twoEnds_single, card_ends_of_isRelabel hσ, sub_self]
  | as _ h =>
    obtain ⟨v, hv, hσ⟩ := h
    rw [map_add, twoEnds_single, twoEnds_single, card_ends_of_isRelabel hσ, if_neg (big hv),
      add_zero]
  | ihx _ h =>
    obtain ⟨u, w, huw, hp, h12, h23⟩ := h
    have hu : HalfEdge.inner u 0 ∈ _ := (mem_ends_iff _ _).2 (by
      rw [hp]; exact fun h => huw (HalfEdge.inner.inj h).1.symm)
    rw [map_add, map_add, twoEnds_single, twoEnds_single, twoEnds_single,
      card_ends_of_isRelabel h23, card_ends_of_isRelabel h12, if_neg (big hu), add_zero, add_zero]
  | stu h =>
    obtain ⟨v, j, -⟩ := h
    exact (noFoot j).elim

theorem mk_strut_ne_zero : UniTrivalentSpace.mk ℚ strut ≠ 0 := by
  intro h
  rw [UniTrivalentSpace.mk, Submodule.Quotient.mk_eq_zero] at h
  have hk : Finsupp.single strut (1 : ℚ) ∈ LinearMap.ker twoEnds :=
    (Submodule.span_le (p := LinearMap.ker twoEnds)).2 (fun r hr => twoEnds_relator hr) h
  rw [LinearMap.mem_ker, twoEnds_single, if_pos (by decide)] at hk
  exact one_ne_zero hk

/-- A uni-trivalent graph of degree `1` with two legs is a strut. -/
theorem isIso_strut {D : JacobiDiagram (.twist 0) Unit} (hd : D.degree = 1)
    (hl : D.legs.card = 2) : IsIso D strut := by
  have hno : ∀ v k, HalfEdge.inner v k ∉ D.ends := fun v k hk => by
    have := inner_three hk
    obtain ⟨t, ht, hp⟩ := counts D
    rw [degree_eq, hl] at hd; rw [hl] at hp; omega
  have hends : D.ends = D.legs := (Finset.filter_true_of_mem fun e he => by
    rcases e with ⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩
    · exact absurd he (hno v k)
    · rfl
    · exact (noFoot j).elim).symm
  obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.1 hl
  rw [← hends] at hxy'
  have hleg : ∀ e ∈ D.ends, ∃ n, e = HalfEdge.leg () n := fun e he => by
    rcases e with ⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩
    · exact absurd he (hno v k)
    · exact ⟨n, rfl⟩
    · exact (noFoot j).elim
  obtain ⟨p, rfl⟩ := hleg x (by rw [hxy']; simp)
  obtain ⟨q, rfl⟩ := hleg y (by rw [hxy']; simp)
  have hpq : p ≠ q := fun h => hxy (by rw [h])
  have hpair : D.pair (.leg () p) = .leg () q := by
    have hm := pair_mem' D (show HalfEdge.leg () p ∈ D.ends by rw [hxy']; simp)
    have hne := (mem_ends_iff D _).1 (show HalfEdge.leg () p ∈ D.ends by rw [hxy']; simp)
    rw [hxy'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left hne
  have hpair' : D.pair (.leg () q) = .leg () p := by rw [← hpair, D.pair_pair]
  set q' := Equiv.swap 0 p q with hq'
  have hq'0 : q' ≠ 0 := by
    rw [hq', Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact hpq.symm
  let σ : Equiv.Perm (HalfEdge (.twist 0) Unit) :=
    Equiv.swap (.leg () 1) (.leg () q') * Equiv.swap (.leg () 0) (.leg () p)
  have hinj : Function.Injective (HalfEdge.leg (X := .twist 0) ()) := fun a b h =>
    (HalfEdge.leg.inj h).2
  have hσl : ∀ n, σ (.leg () n) = .leg () (Equiv.swap 1 q' (Equiv.swap 0 p n)) := fun n => by
    simp only [σ, Equiv.Perm.mul_apply, hinj.swap_apply]
  have hσi : ∀ v k, σ (.inner v k) = .inner v k := fun v k => by
    simp [σ, Equiv.swap_apply_of_ne_of_ne]
  have hσp : σ (.leg () p) = .leg () 0 := by
    rw [hσl, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) hq'0.symm]
  have hσq : σ (.leg () q) = .leg () 1 := by rw [hσl, ← hq', Equiv.swap_apply_right]
  have hrel : IsRelabel σ D strut := by
    intro e
    by_cases he : e ∈ D.ends
    · rw [hxy'] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · rw [hpair, hσp, hσq]; rfl
      · rw [hpair', hσp, hσq]; rfl
    · rw [(D.pair_eq_self e).2 he, (strut.pair_eq_self _).2]
      show σ e ∉ ({.leg () 0, .leg () 1} : Finset _)
      rw [← hσp, ← hσq]
      simp only [Finset.mem_insert, Finset.mem_singleton, σ.apply_eq_iff_eq]
      rintro (rfl | rfl) <;> exact he (by rw [hxy']; simp)
  refine ⟨σ, hrel, fun v => ⟨v, 0, fun k => by rw [hσi, add_zero]⟩,
    fun _ n => ⟨_, hσl n⟩, fun _ t => t, fun j => (noFoot j).elim, fun a => a.elim0,
    fun j => (noFoot j).elim⟩

/-- Characterisation: `B_conn^(1,2)` is the line spanned by the strut. -/
theorem connectedLegPart_one_two : connectedLegPart ℚ 1 2 = ℚ ∙ UniTrivalentSpace.mk ℚ strut := by
  apply le_antisymm
  · rw [connectedLegPart, Submodule.span_le]
    rintro _ ⟨D, ⟨-, -, hd, hl⟩, rfl⟩
    have h : UniTrivalentSpace.mk ℚ D = UniTrivalentSpace.mk ℚ strut :=
      (Submodule.Quotient.eq _).2 (Submodule.subset_span
        (show _ ∈ {r | Relator ℚ true r} from Relator.iso (isIso_strut hd hl)))
    rw [SetLike.mem_coe, h]
    exact Submodule.mem_span_singleton_self _
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span
      ⟨strut, ⟨strut_hasOneComponent, strut_isBoundaryConnected, by decide, by decide⟩, rfl⟩

/-- Degenerate: `β_{0,u} = 0` for every `u`.
Catalogue: qt-def-beta-d-u-dimension-of-b-conn-d-u. -/
theorem connectedLegDim_zero (u : ℕ) : connectedLegDim 0 u = 0 := by
  have h : connectedLegPart ℚ 0 u = ⊥ := le_bot_iff.1 <| (connectedPart_zero ℚ) ▸
    Submodule.span_mono (Set.image_mono fun D hD => ⟨hD.1, hD.2.1, hD.2.2.1⟩)
  rw [connectedLegDim, h, finrank_bot]

/-! ### Every component has a univalent vertex -/

/-- What is reached from a half-edge in use is in use. -/
theorem mem_ends_of_reach {D : JacobiDiagram (.twist 0) Unit} {a b : HalfEdge (.twist 0) Unit}
    (ha : a ∈ D.ends) (h : Relation.ReflTransGen
      (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') a b) :
    b ∈ D.ends := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih =>
    rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
    · exact pair_mem' D ih
    · exact D.inner_mem v k k' ih

/-- A generator of `B_conn^(d)` has a univalent vertex. -/
theorem legs_nonempty {D : JacobiDiagram (.twist 0) Unit} (hc : D.HasOneComponent)
    (hb : D.IsBoundaryConnected) : D.legs.Nonempty := by
  obtain ⟨S, e, he, -⟩ := Set.nonempty_of_ncard_ne_zero (s := D.components)
    (by rw [show D.components.ncard = 1 from hc]; exact one_ne_zero)
  obtain ⟨e', he', hr⟩ := hb e he
  exact ⟨e', Finset.mem_filter.2 ⟨mem_ends_of_reach he hr, by rw [he']; rfl⟩⟩

/-- There is no generator without univalent vertex: `B_conn^(d,0) = 0`. -/
theorem connectedLegPart_zero_legs (R : Type*) [CommRing R] (d : ℕ) :
    connectedLegPart R d 0 = ⊥ := by
  rw [connectedLegPart, Submodule.span_eq_bot]
  rintro _ ⟨D, ⟨hc, hb, -, hl⟩, rfl⟩
  exact absurd (Finset.card_pos.2 (legs_nonempty hc hb)) (by omega)

/-- `B_conn^(d)` is the sum of its subspaces `B_conn^(d,u)`. -/
theorem connectedPart_eq_iSup_connectedLegPart (R : Type*) [CommRing R] (d : ℕ) :
    connectedPart R d = ⨆ u, connectedLegPart R d u := by
  apply le_antisymm
  · rw [connectedPart, Submodule.span_le]
    rintro _ ⟨D, ⟨hc, hb, hd⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem D.legs.card
      (Submodule.subset_span ⟨D, ⟨hc, hb, hd, rfl⟩, rfl⟩)
  · exact iSup_le fun u =>
      Submodule.span_mono (Set.image_mono fun D hD => ⟨hD.1, hD.2.1, hD.2.2.1⟩)

/-- The `so(3)` weight system, which is zero on graphs with a univalent vertex, vanishes on
`B_conn^(d)`. -/
theorem soThreeFunctional_eq_zero {R : Type*} [CommRing R] {d : ℕ} {x : UniTrivalentSpace R}
    (hx : x ∈ connectedPart R d) : JacobiSpace.soThreeFunctional R (.twist 0) Unit x = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (JacobiSpace.soThreeFunctional R (.twist 0)
    Unit))).2 ?_ hx
  rintro _ ⟨D, ⟨hc, hb, -⟩, rfl⟩
  obtain ⟨e, he⟩ := legs_nonempty hc hb
  obtain ⟨he, hi⟩ := Finset.mem_filter.1 he
  rw [SetLike.mem_coe, LinearMap.mem_ker, UniTrivalentSpace.mk, JacobiSpace.soThreeFunctional_mk,
    soThreeWeight_eq_zero he (by simpa using hi), Int.cast_zero]

/-- The theta graph is connected, has degree `1`, and its class is not zero. -/
theorem thetaGraph_hasOneComponent_degree : thetaGraph.HasOneComponent ∧ thetaGraph.degree = 1 ∧
    UniTrivalentSpace.mk ℚ thetaGraph ≠ 0 :=
  ⟨ComplementaryLemmas.ThetaGraph.hasOneComponent, by decide,
    JacobiSpace.mk_ne_zero_of_soThreeWeight (by rw [soThreeWeight_thetaGraph]; norm_num)⟩

/-- The class of the theta graph is not in `B_conn^(1)`: the theta graph has no univalent vertex. -/
theorem mk_thetaGraph_notMem_connectedPart :
    UniTrivalentSpace.mk ℚ thetaGraph ∉ connectedPart ℚ 1 := fun h => by
  have h0 := soThreeFunctional_eq_zero h
  rw [UniTrivalentSpace.mk, JacobiSpace.soThreeFunctional_mk, soThreeWeight_thetaGraph] at h0
  norm_num at h0

/-- Exchanging the two halves of an edge respects the pairing. -/
theorem pair_swap (D : JacobiDiagram (.twist 0) Unit) {a b : HalfEdge (.twist 0) Unit}
    (h : D.pair a = b) (x : HalfEdge (.twist 0) Unit) :
    D.pair (Equiv.swap a b x) = Equiv.swap a b (D.pair x) := by
  have h' : D.pair b = a := by rw [← h, D.pair_pair]
  by_cases ha : x = a
  · rw [ha, Equiv.swap_apply_left, h, h', Equiv.swap_apply_right]
  by_cases hb : x = b
  · rw [hb, Equiv.swap_apply_right, h, h', Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne
    (fun hx => hb (by rw [← D.pair_pair x, hx, h])) fun hx => ha (by rw [← D.pair_pair x, hx, h'])]

/-- A graph with an edge from a trivalent vertex to itself is zero: reversing the cyclic order at
that vertex changes nothing but the sign. -/
theorem mk_eq_zero_of_loop {D : JacobiDiagram (.twist 0) Unit} {v : ℕ} {i j : Fin 3}
    (hij : i ≠ j) (h : D.pair (.inner v i) = .inner v j) : UniTrivalentSpace.mk ℚ D = 0 := by
  have hv : HalfEdge.inner v 0 ∈ D.ends := D.inner_mem v i 0 ((mem_ends_iff D _).2 (by
    rw [h]; exact fun h' => hij (HalfEdge.inner.inj h').2.symm))
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (HalfEdge (.twist 0) Unit),
      τ = Equiv.swap (.inner v 1) (.inner v 2) := ⟨_, rfl⟩
  have hkeep : ∀ w k, ∃ k', τ.symm (.inner w k) = .inner w k' := by
    rw [hτ]
    convert! ChordSlide.swapSlots_keeps (X := .twist 0) (Y := Unit) v
  obtain ⟨D', hD'⟩ : ∃ D', D' = ChordSlide.permute τ hkeep D := ⟨_, rfl⟩
  have has : Relator ℚ true (.single D 1 + .single D' 1 : JacobiDiagram (.twist 0) Unit →₀ ℚ) := by
    refine .as rfl ⟨v, hv, ?_⟩
    have hr := ChordSlide.isRelabel_permute τ hkeep D
    rw [← hD', hτ] at hr
    convert! hr
  have hiso : IsIso D' D := by
    refine ⟨Equiv.swap (.inner v i) (.inner v j) * τ, fun e => ?_, fun w => ?_, fun y n => ?_,
      fun _ t => t, fun j => (noFoot j).elim, fun a => a.elim0, fun j => (noFoot j).elim⟩
    · have hττ : ∀ x, τ (τ x) = x := fun x => by rw [hτ, Equiv.swap_apply_self]
      have hs : τ.symm = τ := by rw [hτ, Equiv.symm_swap]
      rw [hD', ChordSlide.permute_pair, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hττ,
        pair_swap D h, hs]
    · by_cases hw : w = v
      · subst hw
        have hinj : Function.Injective (HalfEdge.inner (X := .twist 0) (Y := Unit) w) :=
          fun a b h => (HalfEdge.inner.inj h).2
        have key : ∀ i j : Fin 3, i ≠ j →
            ∃ r, ∀ k, Equiv.swap i j (Equiv.swap 1 2 k) = k + r := by decide
        obtain ⟨r, hr⟩ := key i j hij
        exact ⟨w, r, fun k => by
          rw [Equiv.Perm.mul_apply, hτ, hinj.swap_apply, hinj.swap_apply, hr]⟩
      · have hne : ∀ k a, (HalfEdge.inner w k : HalfEdge (.twist 0) Unit) ≠ .inner v a :=
          fun k a h => hw (HalfEdge.inner.inj h).1
        refine ⟨w, 0, fun k => ?_⟩
        rw [Equiv.Perm.mul_apply, hτ, Equiv.swap_apply_of_ne_of_ne (hne k 1) (hne k 2),
          Equiv.swap_apply_of_ne_of_ne (hne k i) (hne k j), add_zero]
    · have hne : ∀ a, (HalfEdge.leg y n : HalfEdge (.twist 0) Unit) ≠ .inner v a :=
        fun a h => by cases h
      exact ⟨n, by rw [Equiv.Perm.mul_apply, hτ, Equiv.swap_apply_of_ne_of_ne (hne 1) (hne 2),
        Equiv.swap_apply_of_ne_of_ne (hne i) (hne j)]⟩
  have h1 : UniTrivalentSpace.mk ℚ D + UniTrivalentSpace.mk ℚ D' = 0 := by
    rw [UniTrivalentSpace.mk, UniTrivalentSpace.mk, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span has
  have h2 : UniTrivalentSpace.mk ℚ D' = UniTrivalentSpace.mk ℚ D :=
    (Submodule.Quotient.eq _).2 (Submodule.subset_span
      (show _ ∈ {r | Relator ℚ true r} from Relator.iso hiso))
  rw [h2, ← two_smul ℚ] at h1
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- A graph of degree `1` with one univalent vertex has an edge from its trivalent vertex to
itself, so it is zero. -/
theorem mk_eq_zero_of_one_leg {D : JacobiDiagram (.twist 0) Unit} (hd : D.degree = 1)
    (hl : D.legs.card = 1) : UniTrivalentSpace.mk ℚ D = 0 := by
  obtain ⟨t, ht, hp⟩ := counts D
  have h3 : (D.ends.filter (·.isInner)).card = 3 := by
    rw [degree_eq, ht, hl] at hd; rw [hl] at hp; omega
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (D.ends.filter (·.isInner)).card)
  obtain ⟨he, hi⟩ := Finset.mem_filter.1 he
  obtain ⟨v, k, rfl⟩ : ∃ v k, e = .inner v k := by
    rcases e with ⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩
    · exact ⟨v, k, rfl⟩
    · cases hi
    · exact (noFoot j).elim
  have hslots : ∀ w l, HalfEdge.inner w l ∈ D.ends → w = v := fun w l hw => by
    by_contra hne
    have := inner_card (D := D) {v, w} fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact D.inner_mem x k 0 he
      · rw [Finset.mem_singleton.1 hx]; exact D.inner_mem w l 0 hw
    rw [Finset.card_pair (Ne.symm hne)] at this
    omega
  obtain ⟨g, hg⟩ := Finset.card_eq_one.1 hl
  have hleg : ∀ x ∈ D.ends, x.isInner = false → x = g := fun x hx hxi =>
    Finset.mem_singleton.1 (hg ▸ Finset.mem_filter.2 ⟨hx, by rw [hxi]; rfl⟩)
  have hpair : ∀ l, (∃ m, m ≠ l ∧ D.pair (.inner v l) = .inner v m) ∨
      D.pair (.inner v l) = g := fun l => by
    have hlm := D.inner_mem v k l he
    have hm := pair_mem' D hlm
    have hne := (mem_ends_iff D _).1 hlm
    rcases h : D.pair (.inner v l) with ⟨w, m⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩
    · rw [h] at hm hne
      obtain rfl := hslots w m hm
      exact Or.inl ⟨m, fun hml => hne (by rw [hml]), rfl⟩
    · exact Or.inr (hleg _ (h ▸ hm) rfl)
    · exact (noFoot j).elim
  by_contra hD
  have hall : ∀ l, D.pair (.inner v l) = g := fun l => (hpair l).resolve_left
    fun ⟨m, hml, h⟩ => hD (mk_eq_zero_of_loop hml.symm h)
  have h01 := (hall 0).trans (hall 1).symm
  have h01' := congrArg D.pair h01
  rw [D.pair_pair, D.pair_pair] at h01'
  exact absurd (HalfEdge.inner.inj h01').2 (by decide)

/-- `n ↦ n + 1 mod 3` on `n < 3`, the identity on `n ≥ 3`: the renumbering of the tripod's legs. -/
def legRot : Equiv.Perm ℕ := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The rotation of the tripod: slot `k` of the vertex `0` goes to slot `k + 1`, and the leg `n`
labelled `y` to the leg `legRot n` with the same label `y`. -/
def tripodRot {Y : Type*} : Equiv.Perm (HalfEdge (.twist 0) Y) where
  toFun
    | .inner 0 k => .inner 0 (k + 1)
    | .leg y n => .leg y (legRot n)
    | e => e
  invFun
    | .inner 0 k => .inner 0 (k - 1)
    | .leg y n => .leg y (legRot.symm n)
    | e => e
  left_inv := by
    rintro (⟨_ | v, k⟩ | ⟨y, n⟩ | e) <;> simp
  right_inv := by
    rintro (⟨_ | v, k⟩ | ⟨y, n⟩ | e) <;> simp

/-- Rotating the labels together with the legs gives an isomorphic tripod: each label travels
with the leg it sits on, `tripod (ℓ ∘ finRotate 3) ≅ tripod ℓ`.
Catalogue: qt-def-h-labeled-uni-trivalent-graph. -/
theorem isIso_tripod_finRotate {H : Type*} [AddCommGroup H] [DecidableEq H] (ℓ : Fin 3 → H) :
    IsIso (tripod (ℓ ∘ finRotate 3) : LabeledJacobiDiagram (.twist 0) H) (tripod ℓ) := by
  have r0 : finRotate 3 0 = 1 := rfl
  have r1 : finRotate 3 1 = 2 := rfl
  have r2 : finRotate 3 2 = 0 := rfl
  refine ⟨tripodRot, ?_, fun v => ?_, fun y n => ⟨_, rfl⟩, fun _ t => t,
    fun j => j.elim Fin.elim0 Fin.elim0, fun a => a.elim0, fun j => j.elim Fin.elim0 Fin.elim0⟩
  · rintro (⟨_ | v, k⟩ | ⟨y, _ | _ | _ | n⟩ | ⟨j, t⟩)
    · fin_cases k <;> simp [tripod, tripodRot, legRot, Equiv.swap_apply_def, r0, r1, r2]
    · simp [tripod, tripodRot]
    · simp [tripod, tripodRot, legRot, Equiv.swap_apply_def, r0, r1, r2]
      split_ifs <;> rfl
    · simp [tripod, tripodRot, legRot, Equiv.swap_apply_def, r0, r1, r2]
      split_ifs <;> rfl
    · simp [tripod, tripodRot, legRot, Equiv.swap_apply_def, r0, r1, r2]
      split_ifs <;> rfl
    · simp [tripod, tripodRot, legRot, Equiv.swap_apply_def, show ¬ n + 1 + 1 + 1 < 3 by omega]
    · exact j.elim Fin.elim0 Fin.elim0
  · rcases v with _ | v
    · exact ⟨0, 1, fun k => rfl⟩
    · exact ⟨v + 1, 0, fun k => by rw [add_zero]; rfl⟩

/-- The tripod with the labels `0, 1, 2 ∈ ℤ` is not isomorphic to the tripod labelled `0, 0, 0`:
labels are part of the labeled graph.
Catalogue: qt-def-h-labeled-uni-trivalent-graph. -/
theorem tripod_labels_not_isIso :
    ¬ IsIso (tripod (fun k : Fin 3 => (k.val : ℤ)) : LabeledJacobiDiagram (.twist 0) ℤ)
      (tripod fun _ : Fin 3 => (0 : ℤ)) := by
  rintro ⟨σ, hσ, -, hl, -⟩
  obtain ⟨m, hm⟩ := hl 1 1
  have h1 : HalfEdge.leg (1 : ℤ) 1 ∈ (tripod (fun k : Fin 3 => (k.val : ℤ))).ends := by
    simp [tripod]
  have h2 := (ends_of_isRelabel hσ).symm ▸ Finset.mem_map_of_mem σ.toEmbedding h1
  rw [Equiv.coe_toEmbedding, hm] at h2
  simp [tripod] at h2

/-- `C(I²)` has `2 = 2!` triangles. Fails if the faces are all vertex sets.
Catalogue: qt-con-simplicial-complex-c-i-m-of-the-m-cube. -/
theorem cubeFaces_two_two : (cubeFaces 2 2).card = 2 := by decide

/-- `C_1(I²)` has rank `5` (four sides and the diagonal).
Catalogue: qt-con-simplicial-complex-c-i-m-of-the-m-cube. -/
theorem finrank_cubeChainGroup_two_one : Module.finrank ℚ (cubeChainGroup ℚ 2 1) = 5 := by
  rw [Module.finrank_finsupp_self, Fintype.card_coe]; decide

/-- The `k`-faces are the faces of the complex with `k + 1` vertices.
Catalogue: qt-con-simplicial-complex-c-i-m-of-the-m-cube. -/
theorem mem_cubeFaces_iff {m k : ℕ} (c : Finset (Finset (Fin m))) :
    c ∈ cubeFaces m k ↔ c ∈ (cubeTriangulation m).faces ∧ c.card = k + 1 := by
  simp [cubeFaces, cubeTriangulation, and_assoc]

/-- The side `{∅, {0}}` of `I²` lies in `∂(I²)`; the diagonal `{∅, {0, 1}}` does not, though
both its vertices do.
Catalogue: qt-con-simplicial-complex-c-i-m-of-the-m-cube. -/
theorem cubeBoundary_side_diagonal :
    {∅, {0}} ∈ (cubeBoundary 2).faces ∧ {∅, Finset.univ} ∉ (cubeBoundary 2).faces ∧
      {∅} ∈ (cubeBoundary 2).faces ∧ {Finset.univ} ∈ (cubeBoundary 2).faces := by
  refine ⟨⟨⟨by decide, by decide⟩, by decide⟩, fun h => ?_, ⟨⟨by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide⟩, by decide⟩⟩
  exact absurd h.2 (by decide)

/-- Degenerate: `∂(I⁰)` has no face.
Catalogue: qt-con-simplicial-complex-c-i-m-of-the-m-cube. -/
theorem cubeBoundary_zero : (cubeBoundary 0).faces = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, i, _⟩ => i.elim0

namespace Delta

open ConnectedGraphComplex

theorem isEmpty_chord_one : IsEmpty (Chord 1) :=
  ⟨fun ⟨e, he⟩ => he (by induction e using Sym2.ind with
    | h i j => exact Sym2.mk_isDiag_iff.2 (Subsingleton.elim i j))⟩

/-- Degenerate: `Δ₁(1)` is a point (the simplex on no chords is empty).
Catalogue: qt-con-complex-of-connected-graphs. -/
theorem card_one : Nat.card (ConnectedGraphComplex 1) = 1 := by
  have := isEmpty_chord_one
  refine Nat.card_eq_one_iff_exists.2 ⟨Quotient.mk _ (.inr ()), fun z => ?_⟩
  induction z using Quotient.ind with
  | _ z =>
    rcases z with ⟨x, hx⟩ | ⟨⟩
    · rw [stdSimplex_of_isEmpty_index] at hx; exact hx.elim
    · rfl

theorem chord_two_eq (c : Chord 2) : c = ⟨s(0, 1), by decide⟩ := by
  obtain ⟨e, he⟩ := c
  induction e using Sym2.ind with
  | h i j =>
    apply Subtype.ext
    fin_cases i <;> fin_cases j <;> first | exact absurd (Sym2.mk_isDiag_iff.2 rfl) he | rfl |
      exact Sym2.eq_swap

instance : Subsingleton (Chord 2) := ⟨fun a b => (chord_two_eq a).trans (chord_two_eq b).symm⟩

instance : Nonempty (Chord 2) := ⟨⟨s(0, 1), by decide⟩⟩

theorem graph_two_connected (x : Chord 2 → ℝ) (hx : x ⟨s(0, 1), by decide⟩ ≠ 0) :
    (graph x).Connected := by
  have hadj : (graph x).Adj 0 1 := (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨by decide, hx⟩, by decide⟩
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · exact .rfl
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact .rfl

/-- `Δ₁(2)` has two points, the simplex point (the one chord is a connected graph) and
the basepoint.
Catalogue: qt-con-complex-of-connected-graphs. -/
theorem card_two : Nat.card (ConnectedGraphComplex 2) = 2 := by
  have hs := stdSimplex_unique (𝕜 := ℝ) (ι := Chord 2)
  let p : stdSimplex ℝ (Chord 2) := ⟨fun _ => 1, by rw [hs]; rfl⟩
  refine Nat.card_eq_two_iff.2 ⟨Quotient.mk _ (.inl p), Quotient.mk _ (.inr ()), fun h => ?_,
    Set.eq_univ_of_forall fun z => ?_⟩
  · rcases Quotient.exact h with h | ⟨h, -⟩
    · cases h
    · exact h (graph_two_connected _ one_ne_zero)
  · induction z using Quotient.ind with
    | _ z =>
      rcases z with ⟨x, hx⟩ | ⟨⟩
      · left
        have : x = p.1 := by rw [hs] at hx; exact hx
        congr 2; exact Subtype.ext this
      · right; rfl

/-- The vertex of the simplex at the chord `c`. -/
def vertex {a : ℕ} (c : Chord a) : stdSimplex ℝ (Chord a) :=
  ⟨Pi.single c 1, fun _ => by simp [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩

theorem not_connected_single (c : Chord 3) (i : Fin 3) (hi : ∀ j, s(i, j) ≠ c.1) :
    ¬ (graph (vertex c).1).Connected := by
  intro h
  obtain ⟨w⟩ := h.preconnected i (if i = 0 then 1 else 0)
  have hadj : ∀ {u v : Fin 3}, (graph (vertex c).1).Adj u v → (u = i ↔ v = i) := by
    intro u v huv
    obtain ⟨⟨hd, hne⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huv
    have hc : (⟨s(u, v), hd⟩ : Chord 3) = c := by
      by_contra hn; exact hne (by simp [vertex, hn])
    have h2 : s(u, v) = c.1 := congrArg Subtype.val hc
    constructor
    · rintro rfl; exact absurd h2 (hi v)
    · rintro rfl; exact absurd (Sym2.eq_swap.trans h2) (hi u)
  have key : ∀ {u v : Fin 3} (p : (graph (vertex c).1).Walk u v), (u = i ↔ v = i) := by
    intro u v p
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (hadj h).trans ih
  have := (key w).1 rfl
  split_ifs at this with h0 <;> omega

/-- At `a = 3` the vertices of the chords `{0, 1}`, `{0, 2}` (graphs with an isolated point, each
chord alone a connected set of edges) are identified in `Δ₁(3)`, with the basepoint.
Catalogue: qt-con-complex-of-connected-graphs. -/
theorem mk_vertex_eq :
    mk (vertex (⟨s(0, 1), by decide⟩ : Chord 3)) = mk (vertex (⟨s(0, 2), by decide⟩ : Chord 3)) ∧
      mk (vertex (⟨s(0, 1), by decide⟩ : Chord 3)) = basepoint 3 :=
  ⟨Quotient.sound (.inr ⟨not_connected_single _ 2 (by decide),
    not_connected_single _ 1 (by decide)⟩),
    Quotient.sound (.inr ⟨not_connected_single _ 2 (by decide), trivial⟩)⟩

end Delta

/-- The strut is a nonzero element of `B_conn^(1)`, so `connectedPart ℚ 1` is not the
fallback `⊥` (unlike `B_conn^(0)`, which is `⊥` by `connectedPart_zero`).
Catalogue: qt-def-b-and-b-conn-d-uni-trivalent-graphs-modulo-as-and-ihx. -/
theorem connectedPart_one_test :
    UniTrivalentSpace.mk ℚ strut ∈ connectedPart ℚ 1 ∧ connectedPart ℚ 1 ≠ ⊥ := by
  have hm : UniTrivalentSpace.mk ℚ strut ∈ connectedPart ℚ 1 :=
    Submodule.subset_span
      ⟨strut, ⟨strut_hasOneComponent, strut_isBoundaryConnected, by decide⟩, rfl⟩
  exact ⟨hm, (Submodule.ne_bot_iff _).2 ⟨_, hm, mk_strut_ne_zero⟩⟩

/-- For the weights `v = (1, 2, 4)` the corner `{0, 2}` of `I³` sits at `v₀ + v₂ = 5`,
not at the fallback `0`.
Catalogue: qt-con-simplicial-complex-c-i-m-of-the-m-cube. -/
theorem cubeVertex_test : cubeVertex ![(1 : ℕ), 2, 4] {0, 2} = 5 := by decide

/-- In `C_1(I²)` the side `{∅, {0}}` is a chain of `∂(I²)` and the diagonal
`{∅, {0, 1}}` is not, so `cubeBoundaryChains ℚ 2 1` is neither the fallback `⊥` nor `⊤`.
Catalogue: qt-con-simplicial-complex-c-i-m-of-the-m-cube. -/
theorem cubeBoundaryChains_test :
    Finsupp.single (⟨{∅, {0}}, by decide⟩ : ↥(cubeFaces 2 1)) (1 : ℚ) ∈
        cubeBoundaryChains ℚ 2 1 ∧
      Finsupp.single (⟨{∅, Finset.univ}, by decide⟩ : ↥(cubeFaces 2 1)) (1 : ℚ) ∉
        cubeBoundaryChains ℚ 2 1 := by
  constructor
  · rw [cubeBoundaryChains, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero,
      Finset.coe_singleton, Set.singleton_subset_iff]
    exact cubeBoundary_side_diagonal.1
  · rw [cubeBoundaryChains, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero,
      Finset.coe_singleton, Set.singleton_subset_iff]
    exact cubeBoundary_side_diagonal.2.1

/-- Agreement with Mathlib: `C_k(∂(I^m))` is Mathlib's `Finsupp.supported` on the boundary
`k`-faces, and through `Finsupp.supported_eq_span_single` it is the source's `C_k(∂(I^m))`, the
span of the `k`-faces lying in `∂(I^m)`.
Catalogue: qt-con-simplicial-complex-c-i-m-of-the-m-cube. -/
theorem cubeBoundaryChains_eq_supported_span (R : Type*) [Semiring R] (m k : ℕ) :
    cubeBoundaryChains R m k =
        Finsupp.supported R R {c : ↥(cubeFaces m k) | c.1 ∈ (cubeBoundary m).faces} ∧
      cubeBoundaryChains R m k = Submodule.span R ((fun c => Finsupp.single c (1 : R)) ''
        {c : ↥(cubeFaces m k) | c.1 ∈ (cubeBoundary m).faces}) :=
  ⟨rfl, Finsupp.supported_eq_span_single R _⟩

end ConnectedGraphSanity
