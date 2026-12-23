/-
The stacking of two graphs, along a univalent sink and a univalent source.
-/
import Canon.Skein.Graph.Basic

/-!
# The stacking of two graphs

The graphs of the relative skein algebras of `SL_n` have one `1`-valent source and one `1`-valent
sink, and their other vertices are `n`-valent sources and sinks.  Two of them are composed as
tangles are: the sink of the first and the source of the second are removed, and the edge that ended
at the one is joined to the edge that began at the other.

## Main definition

* `Published.Skein.stackGraph`: the stacking of two graphs.

## Main statement

* `Published.Skein.isGnPrime_stackGraph`: the stacking is a graph of the same kind.
-/

namespace Published.Skein

open _root_.Skein _root_.Skein.SikoraGraph

noncomputable section

variable {D D' : SikoraGraph} {t : D.V} {s : D'.V}

/-- The edge of `D` that ends at the `1`-valent sink `t`. -/
def lastEdge (ht : D.IsSink 1 t) : D.E := (Set.ncard_eq_one.1 ht.1).choose

/-- The edge of `D'` that begins at the `1`-valent source `s`. -/
def firstEdge (hs : D'.IsSource 1 s) : D'.E := (Set.ncard_eq_one.1 hs.1).choose

/-- Only the last edge ends at a `1`-valent sink. -/
theorem tgt_eq_iff (ht : D.IsSink 1 t) (e : D.E) : D.tgt e = t ↔ e = lastEdge ht :=
  Set.ext_iff.1 (Set.ncard_eq_one.1 ht.1).choose_spec e

/-- Only the first edge begins at a `1`-valent source. -/
theorem src_eq_iff (hs : D'.IsSource 1 s) (e : D'.E) : D'.src e = s ↔ e = firstEdge hs :=
  Set.ext_iff.1 (Set.ncard_eq_one.1 hs.1).choose_spec e

/-- The vertices of the stacking: those of `D` except `t`, and those of `D'` except `s`. -/
abbrev StackVertex (t : D.V) (s : D'.V) : Type := {v // v ≠ t} ⊕ {v // v ≠ s}

/-- The edges of the stacking: those of `D` that do not end at `t`, those of `D'` that do not begin
at `s`, and the edge `none`, which runs along the last edge of `D` and then along the first edge of
`D'`. -/
abbrev StackEdge (t : D.V) (s : D'.V) : Type := Option ({e // D.tgt e ≠ t} ⊕ {e // D'.src e ≠ s})

variable (ht : D.IsSink 1 t) (hs : D'.IsSource 1 s)

/-- The vertex at which an edge of the stacking begins, for `false`, or ends, for `true`. -/
def stackEnd (b : Bool) : StackEdge t s → StackVertex t s
  | some (.inl e) => .inl ⟨bif b then D.tgt e else D.src e, by cases b; exacts [ht.2 _, e.2]⟩
  | some (.inr e) => .inr ⟨bif b then D'.tgt e else D'.src e, by cases b; exacts [e.2, hs.2 _]⟩
  | none => bif b then .inr ⟨D'.tgt (firstEdge hs), hs.2 _⟩ else .inl ⟨D.src (lastEdge ht), ht.2 _⟩

/-- The number of an end of an edge of the stacking among the ends at its vertex. -/
def stackIndex : StackEdge t s × Bool → ℕ
  | (some (.inl e), b) => D.incidenceIndex (e, b)
  | (some (.inr e), b) => D'.incidenceIndex (e, b)
  | (none, false) => D.incidenceIndex (lastEdge ht, false)
  | (none, true) => D'.incidenceIndex (firstEdge hs, true)

/-- The edge of `D` in an edge of the stacking, with the last edge as the value for the edges that
come from `D'`. -/
def lowerEdge : StackEdge t s → D.E
  | some (.inl e) => e
  | _ => lastEdge ht

/-- The edge of `D'` in an edge of the stacking, with the first edge as the value for the edges that
come from `D`. -/
def upperEdge : StackEdge t s → D'.E
  | some (.inr e) => e
  | _ => firstEdge hs

/-- At a vertex of `D` the stacking has the edges of `D`. -/
theorem bijOn_lowerEdge (b : Bool) (v : {v // v ≠ t}) :
    Set.BijOn (lowerEdge ht (s := s)) {e | stackEnd ht hs b e = .inl v}
      {e | (bif b then D.tgt e else D.src e) = v} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | e | e) h
    · cases b
      · exact congrArg Subtype.val (Sum.inl.inj h)
      · cases h
    · exact congrArg Subtype.val (Sum.inl.inj h)
    · cases h
  · rintro (_ | e | e) h (_ | e' | e') h' heq
    · rfl
    · exact absurd ((tgt_eq_iff ht e').2 heq.symm) e'.2
    · cases h'
    · exact absurd ((tgt_eq_iff ht e).2 heq) e.2
    · rw [Subtype.ext heq]
    · cases h'
    · cases h
    · cases h
    · cases h
  · intro e he
    by_cases h : D.tgt e = t
    · cases b
      · rw [tgt_eq_iff ht] at h
        subst h
        exact ⟨none, congrArg Sum.inl (Subtype.ext he), rfl⟩
      · exact absurd (he.symm.trans h) v.2
    · exact ⟨some (.inl ⟨e, h⟩), congrArg Sum.inl (Subtype.ext he), rfl⟩

/-- At a vertex of `D'` the stacking has the edges of `D'`. -/
theorem bijOn_upperEdge (b : Bool) (v : {v // v ≠ s}) :
    Set.BijOn (upperEdge hs (t := t)) {e | stackEnd ht hs b e = .inr v}
      {e | (bif b then D'.tgt e else D'.src e) = v} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | e | e) h
    · cases b
      · cases h
      · exact congrArg Subtype.val (Sum.inr.inj h)
    · cases h
    · exact congrArg Subtype.val (Sum.inr.inj h)
  · rintro (_ | e | e) h (_ | e' | e') h' heq
    · rfl
    · cases h'
    · exact absurd ((src_eq_iff hs e').2 heq.symm) e'.2
    · cases h
    · cases h
    · cases h
    · exact absurd ((src_eq_iff hs e).2 heq) e.2
    · cases h'
    · rw [Subtype.ext heq]
  · intro e he
    by_cases h : D'.src e = s
    · cases b
      · exact absurd (he.symm.trans h) v.2
      · rw [src_eq_iff hs] at h
        subst h
        exact ⟨none, congrArg Sum.inr (Subtype.ext he), rfl⟩
    · exact ⟨some (.inr ⟨e, h⟩), congrArg Sum.inr (Subtype.ext he), rfl⟩

/-- A bijection between the edges that begin at a vertex, and between the edges that end there, is
one between the ends of edges at the vertex, and it carries a numbering of these ends over. -/
theorem bijOn_index {E E' V V' : Type*} {a b : E → V} {a' b' : E' → V'} {ψ : E → E'} {v : V}
    {v' : V'} {i : E × Bool → ℕ} {i' : E' × Bool → ℕ}
    (ha : Set.BijOn ψ {e | a e = v} {e | a' e = v'})
    (hb : Set.BijOn ψ {e | b e = v} {e | b' e = v'})
    (hi : ∀ h : E × Bool, (bif h.2 then b h.1 else a h.1) = v → i' (ψ h.1, h.2) = i h)
    (hi' : Set.BijOn i' {h | (bif h.2 then b' h.1 else a' h.1) = v'}
      (Set.Icc 1 {h : E' × Bool | (bif h.2 then b' h.1 else a' h.1) = v'}.ncard)) :
    Set.BijOn i {h | (bif h.2 then b h.1 else a h.1) = v}
      (Set.Icc 1 {h : E × Bool | (bif h.2 then b h.1 else a h.1) = v}.ncard) := by
  have hψ : Set.BijOn (Prod.map ψ (id : Bool → Bool)) {h | (bif h.2 then b h.1 else a h.1) = v}
      {h | (bif h.2 then b' h.1 else a' h.1) = v'} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨e, _ | _⟩ h
      exacts [ha.mapsTo h, hb.mapsTo h]
    · rintro ⟨e, _ | _⟩ h ⟨e', _ | _⟩ h' heq
      · exact Prod.ext (ha.injOn h h' (congrArg Prod.fst heq)) rfl
      · cases congrArg Prod.snd heq
      · cases congrArg Prod.snd heq
      · exact Prod.ext (hb.injOn h h' (congrArg Prod.fst heq)) rfl
    · rintro ⟨e, _ | _⟩ h
      · obtain ⟨x, hx, rfl⟩ := ha.surjOn h
        exact ⟨(x, false), hx, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := hb.surjOn h
        exact ⟨(x, true), hx, rfl⟩
  rw [← hψ.injOn.ncard_image, hψ.image_eq]
  exact (hi'.comp hψ).congr hi

/-- The stacking of the graph `D`, which has a `1`-valent sink `t`, and the graph `D'`, which has a
`1`-valent source `s`.  It is the disjoint sum of `D` and `D'` without the vertices `t` and `s`.
The edge of `D` that ended at `t` and the edge of `D'` that began at `s` are joined to one edge,
which runs along the first and then along the second.  The other edges, the loops and the numbers of
the ends of edges at the vertices are kept.

See more: sikora-sln-character-varieties-graphs p.8
See more: sikora-sln-character-varieties-graphs p.8
See more: sikora-sln-character-varieties-graphs p.7
Convention: `D` and `D'` may have any other vertices; in the source `s` and `t` are the only `1`-valent vertices of their kind, and the other vertices are `n`-valent sources and sinks. -/
def stackGraph : SikoraGraph where
  V := StackVertex t s
  E := StackEdge t s
  L := D.L ⊕ D'.L
  src := stackEnd ht hs false
  tgt := stackEnd ht hs true
  incidenceIndex := stackIndex ht hs
  incidenceIndex_bijOn := by
    rintro (v | v)
    · refine bijOn_index (bijOn_lowerEdge ht hs false v) (bijOn_lowerEdge ht hs true v) ?_
        (D.incidenceIndex_bijOn v)
      rintro ⟨_ | e | e, _ | _⟩ h
      all_goals first | rfl | cases h
    · refine bijOn_index (bijOn_upperEdge ht hs false v) (bijOn_upperEdge ht hs true v) ?_
        (D'.incidenceIndex_bijOn v)
      rintro ⟨_ | e | e, _ | _⟩ h
      all_goals first | rfl | cases h

/-- Being a source or a sink is a matter of the edges that begin and of the edges that end at a
vertex. -/
theorem ncard_and_forall_ne_iff {E E' V V' : Type*} {a b : E → V} {a' b' : E' → V'} {ψ : E → E'}
    {v : V} {v' : V'} (ha : Set.BijOn ψ {e | a e = v} {e | a' e = v'})
    (hb : Set.BijOn ψ {e | b e = v} {e | b' e = v'}) (n : ℕ) :
    ({e | a e = v}.ncard = n ∧ ∀ e, b e ≠ v) ↔ {e | a' e = v'}.ncard = n ∧ ∀ e, b' e ≠ v' := by
  refine and_congr (by rw [← ha.image_eq, ha.injOn.ncard_image]) ?_
  constructor
  · intro hv e he
    obtain ⟨x, hx, -⟩ := hb.surjOn he
    exact hv x hx
  · exact fun hv e he ↦ hv _ (hb.mapsTo he)

/-- A vertex of `D` is a source of the stacking if it is one of `D`. -/
theorem isSource_inl (n : ℕ) (v : {v // v ≠ t}) :
    (stackGraph ht hs).IsSource n (.inl v) ↔ D.IsSource n v :=
  ncard_and_forall_ne_iff (bijOn_lowerEdge ht hs false v) (bijOn_lowerEdge ht hs true v) n

/-- A vertex of `D` is a sink of the stacking if it is one of `D`. -/
theorem isSink_inl (n : ℕ) (v : {v // v ≠ t}) :
    (stackGraph ht hs).IsSink n (.inl v) ↔ D.IsSink n v :=
  ncard_and_forall_ne_iff (bijOn_lowerEdge ht hs true v) (bijOn_lowerEdge ht hs false v) n

/-- A vertex of `D'` is a source of the stacking if it is one of `D'`. -/
theorem isSource_inr (n : ℕ) (v : {v // v ≠ s}) :
    (stackGraph ht hs).IsSource n (.inr v) ↔ D'.IsSource n v :=
  ncard_and_forall_ne_iff (bijOn_upperEdge ht hs false v) (bijOn_upperEdge ht hs true v) n

/-- A vertex of `D'` is a sink of the stacking if it is one of `D'`. -/
theorem isSink_inr (n : ℕ) (v : {v // v ≠ s}) :
    (stackGraph ht hs).IsSink n (.inr v) ↔ D'.IsSink n v :=
  ncard_and_forall_ne_iff (bijOn_upperEdge ht hs true v) (bijOn_upperEdge ht hs false v) n

/-- The `1`-valent source and the `1`-valent sink are different vertices. -/
theorem ne_of_isGnPrime {n : ℕ} {D : SikoraGraph} {s t : D.V} (h : D.IsGnPrime n s t) : s ≠ t := by
  rintro rfl
  exact h.sink.2 _ ((src_eq_iff h.source _).2 rfl)

/-- The stacking of two graphs with one `1`-valent source, one `1`-valent sink and `n`-valent
sources and sinks is again such a graph, with the source of the first and the sink of the second. -/
theorem isGnPrime_stackGraph {n : ℕ} {s₀ : D.V} {t₀ : D'.V} (hD : D.IsGnPrime n s₀ t)
    (hD' : D'.IsGnPrime n s t₀) :
    (stackGraph hD.sink hD'.source).IsGnPrime n (.inl ⟨s₀, ne_of_isGnPrime hD⟩)
      (.inr ⟨t₀, (ne_of_isGnPrime hD').symm⟩) where
  source := (isSource_inl _ _ 1 ⟨s₀, _⟩).2 hD.source
  sink := (isSink_inr _ _ 1 ⟨t₀, _⟩).2 hD'.sink
  source_unique := by
    rintro (v | v) hv
    · exact congrArg Sum.inl (Subtype.ext (hD.source_unique v ((isSource_inl _ _ 1 v).1 hv)))
    · exact absurd (hD'.source_unique v ((isSource_inr _ _ 1 v).1 hv)) v.2
  sink_unique := by
    rintro (v | v) hv
    · exact absurd (hD.sink_unique v ((isSink_inl _ _ 1 v).1 hv)) v.2
    · exact congrArg Sum.inr (Subtype.ext (hD'.sink_unique v ((isSink_inr _ _ 1 v).1 hv)))
  other := by
    rintro (v | v) hs ht
    · exact (hD.other v (fun h ↦ hs (congrArg Sum.inl (Subtype.ext h))) v.2).imp
        (isSource_inl _ _ n v).2 (isSink_inl _ _ n v).2
    · exact (hD'.other v v.2 (fun h ↦ ht (congrArg Sum.inr (Subtype.ext h)))).imp
        (isSource_inr _ _ n v).2 (isSink_inr _ _ n v).2

end

end Published.Skein
