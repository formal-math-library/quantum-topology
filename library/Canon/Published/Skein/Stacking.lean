/-
The stacking product of relative graphs in a thickened space.
-/
import Canon.Lemmas.Skein.HalfInterval
import Canon.Published.Skein.StackGraph

/-!
# The stacking product of relative graphs

A relative graph in `X × [0, 1]` is a graph with one `1`-valent source and one `1`-valent sink, and
a map of it to `X × [0, 1]` with the source at `(x₀, 0)` and the sink at `(x₀, 1)`.  To stack two of
them, one compresses the first into `X × [0, 1/2]` and the second into `X × [1/2, 1]`, and joins the
edges that meet at `(x₀, 1/2)`.  On the homotopy classes of relative graphs this is the product of
the relative graph algebra.

## Main definitions

* `Published.Skein.stackRep`: the stacking of two relative graphs.
* `Published.Skein.stack`: the stacking product of two classes of relative graphs.
-/

namespace Published.Skein

open _root_.Skein _root_.Skein.SikoraGraph unitInterval

noncomputable section

section Map

variable {D D' : SikoraGraph} {t : D.V} {s : D'.V} {Y : Type*} [TopologicalSpace Y]

/-- The path in `Y` along the edge `e` of a graph that is mapped to `Y`. -/
def edgePath (F : C(D.Realization, Y)) (e : D.E) :
    Path (F (D.vertex (D.src e))) (F (D.vertex (D.tgt e))) where
  toFun τ := F (Quot.mk _ (.inr (.inl (e, τ))))
  continuous_toFun := F.continuous.comp (continuous_quot_mk.comp (continuous_inr.comp
    (continuous_inl.comp (continuous_const.prodMk continuous_id))))
  source' := congrArg F (Quot.sound (Glue.src e))
  target' := congrArg F (Quot.sound (Glue.tgt e))

/-- The loop in `Y` along the loop `l` of a graph that is mapped to `Y`. -/
def loopMap (F : C(D.Realization, Y)) (l : D.L) : C(I, Y) :=
  F.comp ⟨fun τ ↦ Quot.mk _ (.inr (.inr (l, τ))), continuous_quot_mk.comp (continuous_inr.comp
    (continuous_inr.comp (continuous_const.prodMk continuous_id)))⟩

variable (ht : D.IsSink 1 t) (hs : D'.IsSource 1 s) (F : C(D.Realization, Y))
  (G : C(D'.Realization, Y)) (h : F (D.vertex t) = G (D'.vertex s))

/-- The images of the vertices of the stacking of `D` and `D'`. -/
def stackVertexMap : StackVertex t s → Y :=
  Sum.elim (fun v ↦ F (D.vertex v)) fun v ↦ G (D'.vertex v)

/-- The paths along the edges of the stacking of `D` and `D'`: the joined edge runs along the last
edge of `D`, then along the first edge of `D'`. -/
def stackEdgePath : (e : StackEdge t s) →
    Path (stackVertexMap F G (stackEnd ht hs false e)) (stackVertexMap F G (stackEnd ht hs true e))
  | some (.inl e) => edgePath F e
  | some (.inr e) => edgePath G e
  | none => (edgePath F (lastEdge ht)).trans ((edgePath G (firstEdge hs)).cast
      (by rw [(tgt_eq_iff ht _).2 rfl, (src_eq_iff hs _).2 rfl, h]) rfl)

/-- The map of the stacking of `D` and `D'` to `Y` that is given by maps of `D` and of `D'` which
agree at the sink `t` and the source `s`. -/
def stackMap : C((stackGraph ht hs).Realization, Y) :=
  liftCells (D := stackGraph ht hs)
    ⟨Sum.elim (stackVertexMap F G) (Sum.elim (fun a ↦ stackEdgePath ht hs F G h a.1 a.2)
      fun a ↦ Sum.elim (loopMap F) (loopMap G) a.1 a.2),
      continuous_of_discreteTopology.sumElim
        (((continuous_prod_of_discrete_left (α := (stackGraph ht hs).E)).2
          fun e ↦ (stackEdgePath ht hs F G h e).continuous).sumElim
          ((continuous_prod_of_discrete_left (α := (stackGraph ht hs).L)).2
            fun l ↦ (Sum.elim (loopMap F) (loopMap G) l).continuous))⟩
    fun _ _ hg ↦ by
      cases hg with
      | src e => exact (stackEdgePath ht hs F G h e).source
      | tgt e => exact (stackEdgePath ht hs F G h e).target
      | loop l =>
        rcases l with l | l
        · exact congrArg F (Quot.sound (Glue.loop l))
        · exact congrArg G (Quot.sound (Glue.loop l))

/-- The map on the joined edge. -/
theorem stackEdgePath_none_apply (τ : I) :
    stackEdgePath ht hs F G h none τ =
      if hτ : (τ : ℝ) ≤ 1 / 2 then
        edgePath F (lastEdge ht) ⟨2 * τ, (mul_pos_mem_iff zero_lt_two).2 ⟨τ.2.1, hτ⟩⟩
      else edgePath G (firstEdge hs)
        ⟨2 * τ - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hτ).le, τ.2.2⟩⟩ :=
  Path.trans_apply _ _ τ

/-- The map of the stacking is natural in the target. -/
theorem comp_stackMap {Z : Type*} [TopologicalSpace Z] (φ : C(Y, Z)) :
    φ.comp (stackMap ht hs F G h) = stackMap ht hs (φ.comp F) (φ.comp G) (congrArg φ h) := by
  ext ⟨(v | v) | ⟨_ | e | e, τ⟩ | ⟨l | l, τ⟩⟩
  case mk.inr.inl.none =>
    change φ (stackEdgePath ht hs F G h none τ) = stackEdgePath ht hs (φ.comp F) (φ.comp G)
      (congrArg φ h) none τ
    rw [stackEdgePath_none_apply, stackEdgePath_none_apply]
    split_ifs <;> rfl
  all_goals rfl

/-- Homotopies of the two maps that fix the `1`-valent vertices give a homotopy of the map of the
stacking that fixes them. -/
theorem homotopicRel_stackMap {F₀ F₁ : C(D.Realization, Y)} {G₀ G₁ : C(D'.Realization, Y)}
    {s₀ : {v // v ≠ t}} {t₀ : {v // v ≠ s}} (h₀ : F₀ (D.vertex t) = G₀ (D'.vertex s))
    (h₁ : F₁ (D.vertex t) = G₁ (D'.vertex s))
    (hF : F₀.HomotopicRel F₁ {D.vertex s₀, D.vertex t})
    (hG : G₀.HomotopicRel G₁ {D'.vertex s, D'.vertex t₀}) :
    (stackMap ht hs F₀ G₀ h₀).HomotopicRel (stackMap ht hs F₁ G₁ h₁)
      {(stackGraph ht hs).vertex (.inl s₀), (stackGraph ht hs).vertex (.inr t₀)} := by
  obtain ⟨H⟩ := hF
  obtain ⟨H'⟩ := hG
  let A : C(D.Realization, C(I, Y)) := (H.toContinuousMap.comp .prodSwap).curry
  let B : C(D'.Realization, C(I, Y)) := (H'.toContinuousMap.comp .prodSwap).curry
  have hAB : A (D.vertex t) = B (D'.vertex s) := by
    ext τ
    exact (H.eq_fst τ (Or.inr rfl)).trans (h₀.trans (H'.eq_fst τ (Or.inl rfl)).symm)
  let K := stackMap ht hs A B hAB
  let ev (τ : I) : C(C(I, Y), Y) := ⟨fun γ ↦ γ τ, continuous_eval_const τ⟩
  have hK {τ : I} {F : C(D.Realization, Y)} {G : C(D'.Realization, Y)}
      (h : F (D.vertex t) = G (D'.vertex s)) (hA : (ev τ).comp A = F) (hB : (ev τ).comp B = G)
      (x : (stackGraph ht hs).Realization) : K x τ = stackMap ht hs F G h x := by
    subst hA hB
    exact DFunLike.congr_fun (comp_stackMap ht hs A B hAB (ev τ)) x
  refine ⟨⟨⟨K.uncurry.comp .prodSwap, fun x ↦ hK h₀ ?_ ?_ x, fun x ↦ hK h₁ ?_ ?_ x⟩, ?_⟩⟩
  · exact ContinuousMap.ext H.apply_zero
  · exact ContinuousMap.ext H'.apply_zero
  · exact ContinuousMap.ext H.apply_one
  · exact ContinuousMap.ext H'.apply_one
  · rintro τ x (rfl | rfl)
    · exact H.eq_fst τ (Or.inl rfl)
    · exact H'.eq_fst τ (Or.inr rfl)

end Map

section Iso

variable {D D' D₁ D₁' : SikoraGraph} {t : D.V} {s : D'.V} {t₁ : D₁.V} {s₁ : D₁'.V}
  (ht : D.IsSink 1 t) (hs : D'.IsSource 1 s) (ht₁ : D₁.IsSink 1 t₁) (hs₁ : D₁'.IsSource 1 s₁)
  (φ : Iso D D₁) (ψ : Iso D' D₁') (hφ : φ.V t = t₁) (hψ : ψ.V s = s₁)

include hφ in
/-- An isomorphism carries the last edge over. -/
theorem map_lastEdge : φ.E (lastEdge ht) = lastEdge ht₁ :=
  (tgt_eq_iff ht₁ _).1 (by rw [φ.tgt_comm, (tgt_eq_iff ht _).2 rfl, hφ])

include hψ in
/-- An isomorphism carries the first edge over. -/
theorem map_firstEdge : ψ.E (firstEdge hs) = firstEdge hs₁ :=
  (src_eq_iff hs₁ _).1 (by rw [ψ.src_comm, (src_eq_iff hs _).2 rfl, hψ])

/-- Isomorphisms of the two graphs give an isomorphism of the stackings. -/
def stackIso : Iso (stackGraph ht hs) (stackGraph ht₁ hs₁) where
  V := Equiv.sumCongr (φ.V.subtypeEquiv fun v ↦ by rw [← hφ, ne_eq, ne_eq, φ.V.apply_eq_iff_eq])
    (ψ.V.subtypeEquiv fun v ↦ by rw [← hψ, ne_eq, ne_eq, ψ.V.apply_eq_iff_eq])
  E := Equiv.optionCongr (Equiv.sumCongr
    (φ.E.subtypeEquiv fun e ↦ by rw [← hφ, φ.tgt_comm, ne_eq, ne_eq, φ.V.apply_eq_iff_eq])
    (ψ.E.subtypeEquiv fun e ↦ by rw [← hψ, ψ.src_comm, ne_eq, ne_eq, ψ.V.apply_eq_iff_eq]))
  L := Equiv.sumCongr φ.L ψ.L
  src_comm := by
    rintro (_ | e | e)
    · exact congrArg Sum.inl (Subtype.ext
        ((congrArg D₁.src (map_lastEdge ht ht₁ φ hφ)).symm.trans (φ.src_comm _)))
    · exact congrArg Sum.inl (Subtype.ext (φ.src_comm _))
    · exact congrArg Sum.inr (Subtype.ext (ψ.src_comm _))
  tgt_comm := by
    rintro (_ | e | e)
    · exact congrArg Sum.inr (Subtype.ext
        ((congrArg D₁'.tgt (map_firstEdge hs hs₁ ψ hψ)).symm.trans (ψ.tgt_comm _)))
    · exact congrArg Sum.inl (Subtype.ext (φ.tgt_comm _))
    · exact congrArg Sum.inr (Subtype.ext (ψ.tgt_comm _))
  index_comm := by
    rintro ⟨_ | e | e, b⟩
    · cases b
      · exact (congrArg (fun e ↦ D₁.incidenceIndex (e, false))
          (map_lastEdge ht ht₁ φ hφ)).symm.trans (φ.index_comm (_, false))
      · exact (congrArg (fun e ↦ D₁'.incidenceIndex (e, true))
          (map_firstEdge hs hs₁ ψ hψ)).symm.trans (ψ.index_comm (_, true))
    · exact φ.index_comm (e, b)
    · exact ψ.index_comm (e, b)

/-- The map of the stacking is natural in the two graphs. -/
theorem stackMap_comp_realize {Y : Type*} [TopologicalSpace Y] (F : C(D₁.Realization, Y))
    (G : C(D₁'.Realization, Y)) (h₁ : F (D₁.vertex t₁) = G (D₁'.vertex s₁))
    (h : (F.comp φ.realize) (D.vertex t) = (G.comp ψ.realize) (D'.vertex s)) :
    (stackMap ht₁ hs₁ F G h₁).comp (stackIso ht hs ht₁ hs₁ φ ψ hφ hψ).realize =
      stackMap ht hs (F.comp φ.realize) (G.comp ψ.realize) h := by
  ext ⟨(v | v) | ⟨_ | e | e, τ⟩ | ⟨l | l, τ⟩⟩
  case mk.inr.inl.none =>
    change stackEdgePath ht₁ hs₁ F G h₁ none τ =
      stackEdgePath ht hs (F.comp φ.realize) (G.comp ψ.realize) h none τ
    rw [stackEdgePath_none_apply, stackEdgePath_none_apply, ← map_lastEdge ht ht₁ φ hφ,
      ← map_firstEdge hs hs₁ ψ hψ]
    rfl
  all_goals rfl

/-- An isomorphism carries sinks to sinks. -/
theorem isSink_map {m : ℕ} {v : D.V} (h : D.IsSink m v) : D₁.IsSink m (φ.V v) := by
  have hb : Set.BijOn φ.E {e | D.tgt e = v} {e | D₁.tgt e = φ.V v} :=
    φ.E.bijOn fun e ↦ by rw [Set.mem_ofPred_eq, φ.tgt_comm, φ.V.apply_eq_iff_eq]; rfl
  have ha : Set.BijOn φ.E {e | D.src e = v} {e | D₁.src e = φ.V v} :=
    φ.E.bijOn fun e ↦ by rw [Set.mem_ofPred_eq, φ.src_comm, φ.V.apply_eq_iff_eq]; rfl
  exact (ncard_and_forall_ne_iff hb ha m).1 h

/-- An isomorphism carries sources to sources. -/
theorem isSource_map {m : ℕ} {v : D.V} (h : D.IsSource m v) : D₁.IsSource m (φ.V v) := by
  have hb : Set.BijOn φ.E {e | D.tgt e = v} {e | D₁.tgt e = φ.V v} :=
    φ.E.bijOn fun e ↦ by rw [Set.mem_ofPred_eq, φ.tgt_comm, φ.V.apply_eq_iff_eq]; rfl
  have ha : Set.BijOn φ.E {e | D.src e = v} {e | D₁.src e = φ.V v} :=
    φ.E.bijOn fun e ↦ by rw [Set.mem_ofPred_eq, φ.src_comm, φ.V.apply_eq_iff_eq]; rfl
  exact (ncard_and_forall_ne_iff ha hb m).1 h

end Iso

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- The compression `(x, τ) ↦ (x, τ / 2)` of `X × [0, 1]` into `X × [0, 1/2]`. -/
def compressLower : C(X × I, X × I) :=
  .prodMap (.id X) ⟨lowerHalf, continuous_lowerHalf⟩

/-- The compression `(x, τ) ↦ (x, τ / 2 + 1/2)` of `X × [0, 1]` into `X × [1/2, 1]`. -/
def compressUpper : C(X × I, X × I) :=
  .prodMap (.id X) ⟨upperHalf, continuous_upperHalf⟩

/-- After the compressions the sink of the first graph and the source of the second have the same
image, the point `(x₀, 1/2)`. -/
theorem compressLower_map_t (f g : RelGraphRep X x₀ n) :
    (compressLower.comp f.map) (f.graph.vertex f.t) =
      (compressUpper.comp g.map) (g.graph.vertex g.s) := by
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, f.map_t, g.map_s]
  exact Prod.ext rfl lowerHalf_one

/-- The stacking of the relative graphs `f` and `g` in `X × [0, 1]`, with `f` below `g`.  Its graph
is the stacking of the two graphs, in which the edge of `f` that ends at the sink is joined to the
edge of `g` that begins at the source.  Its map is `f`, compressed into `X × [0, 1/2]`, and `g`,
compressed into `X × [1/2, 1]`.

See more: sikora-sln-character-varieties-graphs p.8
See more: sikora-sln-character-varieties-graphs p.8
See more: sikora-sln-character-varieties-graphs p.7
Convention: `X` is any space and `n` any natural number; the joined edge runs along its two parts on the two halves of its parameter interval. -/
def stackRep (f g : RelGraphRep X x₀ n) : RelGraphRep X x₀ n where
  graph := stackGraph f.isGnPrime.sink g.isGnPrime.source
  s := .inl ⟨f.s, ne_of_isGnPrime f.isGnPrime⟩
  t := .inr ⟨g.t, (ne_of_isGnPrime g.isGnPrime).symm⟩
  isGnPrime := isGnPrime_stackGraph f.isGnPrime g.isGnPrime
  map := stackMap _ _ (compressLower.comp f.map) (compressUpper.comp g.map)
    (compressLower_map_t f g)
  map_s := (congrArg compressLower f.map_s).trans (Prod.ext rfl lowerHalf_zero)
  map_t := (congrArg compressUpper g.map_t).trans (Prod.ext rfl upperHalf_one)

/-- The class of the stacking depends only on the classes of the two graphs. -/
theorem exists_iso_stackRep {f f' g g' : RelGraphRep X x₀ n}
    (hf : ∃ φ : Iso f.graph f'.graph,
      (f'.map.comp φ.realize).HomotopicRel f.map {f.graph.vertex f.s, f.graph.vertex f.t})
    (hg : ∃ ψ : Iso g.graph g'.graph,
      (g'.map.comp ψ.realize).HomotopicRel g.map {g.graph.vertex g.s, g.graph.vertex g.t}) :
    ∃ χ : Iso (stackRep f g).graph (stackRep f' g').graph,
      ((stackRep f' g').map.comp χ.realize).HomotopicRel (stackRep f g).map
        {(stackRep f g).graph.vertex (stackRep f g).s,
          (stackRep f g).graph.vertex (stackRep f g).t} := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨ψ, hψ⟩ := hg
  have ht : φ.V f.t = f'.t := f'.isGnPrime.sink_unique _ (isSink_map φ f.isGnPrime.sink)
  have hs : ψ.V g.s = g'.s := g'.isGnPrime.source_unique _ (isSource_map ψ g.isGnPrime.source)
  have h : ((compressLower.comp f'.map).comp φ.realize) (f.graph.vertex f.t) =
      ((compressUpper.comp g'.map).comp ψ.realize) (g.graph.vertex g.s) :=
    (congrArg (fun v ↦ compressLower (f'.map (f'.graph.vertex v))) ht).trans
      ((compressLower_map_t f' g').trans
        (congrArg (fun v ↦ compressUpper (g'.map (g'.graph.vertex v))) hs).symm)
  refine ⟨stackIso _ _ _ _ φ ψ ht hs, ?_⟩
  exact stackMap_comp_realize _ _ _ _ φ ψ ht hs _ _ (compressLower_map_t f' g') h ▸
    homotopicRel_stackMap _ _ h (compressLower_map_t f g) (hφ.comp_continuousMap compressLower)
      (hψ.comp_continuousMap compressUpper)

/-- A relative graph is equivalent to itself. -/
theorem exists_iso_self (f : RelGraphRep X x₀ n) : ∃ φ : Iso f.graph f.graph,
    (f.map.comp φ.realize).HomotopicRel f.map {f.graph.vertex f.s, f.graph.vertex f.t} := by
  refine ⟨⟨.refl _, .refl _, .refl _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩
  convert ContinuousMap.HomotopicRel.refl _
  ext ⟨v | ⟨e, τ⟩ | ⟨l, τ⟩⟩ <;> rfl

/-- The stacking product of two relative graphs in `X × [0, 1]`, taken up to homotopy relative to
the end points: the class of the stacking of representatives, with the first factor below the
second.  It is the product of the relative graph algebra.

See more: sikora-sln-character-varieties-graphs p.8
See more: sikora-sln-character-varieties-graphs p.7
See more: sikora-sln-character-varieties-graphs p.8
Convention: `X` is any space and `n` any natural number. -/
def stack : RelGraphIn X x₀ n → RelGraphIn X x₀ n → RelGraphIn X x₀ n :=
  Quot.map₂ stackRep (fun f _ _ h ↦ exists_iso_stackRep (exists_iso_self f) h)
    fun _ _ g h ↦ exists_iso_stackRep h (exists_iso_self g)

end

end Published.Skein
