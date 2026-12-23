import Canon.CobordismProgram.Realisation
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Published5.BordismManifold
import Canon.Published5.ManifoldScanning

/-!
# From bordisms to loops of manifolds

The realisation of the bordism category is compared with an infinite loop space of manifolds, which
have no boundary and are closed as subsets, compact or not. A family of bordisms in `ℝ^r × ℝ^d` over
a simplex gives a family of such manifolds in `ℝ^(d+r)`, its windows, in which the places where the
bordisms are cut are forgotten. These manifolds are bounded in the last `r` directions. Scanning in
these directions turns them into `r`-fold loops. The class of the loops in the colimit over `r`
depends on the family alone, and is natural in the simplex and for unions of disjoint bordisms.

## Main definitions

* `Published5.windowLoop hr`: the family of loops given by a tuple of families of bordisms in
  `ℝ^r × ℝ^d`.
* `Published5.bordismToLoops F E n d`: the comparison map of Γ-spaces.
-/

open Bundle CategoryTheory CobordismProgram Function HigherBord HigherCat Limits Set

noncomputable section

namespace Published5

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {d r n q m : ℕ} {p : StableStrTuple F E n d m (fun _ => q) q}

/-- The entries of a tuple of families of bordisms are embedded in `ℝ^r × ℝ^d`. -/
def FitsIn (p : StableStrTuple F E n d m (fun _ => q) q) (r : ℕ) : Prop :=
  ∀ β, ∃ σ : StrSimplex F E r n d (fun _ => q) q, σ.I = p.1.1 ∧ σ.graphInf = p.1.2 β

/-- The entries with indices in a subset have a union. -/
theorem FitsIn.exists_iUnion (hr : FitsIn p r) (S : Set (Fin m)) :
    ∃ σ : StrSimplex F E r n d (fun _ => q) q,
      σ.I = p.1.1 ∧ σ.graphInf = ⋃ β ∈ S, p.1.2 β := by
  choose σ hσ hσ' using hr
  obtain ⟨τ, hτ, hτ'⟩ := StrSimplex.exists_iUnion_graphInf p.1.1 (fun β : S => σ β)
    (fun β => hσ β) fun β β' h => Disjoint.of_image (f := Total.toInf) (by
      rw [← (σ β).image_graphInf, ← (σ β').image_graphInf, hσ', hσ']
      exact p.2.2 fun h' => h (Subtype.ext h'))
  refine ⟨τ, hτ, hτ'.trans ?_⟩
  rw [biUnion_eq_iUnion]
  exact iUnion_congr fun β => hσ' β

/-- The windows over `s` of a tuple of disjoint families of bordisms, as a tuple of disjoint closed
manifolds of `ℝ^(d+r)`. -/
def windowTuple (hr : FitsIn p r) (s : stdSimplex ℝ (Fin (q + 1))) :
    DisjointManifolds F E n (EuclideanSpace ℝ (Fin (d + r))) (Fin m) where
  part S := windowManifold (hr.exists_iUnion S).choose s
  isDisjointUnion S T h := by
    obtain ⟨hS, hS'⟩ := (hr.exists_iUnion S).choose_spec
    obtain ⟨hT, hT'⟩ := (hr.exists_iUnion T).choose_spec
    obtain ⟨hU, hU'⟩ := (hr.exists_iUnion (S ∪ T)).choose_spec
    constructor
    · refine disjoint_left.2 fun y hyS hyT => ?_
      rw [mem_windowManifold_iff, hS, hS', GraphInf.support, image_iUnion₂, mem_iUnion₂] at hyS
      rw [mem_windowManifold_iff, hT, hT', GraphInf.support, image_iUnion₂, mem_iUnion₂] at hyT
      obtain ⟨β, hβ, hy⟩ := hyS
      obtain ⟨β', hβ', hy'⟩ := hyT
      exact disjoint_left.1 (p.2.2 fun h' : β = β' => disjoint_left.1 h hβ (h' ▸ hβ')) hy hy'
    · rw [graph_windowManifold, graph_windowManifold, graph_windowManifold, hS, hS', hT, hT', hU,
        hU', biUnion_union, preimage_union]

/-- The unions of the windows are given by the parts of the graphs that are seen. -/
theorem graph_windowTuple (hr : FitsIn p r) (s : stdSimplex ℝ (Fin (q + 1))) (S : Set (Fin m)) :
    ((windowTuple hr s).part S).graph =
      windowGraph p.1.1 (.ofStdSimplex s) ⁻¹' ⋃ β ∈ S, p.1.2 β := by
  obtain ⟨hS, hS'⟩ := (hr.exists_iUnion S).choose_spec
  refine (graph_windowManifold _ s).trans ?_
  rw [hS, hS']

/-- The windows are bounded in the last `r` directions, uniformly in the point of the simplex. -/
theorem exists_bound_windowTuple (hr : FitsIn p r) (S : Set (Fin m)) :
    ∃ R : ℝ, ∀ s, ∀ x ∈ ((windowTuple hr s).part S).manifold.1, ∀ j : Fin r,
      |x (Fin.natAdd d j)| ≤ R := by
  obtain ⟨R, hR⟩ := (hr.exists_iUnion S).choose.isBounded.exists_norm_le
  exact ⟨R, fun s x hx j => (norm_le_pi_norm (fun j => x (Fin.natAdd d j)) j).trans
    (hR _ ⟨_, hx, rfl⟩)⟩

/-- The views of a tuple of disjoint manifolds at a point of the cube, for the scanning exponential
`e(m, v) = m + v`. -/
def scanTuple (M : DisjointManifolds F E n (EuclideanSpace ℝ (Fin (d + r))) (Fin m))
    (t : Fin r → unitInterval) :
    DisjointManifolds F E n (EuclideanSpace ℝ (Fin (d + r))) (Fin m) where
  part S := scanView (M.part S) t
  isDisjointUnion S T h := by
    simp only [scanView_eq_translate]
    exact (M.isDisjointUnion S T h).translate _

/-- The views of the windows at the points of the cube form a continuous family. -/
theorem continuous_scanTuple (hr : FitsIn p r) :
    Continuous fun z : stdSimplex ℝ (Fin (q + 1)) × (Fin r → unitInterval) =>
      scanTuple (windowTuple hr z.1) z.2 :=
  DisjointManifolds.continuous_of_part fun S => by
    obtain ⟨R, hR⟩ := exists_bound_windowTuple hr S
    exact (continuous_translate_scanVector (continuous_windowManifold _) hR).congr
      fun z => (scanView_eq_translate _ z.2).symm

variable (F E n m) in
/-- The space of `r`-fold loops of tuples of disjoint closed manifolds of `ℝ^(d+r)`. -/
abbrev TupleLoops (d r : ℕ) : TopCat :=
  loopStage (spectrumShift (tupleSpectrum F E n m) d) r

/-- The loops of a tuple of families of bordisms in `ℝ^r × ℝ^d`: over a point of the simplex the
loop of the views of the windows from the points of the last `r` axes. -/
def windowLoop (hr : FitsIn p r) : C(stdSimplex ℝ (Fin (q + 1)), TupleLoops F E n m d r) :=
  have h (s) := (continuous_scanTuple hr).comp (.prodMk_right s)
  ⟨fun s => ⟨⟨scanTuple (windowTuple hr s), h s⟩, fun _ ht =>
      DisjointManifolds.ext (funext fun _ => scanView_of_mem_boundary _ ht)⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_scanTuple hr)).subtype_mk _⟩

/-- A vector with last coordinate zero comes from the smaller space. -/
theorem addLast_dropLast {N : ℕ} {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : x (Fin.last N) = 0) :
    addLast N (dropLast N x) = x := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [addLast_last, hx]
  · rw [addLast_castSucc]
    rfl

/-- A vector of `ℝ^(r+1)` that is one of `ℝ^r` in `ℝ^∞` has last coordinate zero. -/
theorem apply_last_eq_zero {v : Fin (r + 1) → ℝ} {w : Fin r → ℝ}
    (h : extendZero (r + 1) v = extendZero r w) : v (Fin.last r) = 0 := by
  simpa [extendZero, Fin.last] using congrFun h r

/-- The windows in `ℝ^(d+r+1)` are the stabilisations of those in `ℝ^(d+r)`. -/
theorem stabilise_windowTuple (hr : FitsIn p r) (hr' : FitsIn p (r + 1)) (s) (S : Set (Fin m)) :
    stabilise F E n (d + r) ((windowTuple hr s).part S) = (windowTuple hr' s).part S := by
  refine ManifoldSpace.graph_injective
    ((ManifoldSpace.graph_push _ _ (dropLast_addLast (d + r)) _).trans ?_)
  rw [graph_windowTuple, graph_windowTuple]
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (congrArg (· ∈ ⋃ β ∈ S, p.1.2 β) (windowGraph_addLast p.1.1 (.ofStdSimplex s) z)).mpr hz
  · obtain ⟨β, -, hβ⟩ := mem_iUnion₂.1 hz
    obtain ⟨σ, -, hσ⟩ := hr β
    rw [← hσ] at hβ
    obtain ⟨v, hv⟩ := hβ
    have h1 : addLast (d + r) (dropLast (d + r) z.1.1) = z.1.1 :=
      addLast_dropLast (apply_last_eq_zero (v := fun j => z.1.1 (Fin.natAdd d j)) (w := v.1.1.1)
        (congrArg (fun y => y.1.1.1) hv).symm)
    have h2 : addLast (d + r) (dropLast (d + r) z.1.2) = z.1.2 := by
      refine addLast_dropLast (apply_last_eq_zero
        (v := fun j => z.1.2 (Fin.natAdd d j)) (w := v.1.2.1) ?_)
      rw [← show _ = extendZero (r + 1) (fun j => z.1.2 (Fin.natAdd d j)) from
        congrArg (fun y => extendZero (r + 1) y.1) (fderiv_windowPoint_apply p.1.1 _ z.1.1 z.1.2)]
      exact (congrArg (fun y => y.1.2.1) hv).symm
    refine ⟨((dropLast (d + r) z.1.1, dropLast (d + r) z.1.2), z.2), ?_,
      Prod.ext (Prod.ext h1 h2) rfl⟩
    rw [mem_preimage, ← windowGraph_addLast, h1, h2]
    exact hz

/-- The loops in the next dimension are the suspensions of the loops. -/
theorem windowLoop_succ (hr : FitsIn p r) (hr' : FitsIn p (r + 1)) (s) :
    loopStageSucc (spectrumShift (tupleSpectrum F E n m) d) r (windowLoop hr s) =
      windowLoop hr' s :=
  GenLoop.ext _ _ fun t => DisjointManifolds.ext (funext fun S =>
    (suspendManifold_scanView ((windowTuple hr s).part S) t).trans
      (congrArg (scanView (k := d) (q := r + 1) · t) (stabilise_windowTuple hr hr' s S)))

/-- The windows of the image of a simplex under a simplicial operator. -/
theorem windowTuple_map {q' : ℕ} (f : Fin (q' + 1) →o Fin (q + 1)) (hr : FitsIn p r)
    (hr' : FitsIn ((p.spatial f).reindex fun _ => f) r) (s : stdSimplex ℝ (Fin (q' + 1))) :
    windowTuple hr' s = windowTuple hr (stdSimplex.map f s) := by
  refine DisjointManifolds.ext (funext fun S => ManifoldSpace.graph_injective ?_)
  rw [graph_windowTuple, graph_windowTuple, ← ExtSimplex.map_ofStdSimplex]
  ext z
  simp only [mem_preimage, mem_iUnion₂]
  refine exists₂_congr fun β _ => ?_
  rw [← windowGraph_map]
  exact and_iff_left (windowTotal_mem_boxFamily _ s.2.1 _)

/-- Simplicial operators keep the surrounding space. -/
theorem FitsIn.map {q' : ℕ} (f : Fin (q' + 1) →o Fin (q + 1)) (hr : FitsIn p r) :
    FitsIn ((p.spatial f).reindex fun _ => f) r := fun β => by
  obtain ⟨σ, hI, hG⟩ := hr β
  refine ⟨(σ.spatial f).reindex fun _ => f, ?_, ?_⟩
  · change (fun i => ((σ.I i).spatial f).reindex f) = fun i => ((p.1.1 i).spatial f).reindex f
    rw [hI]
  · rw [StrSimplex.graphInf_reindex, StrSimplex.graphInf_spatial, hG]
    change _ ∩ {z : GraphInf F E d q' |
      z.1.1.2 ∈ boxFamily fun i => ((σ.I i).spatial f).reindex f} = _
    rw [hI]
    rfl

/-- The simplex of the colimit of the loop spaces given by a tuple of families of bordisms in
`ℝ^r × ℝ^d`. -/
def loopClass {L : SimplexCategoryᵒᵖ}
    {p : StableStrTuple F E n d m (fun _ => L.unop.len) L.unop.len} (hr : FitsIn p r) :
    ((manifoldGamma F E n d).obj m).obj L :=
  (colimit.ι (loopSystem (spectrumShift (tupleSpectrum F E n m) d)) r).app L
    ((TopCat.toSSetObjEquiv _ L).symm (windowLoop hr))

/-- The surrounding space may be enlarged. -/
theorem FitsIn.mono {r' : ℕ} (hr : FitsIn p r) (h : r ≤ r') : FitsIn p r' := fun β => by
  obtain ⟨σ, hI, hG⟩ := hr β
  obtain ⟨τ, hτ, hτ'⟩ := σ.exists_graphInf_eq h
  exact ⟨τ, hτ.trans hI, hτ'.trans hG⟩

/-- The simplex stays the same in the next dimension. -/
theorem loopClass_succ {L : SimplexCategoryᵒᵖ}
    {p : StableStrTuple F E n d m (fun _ => L.unop.len) L.unop.len}
    (hr : FitsIn p r) (hr' : FitsIn p (r + 1)) : loopClass hr = loopClass hr' := by
  have h : ((loopSystem (spectrumShift (tupleSpectrum F E n m) d)).map (homOfLE r.le_succ)).app L
      ((TopCat.toSSetObjEquiv _ L).symm (windowLoop hr)) =
        (TopCat.toSSetObjEquiv _ L).symm (windowLoop hr') := by
    simp only [loopSystem]
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (TopCat.toSSetObjEquiv _ L).injective
      (ContinuousMap.ext fun s => windowLoop_succ hr hr' s)
  rw [loopClass, ← colimit.w _ (homOfLE r.le_succ)]
  exact congrArg
    ((colimit.ι (loopSystem (spectrumShift (tupleSpectrum F E n m) d)) (r + 1)).app L) h

/-- The simplex does not depend on the surrounding space. -/
theorem loopClass_eq {L : SimplexCategoryᵒᵖ}
    {p : StableStrTuple F E n d m (fun _ => L.unop.len) L.unop.len} {r' : ℕ}
    (hr : FitsIn p r) (hr' : FitsIn p r') : loopClass hr = loopClass hr' := by
  have key {r r' : ℕ} (h : r ≤ r') (hr : FitsIn p r) : loopClass hr = loopClass (hr.mono h) := by
    induction r', h using Nat.le_induction with
    | base => rfl
    | succ r' h ih => exact ih.trans (loopClass_succ _ _)
  exact (key (le_max_left r r') hr).trans (key (le_max_right r r') hr').symm

/-- The construction commutes with the simplicial operators. -/
theorem loopClass_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    {p : StableStrTuple F E n d m (fun _ => L.unop.len) L.unop.len} (hr : FitsIn p r) :
    ((manifoldGamma F E n d).obj m).map f (loopClass hr) =
      loopClass (L := L') (hr.map f.unop.toOrderHom) := by
  refine (NatTrans.naturality_apply (colimit.ι (loopSystem
    (spectrumShift (tupleSpectrum F E n m) d)) r) f _).symm.trans ?_
  refine congrArg ((colimit.ι (loopSystem (spectrumShift (tupleSpectrum F E n m) d)) r).app L') ?_
  refine (TopCat.toSSetObjEquiv _ L').injective (ContinuousMap.ext fun s => ?_)
  refine (toSSet_map_apply (TupleLoops F E n m d r) f _ s).trans ?_
  exact GenLoop.ext _ _ fun t => congrArg (scanTuple · t)
    (windowTuple_map f.unop.toOrderHom hr _ s).symm

/-- Unions of the entries keep the surrounding space. -/
theorem FitsIn.gamma {m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (hr : FitsIn p r) :
    FitsIn (p.gamma f) r := fun j => by
  obtain ⟨σ, hI, hG⟩ := hr.exists_iUnion {β | f β.succ = j.succ}
  exact ⟨σ, hI, hG⟩

/-- The windows of the unions of entries are the unions of their windows. -/
theorem windowTuple_gamma {m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (hr : FitsIn p r)
    (hr' : FitsIn (p.gamma f) r) (s : stdSimplex ℝ (Fin (q + 1))) :
    windowTuple hr' s = DisjointManifolds.map f (windowTuple hr s) := by
  refine DisjointManifolds.ext (funext fun S => ManifoldSpace.graph_injective ?_)
  refine (graph_windowTuple hr' s S).trans (Eq.trans ?_ (graph_windowTuple hr s _).symm)
  congr 1
  ext z
  simp only [StableStrTuple.gamma, DisjointManifolds.pointedPreimage, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j, hj, β, hβ, hz⟩
    exact ⟨β, ⟨j, hj, hβ.symm⟩, hz⟩
  · rintro ⟨β, ⟨j, hj, hβ⟩, hz⟩
    exact ⟨j, hj, β, hβ.symm, hz⟩

/-- The construction commutes with the maps of finite pointed sets. -/
theorem loopClass_gamma {m m' : SegalGamma} (f : m ⟶ m') {L : SimplexCategoryᵒᵖ}
    {p : StableStrTuple F E n d m (fun _ => L.unop.len) L.unop.len} (hr : FitsIn p r) :
    ((manifoldGamma F E n d).map f).app L (loopClass hr) =
      loopClass (hr.gamma f.hom.toFun) := by
  refine (congrArg (fun g => g.app L ((TopCat.toSSetObjEquiv _ L).symm (windowLoop hr)))
    (ι_colimMap (loopSystemMap (spectrumShiftMap ((tupleSpectra F E n).map f) d)) r)).trans ?_
  refine congrArg ((colimit.ι (loopSystem (spectrumShift (tupleSpectrum F E n m') d)) r).app L) ?_
  refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun s => ?_)
  exact GenLoop.ext _ _ fun t => congrArg (scanTuple · t)
    (windowTuple_gamma f.hom.toFun hr _ s).symm

variable (F E)

/-- The **comparison map from bordisms to loops of manifolds**, as a map of Γ-spaces: from the
realisation of the spaces of `n`-dimensional bordisms with an `(X, E)`-structure, which may be cut
in `d` directions, to the colimit over `r` of the loop spaces `Ω^r Ψ_E(ℝ^(d+r))`. It is the
composite of a map `u`, which forgets where the bordisms are cut, and the scanning map `s`. A
`q`-simplex of the realisation is a family of bordisms in `ℝ^r × ℝ^d` over a simplex, with intervals
`[a_0, b_0], …, [a_q, b_q]` in each direction of cutting. Over a point `t` of the standard simplex
the part of the bordism in the box with the sides `(∑ t_j a_j, ∑ t_j b_j)` becomes a manifold in
`ℝ^(d+r)`, closed as a subset, when the box is stretched to `ℝ^d`. The views of this manifold from
the points of the last `r` axes form a loop, which begins and ends at the empty manifold.

See more: schommer-pries-invertible-tft p.38
See more: schommer-pries-invertible-tft p.24
See more: schommer-pries-invertible-tft p.52
Convention: s is the scanning map for e(m,v) = m + v on ℝ^(d+r), read at the points m of the last r axes with t_i = 1/(1+exp(m_i)), the last axis first. Bordisms lie in boxes, so u stretches the mean of the cutting intervals to ℝ by 1/(1+exp(-x)), in all d directions at once. E_∞-structures are Γ-spaces. -/
def bordismToLoops (n d : ℕ) : PBordStrGamma F E n d ⋙ realisation d ⟶ manifoldGamma F E n d where
  app m :=
    { app := fun L => TypeCat.ofHom fun p : StableStrTuple F E n d m _ _ =>
        loopClass (L := L) (p := p) p.2.1.choose_spec
      naturality := fun L L' f => by
        ext p
        exact (loopClass_eq _ _).trans (loopClass_map f (p := p) p.2.1.choose_spec).symm }
  naturality m m' f := by
    ext L p
    exact (loopClass_eq _ _).trans (loopClass_gamma f (p := p) p.2.1.choose_spec).symm

end Published5
