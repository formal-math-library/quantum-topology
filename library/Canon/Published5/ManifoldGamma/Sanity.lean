import Canon.CobordismProgram.InfiniteLoop.Sanity
import Canon.Lemmas.Published5.ManifoldLoops
import Canon.Lemmas.Published5.ManifoldUnion
import Canon.Published5.CircleManifold
import Canon.Published5.ManifoldGamma

/-!
# Tests for the Γ-space of loops of manifolds

* A tuple is the same as the family of its entries, which are any disjoint structured manifolds, and
  the topology is that of the product.
* A map of finite pointed sets acts on tuples by unions.
* Example: two circles around the origin of the plane form a tuple if their radii are different.
* The Γ-space is a point at `⟨0⟩` and the colimit of the spaces `Ω^q Ψ_E(ℝ^(k+q))` at `⟨1⟩`. At
  `⟨m⟩` it consists of the families of `m` loops of manifolds that are disjoint at each time. The
  Segal maps give the members of a family and other maps of pointed sets unite them.
-/

namespace Published5.ManifoldGammaSanity

open Bundle CategoryTheory CobordismProgram Function HigherBord HigherCat Limits Set Topology

section Entries

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Type}

/-- The entries of a tuple are disjoint. -/
theorem disjoint_entry (M : DisjointManifolds F E d V A) {a b : A} (h : a ≠ b) :
    Disjoint (M.part {a}).manifold.1 (M.part {b}).manifold.1 :=
  (M.isDisjointUnion {a} {b} (disjoint_singleton.2 h)).1

variable [Finite A]

/-- The manifold of a set of indices is the union of the entries with these indices. -/
theorem graph_part (M : DisjointManifolds F E d V A) (S : Set A) :
    (M.part S).graph = ⋃ a ∈ S, (M.part {a}).graph := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    have h : (M.part ∅).manifold.1 = ∅ :=
      disjoint_self.1 (M.isDisjointUnion ∅ ∅ (disjoint_empty _)).1
    rw [biUnion_empty]
    exact eq_empty_of_forall_notMem fun _ ⟨q, _⟩ => h.le q.2.1
  | @insert a S ha _ hS =>
    rw [biUnion_insert, ← hS, insert_eq]
    exact (M.isDisjointUnion {a} S (disjoint_singleton_left.2 ha)).2

/-- A tuple is determined by its entries. -/
theorem eq_of_entry_eq {M N : DisjointManifolds F E d V A} (h : ∀ a, M.part {a} = N.part {a}) :
    M = N := by
  refine DisjointManifolds.ext (funext fun S => ManifoldSpace.graph_injective ?_)
  rw [graph_part, graph_part]
  exact iUnion₂_congr fun a _ => congrArg _ (h a)

/-- **The entries of the tuples are the families of disjoint manifolds**: each such family comes
from exactly one tuple. -/
theorem existsUnique_entry_eq (f : A → ManifoldSpace F E d V)
    (hf : Pairwise (Disjoint on fun a => (f a).manifold.1)) :
    ∃! M : DisjointManifolds F E d V A, ∀ a, M.part {a} = f a := by
  choose P hP using fun S : Set A => ManifoldSpace.exists_graph_eq (fun a : S => f a)
    fun a b h => hf fun h' => h (Subtype.ext h')
  have hPf (a : A) : P {a} = f a := ManifoldSpace.graph_injective (by simp [hP])
  refine ⟨⟨P, fun S T h => ⟨?_, ?_⟩⟩, hPf,
    fun M hM => eq_of_entry_eq fun a => (hM a).trans (hPf a).symm⟩
  · rw [ManifoldSpace.manifold_eq_iUnion (hP S), ManifoldSpace.manifold_eq_iUnion (hP T)]
    simp only [disjoint_iUnion_left, disjoint_iUnion_right]
    exact fun b a => hf fun hab => Set.disjoint_left.1 h (hab ▸ a.2) b.2
  · simp only [hP, iUnion_coe_set, biUnion_union]

/-- **A pointed map acts by unions**: the new entry of `j` is the union of the entries that are sent
to `j`. -/
theorem graph_entry_map {m m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1))
    (M : DisjointManifolds F E d V (Fin m)) (j : Fin m') :
    ((DisjointManifolds.map f M).part {j}).graph =
      ⋃ i ∈ {i : Fin m | f i.succ = j.succ}, (M.part {i}).graph := by
  refine (graph_part M _).trans (iUnion_congr fun i => iUnion_congr_Prop ?_ fun _ => rfl)
  exact ⟨fun ⟨_, hj, h⟩ => h.symm.trans (congrArg Fin.succ hj), fun h => ⟨j, rfl, h.symm⟩⟩

/-- A tuple depends continuously on a parameter when its entries do. -/
theorem continuous_of_entry [FiniteDimensional ℝ V] {P : Type*} [TopologicalSpace P]
    {f : P → DisjointManifolds F E d V A} (h : ∀ a, Continuous fun p => (f p).part {a}) :
    Continuous f :=
  DisjointManifolds.continuous_of_part fun S =>
    ManifoldSpace.continuous_of_graph_eq (fun a : S => h a)
      (fun p _ _ hab => disjoint_entry (f p) fun h' => hab (Subtype.ext h'))
      fun p => (graph_part (f p) S).trans (biUnion_eq_iUnion _ _)

/-- **The topology of the space of tuples** is that of the product of the spaces of manifolds. -/
theorem isEmbedding_entry [FiniteDimensional ℝ V] :
    IsEmbedding fun (M : DisjointManifolds F E d V A) (a : A) => M.part {a} := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (continuous_pi fun a =>
    DisjointManifolds.continuous_part _)) (continuous_id_iff_le.1 ?_)⟩,
    fun M N h => eq_of_entry_eq (congrFun h)⟩
  let entries (M : DisjointManifolds F E d V A) (a : A) := M.part {a}
  let : TopologicalSpace (DisjointManifolds F E d V A) := .induced entries inferInstance
  exact continuous_of_entry fun a =>
    (continuous_apply a).comp (continuous_induced_dom (f := entries))

end Entries

section Circles

variable {r s : ℝ} (hr : 0 < r) (hs : 0 < s)

/-- **Example.** Two framed circles around the origin of the plane form a tuple exactly if their
radii are different. -/
theorem exists_circles_iff : (∃ M : DisjointManifolds ℝ (Trivial Unit ℝ) 1 _ (Fin 2),
    M.part {0} = .circle hr ∧ M.part {1} = .circle hs) ↔ r ≠ s := by
  constructor
  · rintro ⟨M, h0, h1⟩ rfl
    have h := disjoint_entry M zero_ne_one
    rw [h0, h1, disjoint_self] at h
    have hx : EuclideanSpace.single 0 r ∈ (ManifoldSpace.circle hr).manifold.1 := by
      simp [ManifoldSpace.circle, hr.le]
    exact h.le hx
  · intro h
    have hd : Disjoint (ManifoldSpace.circle hr).manifold.1 (ManifoldSpace.circle hs).manifold.1 :=
      Set.disjoint_left.2 fun x hx hx' => h (Eq.trans (Eq.symm hx) hx')
    obtain ⟨M, hM, -⟩ := existsUnique_entry_eq ![.circle hr, .circle hs] fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, hd, hd.symm, (hij rfl).elim]
    exact ⟨M, hM 0, hM 1⟩

/-- The map `⟨2⟩ → ⟨1⟩` that sends both elements to `1` takes two circles to their union. -/
theorem manifold_map_circles {M : DisjointManifolds ℝ (Trivial Unit ℝ) 1 _ (Fin 2)}
    (h0 : M.part {0} = .circle hr) (h1 : M.part {1} = .circle hs) :
    ((DisjointManifolds.map (![0, 1, 1] : Fin 3 → Fin 2) M).part {0}).manifold.1 =
      {x | ‖x‖ = r ∨ ‖x‖ = s} := by
  have h := graph_entry_map (![0, 1, 1] : Fin 3 → Fin 2) M 0
  rw [biUnion_eq_iUnion] at h
  rw [ManifoldSpace.manifold_eq_iUnion h]
  ext x
  simp [Fin.exists_fin_two, h0, h1]
  rfl

end Circles

section Loops

variable {B B' : SequentialSpectrum.{0}} {q : ℕ} {L : SimplexCategoryᵒᵖ}

/-- The families of `q`-fold loops in the space with the index `q` of a spectrum, with a standard
simplex as the space of parameters. -/
abbrev LoopFamily (B : SequentialSpectrum.{0}) (q : ℕ) (L : SimplexCategoryᵒᵖ) : Type :=
  C(stdSimplex ℝ (Fin (L.unop.len + 1)), loopStage B q)

/-- The simplex of the infinite loop space that is given by a family of loops. -/
noncomputable def loopClass (γ : LoopFamily B q L) : (infiniteLoop.obj B).obj L :=
  (colimit.ι (loopSystem B) q).app L ((TopCat.toSSetObjEquiv _ L).symm γ)

/-- Each simplex of an infinite loop space is given by a family of loops. -/
theorem exists_loopClass_eq (z : (infiniteLoop.obj B).obj L) :
    ∃ (q : ℕ) (γ : LoopFamily B q L), loopClass γ = z := by
  obtain ⟨q, x, rfl⟩ := InfiniteLoopSanity.exists_stage _ L z
  exact ⟨q, TopCat.toSSetObjEquiv _ L x, congrArg _ (Equiv.symm_apply_apply _ x)⟩

/-- A map of spectra acts on the loops. -/
theorem map_loopClass (f : B ⟶ B') {γ : LoopFamily B q L} {δ : LoopFamily B' q L}
    (h : ∀ s t, (δ s).1 t = SequentialSpectrum.Hom.app f q ((γ s).1 t)) :
    (infiniteLoop.map f).app L (loopClass γ) = loopClass δ := by
  refine (congrArg (fun g => g.app L ((TopCat.toSSetObjEquiv _ L).symm γ))
    (ι_colimMap (loopSystemMap f) q)).trans (congrArg ((colimit.ι (loopSystem B') q).app L) ?_)
  exact (TopCat.toSSetObjEquiv _ L).injective
    (ContinuousMap.ext fun s => GenLoop.ext _ _ fun t => (h s t).symm)

/-- Two simplices of an infinite loop space are given by loops of the same dimension. -/
theorem exists_loopClass_eq_and (y z : (infiniteLoop.obj B).obj L) :
    ∃ (q : ℕ) (γ δ : LoopFamily B q L), loopClass γ = y ∧ loopClass δ = z := by
  obtain ⟨i, y, rfl⟩ := InfiniteLoopSanity.exists_stage _ L y
  obtain ⟨j, z, rfl⟩ := InfiniteLoopSanity.exists_stage _ L z
  exact ⟨max i j, TopCat.toSSetObjEquiv _ L _, TopCat.toSSetObjEquiv _ L _,
    (congrArg _ (Equiv.symm_apply_apply _ _)).trans
      (InfiniteLoopSanity.ι_push (le_max_left i j) y),
    (congrArg _ (Equiv.symm_apply_apply _ _)).trans
      (InfiniteLoopSanity.ι_push (le_max_right i j) z)⟩

end Loops

section Gamma

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ}

/-- The entry of an index, as a map from the spectrum of tuples to the spectrum of manifolds. -/
noncomputable def entry {m : ℕ} (i : Fin m) : tupleSpectrum F E d m ⟶ manifoldSpectrum F E d where
  app _ := ⟨fun M => M.part {i}, DisjointManifolds.continuous_part _⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

open scoped Classical in
/-- A manifold as a tuple with one entry. -/
noncomputable def ofEntry : manifoldSpectrum F E d ⟶ tupleSpectrum F E d 1 where
  app N := ⟨fun M => ⟨fun S => if 0 ∈ S then M else .empty, fun S T h => by
      by_cases hS : 0 ∈ S
      · simpa [hS, Set.disjoint_left.1 h hS] using M.isDisjointUnion_empty_right
      · simpa [hS] using ManifoldSpace.isDisjointUnion_empty_left _⟩,
    DisjointManifolds.continuous_of_part fun S => by
      by_cases hS : 0 ∈ S
      · exact continuous_id.congr fun _ => (if_pos hS).symm
      · exact continuous_const.congr fun _ => (if_neg hS).symm⟩
  app_base N := DisjointManifolds.ext (funext fun S => ite_self _)
  app_structMap N t M := eq_of_entry_eq fun a => by
    obtain rfl := Subsingleton.elim 0 a
    exact (if_pos rfl).trans (congrArg (fun M => suspendManifold F E d N (t, M)) (if_pos rfl).symm)

/-- A tuple with one entry is the same as this entry. -/
theorem isIso_entry : IsIso (entry 0 : tupleSpectrum F E d 1 ⟶ manifoldSpectrum F E d) :=
  ⟨ofEntry, SequentialSpectrum.hom_ext fun _ M => eq_of_entry_eq fun a => by
    obtain rfl := Subsingleton.elim 0 a
    exact if_pos rfl, SequentialSpectrum.hom_ext fun _ _ => if_pos rfl⟩

variable (F E d) in
/-- The entry of an index, on the Γ-space. -/
noncomputable def entryLoop (k : ℕ) {m : ℕ} (i : Fin m) : (manifoldGamma F E d k).obj m ⟶
    infiniteLoop.obj (spectrumShift (manifoldSpectrum F E d) k) :=
  infiniteLoop.map (spectrumShiftMap (entry i) k)

/-- At `⟨1⟩` the Γ-space is the colimit of the loop spaces `Ω^q Ψ_E(ℝ^(k+q))`. -/
theorem isIso_entryLoop (k : ℕ) : IsIso (entryLoop F E d k (0 : Fin 1)) :=
  have := isIso_entry (F := F) (E := E) (d := d)
  inferInstanceAs (IsIso (infiniteLoop.map ((shiftFunctor k).map (entry 0))))

/-- The Segal map of an index is its entry. -/
theorem segalMorphism_entryLoop (k : ℕ) {m : ℕ} (i : Fin m) :
    (manifoldGamma F E d k).map (SegalGamma.segalMorphism m i) ≫ entryLoop F E d k (0 : Fin 1) =
      entryLoop F E d k i := by
  refine (infiniteLoop.map_comp _ _).symm.trans (congrArg _ (SequentialSpectrum.hom_ext
    fun N M => congrArg M.part (Set.ext fun j => ?_)))
  change (if j.succ.val = i.succ.val then (1 : Fin 2) else 0) ∈ Fin.succ '' {(0 : Fin 1)} ↔ j = i
  rw [image_singleton, mem_singleton_iff, ← Fin.succ_inj (a := j), Fin.ext_iff (a := j.succ)]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- At `⟨0⟩` the Γ-space is a point. -/
theorem subsingleton_zero (k : ℕ) (L : SimplexCategoryᵒᵖ) :
    Subsingleton (((manifoldGamma F E d k).obj (0 : ℕ)).obj L) :=
  InfiniteLoopSanity.subsingleton_of_structMap_eq_base _
    (fun _ _ _ => eq_of_entry_eq fun a : Fin 0 => a.elim0) L

variable {k q m : ℕ} {L : SimplexCategoryᵒᵖ}

variable (F E d k m q L) in
/-- The families of `q`-fold loops of `m`-tuples of disjoint manifolds in `ℝ^(k+q)`. -/
abbrev TupleLoops : Type :=
  LoopFamily (spectrumShift (tupleSpectrum F E d m) k) q L

/-- Each simplex of the Γ-space is given by a family of loops of tuples of disjoint manifolds. -/
theorem exists_tupleLoops_eq (z : ((manifoldGamma F E d k).obj m).obj L) :
    ∃ (q : ℕ) (γ : TupleLoops F E d k q m L), loopClass γ = z :=
  exists_loopClass_eq z

/-- Different families of loops give different simplices of the Γ-space. -/
theorem injective_tupleLoops : Injective
    (loopClass : TupleLoops F E d k q m L → ((manifoldGamma F E d k).obj m).obj L) :=
  ι_tupleSpectrum_injective.comp (Equiv.injective _)

/-- A pointed map acts on the loops of tuples by unions. -/
theorem map_tupleLoops {m m' : SegalGamma} (f : m ⟶ m') {γ : TupleLoops F E d k q m L}
    {δ : TupleLoops F E d k q m' L}
    (h : ∀ s t, (δ s).1 t = DisjointManifolds.map f.hom.toFun ((γ s).1 t)) :
    ((manifoldGamma F E d k).map f).app L (loopClass γ) = loopClass δ :=
  map_loopClass _ h

variable (F E d k q L) in
/-- The families of `q`-fold loops of manifolds in `ℝ^(k+q)`. -/
abbrev ManifoldLoops : Type :=
  C(stdSimplex ℝ (Fin (L.unop.len + 1)),
    GenLoop (Fin q) (ManifoldSpace F E d (EuclideanSpace ℝ (Fin (k + q)))) .empty)

variable (F E d) in
/-- The simplex of the colimit of the loop spaces `Ω^q Ψ_E(ℝ^(k+q))` given by a family of loops. -/
noncomputable abbrev manifoldLoopClass (γ : ManifoldLoops F E d k q L) :
    (infiniteLoop.obj (spectrumShift (manifoldSpectrum F E d) k)).obj L :=
  loopClass γ

/-- Different families of loops give different simplices. -/
theorem manifoldLoopClass_injective :
    Injective (manifoldLoopClass F E d : ManifoldLoops F E d k q L → _) :=
  (ι_infiniteLoop_injective (B := spectrumShift (manifoldSpectrum F E d) k) _ fun n =>
    suspendManifold_injective (k + n)).comp (Equiv.injective _)

/-- The loops of the entries of an index. -/
noncomputable def entryFamily (i : Fin m) (γ : TupleLoops F E d k q m L) :
    ManifoldLoops F E d k q L :=
  (loopStageMap (spectrumShiftMap (entry i) k) q).hom.comp γ

/-- The entry of a simplex of the Γ-space is given by the loops of the entries. -/
theorem entryLoop_loopClass (i : Fin m) (γ : TupleLoops F E d k q m L) :
    (entryLoop F E d k i).app L (loopClass γ) = manifoldLoopClass F E d (entryFamily i γ) :=
  map_loopClass _ fun _ _ => rfl

/-- The entries determine a simplex of the Γ-space. -/
theorem injective_entryLoop :
    Injective fun (z : ((manifoldGamma F E d k).obj m).obj L) (i : Fin m) =>
      (entryLoop F E d k i).app L z := by
  intro x y h
  obtain ⟨q, γ, δ, rfl, rfl⟩ := exists_loopClass_eq_and x y
  refine congrArg loopClass (ContinuousMap.ext fun s => GenLoop.ext _ _ fun t =>
    eq_of_entry_eq fun i => ?_)
  have hi : entryFamily i γ = entryFamily i δ := manifoldLoopClass_injective
    ((entryLoop_loopClass i γ).symm.trans ((congrFun h i).trans (entryLoop_loopClass i δ)))
  exact congrArg (fun γ => (γ s).1 t) hi

/-- **The Γ-space at `⟨m⟩`** consists of the families of `m` loops whose manifolds are disjoint at
each time. -/
theorem exists_entryLoop_eq_iff
    {x : Fin m → (infiniteLoop.obj (spectrumShift (manifoldSpectrum F E d) k)).obj L} :
    (∃ z : ((manifoldGamma F E d k).obj m).obj L, ∀ i, (entryLoop F E d k i).app L z = x i) ↔
      ∃ (q : ℕ) (γ : Fin m → ManifoldLoops F E d k q L),
        (∀ i, manifoldLoopClass F E d (γ i) = x i) ∧
          ∀ s t, Pairwise (Disjoint on fun i => ((γ i s).1 t).manifold.1) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨q, γ, rfl⟩ := exists_tupleLoops_eq z
    exact ⟨q, fun i => entryFamily i γ, fun i => (entryLoop_loopClass i γ).symm.trans (hz i),
      fun s t _ _ h => disjoint_entry _ h⟩
  · rintro ⟨q, γ, hx, hd⟩
    choose u hu _ using fun p : stdSimplex ℝ (Fin (L.unop.len + 1)) × (Fin q → unitInterval) =>
      existsUnique_entry_eq _ (hd p.1 p.2)
    have hc : Continuous u := continuous_of_entry fun i => by
      refine Continuous.congr ?_ fun p => (hu p i).symm
      exact continuous_eval.comp ((continuous_subtype_val.comp
        ((γ i).continuous.comp continuous_fst)).prodMk continuous_snd)
    let δ : TupleLoops F E d k q m L := ⟨fun s => ⟨ContinuousMap.curry ⟨u, hc⟩ s, fun t ht =>
        eq_of_entry_eq fun i => (hu (s, t) i).trans ((γ i s).2 t ht)⟩,
      (ContinuousMap.curry ⟨u, hc⟩).continuous.subtype_mk _⟩
    refine ⟨loopClass δ, fun i => (entryLoop_loopClass i δ).trans ((congrArg _ ?_).trans (hx i))⟩
    exact ContinuousMap.ext fun s => GenLoop.ext _ _ fun t => hu (s, t) i

end Gamma

end Published5.ManifoldGammaSanity
