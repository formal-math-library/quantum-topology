/-
The cut of a surface along a curve system.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Cut
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.RegionWords

/-!
# The cut of a surface along a curve system

The regions of a curve system are faces, the curves edges.  Their values in the fundamental group
cut it with the genus of the surface: the faces are listed from the leaves of a spanning tree to
its root, and the Euler characteristics of the regions add up to that of the surface.

## Main statements

* `ConjectureProofs.SymplecticVolume.exists_isCut`: a cut from handles and sides by the vertices
  of a graph.
* `ConjectureProofs.SymplecticVolume.exists_regionCut`: the cut along a curve system.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff commutatorElement

namespace ConjectureProofs.SymplecticVolume

section Graph

variable {R κ Γ : Type} [Fintype R] [Group Γ]

/-- The letters of handles at the vertices and of edges of a graph. -/
abbrev GraphLetter (genus : R → ℕ) (κ : Type) : Type :=
  (Σ V, Fin (genus V) × Bool) ⊕ (κ ⊕ κ)

/-- The face at a vertex. -/
def vertexFace (genus : R → ℕ) (sides : R → List (κ × Bool × Bool)) (V : R) :
    Face (GraphLetter genus κ) κ :=
  ⟨List.ofFn fun j => (.inl ⟨V, j, false⟩, .inl ⟨V, j, true⟩), sides V⟩

/-- **A cut from handles and sides at the vertices of a graph.** -/
theorem exists_isCut (g : ℕ) (genus : R → ℕ) (A B : ∀ V, Fin (genus V) → Γ) (cc tt : κ → Γ)
    (sides : R → List (κ × Bool × Bool)) (endAt : κ × Bool → R)
    (hends : ∀ V k, k ∈ (sides V).map (fun s => (s.1, s.2.1)) ↔ endAt k = V)
    (hnodup : ∀ V, ((sides V).map fun s => (s.1, s.2.1)).Nodup) (root : R) (depth : R → ℕ)
    (htree : ∀ V, V ≠ root → ∃ i b, tt i = 1 ∧ endAt (i, b) = V ∧
      depth (endAt (i, !b)) < depth V)
    (hrel : ∀ V, (List.ofFn fun j => ⁅A V j, B V j⁆).prod *
      sidesVal Sum.inl Sum.inr (Sum.elim cc tt) (sides V) = 1)
    (hgen : Subgroup.closure (range cc ∪ range tt ∪ ⋃ V, (range (A V) ∪ range (B V))) = ⊤)
    (hcount : ∑ V, (2 - 2 * (genus V : ℤ) - (sides V).length) = 2 - 2 * g) :
    ∃ (val : GraphLetter genus κ → Γ) (order : List R), order.Nodup ∧ (∀ V, V ∈ order) ∧
      IsCut (fun i => .inr (.inl i)) (fun i => .inr (.inr i)) val g
        (order.map (vertexFace genus sides)) ∧
      ∀ i, val (.inr (.inl i)) = cc i := by
  classical
  let c : κ → GraphLetter genus κ := fun i => .inr (.inl i)
  let u : κ → GraphLetter genus κ := fun i => .inr (.inr i)
  let val : GraphLetter genus κ → Γ :=
    Sum.elim (fun p => bif p.2.2 then B p.1 p.2.1 else A p.1 p.2.1) (Sum.elim cc tt)
  let F := vertexFace genus sides
  -- the vertices by decreasing depth, the root last
  let d : R → ℕ := fun V => if V = root then 0 else depth V + 1
  let order := (Finset.univ : Finset R).toList.mergeSort fun V W => decide (d W ≤ d V)
  have hperm : order.Perm (Finset.univ : Finset R).toList := List.mergeSort_perm _ _
  have hnd : order.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hmem : ∀ V, V ∈ order := fun V => hperm.mem_iff.2 (by simp)
  have hsorted : order.Pairwise fun V W => d W ≤ d V := by
    have := (Finset.univ : Finset R).toList.pairwise_mergeSort
      (le := fun V W => decide (d W ≤ d V))
      (fun V W U h₁ h₂ => decide_eq_true
        ((of_decide_eq_true h₂).trans (of_decide_eq_true h₁)))
      (fun V W => by simpa using le_total (d W) (d V))
    exact this.imp fun h => of_decide_eq_true h
  have hhand : ∀ V a, a ∈ (F V).handleLetters → ∃ j b, a = .inl ⟨V, j, b⟩ := by
    intro V a ha
    simp only [F, vertexFace, Face.handleLetters, List.mem_flatMap, List.mem_ofFn] at ha
    obtain ⟨-, ⟨j, rfl⟩, ha⟩ := ha
    rcases List.mem_pair.1 ha with rfl | rfl
    exacts [⟨j, false, rfl⟩, ⟨j, true, rfl⟩]
  have hend : ∀ V k, k ∈ (F V).ends ↔ endAt k = V := fun V k => hends V k
  have hall : ∀ k, k ∈ (order.map F).flatMap Face.ends := fun k => List.mem_flatMap.2
    ⟨F (endAt k), List.mem_map_of_mem (hmem _), (hend _ _).2 rfl⟩
  refine ⟨val, order, hnd, hmem, ⟨⟨?_, ?_, fun e b _ => hall _, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
    fun i => rfl⟩
  · rw [List.flatMap_map]
    refine List.nodup_flatMap.2 ⟨fun V _ => ?_, hnd.imp fun {V W} hVW a ha ha' => ?_⟩
    · simp only [vertexFace, Face.handleLetters]
      refine List.nodup_flatMap.2 ⟨fun p hp => ?_, ?_⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
        simp
      · refine List.pairwise_ofFn.2 fun i j hij a ha ha' => ?_
        simp only [List.mem_pair] at ha ha'
        rcases ha with rfl | rfl <;> rcases ha' with h | h <;> simp [Fin.ne_of_lt hij] at h
    · obtain ⟨i, b, rfl⟩ := hhand V a ha
      obtain ⟨j, b', h⟩ := hhand W _ ha'
      exact hVW (Sigma.mk.inj (Sum.inl.inj h)).1
  · rw [List.flatMap_map]
    refine List.nodup_flatMap.2 ⟨fun V _ => hnodup V, hnd.imp fun {V W} hVW k hk hk' => ?_⟩
    exact hVW (((hend V k).1 hk).symm.trans ((hend W k).1 hk'))
  · intro e b _
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    · obtain ⟨_, hV, h⟩ := List.mem_flatMap.1 h
      obtain ⟨V, -, rfl⟩ := List.mem_map.1 hV
      obtain ⟨j, b', hj⟩ := hhand V _ h
      exact Sum.inr_ne_inl hj
  · simpa using List.ne_nil_of_mem (hmem root)
  · suffices h : ∀ L : List R, L.Nodup → L.Pairwise (fun V W => d W ≤ d V) →
        (∀ V ∈ L, ∀ W, d W < d V → W ∈ L) → IsTree u val (L.map F) from
      h order hnd hsorted fun V _ W _ => hmem W
    intro L
    induction L with
    | nil => intros; trivial
    | cons V rest ih =>
      intro hnd' hs hdown
      rw [List.nodup_cons] at hnd'
      rw [List.pairwise_cons] at hs
      refine ⟨?_, ih hnd'.2 hs.2 fun V' hV' W hW => ?_⟩
      · by_cases hV : V = root
        · refine .inl ?_
          rw [List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
          intro W hW
          have h0 := hs.1 W hW
          have hWr : W = root := by_contra fun hne => by simp [d, hV, hne] at h0
          exact hnd'.1 (hV.trans hWr.symm ▸ hW)
        · obtain ⟨i, b, ht, hib, hlt⟩ := htree V hV
          refine .inr ⟨i, b, ht, (hend V _).2 hib, List.mem_flatMap.2
            ⟨F (endAt (i, !b)), List.mem_map_of_mem ?_, (hend _ _).2 rfl⟩⟩
          have hd : d (endAt (i, !b)) < d V := by
            simp only [d, if_neg hV]
            split_ifs <;> omega
          refine (List.mem_cons.1 (hdown V List.mem_cons_self _ hd)).resolve_left fun h => ?_
          rw [h] at hd
          exact lt_irrefl _ hd
      · refine (List.mem_cons.1 (hdown V' (List.mem_cons_of_mem _ hV') W hW)).resolve_left
          fun h => ?_
        exact absurd (hs.1 V' hV') (not_le.2 (h ▸ hW))
  · rintro _ hF'
    obtain ⟨V, -, rfl⟩ := List.mem_map.1 hF'
    refine Eq.trans ?_ (hrel V)
    simp only [faceVal, handlesVal, vertexFace, List.map_ofFn]
    rfl
  · refine top_le_iff.1 (hgen ▸ Subgroup.closure_mono ?_)
    have hh : ∀ V j b, Letter c u (order.map F) (Sum.inl ⟨V, j, b⟩) := fun V j b =>
      .inl (List.mem_flatMap.2 ⟨F V, List.mem_map_of_mem (hmem V), List.mem_flatMap.2
        ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, by cases b <;> simp⟩⟩)
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hx)
    · exact ⟨c i, .inr ⟨i, false, hall _, .inl rfl⟩, rfl⟩
    · exact ⟨u i, .inr ⟨i, false, hall _, .inr rfl⟩, rfl⟩
    · obtain ⟨V, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩ := mem_iUnion.1 hx
      exacts [⟨_, hh V j false, rfl⟩, ⟨_, hh V j true, rfl⟩]
  · have hsum : ∀ f : R → ℕ, (order.map f).sum = ∑ V, f V := fun f => by
      rw [(hperm.map f).sum_eq, Finset.sum_map_toList]
    rw [List.flatMap_map, List.flatMap_map, List.length_flatMap, List.length_flatMap, hsum, hsum,
      List.length_map, hperm.length_eq, Finset.length_toList]
    have hl : ∀ V, (vertexFace genus sides V).handleLetters.length = 2 * genus V ∧
        (vertexFace genus sides V).ends.length = (sides V).length := fun V => by
      simp [vertexFace, Face.handleLetters, Face.ends, List.length_flatMap, List.map_ofFn,
        Function.comp_def, mul_comm]
    simp only [hl]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hcount
    rw [← Finset.mul_sum]
    simp only [← Nat.cast_sum] at hcount
    omega

omit [Fintype R] in
/-- The values of listed sides. -/
theorem sidesVal_ofFn {n : ℕ} (e : Fin n → κ × Bool) (s : Fin n → ℤˣ) (cc tt : κ → Γ) :
    sidesVal Sum.inl Sum.inr (Sum.elim cc tt)
        (List.ofFn fun j => ((e j).1, (e j).2, decide (s j = 1))) =
      (List.ofFn fun j => (bif (e j).2 then tt (e j).1 * cc (e j).1 * (tt (e j).1)⁻¹
        else cc (e j).1) ^ (s j : ℤ)).prod := by
  rw [sidesVal, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  rcases Int.units_eq_one_or (s j) with h | h <;>
    cases hb : (e j).2 <;> simp [sideVal, endVal, h, hb, mul_assoc]

end Graph

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X]

/-- **The cut along a curve system**, with the graph of its regions. -/
theorem exists_regionCut (o : ManifoldOrientation (𝓡 2) X) {g : ℕ} (hX : IsSurfaceOfType g 0 X)
    {x₀ : X} {a b : Fin g → FundamentalGroup X x₀} (hab : SU2Rep.IsStandardGenerators a b)
    (C : CurveSystem X) [Fintype C.regions] :
    ∃ (l rt : Fin C.numCurves → C.regions) (nV : Set X → ℤ) (α : Type) (_ : Fintype α)
      (c u : Fin C.numCurves → α) (val : α → FundamentalGroup X x₀) (order : List C.regions)
      (F : C.regions → Face α (Fin C.numCurves)),
      (∀ σ, C.IsColouring σ → ∀ i, ∀ x ∈ (l i : Set X), ∀ y ∈ (rt i : Set X),
        C.IsSideColours o σ i (σ x) (σ y) ∧ |σ x - σ y| = 1) ∧
      (∀ σ : X → ℤ, (∀ x ∉ C.support, ∀ y ∈ connectedComponentIn C.supportᶜ x, σ y = σ x) →
        (∀ i, ∀ x ∈ (l i : Set X), ∀ y ∈ (rt i : Set X), |σ x - σ y| = 1) → C.IsColouring σ) ∧
      (∀ v w, Relation.EqvGen (fun p q => ∃ i, l i = p ∧ rt i = q) v w) ∧
      (∀ V ∈ C.regions, HasEulerChar V (nV V)) ∧
      (∀ V : C.regions, Even (nV V + ({i | l i = V}.ncard + {i | rt i = V}.ncard : ℕ))) ∧
      Injective (Sum.elim c u) ∧ order.Nodup ∧ (∀ V, V ∈ order) ∧
      IsCut c u val g (order.map F) ∧
      (∀ i, LoopRepresents (C.curve i) (val (c i)) ∨ LoopRepresents (C.curve i) (val (c i))⁻¹) ∧
      (∀ V i, ((i, false) ∈ (F V).ends ↔ l i = V) ∧ ((i, true) ∈ (F V).ends ↔ rt i = V)) ∧
      ∀ V : C.regions, nV V = 2 - 2 * (F V).handles.length - (F V).sides.length := by
  classical
  obtain ⟨l, rt, hnhds, hcl, hside, hcol, hconn, hpar⟩ := exists_regionGraph_parity o C
  -- the handles, the sides and the values
  obtain ⟨genus, A, B, cc, tt, sides, root, depth, hχ, hends, hnodup, htree, hrel, hgen, hrep⟩ :
    ∃ (genus : C.regions → ℕ) (A B : ∀ V, Fin (genus V) → FundamentalGroup X x₀)
      (cc tt : Fin C.numCurves → FundamentalGroup X x₀)
      (sides : C.regions → List (Fin C.numCurves × Bool × Bool)) (root : C.regions)
      (depth : C.regions → ℕ),
      (∀ V : C.regions, HasEulerChar (V : Set X) (2 - 2 * (genus V : ℤ) - (sides V).length)) ∧
      (∀ V k, k ∈ (sides V).map (fun s => (s.1, s.2.1)) ↔ endRegion l rt k = V) ∧
      (∀ V, ((sides V).map fun s => (s.1, s.2.1)).Nodup) ∧
      (∀ V, V ≠ root → ∃ i b, tt i = 1 ∧ endRegion l rt (i, b) = V ∧
        depth (endRegion l rt (i, !b)) < depth V) ∧
      (∀ V, (List.ofFn fun j => ⁅A V j, B V j⁆).prod *
        sidesVal Sum.inl Sum.inr (Sum.elim cc tt) (sides V) = 1) ∧
      Subgroup.closure (range cc ∪ range tt ∪ ⋃ V, (range (A V) ∪ range (B V))) = ⊤ ∧
      ∀ i, LoopRepresents (C.curve i) (cc i) := by
    rcases Nat.eq_zero_or_pos C.numCurves with h0 | hn
    · -- without curves the surface is the one region
      have : IsEmpty (Fin C.numCurves) := h0 ▸ Fin.isEmpty
      have : Subsingleton C.regions := ⟨fun v w => by
        induction hconn v w with
        | rel p q h => exact isEmptyElim h.choose
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂⟩
      obtain ⟨root⟩ : Nonempty C.regions := by
        obtain ⟨x⟩ : Nonempty X := inferInstance
        exact ⟨⟨_, CurveSystem.connectedComponentIn_mem_regions (x := x)
          fun hx => isEmptyElim (mem_iUnion.1 hx).choose⟩⟩
      refine ⟨fun _ => g, fun _ => a, fun _ => b, isEmptyElim, isEmptyElim, fun _ => [], root,
        fun _ => 0, fun V => ?_, fun V k => isEmptyElim k.1, fun _ => List.nodup_nil,
        fun V hV => absurd (Subsingleton.elim V root) hV, fun V => ?_, ?_, isEmptyElim⟩
      · obtain ⟨χ, hχ, -⟩ := CurveSystem.exists_hasEulerChar_region o C V.2
        have h := C.finsum_regions_eq o hX (n := fun _ => χ) fun W hW => by
          obtain rfl : V = ⟨W, hW⟩ := Subsingleton.elim _ _
          exact hχ
        rw [show C.regions = {(V : Set X)} from Subset.antisymm
          (fun W hW => mem_singleton_iff.2 (congrArg Subtype.val (Subsingleton.elim ⟨W, hW⟩ V)))
          (singleton_subset_iff.2 V.2), finsum_mem_singleton] at h
        simpa [h] using hχ
      · have h : FreeGroup.lift (Sum.elim a b) (SU2Rep.commutatorProd
            (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
            (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1 := by
          rw [← MonoidHom.mem_ker, hab.2]
          exact Subgroup.subset_normalClosure rfl
        rw [SU2Rep.map_commutatorProd, SU2Rep.commutatorProd,
          List.take_of_length_le (by simp)] at h
        simpa [commutatorElement_def] using h
      · refine top_le_iff.1 ?_
        rw [← MonoidHom.range_eq_top.2 hab.1, FreeGroup.range_lift_eq_closure]
        refine Subgroup.closure_mono ?_
        rintro _ ⟨j | j, rfl⟩
        exacts [.inr (mem_iUnion.2 ⟨root, .inl ⟨j, rfl⟩⟩),
          .inr (mem_iUnion.2 ⟨root, .inr ⟨j, rfl⟩⟩)]
    · obtain ⟨W⟩ := exists_regionWords o C hn hnhds hcl hconn x₀
      refine ⟨W.genus, W.handleA, W.handleB, W.curveClass, W.turn,
        fun V => List.ofFn fun j => ((W.sideEquiv V j).1.1, (W.sideEquiv V j).1.2,
          decide (W.direction V j = 1)), W.root, W.depth, fun V => ?_, fun V k => ?_,
        fun V => ?_, W.tree, fun V => ?_, W.closure_eq_top, W.represents⟩
      · simpa using W.euler V
      · rw [List.map_ofFn, List.mem_ofFn]
        exact ⟨by rintro ⟨j, rfl⟩; exact (W.sideEquiv V j).2,
          fun h => ⟨(W.sideEquiv V).symm ⟨k, h⟩, by simp⟩⟩
      · rw [List.map_ofFn, List.nodup_ofFn]
        exact Subtype.val_injective.comp (W.sideEquiv V).injective
      · rw [sidesVal_ofFn (fun j => (W.sideEquiv V j).1) (W.direction V)]
        exact W.relation V
  let nV : Set X → ℤ := fun V =>
    if h : V ∈ C.regions then 2 - 2 * (genus ⟨V, h⟩ : ℤ) - (sides ⟨V, h⟩).length else 0
  have hnV : ∀ V : C.regions, nV V = 2 - 2 * (genus V : ℤ) - (sides V).length := fun V =>
    dif_pos V.2
  have hcount : ∑ V : C.regions, (2 - 2 * (genus V : ℤ) - (sides V).length) = 2 - 2 * g := by
    rw [← C.finsum_regions_eq o hX (n := nV) fun V hV => hnV ⟨V, hV⟩ ▸ hχ ⟨V, hV⟩,
      ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun V _ => (hnV V).symm
  obtain ⟨val, order, hnd, hmem, hcut, hval⟩ := exists_isCut g genus A B cc tt sides
    (endRegion l rt) hends hnodup root depth htree hrel hgen hcount
  refine ⟨l, rt, nV, _, inferInstance, _, _, val, order, vertexFace genus sides, hside, hcol,
    hconn, fun V hV => hnV ⟨V, hV⟩ ▸ hχ ⟨V, hV⟩, fun V => hpar V _ (hnV V ▸ hχ V), ?_, hnd, hmem,
    hcut, fun i => .inl ((hval i).symm ▸ hrep i),
    fun V i => ⟨hends V (i, false), hends V (i, true)⟩,
    fun V => ?_⟩
  · rintro (i | i) (j | j) h <;> simp_all
  · simp [hnV, vertexFace]

end ConjectureProofs.SymplecticVolume

end
