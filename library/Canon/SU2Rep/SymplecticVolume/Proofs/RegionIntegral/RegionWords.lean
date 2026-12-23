/-
Words for the regions of a curve system in the fundamental group of the surface.
-/
import Canon.Other.Proofs.Skein.LoopClass
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.BandPaths
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.RegionGroup

/-!
# The regions as words in the fundamental group

Base points of the regions are joined to that of the surface along a spanning tree of the graph of
regions and curves.  Each curve then has a class and a turn from its left end to its right end,
trivial on the tree, each region has its handles, and the relations of the regions hold.  All
these elements generate.

## Main statements

* `ConjectureProofs.SymplecticVolume.RegionWords`: such elements.
* `ConjectureProofs.SymplecticVolume.exists_regionWords`: they exist.
-/

noncomputable section

open Set Function Filter Topology Module Canon Surface
open scoped Manifold ContDiff unitInterval commutatorElement

namespace ConjectureProofs.SymplecticVolume

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : CurveSystem X}

/-- The region at an end of an edge of a graph of the regions. -/
def endRegion (l rt : Fin C.numCurves → C.regions) (k : Fin C.numCurves × Bool) : C.regions :=
  bif k.2 then rt k.1 else l k.1

/-- Elements of the fundamental group that read off the regions and curves of a curve system. -/
structure RegionWords (x₀ : X) (l rt : Fin C.numCurves → C.regions) where
  /-- The genus of a region. -/
  genus : C.regions → ℕ
  /-- The number of sides of a region, less one. -/
  sidesPred : C.regions → ℕ
  /-- The ends at a region. -/
  sideEquiv : ∀ V, Fin (sidesPred V + 1) ≃ {k : Fin C.numCurves × Bool // endRegion l rt k = V}
  /-- The direction of a side. -/
  direction : ∀ V, Fin (sidesPred V + 1) → ℤˣ
  /-- The first element of a handle. -/
  handleA : ∀ V, Fin (genus V) → FundamentalGroup X x₀
  /-- The second element of a handle. -/
  handleB : ∀ V, Fin (genus V) → FundamentalGroup X x₀
  /-- The class of a curve, seen from its left. -/
  curveClass : Fin C.numCurves → FundamentalGroup X x₀
  /-- The turn from the left end of a curve to the right one. -/
  turn : Fin C.numCurves → FundamentalGroup X x₀
  /-- The root of the tree. -/
  root : C.regions
  /-- The depth in the tree. -/
  depth : C.regions → ℕ
  /-- The Euler characteristics. -/
  euler : ∀ V : C.regions,
    HasEulerChar (V : Set X) (2 - 2 * (genus V : ℤ) - ((sidesPred V + 1 : ℕ) : ℤ))
  /-- The classes are those of the curves. -/
  represents : ∀ i, LoopRepresents (C.curve i) (curveClass i)
  /-- The relation of a region. -/
  relation : ∀ V, (List.ofFn fun j => ⁅handleA V j, handleB V j⁆).prod *
    (List.ofFn fun j => (bif (sideEquiv V j).1.2 then
      turn (sideEquiv V j).1.1 * curveClass (sideEquiv V j).1.1 * (turn (sideEquiv V j).1.1)⁻¹
      else curveClass (sideEquiv V j).1.1) ^ (direction V j : ℤ)).prod = 1
  /-- A region other than the root has an edge with trivial turn to a region nearer the root. -/
  tree : ∀ V, V ≠ root → ∃ i b, turn i = 1 ∧ endRegion l rt (i, b) = V ∧
    depth (endRegion l rt (i, !b)) < depth V
  /-- The elements generate. -/
  closure_eq_top : Subgroup.closure (range curveClass ∪ range turn ∪
    ⋃ V, (range (handleA V) ∪ range (handleB V))) = ⊤

/-- The peripheral words in order multiply to the inverse of the relator. -/
theorem relator_mul_prod_peripheralWord (h m : ℕ) :
    FreeGroup.map Sum.inl (surfaceRelator h) *
      (List.ofFn fun j => peripheralWord h m j).prod = 1 := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    peripheralWord_last]
  simp only [peripheralWord_castSucc]
  group

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- A cast loop class. -/
theorem inclClass_mk {A : Set X} {x : A} (L : Path x x) {y : X} (h : y = (x : X))
    (L' : Path y y) (hL : ∀ t, L' t = (L t : X)) :
    Path.Homotopic.Quotient.mk L' = (inclClass (Path.Homotopic.Quotient.mk L)).cast h h := by
  subst h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hL))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- The reverse of a concatenation. -/
theorem symm_trans_rev {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm p q)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Casting a path and a loop at its end together. -/
theorem basedClass_trans_cast {x₀ x y y' : X} (p : Path.Homotopic.Quotient x₀ x)
    (q : Path.Homotopic.Quotient x y) (γ : Path.Homotopic.Quotient y y) (h : y' = y) :
    basedClass (p.trans (q.cast rfl h)) (γ.cast h h) = basedClass (p.trans q) γ := by
  subst h
  simp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Two paths carried from a point reached by a path differ by the image of a loop. -/
theorem pathTurn_inclClass {A : Set X} {x₀ : X} {x y : A}
    (p : Path.Homotopic.Quotient x₀ (x : X)) (a b : Path.Homotopic.Quotient x y) :
    pathTurn (p.trans (inclClass a)) (p.trans (inclClass b)) =
      pathHom p (FundamentalGroup.fromPath (a.trans b.symm)) := by
  show _ = basedClass p (inclClass (a.trans b.symm))
  rw [inclClass_trans, inclClass_symm]
  simp only [pathTurn, basedClass, symm_trans_rev, Path.Homotopic.Quotient.trans_assoc]

/-- In a graph of the regions the ends of an edge are the two sides of the band. -/
theorem exists_endSide {e : Fin C.numCurves → ℝ × ℝ → X}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
    (hd : Pairwise (Disjoint on fun i => range (e i))) {l rt : Fin C.numCurves → C.regions}
    (hnhds : ∀ i, ∀ x ∈ (C.curve i).range, (l i : Set X) ∪ rt i ∪ (C.curve i).range ∈ 𝓝 x)
    (hcl : ∀ i, ((C.curve i).range ∩ closure (l i : Set X)).Nonempty ∧
      ((C.curve i).range ∩ closure (rt i : Set X)).Nonempty) :
    ∃ φ : (Fin C.numCurves × Bool) ≃ (Fin C.numCurves × Bool),
      (∀ k, (φ k).1 = k.1) ∧ ∀ k, sideRegion (e := e) (φ k) = (endRegion l rt k : Set X) := by
  classical
  have hb : ∀ i, ∃ b, sideRegion (e := e) (i, b) = (l i : Set X) ∧
      sideRegion (e := e) (i, !b) = (rt i : Set X) := fun i => by
    have h1 := card_ends_eq he hd i (V := l i) (hnhds i) (hcl i).1 (hcl i).2
    have h2 := card_ends_eq he hd i (V := rt i) (hnhds i) (hcl i).1 (hcl i).2
    simp only [if_true] at h1 h2
    by_cases ht : sideRegion (e := e) (i, true) = (l i : Set X)
    · refine ⟨true, ht, ?_⟩
      simp only [Bool.not_true]
      by_cases hlr : (l i : Set X) = rt i
      · by_contra hf
        rw [if_pos hlr.symm, if_pos ht, if_neg (hlr ▸ hf)] at h1
        omega
      · by_contra hf
        rw [if_neg hlr, if_neg (fun h => hlr (ht.symm.trans h)), if_neg hf] at h2
        omega
    · refine ⟨false, ?_, ?_⟩
      · by_contra hf
        rw [if_neg ht, if_neg hf] at h1
        omega
      · simp only [Bool.not_false]
        by_contra hf
        rw [if_neg ht] at h1
        by_cases hlr : (l i : Set X) = rt i
        · rw [if_pos hlr.symm] at h1
          split_ifs at h1 <;> omega
        · by_cases hft : sideRegion (e := e) (i, false) = (l i : Set X)
          · rw [if_neg hlr, if_neg hf, if_neg (fun h => hlr (hft.symm.trans h))] at h2
            omega
          · rw [if_neg hft] at h1
            omega
  choose bl hbl using hb
  refine ⟨⟨fun k => (k.1, bif k.2 then !bl k.1 else bl k.1),
    fun k => (k.1, Bool.xor k.2 (bl k.1)), fun k => ?_, fun k => ?_⟩, fun k => rfl, fun k => ?_⟩
  · obtain ⟨i, s⟩ := k
    cases s <;> cases h : bl i <;> simp [h]
  · obtain ⟨i, s⟩ := k
    cases s <;> cases h : bl i <;> simp [h]
  · obtain ⟨i, s⟩ := k
    cases s
    · exact (hbl i).1
    · exact (hbl i).2

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X]

/-- **The regions as words.** -/
theorem exists_regionWords (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X)
    (hn : 0 < C.numCurves) {l rt : Fin C.numCurves → C.regions}
    (hnhds : ∀ i, ∀ x ∈ (C.curve i).range, (l i : Set X) ∪ rt i ∪ (C.curve i).range ∈ 𝓝 x)
    (hcl : ∀ i, ((C.curve i).range ∩ closure (l i : Set X)).Nonempty ∧
      ((C.curve i).range ∩ closure (rt i : Set X)).Nonempty)
    (hconn : ∀ v w, Relation.EqvGen (fun p q => ∃ i, l i = p ∧ rt i = q) v w) (x₀ : X) :
    Nonempty (RegionWords x₀ l rt) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨e, he, hd⟩ := C.exists_bands o
  obtain ⟨φ, hφ1, hφ⟩ := exists_endSide he hd hnhds hcl
  choose h m en xV Φ s hχ hloop using fun V : C.regions =>
    exists_regionGroup o he hd V.2 (exists_sideRegion_eq he hd hn V.2)
  -- the ends of the graph at a region
  let se : ∀ V, Fin (m V + 1) ≃ {k : Fin C.numCurves × Bool // endRegion l rt k = V} := fun V =>
    (en V).trans (φ.subtypeEquiv fun k => by
      rw [hφ, Subtype.coe_inj]).symm
  have hse : ∀ V (j : Fin (m V + 1)), φ (se V j).1 = (en V j).1 := fun V j => by
    show φ (φ.symm (en V j).1) = _
    exact φ.apply_symm_apply _
  -- the bands as maps of the plane
  let f : Fin C.numCurves → C(ℝ × ℝ, X) := fun i => ⟨e i, (he i).1.contMDiff.continuous⟩
  have hper : ∀ i t u, f i (t + 1, u) = f i (t, u) := fun i t u => by
    simpa [f] using (he i).1.apply_add_int t u 1
  have hf0 : ∀ i t, f i (t, 0) = C.curve i t := fun i t => (he i).2 t
  let c₀ : Fin C.numCurves × Bool → ℝ := fun k => coreSide (φ k).2
  -- the paths from the region at an end to the point of its curve
  have hend : ∀ k, ∃ (p : (endRegion l rt k : Set X)) (q : Path.Homotopic.Quotient (xV _) p)
      (hp : f k.1 (0, c₀ k) = (p : X)) (L : Path (f k.1 (0, c₀ k)) (f k.1 (0, c₀ k))),
      (∀ t : I, L t = f k.1 ((t : ℝ), c₀ k)) ∧
      ∀ α : Path.Homotopic.Quotient x₀ (xV (endRegion l rt k) : X),
        pathHom α ((Φ _).symm (peripheralWord (h _) (m _) ((se _).symm ⟨k, rfl⟩) ^
          (s _ ((se _).symm ⟨k, rfl⟩) : ℤ))) =
        basedClass (α.trans ((inclClass q).cast rfl hp)) (.mk L) := by
    intro k
    set V := endRegion l rt k with hV
    set j := (se V).symm ⟨k, rfl⟩ with hj
    obtain ⟨p, q, L, hL, hw⟩ := hloop V j
    have hk : (en V j).1 = φ k := by rw [← hse, hj, Equiv.apply_symm_apply]
    have hL' : ∀ t : I, (L t : X) = f k.1 ((t : ℝ), c₀ k) := fun t => by
      rw [hL, hk]
      simp only [f, c₀, hφ1]
      rfl
    have hp : f k.1 (0, c₀ k) = (p : X) := by simpa using (hL' 0).symm
    let L₁ : Path (f k.1 (0, c₀ k)) (f k.1 (0, c₀ k)) :=
      (L.map continuous_subtype_val).cast hp hp
    refine ⟨p, q, hp, L₁, fun t => hL' t, fun α => ?_⟩
    rw [hw, pathHom_basedClass, inclClass_mk L hp L₁ fun t => rfl, basedClass_trans_cast]
  choose pk qk hpk Lk hLk hwk using hend
  let ρ : ∀ k, Path.Homotopic.Quotient (xV (endRegion l rt k) : X) (f k.1 (0, 0)) := fun k =>
    ((inclClass (qk k)).cast rfl (hpk k)).trans (planeClass (f k.1) (0, c₀ k) (0, 0))
  -- the paths along a tree
  obtain ⟨root⟩ : Nonempty C.regions := ⟨l ⟨0, hn⟩⟩
  obtain ⟨α, d, par, -, hpar⟩ := exists_treeGauge l rt hconn (fun V => (xV V : X))
    (fun i => f i (0, 0)) (fun i => ρ (i, false)) (fun i => ρ (i, true)) root
    (.mk (PathConnectedSpace.somePath x₀ (xV root : X)))
  let P : ∀ k : Fin C.numCurves × Bool, Path.Homotopic.Quotient x₀ (f k.1 (0, 0)) :=
    fun k => (α _).trans (ρ k)
  let L₀ : ∀ i, Path.Homotopic.Quotient (f i (0, 0)) (f i (0, 0)) := fun i =>
    .mk (coreLoop (f i) (hper i))
  let cc : Fin C.numCurves → FundamentalGroup X x₀ := fun i => basedClass (P (i, false)) (L₀ i)
  let tt : Fin C.numCurves → FundamentalGroup X x₀ := fun i =>
    pathTurn (P (i, false)) (P (i, true))
  let ec : Fin C.numCurves × Bool → FundamentalGroup X x₀ := fun k =>
    bif k.2 then tt k.1 * cc k.1 * (tt k.1)⁻¹ else cc k.1
  have hec : ∀ k, ec k = basedClass (P k) (L₀ k.1) := by
    rintro ⟨i, b⟩
    cases b
    · rfl
    · exact (basedClass_eq_conj _ _ _).symm
  let ψ : ∀ V : C.regions, FreeGroup ((Fin (h V) ⊕ Fin (h V)) ⊕ Fin (m V)) →*
      FundamentalGroup X x₀ := fun V => (pathHom (α V)).comp (Φ V).symm.toMonoidHom
  have hψ : ∀ k V (hk : endRegion l rt k = V),
      ψ V (peripheralWord (h V) (m V) ((se V).symm ⟨k, hk⟩) ^
        (s V ((se V).symm ⟨k, hk⟩) : ℤ)) = ec k := by
    rintro k _ rfl
    refine (hwk k (α _)).trans ?_
    rw [hec, parallel_eq_conj_core (f k.1) (hper k.1) (c₀ k) (Lk k) (hLk k), basedClass_conj,
      Path.Homotopic.Quotient.trans_assoc]
  have hψ' : ∀ V (j : Fin (m V + 1)),
      ψ V (peripheralWord (h V) (m V) j) = ec (se V j).1 ^ (s V j : ℤ) := fun V j => by
    have := hψ (se V j).1 V (se V j).2
    rw [show (se V).symm ⟨(se V j).1, (se V j).2⟩ = j from (se V).symm_apply_apply j] at this
    rw [← this, ← map_zpow, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      zpow_one]
  let hA : ∀ V, Fin (h V) → FundamentalGroup X x₀ := fun V j =>
    ψ V (FreeGroup.of (Sum.inl (Sum.inl j)))
  let hB : ∀ V, Fin (h V) → FundamentalGroup X x₀ := fun V j =>
    ψ V (FreeGroup.of (Sum.inl (Sum.inr j)))
  -- the subgroup of the elements
  set H := Subgroup.closure (range cc ∪ range tt ∪ ⋃ V, (range (hA V) ∪ range (hB V))) with hH
  have hec' : ∀ k, ec k ∈ H := by
    have hc : ∀ i, cc i ∈ H := fun i => Subgroup.subset_closure (.inl (.inl ⟨i, rfl⟩))
    have ht : ∀ i, tt i ∈ H := fun i => Subgroup.subset_closure (.inl (.inr ⟨i, rfl⟩))
    rintro ⟨i, b⟩
    cases b
    · exact hc i
    · exact H.mul_mem (H.mul_mem (ht i) (hc i)) (H.inv_mem (ht i))
  have hhom : ∀ (V : C.regions) (γ : FundamentalGroup (V : Set X) (xV V)), pathHom (α V) γ ∈ H := by
    intro V γ
    obtain ⟨w, rfl⟩ := (Φ V).symm.surjective γ
    show ψ V w ∈ H
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact H.one_mem
    | of x =>
      rcases x with (j | j) | j
      · exact Subgroup.subset_closure (.inr (mem_iUnion.2 ⟨V, .inl ⟨j, rfl⟩⟩))
      · exact Subgroup.subset_closure (.inr (mem_iUnion.2 ⟨V, .inr ⟨j, rfl⟩⟩))
      · rw [← peripheralWord_castSucc (h V) (m V) j, hψ']
        exact H.zpow_mem (hec' _) _
    | inv_of x hx => rw [map_inv]; exact H.inv_mem hx
    | mul x y hx hy => rw [map_mul]; exact H.mul_mem hx hy
  have hPturn : ∀ i b, pathTurn (P (i, b)) (P (i, false)) ∈ H := by
    intro i b
    cases b
    · rw [pathTurn_self]
      exact H.one_mem
    · rw [← pathTurn_inv]
      exact H.inv_mem (Subgroup.subset_closure (.inl (.inr ⟨i, rfl⟩)))
  -- paths to all points
  have hVpc : ∀ V : C.regions, PathConnectedSpace (V : Set X) := fun V => by
    have := (CurveSystem.isOpen_region V.2).locallyPathConnectedSpace
    have : ConnectedSpace (V : Set X) :=
      Subtype.connectedSpace (CurveSystem.isConnected_region V.2).1
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let reg : ∀ y, y ∉ C.support → C.regions := fun y hy =>
    ⟨_, CurveSystem.connectedComponentIn_mem_regions hy⟩
  have hon : ∀ y ∈ C.support, ∃ (i : Fin C.numCurves) (u : ℝ), f i (u, 0) = y := fun y hy => by
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hy
    exact ⟨i, u, (hf0 i u).trans hu⟩
  choose ci cu hcu using hon
  let Pt : ∀ y, Path.Homotopic.Quotient x₀ y := fun y =>
    if hy : y ∈ C.support then
      ((P (ci y hy, false)).trans (planeClass (f (ci y hy)) (0, 0) (cu y hy, 0))).cast rfl
        (hcu y hy).symm
    else (α (reg y hy)).trans (inclClass (Path.Homotopic.Quotient.mk
      ((hVpc (reg y hy)).somePath (xV (reg y hy))
        ⟨y, mem_connectedComponentIn (show y ∈ C.supportᶜ from hy)⟩)))
  have hPoff : ∀ (V : C.regions) (z : (V : Set X)) (a : Path.Homotopic.Quotient (xV V) z),
      pathTurn ((α V).trans (inclClass a)) (Pt z) ∈ H := by
    intro V z a
    have hz : (z : X) ∉ C.support := (CurveSystem.isConnected_region V.2).2 z.2
    have gen : ∀ W : C.regions, W = V → ∀ hw : (z : X) ∈ (W : Set X),
        pathTurn ((α V).trans (inclClass a)) ((α W).trans (inclClass
          (Path.Homotopic.Quotient.mk ((hVpc W).somePath (xV W) ⟨z, hw⟩)))) ∈ H := by
      rintro W rfl hw
      rw [pathTurn_inclClass]
      exact hhom _ _
    simp only [Pt, dif_neg hz]
    exact gen _ (Subtype.ext (CurveSystem.eq_connectedComponentIn V.2 z.2).symm) _
  -- off the core a lift and the chosen path agree
  have hband : ∀ i (q : ℝ × ℝ), q.2 ≠ 0 →
      pathTurn ((P (i, false)).trans (planeClass (f i) (0, 0) q)) (Pt (f i q)) ∈ H := by
    intro i q hq
    obtain ⟨b, hb⟩ : ∃ b, 0 < coreSide b * q.2 := by
      rcases hq.lt_or_gt with h | h
      · exact ⟨false, by simpa [coreSide] using h⟩
      · exact ⟨true, by simpa [coreSide] using h⟩
    set k := φ.symm (i, b) with hk
    have hφk : φ k = (i, b) := φ.apply_symm_apply _
    have hk1 : k.1 = i := by rw [← hφ1, hφk]
    have hck : c₀ k = coreSide b := by simp [c₀, hφk]
    have hmem : ∀ p ∈ segment ℝ ((0, c₀ k) : ℝ × ℝ) q,
        f i p ∈ (endRegion l rt k : Set X) := by
      intro p hp
      rw [← hφ k, hφk]
      have hcs : ∀ r ∈ segment ℝ ((0, coreSide b) : ℝ × ℝ) q, 0 < coreSide b * r.2 := by
        refine fun r hr => (Convex.segment_subset (s := {r : ℝ × ℝ | 0 < coreSide b * r.2})
          (convex_halfSpace_gt (IsLinearMap.mk (fun x y => by simp [mul_add])
            fun c x => by simp [mul_left_comm]) 0) (by simp [coreSide_mul_self]) hb) hr
      have hp' := hcs p (hck ▸ hp)
      cases b
      · exact CurveSystem.side_subset_region he hd i isConnected_Iio self_notMem_Iio
          (show coreSide false < 0 by simp [coreSide])
          ⟨p, ⟨trivial, by simpa [coreSide] using hp'⟩, rfl⟩
      · exact CurveSystem.side_subset_region he hd i isConnected_Ioi self_notMem_Ioi
          (show 0 < coreSide true by simp [coreSide])
          ⟨p, ⟨trivial, by simpa [coreSide] using hp'⟩, rfl⟩
    clear_value k
    obtain ⟨i', b'⟩ := k
    obtain rfl : i = i' := hk1.symm
    refine pathTurn_mem_trans (q := (P (i, b')).trans (planeClass (f i) (0, 0) q)) ?_ ?_
    · rw [pathTurn_trans_right]
      exact pathTurn_mem_symm (hPturn i b')
    · have hseg : range (Path.segment ((0, c₀ (i, b')) : ℝ × ℝ) q) ⊆
          {p | f i p ∈ (endRegion l rt (i, b') : Set X)} := by
        rw [Path.range_segment]
        exact hmem
      let z : (endRegion l rt (i, b') : Set X) := ⟨f i q, hmem q (right_mem_segment ℝ _ _)⟩
      let r : Path (⟨f i (0, c₀ (i, b')), hmem _ (left_mem_segment ℝ _ _)⟩ :
          (endRegion l rt (i, b') : Set X)) z :=
        { toFun := fun t => ⟨f i (Path.segment (0, c₀ (i, b')) q t), hseg ⟨t, rfl⟩⟩
          continuous_toFun := ((f i).continuous.comp
            (Path.segment (0, c₀ (i, b')) q).continuous).subtype_mk _
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp [z]) }
      have hP : (P (i, b')).trans (planeClass (f i) (0, 0) q) = (α _).trans (inclClass
          (((qk (i, b')).cast rfl (Subtype.ext (hpk (i, b')))).trans (.mk r))) := by
        rw [inclClass_trans]
        simp only [P, ρ, Path.Homotopic.Quotient.trans_assoc, planeClass_trans]
        refine congrArg₂ (fun
            (a : Path.Homotopic.Quotient (xV (endRegion l rt (i, b')) : X) (f i (0, c₀ (i, b'))))
            (b : Path.Homotopic.Quotient (f i (0, c₀ (i, b'))) (f i q)) =>
          (α (endRegion l rt (i, b'))).trans (a.trans b)) ?_ ?_
        · have gen : ∀ {A : Set X} {x p : A} (q : Path.Homotopic.Quotient x p) (p' : A)
              (h : p' = p), (inclClass q).cast rfl (congrArg Subtype.val h) =
                inclClass (q.cast rfl h) := by
            rintro A x p q p' rfl
            simp
          exact gen (qk (i, b')) ⟨f i (0, c₀ (i, b')), hmem _ (left_mem_segment ℝ _ _)⟩
            (Subtype.ext (hpk (i, b')))
        · rfl
      rw [hP]
      exact hPoff _ z _
  have hshift : ∀ {i} {q q' : ℝ × ℝ}, f i q = f i q' → q.2 = 0 →
      ∀ hq : f i q = f i q', pathTurn ((P (i, false)).trans (planeClass (f i) (0, 0) q))
        (((P (i, false)).trans (planeClass (f i) (0, 0) q')).cast rfl hq) ∈ H := by
    intro i q q' heq hq0 hq
    obtain ⟨h2, n, hn'⟩ := (he i).1.injective_mod q q' heq
    have hq'0 : q'.2 = 0 := h2 ▸ hq0
    obtain ⟨a, a2⟩ := q
    obtain ⟨a', a2'⟩ := q'
    obtain rfl : a2 = 0 := hq0
    obtain rfl : a2' = 0 := hq'0
    obtain rfl : a' = a + n := hn'
    have hpath : (planeClass (f i) (a + n, 1) (a + n, 0)).cast
        ((he i).1.apply_add_int a 1 n).symm hq = planeClass (f i) (a, 1) (a, 0) := by
      refine planeClass_heq_of_periodic (f i) (fun t => ?_) _ hq
      simp only [Path.segment, Path.coe_mk_mk, AffineMap.lineMap_apply_module, Prod.smul_mk,
        Prod.mk_add_mk]
      rw [show (1 - (t : ℝ)) • (a + (n : ℝ)) + (t : ℝ) • (a + (n : ℝ)) =
        ((1 - (t : ℝ)) • a + (t : ℝ) • a) + (n : ℝ) by simp only [smul_eq_mul]; ring]
      exact ((he i).1.apply_add_int _ _ n).symm
    have key : ∀ (u v : X) (huv : u = v) (w : X) (r : Path.Homotopic.Quotient v w)
        (hw : w = w), (Pt v).trans r = (Pt u).trans (r.cast huv hw) := by
      rintro u v rfl w r hw
      simp
    rw [← planeClass_trans (f i) (0, 0) (a, 1) (a, 0),
      ← planeClass_trans (f i) (0, 0) (a + n, 1) (a + n, 0),
      ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc]
    refine pathTurn_mem_trans (q := (Pt (f i (a, 1))).trans (planeClass (f i) (a, 1) (a, 0)))
      (by rw [pathTurn_trans_right]; exact hband i (a, 1) one_ne_zero) ?_
    have h3 := hband i (a + n, 1) one_ne_zero
    have gen : ∀ (u v : X) (huv : u = v) (w w' : X) (hw : w = w')
        (A : Path.Homotopic.Quotient x₀ v) (r : Path.Homotopic.Quotient v w')
        (r' : Path.Homotopic.Quotient u w), r.cast huv hw = r' → pathTurn A (Pt v) ∈ H →
        pathTurn ((Pt u).trans r') ((A.trans r).cast rfl hw) ∈ H := by
      rintro u v rfl w w' rfl A r r' rfl hA
      rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl,
        pathTurn_trans_right]
      exact pathTurn_mem_symm hA
    exact gen _ _ _ _ _ hq _ _ _ hpath h3
  have hchart : ∀ i (q : ℝ × ℝ),
      pathTurn ((P (i, false)).trans (planeClass (f i) (0, 0) q)) (Pt (f i q)) ∈ H := by
    intro i q
    by_cases hq : q.2 = 0
    · have hy : f i q ∈ C.support := (CurveSystem.band_mem_support_iff he hd).2 hq
      simp only [Pt, dif_pos hy]
      have gen : ∀ (i' : Fin C.numCurves) (u' : ℝ) (h : f i' (u', 0) = f i q),
          pathTurn ((P (i, false)).trans (planeClass (f i) (0, 0) q))
            (((P (i', false)).trans (planeClass (f i') (0, 0) (u', 0))).cast rfl h.symm) ∈ H := by
        intro i' u' h
        obtain rfl : i' = i := by_contra fun hne =>
          disjoint_left.1 (hd hne) ⟨(u', 0), h⟩ ⟨q, rfl⟩
        exact hshift h.symm hq h.symm
      exact gen _ _ (hcu _ hy)
    · exact hband i q hq
  have hgen : H = ⊤ := by
    suffices key : ∀ H' : Subgroup (FundamentalGroup X x₀),
        (∀ {y} (p p' : Path.Homotopic.Quotient x₀ y), pathTurn p p' ∈ H →
          pathTurn ((Pt x₀).symm.trans p) ((Pt x₀).symm.trans p') ∈ H') → H' = ⊤ by
      have h := key (H.map (MulAut.conj
        (FundamentalGroup.fromPath (Pt x₀) : FundamentalGroup X x₀)).toMonoidHom) fun p p' hp =>
          ⟨_, hp, ?_⟩
      · refine eq_top_iff.2 fun x _ => ?_
        obtain ⟨y, hy, hxy⟩ := h.ge (Subgroup.mem_top
          (MulAut.conj (FundamentalGroup.fromPath (Pt x₀) : FundamentalGroup X x₀) x))
        exact (MulAut.conj _).injective hxy ▸ hy
      · induction p using Path.Homotopic.Quotient.ind with | mk p =>
        induction p' using Path.Homotopic.Quotient.ind with | mk p' =>
        generalize Pt x₀ = P₀
        induction P₀ using Path.Homotopic.Quotient.ind with | mk P₀ =>
        show (_ : Path.Homotopic.Quotient x₀ x₀) = _
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, FundamentalGroup.mul_def,
          FundamentalGroup.inv_def, pathTurn, ← Path.Homotopic.Quotient.mk_symm,
          ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm, Path.symm_symm]
        simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.trans_assoc]
    intro H' hH'
    refine eq_top_of_pathTurn_mem H' (fun y => (Pt x₀).symm.trans (Pt y))
      (by simp; exact H'.one_mem) fun y => ?_
    suffices ∃ U ∈ 𝓝 y, ∀ (z z' : X) (r : Path z z'), range r ⊆ U →
        pathTurn ((Pt z).trans (.mk r)) (Pt z') ∈ H by
      obtain ⟨U, hU, hr⟩ := this
      refine ⟨U, hU, fun z z' r hrU => ?_⟩
      rw [Path.Homotopic.Quotient.trans_assoc]
      exact hH' _ _ (hr z z' r hrU)
    by_cases hy : y ∈ C.support
    · obtain ⟨φ₀, hq₀, hφ₀⟩ :=
        (he (ci y hy)).1.isLocalDiffeomorph.isLocalHomeomorph (cu y hy, 0)
      refine ⟨φ₀ '' φ₀.source, ?_, fun z z' r hr => ?_⟩
      · rw [φ₀.image_source_eq_target, ← hcu y hy]
        refine φ₀.open_target.mem_nhds ?_
        show e (ci y hy) (cu y hy, 0) ∈ _
        rw [hφ₀]
        exact φ₀.map_source hq₀
      · rw [φ₀.image_source_eq_target] at hr
        set i := ci y hy
        let R : Path (φ₀.symm z) (φ₀.symm z') :=
          r.map' (φ₀.continuousOn_symm.mono hr)
        have hfz : ∀ w ∈ φ₀.target, f i (φ₀.symm w) = w := fun w hw => by
          show e i (φ₀.symm w) = w
          rw [hφ₀, φ₀.right_inv hw]
        have hz := hfz z (hr ⟨0, r.source⟩)
        have hz' := hfz z' (hr ⟨1, r.target⟩)
        have hmk : Path.Homotopic.Quotient.mk r =
            (planeClass (f i) (φ₀.symm z) (φ₀.symm z')).cast hz.symm hz'.symm := by
          rw [planeClass_eq (f i) R, ← Path.Homotopic.Quotient.mk_cast]
          exact congrArg Path.Homotopic.Quotient.mk
            (Path.ext (funext fun t => (hfz _ (hr ⟨t, rfl⟩)).symm))
        have gen : ∀ (u v : X) (hu : u = f i (φ₀.symm z)) (hv : v = f i (φ₀.symm z')),
            pathTurn ((Pt u).trans ((planeClass (f i) (φ₀.symm z) (φ₀.symm z')).cast hu hv))
              (Pt v) ∈ H := by
          intro u v hu hv
          subst hu hv
          rw [Path.Homotopic.Quotient.cast_rfl_rfl]
          refine pathTurn_mem_trans (q := ((P (i, false)).trans
            (planeClass (f i) (0, 0) (φ₀.symm z))).trans
              (planeClass (f i) (φ₀.symm z) (φ₀.symm z'))) ?_ ?_
          · rw [pathTurn_trans_right]
            exact pathTurn_mem_symm (hchart i _)
          · rw [Path.Homotopic.Quotient.trans_assoc, planeClass_trans]
            exact hchart i _
        rw [hmk]
        exact gen z z' hz.symm hz'.symm
    · refine ⟨_, (CurveSystem.isOpen_region (reg y hy).2).mem_nhds
        (mem_connectedComponentIn (show y ∈ C.supportᶜ from hy)), fun z z' r hr => ?_⟩
      set V := reg y hy
      obtain ⟨R, hR⟩ : ∃ R : Path (⟨z, hr ⟨0, r.source⟩⟩ : (V : Set X)) ⟨z', hr ⟨1, r.target⟩⟩,
          ∀ t, (R t : X) = r t :=
        ⟨{ toFun := fun t => ⟨r t, hr ⟨t, rfl⟩⟩
           continuous_toFun := r.continuous.subtype_mk _
           source' := Subtype.ext r.source
           target' := Subtype.ext r.target }, fun t => rfl⟩
      have hmk : Path.Homotopic.Quotient.mk r = inclClass (Path.Homotopic.Quotient.mk R) :=
        congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hR t).symm))
      rw [hmk]
      refine pathTurn_mem_trans (q := ((α V).trans (inclClass (Path.Homotopic.Quotient.mk
        ((hVpc V).somePath (xV V) ⟨z, hr ⟨0, r.source⟩⟩)))).trans
          (inclClass (Path.Homotopic.Quotient.mk R))) ?_ ?_
      · rw [pathTurn_trans_right]
        exact pathTurn_mem_symm (hPoff V _ _)
      · rw [Path.Homotopic.Quotient.trans_assoc, ← inclClass_trans]
        exact hPoff V _ _
  refine ⟨{
    genus := h
    sidesPred := m
    sideEquiv := se
    direction := s
    handleA := hA
    handleB := hB
    curveClass := cc
    turn := tt
    root := root
    depth := d
    euler := hχ
    represents := fun i => ?_
    relation := fun V => ?_
    tree := fun V hV => ?_
    closure_eq_top := hgen }⟩
  · have h0 : C.curve i 0 = f i (0, 0) := (hf0 i 0).symm
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (P (i, false))
    refine ⟨(coreLoop (f i) (hper i)).cast h0 h0, p.cast rfl h0, fun t => hf0 i t, ?_⟩
    show basedClass (P (i, false)) (L₀ i) = _
    rw [← hp]
    have gen : ∀ (y w : X) (hw : w = y) (p : Path x₀ y) (l : Path y y),
        basedClass (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk l) =
          FundamentalGroup.fromPath (.mk (((p.cast rfl hw).trans (l.cast hw hw)).trans
            (p.cast rfl hw).symm)) := by
      rintro y w rfl p l
      rfl
    exact gen _ _ h0 p (coreLoop (f i) (hper i))
  · have := congrArg (ψ V) (relator_mul_prod_peripheralWord (h V) (m V))
    rw [map_one, map_mul, surfaceRelator, map_list_prod, List.map_ofFn, map_list_prod,
      List.map_ofFn, map_list_prod, List.map_ofFn] at this
    simpa [hψ', hA, hB, ec, Function.comp_def, commutatorElement_def] using this
  · rcases hpar V hV with ⟨hg, ⟨hlv, hdlt⟩ | ⟨hrv, hdlt⟩⟩
    · exact ⟨par V hV, false,
        (congrArg (fun p => pathTurn p (P (par V hV, true))) hg).trans (pathTurn_self _), hlv, hdlt⟩
    · exact ⟨par V hV, true,
        (congrArg (fun p => pathTurn p (P (par V hV, true))) hg).trans (pathTurn_self _), hrv, hdlt⟩

end ConjectureProofs.SymplecticVolume

end
