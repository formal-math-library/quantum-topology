import Canon.CobordismProgram.InfiniteLoop.Sanity
import Canon.CobordismProgram.MadsenTillmann.Sanity
import Canon.Published5.ManifoldDimension
import Canon.Published5.ManifoldSequences
import Canon.Published5.ManifoldStabilisation.Sanity

/-!
# Tests of the sequences of long manifolds, of loops of closed manifolds and of loops of planes

* In the place `q` the long manifolds lie in `ℝ × (-1, 1)^q`, and stabilisation adds the last
  coordinate `0`.
* The first place for curves has the whole framed line beside the empty manifold; for surfaces and
  manifolds of higher dimension `d` the places `q` with `1 + q ≤ d` are points.
* The long direction has no ends: a point of the line moves off to infinity, and so lies in the
  component of the empty manifold.
* The vertices of the place `q` of the second sequence are the `q`-fold loops of closed manifolds of
  `ℝ^(1+q)`; stabilisation moves them along the new, last, axis with the new, first, coordinate of
  the cube. The first place for curves has the whole framed line.
* The loops of planes begin, for the space of all lines, with two points, the line `ℝ^1` and the
  base point. The colimit is the infinite loop space `Ω^(∞-1)` of the Madsen–Tillmann spectrum, and
  for the line over a point it has more than one component.
-/

namespace Published5.ManifoldSequencesSanity

open Bundle CategoryTheory CobordismProgram HigherBord Limits Set StabilisationSanity Topology
open scoped Simplicial unitInterval

variable {X F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ}

/-! ### Long manifolds -/

/-- The vertices of the place `q` are manifolds in `ℝ × (-1, 1)^q`. -/
theorem abs_lt_one {q : ℕ} (v : ((longSeq F E d).obj q) _⦋0⦌) :
    ∀ x ∈ (TopCat.toSSetObj₀Equiv v).1.manifold.1, ∀ j, |x (Fin.natAdd 1 j)| < 1 := fun x hx j =>
  (TopCat.toSSetObj₀Equiv v).2 x hx _ (by simp)

/-- Stabilisation adds the last coordinate `0`. -/
theorem mem_map_longSeq {q : ℕ} (v : ((longSeq F E d).obj q) _⦋0⦌)
    (y : EuclideanSpace ℝ (Fin (1 + (q + 1)))) :
    y ∈ (TopCat.toSSetObj₀Equiv
      (((longSeq F E d).map (homOfLE q.le_succ)).app _ v)).1.manifold.1 ↔
        WithLp.toLp 2 (fun i : Fin (1 + q) => y i.castSucc) ∈
          (TopCat.toSSetObj₀Equiv v).1.manifold.1 ∧ y (Fin.last (1 + q)) = 0 := by
  have h : (longSeq F E d).map (homOfLE q.le_succ) = _ := Functor.ofSequence_map_homOfLE_succ _ _
  rw [h]
  exact mem_stabilise_iff

/-- The first place for curves has the whole framed line beside the empty manifold. -/
theorem nontrivial_longSeq : Nontrivial (((longSeq (EuclideanSpace ℝ (Fin 1))
    (Trivial Unit (EuclideanSpace ℝ (Fin 1))) 1).obj 0) _⦋0⦌) := by
  have : Nontrivial (TopCat.of (longManifolds (EuclideanSpace ℝ (Fin 1))
      (Trivial Unit (EuclideanSpace ℝ (Fin 1))) 1 1 1)) :=
    ⟨⟨.flat 1, flat_mem_longManifolds_iff.2 le_rfl⟩, ⟨.empty, fun x hx => hx.elim⟩, fun h =>
      univ_nonempty.ne_empty (congrArg (fun M => M.1.manifold.1) h)⟩
  exact (TopCat.toSSetObj₀Equiv (X := TopCat.of (longManifolds _ _ 1 1 1))).nontrivial

/-- For `d ≥ 2` there is no long manifold in the place `q` but the empty one, as long as `ℝ^(1+q)`
has at most the dimension `d`. -/
theorem subsingleton_longSeq {q : ℕ} (hd : 2 ≤ d) (hq : 1 + q ≤ d) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((longSeq F E d).obj q).obj k) := by
  have h (M : longManifolds F E d (1 + q) 1) : M.1 = .empty := by
    obtain hq | rfl := hq.lt_or_eq
    · exact M.1.eq_empty_of_lt (by rwa [finrank_euclideanSpace_fin])
    · refine ManifoldSpace.eq_empty ((M.1.eq_empty_or_eq_univ (by simp)).resolve_right fun hM => ?_)
      have := M.2 (WithLp.toLp 2 fun _ => 1) (hM.ge trivial) ⟨1, hd⟩ le_rfl
      simp at this
  have : Subsingleton (longManifolds F E d (1 + q) 1) :=
    ⟨fun M N => Subtype.ext ((h M).trans (h N).symm)⟩
  exact (TopCat.toSSetObjEquiv (TopCat.of (longManifolds F E d (1 + q) 1)) k).subsingleton

/-- The long direction has no ends: a point of the line moves off to infinity, and so lies in the
component of the empty manifold. -/
theorem exists_escaping_point : ∃ v w : ((longSeq Unit (Trivial Unit Unit) 0).obj 0) _⦋0⦌,
    (TopCat.toSSetObj₀Equiv v).1.manifold.1.Nonempty ∧
      (TopCat.toSSetObj₀Equiv w).1.manifold.1 = ∅ ∧ SSet.π₀.mk v = SSet.π₀.mk w := by
  let M : ManifoldSpace Unit (Trivial Unit Unit) 0 (EuclideanSpace ℝ (Fin 0)) := .point 0
  let f : I → longManifolds Unit (Trivial Unit Unit) 0 1 1 := fun t =>
    ⟨suspendManifold _ _ 0 0 (t, M), longManifolds_self.ge trivial⟩
  have hf : Continuous f := ((suspendManifold _ _ 0 0).continuous.comp
    (.prodMk_left M)).subtype_mk _
  let p : Path (f (unitInterval.sigmoid 0)) (f 1) :=
    { toFun := fun s => f (max s (unitInterval.sigmoid 0))
      continuous_toFun := hf.comp (continuous_id.max continuous_const)
      source' := congrArg f (max_eq_right unitInterval.nonneg')
      target' := congrArg f (max_eq_left unitInterval.le_one') }
  refine ⟨TopCat.toSSetObj₀Equiv.symm (f (unitInterval.sigmoid 0)),
    TopCat.toSSetObj₀Equiv.symm (f 1), ?_, ?_, SSet.π₀.sound
      (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm p))⟩
  · change ((stabilise _ _ 0 0 M).translate
      (lastAxis 0 (loopCoordinate (unitInterval.sigmoid 0)))).manifold.1.Nonempty
    rw [loopCoordinate_sigmoid]
    exact ⟨_, 0, rfl, (sub_self _).symm⟩
  · change ((stabilise _ _ 0 0 M).translate (lastAxis 0 (loopCoordinate 1))).manifold.1 = ∅
    rw [loopCoordinate_one]
    rfl

/-! ### Loops of closed manifolds -/

/-- The closed manifold of a vertex at a point of the cube. -/
noncomputable def value {q : ℕ} (v : ((closedSeq F E d).obj q) _⦋0⦌) (t : Fin q → I) :
    ManifoldSpace F E d (EuclideanSpace ℝ (Fin (1 + q))) :=
  (TopCat.toSSetObj₀Equiv v).1 t

/-- On the boundary of the cube the manifold is empty. -/
theorem value_of_mem_boundary {q : ℕ} (v : ((closedSeq F E d).obj q) _⦋0⦌) {t : Fin q → I}
    (ht : t ∈ Cube.boundary (Fin q)) : value v t = .empty :=
  (TopCat.toSSetObj₀Equiv v).2 t ht

/-- Each loop of closed manifolds is a vertex. -/
theorem exists_value_eq {q : ℕ} (γ : GenLoop (Fin q)
    (ManifoldSpace F E d (EuclideanSpace ℝ (Fin (1 + q)))) .empty) :
    ∃ v : ((closedSeq F E d).obj q) _⦋0⦌, ∀ t, value v t = γ t :=
  ⟨TopCat.toSSetObj₀Equiv.symm
    (γ : loopStage (spectrumShift (manifoldSpectrum F E d) 1) q), fun _ => rfl⟩

/-- Stabilisation adds a last coordinate, which runs through the line with the new coordinate of the
cube, the first one. -/
theorem mem_value_map {q : ℕ} (v : ((closedSeq F E d).obj q) _⦋0⦌) (c : ℝ) (s : Fin q → I)
    (y : EuclideanSpace ℝ (Fin (1 + (q + 1)))) :
    y ∈ (value (((closedSeq F E d).map (homOfLE q.le_succ)).app _ v)
      (Fin.cons (unitInterval.sigmoid c) s)).manifold.1 ↔
        WithLp.toLp 2 (fun i : Fin (1 + q) => y i.castSucc) ∈ (value v s).manifold.1 ∧
          y (Fin.last (1 + q)) = c := by
  have h : (closedSeq F E d).map (homOfLE q.le_succ) = _ := Functor.ofSequence_map_homOfLE_succ _ _
  rw [h]
  change y ∈ ((stabilise F E d (1 + q) (value v s)).translate
    (lastAxis (1 + q) (loopCoordinate (unitInterval.sigmoid c)))).manifold.1 ↔ _
  rw [loopCoordinate_sigmoid]
  refine (mem_stabilise_iff (y := y - EuclideanSpace.single (Fin.last (1 + q)) c)).trans ?_
  simp [firstCoordinates, sub_eq_zero]

/-- The first place for curves has the whole framed line beside the empty manifold. -/
theorem nontrivial_closedSeq : Nontrivial (((closedSeq (EuclideanSpace ℝ (Fin 1))
    (Trivial Unit (EuclideanSpace ℝ (Fin 1))) 1).obj 0) _⦋0⦌) := by
  have : Nontrivial ((spectrumShift (manifoldSpectrum (EuclideanSpace ℝ (Fin 1))
      (Trivial Unit (EuclideanSpace ℝ (Fin 1))) 1) 1).space 0) :=
    ⟨ManifoldSpace.flat 1, ManifoldSpace.empty, fun h => univ_nonempty.ne_empty
      (congrArg (fun M : ManifoldSpace _ _ _ _ => M.manifold.1) h)⟩
  exact ((TopCat.toSSetObj₀Equiv (X := loopStage _ 0)).trans
    (genLoopHomeoOfIsEmpty (Fin 0) _).toEquiv).nontrivial

/-- The sequence begins with points, as long as `ℝ^(1+q)` has a dimension less than `d`. -/
theorem subsingleton_closedSeq {q : ℕ} (hq : 1 + q < d) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((closedSeq F E d).obj q).obj k) := by
  have h (M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin (1 + q)))) : M = .empty :=
    M.eq_empty_of_lt (by rwa [finrank_euclideanSpace_fin])
  have : Subsingleton (loopStage (spectrumShift (manifoldSpectrum F E d) 1) q) :=
    ⟨fun γ δ => Subtype.ext (ContinuousMap.ext fun t => (h _).trans (h _).symm)⟩
  exact (TopCat.toSSetObjEquiv (loopStage _ q) k).subsingleton

/-! ### Loops of planes -/

/-- For the space of all lines the sequence begins with the line `ℝ^1` and the base point. -/
theorem card_planeSeq :
    Nat.card (((planeSeq (.id (TopCat.infiniteGrassmannian 1))).obj 0) _⦋0⦌) = 2 := by
  let S := MadsenTillmann.stage (.id (TopCat.infiniteGrassmannian 1)) 1
  have h (x : S) : x.1.1 = LinearMap.range (TopCat.finiteCoordinates 1) :=
    Submodule.eq_of_le_of_finrank_eq x.2 <| by
      rw [Module.finrank_eq_of_rank_eq x.1.2, LinearMap.finrank_range_of_inj
        (TopCat.finiteCoordinates_injective 1), finrank_euclideanSpace_fin]
  have : Unique S :=
    { default := ⟨_, MadsenTillmannSanity.standardPlane_mem_stage 1 le_rfl ()⟩
      uniq := fun x => Subtype.ext (Subtype.ext ((h x).trans (h _).symm)) }
  obtain ⟨e⟩ := MadsenTillmannSanity.nonempty_space_equiv_option
    (.id (TopCat.infiniteGrassmannian 1))
  exact (Nat.card_congr (((TopCat.toSSetObj₀Equiv (X := loopStage _ 0)).trans
    (genLoopHomeoOfIsEmpty (Fin 0) _).toEquiv).trans e)).trans (by simp [S])

/-- The colimit is the infinite loop space `Ω^(∞-1)` of the Madsen–Tillmann spectrum. -/
theorem colimit_planeSeq {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) :
    colimit (planeSeq θ) = infiniteLoop.obj (spectrumShift (madsenTillmann θ) 1) :=
  rfl

/-- For the line over a point the colimit is not connected. -/
theorem nontrivial_π₀_colimit_planeSeq :
    Nontrivial (colimit (planeSeq (MadsenTillmannSanity.standardPlane 1))).π₀ :=
  have := MadsenTillmannSanity.nontrivial_homotopyGroup_standardPlane 1
  (InfiniteLoopSanity.nonempty_π₀_infiniteLoop_equiv_homotopyGroup_zero _).some.nontrivial

end Published5.ManifoldSequencesSanity
