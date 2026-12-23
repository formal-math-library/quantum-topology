/-
Bands of the two pants on a surface cut through the arcs of the braiding.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidTurnsRim
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.KeptInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BraidUnion

/-!
# Bands of the two pants of the braiding

On a surface cut through the circles and the arcs of the braiding the discs are beyond the
circles, each based at the marked point of its circle.  A band along the circles and the arcs
`0`, `1`, or `1`, `2`, has the rim of pants with the discs at the circles of their marked points.

## Main results

* `TuraevViro.Surfaces.IsCutThrough.marked_eq`: the marked vertices.
* `ShortProofs.TuraevViroExtended.IsBraidOrdered.exists_braidPaths`: the discs beyond the paths.
* `ShortProofs.TuraevViroExtended.IsBraidOrdered.exists_pantsRim`: **the rims.**
-/

open CategoryTheory MonoidalCategory TensorCat StringNet
open Function Set BordismB TuraevViro TuraevViro.Surfaces ShortProofs.TuraevViroExtended
open scoped Manifold

universe v u

noncomputable section

namespace TuraevViro.Surfaces

variable {n k N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M} {ℓ : Fin n → ℝ → M.carrier}
  {γ : Fin k → ℝ → S.carrier} {κ : Type} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices}

/-- The marked vertex at the start of a loop is its first division point. -/
theorem IsCutThrough.marked_eq (hcut : IsCutThrough U ℓ γ N φ v) (hN : 0 < N) {x : κ} {j : Fin n}
    (hx : q x = ℓ j 0) : U.marked x = φ (finProdFinEquiv (j, ⟨0, hN⟩)) := by
  classical
  obtain ⟨hne, hf, hpt⟩ := hcut.circle j 0 hN
  have hy : (stdSimplex.vertex (φ (finProdFinEquiv (j, ⟨0, hN⟩))) :
      stdSimplex ℝ (Fin U.triangulation.numVertices)).1 ∈
        U.triangulation.complex.stdRealization := by
    refine AbstractSimplicialComplex.closedFace_subset_realization _ hf
      ⟨(stdSimplex.vertex _).2, fun u hu => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    simp [hu.1]
  have e : (Pi.single (φ (finProdFinEquiv (j, ⟨0, hN⟩))) (1 - 0) +
      Pi.single (φ (finProdFinEquiv (j, ⟨(0 + 1) % N, Nat.mod_lt _ hN⟩))) 0 :
        Fin U.triangulation.numVertices → ℝ) =
      (stdSimplex.vertex (φ (finProdFinEquiv (j, ⟨0, hN⟩))) :
        stdSimplex ℝ (Fin U.triangulation.numVertices)).1 := by
    simp
  refine marked_eq_of_isCirclePoint U ⟨hy, ?_⟩
  refine (congrArg _ (Subtype.ext e.symm)).trans
    ((hpt 0 (left_mem_Icc.2 zero_le_one) (e ▸ hy)).trans ?_)
  simp [hx]

end TuraevViro.Surfaces

namespace ShortProofs.TuraevViroExtended

variable {W : BordismB (circle.sum circle) circle} {κ : Type}
  {q : κ → (circle.sum (circle.sum circle).reverse).carrier}
  {γ : Fin 3 → ℝ → W.bendIn.carrier} {n : ℕ} {hN : 2 < n + 1}
  {U : SurfaceTriangulation false W.bendIn q}
  {φ : Fin (3 * (n + 1)) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices}
  {z : Fin U.triangulation.numVertices → ℂ}
  (hcut : IsCutThrough U pantsLoops γ (n + 1) φ v) (hap : IsApart φ v (fun _ => 0) ![2, 1, 2])
  (hstr : IsStraight U.triangulation z)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
    (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![a, b, c] ↔ 0 < area z a b c))
  (hord : IsBraidOrdered z hN φ v) (e : κ ≃ Fin 3) (hq : ∀ x, q x = pantsLoops (e x) 0)
include hcut hap hstr hP hord hq

/-- **The discs beyond the paths.**  Of the six paths of the spine of all three arcs the arcs
have triangles on both sides and the circles a triangle and, beyond, the disc based at their
marked point; leaving out the arc `2`, or `0`, gives the spines of two arcs. -/
theorem IsBraidOrdered.exists_braidPaths :
    ∃ P : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (∀ a, (P 0 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) ∧
        (P 1 a).1 = (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) ∧
        (P 2 a).1 = (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))) ∧
        (P 3 a).1 = (v 0 a, v 0 (a + 1)) ∧ (P 4 a).1 = (v 1 a, v 1 (a + 1)) ∧
        (P 5 a).1 = (v 2 a, v 2 (a + 1))) ∧
      IsBraidTurns U.closure.toMap (spineEdges U φ v Finset.univ) P ∧
      (∀ i a, U.closure.toMap.face (P i a) ∈ range Sum.inl) ∧
      (∀ i a, U.closure.toMap.face (U.closure.toMap.flip (P i a)) ∈ range Sum.inl ↔ 3 ≤ i) ∧
      (∀ x, U.closure.toMap.vert (U.closure.base.1 (Sum.inr x)) =
        U.closure.toMap.vert (P ((e x).castLE (by omega)) 0)) ∧
      (∀ x a, U.closure.toMap.face (U.closure.toMap.flip (P ((e x).castLE (by omega)) a)) =
        Sum.inr x) ∧
      ∀ (A : Finset (Fin 3)) (c : Fin 6), A = {0, 1} ∧ c = 5 ∨ A = {1, 2} ∧ c = 3 →
        ∀ d, U.closure.toMap.edge d ∈ spineEdges U φ v A ↔
          ∃ i, i ≠ c ∧ ∃ a, d = P i a ∨ d = U.closure.toMap.flip (P i a) := by
  obtain ⟨P, hP', hT⟩ := IsBraidOrdered.exists_braidTurns hN hcut hap hstr hP hord
  have hside := hord.discOnLeft_iff hN hcut hap hstr hP
  have hswap : ∀ d, (U.closure.toMap.flip d).1 = d.1.swap := fun _ => rfl
  have hinl : ∀ f : U.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ κ,
      f ∈ range Sum.inl ↔ ¬ ∃ i, f = Sum.inr i := by
    rintro (t | i) <;> simp
  have h0 := IsCutThrough.not_discOnLeft hcut isCircleLoops_pantsLoops hN (j := 0)
    fun h => (hside 0).1 h rfl
  have hcirc : ∀ j : Fin 3, ∀ a,
      U.closure.toMap.face (P (j.castLE (by omega)) a) ∈ range Sum.inl ∧
      U.closure.toMap.face (U.closure.toMap.flip (P (j.castLE (by omega)) a)) ∉ range Sum.inl := by
    intro j a
    rw [hinl, hinl, not_not]
    fin_cases j
    · exact ⟨(h0 a).2 _ (hP' a).1, (h0 a).1 _ (congrArg Prod.swap (hP' a).1)⟩
    · exact ⟨IsCutThrough.not_backward_of_discOnLeft hcut hN ((hside 1).2 (by decide)) (hP' a).2.1,
        (hside 1).2 (by decide) _ _ (congrArg Prod.swap (hP' a).2.1)⟩
    · exact ⟨IsCutThrough.not_backward_of_discOnLeft hcut hN ((hside 2).2 (by decide))
          (hP' a).2.2.1,
        (hside 2).2 (by decide) _ _ (congrArg Prod.swap (hP' a).2.2.1)⟩
  -- a side of a disc is a step of a circle
  have hdisc : ∀ d i, U.closure.toMap.face d = Sum.inr i →
      d.1.1 ∈ range φ ∧ d.1.2 ∈ range φ ∧ d.edge ∈ spineEdges U φ v Finset.univ := by
    intro d i hd
    obtain ⟨j, a, h | h⟩ := hcut.exists_step_of_onCircles isCircleLoops_pantsLoops n.succ_pos
      ((onCircles_pair_iff d).2 (Or.inl ⟨i, hd⟩))
    · exact ⟨⟨_, (congrArg Prod.fst h).symm⟩, ⟨_, (congrArg Prod.snd h).symm⟩, d, rfl,
        Or.inl ⟨j, a, h⟩⟩
    · exact ⟨⟨_, (congrArg Prod.fst h).symm⟩, ⟨_, (congrArg Prod.snd h).symm⟩, d.swap,
        (PreAbstractSimplicialComplex.Dart.edge_eq_iff _ _).2 (Or.inr rfl),
        Or.inl ⟨j, a, congrArg Prod.swap h⟩⟩
  have harc : ∀ j : Fin 3, ∀ (d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
      (a : Fin (n + 1)), d.1 = (v j a, v j (a + 1)) ∨ d.1 = (v j (a + 1), v j a) →
      U.closure.toMap.face d ∈ range Sum.inl := by
    intro j d a hd
    rw [hinl]
    rintro ⟨i, hi⟩
    obtain ⟨h1, h2, -⟩ := hdisc d i hi
    have hboth : v j a ∈ range φ ∧ v j (a + 1) ∈ range φ := by
      rcases hd with e | e <;> rw [e] at h1 h2
      exacts [⟨h1, h2⟩, ⟨h2, h1⟩]
    rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
    · exact hap.notMem_range j (a + 1) (Nat.succ_pos _) (by omega) hboth.2
    · exact hap.notMem_range j a h a.2 hboth.1
  have hbase : ∀ x, U.closure.toMap.vert (U.closure.base.1 (Sum.inr x)) =
      U.closure.toMap.vert (P ((e x).castLE (by omega)) 0) := fun x => by
    refine (U.closure.vert_discBase x).trans ?_
    rw [hcut.marked_eq n.succ_pos (hq x)]
    show _ = (P _ 0).1.1
    have hs : stepSucc (Fin.last n) = (0 : Fin (n + 1)) := Fin.ext (Nat.mod_self _)
    generalize e x = i
    fin_cases i
    · exact (congrArg Prod.fst (hP' 0).1).symm
    · exact ((congrArg Prod.fst (hP' 0).2.1).trans (by rw [Fin.rev_zero, hs]; rfl)).symm
    · exact ((congrArg Prod.fst (hP' 0).2.2.1).trans (by rw [Fin.rev_zero, hs]; rfl)).symm
  have hmark : ∀ j : Fin 3, U.closure.toMap.vert
      (U.closure.toMap.flip (P (j.castLE (by omega)) (Fin.last n))) =
        U.closure.toMap.vert (P (j.castLE (by omega)) 0) := fun j => by
    fin_cases j
    exacts [hT.next_outer.2.2.2.2.vert_eq.symm, hT.next_left.2.2.vert_eq.symm,
      hT.next_right.2.2.2.vert_eq.symm]
  -- the disc is the same along a circle
  have hstep : ∀ (j : Fin 3) (a : Fin n),
      U.closure.toMap.face (U.closure.toMap.flip (P (j.castLE (by omega)) a.succ)) =
        U.closure.toMap.face (U.closure.toMap.flip (P (j.castLE (by omega)) a.castSucc)) := by
    intro j a
    obtain ⟨m, hm, hoff⟩ := (hT.inner (j.castLE (by omega)) a).1
    obtain ⟨i, hi⟩ := not_not.1 fun h =>
      (hcirc j a.castSucc).2 ((hinl _).2 h)
    have hf := face_flip_rot U.closure.toMap (U.closure.toMap.flip (P (j.castLE (by omega))
      a.castSucc))
    rcases m with _ | m
    · exact (congrArg _ (congrArg _ hm.symm)).trans hf
    · refine absurd ?_ (hoff 0 m.succ_pos)
      have := (hdisc _ i (hf.trans hi)).2.2
      rwa [show (U.closure.toMap.flip _).edge = _ from U.closure.toMap.edge_flip_eq _] at this
  have hface : ∀ x a, U.closure.toMap.face (U.closure.toMap.flip
      (P ((e x).castLE (by omega)) a)) = Sum.inr x := fun x => by
    have hlast : U.closure.toMap.face (U.closure.toMap.flip
        (P ((e x).castLE (by omega)) (Fin.last n))) = Sum.inr x := by
      obtain ⟨i, hi⟩ := not_not.1 fun h => (hcirc (e x) (Fin.last n)).2 ((hinl _).2 h)
      rw [U.closure.disc_vertex_inj _ (U.closure.base.1 (Sum.inr x)) i x hi
        (U.closure.base.2 _) ((hmark _).trans (hbase x).symm)]
      exact U.closure.base.2 _
    intro a
    induction a using Fin.reverseInduction with
    | last => exact hlast
    | cast a ih => exact (hstep _ a).symm.trans ih
  refine ⟨P, hP', hT, fun i a => ?_, fun i a => ?_, hbase, hface, fun A c hA d => ?_⟩
  · fin_cases i
    exacts [(hcirc 0 a).1, (hcirc 1 a).1, (hcirc 2 a).1, harc 0 _ a (Or.inl (hP' a).2.2.2.1),
      harc 1 _ a (Or.inl (hP' a).2.2.2.2.1), harc 2 _ a (Or.inl (hP' a).2.2.2.2.2)]
  · fin_cases i
    exacts [iff_of_false (hcirc 0 a).2 (by decide), iff_of_false (hcirc 1 a).2 (by decide),
      iff_of_false (hcirc 2 a).2 (by decide),
      iff_of_true (harc 0 _ a (Or.inr (congrArg Prod.swap (hP' a).2.2.2.1))) (by decide),
      iff_of_true (harc 1 _ a (Or.inr (congrArg Prod.swap (hP' a).2.2.2.2.1))) (by decide),
      iff_of_true (harc 2 _ a (Or.inr (congrArg Prod.swap (hP' a).2.2.2.2.2))) (by decide)]
  -- the spines of two arcs
  have harcs : ∀ j : Fin 3, j ∈ A ↔ (⟨3 + j, by omega⟩ : Fin 6) ≠ c := by
    rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro j <;> fin_cases j <;> simp
  have hcs : ∀ j : Fin 3, (j.castLE (by omega) : Fin 6) ≠ c := by
    rcases hA with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro j <;> fin_cases j <;> simp
  constructor
  · rintro ⟨d', hd', hd''⟩
    obtain ⟨i, hi, a, ha⟩ : ∃ i, i ≠ c ∧ ∃ a, d' = P i a ∨ d' = U.closure.toMap.flip (P i a) := by
      rcases hd'' with ⟨j, a, h⟩ | ⟨j, hj, a, ha, h⟩
      · refine ⟨j.castLE (by omega), hcs j, ?_⟩
        fin_cases j
        · exact ⟨a, Or.inl (Subtype.ext (h.trans (hP' a).1.symm))⟩
        · exact ⟨a.rev, Or.inr (Subtype.ext (h.trans (by
            rw [hswap]; erw [(hP' a.rev).2.1]; rw [Prod.swap_prod_mk, Fin.rev_rev]; rfl)))⟩
        · exact ⟨a.rev, Or.inr (Subtype.ext (h.trans (by
            rw [hswap]; erw [(hP' a.rev).2.2.1]; rw [Prod.swap_prod_mk, Fin.rev_rev]; rfl)))⟩
      · refine ⟨⟨3 + j, by omega⟩, (harcs j).1 hj, ⟨a, ha⟩, Or.inl (Subtype.ext (h.trans ?_))⟩
        fin_cases j
        exacts [((hP' ⟨a, ha⟩).2.2.2.1).symm, ((hP' ⟨a, ha⟩).2.2.2.2.1).symm,
          ((hP' ⟨a, ha⟩).2.2.2.2.2).symm]
    refine ⟨i, hi, a, ?_⟩
    rcases (PreAbstractSimplicialComplex.Dart.edge_eq_iff _ _).1 hd' with h | h
    · exact h ▸ ha
    · have h' : d = U.closure.toMap.flip d' := h
      rcases ha with ha | ha <;> rw [ha] at h'
      exacts [Or.inr h', Or.inl (h'.trans (U.closure.toMap.flip_flip _))]
  · rintro ⟨i, hi, a, ha⟩
    have : (P i a).edge ∈ spineEdges U φ v A := by
      fin_cases i
      · exact ⟨_, rfl, Or.inl ⟨0, a, (hP' a).1⟩⟩
      · exact ⟨_, U.closure.toMap.edge_flip_eq _,
          Or.inl ⟨1, a.rev, congrArg Prod.swap (hP' a).2.1⟩⟩
      · exact ⟨_, U.closure.toMap.edge_flip_eq _,
          Or.inl ⟨2, a.rev, congrArg Prod.swap (hP' a).2.2.1⟩⟩
      · exact ⟨_, rfl, Or.inr ⟨0, (harcs 0).2 hi, a, a.2, (hP' a).2.2.2.1⟩⟩
      · exact ⟨_, rfl, Or.inr ⟨1, (harcs 1).2 hi, a, a.2, (hP' a).2.2.2.2.1⟩⟩
      · exact ⟨_, rfl, Or.inr ⟨2, (harcs 2).2 hi, a, a.2, (hP' a).2.2.2.2.2⟩⟩
    rcases ha with rfl | rfl
    exacts [this, (U.closure.toMap.edge_flip_eq _).symm ▸ this]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The rims of the pants.**  For the six paths of `exists_braidPaths`, a band along the
circles and the arcs `0`, `1`, or `1`, `2`, has the rim of pants along them, with the discs at the
circles of their marked points. -/
theorem IsBraidOrdered.exists_pantsRim :
    ∃ P : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (∀ a, (P 0 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) ∧
        (P 1 a).1 = (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) ∧
        (P 2 a).1 = (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))) ∧
        (P 3 a).1 = (v 0 a, v 0 (a + 1)) ∧ (P 4 a).1 = (v 1 a, v 1 (a + 1)) ∧
        (P 5 a).1 = (v 2 a, v 2 (a + 1))) ∧
      IsBraidTurns U.closure.toMap (spineEdges U φ v Finset.univ) P ∧
      (∀ i a, U.closure.toMap.face (P i a) ∈ range Sum.inl) ∧
      (∀ i a, U.closure.toMap.face (U.closure.toMap.flip (P i a)) ∈ range Sum.inl ↔ 3 ≤ i) ∧
      (∀ x, U.closure.toMap.vert (U.closure.base.1 (Sum.inr x)) =
        U.closure.toMap.vert (P ((e x).castLE (by omega)) 0)) ∧
      (∀ (A : Finset (Fin 3)) (c : Fin 6), A = {0, 1} ∧ c = 5 ∨ A = {1, 2} ∧ c = 3 →
        ∀ d, U.closure.toMap.edge d ∈ spineEdges U φ v A ↔
          ∃ i, i ≠ c ∧ ∃ a, d = P i a ∨ d = U.closure.toMap.flip (P i a)) ∧
      ∀ (A : Finset (Fin 3)) (c : Fin 6) (is : Fin 5 → Fin 6),
        (A = {0, 1} ∧ c = 5 ∧ is = ![4, 3, 1, 2, 0] ∨
          A = {1, 2} ∧ c = 3 ∧ is = ![5, 4, 2, 1, 0]) →
        ∀ {Y : κ → Center C} {Rm ι : Type} {Sh : BandShape C Rm ι}
          {j : Rm → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {σ : ι → κ},
          IsBandIn Sh U.closure.toMap U.closure.orientation U.closure.base (U.closure.colours Y)
            (spineEdges U φ v A) j (fun i => Sum.inr (σ i)) →
          ∃ (pair : Rm → Rm) (root : Rm) (A₁ A₂ CL CR CU : List Rm) (cL cR cU : ι),
            IsPantsRim Sh pair root A₁ A₂ CL CR CU cL cR cU ∧
            [A₁, A₂, CL, CR, CU].map (List.map j) =
              (List.ofFn is).map (fun i => List.ofFn (P i)) ∧
            (∀ b, pair b ≠ b → U.closure.toMap.flip (j b) = j (pair b)) ∧
            (∀ b, pair b = b →
              U.closure.colours Y (U.closure.toMap.face (U.closure.toMap.flip (j b))) ≠ none) ∧
            (∀ b, U.closure.toMap.vert (j b) ≠
              U.closure.toMap.vert (U.closure.toMap.flip (j b))) ∧
            (e (σ cL)).castLE (by omega) = is 2 ∧ (e (σ cR)).castLE (by omega) = is 3 ∧
            (e (σ cU)).castLE (by omega) = is 4 := by
  obtain ⟨P, hP', hT, hY, hY', hbase, hface, hspine⟩ :=
    hord.exists_braidPaths hcut hap hstr hP e hq
  refine ⟨P, hP', hT, hY, hY', hbase, hspine, fun A c is hA {Y Rm ι Sh j σ} hband => ?_⟩
  have hnone : ∀ f, U.closure.colours Y f = none ↔ f ∈ range Sum.inl := fun f => by
    rw [← setOf_colours_eq_none U.closure Y]
    rfl
  obtain ⟨pair, root, A₁, A₂, CL, CR, CU, cL, cR, cU, hR, hpaths, hpair, hpair', hL, hRt, hU⟩ :=
    hT.exists_isPantsRim (c := c) (is := is) (hA.imp And.right And.right)
      (hspine A c (hA.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩)) hband
      (fun i a => (hnone _).2 (hY i a)) (fun i a => (hnone _).trans (hY' i a))
      (fun x y hx hy hxy => by
        rcases hfx : U.closure.toMap.face x with t | i
        · exact absurd ((hnone _).2 ⟨t, hfx.symm⟩) hx
        rcases hfy : U.closure.toMap.face y with t | i'
        · exact absurd ((hnone _).2 ⟨t, hfy.symm⟩) hy
        exact U.closure.disc_vertex_inj x y i i' hfx hfy hxy)
      fun f hf => by
        rcases f with t | x
        · exact absurd ((hnone _).2 ⟨t, rfl⟩) hf
        exact ⟨_, (e x).2, hbase x⟩
  -- a disc beyond a circle is the one at its marked point
  have hcirc : ∀ (d : ι) (i : Fin 6), i.1 < 3 →
      (Sum.inr (σ d) : _ ⊕ κ) = U.closure.toMap.face (U.closure.toMap.flip (P i 0)) →
      (e (σ d)).castLE (by omega) = i := fun d i hi h => by
    have e' := hface (e.symm ⟨i, hi⟩) 0
    rw [e.apply_symm_apply, show (⟨(i : ℕ), hi⟩ : Fin 3).castLE (by omega) = i from rfl] at e'
    rw [Sum.inr_injective (h.trans e'), e.apply_symm_apply]
    rfl
  have his : (is 2).1 < 3 ∧ (is 3).1 < 3 ∧ (is 4).1 < 3 := by
    rcases hA with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  exact ⟨pair, root, A₁, A₂, CL, CR, CU, cL, cR, cU, hR, hpaths, hpair, hpair',
    fun b h => (j b).2.1 h, hcirc cL _ his.1 hL, hcirc cR _ his.2.1 hRt, hcirc cU _ his.2.2 hU⟩

end ShortProofs.TuraevViroExtended

end
