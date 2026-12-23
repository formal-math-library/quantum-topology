/-
Tests for trisection diagrams, their crossings and their data.
-/
import Canon.Lemmas.FurtherTheory.TrisectionCode
import Canon.Lemmas.FurtherTheory.TrisectionDiagram.GeneralPosition
import Canon.Lemmas.FurtherTheory.TrisectionDiagram.Printed
import Canon.Lemmas.FurtherTheory.TrisectionParameters
import Canon.Lemmas.HandleCalculus.DiagramExamples
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingCode
import Canon.Lemmas.HandleCalculus.DiagramWitnesses
import Canon.Lemmas.HandleCalculus.KirbyDiagram.BoundaryModel
import Canon.Lemmas.HandleCalculus.Model.Halves
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.HandleCalculus.OneHandlebody.Model
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.ParallelDiagram
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Parameters
import Canon.Lemmas.HandleCalculus.Trisection.CodeUnique
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Trisection.HeegaardPair
import Canon.Lemmas.Trisection.TorusDiagram
import Canon.Trisection.Diagram

/-!
# Tests for trisection diagrams

* The models: without handles the ball and with one handle `S¹ × B³`.  For every `k` the model is a
  thickening by round discs of a disc with `k` disjoint round holes; it is a manifold with boundary,
  with free fundamental group of rank `k`; its boundary is connected and is the double of the
  handlebody of genus `k`, hence a connected sum of `k` copies of `S¹ × S²`.
* Crossings: the sign on the torus, its change under exchange of the curves and reversal of the
  surface, and curves that are apart.
* The source's definition: the diagrams with one number for the three pairs are those of the
  printed definition, any two systems in either order forming a Heegaard diagram of the same
  connected sum.
* Examples of diagrams: the geodesics of slopes `0`, `∞`, `1` on the torus with the numbers
  `(0, 0, 0)`, three parallel circles with `(1, 1, 1)`, an unbalanced one with `(0, 1, 0)`, each
  with these numbers only; the sphere without curves; one of genus three.
* Non-examples: a curve that stops, the sphere with another number.
* Laws of diagrams: the surface is closed and connected of the genus of the diagram, a system does
  not separate it, no number exceeds the genus; diffeomorphisms, cyclic change of the colours and
  change of base points give diagrams.
* General position: every diagram is isotopic to one in general position.  Three concurrent curves,
  curves that touch and three equal curves are diagrams that are not, and the last have no datum.
* Data: every diagram has one, which is unique up to the numbering; its signs and its order on the
  torus; the change of the signs under reversal of the surface.
-/

namespace Trisection.DiagramSanity

open Set Module Metric HandleCalculus.Stabilising
open FurtherTheory.TrisectionDiagram (IsPrinted)
open scoped Manifold ContDiff Real

noncomputable section

/-- Value. Without handles the model is the closed unit ball, whose boundary is the 3-sphere. -/
theorem model_zero :
    model 0 = closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
      frontier (model 0) = sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨TorusDiagram.model_zero, TorusDiagram.frontier_model_zero⟩

/-- Value. With one handle the model is the thickening of the annulus with radii `1/3` and `1`:
its hole is missing and the middle of the annulus is in it. -/
theorem mem_model_one (x y z w : ℝ) :
    (!₂[x, y, z, w] ∈ model 1 ↔
      z ^ 2 + w ^ 2 ≤ (1 - x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2 - 1 / 9)) ∧
      !₂[2 / 3, 0, 0, 0] ∈ model 1 ∧ !₂[0, 0, 0, 0] ∉ model 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [model] <;> norm_num

/-- Law. Every model is compact, and lies over the unit disc of the first two coordinates. -/
theorem isCompact_model (k : ℕ) :
    IsCompact (model k) ∧ ∀ q ∈ model k, q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
  have hd : ∀ q ∈ model k, q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
    intro q hq
    by_contra hc
    have hc' := not_le.1 hc
    have hpos : ∀ i : Fin k,
        0 < (q 0 - (-1 + (2 * (i : ℝ) + 1) / k)) ^ 2 + q 1 ^ 2 - (1 / (3 * (k : ℝ))) ^ 2 := by
      intro i
      have hk : (0 : ℝ) < k := by exact_mod_cast i.pos
      have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
      have hr : 0 < 1 / (3 * (k : ℝ)) := by positivity
      have hr1 : 1 / (3 * (k : ℝ)) < 1 / k := by
        apply one_div_lt_one_div_of_lt hk
        linarith
      have h1 : -1 + 1 / (k : ℝ) ≤ -1 + (2 * (i : ℝ) + 1) / k := by
        gcongr
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      have h2 : -1 + (2 * (i : ℝ) + 1) / k ≤ 1 - 1 / k := by
        rw [le_sub_iff_add_le, add_assoc, ← add_div, neg_add_le_iff_le_add, div_le_iff₀ hk]
        linarith
      generalize -1 + (2 * (i : ℝ) + 1) / k = c at h1 h2 ⊢
      generalize 1 / (3 * (k : ℝ)) = r at hr hr1 ⊢
      generalize 1 / (k : ℝ) = s at hr1 h1 h2
      by_contra hcon
      have h3 := not_lt.1 hcon
      have hab : |q 0 - c| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 1)]) hr.le
      have h4 := abs_le.1 hab
      rcases le_or_gt 0 c with h | h
      · nlinarith [mul_nonneg h (sub_nonneg.2 h4.2)]
      · nlinarith [mul_nonneg (neg_nonneg.2 h.le) (sub_nonneg.2 h4.1)]
    have hp : 0 < ∏ i : Fin k,
        ((q 0 - (-1 + (2 * (i : ℝ) + 1) / k)) ^ 2 + q 1 ^ 2 - (1 / (3 * (k : ℝ))) ^ 2) :=
      Finset.prod_pos fun i _ => hpos i
    have h := hq.out
    nlinarith [sq_nonneg (q 2), sq_nonneg (q 3), hp]
  refine ⟨?_, hd⟩
  refine isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) (by fun_prop)) ?_
  have hcont : Continuous fun p : ℝ × ℝ => (1 - p.1 ^ 2 - p.2 ^ 2) * ∏ i : Fin k,
      ((p.1 - (-1 + (2 * (i : ℝ) + 1) / k)) ^ 2 + p.2 ^ 2 - (1 / (3 * (k : ℝ))) ^ 2) := by
    fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).bddAbove_image hcont.continuousOn
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) (r := √(1 + M))).subset
    fun q hq => ?_
  have h := hd q hq
  have hq0 : q 0 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [sq_nonneg (q 1)], by nlinarith [sq_nonneg (q 1)]⟩
  have hq1 : q 1 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [sq_nonneg (q 0)], by nlinarith [sq_nonneg (q 0)]⟩
  have h2 := hM (mem_image_of_mem _ (show ((q 0, q 1) : ℝ × ℝ) ∈ _ from ⟨hq0, hq1⟩))
  have h3 := hq.out
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  dsimp only at h2
  linarith

open Surface.StandardModel in
/-- Value. For every `k` the slice `z = w = 0` of the model is the closed unit disc without `k`
open discs of one radius on the axis, whose closures are disjoint and inside the open disc. -/
theorem model_slice (k : ℕ) : ∃ (c : Fin k → ℝ) (r : ℝ),
    (∀ i, 0 < r ∧ |c i| + r < 1) ∧ (Pairwise fun i j => 2 * r < |c i - c j|) ∧
      ∀ x y : ℝ, !₂[x, y, 0, 0] ∈ model k ↔
        x ^ 2 + y ^ 2 ≤ 1 ∧ ∀ i, r ^ 2 ≤ (x - c i) ^ 2 + y ^ 2 := by
  refine ⟨fun i => -1 + (2 * (i : ℝ) + 1) / k, 1 / (3 * (k : ℝ)),
    fun i => ⟨radius_pos i, ?_⟩, fun i j hij => ?_, fun x y => ?_⟩
  · have := neg_one_lt_centre_sub_radius i
    have := centre_add_radius_lt_one i
    rcases abs_cases (-1 + (2 * (i : ℝ) + 1) / k) with h | h <;> linarith [h.1]
  · linarith [three_radius_lt_abs_centre_sub hij, radius_pos i]
  · have h : !₂[x, y, 0, 0] ∈ model k ↔ 0 ≤ profile k x y := by simp [model, profile]
    rw [h, profile_nonneg_iff]
    simp only [hole, sub_nonneg]
    exact ⟨fun h => ⟨by linarith [h.1], h.2⟩, fun h => ⟨by linarith [h.1], h.2⟩⟩

/-- Law. The model is a thickening by round discs: with a point it contains every point over the
same point of the plane that is no farther from that plane. -/
theorem mem_model_of_le {k : ℕ} {p q : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ model k)
    (h0 : q 0 = p 0) (h1 : q 1 = p 1) (h : q 2 ^ 2 + q 3 ^ 2 ≤ p 2 ^ 2 + p 3 ^ 2) :
    q ∈ model k := by
  simp only [model, mem_ofPred_eq, h0, h1]
  exact h.trans hp

/-- Law. For every `k` the model is a sublevel set at a regular value, its boundary the level, so
it has nonempty interior and is a smooth manifold with boundary, smoothly embedded in `ℝ⁴`. -/
theorem model_smooth (k : ℕ) :
    (∃ f : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ ∞ f ∧ model k = {q | f q ≤ 0} ∧
      frontier (model k) = {q | f q = 0} ∧ ∀ q ∈ frontier (model k), fderiv ℝ f q ≠ 0) ∧
    (interior (model k)).Nonempty ∧
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 4) (model k)) (_ : IsManifold (𝓡∂ 4) ∞ (model k)),
      Manifold.IsSmoothEmbedding (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (Subtype.val : model k → EuclideanSpace ℝ (Fin 4)) :=
  ⟨⟨HandleCalculus.Model.height k, HandleCalculus.Model.contDiff_height k,
      HandleCalculus.Model.model_eq k, HandleCalculus.Model.frontier_model k, fun q hq =>
        HandleCalculus.Model.fderiv_height_ne_zero
          ((Set.ext_iff.1 (HandleCalculus.Model.frontier_model k) q).1 hq)⟩,
    HandleCalculus.Model.interior_model_nonempty k, HandleCalculus.OneHandlebody.chartedSpace k,
    HandleCalculus.OneHandlebody.isManifold k, HandleCalculus.OneHandlebody.isSmoothEmbedding_val k⟩

/-- Value. The model is path connected with free fundamental group of rank `k`, and no other. -/
theorem fundamentalGroup_model (k : ℕ) :
    IsPathConnected (model k) ∧ ∀ (x : model k) (l : ℕ),
      Nonempty (FundamentalGroup (model k) x ≃* FreeGroup (Fin l)) ↔ l = k := by
  refine ⟨HandleCalculus.Model.isPathConnected_model k, fun x l => ⟨fun ⟨e⟩ => ?_, ?_⟩⟩
  · obtain ⟨ψ⟩ := HandleCalculus.OneHandlebody.nonempty_mulEquiv_freeGroup k x
    exact HandleCalculus.OneHandlebody.rank_unique (e.symm.trans ψ)
  · rintro rfl
    exact HandleCalculus.OneHandlebody.nonempty_mulEquiv_freeGroup l x

/-- Value. With one handle the model is `S¹ × B³` and its boundary is `S¹ × S²`. -/
theorem model_one_products :
    Nonempty ((Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ model 1) ∧
      Nonempty ((Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ frontier (model 1)) :=
  ⟨HandleCalculus.OneHandlebody.nonempty_homeomorph_model_one,
    HandleCalculus.OneHandlebody.nonempty_homeomorph_frontier_model_one⟩

/-- Value. The boundary of the model is connected and is the double of the handlebody of genus
`k`, which is the connected sum of `k` copies of `S¹ × S²`: two handlebodies that a reflection
exchanges, fixing their common surface. With a handle its fundamental group is infinite. -/
theorem frontier_model_double (k : ℕ) :
    IsPathConnected (frontier (model k)) ∧
    (∃ (H₁ H₂ : Set (frontier (model k))) (σ : frontier (model k) ≃ₜ frontier (model k)),
      Manifold3.IsHeegaardSplitting k H₁ H₂ ∧ σ '' H₁ = H₂ ∧ ∀ x ∈ H₁ ∩ H₂, σ x = x) ∧
    (0 < k → ∃ x : frontier (model k), Infinite (FundamentalGroup (frontier (model k)) x)) := by
  refine ⟨HandleCalculus.Model.isPathConnected_frontier k, ?_,
    HandleCalculus.Model.infinite_fundamentalGroup_frontier⟩
  obtain ⟨hs, hi⟩ := HandleCalculus.Model.isHeegaardSplitting_halves k
  let r : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun q => !₂[q 0, q 1, q 2, -q 3]
  have hr : ∀ q ∈ frontier (model k), r q ∈ frontier (model k) := fun q hq => by
    rw [HandleCalculus.Model.frontier_model] at hq ⊢
    simpa [r, HandleCalculus.Model.height] using hq
  have hrr : ∀ q, r (r q) = q := fun q => by
    ext i
    fin_cases i <;> simp [r]
  let σ : frontier (model k) ≃ₜ frontier (model k) :=
    { toFun := fun x => ⟨r x.1, hr x.1 x.2⟩
      invFun := fun x => ⟨r x.1, hr x.1 x.2⟩
      left_inv := fun x => Subtype.ext (hrr x.1)
      right_inv := fun x => Subtype.ext (hrr x.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨_, _, σ, hs, ?_, fun x hx => ?_⟩
  · rw [Homeomorph.image_eq_preimage_symm]
    ext x
    simp [σ, r, HandleCalculus.Model.half]
  · have h3 : (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
      rw [hi] at hx
      exact hx
    refine Subtype.ext ?_
    show r x.1 = x.1
    ext i
    fin_cases i <;> simp [r, h3]

section Crossing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Law. Exchanging the two curves, or reversing the surface, changes the sign of a crossing, and
the sign is unique. -/
theorem isCrossing_laws (o : Manifold.Orientation (𝓡 2) S) (a b : Circle → S) (s t : ℝ) (ε : ℤˣ) :
    (IsCrossing o a b s t ε ↔ IsCrossing o b a t s (-ε)) ∧
      (IsCrossing o a b s t ε ↔ IsCrossing (-o) a b s t (-ε)) ∧
      (IsCrossing o a b s t ε → ¬ IsCrossing o a b s t (-ε)) := by
  have hswap : ∀ (e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2))) (v w : EuclideanSpace ℝ (Fin 2)),
      e.det (fun i => ![w, v] (finCongr finrank_euclideanSpace_fin i)) =
        -e.det fun i => ![v, w] (finCongr finrank_euclideanSpace_fin i) := by
    intro e v w
    let σ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rw [← e.det.map_swap (fun i => ![v, w] (finCongr finrank_euclideanSpace_fin i)) hne]
    congr 1
    funext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    fin_cases j <;> simp [σ]
  have h1 : ∀ (a b : Circle → S) (s t : ℝ) (ε : ℤˣ), IsCrossing o a b s t ε →
      IsCrossing o b a t s (-ε) := by
    rintro a b s t ε ⟨h, hd⟩
    refine ⟨h.symm, fun e he => ?_⟩
    rw [← h] at he
    have := hd e he
    rw [hswap e (velocity a s) (velocity b t)]
    simpa using this
  have h2 : ∀ (o : Manifold.Orientation (𝓡 2) S) (ε : ℤˣ), IsCrossing o a b s t ε →
      IsCrossing (-o) a b s t (-ε) := by
    rintro o ε ⟨h, hd⟩
    refine ⟨h, fun e he => ?_⟩
    have he' : (-o).toFun (a (Circle.exp s)) = -o.toFun (a (Circle.exp s)) := rfl
    rw [he'] at he
    let f : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      e.unitsSMul (Function.update 1 ((finCongr finrank_euclideanSpace_fin).symm 0) (-1))
    have hdet : e.det f = -1 := by
      rw [Basis.det_unitsSMul_self,
        Finset.prod_eq_single ((finCongr finrank_euclideanSpace_fin).symm 0)]
      · simp
      · intro x _ hx
        rw [Function.update_of_ne hx]
        simp
      · simp
    have hf : f.orientation = o.toFun (a (Circle.exp s)) := by
      rcases f.orientation_eq_or_eq_neg (o.toFun (a (Circle.exp s))) with h' | h'
      · exact h'.symm
      · have hef : e.orientation = f.orientation :=
          he.trans ((congrArg Neg.neg h').trans (neg_neg f.orientation))
        have := (e.orientation_eq_iff_det_pos f).1 hef
        linarith
    have := hd f hf
    rw [e.det.eq_smul_basis_det f]
    change 0 < ((-ε : ℤˣ) : ℤ) * (e.det f * f.det _)
    rw [hdet]
    simpa using this
  refine ⟨⟨h1 a b s t ε, fun h => by simpa using h1 b a t s (-ε) h⟩,
    ⟨h2 o ε, fun h => by
      have h' := h2 (-o) (-ε) h
      have hoo : -(-o) = o := by
        rcases o with ⟨f, hf⟩
        change Manifold.Orientation.neg (Manifold.Orientation.neg _) = _
        simp only [Manifold.Orientation.neg, Manifold.Orientation.mk.injEq]
        funext x
        exact neg_neg (f x)
      simpa [hoo] using h'⟩, ?_⟩
  rintro ⟨-, hd⟩ ⟨-, hd'⟩
  obtain ⟨e, he⟩ : ∃ e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)), e.orientation = o.toFun (a (Circle.exp s)) := by
    let f := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm
    rcases f.orientation_eq_or_eq_neg (o.toFun (a (Circle.exp s))) with h | h
    · exact ⟨f, h.symm⟩
    · let i := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm 0
      let e := f.unitsSMul (Function.update 1 i (-1))
      refine ⟨e, ?_⟩
      rcases e.orientation_eq_or_eq_neg (o.toFun (a (Circle.exp s))) with h' | h'
      · exact h'.symm
      · have hef : e.orientation = f.orientation := neg_injective (h'.symm.trans h)
        have hp := (f.orientation_eq_iff_det_pos e).1 hef.symm
        rw [Basis.det_unitsSMul_self, Finset.prod_eq_single i] at hp
        · simp at hp
          linarith
        · intro x _ hx
          simp [Function.update_of_ne hx]
        · simp
  have p := hd e he
  have p' := hd' e he
  simp only [Units.val_neg, Int.cast_neg, neg_mul, neg_pos] at p'
  linarith

end Crossing

/-- Value. The curves of slope `0` and `∞` on the torus cross at the origin with sign `1` and not
`-1`, and the velocity of the first is the first unit vector over `2π`. -/
theorem isCrossing_torus :
    IsCrossing (Manifold.FlatTorus.orientation 2) (TorusDiagram.curves 0 0)
        (TorusDiagram.curves 1 0) 0 0 1 ∧
      ¬ IsCrossing (Manifold.FlatTorus.orientation 2) (TorusDiagram.curves 0 0)
        (TorusDiagram.curves 1 0) 0 0 (-1) ∧
      velocity (TorusDiagram.curves 0 0) 0 = (2 * π)⁻¹ • !₂[(1 : ℝ), 0] := by
  have h : IsCrossing (Manifold.FlatTorus.orientation 2) (TorusDiagram.curves 0 0)
      (TorusDiagram.curves 1 0) 0 0 1 :=
    TorusDiagram.isCrossing_curves
      ((TorusCurves.curves_eq_iff _ _ _ _ _ _).1.2 ⟨Circle.exp_zero, Circle.exp_zero⟩)
      (by simp [TorusCurves.dir])
  exact ⟨h, (isCrossing_laws _ _ _ _ _ _).2.2 h,
    (TorusDiagram.velocity_curves 0 0 0).trans (by simp [TorusCurves.dir])⟩

/-! ### Diagrams

A diagram is given by its surface, its genus, its numbers and its curves. -/

/-- The surface of a diagram, its genus, its numbers and its curves. -/
def data (T : OrientedDiagram) : Σ (S : Manifold.OrientedManifold.{0} (𝓡 2)) (g : ℕ),
    (Fin 3 → ℕ) × (Fin 3 → Fin g → Circle → S.carrier) :=
  ⟨T.surface, T.genus, T.k, T.curve⟩

/-- The curves `γ` on the surface `S` are those of an oriented trisection diagram whose three pairs
have the numbers `k`. -/
def IsDiagram (S : Manifold.OrientedManifold.{0} (𝓡 2)) {g : ℕ} (k : Fin 3 → ℕ)
    (γ : Fin 3 → Fin g → Circle → S.carrier) : Prop :=
  ∃ T : OrientedDiagram, data T = ⟨S, g, k, γ⟩

/-- They are those of a diagram in general position. -/
def IsGeneric (S : Manifold.OrientedManifold.{0} (𝓡 2)) {g : ℕ} (k : Fin 3 → ℕ)
    (γ : Fin 3 → Fin g → Circle → S.carrier) : Prop :=
  ∃ T : Diagram, data T.toOrientedDiagram = ⟨S, g, k, γ⟩

/-- The torus with the orientation of the plane. -/
def torus : Manifold.OrientedManifold.{0} (𝓡 2) where
  carrier := Manifold.FlatTorus 2
  orientation := Manifold.FlatTorus.orientation 2

/-- The round sphere. -/
def roundSphere : Manifold.OrientedManifold.{0} (𝓡 2) where
  carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2

section Diagrams

variable {S : Manifold.OrientedManifold.{0} (𝓡 2)} {g : ℕ} {k : Fin 3 → ℕ}
  {γ : Fin 3 → Fin g → Circle → S.carrier}

/-- Law. It is enough that the curves are smoothly embedded and that the three pairs are Heegaard
diagrams: then the surface is closed of the genus `g`, and the curves of one system are disjoint
and do not separate. -/
theorem isDiagram_iff : IsDiagram S k γ ↔
    (∀ c i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (γ c i)) ∧
      ∀ c, IsDiagramOfSums g (k c) (γ c) (γ (c + 1)) := by
  refine ⟨?_, fun h => ⟨.ofCurves S h.1 h.2, rfl⟩⟩
  rintro ⟨T, h⟩
  cases T
  cases h
  exact ⟨by assumption, by assumption⟩

/-- Law. General position asks nothing more of the surface. -/
theorem isGeneric_iff : IsGeneric S k γ ↔ AreDiagramCurves g k γ := by
  refine ⟨?_, fun h => ⟨.ofCurves S h, rfl⟩⟩
  rintro ⟨T, h⟩
  rcases T with ⟨⟨_⟩⟩
  cases h
  exact ⟨by assumption, by assumption, by assumption, by assumption⟩

/-- Law. A diagram in general position is a diagram. -/
theorem IsGeneric.isDiagram : IsGeneric S k γ → IsDiagram S k γ := fun ⟨_, h⟩ => ⟨_, h⟩

end Diagrams

/-- The geodesics of the slopes `0`, `∞`, `1` on the torus, as a diagram in general position. -/
def slopes : Diagram where
  surface := torus
  genus := 1
  isOfType := isOfType_of_pair (TorusDiagram.areDiagramCurves_curves.heegaard 0)
  k _ := 0
  curve := TorusDiagram.curves
  isSmoothEmbedding := TorusDiagram.areDiagramCurves_curves.isSmoothEmbedding
  nonseparating c :=
    isConnected_compl_range_of_pair (TorusDiagram.areDiagramCurves_curves.heegaard c)
  disjoint c := pairwise_disjoint_of_pair (TorusDiagram.areDiagramCurves_curves.heegaard c)
  isTrisectionDiagram := TorusDiagram.areDiagramCurves_curves.heegaard
  transverse := TorusDiagram.areDiagramCurves_curves.transverse
  noTriple := TorusDiagram.areDiagramCurves_curves.noTriple

/-- Example. The geodesics of the slopes `0`, `∞`, `1` on the torus are a diagram in general
position with the numbers zero. -/
theorem isGeneric_torus : IsGeneric torus (fun _ => 0) TorusDiagram.curves :=
  ⟨slopes, rfl⟩

/-- Example. A diagram with the numbers `(0, 1, 0)`, its first two curves being the coordinate
circles of the torus. -/
theorem exists_isDiagram_parallel : ∃ γ : Fin 3 → Fin 1 → Circle → Manifold.FlatTorus 2,
    IsDiagram torus (Pi.single 1 1) γ ∧
      ∀ u, TorusCurves.coord (γ 0 0 u) = (u, 1) ∧ TorusCurves.coord (γ 1 0 u) = (1, u) :=
  ⟨diagramCurve, ⟨diagram.toOrientedDiagram, rfl⟩, coord_diagram_curve⟩

/-- Law. Without curves all numbers are zero. -/
theorem k_eq_zero_of_genus_eq_zero (T : OrientedDiagram) (h : T.genus = 0) : T.k = fun _ => 0 := by
  obtain ⟨S, g, _, k, γ, _, _, _, hp⟩ := T
  subst h
  exact funext fun c => HandleCalculus.DiagramWitnesses.k_eq_zero (hp c)

/-- Example and non-examples. The sphere without curves is a diagram exactly for the numbers
zero. -/
theorem sphere_iff (k : Fin 3 → ℕ) :
    IsDiagram roundSphere k SphereDiagram.curves ↔ k = fun _ => 0 := by
  constructor
  · rintro ⟨T, h⟩
    cases T
    cases h
    exact k_eq_zero_of_genus_eq_zero _ rfl
  · rintro rfl
    exact ⟨SphereDiagram.diagram.toOrientedDiagram, rfl⟩

/-- Law. The surface of a diagram is compact, connected and the boundary of the handlebody of the
genus of the diagram. -/
theorem surface_closed (T : OrientedDiagram) :
    CompactSpace T.surface.carrier ∧ ConnectedSpace T.surface.carrier ∧
      Nonempty (T.surface.carrier ≃ₜ frontier (Manifold3.handlebody T.genus)) := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := T.isTrisectionDiagram 0
  obtain ⟨e⟩ := hd.isHeegaardSplitting.nonempty_homeomorph_inter
  let f : T.surface.carrier ≃ₜ frontier (Manifold3.handlebody T.genus) :=
    hj.toHomeomorph.trans ((Homeomorph.setCongr hr).trans e)
  have : CompactSpace (frontier (Manifold3.handlebody T.genus)) :=
    isCompact_iff_compactSpace.1 ((Manifold3.isCompact_handlebody _).of_isClosed_subset
      isClosed_frontier (Manifold3.isClosed_handlebody _).frontier_subset)
  have : ConnectedSpace (frontier (Manifold3.handlebody T.genus)) :=
    isConnected_iff_connectedSpace.1 (Manifold3.isConnected_frontier_handlebody _)
  exact ⟨f.symm.compactSpace, f.symm.surjective.connectedSpace f.symm.continuous, ⟨f⟩⟩

/-- Law. The complement of all curves of one system is connected, which says that the curves are
linearly independent in homology. -/
theorem isConnected_compl_system (T : OrientedDiagram) (c : Fin 3) :
    IsConnected (univ \ ⋃ i, range (T.curve c i)) := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := T.isTrisectionDiagram c
  have h := hd.lower_connected
  rw [← hr] at h
  have he : range j \ ⋃ i, range (j ∘ T.curve c i) = j '' (univ \ ⋃ i, range (T.curve c i)) := by
    simp only [range_comp, ← image_iUnion]
    rw [image_sdiff hj.injective, image_univ]
  rw [he] at h
  exact ⟨h.nonempty.of_image, hj.isInducing.isPreconnected_image.1 h.isPreconnected⟩

/-- Law. No number exceeds the genus. -/
theorem k_le_genus (T : OrientedDiagram) (c : Fin 3) : T.k c ≤ T.genus :=
  FurtherTheory.k_le_genus (T.isTrisectionDiagram c)

/-- Non-example. Two systems of a diagram in general position have no curve in common. -/
theorem curve_ne_curve (T : Diagram) {c c' : Fin 3} (hc : c ≠ c') (i j : Fin T.genus) :
    T.curve c i ≠ T.curve c' j := fun h => by
  have h1 := T.transverse c c' hc i j 0 0 (by rw [h])
  rw [h] at h1
  exact absurd (h1.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Example. The geodesics of the slopes `0`, `∞`, `1` through one point of the torus are a diagram,
each two of them being a diagram of the 3-sphere. -/
theorem isDiagram_concurrent :
    IsDiagram torus (fun _ => 0) (TorusCurves.curves TorusCurves.Shear.id 0) := by
  refine isDiagram_iff.2 ⟨fun c i => TorusCurves.isSmoothEmbedding_curves _ _ c i fun t => ?_,
    fun c => ?_⟩
  · rw [TorusCurves.vel_id]
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    fin_cases c <;> simp [TorusCurves.dir, Real.pi_ne_zero] at h0 h1
  · exact isDiagramOfSums_of_eq TorusDiagram.frontier_model_zero (TorusCurves.exists_heegaard _ 0 c)

/-- Non-example. That diagram is not in general position. -/
theorem not_isGeneric_concurrent :
    ¬ IsGeneric torus (fun _ => 0) (TorusCurves.curves TorusCurves.Shear.id 0) := fun h => by
  refine disjoint_left.1 ((isGeneric_iff.1 h).noTriple 0 0 0) ⟨⟨1, rfl⟩, 1, ?_⟩ ⟨1, ?_⟩
  · exact ((TorusCurves.curves_eq_iff _ _ _ _ _ _).1.2 ⟨rfl, rfl⟩).symm
  · exact (TorusCurves.curves_eq_iff _ _ _ _ _ _).2.2.2 ⟨by simp, by simp⟩

/-- Example. Three curves of which two touch are a diagram, each two of them being the diagram of
the 3-sphere up to homeomorphism. -/
theorem isDiagram_tangent :
    IsDiagram torus (fun _ => 0) (TorusCurves.curves TorusCurves.tangent π) := by
  refine isDiagram_iff.2 ⟨fun c i => TorusCurves.isSmoothEmbedding_curves _ _ c i fun t ht => ?_,
    fun c => ?_⟩
  · have hd : ∀ x, deriv (fun t : ℝ => t - Real.sin t) x = 1 - Real.cos x := fun x =>
      ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).deriv
    have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) ht
    have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
    simp only [TorusCurves.vel, TorusCurves.tangent, hd, Real.deriv_sin] at e0 e1
    fin_cases c <;>
      · simp [TorusCurves.dir, TorusCurves.angles, Real.pi_ne_zero] at e0 e1
        try linarith
  · exact isDiagramOfSums_of_eq TorusDiagram.frontier_model_zero (TorusCurves.exists_heegaard _ π c)

/-- Non-example. That diagram is not in general position. -/
theorem not_isGeneric_tangent :
    ¬ IsGeneric torus (fun _ => 0) (TorusCurves.curves TorusCurves.tangent π) := fun h => by
  have h1 : LinearIndependent ℝ ![velocity (TorusCurves.curves TorusCurves.tangent π 0 0) 0,
      velocity (TorusCurves.curves TorusCurves.tangent π 1 0) 0] :=
    (isGeneric_iff.1 h).transverse 0 1 (by decide) 0 0 0 0
      ((TorusCurves.curves_eq_iff _ _ _ _ _ _).1.2 ⟨Circle.exp_zero, Circle.exp_zero⟩)
  rw [show velocity (TorusCurves.curves TorusCurves.tangent π 1 0) 0 =
    velocity (TorusCurves.curves TorusCurves.tangent π 0 0) 0 from ?_] at h1
  · exact absurd (h1.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
  · refine (TorusCurves.mfderiv_curves _ _ 1 0 0).trans
      (Eq.trans ?_ (TorusCurves.mfderiv_curves _ _ 0 0 0).symm)
    simp [TorusCurves.vel, TorusCurves.dir, TorusCurves.angles, TorusCurves.tangent,
      Real.deriv_sin]
    rfl

/-- Non-example. A curve that stops is not smoothly embedded, so there is no diagram. -/
theorem not_isDiagram_stall :
    ¬ IsDiagram torus (fun _ => 0) (TorusCurves.curves TorusCurves.stall π) := fun h => by
  have hc : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (TorusCurves.curves TorusCurves.stall π 1 0) :=
    (isDiagram_iff.1 h).1 1 0
  have hi := hc.isImmersion.injective_mfderiv (by simp) (Circle.exp (π / 2))
  have hd := (hc.contMDiff.mdifferentiable (by simp)) (Circle.exp (π / 2))
  have h0 := TorusCurves.mfderiv_curves TorusCurves.stall π 1 0 (π / 2)
  rw [show TorusCurves.vel TorusCurves.stall π 1 (π / 2) = 0 by
      simp [TorusCurves.vel, TorusCurves.dir, TorusCurves.angles, TorusCurves.stall],
    show (fun θ : ℝ => TorusCurves.curves TorusCurves.stall π 1 0 (Circle.exp θ)) =
      TorusCurves.curves TorusCurves.stall π 1 0 ∘ Circle.exp from rfl,
    mfderiv_comp _ hd (Manifold.mdifferentiableAt_circleExp _)] at h0
  exact Manifold.circleExpVelocity_ne_zero (π / 2) (hi (h0.trans (map_zero _).symm))

/-- Give-back. The diagrams with one number `n` for the three pairs are those of the source's
definition, `IsPrinted`: embedded curves, none separating, disjoint within a set, any two of the
sets in either order a Heegaard diagram of the sum of `n` copies. -/
theorem isDiagram_const_iff {S : Manifold.OrientedManifold.{0} (𝓡 2)} {g n : ℕ}
    {γ : Fin 3 → Fin g → Circle → S.carrier} :
    IsDiagram S (fun _ => n) γ ↔ IsPrinted g n γ := by
  refine ⟨?_, fun h => ⟨h.orientedDiagram S, rfl⟩⟩
  rintro ⟨T, h⟩
  cases T
  cases h
  exact FurtherTheory.TrisectionDiagram.isPrinted _ fun _ => rfl

/-- Law. General position loses nothing: a diagram is isotopic, each system by itself, to one in
general position with the same numbers. -/
theorem exists_isotopy_isGeneric (T : OrientedDiagram) :
    ∃ Φ : Fin 3 → ℝ → (T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T.surface.carrier),
      (∀ c, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × T.surface.carrier => Φ c p.1 p.2) ∧
        (∀ c x, Φ c 0 x = x) ∧ IsGeneric T.surface T.k fun c i => Φ c 1 ∘ T.curve c i := by
  obtain ⟨Φ, h1, h2, h3⟩ := FurtherTheory.TrisectionDiagram.exists_isotopy_areDiagramCurves T
  exact ⟨Φ, h1, h2, isGeneric_iff.2 h3⟩

/-- Value. The slopes `0`, `∞`, `1` are a diagram for the numbers zero and for no others. -/
theorem torus_iff (k : Fin 3 → ℕ) : IsDiagram torus k TorusDiagram.curves ↔ k = fun _ => 0 := by
  refine ⟨fun h => funext fun c => ?_, fun h => h ▸ isGeneric_torus.isDiagram⟩
  have hp := (isDiagram_iff.1 h).2
  have hu := TorusCurves.continuous_unsheared TorusCurves.Shear.id
  have hb := TorusCurves.unsheared_bijective TorusCurves.Shear.id
  have e := TorusCurves.unsheared_curves TorusCurves.Shear.id π (0 : Fin 1)
  fin_cases c
  · exact k_eq_zero_of_crossing (hp 0) hu hb (a := 1) (b := 1) (fun u => (e u).1)
      fun u => (e u).2.1
  · refine k_eq_zero_of_crossing (hp 1)
      (f := fun q => ((TorusCurves.unsheared TorusCurves.Shear.id q).2 /
        (TorusCurves.unsheared TorusCurves.Shear.id q).1,
        (TorusCurves.unsheared TorusCurves.Shear.id q).1))
      ((hu.snd.div' hu.fst).prodMk hu.fst)
      (Function.Bijective.comp (g := fun p : Circle × Circle => (p.2 / p.1, p.1))
        ⟨fun p p' he => ?_, fun p => ⟨(p.2, p.1 * p.2), by simp⟩⟩ hb)
      (a := 1) (b := Circle.exp π) (fun u => ?_) fun u => ?_
    · simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      rw [e2] at e1
      exact Prod.ext e2 (div_left_injective e1)
    · simp [(e u).2.1]
    · simp [(e u).2.2]
  · refine k_eq_zero_of_crossing (hp 2)
      (f := fun q => ((Circle.exp π)⁻¹ * (TorusCurves.unsheared TorusCurves.Shear.id q).2,
        (TorusCurves.unsheared TorusCurves.Shear.id q).1 /
          (TorusCurves.unsheared TorusCurves.Shear.id q).2))
      ((continuous_const.mul hu.snd).prodMk (hu.fst.div' hu.snd))
      (Function.Bijective.comp
        (g := fun p : Circle × Circle => ((Circle.exp π)⁻¹ * p.2, p.1 / p.2))
        ⟨fun p p' he => ?_, fun p => ⟨(p.2 * (Circle.exp π * p.1), Circle.exp π * p.1),
          by simp⟩⟩ hb)
      (a := (Circle.exp π)⁻¹) (b := (Circle.exp π)⁻¹) (fun u => ?_) fun u => ?_
    · simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      have e3 := mul_left_cancel e1
      rw [e3] at e2
      exact Prod.ext (div_left_injective e2) e3
    · simp [(e u).2.2, div_mul_cancel_right]
    · simp [show (2 : Fin 3) + 1 = 0 from rfl, (e u).1]

/-- Example. Three parallel circles are a diagram with the numbers `(1, 1, 1)`, that of
`S¹ × S³`, and with no others. -/
theorem parallel_iff (k : Fin 3 → ℕ) : IsDiagram torus k parallelCurve ↔ k = fun _ => 1 :=
  ⟨fun h => funext fun c => FurtherTheory.k_eq_one_of_parallel ((isDiagram_iff.1 h).2 c)
      TorusCurves.continuous_coord TorusCurves.coord_bijective (coord_parallelCurve c 0)
      (coord_parallelCurve (c + 1) 0),
    fun h => h ▸ ⟨parallelDiagram.toOrientedDiagram, rfl⟩⟩

/-- Value. A diagram of genus one with two parallel curves has the numbers `(0, 1, 0)` and no
others; so it is no diagram with one number for all pairs. -/
theorem unbalanced_iff (k : Fin 3 → ℕ) :
    (IsDiagram torus k diagramCurve ↔ k = Pi.single 1 1) ∧
      ∀ n, ¬ IsDiagram torus (fun _ => n) diagramCurve := by
  have key : ∀ k : Fin 3 → ℕ, IsDiagram torus k diagramCurve → k = Pi.single 1 1 := by
    intro k h
    have hp := (isDiagram_iff.1 h).2
    funext c
    fin_cases c
    · refine k_eq_zero_of_crossing (hp 0) TorusCurves.continuous_coord
        TorusCurves.coord_bijective (a := 1) (b := 1) (fun u => ?_) fun u => ?_ <;>
        (obtain ⟨t, rfl⟩ := Circle.exp_surjective u
         simp [coord_diagramCurve, diagramAngles])
    · refine FurtherTheory.k_eq_one_of_parallel (hp 1) TorusCurves.continuous_coord
        TorusCurves.coord_bijective (a := 1) (b := Circle.exp π) (fun u => ?_) fun u => ?_ <;>
        (obtain ⟨t, rfl⟩ := Circle.exp_surjective u
         simp [coord_diagramCurve, diagramAngles])
    · refine k_eq_zero_of_crossing (hp 2) (f := Prod.swap ∘ TorusCurves.coord)
        (continuous_swap.comp TorusCurves.continuous_coord)
        (Prod.swap_bijective.comp TorusCurves.coord_bijective)
        (a := Circle.exp π) (b := 1) (fun u => ?_) fun u => ?_ <;>
        (obtain ⟨t, rfl⟩ := Circle.exp_surjective u
         simp [coord_diagramCurve, diagramAngles])
  exact ⟨⟨key k, fun h => h ▸ ⟨diagram.toOrientedDiagram, rfl⟩⟩,
    fun n h => absurd ((congrFun (key _ h) 0).symm.trans (congrFun (key _ h) 1)) (by simp)⟩

/-- Example and non-example. Three equal curves on the torus are a diagram with the numbers
`(1, 1, 1)`, but they cross nowhere with a sign, no two of them have a datum, and they are not in
general position: the data need it. -/
theorem equal_curves_no_datum :
    let a : Fin 3 → Fin 1 → Circle → Manifold.FlatTorus 2 := fun _ => parallelCurve 0
    IsDiagram torus (fun _ => 1) a ∧
    (∀ s ε, ¬ IsCrossing (Manifold.FlatTorus.orientation 2) (a 0 0) (a 1 0) s s ε) ∧
    (∀ (n : ℕ) (La Lb : Fin 1 → List (Fin n)) (pa pb : Fin n → ℝ) (ε : Fin n → ℤˣ),
      ¬ IsPairCode (Manifold.FlatTorus.orientation 2) (a 0) (a 1) La Lb id id pa pb ε) ∧
    ∀ k, ¬ IsGeneric torus k a := by
  intro a
  refine ⟨isDiagram_iff.2 ⟨fun _ => parallelDiagram.isSmoothEmbedding 0, fun _ =>
    exists_heegaard_parallel TorusCurves.continuous_coord TorusCurves.coord_bijective _ _
      (coord_parallelCurve 0) (coord_parallelCurve 0)⟩,
    fun s ε h => ?_, fun n La Lb pa pb ε h => ?_, fun k h => ?_⟩
  · obtain ⟨e, he⟩ := TorusCurves.exists_basis (a 0 0 (Circle.exp s))
    have hd := h.2 e he
    have h0 : e.det (fun i => ![velocity (a 0 0) s, velocity (a 1 0) s]
        (finCongr finrank_euclideanSpace_fin i)) = 0 :=
      e.det.map_eq_zero_of_eq _ (i := (finCongr finrank_euclideanSpace_fin).symm 0)
        (j := (finCongr finrank_euclideanSpace_fin).symm 1) (by simp; rfl)
        ((finCongr finrank_euclideanSpace_fin).symm.injective.ne (by decide))
    rw [h0, mul_zero] at hd
    exact lt_irrefl _ hd
  · choose x _ _ hx _ using fun s : Ico (0 : ℝ) (2 * π) =>
      h.2 (0 : Fin 1) (0 : Fin 1) s.1 s.2 s.1 s.2 rfl
    have hinj : Function.Injective x := fun s t hst =>
      Subtype.ext (((hx s).symm.trans (congrArg pa hst)).trans (hx t))
    have := Finite.of_injective x hinj
    have := (Ico_infinite Real.two_pi_pos).to_subtype
    exact not_finite (Ico (0 : ℝ) (2 * π))
  · have h1 := (isGeneric_iff.1 h).transverse 0 1 (by decide) 0 0 0 0 rfl
    exact absurd (h1.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Law. A diffeomorphism of surfaces carries a diagram to a diagram with the same numbers, and one
in general position to one in general position.  It need not preserve the orientations, so the
reversed surface with the same curves is a diagram. -/
theorem isDiagram_map {S S' : Manifold.OrientedManifold.{0} (𝓡 2)} {g : ℕ} {k : Fin 3 → ℕ}
    {γ : Fin 3 → Fin g → Circle → S.carrier} (φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.carrier) :
    (IsDiagram S k γ → IsDiagram S' k fun c i => φ ∘ γ c i) ∧
      (IsGeneric S k γ → IsGeneric S' k fun c i => φ ∘ γ c i) := by
  have h1 : IsDiagram S k γ → IsDiagram S' k fun c i => φ ∘ γ c i := fun h => by
    obtain ⟨hs, hp⟩ := isDiagram_iff.1 h
    refine isDiagram_iff.2 ⟨fun c i => (hs c i).diffeomorph_comp φ, fun c => ?_⟩
    obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := hp c
    refine ⟨j ∘ φ.symm, H₁, H₂, hj.comp φ.symm.toHomeomorph.isEmbedding,
      (Function.Surjective.range_comp (f := φ.symm) φ.symm.surjective j).trans hr, ?_⟩
    have e : ∀ a : Circle → S.carrier, (j ∘ φ.symm) ∘ φ ∘ a = j ∘ a := fun a => by ext; simp
    simpa only [e] using hd
  refine ⟨h1, fun h => ?_⟩
  have hT := isGeneric_iff.1 h
  have hT' := isDiagram_iff.1 (h1 h.isDiagram)
  have hv : ∀ c i s, velocity (φ ∘ γ c i) s =
      φ.mfderivToContinuousLinearEquiv (by simp) (γ c i (Circle.exp s)) (velocity (γ c i) s) := by
    intro c i s
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun θ : ℝ => γ c i (Circle.exp θ)) s :=
      ((hT.isSmoothEmbedding c i).contMDiff.comp contMDiff_circleExp).mdifferentiableAt (by simp)
    exact DFunLike.congr_fun
      ((φ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp s hd.hasMFDerivAt).mfderiv
      (1 : ℝ)
  refine isGeneric_iff.2 ⟨hT'.1, hT'.2, fun c c' hc i j s t hst => ?_, fun i j l => ?_⟩
  · have hp := φ.injective hst
    rw [hv, hv, ← hp]
    have := (hT.transverse c c' hc i j s t hp).map'
      (φ.mfderivToContinuousLinearEquiv (by simp) (γ c i (Circle.exp s))).toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)
    have e : ∀ (u v : EuclideanSpace ℝ (Fin 2)) (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2)), L ∘ ![u, v] = ![L u, L v] := fun u v L => by
      funext m
      fin_cases m <;> rfl
    exact (e _ _ _) ▸ this
  · simp only [range_comp]
    have hinj : Function.Injective (φ : S.carrier → S'.carrier) := φ.injective
    rw [← image_inter hinj]
    exact (disjoint_image_iff hinj).2 (hT.noTriple i j l)

/-- Law. Renaming the colours cyclically gives a diagram with the numbers renamed alike, and keeps
general position. -/
theorem isDiagram_cycle {S : Manifold.OrientedManifold.{0} (𝓡 2)} {g : ℕ} {k : Fin 3 → ℕ}
    {γ : Fin 3 → Fin g → Circle → S.carrier} :
    (IsDiagram S k γ → IsDiagram S (fun c => k (c + 1)) fun c => γ (c + 1)) ∧
      (IsGeneric S k γ → IsGeneric S (fun c => k (c + 1)) fun c => γ (c + 1)) := by
  refine ⟨fun h => isDiagram_iff.2 ⟨fun c i => (isDiagram_iff.1 h).1 _ i,
    fun c => (isDiagram_iff.1 h).2 (c + 1)⟩, fun h => ?_⟩
  have hT := isGeneric_iff.1 h
  exact isGeneric_iff.2 ⟨fun c => hT.isSmoothEmbedding _, fun c => hT.heegaard (c + 1),
    fun c c' hc => hT.transverse _ _ fun e => hc (by simpa using e),
    fun i j l => disjoint_left.2 fun _ hp hl => disjoint_left.1 (hT.noTriple l i j) ⟨hl, hp.1⟩ hp.2⟩

/-- Law. Other base points give a diagram with the same numbers, also in general position. -/
theorem isGeneric_basePoints (T : Diagram) (δ : Fin 3 → ℝ) :
    IsGeneric T.surface T.k fun c i u => T.curve c i (u * Circle.exp (δ c)) :=
  ⟨HandleCalculus.DiagramMoves.shifted T δ, rfl⟩

/-! ### Data -/

/-- The diagram on the reversed surface. -/
def reversed (T : Diagram) : Diagram where
  surface := { carrier := T.surface.carrier, orientation := -T.surface.orientation }
  genus := T.genus
  isOfType := T.isOfType
  k := T.k
  curve := T.curve
  isSmoothEmbedding := T.isSmoothEmbedding
  nonseparating := T.nonseparating
  disjoint := T.disjoint
  isTrisectionDiagram := T.isTrisectionDiagram
  transverse := T.transverse
  noTriple := T.noTriple

/-- Law. The datum of the reversed diagram has the same lists and all signs changed. -/
theorem isCode_reversed {T : Diagram} {D : Code T.genus} (h : IsCode T D) :
    IsCode (reversed T)
      { D with
        signAB := fun x => -D.signAB x
        signBC := fun x => -D.signBC x
        signCA := fun x => -D.signCA x } := by
  obtain ⟨pA, pB, pC, hA, hB, hC, oA, oB, oC, hab, hbc, hca⟩ := h
  exact ⟨pA, pB, pC, hA, hB, hC, oA, oB, oC,
    ⟨fun i j x hx hy => (isCrossing_laws _ _ _ _ _ _).2.1.1 (hab.1 i j x hx hy), hab.2⟩,
    ⟨fun i j x hx hy => (isCrossing_laws _ _ _ _ _ _).2.1.1 (hbc.1 i j x hx hy), hbc.2⟩,
    ⟨fun i j x hx hy => (isCrossing_laws _ _ _ _ _ _).2.1.1 (hca.1 i j x hx hy), hca.2⟩⟩

/-- Example. The datum of the slopes `0`, `∞`, `1` has one crossing of each pair, with signs `1`,
`-1`, `-1`. -/
theorem isCode_torus : IsCode slopes TorusCurves.code ∧
    TorusCurves.code.signAB = (fun _ => 1) ∧ TorusCurves.code.signBC = (fun _ => -1) ∧
      TorusCurves.code.signCA = fun _ => -1 :=
  ⟨TorusDiagram.isCode_code, rfl, rfl, rfl⟩

/-- Law. Every diagram, of any genus and with any number of crossings, has a datum. -/
theorem exists_isCode (T : Diagram) : ∃ D, IsCode T D :=
  FurtherTheory.exists_isCode T

/-- Law. Two data of one diagram differ only in the numbering: all state sums agree. -/
theorem stateSum_eq_of_isCode {R A B C : Type*} [Field R] [Ring A] [HopfAlgebra R A]
    [FiniteDimensional R A] [Ring B] [HopfAlgebra R B] [FiniteDimensional R B] [Ring C]
    [HopfAlgebra R C] [FiniteDimensional R C] {T : Diagram} {D D' : Code T.genus}
    (h : IsCode T D) (h' : IsCode T D') (P : A →ₗ[R] B →ₗ[R] R) (Q : B →ₗ[R] C →ₗ[R] R)
    (P' : C →ₗ[R] A →ₗ[R] R) (ΛA : A) (ΛB : B) (ΛC : C) :
    D'.stateSum P Q P' ΛA ΛB ΛC = D.stateSum P Q P' ΛA ΛB ΛC :=
  HandleCalculus.contraction_eq_of_isCode h h' P Q P' ΛA ΛB ΛC

/-- Example. A diagram of genus three with the numbers `(1, 1, 1)` has the stabilising datum,
which has two crossings of each pair, on several curves of each colour. -/
theorem isCode_stabilising :
    HandleCalculus.DiagramModels.stabilisingReversed.genus = 3 ∧
      HandleCalculus.DiagramModels.stabilisingReversed.k = (fun _ => 1) ∧
      IsCode HandleCalculus.DiagramModels.stabilisingReversed Code.stabilising :=
  ⟨rfl, rfl, HandleCalculus.DiagramModels.isCode_stabilisingReversed⟩

/-- Law. A datum lists the crossings in the order of the curve: on the `α`-curve of the slopes
`0`, `∞`, `1` the crossing with `β` comes before that with `κ`. -/
theorem curveA_torus (D : Code 1) (h : IsCode slopes D) :
    ∃ x z, D.curveA (0 : Fin 1) = [Sum.inl x, Sum.inr z] :=
  HandleCalculus.DiagramWitnesses.curveA_eq D h

/-- A list ordered by an angle that takes only the values `0` and `π` has two entries. -/
theorem eq_pair {X : Type*} {p : X → ℝ} {L : List X} (hL : L.Pairwise fun x y => p x < p y)
    {x z : X} (hx : x ∈ L) (hz : z ∈ L) (hpx : p x = 0) (hpz : p z = π)
    (h : ∀ w ∈ L, p w = 0 ∨ p w = π) : L = [x, z] := by
  have hs : [x, z].Pairwise fun a b => p a < p b := by simp [hpx, hpz, Real.pi_pos]
  have hnd : ∀ {M : List X}, (M.Pairwise fun a b => p a < p b) → (M.map p).Nodup := fun hM =>
    List.nodup_iff_pairwise_ne.2 (List.pairwise_map.2 (hM.imp fun h => h.ne))
  have hinj : ∀ {w v}, w ∈ L → v ∈ L → p w = p v → w = v := fun hw hv e =>
    List.inj_on_of_nodup_map (hnd hL) hw hv e
  refine List.Perm.eq_of_pairwise (le := fun a b => p a < p b)
    (fun _ _ _ _ h h' => absurd h' h.not_gt) hL hs
    ((List.perm_ext_iff_of_nodup (hnd hL).of_map (hnd hs).of_map).2 fun w => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨fun hw => (h w hw).imp (fun e => hinj hw hx (e.trans hpx.symm))
    fun e => hinj hw hz (e.trans hpz.symm), ?_⟩
  rintro (rfl | rfl) <;> assumption

/-- Law. The other two curves of the slopes `0`, `∞`, `1` also list their crossings in order: on the
`β`-curve the crossing with `α` comes before that with `κ`, on the `κ`-curve the crossing with `β`
before that with `α`. -/
theorem curveB_curveC_torus (D : Code 1) (h : IsCode slopes D) : ∃ x y z,
    D.curveB (0 : Fin 1) = [Sum.inl x, Sum.inr y] ∧
      D.curveC (0 : Fin 1) = [Sum.inl y, Sum.inr z] := by
  obtain ⟨pA, pB, pC, hA, hB, hC, -, sB, sC, hab, hbc, hca⟩ := h
  have hπ : π ∈ Ico 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have h0 : (0 : ℝ) ∈ Ico 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos⟩
  have ha := fun u v (hu : u ∈ Ico 0 (2 * π)) (hv : v ∈ Ico 0 (2 * π)) =>
    TorusCurves.angle_eq_of_curves_eq TorusCurves.Shear.id (i := 0) (j := 0) hu hv
  obtain ⟨x, -, hx, -, hpx⟩ := hab.2 (0 : Fin 1) (0 : Fin 1) 0 h0 0 h0
    ((ha 0 0 h0 h0).1.2 ⟨rfl, rfl⟩)
  obtain ⟨y, hy, hy', hpy, hpy'⟩ := hbc.2 (0 : Fin 1) (0 : Fin 1) π hπ 0 h0
    ((ha π 0 hπ h0).2.1.2 ⟨rfl, rfl⟩)
  obtain ⟨z, hz, -, hpz, -⟩ := hca.2 (0 : Fin 1) (0 : Fin 1) π hπ π hπ
    ((ha π π hπ hπ).2.2.2 ⟨rfl, rfl⟩)
  refine ⟨x, y, z, eq_pair (sB (0 : Fin 1)) hx hy hpx hpy fun w hw => ?_,
    eq_pair (sC (0 : Fin 1)) hy' hz hpy' hpz fun w hw => ?_⟩ <;> rcases w with a | a
  · obtain ⟨l, hl, hb⟩ := List.mem_flatten.1 (D.curveA_once.2 (Sum.inl a))
    obtain ⟨l', rfl⟩ := (List.mem_ofFn' _ _).1 hl
    have he := (hab.1 l' (0 : Fin 1) a hb hw).1
    rw [Subsingleton.elim (α := Fin 1) l' 0] at he
    exact Or.inl ((ha _ _ (hA _) (hB _)).1.1 he).2
  · obtain ⟨l, hl, hb⟩ := List.mem_flatten.1 (D.curveC_once.2 (Sum.inl a))
    obtain ⟨l', rfl⟩ := (List.mem_ofFn' _ _).1 hl
    have he := (hbc.1 (0 : Fin 1) l' a hw hb).1
    rw [Subsingleton.elim (α := Fin 1) l' 0] at he
    exact Or.inr ((ha _ _ (hB _) (hC _)).2.1.1 he).1
  · obtain ⟨l, hl, hb⟩ := List.mem_flatten.1 (D.curveB_once.2 (Sum.inr a))
    obtain ⟨l', rfl⟩ := (List.mem_ofFn' _ _).1 hl
    have he := (hbc.1 l' (0 : Fin 1) a hb hw).1
    rw [Subsingleton.elim (α := Fin 1) l' 0] at he
    exact Or.inl ((ha _ _ (hB _) (hC _)).2.1.1 he).2
  · obtain ⟨l, hl, hb⟩ := List.mem_flatten.1 (D.curveA_once.2 (Sum.inr a))
    obtain ⟨l', rfl⟩ := (List.mem_ofFn' _ _).1 hl
    have he := (hca.1 (0 : Fin 1) l' a hw hb).1
    rw [Subsingleton.elim (α := Fin 1) l' 0] at he
    exact Or.inr ((ha _ _ (hC _) (hA _)).2.2.1 he).1

/-- Non-example. Two curves do not cross at angles at which they are at different points. -/
theorem not_isCrossing_apart : ∀ ε : ℤˣ,
    ¬ IsCrossing (Manifold.FlatTorus.orientation 2)
      (TorusCurves.curves TorusCurves.Shear.id π 0 (0 : Fin 1))
      (TorusCurves.curves TorusCurves.Shear.id π 1 (0 : Fin 1)) π 0 ε :=
  HandleCalculus.DiagramWitnesses.not_isCrossing_apart

/-- Non-example. Every datum of the slopes `0`, `∞`, `1` has crossings of all three pairs, and the
sign of each crossing of the first pair is `1`. -/
theorem not_isCode_torus (D : Code 1) (h : IsCode slopes D) :
    0 < D.numAB ∧ 0 < D.numBC ∧ 0 < D.numCA ∧ ∀ x, D.signAB x = 1 := by
  obtain ⟨pA, pB, pC, hA, hB, -, -, -, -, hab, hbc, hca⟩ := h
  have h0 : (0 : ℝ) ∈ Ico 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos⟩
  have hπ : π ∈ Ico 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have e := fun u v => TorusCurves.curves_eq_iff TorusCurves.Shear.id π (0 : Fin 1) 0 u v
  obtain ⟨x, -, -, -, -⟩ := hab.2 (0 : Fin 1) (0 : Fin 1) 0 h0 0 h0
    ((e _ _).1.2 ⟨Circle.exp_zero, Circle.exp_zero⟩)
  obtain ⟨y, -, -, -, -⟩ := hbc.2 (0 : Fin 1) (0 : Fin 1) π hπ 0 h0
    ((e _ _).2.1.2 ⟨rfl, Circle.exp_zero⟩)
  obtain ⟨z, -, -, -, -⟩ := hca.2 (0 : Fin 1) (0 : Fin 1) π hπ π hπ
    ((e _ _).2.2.2 ⟨TorusCurves.exp_pi_inv.symm, TorusCurves.exp_pi_inv.symm⟩)
  refine ⟨x.pos, y.pos, z.pos, fun a => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_flatten.1 (D.curveA_once.2 (Sum.inl a))
  obtain ⟨l, hl⟩ := List.mem_flatten.1 (D.curveB_once.2 (Sum.inl a))
  obtain ⟨i', rfl⟩ := (List.mem_ofFn' _ _).1 hi.1
  obtain ⟨l', rfl⟩ := (List.mem_ofFn' _ _).1 hl.1
  have hc := hab.1 i' l' a hi.2 hl.2
  obtain ⟨h1, h2⟩ :=
    (TorusCurves.angle_eq_of_curves_eq _ (i := i') (j := l') (hA _) (hB _)).1.1 hc.1
  rw [h1, h2, Subsingleton.elim (α := Fin 1) i' 0, Subsingleton.elim (α := Fin 1) l' 0] at hc
  rcases Int.units_eq_one_or (D.signAB a) with h' | h'
  · exact h'
  · rw [h'] at hc
    exact absurd hc isCrossing_torus.2.1

end

end Trisection.DiagramSanity
