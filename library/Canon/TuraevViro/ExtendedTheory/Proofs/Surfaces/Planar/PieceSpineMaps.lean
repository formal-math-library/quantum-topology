/-
Maps between the spines of the twist and between those of the braiding.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.AnnulusTurns
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ArcSpineMaps
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PantsTurns
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpines

/-!
# The spines before and after the twist and the half twist

On surfaces cut through the arcs of the twist the spines of any two single arcs have one shape,
with the circles kept.  On surfaces cut through the arcs of the braiding the spine of the arcs
`0`, `1` has the shape of that of the arcs `1`, `2`, with the inner circles exchanged and each arc
passing to the next.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsTwistOrdered`,
  `ShortProofs.TuraevViroExtended.IsBraidOrdered`: the orders at the marked points.

## Main results

* `ShortProofs.TuraevViroExtended.exists_twistSurface`,
  `ShortProofs.TuraevViroExtended.exists_braidSurface`: surfaces with these orders.
* `ShortProofs.TuraevViroExtended.IsTwistOrdered.exists_spineMap`,
  `ShortProofs.TuraevViroExtended.IsBraidOrdered.exists_spineMap`: the maps.
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The first parameter. -/
def stepFirst {N : ℕ} (hN : 2 < N) : Fin N := ⟨0, by omega⟩

/-- The parameter before the first. -/
def stepLast {N : ℕ} (hN : 2 < N) : Fin N := ⟨N - 1, by omega⟩

/-- A step leads from the last parameter to the first. -/
theorem stepSucc_stepLast {N : ℕ} (hN : 2 < N) : stepSucc (stepLast hN) = stepFirst hN := by
  refine Fin.ext ?_
  show (N - 1 + 1) % N = 0
  rw [Nat.sub_add_cancel (by omega), Nat.mod_self]

/-- The last parameter is the only one a step before the first. -/
theorem eq_stepLast {N : ℕ} (hN : 2 < N) {a : Fin N}
    (ha : stepSucc a = (⟨0, by omega⟩ : Fin N)) : a = stepLast hN :=
  stepSucc_bijective.1 (ha.trans (stepSucc_stepLast hN).symm)

/-- A step leads from the first parameter to `1`. -/
theorem stepSucc_stepFirst {N : ℕ} (hN : 2 < N) :
    stepSucc (stepFirst hN) = (⟨1, by omega⟩ : Fin N) :=
  Fin.ext (show (0 + 1) % N = 1 from Nat.mod_eq_of_lt (by omega))

/-- At the marked point of the inner circle the arcs `0`, `1` follow each other counterclockwise
from the backward edge of the circle, at that of the outer one from the forward edge. -/
def IsTwistOrdered {V : Type*} (p : V → ℂ) {N : ℕ} (hN : 2 < N) (φ : Fin (2 * N) → V)
    (v : Fin 2 → ℕ → V) : Prop :=
  let w := fun j => p (φ (finProdFinEquiv (j, stepFirst hN)))
  let u := fun j => p (φ (finProdFinEquiv (j, stepSucc (stepFirst hN))))
  let d := fun j => p (φ (finProdFinEquiv (j, stepLast hN)))
  (0 < turnFrom (w 1) (d 1) (p (v 0 1)) ∧
    turnFrom (w 1) (d 1) (p (v 0 1)) < turnFrom (w 1) (d 1) (p (v 1 1)) ∧
    turnFrom (w 1) (d 1) (p (v 1 1)) < turnFrom (w 1) (d 1) (u 1)) ∧
  0 < turnFrom (w 0) (u 0) (p (v 0 (N - 1))) ∧
    turnFrom (w 0) (u 0) (p (v 0 (N - 1))) < turnFrom (w 0) (u 0) (p (v 1 (N - 1))) ∧
    turnFrom (w 0) (u 0) (p (v 1 (N - 1))) < turnFrom (w 0) (u 0) (d 0)

/-- Each arc lies between the edges of the circle. -/
theorem IsTwistOrdered.between {V : Type*} {p : V → ℂ} {N : ℕ} {hN : 2 < N}
    {φ : Fin (2 * N) → V} {v : Fin 2 → ℕ → V} (h : IsTwistOrdered p hN φ v) (i : Fin 2) :
    let w := fun j => p (φ (finProdFinEquiv (j, stepFirst hN)))
    let u := fun j => p (φ (finProdFinEquiv (j, stepSucc (stepFirst hN))))
    let d := fun j => p (φ (finProdFinEquiv (j, stepLast hN)))
    (0 < turnFrom (w 1) (d 1) (p (v i 1)) ∧
        turnFrom (w 1) (d 1) (p (v i 1)) < turnFrom (w 1) (d 1) (u 1)) ∧
      0 < turnFrom (w 0) (u 0) (p (v i (N - 1))) ∧
        turnFrom (w 0) (u 0) (p (v i (N - 1))) < turnFrom (w 0) (u 0) (d 0) := by
  obtain ⟨⟨b0, b1, b2⟩, a0, a1, a2⟩ := h
  fin_cases i
  exacts [⟨⟨b0, b1.trans b2⟩, a0, a1.trans a2⟩, ⟨⟨b0.trans b1, b2⟩, a0.trans a1, a2⟩]

/-- At the marked point of the outer circle the arcs `0`, `1`, `2` follow each other
counterclockwise from the forward edge of the circle, at those of the inner circles from the
backward edge the arc `1`, respectively the arcs `2` and `0`. -/
def IsBraidOrdered {V : Type*} (p : V → ℂ) {N : ℕ} (hN : 2 < N) (φ : Fin (3 * N) → V)
    (v : Fin 3 → ℕ → V) : Prop :=
  let w := fun j => p (φ (finProdFinEquiv (j, stepFirst hN)))
  let u := fun j => p (φ (finProdFinEquiv (j, stepSucc (stepFirst hN))))
  let d := fun j => p (φ (finProdFinEquiv (j, stepLast hN)))
  (0 < turnFrom (w 0) (u 0) (p (v 0 1)) ∧
    turnFrom (w 0) (u 0) (p (v 0 1)) < turnFrom (w 0) (u 0) (p (v 1 1)) ∧
    turnFrom (w 0) (u 0) (p (v 1 1)) < turnFrom (w 0) (u 0) (p (v 2 1)) ∧
    turnFrom (w 0) (u 0) (p (v 2 1)) < turnFrom (w 0) (u 0) (d 0)) ∧
  (0 < turnFrom (w 1) (d 1) (p (v 1 (N - 1))) ∧
    turnFrom (w 1) (d 1) (p (v 1 (N - 1))) < turnFrom (w 1) (d 1) (u 1)) ∧
  0 < turnFrom (w 2) (d 2) (p (v 2 (N - 1))) ∧
    turnFrom (w 2) (d 2) (p (v 2 (N - 1))) < turnFrom (w 2) (d 2) (p (v 0 (N - 1))) ∧
    turnFrom (w 2) (d 2) (p (v 0 (N - 1))) < turnFrom (w 2) (d 2) (u 2)

section Twist

variable {S : BordismB circle circle} {f : circle.carrier → circle.carrier}
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}

/-- **Surfaces for the twist.** -/
theorem exists_twistSurface (h : IsProduct S f c) (hf : ∀ x, f x = x) {κ : Type}
    {q : κ → (circle.sum circle.reverse).carrier} (e : κ ≃ Fin 2)
    (hq : ∀ x, q x = annulusLoops (e x) 0) :
    ∃ γ : Fin 2 → ℝ → S.bendIn.carrier,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t = annulusModel c (γ i t)) ∧
      (∀ i, γ i 0 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
        γ i 1 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0)) ∧
      ∃ N₀, ∀ N, N₀ ≤ N → ∃ hN : 2 < N, ∃ U : SurfaceTriangulation false S.bendIn q,
        U.IsChordFree ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1 ∧
        ∃ (φ : Fin (2 * N) → Fin U.triangulation.numVertices)
          (v : Fin 2 → ℕ → Fin U.triangulation.numVertices),
          IsCutThrough U annulusLoops γ N φ v ∧
          ∃ p : Fin U.triangulation.numVertices → ℂ, IsStraight U.triangulation p ∧
            (∀ x y z, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ U.triangulation.faces →
              (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![x, y, z] ↔
                0 < area p x y z)) ∧
            IsTwistOrdered p hN φ v := by
  obtain ⟨γ, hγ, hend, N₀, hN₀⟩ := exists_orderedTwistTriangulation h hf e hq
  refine ⟨γ, hγ, hend, max N₀ 3, fun N hN => ?_⟩
  obtain ⟨-, U, hU, hclass, φ, v, hcut, p, hst, hP, w, u, d, hw, hu, hd, -, h1, h0⟩ :=
    hN₀ N (le_of_max_le_left hN)
  have hN3 : 2 < N := by omega
  refine ⟨hN3, U, hU, hclass, φ, v, hcut, p, hst, hP, ?_⟩
  simp only [fun j => hw j (by omega : 0 < N), fun j => hu j (by omega : 1 < N),
    fun j => hd j (by omega : N - 1 < N)] at h0 h1
  simp only [IsTwistOrdered, stepSucc_stepFirst]
  exact ⟨h1, h0⟩

variable {κ : Type} {q : κ → (circle.sum circle.reverse).carrier}
  {γ : Fin 2 → ℝ → S.bendIn.carrier} {N : ℕ} (hN : 2 < N)
  {U : SurfaceTriangulation false S.bendIn q} {φ : Fin (2 * N) → Fin U.triangulation.numVertices}
  {v : Fin 2 → ℕ → Fin U.triangulation.numVertices}
  (hcut : IsCutThrough U annulusLoops γ N φ v) (hap : IsApart φ v (fun _ => 1) fun _ => 0)
  {p : Fin U.triangulation.numVertices → ℂ} (hstr : IsStraight U.triangulation p)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
    (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c))
  (hord : IsTwistOrdered p hN φ v)
include hcut hap hstr hP hord

/-- The disc is on the left of the forward steps of the inner circle alone. -/
theorem IsTwistOrdered.discOnLeft_iff (j : Fin 2) : DiscOnLeft U φ j ↔ j = 1 := by
  have hN0 : 0 < N := by omega
  obtain ⟨⟨-, h1⟩, -, h0⟩ := hord.between 0
  rw [← stepSucc_stepLast hN] at h0 h1
  fin_cases j
  · refine iff_of_false (hcut.not_discOnLeft_of_turn isCircleLoops_annulusLoops hN hstr hP
      (x := v 0 (N - 1)) ?_ (fun e => hap.notMem_range 0 (N - 1) (by omega) (by omega)
        ⟨_, e.symm⟩) h0) (by simp)
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart 0 (show N - 1 < N by omega)
    refine ⟨d.swap, (congrArg Prod.swap hd).trans ?_⟩
    rw [Prod.swap_prod_mk, Nat.sub_add_cancel hN0, hap.finish 0 hN0, stepSucc_stepLast hN]
    rfl
  · refine iff_of_true (hcut.discOnLeft_of_turn isCircleLoops_annulusLoops hN hstr hP
      (x := v 0 1) ?_ (fun e => hap.notMem_range 0 1 one_pos (by omega) ⟨_, e.symm⟩) h1) rfl
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart 0 hN0
    refine ⟨d, hd.trans ?_⟩
    rw [hap.start 0 hN0, stepSucc_stepLast hN]
    rfl

/-- **One shape of the spines of the twist.**  The spine of the arc `i₀` is carried onto that of
the arc `i₁` of a surface with the same orders. -/
theorem IsTwistOrdered.exists_spineMap {S' : BordismB circle circle} {κ' : Type}
    {q' : κ' → (circle.sum circle.reverse).carrier} {γ' : Fin 2 → ℝ → S'.bendIn.carrier}
    {U' : SurfaceTriangulation false S'.bendIn q'}
    {φ' : Fin (2 * N) → Fin U'.triangulation.numVertices}
    {v' : Fin 2 → ℕ → Fin U'.triangulation.numVertices}
    (hcut' : IsCutThrough U' annulusLoops γ' N φ' v')
    (hap' : IsApart φ' v' (fun _ => 1) fun _ => 0)
    {p' : Fin U'.triangulation.numVertices → ℂ} (hstr' : IsStraight U'.triangulation p')
    (hP' : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U'.triangulation.faces →
      (U'.triangulation.IsPositiveOrdering S'.bendIn.orientation ![a, b, c] ↔ 0 < area p' a b c))
    (hord' : IsTwistOrdered p' hN φ' v') (i₀ i₁ : Fin 2) :
    ∃ f : Fin U.triangulation.numVertices → Fin U'.triangulation.numVertices,
      (∀ j a, f (φ (finProdFinEquiv (j, a))) = φ' (finProdFinEquiv (j, a))) ∧
      (∀ a ≤ N, f (v i₀ a) = v' i₁ a) ∧ InjOn f (spineVertices φ v {i₀}) ∧
      ∃ g, (∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          d.edge ∈ spineEdges U φ v {i₀} → (g d).1 = (f d.1.1, f d.1.2)) ∧
        IsSpineMap U.closure.toMap (range Sum.inl) (spineEdges U φ v {i₀})
          U'.closure.toMap (range Sum.inl) (spineEdges U' φ' v' {i₁}) g := by
  obtain ⟨f, hfφ, hfv, hfi, g, hg, hmap⟩ := hcut.exists_spineMap hap hcut' hap'
    (A := {i₀}) (A' := {i₁}) (σ := Equiv.refl _) (τ := fun _ => i₁)
    ⟨fun _ _ => Finset.mem_singleton_self _, fun x hx y hy _ => by simp_all,
      fun x hx => ⟨i₀, Finset.mem_singleton_self _, (Finset.mem_singleton.1 hx).symm⟩⟩
    (fun _ _ => rfl) (fun _ _ => rfl) isCircleLoops_annulusLoops isCircleLoops_annulusLoops hN 0
    hstr hP hstr' hP'
    (fun j => (hord.discOnLeft_iff hN hcut hap hstr hP j).trans
      (hord'.discOnLeft_iff hN hcut' hap' hstr' hP' j).symm) fun j a ha => by
      obtain rfl := eq_stepLast hN ha
      simp only [stepSucc_stepLast hN, Equiv.refl_apply]
      obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hord.between i₀
      obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hord'.between i₁
      have hd : ∀ b : Fin N, b ≠ stepFirst hN →
          p (φ (finProdFinEquiv (j, b))) - p (φ (finProdFinEquiv (j, stepFirst hN))) ≠ 0 ∧
          p' (φ' (finProdFinEquiv (j, b))) - p' (φ' (finProdFinEquiv (j, stepFirst hN))) ≠ 0 :=
        fun b hb => ⟨sub_ne_zero.2 fun e => hb (hcut.eq_of_circle_eq (hstr.vertex_injective e)).2,
          sub_ne_zero.2 fun e => hb (hcut'.eq_of_circle_eq (hstr'.vertex_injective e)).2⟩
      obtain ⟨hu, hu'⟩ := hd (stepSucc (stepFirst hN)) fun e => by
        rw [stepSucc_stepFirst] at e
        simp [stepFirst] at e
      obtain ⟨hd, hd'⟩ := hd (stepLast hN) fun e => by
        simp [stepLast, stepFirst] at e
        omega
      simp only [turnFrom] at l1 l2 l3 l4 r1 r2 r3 r4
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · refine ⟨_, _, hu, hu', [(φ (finProdFinEquiv (0, stepSucc (stepFirst hN))),
          φ' (finProdFinEquiv (0, stepSucc (stepFirst hN)))), (v i₀ (N - 1), v' i₁ (N - 1)),
          (φ (finProdFinEquiv (0, stepLast hN)), φ' (finProdFinEquiv (0, stepLast hN)))],
          ?_, by simp, by simp, fun i hi => ?_⟩
        · simp [turn_div_self hu, turn_div_self hu', l3, r3, l4, r4, l3.trans l4, r3.trans r4]
        · obtain rfl := Finset.mem_singleton.1 hi
          simp
      · refine ⟨_, _, hd, hd', [(φ (finProdFinEquiv (1, stepLast hN)),
          φ' (finProdFinEquiv (1, stepLast hN))), (v i₀ 1, v' i₁ 1),
          (φ (finProdFinEquiv (1, stepSucc (stepFirst hN))),
            φ' (finProdFinEquiv (1, stepSucc (stepFirst hN))))],
          ?_, by simp, by simp, fun i hi => ?_⟩
        · simp [turn_div_self hd, turn_div_self hd', l1, r1, l2, r2, l1.trans l2, r1.trans r2]
        · obtain rfl := Finset.mem_singleton.1 hi
          simp
  exact ⟨f, fun j a => hfφ j a, hfv i₀ (Finset.mem_singleton_self _), hfi, g, hg, hmap⟩

end Twist

section Braid

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- **Surfaces for the braiding.** -/
theorem exists_braidSurface (h : IsStandardPants W ι) {κ : Type}
    {q : κ → (circle.sum (circle.sum circle).reverse).carrier} (e : κ ≃ Fin 3)
    (hq : ∀ x, q x = pantsLoops (e x) 0) :
    ∃ γ : Fin 3 → ℝ → W.bendIn.carrier,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t)) ∧
      (∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
        γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0)) ∧
      ∃ N₀, ∀ N, N₀ ≤ N → ∃ hN : 2 < N, ∃ U : SurfaceTriangulation false W.bendIn q,
        U.IsChordFree ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1 ∧
        ∃ (φ : Fin (3 * N) → Fin U.triangulation.numVertices)
          (v : Fin 3 → ℕ → Fin U.triangulation.numVertices),
          IsCutThrough U pantsLoops γ N φ v ∧
          ∃ p : Fin U.triangulation.numVertices → ℂ, IsStraight U.triangulation p ∧
            (∀ x y z, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ U.triangulation.faces →
              (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![x, y, z] ↔
                0 < area p x y z)) ∧
            IsBraidOrdered p hN φ v := by
  obtain ⟨γ, hγ, hend, N₀, hN₀⟩ := exists_orderedBraidTriangulation h e hq
  refine ⟨γ, hγ, hend, max N₀ 3, fun N hN => ?_⟩
  obtain ⟨-, U, hU, hclass, φ, v, hcut, p, hst, hP, w, u, d, hw, hu, hd, -, hord⟩ :=
    hN₀ N (le_of_max_le_left hN)
  have hN3 : 2 < N := by omega
  refine ⟨hN3, U, hU, hclass, φ, v, hcut, p, hst, hP, ?_⟩
  simp only [fun j => hw j (by omega : 0 < N), fun j => hu j (by omega : 1 < N),
    fun j => hd j (by omega : N - 1 < N)] at hord
  simp only [IsBraidOrdered, stepSucc_stepFirst]
  exact hord

variable {κ : Type} {q : κ → (circle.sum (circle.sum circle).reverse).carrier}
  {γ : Fin 3 → ℝ → W.bendIn.carrier} {N : ℕ} (hN : 2 < N)
  {U : SurfaceTriangulation false W.bendIn q} {φ : Fin (3 * N) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices}
  (hcut : IsCutThrough U pantsLoops γ N φ v) (hap : IsApart φ v (fun _ => 0) ![2, 1, 2])
  {p : Fin U.triangulation.numVertices → ℂ} (hstr : IsStraight U.triangulation p)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
    (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c))
  (hord : IsBraidOrdered p hN φ v)
include hcut hap hstr hP hord

/-- The disc is on the left of the forward steps of the inner circles alone. -/
theorem IsBraidOrdered.discOnLeft_iff (j : Fin 3) : DiscOnLeft U φ j ↔ j ≠ 0 := by
  have hN0 : 0 < N := by omega
  obtain ⟨⟨-, a1, a2, a3⟩, ⟨-, b1⟩, -, c1, c2⟩ := hord
  have ha : turnFrom (p (φ (finProdFinEquiv (0, stepFirst hN))))
      (p (φ (finProdFinEquiv (0, stepSucc (stepFirst hN))))) (p (v 0 1)) <
      turnFrom (p (φ (finProdFinEquiv (0, stepFirst hN))))
        (p (φ (finProdFinEquiv (0, stepSucc (stepFirst hN)))))
        (p (φ (finProdFinEquiv (0, stepLast hN)))) := (a1.trans a2).trans a3
  have hc := c1.trans c2
  rw [← stepSucc_stepLast hN] at ha b1 hc
  fin_cases j
  · refine iff_of_false (hcut.not_discOnLeft_of_turn isCircleLoops_pantsLoops hN hstr hP
      (x := v 0 1) ?_ (fun e => hap.notMem_range 0 1 one_pos (by omega) ⟨_, e.symm⟩) ha) (by simp)
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart 0 hN0
    refine ⟨d, hd.trans ?_⟩
    rw [hap.start 0 hN0, stepSucc_stepLast hN]
    rfl
  · refine iff_of_true (hcut.discOnLeft_of_turn isCircleLoops_pantsLoops hN hstr hP
      (x := v 1 (N - 1)) ?_ (fun e => hap.notMem_range 1 (N - 1) (by omega) (by omega)
        ⟨_, e.symm⟩) b1) (by simp)
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart 1 (show N - 1 < N by omega)
    refine ⟨d.swap, (congrArg Prod.swap hd).trans ?_⟩
    rw [Prod.swap_prod_mk, Nat.sub_add_cancel hN0, hap.finish 1 hN0, stepSucc_stepLast hN]
    rfl
  · refine iff_of_true (hcut.discOnLeft_of_turn isCircleLoops_pantsLoops hN hstr hP
      (x := v 2 (N - 1)) ?_ (fun e => hap.notMem_range 2 (N - 1) (by omega) (by omega)
        ⟨_, e.symm⟩) hc) (by simp)
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart 2 (show N - 1 < N by omega)
    refine ⟨d.swap, (congrArg Prod.swap hd).trans ?_⟩
    rw [Prod.swap_prod_mk, Nat.sub_add_cancel hN0, hap.finish 2 hN0, stepSucc_stepLast hN]
    rfl

/-- **One shape of the spines of the braiding.**  The spine of the arcs `0`, `1` is carried onto
that of the arcs `1`, `2` of a surface with the same orders, each arc to the next, with the inner
circles exchanged. -/
theorem IsBraidOrdered.exists_spineMap {W' : BordismB (circle.sum circle) circle} {κ' : Type}
    {q' : κ' → (circle.sum (circle.sum circle).reverse).carrier}
    {γ' : Fin 3 → ℝ → W'.bendIn.carrier} {U' : SurfaceTriangulation false W'.bendIn q'}
    {φ' : Fin (3 * N) → Fin U'.triangulation.numVertices}
    {v' : Fin 3 → ℕ → Fin U'.triangulation.numVertices}
    (hcut' : IsCutThrough U' pantsLoops γ' N φ' v')
    (hap' : IsApart φ' v' (fun _ => 0) ![2, 1, 2])
    {p' : Fin U'.triangulation.numVertices → ℂ} (hstr' : IsStraight U'.triangulation p')
    (hP' : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U'.triangulation.faces →
      (U'.triangulation.IsPositiveOrdering W'.bendIn.orientation ![a, b, c] ↔ 0 < area p' a b c))
    (hord' : IsBraidOrdered p' hN φ' v') :
    ∃ f : Fin U.triangulation.numVertices → Fin U'.triangulation.numVertices,
      (∀ j a, f (φ (finProdFinEquiv (j, a))) =
        φ' (finProdFinEquiv (Equiv.swap 1 2 j, a))) ∧
      (∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ a ≤ N, f (v i a) = v' (i + 1) a) ∧
      InjOn f (spineVertices φ v {0, 1}) ∧
      ∃ g, (∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          d.edge ∈ spineEdges U φ v {0, 1} → (g d).1 = (f d.1.1, f d.1.2)) ∧
        IsSpineMap U.closure.toMap (range Sum.inl) (spineEdges U φ v {0, 1})
          U'.closure.toMap (range Sum.inl) (spineEdges U' φ' v' {1, 2}) g := by
  refine hcut.exists_spineMap hap hcut' hap' (A' := {1, 2}) (σ := Equiv.swap 1 2)
    (τ := fun i => i + 1) ?_ (fun _ _ => rfl) (fun i hi => ?_)
    isCircleLoops_pantsLoops isCircleLoops_pantsLoops hN 0 hstr hP hstr' hP'
    (fun j => ?_) fun j a ha => ?_
  · refine ⟨fun i hi => ?_, (add_left_injective 1).injOn, fun i hi => ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl <;> simp
    · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hi
      rcases hi with rfl | rfl
      exacts [⟨0, by simp, rfl⟩, ⟨1, by simp, rfl⟩]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl
  · rw [hord.discOnLeft_iff hN hcut hap hstr hP j,
      hord'.discOnLeft_iff hN hcut' hap' hstr' hP']
    fin_cases j <;> simp [Equiv.swap_apply_def]
  obtain rfl := eq_stepLast hN ha
  simp only [stepSucc_stepLast hN]
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1⟩, c0, c1, c2⟩ := hord
  obtain ⟨⟨a0', a1', a2', a3'⟩, ⟨b0', b1'⟩, c0', c1', c2'⟩ := hord'
  simp only [turnFrom] at a0 a1 a2 a3 b0 b1 c0 c1 c2 a0' a1' a2' a3' b0' b1' c0' c1' c2'
  have hd : ∀ j j' (b : Fin N), b ≠ stepFirst hN →
      p (φ (finProdFinEquiv (j, b))) - p (φ (finProdFinEquiv (j, stepFirst hN))) ≠ 0 ∧
      p' (φ' (finProdFinEquiv (j', b))) - p' (φ' (finProdFinEquiv (j', stepFirst hN))) ≠ 0 :=
    fun j j' b hb => ⟨sub_ne_zero.2 fun e => hb (hcut.eq_of_circle_eq (hstr.vertex_injective e)).2,
      sub_ne_zero.2 fun e => hb (hcut'.eq_of_circle_eq (hstr'.vertex_injective e)).2⟩
  have hu : stepSucc (stepFirst hN) ≠ stepFirst hN := fun e => by
    rw [stepSucc_stepFirst] at e
    simp [stepFirst] at e
  have hl : stepLast hN ≠ stepFirst hN := fun e => by
    simp [stepLast, stepFirst] at e
    omega
  fin_cases j
  · obtain ⟨h, h'⟩ := hd 0 0 _ hu
    refine ⟨_, _, h, h', [(φ (finProdFinEquiv (0, stepSucc (stepFirst hN))),
      φ' (finProdFinEquiv (0, stepSucc (stepFirst hN)))), (v 0 1, v' 1 1), (v 1 1, v' 2 1),
      (φ (finProdFinEquiv (0, stepLast hN)), φ' (finProdFinEquiv (0, stepLast hN)))],
      ?_, by simp [Equiv.swap_apply_def], by simp [Equiv.swap_apply_def], fun i hi => ?_⟩
    · simp [Equiv.swap_apply_def, turn_div_self h, turn_div_self h']
      refine ⟨?_, ?_, ?_⟩ <;> (repeat' constructor) <;> linarith
    · fin_cases i <;> simp_all
  · obtain ⟨h, h'⟩ := hd 1 2 _ hl
    refine ⟨_, _, h, h', [(φ (finProdFinEquiv (1, stepLast hN)),
      φ' (finProdFinEquiv (2, stepLast hN))), (v 1 (N - 1), v' 2 (N - 1)),
      (φ (finProdFinEquiv (1, stepSucc (stepFirst hN))),
        φ' (finProdFinEquiv (2, stepSucc (stepFirst hN))))],
      ?_, by simp, by simp, fun i hi => ?_⟩
    · simp [turn_div_self h, turn_div_self h']
      (repeat' constructor) <;> linarith
    · fin_cases i <;> simp_all
  · obtain ⟨h, h'⟩ := hd 2 1 _ hl
    refine ⟨_, _, h, h', [(φ (finProdFinEquiv (2, stepLast hN)),
      φ' (finProdFinEquiv (1, stepLast hN))), (v 0 (N - 1), v' 1 (N - 1)),
      (φ (finProdFinEquiv (2, stepSucc (stepFirst hN))),
        φ' (finProdFinEquiv (1, stepSucc (stepFirst hN))))],
      ?_, by simp, by simp, fun i hi => ?_⟩
    · simp [turn_div_self h, turn_div_self h']
      (repeat' constructor) <;> linarith
    · fin_cases i <;> simp_all

end Braid

end ShortProofs.TuraevViroExtended
