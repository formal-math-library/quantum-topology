import Canon.Topology.Knot.Polynomial.Existence.TangencyParity
import Canon.Topology.Knot.Polynomial.Existence.TangencyNoClaspPass
import Canon.Topology.Knot.Polynomial.Existence.TangencyNoClaspOne

open Set Linking
open scoped unitInterval

namespace Khovanov.PlaneDiagram
namespace TangencyArcs

variable {F G : PlaneDiagram} {R : Set (ℝ × ℝ)}

/-- The curve `ℝ → E` obtained by reading one component of a diagram in viewing coordinates. -/
def viewCurve (G : PlaneDiagram) (j : Fin G.n) : C(ℝ, E) :=
  ⟨fun x => view (G.toFun j x), view.continuous.comp (G.smooth j).continuous⟩

/-- The change to viewing coordinates, packaged as a continuous linear map. -/
def viewL : (ℝ × ℝ) × ℝ →L[ℝ] E :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp <|
      ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod <|
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod <|
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp <|
        ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ

/-- `viewL` and `view` take the same values. -/
lemma viewL_apply (q : (ℝ × ℝ) × ℝ) :
    viewL q = view q := rfl

/-- Differentiating a component in viewing coordinates gives its velocity in those coordinates. -/
lemma hasDerivAt_viewCurve (j : Fin G.n) (x : ℝ) :
    HasDerivAt (viewCurve G j) (view (deriv (G.toFun j) x)) x := by
  have hvel : HasDerivAt (G.toFun j) (deriv (G.toFun j) x) x :=
    (((G.smooth j).differentiable (by simp)) x).hasDerivAt
  exact viewL.hasFDerivAt.comp_hasDerivAt x hvel

/-- Projecting the velocity of a component to the plane gives the velocity of its picture. -/
lemma deriv_fst (j : Fin G.n) (x : ℝ) :
    (deriv (G.toFun j) x).1 = deriv (fun y => (G.toFun j y).1) x := by
  have hvel : HasDerivAt (G.toFun j) (deriv (G.toFun j) x) x :=
    (((G.smooth j).differentiable (by simp)) x).hasDerivAt
  have hplane :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt x hvel
  exact Eq.symm hplane.deriv

/-- A single passage is impossible for the two arcs of the second diagram of a tangency move.
Here the arcs have their ends on the rim and are otherwise inside, they do not meet in space, and
the isotopy carries to them two arcs of the first diagram whose pictures are disjoint. Then it
cannot happen that the first arc lies over the second at one pair of interior parameters and at no
other pair. -/
theorem not_single_over {γ : Fin 2 → Fin G.n} {l r : Fin 2 → ℝ}
    (hends : ∀ i, l i < r i ∧ r i < l i + 1 ∧
      (G.toFun (γ i) (l i)).1 ∈ frontier R ∧ (G.toFun (γ i) (r i)).1 ∈ frontier R ∧
      ∀ x ∈ Ioo (l i) (r i), (G.toFun (γ i) x).1 ∈ interior R)
    (hmiss : ∀ x ∈ Icc (l 0) (r 0), ∀ y ∈ Icc (l 1) (r 1),
      G.toFun (γ 0) x ≠ G.toFun (γ 1) y)
    (hiso : ∃ (Φ : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
      (δ : Fin 2 → Fin F.n) (l₀ r₀ : Fin 2 → ℝ) (θ : Fin 2 → ℝ ≃ₜ ℝ),
      Continuous (fun q : unitInterval × ((ℝ × ℝ) × ℝ) => Φ q.1 q.2) ∧
      Φ 0 = Homeomorph.refl _ ∧
      (∀ w z, z.1 ∉ interior R → Φ w z = z) ∧
      Disjoint
        ((fun x => (F.toFun (δ 0) x).1) '' Icc (l₀ 0) (r₀ 0))
        ((fun x => (F.toFun (δ 1) x).1) '' Icc (l₀ 1) (r₀ 1)) ∧
      ∀ i, (l₀ i < r₀ i ∧
          InjOn (fun x => (F.toFun (δ i) x).1) (Icc (l₀ i) (r₀ i)) ∧
          ∀ x ∈ Ioo (l₀ i) (r₀ i), (F.toFun (δ i) x).1 ∈ interior R) ∧
        StrictMono (θ i) ∧ l i = θ i (l₀ i) ∧ r i = θ i (r₀ i) ∧
        ∀ x, Φ 1 (F.toFun (δ i) x) = G.toFun (γ i) (θ i x))
    {x y : ℝ} (hx : x ∈ Ioo (l 0) (r 0)) (hy : y ∈ Ioo (l 1) (r 1))
    (hmeet : (G.toFun (γ 0) x).1 = (G.toFun (γ 1) y).1)
    (habove : (G.toFun (γ 1) y).2 < (G.toFun (γ 0) x).2)
    (huniq : ∀ u ∈ Icc (l 0) (r 0), ∀ v ∈ Icc (l 1) (r 1),
      (G.toFun (γ 0) u).1 = (G.toFun (γ 1) v).1 →
      (G.toFun (γ 1) v).2 ≤ (G.toFun (γ 0) u).2 → u = x ∧ v = y) :
    False := by
  obtain ⟨Φ, δ, l₀, r₀, θ, hjoint, hinit, hfix, hdisj, hdata⟩ := hiso
  have hcar : ∀ i z, Φ 1 (F.toFun (δ i) z) = G.toFun (γ i) (θ i z) :=
    fun i => (hdata i).2.2.2.2
  have hl : ∀ i, θ i (l₀ i) = l i := fun i => (hdata i).2.2.1.symm
  have hr : ∀ i, θ i (r₀ i) = r i := fun i => (hdata i).2.2.2.1.symm
  -- The original arcs have disjoint pictures.
  have hsep : ∀ u ∈ Icc (l₀ 0) (r₀ 0), ∀ v ∈ Icc (l₀ 1) (r₀ 1),
      (F.toFun (δ 0) u).1 ≠ (F.toFun (δ 1) v).1 := by
    intro u hu v hv huv
    have himg : (F.toFun (δ 0) u).1 ∈
        (fun z => (F.toFun (δ 0) z).1) '' Icc (l₀ 0) (r₀ 0) := ⟨u, hu, rfl⟩
    exact Set.disjoint_left.1 hdisj himg ⟨v, hv, huv.symm⟩
  -- A point carried to the rim did not start inside the disc.
  have hout : ∀ i u v, θ i u = v → (G.toFun (γ i) v).1 ∈ frontier R →
      (F.toFun (δ i) u).1 ∉ interior R := by
    intro i u v huv hv hin
    have hstay := eq_of_frontier hfix (y := F.toFun (δ i) u)
      (z := G.toFun (γ i) v) (by rw [hcar i, huv]) hv
    rw [hstay] at hin
    exact Set.disjoint_left.1 disjoint_interior_frontier hin hv
  -- Hence the count of the carried arcs vanishes.
  have hzero := pass_carried_eq_zero isCount_theCount Φ hjoint hinit hfix δ l₀ r₀ θ γ hsep
    (fun i => (hdata i).1.1.le) (fun i => (hdata i).2.1)
    (fun i => hout i (l₀ i) (l i) (hl i) (hends i).2.2.1)
    (fun i => hout i (r₀ i) (r i) (hr i) (hends i).2.2.2.1) hcar
  rw [hl 0, hr 0, hl 1, hr 1] at hzero
  have hread : ∀ i, viewArc G (γ i) (l i) (r i) = arc (viewCurve G (γ i)) (l i) (r i) := by
    intro i
    rfl
  rw [hread, hread] at hzero
  -- The crossing at `(x, y)` is transverse, read in viewing coordinates.
  have hcross :
      (view (deriv (G.toFun (γ 0)) x)).2.2 * (view (deriv (G.toFun (γ 1)) y)).1 -
        (view (deriv (G.toFun (γ 0)) x)).1 * (view (deriv (G.toFun (γ 1)) y)).2.2 ≠ 0 := by
    intro hflat
    apply G.transverse (γ 0) (γ 1) x y hmeet
      (hmiss x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy))
    rw [← deriv_fst, ← deriv_fst]
    simp only [view, ContinuousMap.coe_mk] at hflat
    linarith
  -- So the one passage contributes the sign of a nonzero number to the count.
  have hsign := pass_single (χ := theCount) isCount_theCount
    (viewCurve G (γ 0)) (viewCurve G (γ 1)) _ _ hx hy
    (hasDerivAt_viewCurve _ _) (hasDerivAt_viewCurve _ _)
    (view_sub_mem_ray.2 ⟨hmeet, habove.le⟩)
    (fun u hu v hv huv => hmiss u hu v hv (view_injective huv))
    (fun u hu v hv hray => huniq u hu v hv (view_sub_mem_ray.1 hray).1
      (view_sub_mem_ray.1 hray).2) hcross
  rw [hzero] at hsign
  -- Neither sign is zero.
  rcases lt_or_gt_of_ne hcross with hneg | hpos
  · rw [sign_neg hneg] at hsign
    exact absurd hsign (by decide)
  · rw [sign_pos hpos] at hsign
    exact absurd hsign (by decide)

end TangencyArcs
end Khovanov.PlaneDiagram
