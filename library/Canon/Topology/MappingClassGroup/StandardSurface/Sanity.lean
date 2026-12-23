import Canon.Topology.MappingClassGroup.StandardSurface
import Canon.Lemmas.Topology.TorusChain.Genus
import Canon.Lemmas.Topology.TorusChain.PieceCover
import Canon.Lemmas.Topology.TorusChain.PiecePositive
import Canon.Models.ChainSurface.SphereZero
import Canon.Models.ChainSurface.TorusLinear
import Canon.Lemmas.Surface.TorusMappingClass

/-!
# Tests for `StandardSurface` and `StandardSurface.mappingClassGroup`

* `Σ_g` is a closed surface of genus `g` for every `g`.
* `Σ_0` is a sphere and `Σ_1` is diffeomorphic to the flat torus, with its orientation of the
  ordered pair (first angle, second angle) and not with the opposite one.
* `Σ_g` is connected and, for `g ≥ 1`, has one region for each of its `g` tori, consecutive ones
  joined by the neck at `(1, 1)` and `(-1, 1)`, each with its product orientation; a value of the
  gluing, the points cut out, and that nothing else is glued.  The regions cover `Σ_g`, and the
  angles are smooth positive coordinates on the whole of each region, annuli included.
* The members of the group behind `M_g` are exactly the diffeomorphisms preserving the
  orientation of `StandardSurface g`.
* Translations of `Σ_1` have trivial class though they are not the identity and fix no point,
  as no point is marked; the reflection represents no class, as orientations are preserved.
* On `Σ_1` the monomial maps of determinant `1` are members, those of determinant `-1` are not,
  the group embeds `SL(2, ℤ)`, and so it is not trivial.
-/

noncomputable section

namespace StandardSurfaceSanity

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

open Set Function LagrangianTorusModel StandardSurface
open StandardSurface.TorusChain.One (diffeoOne torusOneHomeo)
open StandardSurface.TorusChain.TorusLinear
open scoped Manifold ContDiff

/-- The genus-zero surface is a closed surface of genus zero. -/
theorem isOfType_zero : Surface.IsOfType (StandardSurface 0) 0 0 0 :=
  TorusChain.Zero.isOfType_zero

/-- The genus-one surface is a closed surface of genus one. -/
theorem isOfType_one : Surface.IsOfType (StandardSurface 1) 1 0 0 :=
  Surface.isOfType_torus.of_homeomorph torusOneHomeo

/-- For every `g` the surface `Σ_g` is closed, of genus `g`. -/
theorem isOfType : ∀ g : ℕ, Surface.IsOfType (StandardSurface g) g 0 0
  | 0 => TorusChain.Zero.isOfType_zero
  | g + 1 => TorusChain.Genus.isOfType_succ g

/-- The genus-one surface is the flat torus, with the same orientation: the angles of its only
torus are coordinates in which the orientation is the standard one. -/
theorem exists_diffeomorph_torus :
    ∃ f : Diffeomorph (𝓡 2) (𝓡 2) (StandardSurface 1) Y2 ∞,
      (∀ p : Circle × Circle, f (TorusChain.One.torusOne p) = TorusChain.Atlas.toY2 p) ∧
      (StandardSurface 1).orientation.IsPreservedBy oY2 f :=
  ⟨diffeoOne, TorusChain.One.diffeoOne_torusOne, TorusChain.One.isPreservedBy_diffeoOne⟩

/-- Non-example: reversing the torus, the same diffeomorphism no longer preserves orientation. -/
theorem exists_diffeomorph_torus_not_preserving :
    ∃ f : Diffeomorph (𝓡 2) (𝓡 2) (StandardSurface 1) Y2 ∞,
      ¬(StandardSurface 1).orientation.neg.IsPreservedBy oY2 f :=
  ⟨diffeoOne, TorusChain.One.not_isPreservedBy_neg_diffeoOne⟩

/-- Every standard surface is connected. -/
theorem connectedSpace (g : ℕ) : ConnectedSpace (StandardSurface g) :=
  TorusChain.Conn.chainConnected g

/-- For `g ≥ 1` the `g` tori are distinct regions: the points at angles `(π, π)` of each are
different points of the surface. -/
theorem injective_tori (g : ℕ) :
    Injective fun k : Fin (g + 1) =>
      (TorusChain.mk k (Circle.exp Real.pi, Circle.exp Real.pi) : StandardSurface (g + 1)) := by
  have hmem : ∀ k : Fin (g + 1),
      (Circle.exp Real.pi, Circle.exp Real.pi) ∈ chainRegion (g + 1) k := fun k =>
    by
      have h : (1 : ℝ) / 16 < Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [distSqOne, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl]
        nlinarith
      · simp only [distSqNegOne, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl]
        nlinarith [sq_nonneg (Complex.arg (-(Circle.exp Real.pi : ℂ)))]
  have hk : ∀ k : Fin (g + 1),
      (TorusChain.mk k (Circle.exp Real.pi, Circle.exp Real.pi) : ChainSpace (g + 1)) =
        Quot.mk _ ⟨(k, (Circle.exp Real.pi, Circle.exp Real.pi)), hmem k⟩ :=
    fun k => dif_pos (hmem k)
  intro i j h
  have h := (hk i).symm.trans (Eq.trans h (hk j))
  rcases TorusChain.Topo.mk_eq_mk_iff.1 h with e | e | e
  · exact congrArg (fun a : ChainPiece (g + 1) => a.1.1) e
  all_goals
    obtain ⟨-, -, e2, -⟩ := e
    simp only [distSqOne, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at e2
    nlinarith [Real.two_le_pi]

/-- The point at angles `(π, π)` of a torus is in the region of that torus. -/
theorem pi_pi_mem (g : ℕ) (k : Fin (g + 1)) :
    (Circle.exp Real.pi, Circle.exp Real.pi) ∈ chainRegion (g + 1) k := by
  have h : (1 : ℝ) / 16 < Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · simp only [distSqOne, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl]
    nlinarith
  · simp only [distSqNegOne, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl]
    nlinarith [sq_nonneg (Complex.arg (-(Circle.exp Real.pi : ℂ)))]

/-- The connected sums: in `Σ_g` a point of the annulus about `(1, 1)` of torus `k` is the point of
the annulus about `(-1, 1)` of torus `k + 1` given by the inversion. -/
theorem mk_neck (g : ℕ) (k : Fin g) (p : Circle × Circle) (h₁ : 1 / 16 < distSqOne p)
    (h₂ : distSqOne p < 1) :
    (TorusChain.mk (g := g + 1) k.castSucc p : (StandardSurface (g + 1)).carrier) =
      TorusChain.mk (g := g + 1) k.succ (neckMap p) := by
  have ha : p ∈ chainRegion (g + 1) k.castSucc :=
    TorusChain.Topo.mem_region_of_ann _ (by simp [chainLength]) ⟨h₁, h₂⟩
  have hb : neckMap p ∈ chainRegion (g + 1) k.succ :=
    TorusChain.Topo.mem_region_of_annNeg _ (by simp) (TorusChain.Topo.annNeg_neckMap ⟨h₁, h₂⟩)
  have hab : Neck (g + 1) ⟨(k.castSucc, p), ha⟩ ⟨(k.succ, neckMap p), hb⟩ :=
    ⟨rfl, h₁, h₂, rfl⟩
  exact (TorusChain.One.mk_eq_pieceMap (g := g + 1) k.castSucc ha).trans
    ((Quot.sound hab).trans (TorusChain.One.mk_eq_pieceMap (g := g + 1) k.succ hb).symm)

/-- A number at most one in absolute value is the angle of its point of the circle. -/
theorem arg_exp_small {x : ℝ} (hx : |x| ≤ 1) : Complex.arg (Circle.exp x : ℂ) = x :=
  TorusChain.Topo.arg_exp_of_abs_lt (hx.trans_lt (by linarith [Real.two_le_pi]))

/-- A value of the gluing: in `Σ_2` the point at angles `(1/2, 0)` of the first torus is the point
at angles `(π - 1/2, 0)` of the second. -/
theorem mk_neck_value :
    (TorusChain.mk (g := 2) (0 : Fin 2) (Circle.exp (1 / 2), 1) : (StandardSurface 2).carrier) =
      TorusChain.mk (g := 2) (1 : Fin 2) (Circle.exp (Real.pi - 1 / 2), 1) := by
  have ha : Complex.arg (Circle.exp (1 / 2) : ℂ) = 1 / 2 :=
    arg_exp_small (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hd : distSqOne (Circle.exp (1 / 2), 1) = 1 / 4 := by
    rw [distSqOne, ha, Circle.coe_one, Complex.arg_one]
    norm_num
  have hn : neckMap (Circle.exp (1 / 2), 1) = (Circle.exp (Real.pi - 1 / 2), 1) := by
    rw [neckMap, hd]
    simp only [ha, Circle.coe_one, Complex.arg_one, zero_div, Circle.exp_zero]
    norm_num
  rw [← hn]
  exact mk_neck 1 0 _ (by rw [hd]; norm_num) (by rw [hd]; norm_num)

/-- The necks are at `(1, 1)` of a torus and at `(-1, 1)` of the next and nowhere else: discs
about `(1, 1)` are cut out of all tori but the last, discs about `(-1, 1)` out of all but the
first, and the outer two of these points stay. -/
theorem neck_centres (g : ℕ) (k : Fin (g + 1)) :
    (((1, 1) : Circle × Circle) ∈ chainRegion (g + 1) k ↔ k.val = g) ∧
      (((Circle.exp Real.pi, 1) : Circle × Circle) ∈ chainRegion (g + 1) k ↔ k.val = 0) := by
  have h := Real.two_le_pi
  have hk : k.val ≤ g := Nat.lt_succ_iff.1 k.isLt
  refine ⟨⟨fun hm => ?_, fun e => ⟨fun h' => absurd h' (by omega), fun _ => ?_⟩⟩,
    ⟨fun hm => ?_, fun e => ⟨fun _ => ?_, fun h' => absurd h' (by omega)⟩⟩⟩
  · by_contra hne
    have := hm.1 (by omega)
    simp only [distSqOne, Circle.coe_one, Complex.arg_one] at this
    norm_num at this
  · simp only [distSqNegOne, Circle.coe_one, Complex.arg_neg_one, Complex.arg_one]
    nlinarith
  · by_contra hne
    have := hm.2 (by omega)
    simp only [distSqNegOne, Circle.coe_exp, Complex.exp_pi_mul_I, neg_neg, Complex.arg_one,
      Circle.coe_one] at this
    norm_num at this
  · simp only [distSqOne, Circle.coe_exp, Complex.exp_pi_mul_I, Complex.arg_neg_one,
      Circle.coe_one, Complex.arg_one]
    nlinarith

/-- Nothing is glued but the necks: two points of pieces give one point of `Σ_g` only if they are
the same or the neck map carries one to the other. -/
theorem mk_eq_mk_only_neck {g : ℕ} {a b : ChainPiece g}
    (h : (TorusChain.mk a.1.1 a.1.2 : (StandardSurface g).carrier) = TorusChain.mk b.1.1 b.1.2) :
    a = b ∨ (b.1.1.val = a.1.1.val + 1 ∧ b.1.2 = neckMap a.1.2) ∨
      (a.1.1.val = b.1.1.val + 1 ∧ a.1.2 = neckMap b.1.2) := by
  have e : ∀ c : ChainPiece g, (TorusChain.mk c.1.1 c.1.2 : ChainSpace g) = Quot.mk _ c :=
    fun c => dif_pos c.2
  rcases TorusChain.Topo.mk_eq_mk_iff.1 ((e a).symm.trans (Eq.trans h (e b))) with r | r | r
  · exact Or.inl r
  · exact Or.inr (Or.inl ⟨r.1, r.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨r.1, r.2.2.2⟩)

/-- The orientation is the product orientation on every torus of every `Σ_g`: at the point at
angles `(π, π)` of torus `k` the angles carry positive frames of the flat torus to positive
frames. -/
theorem torus_positive (g : ℕ) (k : Fin (g + 1))
    (b : Module.Basis (Fin 2) ℝ
      (TangentSpace (𝓡 2) (TorusChain.Atlas.toY2 (Circle.exp Real.pi, Circle.exp Real.pi))))
    (b' : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (TorusChain.mk (g := g + 1) k
      (TorusChain.Atlas.toY2.symm (TorusChain.Atlas.toY2 (Circle.exp Real.pi, Circle.exp Real.pi))) :
        (StandardSurface (g + 1)).carrier)))
    (hb : ∀ i, b' i = mfderiv (𝓡 2) (𝓡 2)
      (fun y => (TorusChain.mk (g := g + 1) k (TorusChain.Atlas.toY2.symm y) : (StandardSurface (g + 1)).carrier))
      (TorusChain.Atlas.toY2 (Circle.exp Real.pi, Circle.exp Real.pi)) (b i)) :
    b.orientation = oY2.toFun (TorusChain.Atlas.toY2 (Circle.exp Real.pi, Circle.exp Real.pi)) ↔
      b'.orientation = (StandardSurface (g + 1)).orientation.toFun (TorusChain.mk (g := g + 1) k
        (TorusChain.Atlas.toY2.symm
          (TorusChain.Atlas.toY2 (Circle.exp Real.pi, Circle.exp Real.pi)))) := by
  have hd := TorusChain.One.hasMFDerivAt_mk_pi_pi g k
  have hbb : ∀ i, b' i = b i := fun i => by
    rw [hb i]
    exact congrArg (fun L => L (b i)) hd.mfderiv
  exact Iff.of_eq (congrArg (· = std2.orientation)
    (congrArg Module.Basis.orientation (Module.Basis.eq_of_apply_eq hbb)).symm)

/-- The regions cover the surface: every point of `Σ_g` is a point of some piece in its region. -/
theorem exists_mk_eq {g : ℕ} (x : (StandardSurface g).carrier) :
    ∃ k : Fin (chainLength g), ∃ p ∈ chainRegion g k, TorusChain.mk k p = x := by
  obtain ⟨⟨⟨k, p⟩, hp⟩, rfl⟩ := Quot.exists_rep (x : ChainSpace g)
  exact ⟨k, p, hp, dif_pos hp⟩

/-- On the whole of each region, the annuli of the gluing included, the two angles in turns are
smooth coordinates giving the orientation: the plane of turns maps onto the point of the piece,
smoothly and preserving the orientation. -/
theorem angles_positive {g : ℕ} (k : TorusChain.Atlas.Idx g) (θ : ℝ × ℝ)
    (h : (Circle.exp θ.1, Circle.exp θ.2) ∈ chainRegion g k.1) :
    TorusChain.PieceCover.cover k (TorusChain.Smooth.turn θ) =
        TorusChain.mk k.1 (Circle.exp θ.1, Circle.exp θ.2) ∧
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ (TorusChain.PieceCover.cover k) (TorusChain.Smooth.turn θ) ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (TorusChain.chartOrientation g)
        (TorusChain.PieceCover.cover k) (TorusChain.Smooth.turn θ) := by
  obtain ⟨hu, he⟩ := TorusChain.PieceCover.cover_turn k h
  refine ⟨he.trans ?_, TorusChain.PieceCover.contMDiffAt_cover k hu,
    TorusChain.PieceCover.preservesAt_cover k hu⟩
  exact Eq.symm (dif_pos h)

/-- The standard orientation of the plane, indexed by its dimension. -/
abbrev planeOrientation :
    Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  (std2.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation

/-- Renumbering along an equality of a number with itself changes no orientation. -/
theorem reindex_self {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ} (h : n = n)
    (o : Orientation ℝ M (Fin n)) : Orientation.reindex ℝ M (finCongr h) o = o := by
  rw [show finCongr h = Equiv.refl _ from Equiv.ext fun i => Fin.ext rfl, Orientation.reindex_refl]
  rfl

/-- A linear automorphism of the plane, renumbered, keeps the standard orientation exactly when
its determinant is positive. -/
theorem reindex_map_eq_iff (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :
    Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr h)
        (Orientation.map _ A planeOrientation) = planeOrientation ↔
      0 < LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [reindex_self]
  exact Orientation.map_eq_iff_det_pos planeOrientation A (Fintype.card_fin _)

/-- The differential of a self-map of a chain, as an endomorphism of the plane of the charts. -/
abbrev chartDeriv {g : ℕ} (f : ChainSpace g → ChainSpace g) (x : ChainSpace g) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡 2) (𝓡 2) f x

/-- A map preserves the orientation of a chain at `x` exactly when its differential there has
positive determinant in the charts. -/
theorem preservesAt_iff {g : ℕ} (f : ChainSpace g → ChainSpace g) (x : ChainSpace g) :
    (TorusChain.chartOrientation g).PreservesAt (TorusChain.chartOrientation g) f x ↔
      0 < LinearMap.det (chartDeriv f x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  constructor
  · rintro ⟨A, hA, h⟩
    let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
    have h2 := (reindex_map_eq_iff A' A.finrank_eq).1 h
    have e : (chartDeriv f x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ext fun v => (hA v).symm
    rw [e]
    exact h2
  · intro h
    refine ⟨(LinearMap.equivOfDetNeZero _ h.ne' :
      EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)), fun v => rfl, ?_⟩
    exact (reindex_map_eq_iff (LinearMap.equivOfDetNeZero _ h.ne') rfl).2 h

/-- The orientation of `StandardSurface g` is preserved exactly by the maps of positive
determinant in the charts, among those with invertible differentials. -/
theorem isPreservedBy_iff {g : ℕ} (f : ChainSpace g → ChainSpace g)
    (hf : ∀ x, LinearMap.det (chartDeriv f x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    (StandardSurface g).orientation.IsPreservedBy (StandardSurface g).orientation f ↔
      ∀ x, 0 < LinearMap.det (chartDeriv f x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  constructor
  · intro h x
    let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.equivOfDetNeZero _ (hf x)
    have e : (std2.map A).orientation = std2.orientation :=
      (h x (std2 : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
        (std2.map A : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) fun i => rfl).1 rfl
    exact (std2.orientation_comp_linearEquiv_eq_iff_det_pos A).1 e
  · intro h x b b' hb
    let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.equivOfDetNeZero _ (hf x)
    let c : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
    have e : (c.map A).orientation = c.orientation :=
      (c.orientation_comp_linearEquiv_eq_iff_det_pos A).2 (h x)
    have hb' : (c.map A) = b' := Module.Basis.eq_of_apply_eq fun i => (hb i).symm
    change c.orientation = std2.orientation ↔ _ = std2.orientation
    rw [← e, ← hb']
    rfl

/-- The group behind `M_g` consists of the diffeomorphisms that preserve the orientation of
`StandardSurface g`. -/
theorem mem_diffeoGroup_iff (g : ℕ) (f : ChainSpace g ≃ₜ ChainSpace g) :
    f ∈ Surface.diffeoGroup (TorusChain.chartOrientation g) ∅ ↔
      ContMDiff (𝓡 2) (𝓡 2) ∞ f ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ f.symm ∧
        (StandardSurface g).orientation.IsPreservedBy (StandardSurface g).orientation f := by
  have hb : (𝓡 2).boundary (ChainSpace g) = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, -⟩, -⟩
    have hd := fun x => (preservesAt_iff f x).1 (h3 x)
    exact ⟨h1, h2, (isPreservedBy_iff f fun x => (hd x).ne').2 hd⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨h1, h2, fun x => (preservesAt_iff f x).2 ?_⟩, ?_⟩, by simp [Homeomorph.preserving]⟩
    · refine (isPreservedBy_iff f (fun y => ?_)).1 h3 x
      have hinv := mfderiv_comp y ((h2 (f y)).mdifferentiableAt (by simp))
        ((h1 y).mdifferentiableAt (by simp))
      rw [f.symm_comp_self, mfderiv_id] at hinv
      have hc : (chartDeriv f.symm (f y) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
          (chartDeriv f y : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          LinearMap.id :=
        LinearMap.ext fun v => (DFunLike.congr_fun hinv v).symm
      intro h0
      have := congrArg LinearMap.det hc
      rw [LinearMap.det_comp, h0, mul_zero, LinearMap.det_id] at this
      exact zero_ne_one this
    · intro x hx
      exact absurd (hb ▸ hx) (notMem_empty x)

/-- The determinant of the derivative of a monomial map of the genus-one surface. -/
theorem det_mfderiv_chainHomeo (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (x : ChainSpace 1) :
    LinearMap.det (chartDeriv (chainHomeo A) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      ((A : Matrix (Fin 2) (Fin 2) ℤ).det : ℝ) := by
  rw [chartDeriv, (hasMFDerivAt_chainHomeo A x).mfderiv]
  exact det_lin _

/-- A monomial map of the genus-one surface belongs to the group exactly when its determinant
is positive. -/
theorem chainHomeo_mem_iff (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    chainHomeo A ∈ Surface.diffeoGroup (TorusChain.chartOrientation 1) ∅ ↔
      0 < (A : Matrix (Fin 2) (Fin 2) ℤ).det := by
  constructor
  · rintro ⟨⟨⟨-, -, h⟩, -⟩, -⟩
    have x : ChainSpace 1 := Classical.arbitrary _
    have := (preservesAt_iff _ x).1 (h x)
    rw [det_mfderiv_chainHomeo] at this
    exact_mod_cast this
  · intro h
    refine ⟨⟨⟨contMDiff_chainHomeo A, ?_, fun x => (preservesAt_iff _ x).2 ?_⟩, ?_⟩,
      by simp [Homeomorph.preserving]⟩
    · rw [chainHomeo_symm]
      exact contMDiff_chainHomeo _
    · rw [det_mfderiv_chainHomeo]
      exact_mod_cast h
    · intro x hx
      have hb : (𝓡 2).boundary (ChainSpace 1) = ∅ :=
        ModelWithCorners.Boundaryless.boundary_eq_empty
      exact absurd (hb ▸ hx) (notMem_empty x)

/-- Non-member: the reflection `(z, w) ↦ (z⁻¹, w)` of the genus-one surface is a diffeomorphism
outside the group. -/
theorem exists_diffeomorph_notMem :
    ∃ f : ChainSpace 1 ≃ₜ ChainSpace 1, ContMDiff (𝓡 2) (𝓡 2) ∞ f ∧
      ContMDiff (𝓡 2) (𝓡 2) ∞ f.symm ∧
      f ∉ Surface.diffeoGroup (TorusChain.chartOrientation 1) ∅ := by
  let A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
    ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩
  refine ⟨chainHomeo A, contMDiff_chainHomeo A, ?_, fun h => ?_⟩
  · rw [chainHomeo_symm]
    exact contMDiff_chainHomeo _
  · have := (chainHomeo_mem_iff A).1 h
    simp [A, Matrix.det_fin_two] at this

/-- The group `SL(2, ℤ)` embeds in `M_1`. -/
theorem exists_injective_monoidHom_one :
    ∃ φ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* mappingClassGroup 1, Injective φ := by
  let u : Matrix.SpecialLinearGroup (Fin 2) ℤ →* (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
   
      MonoidHom.toHomUnits
        { toFun := fun A => (A : Matrix (Fin 2) (Fin 2) ℤ)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
  have hdet : ∀ A, 0 < (u A : Matrix (Fin 2) (Fin 2) ℤ).det := fun A => by
    change 0 < (A : Matrix (Fin 2) (Fin 2) ℤ).det
    rw [A.det_coe]
    exact one_pos
  have hmul : ∀ A B, chainHomeo (A * B) = chainHomeo A * chainHomeo B := fun A B => by
    refine Homeomorph.ext fun x => ?_
    simp [chainHomeo, Homeomorph.mul_apply, map_mul]
  let ψ : Matrix.SpecialLinearGroup (Fin 2) ℤ →*
      Surface.diffeoGroup (TorusChain.chartOrientation 1) (∅ : Set (ChainSpace 1)) :=
    MonoidHom.mk' (fun A => ⟨chainHomeo (u A), (chainHomeo_mem_iff _).2 (hdet A)⟩)
      fun A B => Subtype.ext ((congrArg chainHomeo (map_mul u A B)).trans (hmul _ _))
  refine ⟨(QuotientGroup.mk' _).comp ψ, fun A B h => ?_⟩
  have h' : Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.diffeoGroup (TorusChain.chartOrientation 1) (∅ : Set (ChainSpace 1)))
      (((ψ B)⁻¹ * ψ A : _) : ChainSpace 1 ≃ₜ ChainSpace 1) 1 :=
    Surface.mem_smoothIsotopicToOne.1 (QuotientGroup.eq.1 h.symm)
  obtain ⟨F⟩ := h'.homotopic
  have e : (ψ B)⁻¹ * ψ A = ψ (B⁻¹ * A) := by rw [map_mul, map_inv]
  rw [e] at F
  have hhom : (Torus.monomialMap (u (B⁻¹ * A) : Matrix (Fin 2) (Fin 2) ℤ)).Homotopic
      (Torus.monomialMap 1) := by
    have h0 : ContinuousMap.Homotopic
        (((ψ (B⁻¹ * A) : _) : ChainSpace 1 ≃ₜ ChainSpace 1) : C(ChainSpace 1, ChainSpace 1))
        ((1 : ChainSpace 1 ≃ₜ ChainSpace 1) : C(ChainSpace 1, ChainSpace 1)) := ⟨F⟩
    have h1 := (ContinuousMap.Homotopic.refl
        (torusOneHomeo.symm : C(ChainSpace 1, Circle × Circle))).comp
      (h0.comp (ContinuousMap.Homotopic.refl
        (torusOneHomeo : C(Circle × Circle, ChainSpace 1))))
    convert h1 using 1 <;> refine ContinuousMap.ext fun p => ?_
    · change Torus.monomialMap _ p = torusOneHomeo.symm (chainHomeo (u (B⁻¹ * A)) (torusOneHomeo p))
      simp only [chainHomeo, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
      rw [Torus.monomialHomeo_apply]
    · simp [Torus.monomialMap]
  have h2 : (u (B⁻¹ * A) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := Torus.monomialMap_homotopic_iff.1 hhom
  have h3 : B⁻¹ * A = 1 := Subtype.ext h2
  exact (inv_mul_eq_one.1 h3).symm

/-- In the category of groups, `SL(2, ℤ)` maps injectively to `M_1`. -/
theorem exists_injective_hom_one :
    ∃ φ : GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) ℤ) ⟶ mappingClassGroup 1,
      Injective φ.hom := by
  obtain ⟨φ, hφ⟩ := exists_injective_monoidHom_one
  exact ⟨GrpCat.ofHom φ, hφ⟩

/-- `M_1` is not trivial. -/
theorem nontrivial_one : Nontrivial (mappingClassGroup 1) := by
  obtain ⟨φ, hφ⟩ := exists_injective_monoidHom_one
  have : Nontrivial (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
    ⟨⟨1, ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, fun h => by
      have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A 0 1) h
      simp at this⟩⟩
  exact hφ.nontrivial

/-- A translation of the genus-one surface is smooth. -/
theorem contMDiff_chainShift_left (t : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (⇑(chainShift t)) :=
  ContMDiff.comp (g := fun p : ℝ × ChainSpace 1 => chainShift p.1 p.2) (f := fun x => (t, x))
    contMDiff_chainShift (contMDiff_const.prodMk contMDiff_id)

/-- Translations of the genus-one surface are members. -/
theorem chainShift_mem (t : ℝ) :
    chainShift t ∈
      Surface.diffeoGroup (TorusChain.chartOrientation 1) (∅ : Set (ChainSpace 1)) := by
  have hb : (𝓡 2).boundary (ChainSpace 1) = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have h2 : ContMDiff (𝓡 2) (𝓡 2) ∞ (⇑(chainShift t).symm) :=
    (chainShift_symm t).symm ▸ contMDiff_chainShift_left (-t)
  have hd : ∀ x, 0 < LinearMap.det (chartDeriv (⇑(chainShift t)) x :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := fun x => by
    rw [chartDeriv, (hasMFDerivAt_chainShift t x).mfderiv]
    erw [ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_pos
  have h3 : (TorusChain.chartOrientation 1).Preserves (TorusChain.chartOrientation 1)
      (⇑(chainShift t)) := fun x => (preservesAt_iff (⇑(chainShift t)) x).2 (hd x)
  exact ⟨⟨⟨contMDiff_chainShift_left t, h2, h3⟩, fun x hx => absurd (hb ▸ hx) (notMem_empty x)⟩,
    by simp [Homeomorph.preserving]⟩

/-- A translation of the genus-one surface is joined to the identity by translations. -/
theorem mk_translation (h : chainShift (1 / 2) ∈
      Surface.diffeoGroup (TorusChain.chartOrientation 1) (∅ : Set (ChainSpace 1))) :
    (⟨chainShift (1 / 2), h⟩ :
      Surface.diffeoGroup (TorusChain.chartOrientation 1) (∅ : Set (ChainSpace 1))) ∈
      Surface.smoothIsotopicToOne (TorusChain.chartOrientation 1) ∅ := by
  rw [Surface.mem_smoothIsotopicToOne]
  refine ⟨fun s => chainShift ((1 - s) * (1 / 2)), fun s => chainShift_mem _, ?_, by simp, ?_⟩
  · exact ContMDiff.comp (g := fun p : ℝ × ChainSpace 1 => chainShift p.1 p.2)
      (f := fun p : ℝ × ChainSpace 1 => ((1 - p.1) * (1 / 2), p.2)) contMDiff_chainShift
      ((((contDiff_const.sub contDiff_id).mul contDiff_const).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)
  · refine Homeomorph.ext fun x => ?_
    simp [chainShift_eq, flatShift]

/-- The translation by half a turn in the first angle of the genus-one surface is a member other
than the identity, and its mapping class is trivial: translations are joined to the identity. -/
theorem exists_ne_one_mk_eq_one :
    ∃ τ : Surface.diffeoGroup (TorusChain.chartOrientation 1) (∅ : Set (ChainSpace 1)),
      τ ≠ 1 ∧ (QuotientGroup.mk τ : mappingClassGroup 1) = 1 := by
  refine ⟨⟨chainShift (1 / 2), chainShift_mem _⟩, fun h => ?_, (QuotientGroup.eq_one_iff _).2 ?_⟩
  · have h' := DFunLike.congr_fun (congrArg Subtype.val h) (torusOneHomeo (1, 1))
    have h1 := congrArg diffeoOne h'
    rw [chainShift_eq] at h1
    simp only [comp_apply, Diffeomorph.apply_symm_apply] at h1
    have h2 : ((1 / 2 : ℝ) : T) = 0 := by simpa [flatShift] using congrArg Prod.fst h1
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
    rw [zsmul_eq_mul, mul_one] at hn
    have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
    omega
  · exact mk_translation _

/-- No marked points: the translation by half a turn in the first angle, which fixes no point,
represents a mapping class of `Σ_1`, the trivial one. -/
theorem exists_mk_translation_eq_one :
    ∃ hf, (QuotientGroup.mk ⟨torusOneHomeo.symm.trans
      ((Homeomorph.mulLeft (-1, 1)).trans torusOneHomeo), hf⟩ : mappingClassGroup 1) = 1 := by
  have e : torusOneHomeo.symm.trans
      ((Homeomorph.mulLeft ((-1, 1) : Circle × Circle)).trans torusOneHomeo) =
        chainShift (1 / 2) := by
    refine Homeomorph.ext fun x => diffeoOne.injective ?_
    obtain ⟨p, rfl⟩ := TorusChain.One.torusOne_bijective.2 x
    simp only [Homeomorph.trans_apply, ← TorusChain.One.torusOneHomeo_apply,
      Homeomorph.symm_apply_apply]
    rw [chainShift_eq]
    simp only [comp_apply, TorusChain.One.torusOneHomeo_apply]
    refine (TorusChain.One.diffeoOne_torusOne _).trans (Eq.symm ?_)
    refine (diffeoOne.apply_symm_apply _).trans ?_
    rw [TorusChain.One.diffeoOne_torusOne]
    refine Prod.ext ?_ (by simp [flatShift, TorusChain.Atlas.toY2])
    apply (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective
    simp [flatShift, TorusChain.Atlas.toY2, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_add, AddCircle.toCircle_apply_mk, mul_comm]
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
    exact Circle.ext (by simp [Complex.exp_pi_mul_I])
  simp only [e]
  refine ⟨chainShift_mem _, (QuotientGroup.eq_one_iff _).2 ?_⟩
  exact mk_translation _

/-- Orientation is kept: the reflection `(z, w) ↦ (z⁻¹, w)` of `Σ_1` represents no element of
order at most two of `M_1`, in fact no element at all. -/
theorem not_exists_mk_reflection_sq_eq_one :
    ¬∃ hf, (QuotientGroup.mk ⟨torusOneHomeo.symm.trans
      (((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)).trans torusOneHomeo), hf⟩ :
        mappingClassGroup 1) ^ 2 = 1 := by
  rintro ⟨hf, -⟩
  let A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
    ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩
  have e : torusOneHomeo.symm.trans
      (((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)).trans torusOneHomeo) =
        chainHomeo A := by
    refine Homeomorph.ext fun x => ?_
    simp only [chainHomeo, Homeomorph.trans_apply, Torus.monomialHomeo_apply]
    congr 1
    exact Prod.ext (by simp [A, Torus.monomialMap]) (by simp [A, Torus.monomialMap])
  have := (chainHomeo_mem_iff A).1 (e ▸ hf)
  simp [A, Matrix.det_fin_two] at this

end StandardSurfaceSanity

end
