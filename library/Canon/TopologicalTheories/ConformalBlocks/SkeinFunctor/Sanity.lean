/-
Tests for the modular functor of a modular category and the skein modular functor of SU(N).
-/
import Canon.Bordism.ModularFunctor.Sanity
import Canon.TopologicalTheories.ConformalBlocks.Labels.Sanity
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Homfly.SUNSkein.Sanity
import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.HandleToy
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PoleDiscs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.DiscLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleLagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleSpace
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.DecoratedSphere
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.DiscChange
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.HalfTurn
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.HandleCoupon
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.HandleFigureMotion
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.HandleSeam
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.HandleStrands
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.LabelObjects
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.LabelChoices
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.LevelColours
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.MorphismComposition
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.MorphismUnion
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.PoleArc
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.RescaledGlueing
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.SideSpace
import Canon.Lemmas.QuantumSl2.VerlindePositivity
import Canon.ReshetikhinTuraev.GraphTQFT.Sanity
import Canon.TensorCat.AdditiveCompletion.Sanity
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Tests: the skein modular functor

* The parameters: `q` is a primitive root of unity of order `N + K`, `x ^ N = s⁻¹`, a kink of one
  strand is `exp(2πi h)` for the weight `h` of the first fundamental representation, for
  `N = 2`, `K = 1` they are `exp(πi/3)` and `exp(-πi/6)`, and in the category the braiding `σ` of
  a point satisfies `q^(1/2N) σ - q^(-1/2N) σ⁻¹ = q^(1/2) - q^(-1/2)`.
* The objects of the labels are pairwise not isomorphic and are isomorphic to the duals of those
  of the dual labels, each isomorphism a multiple of any other.
* Every label has a diagram with Young idempotent, `λ†` has the dual diagram and the
  distinguished label has the unit object.
* Every marked surface has framing vectors; a decorated surface has positive points at the kept
  marked points, framed along the rays and with the given colours.  Disjoint unions and reversals
  of marked surfaces give those of decorated surfaces, and a handle carries the Lagrangian
  subspace to that of the glued surface.  The sphere with its poles marked is computed.
* The opened disc has the lengths between `1` and `2` and keeps the circle of radius `2`; the
  coordinates about the arc are conjugated on the second branch.
* A disc about a pole is a marked disc, its conjugate is none; the discs about the two poles are
  glueing discs.  Every glueing has discs, they are unique up to isotopy through such discs, and
  they determine the map of rays on the images of the plane.
* Every glueing has a handle, and the glueing of a functor of the construction is by handles; a
  handle joins its two points at the top and meets there with conjugation only; in every handle
  the arc continues the vertical ribbons of the two points, and two handles of one glueing are
  compared by a homeomorphism which carries the one figure to the other.  Over the discs about the
  poles both strands rise.
* The unit cylinder is the cobordism of an identity; a gluing of cobordisms of two morphisms has
  the weight of the cobordism of their composite, on a torus `1` for two weights `0`.
* A modular functor isomorphic to one of the construction is one, so one with the glueing
  isomorphisms rescaled by a symmetric non-zero scalar per label is one; the torus and the
  spheres have the state spaces of MF4, MF5 and the number of labels.
* A cobordism of a morphism of the sphere with two poles need not be one of the identity.
* The coupon of the arc between the poles joins the strands and lies across the framing; seen
  from the side it is right-handed.
* At `SU(3)`, level one, the twist of the first fundamental label is `exp(2πi/3)`, and no functor
  of the construction colours every label by that one object.
* The morphism of weight `1` of the empty surface has the cobordism of weight `-1`, not that of
  weight `1`; the cobordisms of the morphisms of an empty surface are empty.
* A functor of the construction needs a modular category and a square root of its dimension; the
  dimension of the skein category of a skein functor is a positive real number.
* A morphism of weight `n` of the empty surface acts by the anomaly to the power `-n`, so the
  functor of rank one needs a category without anomaly.
-/

noncomputable section

namespace FarTopology.ConformalBlocks.SkeinFunctorTest

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff

/-- The square of `s` is a primitive root of unity of order `N + K`. -/
theorem isPrimitiveRoot_levelParameter_sq {N K : ℕ} (h : 0 < N + K) :
    IsPrimitiveRoot ((levelParameter N K : ℂ) ^ 2) (N + K) := by
  have h2 : (levelParameter N K : ℂ) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I / ((N + K : ℕ) : ℂ)) := by
    simp only [levelParameter, Units.val_mk0, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h2]
  exact Complex.isPrimitiveRoot_exp _ (by omega)

/-- The framing parameter is an `N`th root of `s⁻¹`. -/
theorem levelFraming_pow {N : ℕ} (K : ℕ) (hN : N ≠ 0) :
    (levelFraming N K : ℂ) ^ N = (levelParameter N K : ℂ)⁻¹ := by
  simp only [levelFraming, levelParameter, Units.val_mk0, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  field_simp

/-- A positive kink of a strand is `exp(2πi h)`, with `h = (N² - 1) / (2N(N + K))`. -/
theorem kink_eq {N : ℕ} (K : ℕ) (hN : N ≠ 0) :
    (levelFraming N K : ℂ) * (levelParameter N K : ℂ) ^ N =
      Complex.exp (2 * Real.pi * Complex.I *
        (((N : ℂ) ^ 2 - 1) / (2 * N * (N + K)))) := by
  simp only [levelFraming, levelParameter, Units.val_mk0, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have h1 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h2 : (N : ℂ) + K ≠ 0 := by exact_mod_cast (by omega : N + K ≠ 0)
  field_simp
  ring

/-- The parameters of `SU(2)` at level one. -/
theorem parameters_two_one :
    (levelParameter 2 1 : ℂ) = Complex.exp (Real.pi * Complex.I / 3) ∧
      (levelFraming 2 1 : ℂ) = Complex.exp (-(Real.pi * Complex.I) / 6) := by
  constructor <;> simp only [levelParameter, levelFraming, Units.val_mk0] <;> norm_num

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The diagram of a label has a Young idempotent at the parameters of the level, so its object
is the point with this diagram. -/
theorem diagram_mem_completionLabels (a : LevelLabel hN K) :
    a.diagram ∈ Homfly.completionLabels (levelParameter N K) := by
  intro j hj hlt
  obtain ⟨h1, h2⟩ := LevelLabel.Test.diagram_mem_admissible a
  have hjK : j < N + K := by omega
  set θ : ℝ := Real.pi / (N + K)
  have hNK : (0 : ℝ) < N + K := by positivity
  have hθ : 0 < θ := div_pos Real.pi_pos hNK
  have hv : (levelParameter N K : ℂ) = Complex.exp (θ * Complex.I) := by
    simp only [levelParameter, Units.val_mk0, θ]
    congr 1
    push_cast
    ring
  have hsin : ∀ m : ℕ, 0 < m → m < N + K → 0 < Real.sin (m * θ) := fun m hm hm' =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast hm) hθ) (by
      have : (m : ℝ) < N + K := by exact_mod_cast hm'
      calc (m : ℝ) * θ < (N + K : ℝ) * θ := by gcongr
        _ = Real.pi := by simp only [θ]; field_simp)
  have h0 : Real.sin θ ≠ 0 := by simpa using (hsin 1 one_pos (by omega)).ne'
  rw [QuantumGroup.qInt_eq_sin_div_sin _ θ hv h0]
  refine Complex.ofReal_ne_zero.2 (div_ne_zero ?_ h0)
  exact_mod_cast (hsin j hj hjK).ne'

/-- The diagram of the dual label is the dual diagram. -/
theorem diagram_dual (a : LevelLabel hN K) :
    (LabelSet.dual a).diagram = YoungDiagram.sunDual N a.diagram := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen (μ := (LabelSet.dual a).diagram),
    LevelLabel.Test.rowLen_diagram]
  simp only [YoungDiagram.sunDual, ← YoungDiagram.mem_cells, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range]
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    LevelLabel.Test.rowLen_diagram]
  have hsum : (LabelSet.dual a).rowLength i + a.rowLength (N - 1 - i) = a.rowLength 0 := by
    simp only [LevelLabel.rowLength]
    rw [← Equiv.sum_comp Fin.revPerm fun k : Fin (N - 1) =>
      if i ≤ (k : ℕ) then ((LabelSet.dual a).weight.1 k).toNat else 0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (LabelSet.dual a).weight.1 (Fin.revPerm k) = a.weight.1 k :=
      congrArg a.weight.1 (Fin.rev_rev k)
    rw [hk]
    simp only [Fin.revPerm_apply, Fin.val_rev, Nat.zero_le, if_true]
    split_ifs <;> omega
  have hz : N ≤ i → (LabelSet.dual a).rowLength i = 0 := fun h =>
    Finset.sum_eq_zero fun k _ => if_neg (by omega)
  rcases Nat.lt_or_ge i N with h | h
  · constructor
    · intro hj
      exact ⟨⟨h, by omega⟩, by omega⟩
    · rintro ⟨⟨-, hj⟩, hn⟩
      omega
  · have := hz h
    constructor
    · omega
    · rintro ⟨⟨hi, -⟩, -⟩
      omega

/-- The framing parameter is a primitive root of unity of order `2N(N + K)`. -/
theorem isPrimitiveRoot_levelFraming {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    IsPrimitiveRoot (levelFraming N K) (2 * N * (N + K)) :=
  (QuantisationTheory.SkeinFunctor.isPrimitiveRoot_levelFraming hN K).1

/-- **The relation of Andersen–Ueno's Hecke algebra holds in the category**: with
`q^(1/2N) = exp(πi/(N(N+K)))` and `q^(1/2) = exp(πi/(N+K))` the braiding `σ` of the upward point
has `q^(1/2N) σ - q^(-1/2N) σ⁻¹ = q^(1/2) - q^(-1/2)`. -/
theorem hecke_relation (N K : ℕ) :
    let P : Homfly.SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K) :=
      Homfly.SUNSkeinCategory.Test.point _ _
    Complex.exp (Real.pi * Complex.I / (N * (N + K))) • (β_ P P).hom -
        Complex.exp (-(Real.pi * Complex.I) / (N * (N + K))) • (β_ P P).inv =
      (Complex.exp (Real.pi * Complex.I / (N + K)) -
        Complex.exp (-(Real.pi * Complex.I) / (N + K))) • 𝟙 (P ⊗ P) := by
  intro P
  have h : (↑(levelFraming N K)⁻¹ : ℂ) • (β_ P P).hom - (levelFraming N K : ℂ) • (β_ P P).inv =
      ((levelParameter N K : ℂ) - (↑(levelParameter N K)⁻¹ : ℂ)) • 𝟙 (P ⊗ P) := by
    have h0 := Homfly.SUNSkeinCategory.Test.crossing_completion _ _ _
      (Homfly.CouponSkeinCategory.crossing_point (k := ℂ) (N := N) (levelFraming N K)
        (levelParameter N K))
    have h1 := congrArg (Homfly.sunNegligibleIdeal ℂ N (levelFraming N K)
      (levelParameter N K)).quotientFunctor.map h0
    simp only [Functor.map_sub, CategoryTheory.Functor.map_smul,
      CategoryTheory.Functor.map_id] at h1
    apply ObjectProperty.hom_ext
    exact h1
  have e1 : (↑(levelFraming N K)⁻¹ : ℂ) = Complex.exp (Real.pi * Complex.I / (N * (N + K))) := by
    rw [Units.val_inv_eq_inv_val, levelFraming, Units.val_mk0, ← Complex.exp_neg, neg_div, neg_neg]
  have e2 : (↑(levelParameter N K)⁻¹ : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (N + K)) := by
    rw [Units.val_inv_eq_inv_val, levelParameter, Units.val_mk0, ← Complex.exp_neg, neg_div]
  rw [e1, e2] at h
  exact h

/-- The object of the distinguished label is the unit. -/
theorem colour_one :
    Homfly.SUNSkeinCategory.young (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K)
        (LabelSet.one : LevelLabel hN K).diagram =
      𝟙_ (Homfly.SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K)) := by
  rw [LevelLabel.Test.diagram_one]
  exact Homfly.SUNSkeinCategory.Test.young_bot _ _

/-- **The isomorphisms of labels**: the object of a label is isomorphic to the dual of that of the
dual label, and any two such isomorphisms differ by a non-zero scalar, so the choice is a scalar
for each label. -/
theorem labelIso_exists_unique (hK : 1 ≤ K) (a : LevelLabel hN K) :
    let C := Homfly.SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K)
    let col : LevelLabel hN K → TensorCat.additiveCompletion C := fun b =>
      (TensorCat.additiveCompletion.embedding C).obj
        (Homfly.SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) b.diagram)
    Nonempty (col a ≅ (col (LabelSet.dual a))ᘁ) ∧
      ∀ φ ψ : col a ≅ (col (LabelSet.dual a))ᘁ, ∃ t : ℂ, t ≠ 0 ∧ ψ.hom = t • φ.hom :=
  ⟨QuantisationTheory.SkeinFunctor.nonempty_levelColour_iso_dual hK a,
    fun φ ψ => QuantisationTheory.SkeinFunctor.exists_smul_eq_of_isSimpleObject
      (QuantisationTheory.SkeinFunctor.isSimpleObject_levelColour hK a) φ ψ⟩

/-- Different labels have objects which are not isomorphic. -/
theorem colour_injective (hK : 1 ≤ K) {a b : LevelLabel hN K}
    (i : QuantisationTheory.SkeinFunctor.levelColour a ≅
      QuantisationTheory.SkeinFunctor.levelColour b) : a = b :=
  QuantisationTheory.SkeinFunctor.eq_of_iso_levelColour hK i

/-- Every marked surface has framing vectors. -/
theorem nonempty_surfaceDecoration (S : MarkedSurface) : Nonempty (SurfaceDecoration S) := by
  refine ⟨fun p => Classical.choice ?_⟩
  induction S.ray p using Module.Ray.ind with
  | h v hv => exact ⟨⟨v, hv, rfl⟩⟩

/-- The points of a decorated surface are the kept marked points, all positive. -/
theorem decorate_marks {C : Type} {S : MarkedSurface} (δ : SurfaceDecoration S)
    (col : S.points → C) (kept : Set S.points) :
    MarkedPoint.pt '' (δ.decorate col kept).marks = Subtype.val '' kept ∧
      ∀ m ∈ (δ.decorate col kept).marks, m.positive = true :=
  ⟨image_image _ _ _, fun _ ⟨_, _, hm⟩ => hm ▸ rfl⟩

/-- A point of a decorated surface is framed along the ray of the marked point under it and has
its colour. -/
theorem decorate_mem {C : Type} {S : MarkedSurface} (δ : SurfaceDecoration S)
    (col : S.points → C) (kept : Set S.points) (p : S.points) (hp : p ∈ kept) :
    ∃ m ∈ (δ.decorate col kept).marks, m.pt = (p : S.surface.carrier) ∧ m.colour = col p ∧
      ∃ h : (m.vec : EuclideanSpace ℝ (Fin 2)) ≠ 0,
        rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) m.vec h = S.ray p :=
  ⟨δ.mark col p, mem_image_of_mem _ hp, rfl, rfl, (δ p).2⟩

/-- The Lagrangian of the decorated surface holds the classes of the Lagrangian subgroup and is
spanned by them. -/
theorem decorate_lagrangian {C : Type} {S : MarkedSurface} (δ : SurfaceDecoration S)
    (col : S.points → C) (kept : Set S.points) :
    (∀ a ∈ S.lagrangian, intClassMap S.surface.carrier 1 a ∈ (δ.decorate col kept).lagrangian) ∧
      ∀ W : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1),
        (∀ a ∈ S.lagrangian, intClassMap S.surface.carrier 1 a ∈ W) →
          (δ.decorate col kept).lagrangian ≤ W :=
  ⟨fun _ ha =>
    show _ ∈ Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian) from
      Submodule.subset_span (mem_image_of_mem _ ha),
    fun W hW => show Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian) ≤ W from
      Submodule.span_le.2 (image_subset_iff.2 hW)⟩

/-- The sphere with its two poles marked becomes the sphere with two positive points, framed by
the images of `1` under the discs about them; without a pole, one point is left. -/
theorem decorate_twoSphere {C : Type} (δ : SurfaceDecoration PoleDiscs.twoSphere)
    (col : PoleDiscs.twoSphere.points → C) :
    ((δ.decorate col univ).marks.ncard = 2 ∧
      (∃ m ∈ (δ.decorate col univ).marks, m.pt = PoleDiscs.poleDisc RoundSphere.pos 0 ∧
        m.positive = true ∧ m.colour = col PoleDiscs.northPoint ∧ ∃ c : ℝ, 0 < c ∧
          (m.vec : EuclideanSpace ℝ (Fin 2)) =
            c • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (PoleDiscs.poleDisc RoundSphere.pos) 0 (1 : ℂ)) ∧
      (∃ m ∈ (δ.decorate col univ).marks, m.pt = PoleDiscs.poleDisc RoundSphere.neg 0 ∧
        m.positive = true ∧ m.colour = col PoleDiscs.southPoint ∧ ∃ c : ℝ, 0 < c ∧
          (m.vec : EuclideanSpace ℝ (Fin 2)) =
            c • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (PoleDiscs.poleDisc RoundSphere.neg) 0 (1 : ℂ))) ∧
      (δ.decorate col {PoleDiscs.southPoint}).marks.ncard = 1 :=
  ⟨QuantisationTheory.SkeinFunctor.exists_mark_twoSphere δ col,
    (congrArg Set.ncard (image_singleton (f := δ.mark col))).trans (ncard_singleton _)⟩

section Operations

open QuantisationTheory.SkeinFunctor (markData)

variable {C Λ : Type} (δ : ∀ S, SurfaceDecoration S) (col : Λ → C)

/-- A disjoint union becomes the disjoint union of the decorated surfaces: the same points, rays,
signs and colours and the same Lagrangian subspace. -/
theorem decorationOf_sum (X Y : Labeled Λ) :
    markData '' (decorationOf δ col (X.sum Y)).marks =
        markData '' ((decorationOf δ col X).sum (decorationOf δ col Y)).marks ∧
      (decorationOf δ col (X.sum Y)).lagrangian =
        ((decorationOf δ col X).sum (decorationOf δ col Y)).lagrangian :=
  ⟨QuantisationTheory.SkeinFunctor.image_decorationOf_sum_marks X Y,
    QuantisationTheory.SkeinFunctor.decorationOf_lagrangian_sum X Y⟩

/-- A reversed marked surface becomes the reversed surface with the same rays, positive again, and
the same Lagrangian subspace; other framing vectors give the same rays. -/
theorem decorate_opposite {S : MarkedSurface} (δ : SurfaceDecoration S)
    (δ' : SurfaceDecoration S.opposite) (col : S.points → C) (kept : Set S.points) :
    (δ'.decorate col kept).surface = S.surface.reverse ∧
      markData '' (δ'.decorate col kept).marks = markData '' (δ.decorate col kept).marks ∧
      (δ'.decorate col kept).lagrangian = (δ.decorate col kept).lagrangian :=
  QuantisationTheory.SkeinFunctor.decorate_opposite δ δ' col kept

/-- Glueing: a handle carries the Lagrangian subspace of the decorated surface forwards to that
of the glued one and that of the glued one back. -/
theorem handle_lagrangian {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {G : S.Glueing p q c S'} {W : BordismB S.surface S'.surface}
    {P Q : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → W.carrier}
    (h : IsHandleMap G W P Q j) (δ : SurfaceDecoration S) (δ' : SurfaceDecoration S')
    (col : S.points → C) (col' : S'.points → C) :
    W.pushLagrangian (δ.decorate col univ).lagrangian = (δ'.decorate col' univ).lagrangian ∧
      W.pullLagrangian (δ'.decorate col' univ).lagrangian = (δ.decorate col univ).lagrangian :=
  ⟨h.pushLagrangian_eq, h.pullLagrangian_eq⟩

end Operations

/-- The opened disc sends the length `ρ` to `1 + ρ / 2`. -/
theorem norm_openDisc {z : ℂ} (hz : z ≠ 0) : ‖openDisc z‖ = 1 + ‖z‖ / 2 := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [openDisc, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- Values of the opened disc: the circle of radius `2` is kept, and `i` goes to `3i/2`. -/
theorem openDisc_values : openDisc 2 = 2 ∧ openDisc Complex.I = (3 / 2 : ℂ) * Complex.I := by
  constructor <;> simp [openDisc]
  norm_num

/-- The coordinates about the arc read the second branch downwards and conjugated. -/
theorem arcMap_values :
    arcMap (fun (t : ℝ) (z : ℂ) => (t, z)) id id (1 / 2, Complex.I) = (1 / 2, Complex.I) ∧
      arcMap (fun (t : ℝ) (z : ℂ) => (t, z)) id id (3 / 2, Complex.I) = (1 / 2, -Complex.I) := by
  constructor <;> simp [arcMap] <;> norm_num

section Empty

variable (δ : ∀ S, SurfaceDecoration S)

/-- The labels of `sl(2)` at level one in the empty surface. -/
def emptyLabeled : Labeled (LevelLabel (le_refl 2) 1) :=
  ⟨MarkedSurface.empty, fun _ => LabelSet.one⟩

instance : IsEmpty emptyLabeled.toMarkedSurface.surface.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)

/-- The identity class of the empty surface with an integer. -/
def emptyMorphism (n : ℤ) : emptyLabeled ⟶ emptyLabeled :=
  ⟨⟨Morphism.oneClass MarkedSurface.empty, n⟩, (𝟙 emptyLabeled :).2⟩

instance (col : LevelLabel (le_refl 2) 1 → FGModuleCat.{0} ℂ) :
    IsEmpty (decorationOf δ col emptyLabeled).surface.carrier :=
  inferInstanceAs (IsEmpty emptyLabeled.toMarkedSurface.surface.carrier)

/-- The morphism of weight `1` has the cylinder of weight `-1` and not that of weight `1`. -/
theorem isMorphismCobordism_weight (col : LevelLabel (le_refl 2) 1 → FGModuleCat.{0} ℂ) :
    IsMorphismCobordism δ col (emptyMorphism 1) (DecoratedCobordism.ofIsEmpty _ _ (-1)) ∧
      ¬ IsMorphismCobordism δ col (emptyMorphism 1) (DecoratedCobordism.ofIsEmpty _ _ 1) := by
  refine ⟨⟨rfl, ?_⟩, fun h => ?_⟩
  swap
  · have h1 : (1 : ℤ) = -1 := h.1
    omega
  obtain ⟨h, hh⟩ := Quot.exists_rep (Morphism.oneClass MarkedSurface.empty)
  exact ⟨h, hh, DecoratedCobordism.isMappingCylinder_ofIsEmpty _ _ _⟩

end Empty

section Cobordisms

universe v

variable {C : Type v} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {Λ : Type}
  {δ : ∀ S, SurfaceDecoration S} {col : Λ → C}

/-- The unit cylinder is the cobordism of the identity. -/
theorem exists_isMorphismCobordism_id (X : Labeled Λ) :
    ∃ M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col X),
      M.IsMappingCylinder (Diffeomorph.refl _ X.toMarkedSurface.surface.carrier _) ∧
        IsMorphismCobordism δ col (𝟙 X) M :=
  QuantisationTheory.SkeinFunctor.exists_isMorphismCobordism_id X

/-- Composition: a gluing of cobordisms of `f` and `g` has the weight of those of `f ≫ g`, so the
Maslov index of the gluing is minus Wall's index of the composition. -/
theorem weight_gluing {X Y Z : Labeled Λ} {f : X ⟶ Y} {g : Y ⟶ Z}
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    {N : DecoratedCobordism (decorationOf δ col Y) (decorationOf δ col Z)}
    {P W : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Z)}
    (hM : IsMorphismCobordism δ col f M) (hN : IsMorphismCobordism δ col g N)
    (hP : IsMorphismCobordism δ col (f ≫ g) P) (hW : M.IsGluing N W) : W.weight = P.weight :=
  QuantisationTheory.SkeinFunctor.weight_eq_of_isGluing_isMorphismCobordism hM hN hP hW

/-- Disjoint union: the weights of the cobordisms add, as in a disjoint union of cobordisms. -/
theorem weight_sum {X X' Y Y' : Labeled Λ} {f : X ⟶ Y} {g : X' ⟶ Y'} {k : X.sum X' ⟶ Y.sum Y'}
    (hk : k.toMorphism = Morphism.sum f.toMorphism g.toMorphism)
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    {N : DecoratedCobordism (decorationOf δ col X') (decorationOf δ col Y')}
    {U : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col X'))
      ((decorationOf δ col Y).sum (decorationOf δ col Y'))}
    (hM : IsMorphismCobordism δ col f M) (hN : IsMorphismCobordism δ col g N)
    (hU : M.IsDisjointUnion N U) : U.weight = -k.toMorphism.weight :=
  QuantisationTheory.SkeinFunctor.weight_of_isDisjointUnion hM hN hU hk

/-- Disjoint union: side by side two cobordisms of morphisms are the cylinder of the union of
their diffeomorphisms with the sum of the weights. -/
theorem sum_isMappingCylinder {X X' Y Y' : Labeled Λ} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    {N : DecoratedCobordism (decorationOf δ col X') (decorationOf δ col Y')}
    (hM : IsMorphismCobordism δ col f M) (hN : IsMorphismCobordism δ col g N) :
    ∃ (h : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface)
      (h' : Morphism.MarkedDiffeo X'.toMarkedSurface Y'.toMarkedSurface),
      Quot.mk _ h = f.toMorphism.isotopyClass ∧ Quot.mk _ h' = g.toMorphism.isotopyClass ∧
      ∀ K : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col X'))
          ((decorationOf δ col Y).sum (decorationOf δ col Y')),
        K.weight = -(f.toMorphism.weight + g.toMorphism.weight) →
          DecoratedCobordism.IsMappingCylinder (ClosedOrientedManifold.sumCongr h.1 h'.1)
            { K with weight := 0 } → M.IsDisjointUnion N K :=
  QuantisationTheory.SkeinFunctor.exists_isDisjointUnion_sumCongr hM hN

/-- The cobordisms of a morphism of the empty surface are empty. -/
theorem isEmpty_of_isMorphismCobordism {X Y : Labeled Λ} {f : X ⟶ Y}
    (hY : IsEmpty Y.toMarkedSurface.surface.carrier)
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    (h : IsMorphismCobordism δ col f M) : IsEmpty M.toBordismB.carrier := by
  obtain ⟨-, -, -, ψ, -⟩ := h
  have : IsEmpty (decorationOf δ col Y).surface.carrier := hY
  exact Function.isEmpty fun v => (ψ v).2

open QuantisationTheory.SkeinFunctor in
/-- On the torus two morphisms of weight `0` between three Lagrangian subgroups have cobordisms
which glue to weight `1`, and this is the weight of the cobordism of their composite. -/
theorem exists_torus_composite (a : C) :
    ∃ (X Y Z : Labeled Unit) (f : X ⟶ Y) (g : Y ⟶ Z)
      (M : DecoratedCobordism (decorationOf rayVectors (fun _ => a) X)
        (decorationOf rayVectors (fun _ => a) Y))
      (N : DecoratedCobordism (decorationOf rayVectors (fun _ => a) Y)
        (decorationOf rayVectors (fun _ => a) Z))
      (W : DecoratedCobordism (decorationOf rayVectors (fun _ => a) X)
        (decorationOf rayVectors (fun _ => a) Z)),
      IsMorphismCobordism rayVectors (fun _ => a) f M ∧
        IsMorphismCobordism rayVectors (fun _ => a) g N ∧ M.IsGluing N W ∧
        M.weight = 0 ∧ N.weight = 0 ∧ W.weight = 1 ∧ (f ≫ g).toMorphism.weight = -1 :=
  exists_isGluing_originTorus a

/-- Framing vectors chosen by the rays alone. -/
def rayVector (S : MarkedSurface) : SurfaceDecoration S := fun p =>
  ⟨(S.ray p).someVector, (S.ray p).someVector_ne_zero, (S.ray p).someVector_ray⟩

open Manifold.FlatTorus in
/-- The identity morphism of weight `0` between tori with two Lagrangian subgroups. -/
def torusStep {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L) (hL' : flatTorus.IsCupLagrangian L') :
    (Labeled.mk (originTorus hL) (fun _ => ()) : Labeled Unit) ⟶
      Labeled.mk (originTorus hL') fun _ => () :=
  ⟨⟨Quot.mk _ (originTorusRefl hL hL'), 0⟩, fun _ _ _ => rfl⟩

/-- The cobordisms of the composite of the identities of weight `0` of the tori with the lines
`a`, `b` and `a + b` have the weight `1`. -/
theorem torus_composite_weight (a : C)
    {P : DecoratedCobordism
      (decorationOf rayVector (fun _ => a) (Labeled.mk
        (originTorus isIntegralLagrangian_flatTorus_span_windingClassOne)
          fun _ => ()))
      (decorationOf rayVector (fun _ => a) (Labeled.mk (originTorus
        isIntegralLagrangian_flatTorus_span_windingClassOne_add_windingClassTwo)
          fun _ => ()))}
    (hP : IsMorphismCobordism rayVector (fun _ : Unit => a)
      (torusStep isIntegralLagrangian_flatTorus_span_windingClassOne
          isIntegralLagrangian_flatTorus_span_windingClassTwo ≫
        torusStep isIntegralLagrangian_flatTorus_span_windingClassTwo
          isIntegralLagrangian_flatTorus_span_windingClassOne_add_windingClassTwo)
      P) : P.weight = 1 := by
  rw [hP.1]
  exact (congrArg (fun m => -m.weight) ((Morphism.comp_originTorusRefl 0 0).trans rfl)).trans rfl

/-- **The class of the morphism matters**: some morphism of weight `0` of the sphere with two
marked poles has a cobordism which is none of the identity. -/
theorem exists_cobordism_not_of_id (a : C) :
    ∃ (δ : ∀ S, SurfaceDecoration S)
      (f : (Labeled.mk PoleDiscs.twoSphere fun _ => () : Labeled Unit) ⟶
        Labeled.mk PoleDiscs.twoSphere fun _ => ())
      (M : DecoratedCobordism
        (decorationOf δ (fun _ : Unit => a) (Labeled.mk PoleDiscs.twoSphere fun _ => ()))
        (decorationOf δ (fun _ : Unit => a) (Labeled.mk PoleDiscs.twoSphere fun _ => ()))),
      f.toMorphism.weight = 0 ∧ IsMorphismCobordism δ (fun _ : Unit => a) f M ∧
        ¬ IsMorphismCobordism δ (fun _ : Unit => a)
          (𝟙 (Labeled.mk PoleDiscs.twoSphere fun _ => ())) M :=
  let ⟨δ, M, hM, hM'⟩ := QuantisationTheory.SkeinFunctor.exists_isMorphismCobordism_halfTurn a
  ⟨δ, QuantisationTheory.SkeinFunctor.halfTurnHom, M, rfl, hM, hM'⟩

end Cobordisms

section Construction

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] [Linear ℂ C] {Λ : Type} [LabelSet Λ] [Finite Λ]
  {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ} {col : Λ → C} {V : BordismB.ModularFunctor Λ}

/-- The construction needs a modular category and a square root of its dimension. -/
theorem isModular_and_sq_of_isTuraevModularFunctor (h : IsTuraevModularFunctor θ D col V) :
    TensorCat.IsModular ℂ θ ∧ D ^ 2 = TensorCat.premodularDim ℂ θ := by
  obtain ⟨obj, map, m, η, hZ, -⟩ := h
  obtain ⟨T, -, ⟨z, hz⟩, -⟩ := hZ.2.2 (ReshetikhinTuraev.GraphTQFTTest.voidSphere C 0)
    DecoratedCobordismTest.connectedSpace_sphereThree
  exact ⟨hz.1.1, hz.2.1⟩

/-- The colour of a label is isomorphic to the dual of that of the dual label, and for a simple
colour the isomorphism is one non-zero scalar for the label. -/
theorem labelIso_of_isTuraevModularFunctor (h : IsTuraevModularFunctor θ D col V) (μ : Λ) :
    Nonempty (col μ ≅ (col (LabelSet.dual μ))ᘁ) ∧ (IsSimpleObject ℂ (col μ) →
      ∀ φ ψ : col μ ≅ (col (LabelSet.dual μ))ᘁ, ∃ t : ℂ, t ≠ 0 ∧ ψ.hom = t • φ.hom) := by
  obtain ⟨obj, map, m, η, -, δ, e, φ, -⟩ := h
  exact ⟨⟨φ μ⟩, fun hs f g => QuantisationTheory.SkeinFunctor.exists_smul_eq_of_isSimpleObject hs f g⟩

/-- With another number than a square root of the dimension there is no functor. -/
theorem not_isTuraevModularFunctor_of_sq_ne (hD : D ^ 2 ≠ TensorCat.premodularDim ℂ θ) :
    ¬ IsTuraevModularFunctor θ D col V :=
  fun h => hD (isModular_and_sq_of_isTuraevModularFunctor h).2

/-- The 3-sphere of weight `w` is that of weight `0` followed by the cobordism without points of
weight `w`. -/
theorem isGluing_voidSphere (C : Type u) [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] (w : ℤ) :
    (ReshetikhinTuraev.GraphTQFTTest.voidSphere C 0).IsGluing (DecoratedCobordism.ofIsEmpty _ _ w)
      (ReshetikhinTuraev.GraphTQFTTest.voidSphere C w) := by
  refine ⟨id, fun x => isEmptyElim x, ?_, ?_, ?_, ?_, ?_⟩
  · exact BordismB.IsGluing.mk continuous_id continuous_of_discreteTopology
      Function.injective_id (fun x => isEmptyElim x)
      (eq_univ_of_forall fun x => Or.inl ⟨x, rfl⟩)
      (fun _ w => isEmptyElim w)
      (fun w _ => (Diffeomorph.refl (𝓡∂ (2 + 1))
        (ReshetikhinTuraev.GraphTQFTTest.voidSphere C 0).toBordismB.carrier ∞).isLocalDiffeomorph w)
      (fun w _ => Manifold.Orientation.preservesAt_id _ w)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  · have h0 : (DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty w).graph.support = ∅ :=
      eq_empty_of_forall_notMem fun x _ => isEmptyElim x
    exact ((congrArg₂ (· ∪ ·) (image_id _) ((congrArg _ h0).trans (image_empty _))).trans
      (union_empty _)).symm
  · have h1 : (ReshetikhinTuraev.GraphTQFTTest.voidSphere C 0).graph.figure = (∅, ∅) :=
      DecoratedCobordismTest.figure_void rfl rfl _
    ext z
    constructor
    · rintro ⟨hz, -⟩
      exact absurd ((congrArg Prod.fst h1).subset hz) (notMem_empty _)
    · rintro (⟨v, hv, -⟩ | ⟨v, -, -⟩)
      · exact absurd ((congrArg Prod.fst h1).subset hv) (notMem_empty _)
      · exact isEmptyElim v.1
  · have h1 : (ReshetikhinTuraev.GraphTQFTTest.voidSphere C 0).graph.figure = (∅, ∅) :=
      DecoratedCobordismTest.figure_void rfl rfl _
    ext z
    constructor
    · intro hz
      exact absurd ((congrArg Prod.snd h1).subset hz) (notMem_empty _)
    · rintro (⟨v, hv, -⟩ | ⟨v, -, -⟩)
      · exact absurd ((congrArg Prod.snd h1).subset hv) (notMem_empty _)
      · exact isEmptyElim (v.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)
  · let E : DecoratedSurface C := DecoratedSurface.empty
    obtain ⟨β, hβ, -⟩ := E.surface.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
    have : Subsingleton (singularCohomologyB ℝ E.surface.carrier ℝ 1) :=
      subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ) 1
    refine ⟨β, hβ, ?_⟩
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    exact (zero_add w).symm

/-- In a field theory a cobordism without points of weight `w` from the empty surface to itself
is `(D / Δ) ^ w`. -/
theorem map_eq_smul_of_isEmpty {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {m : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
    (hZ : ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map m η) {S : DecoratedSurface C}
    (hS : S = DecoratedSurface.empty) (M : DecoratedCobordism S S)
    [hM : IsEmpty M.toBordismB.carrier] :
    map M = (D / TensorCat.gaussSum ℂ θ (-1)) ^ M.weight • 𝟙 (obj S) := by
  subst hS
  obtain ⟨T, -, ⟨z, hz⟩, -⟩ := hZ.2.2 (ReshetikhinTuraev.GraphTQFTTest.voidSphere C 0)
    DecoratedCobordismTest.connectedSpace_sphereThree
  have hD : D ≠ 0 := fun h0 => hz.1.1.premodularDim_ne_zero ℂ (by rw [← hz.2.1, h0]; simp)
  let E := DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty M.weight
  have hmap : map M = map E := hZ.1.map_congr _ _
    ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
       contMDiff_toFun := fun x => isEmptyElim x
       contMDiff_invFun := fun x => isEmptyElim x },
      ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _,
        ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩,
      Prod.ext (by ext v; exact isEmptyElim v.1)
        (by ext v; exact isEmptyElim (v.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)), rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℂ, η.hom ≫ map E ≫ η.inv = a • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) :=
    ⟨(η.hom ≫ map E ≫ η.inv).hom (1 : ℂ),
      ModuleCat.hom_ext (LinearMap.ext_ring (mul_one _).symm)⟩
  have h0 := ReshetikhinTuraev.GraphTQFTTest.map_voidSphere hz.1.1 hz.1.2 hz.2.1 hZ 0
  have h1 := ReshetikhinTuraev.GraphTQFTTest.map_gluing hZ (isGluing_voidSphere C M.weight) h0 ha
  rw [ReshetikhinTuraev.GraphTQFTTest.map_voidSphere hz.1.1 hz.1.2 hz.2.1 hZ M.weight] at h1
  have h2 := congrArg (fun g : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ _ => g.hom (1 : ℂ)) h1
  change (D / TensorCat.gaussSum ℂ θ (-1)) ^ M.weight * D⁻¹ * 1 =
    a * ((D / TensorCat.gaussSum ℂ θ (-1)) ^ (0 : ℤ) * D⁻¹) * 1 at h2
  simp only [zpow_zero, one_mul, mul_one] at h2
  rw [mul_left_inj' (inv_ne_zero hD)] at h2
  rw [hmap, h2, ← cancel_epi η.hom, ← cancel_mono η.inv]
  simpa using ha

/-- A morphism `(f, n)` of the labelled empty surface acts by the anomaly to the power `-n`. -/
theorem map_empty_eq_smul (h : IsTuraevModularFunctor θ D col V)
    {l : MarkedSurface.empty.points → Λ}
    (f : Labeled.mk MarkedSurface.empty l ⟶ Labeled.mk MarkedSurface.empty l)
    (x : V.obj (Labeled.mk MarkedSurface.empty l)) :
    V.map f x = (D / TensorCat.gaussSum ℂ θ (-1)) ^ (-f.toMorphism.weight) • x := by
  obtain ⟨obj, map, m, η, hZ, δ, e, φ, hmor, -⟩ := h
  obtain ⟨M, ⟨hw, g, -, ψ, -⟩, hact⟩ := hmor _ _ f
  let S := decorationOf δ col (Labeled.mk MarkedSurface.empty l)
  have : IsEmpty S.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have hempty : IsEmpty M.toBordismB.carrier := Function.isEmpty fun v => (ψ v).2
  have hMm := map_eq_smul_of_isEmpty hZ (DecoratedSurface.ext_of_isEmpty S _ rfl) M
  apply (e _).injective
  rw [hact, hMm, hw, map_smul]
  rfl

/-- A functor of the construction needs discs about the points of every glueing in which the map
of rays is conjugation. -/
theorem exists_glueingDiscs (h : IsTuraevModularFunctor θ D col V) {S S' : MarkedSurface}
    {p q : S.points} {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') : ∃ P Q, IsGlueingDiscs c P Q := by
  obtain ⟨obj, map, m, η, -, δ, e, φ, -, -, hglue⟩ := h
  obtain ⟨M, ⟨-, P, Q, j, hj, -⟩, -⟩ := hglue G (fun _ => LabelSet.one) LabelSet.one
  exact ⟨P, Q, hj.1⟩

/-- **The glueing is by handles, and handles exist**: every glueing has the space of a handle, and
in a functor of the construction each summand of a glueing has a cobordism of weight `0` in such
a space, in which the two points meet at the top and nowhere below. -/
theorem glueing_by_handles :
    (∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))} (G : S.Glueing p q c S'),
      ∃ (W : BordismB S.surface S'.surface) (P Q : ℂ → S.surface.carrier)
        (j : ℝ → S.surface.carrier → W.carrier), IsHandleMap G W P Q j) ∧
    ∀ V : BordismB.ModularFunctor Λ, IsTuraevModularFunctor θ D col V →
      ∀ {S S' : MarkedSurface} {p q : S.points}
        {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
          Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
        (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ),
        ∃ (δ : ∀ S, SurfaceDecoration S)
          (M : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l μ)))
            (decorationOf δ col (Labeled.mk S' l))) (P Q : ℂ → S.surface.carrier)
          (j : ℝ → S.surface.carrier → M.toBordismB.carrier),
          M.weight = 0 ∧ IsHandleMap G M.toBordismB P Q j ∧ j 1 p = j 1 q ∧
            ∀ t ∈ Ico (0 : ℝ) 1, j t p ≠ j t q := by
  refine ⟨fun G => exists_isHandleMap G, fun V h S S' p q c G l μ => ?_⟩
  obtain ⟨obj, map, m, η, -, δ, e, φ, -, -, hglue⟩ := h
  obtain ⟨M, ⟨hw, P, Q, j, hj, -⟩, -⟩ := hglue G l μ
  have hj' := hj
  obtain ⟨hD, -, -, he, -⟩ := hj'
  have hne : (p : S.surface.carrier) ≠ q := fun e =>
    Set.disjoint_left.1 hD.2.2.1 ⟨0, hD.1.1⟩ ⟨0, hD.2.1.1.trans e.symm⟩
  refine ⟨δ, M, P, Q, j, hw, hj, (he 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ _ _).2
    (Or.inr ⟨rfl, rfl, 0, Metric.mem_closedBall_self zero_le_one, Or.inl ⟨hD.1.1.symm, by
      rw [map_zero]; exact hD.2.1.1.symm⟩⟩), fun t ht e => ?_⟩
  rcases (he t ⟨ht.1, ht.2.le⟩ t ⟨ht.1, ht.2.le⟩ _ _).1 e with h | h
  · exact hne h.2
  · exact absurd h.1 ht.2.ne

/-- **The state spaces**: in the field theory of a functor of the construction the torus has as
many dimensions as there are labels and the spheres with one and with two points have those of
MF4 and MF5. -/
theorem stateSpace_ranks (h : IsTuraevModularFunctor θ D col V) :
    ∃ (obj : DecoratedSurface C → ModuleCat.{0} ℂ)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (m : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
      ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map m η ∧ ∃ δ : ∀ S, SurfaceDecoration S,
        (∀ r' l, Module.finrank ℂ
          (obj (decorationOf δ col (Labeled.mk (SphereTorus.markedTorusWith ∅ r') l))) =
            Nat.card Λ) ∧
        (∀ (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
            (r : ∀ x : P, Module.RaySpace
              (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
            (l : P → Λ) (x : P), (∀ z, z = x) → l x ≠ LabelSet.one →
          Module.finrank ℂ (obj (decorationOf δ col (Labeled.mk (markedSphere P r) l))) = 0) ∧
        ∀ (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
            (r : ∀ x : P, Module.RaySpace
              (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
            (l : P → Λ) (x y : P), x ≠ y → (∀ z, z = x ∨ z = y) → l x = LabelSet.dual (l y) →
          Module.finrank ℂ (obj (decorationOf δ col (Labeled.mk (markedSphere P r) l))) = 1 := by
  obtain ⟨obj, map, m, η, hZ, δ, e, -⟩ := h
  exact ⟨obj, map, m, η, hZ, δ,
    fun r' l => (e _).finrank_eq.symm.trans (ModularFunctorSanity.finrank_obj_torus V r' l),
    fun P r l x hx hl => (e _).finrank_eq.symm.trans ((V.finrank_sphere_one P r l x hx).2 hl),
    fun P r l x y hxy hall hl =>
      (e _).finrank_eq.symm.trans ((V.finrank_sphere_two P r l x y hxy hall).1 hl)⟩

/-- **A modular functor isomorphic to one of the construction is one.** -/
theorem isTuraevModularFunctor_of_isomorphism {W : BordismB.ModularFunctor Λ}
    (I : BordismB.ModularFunctor.Isomorphism V W) (h : IsTuraevModularFunctor θ D col V) :
    IsTuraevModularFunctor θ D col W :=
  QuantisationTheory.SkeinFunctor.isTuraevModularFunctor_of_isomorphism I h

/-- **Symmetric changes of the scalars are harmless**: a functor of the construction with its
glueing isomorphisms multiplied by a non-zero scalar per label, equal at dual labels, is one, and is
isomorphic to it. -/
theorem isTuraevModularFunctor_rescale (h : IsTuraevModularFunctor θ D col V) {r : Λ → ℂˣ}
    (hr : ∀ μ, r (LabelSet.dual μ) = r μ) :
    IsTuraevModularFunctor θ D col (rescale r V) ∧
      Nonempty (BordismB.ModularFunctor.Isomorphism V (rescale r V)) :=
  ⟨QuantisationTheory.SkeinFunctor.isTuraevModularFunctor_rescale h hr,
    QuantisationTheory.SkeinFunctor.nonempty_isomorphism_rescale V hr⟩

end Construction

attribute [local instance] ModularFunctorSanity.unitLabelSet in
/-- The modular functor of rank one is none of the construction for vector spaces and a number
whose square is not their dimension. -/
theorem exists_not_isTuraevModularFunctor : ∃ D : ℂ,
    ¬ IsTuraevModularFunctor (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) D
      (fun _ : Unit => 𝟙_ (FGModuleCat.{0} ℂ)) ModularFunctorSanity.rankOne := by
  by_cases h : TensorCat.premodularDim ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) = 0
  · exact ⟨1, not_isTuraevModularFunctor_of_sq_ne (by rw [h]; simp)⟩
  · exact ⟨0, not_isTuraevModularFunctor_of_sq_ne (by rw [zero_pow two_ne_zero]; exact Ne.symm h)⟩

attribute [local instance] ModularFunctorSanity.unitLabelSet in
/-- The modular functor of rank one, on which the morphisms of every weight act trivially, is one
of the construction only without anomaly. -/
theorem eq_gaussSum_of_rankOne {C : Type} [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C] {θ : 𝟭 C ≅ 𝟭 C}
    {D : ℂ} {col : Unit → C}
    (h : IsTuraevModularFunctor θ D col ModularFunctorSanity.rankOne) :
    D = TensorCat.gaussSum ℂ θ (-1) := by
  let X : Labeled Unit := Labeled.mk MarkedSurface.empty fun _ => ()
  have h1 : (1 : ℂ) = (D / TensorCat.gaussSum ℂ θ (-1)) ^ (-1 : ℤ) * 1 :=
    map_empty_eq_smul h (⟨⟨Morphism.oneClass MarkedSurface.empty, 1⟩, (𝟙 X :).2⟩ : X ⟶ X) (1 : ℂ)
  rw [mul_one, zpow_neg_one] at h1
  exact eq_of_div_eq_one (inv_eq_one.1 h1.symm)

/-- The dimension of the category of a skein functor is a positive real number, of which the
functor takes the positive square root. -/
theorem positiveRoot_dim_pos {V : BordismB.ModularFunctor (LevelLabel hN K)}
    (h : IsSkeinModularFunctor hN K V) :
    let d := TensorCat.premodularDim ℂ (TensorCat.additiveTwist
      (Homfly.SUNSkeinCategory.twist (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K)))
    0 < positiveRoot d ∧ (positiveRoot d : ℂ) ^ 2 = d := by
  obtain ⟨hθ, hD⟩ := isModular_and_sq_of_isTuraevModularFunctor h
  refine ⟨lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => hθ.premodularDim_ne_zero ℂ ?_, hD⟩
  rw [← hD, ← h0]
  simp

/-- **The category, the colours and the label isomorphisms are pinned**: the braiding of a point has
Andersen–Ueno's relation `q^(1/2N) σ - q^(-1/2N) σ⁻¹ = q^(1/2) - q^(-1/2)`, the colours determine
their labels, each is isomorphic to the dual of that of the dual label by an isomorphism unique up
to a non-zero scalar, and the skein functors are those of the construction for these data. -/
theorem colour_pinned (hK : 1 ≤ K) (V : BordismB.ModularFunctor (LevelLabel hN K)) :
    let θ := TensorCat.additiveTwist
      (Homfly.SUNSkeinCategory.twist (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K))
    let P : Homfly.SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K) :=
      Homfly.SUNSkeinCategory.Test.point _ _
    let col := fun a : LevelLabel hN K => QuantisationTheory.SkeinFunctor.levelColour a
    (Complex.exp (Real.pi * Complex.I / (N * (N + K))) • (β_ P P).hom -
        Complex.exp (-(Real.pi * Complex.I) / (N * (N + K))) • (β_ P P).inv =
      (Complex.exp (Real.pi * Complex.I / (N + K)) -
        Complex.exp (-(Real.pi * Complex.I) / (N + K))) • 𝟙 (P ⊗ P)) ∧
      (∀ a b, Nonempty (col a ≅ col b) → a = b) ∧
      (∀ a, Nonempty (col a ≅ (col (LabelSet.dual a))ᘁ) ∧
        ∀ φ ψ : col a ≅ (col (LabelSet.dual a))ᘁ, ∃ t : ℂ, t ≠ 0 ∧ ψ.hom = t • φ.hom) ∧
      (IsSkeinModularFunctor hN K V ↔
        IsTuraevModularFunctor θ ((positiveRoot (TensorCat.premodularDim ℂ θ) : ℝ) : ℂ) col V) :=
  ⟨hecke_relation N K, fun _ _ i => colour_injective hK i.some, labelIso_exists_unique hK,
    Iff.rfl⟩

/-- **The colours of a skein functor are those of `Γ_{N,K}`**: the diagrams of the labels are,
without repetition, all diagrams with fewer than `N` rows and at most `K` columns, each with a
Young idempotent, the dual label having the dual diagram; every simple object of the category is
the object of exactly one label; and a skein functor is of the construction with these colours. -/
theorem colour_labels (hK : 1 ≤ K) {V : BordismB.ModularFunctor (LevelLabel hN K)}
    (h : IsSkeinModularFunctor hN K V) :
    BijOn LevelLabel.diagram (univ : Set (LevelLabel hN K)) (YoungDiagram.admissible N K) ∧
      (∀ a : LevelLabel hN K, a.diagram ∈ Homfly.completionLabels (levelParameter N K) ∧
        (LabelSet.dual a).diagram = YoungDiagram.sunDual N a.diagram) ∧
      (∀ X : Homfly.SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K),
        IsSimpleObject ℂ X → ∃! a : LevelLabel hN K, Nonempty (X ≅
          Homfly.SUNSkeinCategory.young (levelFraming N K) (levelParameter N K) a.diagram)) ∧
      ∃ D : ℂ, IsTuraevModularFunctor
        (TensorCat.additiveTwist
          (Homfly.SUNSkeinCategory.twist (k := ℂ) (N := N) (levelFraming N K) (levelParameter N K)))
        D (fun a : LevelLabel hN K => QuantisationTheory.SkeinFunctor.levelColour a) V := by
  refine ⟨⟨fun a _ => LevelLabel.Test.diagram_mem_admissible a, fun a _ b _ hab => ?_,
    fun μ hμ => ?_⟩, fun a => ⟨diagram_mem_completionLabels a, diagram_dual a⟩,
    fun X hX => QuantisationTheory.SkeinFunctor.existsUnique_label_young hK hX, _, h⟩
  · exact (LevelLabel.Test.existsUnique_diagram
      ⟨b.diagram, LevelLabel.Test.diagram_mem_admissible b⟩).unique hab rfl
  · obtain ⟨a, ha, -⟩ := LevelLabel.Test.existsUnique_diagram (hN := hN) ⟨μ, hμ⟩
    exact ⟨a, mem_univ a, ha⟩

/-- **At `SU(3)`, level one, the category and the colours have the values of the source**: the twist
of the object of the first fundamental label is `exp(2πi/3)` and nothing else, and the skein
functors are those of the construction for this category, twist and colouring. -/
theorem fundamental_twist :
    let θ := TensorCat.additiveTwist
      (Homfly.SUNSkeinCategory.twist (k := ℂ) (N := 3) (levelFraming 3 1) (levelParameter 3 1))
    let col := fun a : LevelLabel (le_of_lt (Nat.lt_succ_self 2)) 1 =>
      (TensorCat.additiveCompletion.embedding
        (Homfly.SUNSkeinCategory ℂ 3 (levelFraming 3 1) (levelParameter 3 1))).obj
          (Homfly.SUNSkeinCategory.young (levelFraming 3 1) (levelParameter 3 1) a.diagram)
    (∃ a : LevelLabel (le_of_lt (Nat.lt_succ_self 2)) 1,
      a.diagram = YoungDiagram.ofRowLens [1] (by decide) ∧
        ∀ c : ℂ, θ.hom.app (col a) = c • 𝟙 (col a) ↔
          c = Complex.exp (2 * Real.pi * Complex.I / 3)) ∧
      ∀ V : BordismB.ModularFunctor (LevelLabel (le_of_lt (Nat.lt_succ_self 2)) 1),
        IsSkeinModularFunctor (le_of_lt (Nat.lt_succ_self 2)) 1 V ↔
          IsTuraevModularFunctor θ ((positiveRoot (TensorCat.premodularDim ℂ θ) : ℝ) : ℂ)
            col V := by
  intro θ col
  refine ⟨?_, fun _ => Iff.rfl⟩
  let x := levelFraming 3 1
  let s := levelParameter 3 1
  let E := TensorCat.additiveCompletion.embedding (Homfly.SUNSkeinCategory ℂ 3 x s)
  have hbox : (LevelLabel.Test.fundamental).diagram = YoungDiagram.ofRowLens [1] (by decide) := by
    obtain ⟨h0, h1, -⟩ := LevelLabel.Test.diagram_fundamental
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    rcases i with _ | i
    · rw [h0, Homfly.YoungIdempotentTest.rowLen_eq_of (μ := YoungDiagram.ofRowLens [1] (by decide))
        (i := 0) (a := 1) (by decide) (by decide)]
    · have := LevelLabel.Test.fundamental.diagram.rowLen_anti 1 (i + 1) (by omega)
      have hb : (YoungDiagram.ofRowLens [1] (by decide)).rowLen (i + 1) = 0 := by
        refine Nat.eq_zero_of_not_pos fun h => ?_
        have := YoungDiagram.mem_iff_lt_rowLen.2 h
        simp [YoungDiagram.mem_ofRowLens] at this
      omega
  refine ⟨LevelLabel.Test.fundamental, hbox, fun c => ?_⟩
  have happ : ∀ (Y : Homfly.SUNSkeinCategory ℂ 3 x s) (d : ℂ),
      (Homfly.SUNSkeinCategory.twist x s).hom.app Y = d • 𝟙 Y →
        θ.hom.app (E.obj Y) = d • 𝟙 (E.obj Y) := by
    intro Y d h
    rw [show θ.hom.app (E.obj Y) = E.map ((Homfly.SUNSkeinCategory.twist x s).hom.app Y) from
      TensorCat.AdditiveCompletionTest.additiveTwist_embedding _ Y, h]
    have : E.Linear ℂ := { map_smul := fun _ _ => Mat_.hom_ext _ _ fun _ _ => rfl }
    rw [E.map_smul]
    exact congrArg (d • ·) (E.map_id Y)
  have hkink : (x : ℂ) * (s : ℂ) ^ 3 = Complex.exp (2 * Real.pi * Complex.I / 3) := by
    rw [kink_eq 1 (by norm_num)]; congr 1; norm_num; ring
  have hv : θ.hom.app (col LevelLabel.Test.fundamental) =
      Complex.exp (2 * Real.pi * Complex.I / 3) • 𝟙 (col LevelLabel.Test.fundamental) := by
    rw [← hkink]
    refine happ _ _ ?_
    rw [hbox]
    exact Homfly.SUNSkeinCategory.Test.twist_box x s
  refine ⟨fun h => ?_, fun h => h ▸ hv⟩
  obtain ⟨hinj, -⟩ :=
    QuantisationTheory.SkeinFunctor.isSimpleObject_levelColour le_rfl LevelLabel.Test.fundamental
  refine hinj ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact h.symm.trans hv

/-- **Every label needs a colour dual to that of the dual label**: no functor of the construction
for `SU(3)`, level one, colours all three labels by the first fundamental object, whatever the
root of the dimension. -/
theorem not_isTuraevModularFunctor_fundamental_colour (D : ℂ)
    (V : BordismB.ModularFunctor (LevelLabel (le_of_lt (Nat.lt_succ_self 2)) 1)) :
    ¬ IsTuraevModularFunctor
      (TensorCat.additiveTwist
        (Homfly.SUNSkeinCategory.twist (k := ℂ) (N := 3) (levelFraming 3 1) (levelParameter 3 1)))
      D (fun _ => QuantisationTheory.SkeinFunctor.levelColour LevelLabel.Test.fundamental) V := by
  rintro ⟨obj, map, m, η, -, δ, e, φ, -⟩
  obtain ⟨i⟩ := QuantisationTheory.SkeinFunctor.nonempty_levelColour_iso_dual le_rfl
    (LabelSet.dual LevelLabel.Test.fundamental)
  rw [LabelSet.dual_dual] at i
  exact LevelLabel.Test.dual_fundamental.2
    (colour_injective le_rfl (i ≪≫ (φ LabelSet.one).symm))

/-- The root of the dimension is the positive one. -/
theorem positiveRoot_values : positiveRoot 4 = 2 ∧ positiveRoot 9 = 3 := by
  constructor <;> rw [positiveRoot, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num

section Disc

open FarTopology.PoleDiscs FarTopology.RoundSphere OpenPartialHomeomorph

/-- The coordinates of the plane carry its orientation to the standard one. -/
theorem preservesAt_planeCoordinate_symm (z : ℂ) :
    planeOrientation.PreservesAt (Manifold.Orientation.euclidean 2)
      (fun w => planeCoordinate.symm w) z := by
  refine ⟨planeCoordinate.symm.toLinearEquiv, fun v => ?_, ?_⟩
  · have h : (fun w => planeCoordinate.symm w) =
        (planeCoordinate.symm.toContinuousLinearEquiv.toContinuousLinearMap : ℂ → _) := rfl
    rw [h, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  · simp only [planeOrientation, Manifold.Orientation.euclidean, Manifold.Orientation.ofModel,
      Complex.orientation, ← Module.Basis.orientation_reindex]
    erw [← Module.Basis.orientation_map, ← Module.Basis.orientation_reindex]
    congr 1
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    erw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply,
      Module.Basis.reindex_apply]
    apply planeCoordinate.injective
    simp [planeCoordinate, ← Complex.toBasis_orthonormalBasisOneI]
    refine (Complex.orthonormalBasisOneI.repr.symm_apply_apply _).trans ?_
    rfl

/-- The discs are positive. -/
theorem preservesAt_poleDisc (σ : Sign) :
    planeOrientation.PreservesAt (ClosedOrientedManifold.sphere 2).orientation (poleDisc σ) 0 := by
  have h1 := preservesAt_poleInverse σ (planeCoordinate.symm 0)
  have h2 := preservesAt_planeCoordinate_symm 0
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (fun v => poleInverse σ (planeCoordinate v))
      (planeCoordinate.symm 0) :=
    ((contMDiff_poleInverse σ).comp
      planeCoordinate.toContinuousLinearEquiv.contDiff.contMDiff).mdifferentiableAt (by simp)
  have h := Manifold.Orientation.PreservesAt.comp h1 h2 hd
    (planeCoordinate.symm.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiableAt (n := ∞)
      (by simp))
  rw [show (fun v => poleInverse σ (planeCoordinate v)) ∘ planeCoordinate.symm =
    poleInverse σ from funext fun z => by simp] at h
  obtain ⟨A, hA, ho⟩ := h
  have hm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (univUnitBall : ℂ → ℂ) 0
      (ContinuousLinearMap.id ℝ ℂ) := hasFDerivAt_univUnitBall_zero.hasMFDerivAt
  have h0 : (univUnitBall : ℂ → ℂ) 0 = 0 := univUnitBall_apply_zero
  have hi : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (poleInverse σ) ((univUnitBall : ℂ → ℂ) 0) :=
    (contMDiff_poleInverse σ).mdifferentiableAt (by simp)
  have hd' : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc σ) 0 = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleInverse σ) 0 := by
    refine (mfderiv_comp (0 : ℂ) hi hm.mdifferentiableAt).trans ?_
    rw [hm.mfderiv, h0]
    exact ContinuousLinearMap.comp_id _
  refine ⟨A, fun v => (hA v).trans (DFunLike.congr_fun hd' v).symm, ?_⟩
  refine ho.trans ?_
  show _ = (ClosedOrientedManifold.sphere 2).orientation.toFun (poleDisc σ 0)
  rw [poleDisc, h0]
  rfl

/-- The disc about the pole is a marked disc of the sphere with this pole marked. -/
theorem isMarkedDisc_poleDisc : IsMarkedDisc oneSphere onePoint (poleDisc pos) :=
  ⟨rfl, isLocalDiffeomorphAt_poleDisc pos, injective_poleDisc pos, preservesAt_poleDisc pos,
    ⟨mfderiv_poleDisc_ne_zero pos, (discRay_poleDisc pos).symm⟩,
    fun y _ => Subtype.ext (Finset.mem_singleton.1 y.2)⟩

/-- A positive map is negative after conjugation. -/
theorem not_preservesAt_comp_conj {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M]
    {o : Manifold.Orientation (𝓡 2) M} {P : ℂ → M}
    (hP : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) P 0) (h₀ : planeOrientation.PreservesAt o P 0) :
    ¬ planeOrientation.PreservesAt o (P ∘ starRingEnd ℂ) 0 := by
  rintro ⟨A, hA, ho⟩
  obtain ⟨A₀, hA₀, ho₀⟩ := h₀
  let B : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  let B₀ : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A₀
  have hc : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ : ℂ → ℂ) 0
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := Complex.conjCLE.hasFDerivAt.hasMFDerivAt
  have hB : B = Complex.conjAe.toLinearEquiv.trans B₀ := LinearEquiv.ext fun v => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) P (starRingEnd ℂ (0 : ℂ)) := by
      rw [map_zero]; exact hP
    refine (hA v).trans ?_
    refine (DFunLike.congr_fun (mfderiv_comp (0 : ℂ) hd hc.mdifferentiableAt) v).trans ?_
    rw [hc.mfderiv, map_zero (starRingEnd ℂ)]
    exact (hA₀ _).symm
  let w : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)) := planeOrientation.toFun (0 : ℂ)
  have e : Orientation.reindex ℝ _ (finCongr B.finrank_eq) (Orientation.map _ B w) =
      Orientation.reindex ℝ _ (finCongr B₀.finrank_eq) (Orientation.map _ B₀ w) := by
    refine ho.trans (Eq.trans ?_ ho₀.symm)
    show o.toFun (P (starRingEnd ℂ 0)) = o.toFun (P 0)
    rw [map_zero]
  have e' : Orientation.map _ Complex.conjAe.toLinearEquiv w = w := by
    have e₁ := (Orientation.reindex ℝ _ (finCongr B.finrank_eq)).injective e
    rw [hB] at e₁
    refine (Orientation.map _ B₀).injective (Eq.trans ?_ e₁)
    induction w using Module.Ray.ind with
    | h v hv => rfl
  have hdet := (Orientation.map_eq_iff_det_pos w _ (Fintype.card_fin _)).1 e'
  rw [Complex.det_conjAe] at hdet
  norm_num at hdet

/-- Its conjugate is none: it reverses orientation. -/
theorem not_isMarkedDisc_conj :
    ¬ IsMarkedDisc oneSphere onePoint (poleDisc pos ∘ starRingEnd ℂ) := fun h =>
  not_preservesAt_comp_conj
    ((isLocalDiffeomorphAt_poleDisc pos 0).contMDiffAt.mdifferentiableAt (by simp))
    (preservesAt_poleDisc pos) h.2.2.2.1

/-- The discs about the two poles are glueing discs for the conjugation between them. -/
theorem isGlueingDiscs_poles :
    IsGlueingDiscs (S := twoSphere) (p := northPoint) (q := southPoint) glueing
      (poleDisc pos) (poleDisc neg) :=
  ⟨⟨rfl, isLocalDiffeomorphAt_poleDisc pos, injective_poleDisc pos, preservesAt_poleDisc pos,
      ⟨mfderiv_poleDisc_ne_zero pos, (discRay_poleDisc pos).symm⟩,
      fun y h => Subtype.ext (eq_of_mem_range pos y h)⟩,
    ⟨rfl, isLocalDiffeomorphAt_poleDisc neg, injective_poleDisc neg, preservesAt_poleDisc neg,
      ⟨mfderiv_poleDisc_ne_zero neg, (discRay_poleDisc neg).symm⟩,
      fun y h => Subtype.ext (eq_of_mem_range neg y h)⟩,
    disjoint_range_poleDisc, glueing_apply⟩

/-- A disc taken twice gives no glueing discs: the discs are disjoint. -/
theorem not_isGlueingDiscs_same {S : MarkedSurface} {p q : S.points}
    (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
    (P : ℂ → S.surface.carrier) : ¬ IsGlueingDiscs c P P := fun h =>
  Set.disjoint_left.1 h.2.2.1 ⟨0, rfl⟩ ⟨0, rfl⟩

/-- The discs about the poles are none for the map of all rays to that of the second pole,
though this takes the ray of the first pole to that of the second. -/
theorem not_isGlueingDiscs_const :
    ¬ IsGlueingDiscs (S := twoSphere) (p := northPoint) (q := southPoint)
      (fun _ => twoSphere.ray southPoint) (poleDisc pos) (poleDisc neg) :=
  QuantisationTheory.SkeinFunctor.not_isGlueingDiscs_const

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- Every glueing has discs. -/
theorem exists_isGlueingDiscs_glueing (G : S.Glueing p q c S') :
    ∃ P Q, IsGlueingDiscs c P Q :=
  exists_isGlueingDiscs G

/-- Two pairs of discs of a glueing differ by an isotopy of the surface which fixes the marked
points and runs through discs of the glueing. -/
theorem isGlueingDiscs_isotopic {P Q P' Q' : ℂ → S.surface.carrier}
    (hD : IsGlueingDiscs c P Q) (hD' : IsGlueingDiscs c P' Q') :
    ∃ H : ℝ → S.surface.carrier → S.surface.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (Function.uncurry H) ∧ (∀ x, H 0 x = x) ∧
      (∀ t, Function.Bijective (H t)) ∧ (∀ t (x : S.points), H t x = x) ∧
      (∀ t, IsGlueingDiscs c (H t ∘ P) (H t ∘ Q)) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 2, H 1 (P z) = P' z ∧ H 1 (Q z) = Q' z :=
  Skein.exists_isotopy_isGlueingDiscs hD hD'

/-- The discs determine the map of rays: every ray at the first point is that of an image. -/
theorem map_eq_of_isGlueingDiscs
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {P Q : ℂ → S.surface.carrier} (h : IsGlueingDiscs c P Q) (h' : IsGlueingDiscs c' P Q) (z : ℂ)
    (hP : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hQ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 (starRingEnd ℂ z) : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    c (rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z) hP) =
      c' (rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z) hP) :=
  (h.2.2.2 z hP hQ).trans (h'.2.2.2 z hP hQ).symm

end Disc

section Handle

/-- In a handle cobordism no ribbon runs at the height `1/2` over the first point: the point is
not kept, and the arc has its coupon there. -/
theorem isHandleCobordism_no_point {C : Type} [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') {δ : SurfaceDecoration S} {δ' : SurfaceDecoration S'}
    {col : S.points → C} {col' : S'.points → C} (φ : col p ⟶ (col q)ᘁ)
    {M : DecoratedCobordism (δ.decorate col univ) (δ'.decorate col' univ)}
    (h : IsHandleCobordism G φ M) :
    ∃ (P Q : ℂ → S.surface.carrier) (j : ℝ → S.surface.carrier → M.toBordismB.carrier),
      IsHandleMap G M.toBordismB P Q j ∧ ∀ z ∈ M.graph.figure.1, z.1 ≠ j (1 / 2) p := by
  obtain ⟨-, P, Q, j, hj, hfig⟩ := h
  refine ⟨P, Q, j, hj, ?_⟩
  rw [hfig]
  obtain ⟨⟨hP, hQ, hd, -⟩, -, -, he, -⟩ := hj
  have hne : (p : S.surface.carrier) ≠ q := fun e =>
    Set.disjoint_left.1 hd ⟨0, hP.1⟩ ⟨0, hQ.1.trans e.symm⟩
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, j t x = j (1 / 2) p → t = 1 / 2 ∧ x = p :=
    fun t ht x hx => by
      rcases (he t ht (1 / 2) ⟨by norm_num, by norm_num⟩ x p).1 hx with h | h
      · exact h
      · norm_num at h
  rintro _ ((⟨_, ⟨y, hy, rfl⟩, t, ht, a, -, b, -, e, rfl⟩ | ⟨t, ht, a, -, b, -, e, rfl⟩) |
    ⟨t, ht, a, -, b, -, e, rfl⟩) hz
  · exact hy (Or.inl (Subtype.ext (key t ⟨ht.1.le, ht.2.le⟩ _ hz).2))
  · have hz' : j t (P 0) = j (1 / 2) p := by
      simpa [arcMap, show t ≤ 1 by linarith [ht.2]] using hz
    linarith [ht.2, (key t ⟨ht.1.le, by linarith [ht.2]⟩ _ hz').1]
  · by_cases h1 : t ≤ 1
    · have hz' : j t (P 0) = j (1 / 2) p := by simpa [arcMap, h1] using hz
      linarith [ht.1, (key t ⟨by linarith [ht.1], h1⟩ _ hz').1]
    · have hz' : j (2 - t) (Q 0) = j (1 / 2) p := by simpa [arcMap, h1] using hz
      exact hne ((key (2 - t) ⟨by linarith [ht.2], by linarith⟩ _ hz').2.symm.trans hQ.1)

section Real

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {W W' : BordismB S.surface S'.surface}
  {P Q P' Q' : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → W.carrier}
  {j' : ℝ → S.surface.carrier → W'.carrier} {δ : SurfaceDecoration S} {col : S.points → C}

/-- In every handle the arc continues the vertical ribbons of the two positive points: over the
first up to the coupon, over the second at all heights, with their colours and framings. -/
theorem handleFigure_ribbons (h : IsHandleMap G W P Q j) (φ : col p ⟶ (col q)ᘁ) :
    (∀ t ∈ Ioc (0 : ℝ) (1 / 3),
      {z ∈ (handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).1 | z.1 = j t p} =
        {z ∈ (verticalFigure (δ.decorate col univ) j).1 | z.1 = j t p}) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        {z ∈ (handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).1 | z.1 = j t q} =
          {z ∈ (verticalFigure (δ.decorate col univ) j).1 | z.1 = j t q} :=
  ⟨fun _ ht => QuantisationTheory.SkeinFunctor.handleFigure_over_left h φ ht,
    fun _ ht => QuantisationTheory.SkeinFunctor.handleFigure_over_right h φ ht⟩

/-- The choice of discs: two handles of one glueing are compared by a homeomorphism which is
regular inside, carries the one figure to the other, is the identity of the cylinder near the
bottom and near the top is a map of the surface isotopic to the identity fixing the two points. -/
theorem handle_comparison (hj : IsHandleMap G W P Q j) (hj' : IsHandleMap G W' P' Q' j')
    {V V' : C} (φ : V ⟶ V'ᘁ) :
    ∃ (H : ℝ → S.surface.carrier → S.surface.carrier) (F : W.carrier ≃ₜ W'.carrier),
      (∀ x, H 0 x = x) ∧ ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (Function.uncurry H) ∧
      (∀ t, H t p = p ∧ H t q = q ∧ Function.Bijective (H t)) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ x, F (j t x) = j' t x) ∧
      (∀ t ∈ Icc (1 / 4 : ℝ) 1, ∀ x, F (j t x) = j' t (H 1 x)) ∧
      (∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F w) ∧
      (handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).map F =
        handleFigure (δ.decorate col {p, q}ᶜ) j' P' Q' φ := by
  obtain ⟨H, hH, hH2⟩ := Skein.exists_glueingMotion hj.1 hj'.1
  obtain ⟨F, hF, hreg⟩ := hj.exists_comparison hj' hH
    fun z hz => hH2 z (Metric.closedBall_subset_closedBall one_le_two hz)
  obtain ⟨K, -, hK⟩ := hH.exists_inverse
  refine ⟨H, F, hH.zero, hH.contMDiff, fun t => ⟨hH.apply_left t, hH.apply_right t,
    Function.bijective_iff_has_inverse.2 ⟨K t, fun x => (hK t x).1, fun x => (hK t x).2⟩⟩,
    fun t ht x => ?_, fun t ht x => ?_, hreg, hj.map_handleFigure hj' hH hH2 hF hreg φ⟩
  · rw [hF t ⟨ht.1, by linarith [ht.2]⟩, Skein.timeProfile_of_le ht.2, hH.zero]
  · rw [hF t ⟨by linarith [ht.1], ht.2⟩, Skein.timeProfile_of_ge ht.1]

/-- At the top the point `z` of the first unit disc meets the point `conj z` of the second and no
other of its points. -/
theorem handle_seam (h : IsHandleMap G W P Q j) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1)
    (w : ℂ) : j 1 (P z) = j 1 (Q w) ↔ w = starRingEnd ℂ z :=
  QuantisationTheory.SkeinFunctor.seam_eq_iff h hz w

/-- An opened puncture fills the annulus between the radii `1` and `2`, along each direction. -/
theorem openDisc_bijOn :
    BijOn openDisc (Metric.ball (0 : ℂ) 2 \ {0}) (Metric.ball (0 : ℂ) 2 \ Metric.closedBall 0 1) ∧
      ∀ z : ℂ, SameRay ℝ z (openDisc z) :=
  QuantisationTheory.SkeinFunctor.bijOn_openDisc

end Real

open FarTopology.RoundSphere

open FarTopology.HandleToy

variable (δ : SurfaceDecoration PoleDiscs.oneSphere)

/-- The figure of the toy arc, both strands coloured by the unit. -/
def toyFigure : BordismFigure (FGModuleCat.{0} ℂ) (EuclideanHalfSpace (2 + 1)) :=
  handleFigure (δ.decorate (fun _ => 𝟙_ (FGModuleCat.{0} ℂ)) ∅) toySpace (poleInverse pos)
    (poleInverse pos) (V := 𝟙_ _) (V' := 𝟙_ _) (0 : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ (𝟙_ _)ᘁ)

/-- The first strand rises, the second leaves the coupon downwards, and both are framed by the
real axis of the disc. -/
theorem toyFigure_strands :
    (⟨toySpace (1 / 6) (poleInverse pos 0), (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)),
        (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)), 𝟙_ _⟩ :
        Σ x : EuclideanHalfSpace (2 + 1), TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × FGModuleCat.{0} ℂ) ∈ (toyFigure δ).1 ∧
      (⟨toySpace (2 / 3) (poleInverse pos 0), (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)),
        (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)), 𝟙_ _⟩ :
        Σ x : EuclideanHalfSpace (2 + 1), TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × FGModuleCat.{0} ℂ) ∈ (toyFigure δ).1 := by
  constructor
  · refine Or.inl (Or.inr ⟨1 / 6, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, ?_⟩)
    simp only [one_smul, zero_smul, add_zero]
    refine Sigma.ext (by norm_num [arcMap]) (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · exact (PiLp.ext fun i => by fin_cases i <;> norm_num).trans
        (mfderiv_toyArc (t := 1 / 6) (by norm_num) (1, 0)).symm
    · exact (PiLp.ext fun i => by fin_cases i <;> norm_num).trans
        (mfderiv_toyArc (t := 1 / 6) (by norm_num) (0, 1)).symm
  · refine Or.inr ⟨2 / 3, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, ?_⟩
    simp only [one_smul, zero_smul, add_zero, neg_smul]
    refine Sigma.ext (by norm_num [arcMap]) (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · have e : (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)) = -!₂[0, 1, 0] :=
        PiLp.ext fun i => by fin_cases i <;> simp
      exact e.trans (congrArg Neg.neg ((PiLp.ext fun i => by fin_cases i <;> norm_num).trans
        (mfderiv_toyArc (t := 2 / 3) (by norm_num) (1, 0)).symm))
    · exact (PiLp.ext fun i => by fin_cases i <;> norm_num).trans
        (mfderiv_toyArc (t := 2 / 3) (by norm_num) (0, 1)).symm

/-- At the height `1/6` no strand is directed downwards: the first rises, and the second, which
comes down from the coupon over the handle, is read backwards. -/
theorem toyFigure_not_downwards :
    (⟨toySpace (1 / 6) (poleInverse pos 0), (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)),
        (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)), 𝟙_ _⟩ :
        Σ x : EuclideanHalfSpace (2 + 1), TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × FGModuleCat.{0} ℂ) ∉ (toyFigure δ).1 := by
  have height : ∀ {t : ℝ}, toyArc (t, 0) = toySpace (1 / 6) (poleInverse pos 0) →
      t = 1 / 6 ∨ t = 11 / 6 := fun {t} h => by
    have h1 := congrArg (fun w : EuclideanHalfSpace (2 + 1) => w.1 1) h
    simp only [toyArc] at h1
    split_ifs at h1 <;> simp [toySpace] at h1
    · exact Or.inl (h1.trans (by norm_num))
    · exact Or.inr (by linarith)
  rintro ((⟨m, ⟨_, h, -⟩, -⟩ | ⟨t, ht, a, ha, b, -, e, hz⟩) | ⟨t, ht, a, ha, b, -, e, hz⟩)
  · exact h.elim
  · obtain ⟨hx, hv⟩ := Sigma.mk.inj_iff.1 hz
    have h1 : (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)) =
        a • (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) toyArc (t, 0) (1, 0) : EuclideanSpace ℝ (Fin 3)) :=
      (Prod.mk.inj (eq_of_heq hv)).1
    rcases height hx.symm with rfl | rfl
    · erw [mfderiv_toyArc (by norm_num)] at h1
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h1
      norm_num at h2
      replace h2 : (-1 : ℝ) = a * 1 := h2
      linarith
    · exact absurd ht.2 (by norm_num)
  · obtain ⟨hx, hv⟩ := Sigma.mk.inj_iff.1 hz
    have h1 : (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)) =
        (-a) • (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) toyArc (t, 0) (1, 0) :
          EuclideanSpace ℝ (Fin 3)) :=
      (Prod.mk.inj (eq_of_heq hv)).1
    rcases height hx.symm with rfl | rfl
    · exact absurd ht.1 (by norm_num)
    · erw [mfderiv_toyArc (by norm_num)] at h1
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h1
      norm_num at h2
      replace h2 : (-1 : ℝ) = -a * -1 := h2
      linarith

/-- The coupon between the heights `1/3` and `2/3` has the colour of the morphism. -/
theorem toyFigure_coupon :
    ((fun u : RibbonGraphB.unitSquare =>
        arcMap toySpace (poleInverse pos) (poleInverse pos) ((1 + (u : ℝ × ℝ).2) / 3,
          ((u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I)),
      Arrow.mk (0 : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ (𝟙_ _)ᘁ)) ∈ (toyFigure δ).2 :=
  ⟨rfl, Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩

end Handle

section PoleArc

open FarTopology.RoundSphere FarTopology.PoleDiscs OpenPartialHomeomorph
open QuantisationTheory.SkeinFunctor (poleSpace poleArc mfderiv_poleArc)

/-- The figure of the arc between the poles, with unit colours. -/
def poleFigure (δ : SurfaceDecoration twoSphere) :
    BordismFigure (FGModuleCat.{0} ℂ) (EuclideanHalfSpace (2 + 1)) :=
  handleFigure (δ.decorate (fun _ => 𝟙_ (FGModuleCat.{0} ℂ)) {northPoint, southPoint}ᶜ)
    poleSpace (poleDisc pos) (poleDisc neg) (V := 𝟙_ _) (V' := 𝟙_ _)
    (0 : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ (𝟙_ _)ᘁ)

variable (δ : SurfaceDecoration twoSphere)

/-- With the discs about the poles, which are glueing discs and lie apart, the strand over either
pole rises at the height `1/6` and is framed along the real axis of its disc. -/
theorem poleFigure_rises (σ : Sign) :
    (⟨poleSpace (1 / 6) (poleDisc σ 0), (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)),
        (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)), 𝟙_ _⟩ :
        Σ x : EuclideanHalfSpace (2 + 1), TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × FGModuleCat.{0} ℂ) ∈ (poleFigure δ).1 := by
  rcases σ with ⟨s, rfl | rfl⟩
  · refine Or.inl (Or.inr ⟨1 / 6, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, ?_⟩)
    simp only [one_smul, zero_smul, add_zero]
    refine Sigma.ext (by norm_num [arcMap]; rfl) (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · exact (PiLp.ext fun i => by fin_cases i <;> norm_num).trans
        (mfderiv_poleArc (t := 1 / 6) (by norm_num) (1, 0)).symm
    · exact (PiLp.ext fun i => by fin_cases i <;> norm_num).trans
        (mfderiv_poleArc (t := 1 / 6) (by norm_num) (0, 1)).symm
  · refine Or.inr ⟨11 / 6, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, ?_⟩
    simp only [one_smul, zero_smul, add_zero, neg_smul]
    refine Sigma.ext (by norm_num [arcMap]; rfl) (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · have e : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) = -!₂[0, -1, 0] :=
        PiLp.ext fun i => by fin_cases i <;> simp
      exact e.trans (congrArg Neg.neg ((PiLp.ext fun i => by fin_cases i <;> norm_num).trans
        (mfderiv_poleArc (t := 11 / 6) (by norm_num) (1, 0)).symm))
    · exact (PiLp.ext fun i => by fin_cases i <;> norm_num).trans
        (mfderiv_poleArc (t := 11 / 6) (by norm_num) (0, 1)).symm

/-- The coordinates about the arc fit over the fold which forgets the side of a point: the two
branches are mirror images. -/
theorem arcMap_fold (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    let fold : ℝ → (ClosedOrientedManifold.sphere 2).carrier → ℝ × ℂ := fun t x =>
      (t, ⟨x.1 1, x.1 2⟩)
    arcMap fold (poleDisc pos) (poleDisc neg) (1 + h, z) =
      arcMap fold (poleDisc pos) (poleDisc neg) (1 - h, z) := by
  intro fold
  have hU : univUnitBall (starRingEnd ℂ z) = starRingEnd ℂ (univUnitBall z) := by
    simp [univUnitBall_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  simp only [arcMap, not_le.2 (show (1 : ℝ) < 1 + h by linarith [hh.1]), if_false,
    show (1 - h : ℝ) ≤ 1 by linarith [hh.1], if_true, fold, poleDisc, poleInverse, hU]
  refine Prod.ext (by simp only; ring) (Complex.ext ?_ ?_) <;>
    simp [polePoint, pos, neg, Complex.normSq_conj]

/-- The coupon joins the strands: a coupon has the middle of its bottom edge where the first
strand ends and the middle of its top edge where the second starts. -/
theorem poleFigure_coupon :
    ∃ w ∈ (poleFigure δ).2, ∀ u : RibbonGraphB.unitSquare, (u : ℝ × ℝ).1 = 1 / 2 →
      ((u : ℝ × ℝ).2 = 0 → w.1 u = poleSpace (1 / 3) (poleDisc pos 0)) ∧
      ((u : ℝ × ℝ).2 = 1 → w.1 u = poleSpace (2 / 3) (poleDisc pos 0)) :=
  let ⟨w, hw, _, h⟩ := QuantisationTheory.SkeinFunctor.exists_coupon_poleSpace
    (C := FGModuleCat.{0} ℂ) (δ := δ) (col := fun _ => 𝟙_ _)
    (kept := {northPoint, southPoint}ᶜ) (V := 𝟙_ _) (V' := 𝟙_ _) (φ := 0)
  ⟨w, hw, h⟩

/-- Every coupon has its bottom edge at the height `1/3` and its top edge at `2/3`, lies where the
coordinate of the framing vanishes, and spreads away from the arc. -/
theorem poleFigure_coupon_plane
    {w : (RibbonGraphB.unitSquare → EuclideanHalfSpace (2 + 1)) × Arrow (FGModuleCat.{0} ℂ)}
    (hw : w ∈ (poleFigure δ).2) :
    (∀ u : RibbonGraphB.unitSquare, ((u : ℝ × ℝ).2 = 0 → (w.1 u).1 1 = 1 / 3) ∧
      ((u : ℝ × ℝ).2 = 1 → (w.1 u).1 1 = 2 / 3) ∧ (w.1 u).1 2 = 0) ∧
      ∃ u : RibbonGraphB.unitSquare, (u : ℝ × ℝ).2 = 0 ∧ (w.1 u).1 0 < 2 :=
  QuantisationTheory.SkeinFunctor.coupon_poleSpace_spec hw

open QuantisationTheory.SkeinFunctor (sideSpace sideArc mfderiv_sideArc)

/-- A vector of space as a triple. -/
def triple (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (v 0, v 1, v 2)

/-- **The coupon is right-handed**, as the diagrams of ribbon graphs ask: in a space which the
coordinates about the arc map positively, the plane of the disc before the height, the direction
of the bottom edge from left to right, that of the strand rising into it and the framing form a
positive basis. -/
theorem handleFigure_right_handed (δ : SurfaceDecoration twoSphere) :
    let F := handleFigure (δ.decorate (fun _ => 𝟙_ (FGModuleCat.{0} ℂ)) {northPoint, southPoint}ᶜ)
      sideSpace (poleDisc pos) (poleDisc neg) (V := 𝟙_ _) (V' := 𝟙_ _)
      (0 : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ (𝟙_ _)ᘁ)
    let d : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun v =>
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) sideArc (1 / 6, 0) v
    0 < RibbonGraphB.det3 (triple (d (0, 1))) (triple (d (0, Complex.I))) (triple (d (1, 0))) ∧
      (⟨sideSpace (1 / 6) (poleDisc pos 0), (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)),
        (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)), 𝟙_ _⟩ :
        Σ x : EuclideanHalfSpace (2 + 1), TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × FGModuleCat.{0} ℂ) ∈ F.1 ∧
      ∀ w ∈ F.2, ∀ l r : RibbonGraphB.unitSquare, (l : ℝ × ℝ) = (0, 0) → (r : ℝ × ℝ) = (1, 0) →
        0 < RibbonGraphB.det3 (triple (w.1 r).1 - triple (w.1 l).1) (0, 1, 0) (0, 0, 2) := by
  intro F d
  refine ⟨?_, ?_, ?_⟩
  · simp only [d]
    erw [mfderiv_sideArc (by norm_num) (0, 1), mfderiv_sideArc (by norm_num) (0, Complex.I),
      mfderiv_sideArc (by norm_num) (1, 0)]
    simp [triple, RibbonGraphB.det3]
  · refine Or.inl (Or.inr ⟨1 / 6, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, ?_⟩)
    simp only [one_smul, zero_smul, add_zero]
    refine Sigma.ext (by norm_num [arcMap]) (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · exact (PiLp.ext fun i => by fin_cases i <;> norm_num).trans
        (mfderiv_sideArc (t := 1 / 6) (by norm_num) (1, 0)).symm
    · exact (PiLp.ext fun i => by fin_cases i <;> norm_num).trans
        (mfderiv_sideArc (t := 1 / 6) (by norm_num) (0, 1)).symm
  · rintro w ⟨-, ρ, hρ, hedge, hmono⟩ l r hl hr
    let K : RibbonGraphB.unitSquare → EuclideanHalfSpace (2 + 1) := fun u =>
      arcMap sideSpace (poleDisc pos) (poleDisc neg)
        ((1 + (u : ℝ × ℝ).2) / 3, ((u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I)
    have hw : ∀ u, w.1 u = K (ρ u) := hρ
    have hl2 : (ρ l : ℝ × ℝ).2 = 0 := (hedge l).1.2 (by rw [hl])
    have hr2 : (ρ r : ℝ × ℝ).2 = 0 := (hedge r).1.2 (by rw [hr])
    have hl1 : (ρ l : ℝ × ℝ).1 = 0 := by
      refine le_antisymm ?_ (ρ l).2.1.1
      have h0 : ((ρ.symm l : RibbonGraphB.unitSquare) : ℝ × ℝ).2 = 0 :=
        (hedge _).1.1 (by rw [ρ.apply_symm_apply, hl])
      have h := hmono l (ρ.symm l) (by rw [h0, hl]) (Or.inl (by rw [hl]))
        (by rw [hl]; exact (ρ.symm l).2.1.1)
      rwa [ρ.apply_symm_apply, hl] at h
    have hr1 : (ρ r : ℝ × ℝ).1 = 1 := by
      refine le_antisymm (ρ r).2.1.2 ?_
      have h0 : ((ρ.symm r : RibbonGraphB.unitSquare) : ℝ × ℝ).2 = 0 :=
        (hedge _).1.1 (by rw [ρ.apply_symm_apply, hr])
      have h := hmono (ρ.symm r) r (by rw [h0, hr]) (Or.inl h0)
        (by rw [hr]; exact (ρ.symm r).2.1.2)
      rwa [ρ.apply_symm_apply, hr] at h
    rw [hw, hw]
    norm_num [K, arcMap, hl1, hl2, hr1, hr2, triple, RibbonGraphB.det3, sideSpace, poleDisc,
      poleInverse, polePoint, pos, univUnitBall_apply]
    simp only [Matrix.cons_val]
    have hp : (0 : ℝ) < 2 * (Real.sqrt 5)⁻¹ := by positivity
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

end PoleArc

end FarTopology.ConformalBlocks.SkeinFunctorTest

end
